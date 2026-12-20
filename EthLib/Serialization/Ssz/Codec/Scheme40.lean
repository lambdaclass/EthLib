module

public import EthLib.Cryptography.Hash.Keccak320
public import EthLib.Serialization.Ssz.Codec.Layout

/-!
# SSZ-40: 40-Byte (320-Bit) Merkleization Scheme

Defines 40-byte SSZ Merkleization parameterized by:
1. A 40-byte hash function `hash : ByteArray → ByteArray` (specifically
   FIPS 202 `SHAKE256-320` and legacy `Keccak-320`, each with 512-bit capacity
   and 160-bit classical collision target).
2. A leaf-packing mode `PackingMode`:
   - `padded32`: 32 data bytes right-padded with 8 zero bytes (`lift40`).
     Preserves all 32-byte SSZ leaf counts, tree capacities, and generalized indices.
   - `packed40`: 40 data bytes packed directly per leaf chunk (`packBytesWidth 40`).
     Eliminates the 8-byte per-chunk padding overhead on data payloads while
     remaining injective for fixed and length-mixed SSZ types.

This module leaves the existing 32-byte SHA-256 specification untouched.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz

open EthLib.Cryptography.Hash.Keccak (shake256_320Bytes keccak320Bytes)

/-- Width of a 40-byte (320-bit) SSZ Merkle node in bytes. -/
abbrev nodeWidth40 : Nat := 40

/-- All-zero 40-byte Merkle node. -/
def zeroNode40 : Bytes :=
  ⟨Array.replicate nodeWidth40 0⟩

/-- Lift a 32-byte chunk or mixing word into a 40-byte node by appending 8 zero bytes. -/
def lift40 (chunk32 : Bytes) : Bytes :=
  chunk32 ++ ⟨Array.replicate 8 0⟩

/-- Leaf-packing mode for 40-byte SSZ Merkle trees. -/
inductive PackingMode where
  /-- Pack 32 data bytes per leaf, right-padded with 8 zero bytes to 40 bytes. -/
  | padded32
  /-- Pack 40 data bytes directly per 40-byte leaf chunk. -/
  | packed40
  deriving DecidableEq, Repr, Inhabited

/-- Data byte width per packed leaf under `mode`. -/
def chunkWidth : PackingMode → Nat
  | .padded32 => 32
  | .packed40 => 40

/-- Number of packed leaves required to store `byteCount` bytes under `mode`. -/
def chunksForBytes40 (mode : PackingMode) (byteCount : Nat) : Nat :=
  (byteCount + chunkWidth mode - 1) / chunkWidth mode

/-- Number of packed leaves required to store `bitCount` bits under `mode`. -/
def chunksForBits40 (mode : PackingMode) (bitCount : Nat) : Nat :=
  (bitCount + 8 * chunkWidth mode - 1) / (8 * chunkWidth mode)

/-- Split `data` into `w`-byte chunks, right-padding a partial trailing chunk with zeros.
Empty input produces an empty array. -/
def packBytesWidth (w : Nat) (data : Bytes) : Array Bytes :=
  if w = 0 then #[]
  else
    let count := (data.size + w - 1) / w
    Array.ofFn (n := count) fun idx =>
      let start := idx.val * w
      ⟨Array.ofFn (n := w) fun off =>
        EthLib.Base.byteAtOrZero data (start + off.val)⟩

/-- Pack raw data bytes into 40-byte leaves according to `mode`. -/
def packBytes40 (mode : PackingMode) (data : Bytes) : Array Bytes :=
  match mode with
  | .padded32 => (packBytes data).map lift40
  | .packed40 => packBytesWidth 40 data

/-- Pack bits (without delimiter bit) into 40-byte leaves according to `mode`. -/
def packedBits40 (mode : PackingMode) (data : Array Bool) : Array Bytes :=
  packBytes40 mode (packBits data ((data.size + 7) / 8))

/-- Pack a list of serialized basic elements into 40-byte leaves according to `mode`. -/
def packElements40 (mode : PackingMode) (parts : List Bytes) : Array Bytes :=
  packBytes40 mode (parts.foldl (fun total part => total ++ part) ByteArray.empty)

/-- 256-bit little-endian length word right-padded to 40 bytes. -/
def lengthWord40 (count : Nat) : Bytes :=
  lift40 (uintBytes bytesPerChunk count)

/-- 256-bit active-fields bitvector right-padded to 40 bytes. -/
def activeFieldsWord40 (active : List Bool) : Bytes :=
  lift40 (packBits active.toArray bytesPerChunk)

/-- Union selector word right-padded to 40 bytes. -/
def selectorWord40 (selector : Nat) : Except Err Bytes :=
  match checkSelector selector with
  | .error e => .error e
  | .ok () => .ok (lengthWord40 selector)

/-- Combine two 40-byte child nodes into their 40-byte parent node using `hash`. -/
def combine40 (hash : ByteArray → ByteArray) (left right : Bytes) : Bytes :=
  hash (left ++ right)

/-- Root of the all-zero perfect binary tree of `depth` over 40-byte nodes. -/
def zeroRoot40 (hash : ByteArray → ByteArray) (depth : Nat) : Bytes :=
  zeroRoot (combine40 hash) zeroNode40 depth

/-- Bounded 40-byte Merkleization over `chunks` with optional leaf capacity `limit`. -/
def merkleizeBounded40 (hash : ByteArray → ByteArray) (chunks : Array Bytes)
    (limit : Option Nat) : Except Err Bytes :=
  match limit with
  | some capacity =>
    if capacity < chunks.size then .error (.merkleizeLimit chunks.size capacity)
    else .ok (subtreeRoot (combine40 hash) (depthFor capacity) (padded zeroNode40 chunks))
  | none =>
    .ok (subtreeRoot (combine40 hash) (depthFor chunks.size) (padded zeroNode40 chunks))

/-- Progressive (EIP-7916) 40-byte Merkleization over `chunks`. -/
def merkleizeProgressive40 (hash : ByteArray → ByteArray) (chunks : List Bytes) : Bytes :=
  progressiveRoot (combine40 hash) zeroNode40 chunks

/-- Mix a 40-byte word into a 40-byte root. -/
def mixIn40 (hash : ByteArray → ByteArray) (root word : Bytes) : Bytes :=
  combine40 hash root word

/-- Fixed-size basic leaf layout for 40-byte SSZ. -/
def fixedLeaf40 (mode : PackingMode) (shape : Desc) (value : Value) : Except Err MerkleLayout :=
  match serialize shape value with
  | .error e => .error e
  | .ok bs =>
    let chunks := packBytes40 mode bs
    .ok (.packing chunks (some chunks.size))

/-- Sequence layout for 40-byte SSZ under `mode`. -/
def sequenceLayout40 (mode : PackingMode) (element : Desc) (elements : List Value)
    (positions : Option Nat) (mixin : Option Bytes := none) : Except Err MerkleLayout :=
  if element.isBasic then
    match serializeEach element elements with
    | .error e => .error e
    | .ok parts =>
      let capacity := positions.map fun count => chunksForBytes40 mode (count * element.itemLength)
      .ok (.packing (packElements40 mode parts) capacity mixin)
  else
    .ok (.nesting (elements.map fun value => some (element, value)) positions mixin)

/-- Unhashed SSZ-40 Merkle layout for `shape` and `value` under `mode`. -/
def merkleLayout40 (mode : PackingMode) (shape : Desc) (value : Value) :
    Except Err MerkleLayout :=
  match shape, value with
  | .bool, _ | .uint _, _ => fixedLeaf40 mode shape value
  | .byteVector length, .bytes data =>
    if data.size != length then .error (.scope length data.size)
    else
      let chunks := packBytes40 mode data
      .ok (.packing chunks (some chunks.size))
  | .byteList limit, .bytes data =>
    if data.size > limit then .error (.overLimit limit data.size)
    else
      .ok (.packing (packBytes40 mode data) (some (chunksForBytes40 mode limit))
        (some (lengthWord40 data.size)))
  | .bitVector length, .bits data =>
    if data.size != length then .error (.scope length data.size)
    else
      .ok (.packing (packedBits40 mode data) (some (chunksForBits40 mode length)))
  | .bitList limit, .bits data =>
    if data.size > limit then .error (.overLimit limit data.size)
    else
      .ok (.packing (packedBits40 mode data) (some (chunksForBits40 mode limit))
        (some (lengthWord40 data.size)))
  | .progressiveBitList limit, .bits data =>
    match boundCheck limit data.size with
    | .error e => .error e
    | .ok () => .ok (.packing (packedBits40 mode data) none (some (lengthWord40 data.size)))
  | .vector element length, .seq elements =>
    if elements.length != length then .error (.scope length elements.length)
    else sequenceLayout40 mode element elements (some length)
  | .list element limit, .seq elements =>
    if elements.length > limit then .error (.overLimit limit elements.length)
    else sequenceLayout40 mode element elements (some limit) (some (lengthWord40 elements.length))
  | .progressiveList element limit, .seq elements =>
    match boundCheck limit elements.length with
    | .error e => .error e
    | .ok () => sequenceLayout40 mode element elements none (some (lengthWord40 elements.length))
  | .container _ fields, .seq values =>
    if fields.length != values.length then .error .typeMismatch
    else .ok (.nesting ((fields.zip values).map some) (some fields.length))
  | .progressiveContainer active _ fields, .seq values =>
    match layoutSlots active fields values with
    | .error e => .error e
    | .ok slots => .ok (.nesting slots none (some (activeFieldsWord40 active)))
  | .compatibleUnion selectors options, .union selector data =>
    match lookupOption selectors options selector with
    | .error e => .error e
    | .ok chosen =>
      match selectorWord40 selector with
      | .error e => .error e
      | .ok word => .ok (.nesting [some (chosen, data)] (some 1) (some word))
  | _, _ => .error .typeMismatch

mutual

/-- Evaluate the 40-byte SSZ Merkle root of `value` at `shape` with nesting `budget`. -/
def hashTreeRoot40At (mode : PackingMode) (hash : ByteArray → ByteArray) :
    Nat → Desc → Value → Except Err Bytes
  | 0, _, _ => .error .proofIncomplete
  | budget + 1, shape, value =>
    match merkleLayout40 mode shape value with
    | .error e => .error e
    | .ok layout =>
      match layoutChunks40At mode hash budget layout with
      | .error e => .error e
      | .ok chunks =>
        let rootRes := match layout.limit with
          | none => Except.ok (merkleizeProgressive40 hash chunks.toList)
          | some capacity => merkleizeBounded40 hash chunks (some capacity)
        match rootRes with
        | .error e => .error e
        | .ok root =>
          match layout.mixin with
          | none => .ok root
          | some word => .ok (mixIn40 hash root word)

/-- Resolve the 40-byte leaf nodes of `layout`. -/
def layoutChunks40At (mode : PackingMode) (hash : ByteArray → ByteArray)
    (budget : Nat) (layout : MerkleLayout) : Except Err (Array Bytes) :=
  match layout.leaves with
  | .packed chunks => .ok chunks
  | .nested values =>
    match values.mapM (m := Except Err) (fun slot =>
      match slot with
      | none => .ok zeroNode40
      | some (shape, value) => hashTreeRoot40At mode hash budget shape value) with
    | .error e => .error e
    | .ok chunks => .ok chunks.toArray

end

/-- 40-byte SSZ Merkle root of `value` at `shape` under `mode` and 40-byte `hash`. -/
def hashTreeRoot40 (mode : PackingMode) (hash : ByteArray → ByteArray)
    (shape : Desc) (value : Value) : Except Err Bytes :=
  hashTreeRoot40At mode hash shape.nesting shape value

/-- 40-byte SSZ root using FIPS 202 `SHAKE256-320`. -/
def shake256Root40 (mode : PackingMode) (shape : Desc) (value : Value) : Except Err Bytes :=
  hashTreeRoot40 mode shake256_320Bytes shape value

/-- 40-byte SSZ root using legacy `Keccak-320` (512-bit capacity, `0x01` pad). -/
def keccakRoot40 (mode : PackingMode) (shape : Desc) (value : Value) : Except Err Bytes :=
  hashTreeRoot40 mode keccak320Bytes shape value

end EthLib.Serialization.Ssz
