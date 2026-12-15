module

public import EthLib.Cryptography.Hash.Keccak

/-!
# `Hash.Keccak320`

320-bit (40-byte) sponges over `Keccak-f[1600]` at rate `136` bytes (capacity `512` bits):

* **SHAKE256-320** (`suffix = 0x1f`, FIPS 202 §6.2): `SHAKE256(M, 320)`.
* **Keccak-320** (`suffix = 0x01`, legacy Keccak domain): `Keccak[512](M, 320)`.

Also provides `compress80`, the single-permutation specialization for fixed 80-byte inputs
(`40 || 40` byte Merkle child pairs), proved equal to the general sponge in
`EthLib.Cryptography.Proofs.Hash.Keccak320`.
-/

@[expose] public section

namespace EthLib.Cryptography.Hash.Keccak

/-- The digest length of a 320-bit Keccak/SHAKE output in bytes (`d = 320` bits). -/
def DIGEST_LEN_320 : Nat := 40

/-- Domain separation byte for FIPS 202 SHAKE256 (`1111 || pad10*1`). -/
def SHAKE256_SUFFIX : UInt8 := 0x1f

/-- Domain separation byte for legacy Keccak (`pad10*1`). -/
def KECCAK_LEGACY_SUFFIX : UInt8 := 0x01

/-- Domain-separated multi-rate padding of a message of `len` bytes at `rate` bytes.

The first padding byte sets `suffix` and the last padding byte sets `0x80` (combined by
bitwise OR when `k = 1`). -/
def paddingWith (suffix : UInt8) (rate len : Nat) : ByteArray :=
  let k := rate - len % rate
  ⟨((Array.replicate k 0).modify 0 (· ||| suffix)).modify (k - 1) (· ||| 0x80)⟩

/-- Message followed by domain-separated padding at `rate` bytes. -/
def padWith (suffix : UInt8) (rate : Nat) (msg : ByteArray) : ByteArray :=
  msg ++ paddingWith suffix rate msg.size

/-- Absorbing phase of the sponge with domain byte `suffix`, permutation `f`, and `rate` bytes. -/
def spongeAbsorbWith (suffix : UInt8) (f : State → State) (rate : Nat) (msg : ByteArray) : State :=
  Id.run (Internal.spongeAbsorb (fun S => pure (f S)) rate suffix msg.size (Internal.laneAt msg))

/-- The first `d = 320` bits (40 bytes) of the state: lanes 0 to 4 in little-endian order. -/
def squeeze320 (S : State) : Vector UInt8 DIGEST_LEN_320 :=
  let b (v : UInt64) (j : UInt64) : UInt8 := (v >>> (8 * j)).toUInt8
  #v[b S.a0 0, b S.a0 1, b S.a0 2, b S.a0 3, b S.a0 4, b S.a0 5, b S.a0 6, b S.a0 7,
     b S.a1 0, b S.a1 1, b S.a1 2, b S.a1 3, b S.a1 4, b S.a1 5, b S.a1 6, b S.a1 7,
     b S.a2 0, b S.a2 1, b S.a2 2, b S.a2 3, b S.a2 4, b S.a2 5, b S.a2 6, b S.a2 7,
     b S.a3 0, b S.a3 1, b S.a3 2, b S.a3 3, b S.a3 4, b S.a3 5, b S.a3 6, b S.a3 7,
     b S.a4 0, b S.a4 1, b S.a4 2, b S.a4 3, b S.a4 4, b S.a4 5, b S.a4 6, b S.a4 7]

/-- 320-bit sponge over `Keccak-f[1600]` at rate 136 bytes with domain byte `suffix`. -/
def keccakSponge320 (suffix : UInt8) (msg : ByteArray) : Vector UInt8 DIGEST_LEN_320 :=
  squeeze320 (spongeAbsorbWith suffix keccakF RATE_256 msg)

/-- FIPS 202 `SHAKE256(msg, 320)` (40-byte output). -/
def shake256_320 (msg : ByteArray) : Vector UInt8 DIGEST_LEN_320 :=
  keccakSponge320 SHAKE256_SUFFIX msg

/-- Legacy Keccak sponge with 512-bit capacity and 320-bit (40-byte) output. -/
def keccak320 (msg : ByteArray) : Vector UInt8 DIGEST_LEN_320 :=
  keccakSponge320 KECCAK_LEGACY_SUFFIX msg

/-- ByteArray view of `keccakSponge320`. -/
def keccakSponge320Bytes (suffix : UInt8) (msg : ByteArray) : ByteArray :=
  ⟨(keccakSponge320 suffix msg).toArray⟩

/-- ByteArray view of `shake256_320`. -/
def shake256_320Bytes (msg : ByteArray) : ByteArray :=
  keccakSponge320Bytes SHAKE256_SUFFIX msg

/-- ByteArray view of `keccak320`. -/
def keccak320Bytes (msg : ByteArray) : ByteArray :=
  keccakSponge320Bytes KECCAK_LEGACY_SUFFIX msg

/-- Little-endian 64-bit lane from 8 bytes of a 40-byte vector starting at byte `8 * idx`. -/
@[inline] def vecLane40 (v : Vector UInt8 40) (idx : Fin 5) : UInt64 :=
  let i := 8 * idx.val
  (v[i]'(by omega)).toUInt64 |||
    (v[i + 1]'(by omega)).toUInt64 <<< 8 |||
    (v[i + 2]'(by omega)).toUInt64 <<< 16 |||
    (v[i + 3]'(by omega)).toUInt64 <<< 24 |||
    (v[i + 4]'(by omega)).toUInt64 <<< 32 |||
    (v[i + 5]'(by omega)).toUInt64 <<< 40 |||
    (v[i + 6]'(by omega)).toUInt64 <<< 48 |||
    (v[i + 7]'(by omega)).toUInt64 <<< 56

/-- Initial 1600-bit state for a single-block 80-byte input `left || right` with domain `suffix`.

Lanes 0..4 hold `left`, lanes 5..9 hold `right`, lane 10 holds `suffix` at byte 80,
lane 16 holds `0x80` at byte 135 (`0x8000000000000000`), and all remaining lanes are zero. -/
def compress80State (suffix : UInt8) (left right : Vector UInt8 40) : State :=
  { a0 := vecLane40 left ⟨0, by decide⟩
    a1 := vecLane40 left ⟨1, by decide⟩
    a2 := vecLane40 left ⟨2, by decide⟩
    a3 := vecLane40 left ⟨3, by decide⟩
    a4 := vecLane40 left ⟨4, by decide⟩
    a5 := vecLane40 right ⟨0, by decide⟩
    a6 := vecLane40 right ⟨1, by decide⟩
    a7 := vecLane40 right ⟨2, by decide⟩
    a8 := vecLane40 right ⟨3, by decide⟩
    a9 := vecLane40 right ⟨4, by decide⟩
    a10 := suffix.toUInt64
    a11 := 0, a12 := 0, a13 := 0, a14 := 0, a15 := 0
    a16 := 0x8000000000000000
    a17 := 0, a18 := 0, a19 := 0, a20 := 0, a21 := 0, a22 := 0, a23 := 0, a24 := 0 }

/-- Single-permutation 80-byte to 40-byte compression function (`left || right`). -/
def compress80 (suffix : UInt8) (left right : Vector UInt8 40) : Vector UInt8 DIGEST_LEN_320 :=
  squeeze320 (keccakF (compress80State suffix left right))

end EthLib.Cryptography.Hash.Keccak
