module

public import NativeRustcVm.Mem
public import NativeVm.Model.Transcript

/-!
# The transcript's state in memory

The crate's `TState` (`Bridge/rustc_vm/vm/src/transcript.rs`, `#[repr(C)]`, 728 bytes) represents the
model's `NativeVm.Model.TState` (`TStateAt`):

| offset | field | holds |
|---|---|---|
| `0` | `sponge.state` | the 25 lanes |
| `200 + 32 i` | `sponge.pending[i]` | scalar `i < n_pending` waiting: its `EW`, its tag word |
| `328` | `sponge.n_pending` | the waiting scalars' count, at most `rateScalars` |
| `336`, `344` | `sponge.ground` | `Option<EW>`: tag word `0` or `1` (`Some`), the `EW` |
| `368`, `376` | `proof` | `&[u8]`: the address and the count of the bytes between the cursors |
| `384 + 56 i` | `roots[i]` | root `i`: its digest's four words, height, width, row, for `i < n_roots` |
| `720` | `n_roots` | the roots' count, at most `maxRoots` |

The bytes between the cursors (`SliceAt`) lie in the caller's proof area (`Region`: the proof's
address and byte count), which nothing writes and which ends below `2^64` (`TStateAt.proof_end`);
the `TState`'s bytes are apart from it (`TStateAt.footprint`).
-/

namespace NativeRustcVm.Transcript

open NativeVm NativeVm.Model LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- The address `off` bytes past `a`. -/
abbrev off (a : BitVec 64) (n : Nat) : BitVec 64 := a + BitVec.ofNat 64 n

/-! ## The sponge -/

/-- Waiting scalar `x` with its tag at `a` (`Pending`, 32 bytes). -/
def PendingAt (d : Mem 64) (a : BitVec 64) (p : EW × UInt64) : Prop :=
  EWAt d a p.1 ∧ WordAt d (off a 24) p.2

/-- The `Option<EW>` at `a` (32 bytes: the ground challenge, `next_scalar`'s result): tag word
`0`, or tag word `1` and the element. -/
def OptEWAt (d : Mem 64) (a : BitVec 64) : Option EW → Prop
  | none => WordAt d a 0
  | some c => WordAt d a 1 ∧ EWAt d (off a 8) c

/-- The sponge at `p` (`SpongeW`, 368 bytes) represents `sp`: the lanes, the first `n_pending`
slots the waiting scalars, at most `rateScalars` of them, and the ground challenge. -/
structure SpongeAt (d : Mem 64) (p : BitVec 64) (sp : SpongeW) : Prop where
  state : WordsAt d p sp.state.toList
  pending_le : sp.pending.size ≤ rateScalars
  n_pending : WordAt d (off p 328) sp.pending.size.toUInt64
  pending : ∀ i (h : i < sp.pending.size), PendingAt d (off p (200 + 32 * i)) sp.pending[i]
  ground : OptEWAt d (off p 336) sp.ground

/-- The sponge's bytes. -/
def spongeBytes : Nat := 368

/-! ## Byte slices of the proof -/

/-- The `n` bytes from `q` lie in the area `a` when there are any. -/
def InArea (a : Region) (q : BitVec 64) (n : Nat) : Prop :=
  0 < n → a.addr.toNat ≤ q.toNat ∧ q.toNat + n ≤ a.addr.toNat + a.size

/-- **The slice at `p`** (`&[u8]`, 16 bytes: the address `q`, then the count) holds `bs`, which lie
in the proof area `a` when there are any; `q` is not `0` (a Rust slice's address never is). -/
def SliceAt (d : Mem 64) (p : BitVec 64) (a : Region) (bs : List UInt8) : Prop :=
  ∃ q : BitVec 64, q ≠ 0 ∧ WordAt d p (UInt64.ofBitVec q) ∧ WordAt d (off p 8) bs.length.toUInt64 ∧
    BytesAt d q bs ∧ InArea a q bs.length

/-! ## The transcript's state -/

/-- The most roots (`MAX_ROOTS`, `LEVEL_CAP`). -/
def maxRoots : Nat := 6

/-- The `TState`'s bytes. -/
def tstateBytes : Nat := 728

/-- Root `r` at `b` (`RootW`, 56 bytes): its digest's four words, its height, width and row. -/
def RootAt (d : Mem 64) (b : BitVec 64) (r : RootW) : Prop :=
  r.height < 2 ^ 64 ∧ r.width < 2 ^ 64 ∧ r.row < 2 ^ 64 ∧ WordsAt d b r.digest.toList ∧
    WordAt d (off b 32) r.height.toUInt64 ∧ WordAt d (off b 40) r.width.toUInt64 ∧
    WordAt d (off b 48) r.row.toUInt64

/-- The `TState`'s bytes and the proof area: data memory, not wrapping, apart. -/
def Footprint (d : Mem 64) (t : BitVec 64) (a : Region) : Prop :=
  Region.Ok d ⟨t, tstateBytes⟩ ∧ Region.Ok d a ∧ Apart t tstateBytes a.addr a.size

/-- **The transcript's state** at `t`, reading the proof area `a`, represents `s`. -/
structure TStateAt (d : Mem 64) (t : BitVec 64) (a : Region) (s : TState) : Prop where
  footprint : Footprint d t a
  /-- The proof area ends below `2^64`: a slice's address at or before its end is not `0`, the
  niche of `Option<Rows>`. -/
  proof_end : a.addr.toNat + a.size < 2 ^ 64
  sponge : SpongeAt d t s.sponge
  proof : SliceAt d (off t 368) a s.proof
  roots_le : s.roots.size ≤ maxRoots
  n_roots : WordAt d (off t 720) s.roots.size.toUInt64
  roots : ∀ i (h : i < s.roots.size), RootAt d (off t (384 + 56 * i)) s.roots[i]

end

end NativeRustcVm.Transcript
