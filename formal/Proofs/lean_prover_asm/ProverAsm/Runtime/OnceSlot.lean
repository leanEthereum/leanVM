module

public import Bridge.ProverAsm.Statement.Runtime.Once
public import Elf.X64.Sym
public import ProverX64V3Clmul.KeccakGkr.Frame

/-!
# `__errno_location`'s GOT slot, from the loaded image to `Once::call`

`Once::call` loads the slot in its prologue (`OnceErrnoSlot`, one of `OncePre`'s clauses). The slot is the
loaded image's: `OnceErrnoSlot.of_loader` reads its place and its bytes off the pinned placement. From there it
is carried, not assumed again: no step unmaps data memory (`Kept`) and a callee's stack lies in its caller's, so
`OnceErrnoSlot.frame` moves it to each call.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le)

@[expose] public section

variable [Kraken.Labels] {S S' : Nat} {m m' : MachineData}

/-- **The slot from the loaded image**: its GOT label at the link-time slot `s`, the slot's word data memory that
does not wrap around, off the call's stack. -/
theorem OnceErrnoSlot.of_loader {s v : Nat}
    (hlab : Kraken.Labels.label? (gotLabel "__errno_location") = some (Int64.ofNat s))
    (hb : s + 8 ≤ 2 ^ 64) (hw : WordAt m.dmem (BitVec.ofNat 64 s) 8 v)
    (hs : ∀ i < 8, ¬ scratchRet m S (gotAddr "__errno_location" + BitVec.ofNat 64 i)) : OnceErrnoSlot S m := by
  have hg : gotAddr "__errno_location" = BitVec.ofNat 64 s := by
    rw [gotAddr, Kraken.Labels.label!_of_label? hlab]
    rfl
  refine ⟨by rw [hg]; exact hw.1, ?_, hs⟩
  unfold NoWrap
  rw [hg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hb

/-- **The slot is kept** where no data memory is unmapped, for a stack inside the one it was off. -/
theorem OnceErrnoSlot.frame (h : OnceErrnoSlot S m) (hk : Kept m.dmem m'.dmem)
    (hs : ∀ p, scratchRet m' S' p → scratchRet m S p) : OnceErrnoSlot S' m' :=
  ⟨fun i hi ↦ hk _ (h.1 i hi), h.2.1, fun i hi hp ↦ h.2.2 i hi (hs _ hp)⟩

omit [Kraken.Labels] in
/-- A call's stack inside another's, by the bounds of their windows. -/
theorem scratchRet_of_bounds (hn : S ≤ (rspOf m).toNat) (hn' : S' ≤ (rspOf m').toNat)
    (h1 : (rspOf m).toNat - S ≤ (rspOf m').toNat - S') (h2 : (rspOf m').toNat ≤ (rspOf m).toNat)
    {p : BitVec 64} (h : scratchRet m' S' p) : scratchRet m S p := by
  unfold scratchRet InRange at h ⊢
  have ea := toNat_sub_of_le hn
  have eb := toNat_sub_of_le hn'
  generalize rspOf m - BitVec.ofNat 64 S = a at ea ⊢
  generalize rspOf m' - BitVec.ofNat 64 S' = b at eb h
  have e : p - a = (b - a) + (p - b) := by bv_omega
  have hba : (b - a).toNat = b.toNat - a.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
  have hle : (p - a).toNat ≤ (b - a).toNat + (p - b).toNat := by
    rw [e, BitVec.toNat_add]; exact Nat.mod_le _ _
  omega

/-- **The slot is kept**, the stacks' windows given by their bounds. -/
theorem OnceErrnoSlot.of_stack (h : OnceErrnoSlot S m) (hk : Kept m.dmem m'.dmem)
    (hn : S ≤ (rspOf m).toNat) (hn' : S' ≤ (rspOf m').toNat)
    (h1 : (rspOf m).toNat - S ≤ (rspOf m').toNat - S') (h2 : (rspOf m').toNat ≤ (rspOf m).toNat) :
    OnceErrnoSlot S' m' :=
  h.frame hk fun _ hp ↦ scratchRet_of_bounds hn hn' h1 h2 hp

/-- **The slot is kept** at the same RSP. -/
theorem OnceErrnoSlot.of_rsp (h : OnceErrnoSlot S m) (hk : Kept m.dmem m'.dmem) (hr : rspOf m' = rspOf m) :
    OnceErrnoSlot S m' :=
  h.frame hk fun p hp ↦ by unfold scratchRet at hp ⊢; rwa [hr] at hp

/-- **The slot from its region's place**: data memory that does not wrap around, apart from the call's stack. -/
theorem OnceErrnoSlot.of_apart (hm : Mapped m.dmem (gotAddr "__errno_location") 8)
    (hw : NoWrap (gotAddr "__errno_location") 8)
    (hst : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8))
    (ha : Apart (gotAddr "__errno_location") 8 (rspOf m - BitVec.ofNat 64 S) (S + 8)) : OnceErrnoSlot S m := by
  refine ⟨hm, hw, fun i hi hp ↦ ?_⟩
  unfold scratchRet at hp
  unfold NoWrap at hw
  unfold Apart at ha
  rw [Sym.inRange_iff hst, ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)] at hp
  omega

end

end ProverAsm.Runtime
