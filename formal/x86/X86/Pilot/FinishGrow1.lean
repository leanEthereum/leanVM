module

public import X86.Pilot.FinishGrow1Kit
public import X86.Code.F.Finish_grow_b9964e29
public meta import X86.Code.F.Finish_grow_b9964e29
public meta import X86.Pilot.FinishGrow1Kit
public meta import X86.Sym

/-!
# Pilot: `RawVecInner::finish_grow` for bytes

`finish_grow` with element size and alignment 1 (`FinishGrow1Kit`): `new_cap` above `isize::MAX` gives
`Err(CapacityOverflow)`; else `realloc(ptr, new_cap)` when `cap` is nonzero, `malloc(new_cap)` otherwise (a zero
`new_cap`, which the precondition excludes, gives the dangling pointer 1). The walks: from the entry to the two calls
(cut before each), each call, and back from either (the same walk).
-/

namespace X86.Pilot.FinishGrow1

open X86.Sym X86.Code.F.Finish_grow_b9964e29 X86.Alloc X86.AllocModel X86.Pilot.GrowKit
open X86.Pilot.FinishGrow (zS_eval raxC raxC_eval)

@[expose] public section

sym_walk wA := run code jumps [13, 25] 0 SA
sym_walk wC := run code jumps [] 13 SC
sym_walk wD := run code jumps [] 25 SC
sym_walk wB := run code jumps [] 14 SB

theorem wA_ok : (ovOk wA.S0 && cutOk (.reg .rcx) wA.S2 && wA.S2.reg .rdi == some (.reg .rcx) &&
    cutOk (.reg .rcx) wA.S3 && wA.S3.reg .rdi == some (.reg .rdx) && wA.S3.reg .rsi == some (.reg .rcx)) = true := by
  decide +kernel
theorem wC_ok : callOk wC.S0 = true := by decide +kernel
theorem wD_ok : callOk wD.S0 = true := by decide +kernel
theorem wB_ok : backOk wB.S0 = true := by decide +kernel
theorem b26 : run code jumps [] 26 SB = run code jumps [] 14 SB := by decide +kernel

/-- `new_cap` above `isize::MAX`, by its sign bit. -/
theorem msb_eval [Labels] (E : Env) :
    (SBool.msb .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx))).eval E = decide (2 ^ 63 ≤ (E.regs .rcx).toNat) := by
  show (low .W64 (BinOp.apply .and .W64 (E.regs .rcx) (E.regs .rcx))).msb = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, BitVec.msb_eq_decide]
  rfl

theorem fits_iff {m : MachineData} : fits 1 1 m ↔ ¬2 ^ 63 ≤ (reg m .rcx).toNat := by
  unfold fits nsz ncOf
  omega

theorem nsz_eval [Labels] {m : MachineData} : (Sym.reg .rcx).eval (EA m) = BitVec.ofNat 64 (nsz 1 m) := by
  show reg m .rcx = _
  rw [nsz, Nat.one_mul, ncOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [XHostV] [AllocModel]

/-- **From a call's return to the exit**: the walk back, its `Ok` leaf; the null leaf excluded. -/
theorem back {k i : Nat} (hp : Placed code k) {m d1 : MachineData} {st2 : MachineState} (hpre : Pre 1 m)
    (hfit : fits 1 1 m) (hA : AtCall 1 m d1) (ho : Outcome 1 1 m d1 st2.data)
    (hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg d1 r) (hdf : st2.data.df = d1.df)
    (hsp : rspOf st2.data = rspOf d1 + 8#64) (hi : run code jumps [] i SB = run code jumps [] 14 SB)
    (hpc : st2.pc = Host.addrOf (k + i)) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post 1 1 m st.data)
      st2 := by
  have hB := atB_of hpre hA ho hcs hsp
  refine walk_then hp (hi.trans wB) (hB.wf (ret := 0)) (by walk_ret) hpc hB.matchB
    ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, fun st3 ⟨_, hc3, _⟩ => ?_, trivial⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := leafB hB wB_ok hm3 hpc3
    exact ⟨a1, a2, finish hpre hfit hA ho hcs hdf a3 a4 a5 a6 a7 a8 a9⟩
  · have hc : raxC.eval (Env.ofMachine st2.data [(outOf m, 24), (F m, 40)] (fun _ => 0) 0) = false := hc3.1
    rw [(raxC_eval _).mpr ho.1] at hc
    exact absurd hc (by decide)

/-- **The contract**, libc's allocator succeeding: placed anywhere, `finish_grow` for bytes writes `Ok` with the block
moved for a valid layout, `Err(CapacityOverflow)` otherwise. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (MallocKit.NonNull MallocPost))
    (hrl : Spec (Labels.label "realloc") ReallocPre (MallocKit.NonNull ReallocPost)) :
    Spec (Host.addrOf k) (Pre 1) (Post 1 1) := by
  intro m hpre
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) 0
  ok_split wA_ok with hov hcut2 hdi2 hcut3 hdi3 hsi3
  refine walk_then hp wA hwf (by walk_ret) rfl (matchA m) ⟨fun st ⟨hm0, hc, hpc⟩ => .done _ ?_,
    fun st ⟨_, hc, _⟩ => ?_, fun st ⟨hm2, hc, hpc⟩ => ?_, fun st ⟨hm3, hc, hpc⟩ => ?_, trivial⟩
  · -- `new_cap` above `isize::MAX`: `Err(CapacityOverflow)`.
    have h1 : (SBool.msb .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx))).eval (EA m) = true := hc.1
    rw [msb_eval] at h1
    exact overflow hpre (fun h => fits_iff.mp h (of_decide_eq_true h1)) hov hm0 hpc
  · -- `new_cap` zero: excluded.
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval (EA m) = true := hc.1
    rw [zS_eval] at h1
    exact absurd (show ncOf m = 0 by unfold ncOf; rw [show reg m .rcx = 0 from h1]; rfl) hpre.c0
  · -- No old block: `malloc`.
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval (EA m) = true := hc.2.1
    have h2 : (SBool.msb .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx))).eval (EA m) = false := hc.2.2.1
    rw [zS_eval] at h1
    rw [msb_eval] at h2
    have hfit : fits 1 1 m := fits_iff.mpr (of_decide_eq_false h2)
    have hc0 : capOf m = 0 := by unfold capOf; rw [show reg m .rsi = 0 from h1]; rfl
    refine toCall hp hpre nsz_eval hcut2 hm2 hpc wD wD_ok fun st1 hpc1 hA hr => ?_
    have hdi : (reg st1.data .rdi).toNat = nsz 1 m := by
      rw [hr .rdi (by simp [regs10]), show reg st.data .rdi = _ from hm2.regs .rdi _ hdi2, nsz_eval, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (nsz_lt hfit)]
    obtain ⟨hpreM, -⟩ := mallocStep (al := 1) (by decide) hpre hc0 hA hdi (d2 := st1.data)
    refine call_leaf (env := EA m) hpc1 hmal hpreM fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨ho, hcs, hdf⟩ := (mallocStep (al := 1) (by decide) hpre hc0 hA hdi).2 hQ
    exact back hp hpre hfit hA ho hcs hdf hsp2 b26 hpc2
  · -- The old block: `realloc`.
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval (EA m) = false := hc.1
    have h2 : (SBool.msb .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx))).eval (EA m) = false := hc.2.1
    rw [msb_eval] at h2
    have hfit : fits 1 1 m := fits_iff.mpr (of_decide_eq_false h2)
    have hc0 : capOf m ≠ 0 := fun h => by
      have e : reg m .rsi = 0 := BitVec.eq_of_toNat_eq (by rw [show (reg m .rsi).toNat = 0 from h]; rfl)
      rw [(zS_eval (EA m) (.reg .rsi)).mpr e] at h1
      exact absurd h1 (by decide)
    refine toCall hp hpre nsz_eval hcut3 hm3 hpc wC wC_ok fun st1 hpc1 hA hr => ?_
    have hdi : reg st1.data .rdi = ptrOf m := by
      rw [hr .rdi (by simp [regs10]), show reg st.data .rdi = _ from hm3.regs .rdi _ hdi3]; rfl
    have hsi : (reg st1.data .rsi).toNat = nsz 1 m := by
      rw [hr .rsi (by simp [regs10]), show reg st.data .rsi = _ from hm3.regs .rsi _ hsi3, nsz_eval,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nsz_lt hfit)]
    obtain ⟨hpreR, -⟩ := reallocStep (al := 1) (by decide) hpre (by decide) hc0 hA hdi hsi (d2 := st1.data)
    refine call_leaf (env := EA m) hpc1 hrl hpreR fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨ho, hcs, hdf⟩ := (reallocStep (al := 1) (by decide) hpre (by decide) hc0 hA hdi hsi).2 hQ
    exact back hp hpre hfit hA ho hcs hdf hsp2 rfl hpc2

end

end

end X86.Pilot.FinishGrow1
