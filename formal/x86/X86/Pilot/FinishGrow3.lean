module

public import X86.Pilot.FinishGrow1Kit
public import X86.Code.F.Finish_grow_52237265
public meta import X86.Code.F.Finish_grow_52237265
public meta import X86.Pilot.FinishGrow1Kit
public meta import X86.Sym

/-!
# Pilot: `RawVecInner::finish_grow` for 16-byte elements aligned to 8

`finish_grow` with element size 16 and alignment 8 (`FinishGrow1Kit`): `16 * new_cap` overflowing or above
`isize::MAX - 7` gives `Err(CapacityOverflow)`; else `realloc(ptr, 16 * new_cap)` when `cap` is nonzero,
`malloc(16 * new_cap)` otherwise. The walks: from the entry to the two calls (cut before each), each call, and back
from each.
-/

namespace X86.Pilot.FinishGrow3

open X86.Sym X86.Code.F.Finish_grow_52237265 X86.Alloc X86.AllocModel X86.Pilot.GrowKit X86.Pilot.FinishGrow1
open X86.Pilot.FinishGrow (zS_eval raxC raxC_eval gt_iff flags2)

@[expose] public section

/-- The new size, `new_cap << 4`. -/
def shlS : Sym := .bin .shl .W64 (.reg .rcx) (.lit 4)
/-- The size above `isize::MAX - 7`. -/
def gt3 : SBool := .and (.not (.cmp .ult .W64 shlS (.lit 9223372036854775800)))
  (.not (.cmp .eq .W64 shlS (.lit 9223372036854775800)))
/-- `new_cap`'s top four bits not zero: the size overflows. -/
def hiC : SBool := .not (.cmp .eq .W64 (.bin .shr .W64 (.reg .rcx) (.lit 60)) (.lit 0))
/-- Neither flag set: the layout valid. -/
def okC3 : SBool := .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800)
  (.ite gt3 (.lit 1) (.lit 0))) (.bin .merge .W8 (.reg .rax) (.ite hiC (.lit 1) (.lit 0)))) (.lit 0)

sym_walk wA := run code jumps [23, 33] 0 SA
sym_walk wC := run code jumps [] 23 SC
sym_walk wD := run code jumps [] 33 SC
sym_walk wB := run code jumps [] 24 SB
sym_walk wE := run code jumps [] 34 SB

theorem wA_ok : (cutOk shlS wA.S0 && wA.S0.reg .rdi == some shlS && cutOk shlS wA.S1 &&
    wA.S1.reg .rdi == some (.reg .rdx) && wA.S1.reg .rsi == some shlS && ovOk wA.S2) = true := by
  decide +kernel
theorem wC_ok : callOk wC.S0 = true := by decide +kernel
theorem wD_ok : callOk wD.S0 = true := by decide +kernel
theorem wB_ok : backOk wB.S1 = true := by decide +kernel
theorem wE_ok : backOk wE.S0 = true := by decide +kernel

/-! ## Arithmetic -/

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem shr60 (x : BitVec 64) : (BinOp.apply .shr .W64 x (BitVec.ofNat 64 60)).toNat = x.toNat / 2 ^ 60 := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl]
  rw [show x.ushiftRight 60 = x >>> 60 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem lit_toNat : (BitVec.ofNat 64 9223372036854775800).toNat = 9223372036854775800 := rfl

theorem arith (c : Nat) (hc : c < 2 ^ 64) :
    (!(decide (9223372036854775800 < 16 * c % 2 ^ 64) || !decide (c / 2 ^ 60 = 0))) = true ↔
      16 * c ≤ 2 ^ 63 - 8 := by
  have e : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have e' : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
  have e'' : (2 : Nat) ^ 60 = 1152921504606846976 := rfl
  rw [e, e', e''] at *
  simp only [Bool.not_or, Bool.not_not, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  omega

theorem ok3_eval [Labels] (E : Env) : okC3.eval E = true ↔ 16 * (E.regs .rcx).toNat ≤ 2 ^ 63 - 8 := by
  have hs : shlS.eval E = BitVec.ofNat 64 (16 * (E.regs .rcx).toNat) := shl4 _
  have eg : gt3.eval E = decide (9223372036854775800 < 16 * (E.regs .rcx).toNat % 2 ^ 64) := by
    show (!(CmpOp.apply .ult .W64 (shlS.eval E) (BitVec.ofNat 64 9223372036854775800)) &&
      !(CmpOp.apply .eq .W64 (shlS.eval E) (BitVec.ofNat 64 9223372036854775800))) = _
    simp only [CmpOp.apply, low_W64]
    rw [gt_iff, hs, lit_toNat, BitVec.toNat_ofNat]
  have eh : hiC.eval E = !decide ((E.regs .rcx).toNat / 2 ^ 60 = 0) := by
    show (!(CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (E.regs .rcx) (BitVec.ofNat 64 60))
      (BitVec.ofNat 64 0))) = _
    simp only [CmpOp.apply, low_W64]
    rw [← shr60]
    congr 1
  have e0 : okC3.eval E = CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8
      (BitVec.ofNat 64 9223372036854775800) (if gt3.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 (E.regs .rax) (if hiC.eval E then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
      (BitVec.ofNat 64 0) := rfl
  rw [e0, flags2, eg, eh]
  exact arith _ (E.regs .rcx).isLt

theorem fits_iff [Labels] {m : MachineData} : okC3.eval (EA m) = true ↔ fits 16 8 m := ok3_eval _

theorem nsz_eval [Labels] {m : MachineData} : shlS.eval (EA m) = BitVec.ofNat 64 (nsz 16 m) := shl4 _

section
variable [XHostV] [AllocModel]

/-- The `Ok` leaf of a walk back, to the postcondition. -/
theorem okLeaf {m d1 : MachineData} {st2 st3 : MachineState} (hpre : Pre 16 m) (hfit : fits 16 8 m)
    (hA : AtCall 16 m d1) (ho : Outcome 16 8 m d1 st2.data)
    (hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg d1 r) (hdf : st2.data.df = d1.df) (hB : AtB m st2.data)
    {S : SState} (hok : backOk S = true)
    (hm3 : Match (Env.ofMachine st2.data [(outOf m, 24), (F m, 40)] (fun _ => 0) 0) S st3.data)
    (hpc3 : st3.pc = Int64.ofBitVec ((Sym.load 1 32 8).eval
      (Env.ofMachine st2.data [(outOf m, 24), (F m, 40)] (fun _ => 0) 0))) :
    st3.pc = retOf m ∧ rspOf st3.data = rspOf m + 8#64 ∧ Post 16 8 m st3.data := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := leafB hB hok hm3 hpc3
  exact ⟨a1, a2, finish hpre hfit hA ho hcs hdf a3 a4 a5 a6 a7 a8 a9⟩

/-- **Back from `realloc`**: the `Ok` leaf; the null leaf excluded. -/
theorem backB {k : Nat} (hp : Placed code k) {m d1 : MachineData} {st2 : MachineState} (hpre : Pre 16 m)
    (hfit : fits 16 8 m) (hA : AtCall 16 m d1) (ho : Outcome 16 8 m d1 st2.data)
    (hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg d1 r) (hdf : st2.data.df = d1.df)
    (hsp : rspOf st2.data = rspOf d1 + 8#64) (hpc : st2.pc = Host.addrOf (k + 24)) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post 16 8 m st.data)
      st2 := by
  have hB := atB_of hpre hA ho hcs hsp
  refine walk_then hp wB (hB.wf (ret := 0)) (by walk_ret) hpc hB.matchB
    ⟨fun st3 ⟨_, hc3, _⟩ => ?_,
      fun st3 ⟨hm3, _, hpc3⟩ => .done _ (okLeaf hpre hfit hA ho hcs hdf hB wB_ok hm3 hpc3), trivial⟩
  have hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (Env.ofMachine st2.data [(outOf m, 24), (F m, 40)] (fun _ => 0) 0) = true := hc3.1
  rw [zS_eval] at hc
  exact absurd hc ho.1

/-- **Back from `malloc`**: the `Ok` leaf; the null leaf excluded. -/
theorem backE {k : Nat} (hp : Placed code k) {m d1 : MachineData} {st2 : MachineState} (hpre : Pre 16 m)
    (hfit : fits 16 8 m) (hA : AtCall 16 m d1) (ho : Outcome 16 8 m d1 st2.data)
    (hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg d1 r) (hdf : st2.data.df = d1.df)
    (hsp : rspOf st2.data = rspOf d1 + 8#64) (hpc : st2.pc = Host.addrOf (k + 34)) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post 16 8 m st.data)
      st2 := by
  have hB := atB_of hpre hA ho hcs hsp
  refine walk_then hp wE (hB.wf (ret := 0)) (by walk_ret) hpc hB.matchB
    ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ (okLeaf hpre hfit hA ho hcs hdf hB wE_ok hm3 hpc3),
      fun st3 ⟨_, hc3, _⟩ => ?_, trivial⟩
  have hc : raxC.eval (Env.ofMachine st2.data [(outOf m, 24), (F m, 40)] (fun _ => 0) 0) = false := hc3.1
  rw [(raxC_eval _).mpr ho.1] at hc
  exact absurd hc (by decide)

/-- **The contract**, libc's allocator succeeding: placed anywhere, `finish_grow` for 16-byte elements aligned to 8
writes `Ok` with the block moved for a valid layout, `Err(CapacityOverflow)` otherwise. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (MallocKit.NonNull MallocPost))
    (hrl : Spec (Labels.label "realloc") ReallocPre (MallocKit.NonNull ReallocPost)) :
    Spec (Host.addrOf k) (Pre 16) (Post 16 8) := by
  intro m hpre
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) 0
  ok_split wA_ok with hcut0 hdi0 hcut1 hdi1 hsi1 hov
  refine walk_then hp wA hwf (by walk_ret) rfl (matchA m) ⟨fun st ⟨hm0, hc, hpc⟩ => ?_,
    fun st ⟨hm1, hc, hpc⟩ => ?_, fun st ⟨hm2, hc, hpc⟩ => .done _ ?_, trivial⟩
  · -- No old block: `malloc`.
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval (EA m) = true := hc.1
    have hfit : fits 16 8 m := fits_iff.mp hc.2.1
    rw [zS_eval] at h1
    have hc0 : capOf m = 0 := by unfold capOf; rw [show reg m .rsi = 0 from h1]; rfl
    refine toCall hp hpre nsz_eval hcut0 hm0 hpc wD wD_ok fun st1 hpc1 hA hr => ?_
    have hdi : (reg st1.data .rdi).toNat = nsz 16 m := by
      rw [hr .rdi (by simp [regs10]), show reg st.data .rdi = _ from hm0.regs .rdi _ hdi0, nsz_eval,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nsz_lt hfit)]
    obtain ⟨hpreM, -⟩ := mallocStep (al := 8) (by decide) hpre hc0 hA hdi (d2 := st1.data)
    refine call_leaf (env := EA m) hpc1 hmal hpreM fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨ho, hcs, hdf⟩ := (mallocStep (al := 8) (by decide) hpre hc0 hA hdi).2 hQ
    exact backE hp hpre hfit hA ho hcs hdf hsp2 hpc2
  · -- The old block: `realloc`.
    have h1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval (EA m) = false := hc.1
    have hfit : fits 16 8 m := fits_iff.mp hc.2.1
    have hc0 : capOf m ≠ 0 := fun h => by
      have e : reg m .rsi = 0 := BitVec.eq_of_toNat_eq (by rw [show (reg m .rsi).toNat = 0 from h]; rfl)
      rw [(zS_eval (EA m) (.reg .rsi)).mpr e] at h1
      exact absurd h1 (by decide)
    refine toCall hp hpre nsz_eval hcut1 hm1 hpc wC wC_ok fun st1 hpc1 hA hr => ?_
    have hdi : reg st1.data .rdi = ptrOf m := by
      rw [hr .rdi (by simp [regs10]), show reg st.data .rdi = _ from hm1.regs .rdi _ hdi1]; rfl
    have hsi : (reg st1.data .rsi).toNat = nsz 16 m := by
      rw [hr .rsi (by simp [regs10]), show reg st.data .rsi = _ from hm1.regs .rsi _ hsi1, nsz_eval,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nsz_lt hfit)]
    obtain ⟨hpreR, -⟩ := reallocStep (al := 8) (by decide) hpre (by decide) hc0 hA hdi hsi (d2 := st1.data)
    refine call_leaf (env := EA m) hpc1 hrl hpreR fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨ho, hcs, hdf⟩ := (reallocStep (al := 8) (by decide) hpre (by decide) hc0 hA hdi hsi).2 hQ
    exact backB hp hpre hfit hA ho hcs hdf hsp2 hpc2
  · -- An invalid layout: `Err(CapacityOverflow)`.
    have h1 : okC3.eval (EA m) = false := hc.1
    exact overflow hpre (fun h => by rw [fits_iff.mpr h] at h1; exact absurd h1 (by decide)) hov hm2 hpc

end

end

end X86.Pilot.FinishGrow3
