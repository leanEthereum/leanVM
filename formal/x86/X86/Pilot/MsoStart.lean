module

public import X86.Pilot.MsoFix

/-!
# `multilinear::stack_offsets`: back from `vec![0; n]` to the passes' head

`fromB` (`wB`): the head for `n = 0`, else the first size's read (`At14`); `fromC` (`wC`): the head for `n = 1`, else
the maximum's loop (`MH`); `mturn` (`wM`): a turn of it. `toHead`: from the entry to the head at level 0, index 0.
-/

namespace X86.Pilot.Mso

open X86.Sym X86.Cfg X86.Code.F.Multilinear_stack_offsets_1bbfae70 X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.ZeroedKit

@[expose] public section

theorem endEq (a r : BitVec 64) {c : Nat} (hc : r.toNat = c) :
    BinOp.apply .add .W64 a (BinOp.apply .mul .W64 r (BitVec.ofNat 64 8)) = a + BitVec.ofNat 64 (8 * c) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, hc, Width.bits, Nat.reducePow]
  omega

theorem mxS_eval [Labels] {E : Env} {a b : BitVec 64} (ha : E.regs .rax = a) (hb : E.load 1 8 8 = b) :
    mxS.eval E = if b.toNat < a.toNat then a else b := by
  show (if (!(CmpOp.apply .ult .W64 (E.regs .rax) (E.load 1 8 8)) && !(CmpOp.apply .eq .W64 (E.regs .rax)
    (E.load 1 8 8))) = true then E.regs .rax else E.load 1 8 8) = _
  rw [ha, hb]
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq]
  by_cases h1 : b.toNat < a.toNat
  · have hc : ¬a.toNat < b.toNat ∧ ¬a = b := ⟨by omega, fun e => by rw [e] at h1; omega⟩
    simp only [hc, h1, not_false_eq_true, and_self, ↓reduceIte]
  · have hc : ¬(¬a.toNat < b.toNat ∧ ¬a = b) := fun ⟨h2, h3⟩ => h3 (BitVec.eq_of_toNat_eq (by omega))
    simp only [hc, h1, ↓reduceIte]

theorem maxTo_one (s : Nat → BitVec 64) : maxTo s 1 = s 0 := by
  simp [maxTo]

/-- `(8 n - 8) >> 3`. -/
theorem rcxEq (r : BitVec 64) (h1 : 1 ≤ r.toNat) (h8 : 8 * r.toNat ≤ 9223372036854775800) :
    BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608)
      (BinOp.apply .mul .W64 r (BitVec.ofNat 64 8))) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (r.toNat - 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_W64]
  apply BitVec.eq_of_toNat_eq
  rw [show (BitVec.ofNat 64 3).toNat % 64 = 3 from rfl,
    show (BitVec.ofNat 64 18446744073709551608 + r * BitVec.ofNat 64 8).ushiftRight 3 =
      (BitVec.ofNat 64 18446744073709551608 + r * BitVec.ofNat 64 8) >>> 3 from rfl,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

section
variable [AllocModel]

variable [XHostV]

theorem Fix.walk0 {m : MachineData} (h : Pre m) {q : BitVec 64} {d : MachineData} (hx : Fix m q d)
    {R : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {d' : MachineData}
    (hm : Match (Env.ofMachine d R (fun _ => 0) ret) S d') (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    (hw : writesWithin S [] = true) (hsp : rspOf d' = rspOf d) (hbx : reg d' .rbx = reg d .rbx)
    (h14 : reg d' .r14 = reg d .r14) (hcs : ∀ r ∈ [Reg64.rbp, .r13], reg d' r = reg d r) :
    Fix m q d' ∧ SameOutside d.dmem d'.dmem (fun _ => False) := by
  have hf : SameOutside d.dmem d'.dmem (fun _ => False) :=
    (hm.sameOutside_within hwf hw).mono fun a ⟨p, hp, _⟩ => absurd hp List.not_mem_nil
  exact ⟨hx.mem h (hf.mono fun _ h => h.elim) (hm.kept hwf) hm.df hsp hbx h14 hcs, hf⟩


/-- The head at level 0, index 0, from the first pass's registers. -/
theorem ih0 {k : Nat} {m : MachineData} {q : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 44))
    (hfx : Fix m q st.data) (hrax : reg st.data .rax = maxTo (sOf m) (nOf m)) (hrcx : reg st.data .rcx = 0)
    (hrdx : reg st.data .rdx = szP m + BitVec.ofNat 64 (8 * nOf m)) (hrsi : reg st.data .rsi = q)
    (hrdi : reg st.data .rdi = reg m .rdx) (hr8 : reg st.data .r8 = 1#64)
    (hr9 : reg st.data .r9 = pow2 (maxTo (sOf m) (nOf m))) (hr10 : reg st.data .r10 = 0)
    (hr12 : reg st.data .r12 = szP m) (hz : ∀ t < nOf m, word st.data.dmem (q + BitVec.ofNat 64 (8 * t)) = 0) :
    IH k m q 0 0 44 st := by
  have hl : lvOf m 0 = maxTo (sOf m) (nOf m) := by simp [lvOf, mxOf, mxN]
  exact ⟨hpc, Nat.zero_le _, Nat.zero_le _, hfx, hrax.trans hl.symm, hrcx, hrdx, hrsi, hrdi, hr8,
    by rw [hl]; exact hr9, hr10, by rw [hr12]; exact (BitVec.add_zero _).symm, hz⟩

/-- At the first size's read (14), `n ≠ 0`. -/
structure At14 (k : Nat) (m : MachineData) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 14)
  fix : Fix m q st.data
  r15 : reg st.data .r15 = reg m .rdx
  zero : ∀ t < nOf m, word st.data.dmem (q + BitVec.ofNat 64 (8 * t)) = 0
  n0 : nOf m ≠ 0

theorem fromB {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {q : BitVec 64} {st : MachineState}
    (hB : AtB k m q st) : Eventually (stepX) (fun st' => IH k m q 0 0 44 st' ∨ At14 k m q st') st := by
  have hx := hB.fix
  obtain ⟨hFm, -, -⟩ := fixMap h hx
  have hFn := (frameMap h).2
  let E := Env.ofMachine st.data [(F m, 72)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SB st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hx.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl : ∀ o, o + 8 ≤ 72 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl hFm ho
  ok_split wB0_ok with ax cx dx si di sp r8 r9 r10 r12 kk ww
  ok_split wB1_ok with sp1 kk1 ww1
  refine walk_then hp wB hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn : (reg m .rdx).toNat = 0 := by leaf_nat hc [hB.r15]
    have hn' : nOf m = 0 := hn
    have hreg : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], reg st'.data r = reg st.data r := fun r hr => reg_all hm' kk hr
    obtain ⟨hfx', hf⟩ := hx.walk0 h hm' hwf ww ((reg_of hm' sp).trans (by rw [hx.rsp]; exact eval_ptr rfl 8))
      (hreg .rbx (by simp)) (hreg .r14 (by simp)) fun r hr => hreg r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
    refine ih0 hpc' hfx' ((reg_of hm' ax).trans (by rw [hn']; rfl)) (reg_of hm' cx) ?_ ((reg_of hm' si).trans
      ((hl 16 (by decide)).trans hx.w16)) ((reg_of hm' di).trans ((hl 24 (by decide)).trans hx.w24))
      (reg_of hm' r8) ((reg_of hm' r9).trans (by rw [hn']; rfl)) (reg_of hm' r10) ((reg_of hm' r12).trans hx.r14)
      fun t ht => absurd ht (by omega)
    refine (reg_of hm' dx).trans ?_
    show BinOp.apply .add .W64 (reg st.data .r14) (BinOp.apply .mul .W64 (reg st.data .r15) (BitVec.ofNat 64 8)) = _
    rw [endEq _ _ (c := nOf m) (by rw [hB.r15]; rfl), hx.r14]
  · have hn : (reg m .rdx).toNat ≠ 0 := by
      intro h0
      have : (reg m .rdx).toNat ≠ 0 := by leaf_nat hc [hB.r15]
      exact this h0
    have hreg : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg st'.data r = reg st.data r :=
      fun r hr => reg_all hm' kk1 hr
    obtain ⟨hfx', hf⟩ := hx.walk0 h hm' hwf ww1 ((reg_of hm' sp1).trans (by rw [hx.rsp]; exact eval_ptr rfl 8))
      (hreg .rbx (by simp)) (hreg .r14 (by simp)) fun r hr => hreg r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
    exact ⟨hpc', hfx', (hreg .r15 (by simp)).trans hB.r15, fun t ht => (hf.word fun _ _ h => h).trans (hB.zero t ht),
      hn⟩

end

end

end X86.Pilot.Mso
