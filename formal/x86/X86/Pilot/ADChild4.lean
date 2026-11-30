module

public import X86.Pilot.ADChild3
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s children: past a claim

From 135 (`step135`): the child's second claim (back to 110), or past it the cells' count rounded up to a rate: with
no padding the next child (77, `C1`) or the cells observed (158, `C2`); else the padding's loop at 145 (`L145 z`, `z`
zeros absorbed).
-/

namespace X86.Pilot.ADChild

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims
open X86.Pilot.SampleVecModel

@[expose] public section

/-- The zeros that pad `n` cells to a whole rate of four. -/
def padN (n : Nat) : Nat := (4 - n % 4) % 4

/-- The cells' count rounded up to a rate, as the binary masks it. -/
theorem mask_eq (v : Nat) (h : v < 41) : BinOp.apply .and .W64 (BitVec.ofNat 64 (2 * v + 7))
    (BitVec.ofNat 64 18446744073709551612) = BitVec.ofNat 64 (2 * v + 4 + padN (2 * v + 4)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  have h1 : 2 * v + 7 < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega : 2 * v + 7 < 100) (by decide)
  have h2 : 2 * v + 4 + padN (2 * v + 4) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by unfold padN; omega : 2 * v + 4 + padN (2 * v + 4) < 100) (by decide)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show 18446744073709551612 % 2 ^ 64 = 2 ^ 64 - 2 ^ 2 by simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceSub],
    Nat.mod_eq_of_lt h1, X86.Pilot.Memcpy.land_mask _ 2 h1 (by decide), Nat.mod_eq_of_lt h2]
  unfold padN
  omega

/-- The children's test: the next child is the last's end. -/
theorem condI [Labels] (E : Env) {i n : Nat} (hn : n < 2 ^ 32) (hi : i < n)
    (h16 : E.load 0 16 8 = BitVec.ofNat 64 i) (h32 : E.load 0 32 8 = BitVec.ofNat 64 n) {b : Bool}
    (h : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.load 0 16 8) (.lit 1)) (.load 0 32 8))).eval E = b) :
    b = !decide (i + 1 = n) := by
  simp only [SBool.eval, Sym.eval, h16, h32, addN, eqN, BitVec.toNat_ofNat] at h
  rw [← h, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The claims' test: the next claim is the child's end. -/
theorem condE [Labels] (E : Env) {p : BitVec 64} {a b : Nat} (ha : 40 * a < 2 ^ 64) (hb : 40 * b < 2 ^ 64)
    (h13 : E.regs .r13 = p + BitVec.ofNat 64 (40 * a)) (h8 : E.load 0 8 8 = p + BitVec.ofNat 64 (40 * b))
    {bb : Bool} (h : (SBool.not (.cmp .eq .W64 (.reg .r13) (.load 0 8 8))).eval E = bb) : bb = !decide (a = b) := by
  simp only [SBool.eval, Sym.eval, h13, h8, eqN] at h
  have e : (p + BitVec.ofNat 64 (40 * a)).toNat = (p + BitVec.ofNat 64 (40 * b)).toNat ↔ a = b := by
    rw [BitVec.toNat_inj, BitVec.add_right_inj]
    constructor
    · intro h'
      have := congrArg BitVec.toNat h'
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      omega
    · intro h'
      rw [h']
  rw [← h]
  simp only [e]

/-- The rounding's test: no padding. -/
theorem condM [Labels] (E : Env) {v : Nat} (h1 : 17 ≤ v) (h2 : v ≤ 40) (h15 : E.regs .r15 = BitVec.ofNat 64 v)
    (h12 : E.regs .r12 = BitVec.ofNat 64 (2 + 1 * (v + 1))) {b : Bool}
    (h : (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.reg .r12)) (.lit 1))
      (.bin .and .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.reg .r12)) (.lit 4))
        (.lit 18446744073709551612)))).eval E = b) : b = decide (padN (2 * v + 4) = 0) := by
  simp only [SBool.eval, Sym.eval, h15, h12, addN] at h
  rw [show v + (2 + 1 * (v + 1)) + 1 = 2 * v + 4 by omega, show v + (2 + 1 * (v + 1)) + 4 = 2 * v + 7 by omega,
    mask_eq v (by omega), ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h
  have hp : padN (2 * v + 4) < 4 := by unfold padN; omega
  rw [← h, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  by_cases h0 : padN (2 * v + 4) = 0
  · simp [h0]
  · have : 2 * v + 4 < 2 * v + 4 + padN (2 * v + 4) := by omega
    simp [h0, this]

/-- The rounding's remainder: `2^64` less the padding. -/
theorem sub_pad [Labels] {v : Nat} (h1 : 17 ≤ v) (h2 : v ≤ 40) :
    BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 v)
      (BitVec.ofNat 64 (2 + 1 * (v + 1)))) (BitVec.ofNat 64 1)) (BinOp.apply .and .W64 (BinOp.apply .add .W64
        (BinOp.apply .add .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 (2 + 1 * (v + 1)))) (BitVec.ofNat 64 4))
          (BitVec.ofNat 64 18446744073709551612)) =
      BitVec.ofNat 64 (18446744073709551616 - padN (2 * v + 4)) := by
  rw [addN, addN, addN, show v + (2 + 1 * (v + 1)) + 1 = 2 * v + 4 by omega,
    show v + (2 + 1 * (v + 1)) + 4 = 2 * v + 7 by omega, mask_eq v (by omega)]
  have hp : padN (2 * v + 4) < 4 := by unfold padN; omega
  have h1 : 2 * v + 4 < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega : 2 * v + 4 < 100) (by decide)
  have h2 : 2 * v + 4 + padN (2 * v + 4) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by omega : 2 * v + 4 + padN (2 * v + 4) < 100) (by decide)
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt h2, show 2 ^ 64 - (2 * v + 4 + padN (2 * v + 4)) + (2 * v + 4) =
      18446744073709551616 - padN (2 * v + 4) by simp only [Nat.reducePow]; omega]

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- Child `i`'s cells before the padding: `2 vars + 4`. -/
theorem len_childX (hpre : Pre K Kc m) {i : Nat} (hi : i < npi m) : (childX (inOf m) i).length = 2 * vars m + 4 := by
  have h0 := hpre.ptLen (2 * i) (c_lt hpre hi (j := 0) (by decide))
  have h1 := hpre.ptLen (2 * i + 1) (c_lt hpre hi (j := 1) (by decide))
  simp only [childX, List.length_append, List.length_cons, List.length_nil, pt_len, h0, h1]
  omega

/-- The cells through child `i`, padded. -/
theorem cells_next (hpre : Pre K Kc m) {i : Nat} (hi : i < npi m) :
    cellsTo (inOf m) i ++ childX (inOf m) i ++ List.replicate (padN (2 * vars m + 4)) 0 =
      cellsTo (inOf m) (i + 1) := by
  rw [cellsTo_succ, childC_eq, pad, len_childX hpre hi, List.append_assoc]
  rfl

/-- **Past child `i` at 77**: the next child. -/
theorem exit77 {k : Nat} {i : Nat} {st : MachineState} (hC : CB K m i st) (hpc : st.pc = Host.addrOf (k + 77))
    (hlt : i + 1 < npi m) (hax : st.data.regs.get64 .rax = BitVec.ofNat 64 (i + 1))
    (hfs : FsAt m st.data.dmem (obsAll (f0 (inOf m)) (cellsTo (inOf m) (i + 1)))) : C1 k K m (i + 1) st :=
  ⟨hpc, hC.bd, hlt, hax, hC.r14, hC.ws, hfs, hC.hp, hC.sm⟩

/-- **Past the last child, at 158**: the cells observed. -/
theorem exit158 {k : Nat} {i : Nat} {st : MachineState} (hC : CB K m i st) (hpc : st.pc = Host.addrOf (k + 158))
    (he : i + 1 = npi m) (hfs : FsAt m st.data.dmem (obsAll (f0 (inOf m)) (cellsTo (inOf m) (i + 1)))) :
    C2 k K m st := by
  refine ⟨hpc, hC.bd, fun p hp => hC.ws p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)), ?_, hC.hp, hC.sm⟩
  show FsAt m _ (obsAll (f0 (inOf m)) (cells (inOf m)))
  rw [cells_eq, inOf_npi, ← he]
  exact hfs

/-- **The padding's loop** (145), `z` zeros absorbed. -/
structure L145 (k K : Nat) (m : MachineData) (i z : Nat) (st : MachineState) : Prop extends CB K m i st where
  pc : st.pc = Host.addrOf (k + 145)
  w8 : word st.data.dmem (fa m 8) = BitVec.ofNat 64 i
  zl : z < padN (2 * vars m + 4)
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (18446744073709551616 - (padN (2 * vars m + 4) - z))
  fs : FsAt m st.data.dmem (obsAll (f0 (inOf m)) (cellsTo (inOf m) i ++ childX (inOf m) i ++ List.replicate z 0))

/-- The child loop's loads at a point. -/
theorem loads_cb (hpre : Pre K Kc m) {i : Nat} {st : MachineState} (hC : CB K m i st)
    (hw8 : word st.data.dmem (fa m 8) = BitVec.ofNat 64 i) (ret : BitVec 64) :
    (Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) ret).load 0 16 8 = BitVec.ofNat 64 i ∧
      (Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) ret).load 0 32 8 = BitVec.ofNat 64 (npi m) := by
  have hR := r0_map hpre hC.bd.ko
  refine ⟨?_, ?_⟩
  · rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 8) rfl]
    exact hw8
  · rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 24) rfl]
    exact hC.ws (24, BitVec.ofNat 64 (npi m)) (by simp only [List.mem_cons, true_or, or_true])

/-- **Past a claim** (135 to 110, 77, 158 or 145). -/
theorem step135 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {i j : Nat} {st : MachineState}
    (hA : A135 k K m i j st) :
    Eventually stepX (fun st' => (j = 0 ∧ L110 k K m i 1 st') ∨ C1 k K m (i + 1) st' ∨ C2 k K m st' ∨
      (j = 1 ∧ L145 k K m i 0 st')) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, -, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 496 := hA.r14.trans (r0_fa m rfl).symm
  have hm : Match E S135 st.data := by match_with using [S135] [hrsp, hr14] []
  obtain ⟨h16, h32⟩ := loads_cb hpre hA.toCB hA.w8 (Host.addrOf (k + 135)).toBitVec
  have h8 : E.load 0 8 8 = clP m + BitVec.ofNat 64 (40 * (2 * i + 2)) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 0) rfl]
    exact hA.w0
  have hlt := hA.lt
  have hlt2 := hA.lt2
  have hn32 := hpre.n32
  have v17 := hpre.v17
  have v40 := hpre.v40
  have hcE : ∀ {bb : Bool}, (SBool.not (.cmp .eq .W64 (.reg .r13) (.load 0 8 8))).eval E = bb →
      bb = !decide (2 * i + j + 1 = 2 * i + 2) := fun h => condE E (by omega) (by omega) hA.r13 h8 h
  ok_split w135_ok with k0 bx0 sp0 r120 r140 mem0 rg0 k1 ax1 bx1 sp1 r141 mem1 rg1 k2 ax2 bx2 sp2 r142 mem2 rg2
  ok_split w135_r12 with r122
  walk_open hp w135 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the second claim
    have hj : j = 0 := by have := hcE hc1.1; exact Decidable.byContradiction fun h => by simp at this; omega
    subst hj
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    refine .done _ (.inl ⟨rfl, cb_keep hpre hA.toCB (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
      (by rw [hd]; exact Kept.refl _) hm1.df ((reg_of hm1 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m)))
      ((reg_of hm1 r140).trans ((eval_ptr rfl 496).trans hr14.symm)), hpc1, by decide, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hd]; exact hA.w8
    · rw [hd]; exact hA.w0
    · rw [reg_of hm1 bx0]; exact hA.r13
    · rw [reg_of hm1 r120]
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r12))
        (BitVec.ofNat 64 1) = _
      rw [hA.r15, hA.r12, addN, addN]
      congr 1
      omega
    · rw [hd]; exact hA.fs
  all_goals
    have hj : j = 1 := by
      have := hcE (by first | exact hc1.2.2.1 | exact hc1.2.1)
      exact Decidable.byContradiction fun h => by simp at this; omega
    subst hj
    have hd : st1.data.dmem = st.data.dmem := by first | exact hm1.dmem_eq hwf mem1 | exact hm1.dmem_eq hwf mem2
    have hcM := fun {bb : Bool} h => condM (b := bb) E v17 v40 hA.r15 hA.r12 h
  · -- no padding, the next child
    have hpad : padN (2 * vars m + 4) = 0 := by simpa using (hcM hc1.2.1).symm
    have hcI := condI E hn32 hlt h16 h32 hc1.1
    have hn : i + 1 ≠ npi m := fun h => by simp [h] at hcI
    refine .done _ (.inr (.inl (exit77 (cb_keep hpre hA.toCB (X := fun _ => False) (fun q _ => by rw [hd])
      (fun _ h => h.elim) (by rw [hd]; exact Kept.refl _) hm1.df
      ((reg_of hm1 sp1).trans ((eval_ptr rfl 8).trans (r0_8 m)))
      ((reg_of hm1 r141).trans ((eval_ptr rfl 496).trans hr14.symm))) hpc1 (by omega) ?_ ?_)))
    · rw [reg_of hm1 ax1]
      show BinOp.apply .add .W64 (E.load 0 16 8) (BitVec.ofNat 64 1) = _
      rw [h16, addN]
    · rw [hd, ← cells_next hpre hlt, hpad, List.replicate_zero, List.append_nil, childX_eq, ← List.append_assoc]
      exact hA.fs
  · -- no padding, the last child
    have hpad : padN (2 * vars m + 4) = 0 := by simpa using (hcM hc1.2.1).symm
    have hcI := condI E hn32 hlt h16 h32 hc1.1
    have he : i + 1 = npi m := Decidable.byContradiction fun h => by simp [h] at hcI
    refine .done _ (.inr (.inr (.inl (exit158 (cb_keep hpre hA.toCB (X := fun _ => False) (fun q _ => by rw [hd])
      (fun _ h => h.elim) (by rw [hd]; exact Kept.refl _) hm1.df
      ((reg_of hm1 sp1).trans ((eval_ptr rfl 8).trans (r0_8 m)))
      ((reg_of hm1 r141).trans ((eval_ptr rfl 496).trans hr14.symm))) hpc1 he ?_))))
    rw [hd, ← cells_next hpre hlt, hpad, List.replicate_zero, List.append_nil, childX_eq, ← List.append_assoc]
    exact hA.fs
  · -- the padding
    have hpad : padN (2 * vars m + 4) ≠ 0 := by
      have := hcM hc1.1
      exact fun h => by simp [h] at this
    refine .done _ (.inr (.inr (.inr ⟨rfl, cb_keep hpre hA.toCB (X := fun _ => False) (fun q _ => by rw [hd])
      (fun _ h => h.elim) (by rw [hd]; exact Kept.refl _) hm1.df
      ((reg_of hm1 sp2).trans ((eval_ptr rfl 8).trans (r0_8 m)))
      ((reg_of hm1 r142).trans ((eval_ptr rfl 496).trans hr14.symm)), hpc1, ?_, by omega, ?_, ?_⟩)))
    · rw [hd]; exact hA.w8
    · rw [reg_of hm1 r122, Nat.sub_zero]
      show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r15)
        (st.data.regs.get64 .r12)) (BitVec.ofNat 64 1)) (BinOp.apply .and .W64 (BinOp.apply .add .W64
          (BinOp.apply .add .W64 (st.data.regs.get64 .r15) (st.data.regs.get64 .r12)) (BitVec.ofNat 64 4))
            (BitVec.ofNat 64 18446744073709551612)) = _
      rw [hA.r15, hA.r12]
      exact sub_pad v17 v40
    · rw [hd, List.replicate_zero, List.append_nil, childX_eq, ← List.append_assoc]
      exact hA.fs

end

end

end X86.Pilot.ADChild
