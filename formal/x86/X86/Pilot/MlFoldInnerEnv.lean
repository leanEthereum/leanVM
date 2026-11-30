module

public import X86.Pilot.MlFoldOuter

/-!
# `multilinear::fold`: the inner loop's environment

A turn at `(p, j)` reads `lo = table[2 width p + j]` (region 1) and `hi = table[2 width p + width + j]` (region 2)
and writes output element `p width + j` (region 3); `stored` is what its two stores leave.
-/

namespace X86.Pilot.MlFold

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_fold
open X86.Pilot.LayerMulAdd (mulE mulP pxor)

@[expose] public section

def loA (m : MachineData) (p j : Nat) : BitVec 64 := tabOf m + BitVec.ofNat 64 (32 * wOf m * p + 16 * j)
def hiA (m : MachineData) (p j : Nat) : BitVec 64 :=
  tabOf m + BitVec.ofNat 64 (32 * wOf m * p + 16 * wOf m + 16 * j)
def outA (m : MachineData) (blk : BitVec 64) (p j : Nat) : BitVec 64 := blk + BitVec.ofNat 64 (16 * (p * wOf m + j))

/-- The products as one atom, `w p`, for `omega`. -/
theorem mulX (w p : Nat) : 32 * w * p = 32 * (w * p) ∧ 2 * w * p = 2 * (w * p) ∧ p * w = w * p :=
  ⟨Nat.mul_assoc _ _ _, Nat.mul_assoc _ _ _, Nat.mul_comm _ _⟩

/-- The pair's rows lie in the table, its row in the capacity. -/
theorem bounds (m : MachineData) {p : Nat} (hp : p < pairsOf m) :
    2 * (wOf m * p) + 2 * wOf m ≤ nOf m ∧ wOf m * p + wOf m ≤ capOf m := by
  have h1 := Nat.mul_le_mul_right (2 * wOf m) (show p + 1 ≤ pairsOf m from hp)
  have h2 : pairsOf m * (2 * wOf m) ≤ nOf m := Nat.div_mul_le_self _ _
  have e : p * (2 * wOf m) = 2 * (wOf m * p) := by rw [Nat.mul_comm, Nat.mul_assoc]
  rw [Nat.succ_mul, e] at h1
  have h3 := row_fits m hp
  rw [Nat.mul_comm p] at h3
  omega

section
variable [AllocModel] [XHost]

/-- The environment of a turn: the frame, `lo`, `hi`, the output element; the challenge the variables. -/
abbrev EI (m d : MachineData) (blk : BitVec 64) (p j : Nat) : Env :=
  Env.ofMachine d [(B m, 152), (loA m p j, 16), (hiA m p j, 16), (outA m blk p j, 16)] (tv m) 0

/-- The capacity is positive inside the loop. -/
theorem cap_pos {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < pairsOf m) : capOf m ≠ 0 := by
  have := bounds m hp
  have := hpre.w1
  omega

/-- The regions' places as numbers. -/
theorem places {k : Nat} {m : MachineData} (hpre : Pre m) {blk : BitVec 64} {p j : Nat} {st : MachineState}
    (hH : IH k m blk p j st) :
    (loA m p j).toNat = (tabOf m).toNat + 32 * (wOf m * p) + 16 * j ∧
    (hiA m p j).toNat = (tabOf m).toNat + 32 * (wOf m * p) + 16 * wOf m + 16 * j ∧
    (outA m blk p j).toNat = blk.toNat + 16 * (wOf m * p) + 16 * j := by
  obtain ⟨b1, b2⟩ := bounds m hH.lp.lt
  obtain ⟨e1, e2, e3⟩ := mulX (wOf m) p
  have hj := hH.jlt
  have t0 := hpre.tNw
  unfold NoWrap at t0
  obtain ⟨-, -, hF, -⟩ := hH.body.heap.h1 (cap_pos hpre hH.lp.lt)
  have f0 := hF.1
  unfold NoWrap at f0
  refine ⟨?_, ?_, ?_⟩
  · unfold loA; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · unfold hiA; rw [toNat_add_ofNat _ _ (by omega)]; omega
  · unfold outA; rw [toNat_add_ofNat _ _ (by omega)]; omega

theorem wf_I {k : Nat} {m : MachineData} (hpre : Pre m) {blk : BitVec 64} {p j : Nat} {st : MachineState}
    (hH : IH k m blk p j st) : (EI m st.data blk p j).WF := by
  have hs := hpre.stk
  have hk := hH.cf.kept
  obtain ⟨b1, b2⟩ := bounds m hH.lp.lt
  obtain ⟨e1, e2, e3⟩ := mulX (wOf m) p
  have hj := hH.jlt
  obtain ⟨hL, hHi, hO⟩ := places hpre hH
  have t0 := hpre.tNw
  have tW := hpre.tW
  have w0 := hs.wNw
  have hR := congrArg BitVec.toNat (r_eq 144 m)
  obtain ⟨hRm, hRn⟩ := hs.frame
  unfold NoWrap at t0 w0 hRn
  unfold Apart at tW
  rw [toNat_add_ofNat _ _ (by omega)] at hR
  obtain ⟨-, -, hF, -⟩ := hH.body.heap.h1 (cap_pos hpre hH.lp.lt)
  have f0 := hF.1
  unfold NoWrap at f0
  have fB := AllocZeroed.fresh_apart hF (by omega) hRm (by decide) hs.frame.2
  have fT := AllocZeroed.fresh_apart hF (by omega) hpre.tMap (by omega) hpre.tNw
  unfold Apart at fB fT
  have hloM : Mapped st.data.dmem (loA m p j) 16 := by
    have := (hpre.tMap.shift (o := 32 * wOf m * p + 16 * j) (n' := 16) (by omega)).of_kept hk
    exact this
  have hhiM : Mapped st.data.dmem (hiA m p j) 16 :=
    (hpre.tMap.shift (o := 32 * wOf m * p + 16 * wOf m + 16 * j) (n' := 16) (by omega)).of_kept hk
  have houtM : Mapped st.data.dmem (outA m blk p j) 16 := hF.2.2.1.shift (by omega)
  refine Env.wf_of ⟨⟨hRm.of_kept hk, hs.frame.2⟩, ⟨hloM, show NoWrap (loA m p j) 16 by unfold NoWrap; omega⟩,
    ⟨hhiM, show NoWrap (hiA m p j) 16 by unfold NoWrap; omega⟩,
    ⟨houtM, show NoWrap (outA m blk p j) 16 by unfold NoWrap; omega⟩, trivial⟩ ?_
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _)))
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> (dsimp only; unfold Apart B; omega)
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> (dsimp only; unfold Apart; omega)
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    dsimp only
    unfold Apart
    omega

theorem match_I {k : Nat} {m : MachineData} {blk : BitVec 64} {p j : Nat} {st : MachineState}
    (hH : IH k m blk p j st) : Match (EI m st.data blk p j) SI st.data := by
  let E := EI m st.data blk p j
  have h0 : Match E (init [152, 16, 16, 16] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨hH.lp.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial
      trivial
      trivial
  have e8 : BitVec.ofInt 64 8 = BitVec.ofNat 64 8 := rfl
  refine ((((((h0.withAlias ?_).withAlias ?_).withAlias ?_).withVReg .mm5
    (hH.lp.v5.trans (cV_eval m E rfl rfl).symm)).withVReg .mm6 (hH.lp.v6.trans (c2V_eval m E rfl rfl).symm)).withVReg
    .mm7 (hH.lp.v7.trans (LayerMulAdd.tV_val E).symm))
  · show BinOp.apply .add .W64 (reg st.data .r12) (reg st.data .rdx) = _
    rw [Env.base_eq (b := loA m p j) (n := 16) rfl, e8, add_eval, hH.lp.r12, hH.rdx, loA, BitVec.add_assoc,
      BitVec.add_assoc, add_nat, add_nat]
    congr 2
    omega
  · show BinOp.apply .add .W64 (reg st.data .r13) (reg st.data .rdx) = _
    rw [Env.base_eq (b := hiA m p j) (n := 16) rfl, e8, add_eval, hH.lp.r13, hH.rdx, hiA, BitVec.add_assoc,
      BitVec.add_assoc, add_nat, add_nat]
    congr 2
    omega
  · show BinOp.apply .add .W64 (reg st.data .rax) (reg st.data .rdx) = _
    rw [Env.base_eq (b := outA m blk p j) (n := 16) rfl, e8, add_eval, hH.rax, hH.rdx, outA, BitVec.add_assoc,
      BitVec.add_assoc, add_nat, add_nat]
    congr 2
    omega

/-- The elements' words in a turn's environment: the table's at the entry. -/
theorem ld_I {k : Nat} {m : MachineData} (hpre : Pre m) {blk : BitVec 64} {p j : Nat} {st : MachineState}
    (hH : IH k m blk p j st) {h : Nat} (hh : h < 2) :
    (EI m st.data blk p j).load 1 (8 * h) 8 = tabW m (2 * wOf m * p + j) h ∧
      (EI m st.data blk p j).load 2 (8 * h) 8 = tabW m (2 * wOf m * p + j + wOf m) h := by
  have hwf := wf_I hpre hH
  obtain ⟨b1, -⟩ := bounds m hH.lp.lt
  obtain ⟨e1, e2, e3⟩ := mulX (wOf m) p
  have hj := hH.jlt
  refine ⟨?_, ?_⟩
  · rw [load_eq (r := 1) rfl (hwf.mapped 1 _ _ rfl) (by omega), loA, BitVec.add_assoc, add_nat]
    rw [← tab_keep hpre hH.body (i := 2 * wOf m * p + j) (h := h) (by omega) hh]
    congr 3
    omega
  · rw [load_eq (r := 2) rfl (hwf.mapped 2 _ _ rfl) (by omega), hiA, BitVec.add_assoc, add_nat]
    rw [← tab_keep hpre hH.body (i := 2 * wOf m * p + j + wOf m) (h := h) (by omega) hh]
    congr 3
    omega

/-- **A turn's stores**: output element `p width + j` is `foldE`. -/
theorem stored {k : Nat} {m : MachineData} (hpre : Pre m) {blk : BitVec 64} {p j : Nat} {st : MachineState}
    (hH : IH k m blk p j st) {S : SState} {d : MachineData} (hm : Match (EI m st.data blk p j) S d)
    (hst : iStores S = true) (hr : S.regions = [152, 16, 16, 16]) :
    word d.dmem (outA m blk p j) = (foldE m (p * wOf m + j)).1 ∧
      word d.dmem (outA m blk p j + BitVec.ofNat 64 8) = (foldE m (p * wOf m + j)).2 := by
  have hwf := wf_I hpre hH
  simp only [iStores, Bool.and_eq_true, beq_iff_eq] at hst
  obtain ⟨h0, h8⟩ := hst
  have hw : ∀ o, o + 8 ≤ 16 → word d.dmem (outA m blk p j + BitVec.ofNat 64 o) =
      (loadSym S.mem 3 o 8).eval (EI m st.data blk p j) := fun o ho =>
    hm.word hwf (r := 3) (sz := 16) (by rw [hr]; rfl) rfl ho
  obtain ⟨l0, h0'⟩ := ld_I hpre hH (h := 0) (by decide)
  obtain ⟨l1, h1'⟩ := ld_I hpre hH (h := 1) (by decide)
  have hrv : ∀ q < 2, ((RV.eval (EI m st.data blk p j)).extractLsb' (64 * q) 64) =
      mulE (t0Of m) (t1Of m) (tabW m (2 * wOf m * p + j) 0 ^^^ tabW m (2 * wOf m * p + j + wOf m) 0)
        (tabW m (2 * wOf m * p + j) 1 ^^^ tabW m (2 * wOf m * p + j + wOf m) 1) q := by
    intro q hq
    rw [rv_lane _ hq, xW, xW]
    simp only [Nat.mul_zero, Nat.mul_one] at l0 h0' l1 h1'
    rw [l0, h0', l1, h1', BitVec.xor_comm (tabW m _ 0), BitVec.xor_comm (tabW m _ 1)]
    rfl
  have hf : foldE m (p * wOf m + j) = interp (t0Of m) (t1Of m) (tabW m (2 * wOf m * p + j) 0)
      (tabW m (2 * wOf m * p + j) 1) (tabW m (2 * wOf m * p + j + wOf m) 0) (tabW m (2 * wOf m * p + j + wOf m) 1) := by
    unfold foldE
    rw [loIx_eq m hH.jlt]
  rw [hf]
  refine ⟨?_, ?_⟩
  · have e := hw 0 (by decide)
    rw [BitVec.add_zero] at e
    rw [e, h0]
    show (RV.eval _).extractLsb' (64 * 0) 64 ^^^ (EI m st.data blk p j).load 1 0 8 = _
    rw [hrv 0 (by decide), show (0 : Nat) = 8 * 0 from rfl, l0]
    exact BitVec.xor_comm _ _
  · rw [hw 8 (by decide), h8]
    show (RV.eval _).extractLsb' (64 * 1) 64 ^^^ (EI m st.data blk p j).load 1 8 8 = _
    rw [hrv 1 (by decide), show (8 : Nat) = 8 * 1 from rfl, l1]
    exact BitVec.xor_comm _ _

end

end

end X86.Pilot.MlFold
