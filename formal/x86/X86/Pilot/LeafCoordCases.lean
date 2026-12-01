module

public import X86.Pilot.LeafCoordEntry

/-!
# `leaf::coord_at`: `Const`, `Col`, and `Sum`'s entry to its loop

`Head k m q cs j`: turn `j` of `Sum(cs)`'s loop, its elements at `q`: R12 the sum of the first `j` values, R13 element
`j`'s address, RBP the count left.
-/

namespace X86.Pilot.LeafCoord

open X86.Sym X86.Code.F.Leaf_coord_at_a248cf66 X86.Pilot.CoordModel X86.Pilot.XmulXAt X86.Cfg

@[expose] public section

variable [XHostV]

structure Head (k : Nat) (m : MachineData) (q : BitVec 64) (cs : List Coord) (j : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 22)
  lt : j < cs.length
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (cs.length - j)
  r12 : st.data.regs.get64 .r12 = sumAt (gpw m) (rowAt m) (baseOf m) 0 (cs.take j)
  r13 : st.data.regs.get64 .r13 = q + BitVec.ofNat 64 (32 * j)
  rbx : st.data.regs.get64 .rbx = rowOf m
  r14 : st.data.regs.get64 .r14 = m.regs.get64 .rdx
  r15 : st.data.regs.get64 .r15 = baseOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  frame : SameOutside m.dmem st.data.dmem (InRange (F m) (nF m))

/-- An entry walk's frame. -/
theorem fr_entry {m : MachineData} (hpre : Pre m) {R' : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hwf : (Env.ofMachine m ((B m, 72) :: R') (fun _ => 0) ret).WF) {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine m ((B m, 72) :: R') (fun _ => 0) ret) S st.data) {lo : Nat}
    (hww : writesWithin S [(0, lo, 64)] = true) : SameOutside m.dmem st.data.dmem (InRange (F m) (nF m)) := by
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  pre_facts hpre
  have hnF : nF m = 64 * dOf m + 168 := rfl
  refine (frR hm hwf hww (r := 0) rfl rfl).mono fun p ⟨q, hq, h1, h2⟩ => ?_
  simp only [List.mem_singleton] at hq
  subst hq
  simp only at h1 h2
  unfold InRange
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  omega

theorem entryConst {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : BitVec 64}
    (htag : TagAt m.dmem (pOf m) 0) (hv : word m.dmem (pOf m + 8#64) = v) :
    Eventually (stepX) (RetV m v) ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre (r := 0)
  have hm : Match (EE m) (SE 0 ".LLeaf_coord_at_a248cf66_1") m := ee_match hpre (t := 0) (by decide) htag
  ok_split wE0_ok with hax hsp hcs hww hr
  walk_leaves hp wE0 hwf rfl hm []
  refine .done _ ?_
  obtain ⟨h1, h2, h3, h4⟩ := exitE hpre hwf hm' hww hcs hsp hpc'
  refine ⟨h1, h2, ?_, h3, h4⟩
  rw [hm'.regs .rax _ hax]
  show (EE m).load 1 8 8 = v
  rw [load_eq (r := 1) rfl hpre.dec.mapped (by decide)]
  exact hv

omit [XHostV] in
/-- `x * 8` as the address offset `8 x`. -/
theorem mul8 (x : BitVec 64) : x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem entryCol {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : BitVec 64}
    (htag : TagAt m.dmem (pOf m) 1) (hv : word m.dmem (pOf m + 8#64) = i) (hi : (i - baseOf m).toNat < lenOf m) :
    Eventually (stepX) (RetV m (rowAt m (i - baseOf m).toNat)) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hkm := kmap hpre (Kept.refl _)
  have hpm := hpre.dec.mapped
  have hjm := hpre.jMap
  pre_facts hpre
  have hnF : nF m = 64 * dOf m + 168 := rfl
  have g5 : Apart (pOf m) 32 (rowOf m) (8 * lenOf m) :=
    apart_of_notIn (by decide) (by omega) hpre.pNw fun i hi => (hpre.top i hi).2.1
  have g6 := hpre.rk
  have g7 := hpre.jk
  have g8 := hpre.jr
  unfold Apart at g3 g4 g5 g6 g7 g8
  generalize hx : (i - baseOf m).toNat = x at hi ⊢
  have hem : Mapped m.dmem (rowOf m + BitVec.ofNat 64 (8 * x)) 8 := hpre.rMap.shift (by omega)
  have hen : (rowOf m + BitVec.ofNat 64 (8 * x)).toNat = (rowOf m).toNat + 8 * x := toNat_add_ofNat _ _ (by omega)
  have hb72 : (B m).toNat + 72 ≤ 2 ^ 64 := by omega
  let E := Env.ofMachine m [(B m, 72), (pOf m, 32), (jtT, 56), (rowOf m + BitVec.ofNat 64 (8 * x), 8)] (fun _ => 0) 0
  have hbp : (pOf m).toNat + 32 ≤ (B m).toNat ∨ (B m).toNat + 72 ≤ (pOf m).toNat := by omega
  have hbj : jtT.toNat + 56 ≤ (B m).toNat ∨ (B m).toNat + 72 ≤ jtT.toNat := by omega
  have hbe : (rowOf m + BitVec.ofNat 64 (8 * x)).toNat + 8 ≤ (B m).toNat ∨
      (B m).toNat + 72 ≤ (rowOf m + BitVec.ofNat 64 (8 * x)).toNat := by omega
  have hwf : E.WF := by
    clear g1 g2 g3 g6 g7 hpre_kNw
    env_auto
  have hl8 : E.load 1 8 8 = i := by rw [load_eq (r := 1) rfl hpm (by decide)]; exact hv
  have hm0 : Match E (init [72, 32, 56, 8] [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)] [(jtL, 2)]) m :=
    match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 64).trans (bk m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  have hm : Match E SE1 m := by
    refine ((hm0.withKnownBytes fun i hi => ?_).withKnownBytes fun i hi => ?_).withAlias ?_
    · rw [Env.base_eq (b := pOf m) (n := 32) rfl, Nat.zero_add]; exact htag i hi
    · have hj8 : Mapped m.dmem (jtT + BitVec.ofNat 64 (8 * 1)) 8 := hpre.jMap.shift (by omega)
      show m.dmem.get? _ = _
      rw [Env.base_eq (b := jtT) (n := 56) rfl, add_ofNat_add, get?_of_word hj8 hi, hpre.jt 1 (by decide)]
      rfl
    · rw [Env.base_eq (b := rowOf m + BitVec.ofNat 64 (8 * x)) (n := 8) rfl]
      show rowOf m + BinOp.apply .mul .W64 (BinOp.apply .sub .W64 (E.load 1 8 8) (baseOf m)) (BitVec.ofNat 64 8) = _
      simp only [BinOp.apply, low_W64, ext_W64, hl8, mul8, ofInt_natLit, add_ofNat_zero, hx]
  ok_split wE1_ok with hax hsp hcs hww hr
  have hsub : (i - m.regs.get64 .rcx).toNat = x := hx
  have hlen : (m.regs.get64 .rdx).toNat = lenOf m := rfl
  walk_leaves hp wE1 hwf rfl hm [hl8, hsub, hlen]
  refine .done _ ?_
  obtain ⟨h1, h2, h3, h4⟩ := exitE hpre hwf hm' hww hcs hsp hpc'
  refine ⟨h1, h2, ?_, h3, h4⟩
  rw [hm'.regs .rax _ hax]
  show E.load 3 0 8 = _
  rw [load_eq (r := 3) rfl hem (by decide), add_ofNat_zero]
  rfl

theorem entrySum {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} {cs : List Coord}
    (htag : TagAt m.dmem (pOf m) 6) (hq : word m.dmem (pOf m + 16#64) = q)
    (hl : word m.dmem (pOf m + 24#64) = BitVec.ofNat 64 cs.length) (hlt : cs.length < 2 ^ 59) :
    Eventually (stepX) (fun st => (cs = [] ∧ RetV m 0 st) ∨ Head k m q cs 0 st) ⟨m, Host.addrOf k⟩ := by
  have hwf := ee_wf hpre (r := 0)
  have hm : Match (EE m) (SE 6 ".LLeaf_coord_at_a248cf66_10") m := ee_match hpre (t := 6) (by decide) htag
  ok_split wE6_ok with hax0 hsp0 hcs0 hww0 hr0 hbp1 h121 h131 hbx1 h141 h151 hsp1 hpu1 hww1 hr1
  have hl24 : (EE m).load 1 24 8 = BitVec.ofNat 64 cs.length := by
    rw [load_eq (r := 1) rfl hpre.dec.mapped (by decide)]; exact hl
  have hl16 : (EE m).load 1 16 8 = q := by rw [load_eq (r := 1) rfl hpre.dec.mapped (by decide)]; exact hq
  walk_leaves hp wE6 hwf rfl hm [hl24]
  · have h0 : cs.length = 0 := by leaf_nat hc [hl24]
    refine .done _ (.inl ⟨List.eq_nil_of_length_eq_zero h0, ?_⟩)
    obtain ⟨h1, h2, h3, h4⟩ := exitE hpre hwf hm' hww0 hcs0 hsp0 hpc'
    exact ⟨h1, h2, (hm'.regs .rax _ hax0).trans rfl, h3, h4⟩
  · have h0 : 0 < cs.length := by leaf_nat hc [hl24]
    refine .done _ (.inr ⟨hpc', h0, (hm'.regs .rbp _ hbp1).trans (by rw [Nat.sub_zero]; exact hl24),
      (hm'.regs .r12 _ h121).trans rfl, (hm'.regs .r13 _ h131).trans (by rw [Nat.mul_zero, add_ofNat_zero]; exact hl16),
      (hm'.regs .rbx _ hbx1).trans rfl, (hm'.regs .r14 _ h141).trans rfl, (hm'.regs .r15 _ h151).trans rfl,
      (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 8), cf_entry hpre hm' hpu1 hr1, fr_entry hpre hwf hm' hww1⟩)

end

end X86.Pilot.LeafCoord
