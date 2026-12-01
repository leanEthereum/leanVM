module

public import X86.Pilot.LeafCoordCases

/-!
# `leaf::coord_at`: the last product (`wM`), and a return from inside the function

`AtM k m v x`: at 82, XMM0's low lane `v`, R12 the row index `x`: the return gives `v · row[x]`.
-/

namespace X86.Pilot.LeafCoord

open X86.Sym X86.Code.F.Leaf_coord_at_a248cf66 X86.Pilot.CoordModel X86.Pilot.XmulXAt X86.Cfg

@[expose] public section

/-- A 64-bit value in a vector register's low lane, the rest zero. -/
def vec4 (v : BitVec 64) : BitVec 512 :=
  ((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ v)).zeroExtend 512

variable [XHostV]

structure AtM (k : Nat) (m : MachineData) (v : BitVec 64) (x : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 82)
  xlt : x < lenOf m
  mm0 : st.data.zmms.get512 .mm0 = vec4 v
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 x
  rbx : st.data.regs.get64 .rbx = rowOf m
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  frame : SameOutside m.dmem st.data.dmem (InRange (F m) (nF m))

/-- A word off the stack, kept. -/
theorem keepF {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hf : SameOutside d d' (InRange (F m) (nF m)))
    {a : BitVec 64} (ha : a.toNat + 8 ≤ (F m).toNat ∨ (F m).toNat + nF m ≤ a.toNat) (hnw : a.toNat + 8 ≤ 2 ^ 64) :
    word d' a = word d a :=
  keepW hf hnw fun p hp => by
    rw [inRange_iff (hpre.kNw.mono (by omega))] at hp
    omega

/-- A return from a walk inside the function: no writes, the pushes popped. -/
theorem exitM {m : MachineData} (hpre : Pre m) {d : MachineData} {R' : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} (hwf : (Env.ofMachine d ((B m, 72) :: R') vars 0).WF) (hcf : CallFrame m (B m) (ws m) d)
    (hfr : SameOutside m.dmem d.dmem (InRange (F m) (nF m))) {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d ((B m, 72) :: R') vars 0) S st.data) (hmem : S.mem = [])
    (hsp : S.reg .rsp = some (.ptr 0 72)) (hpo : popsOk S 0 pushes = true)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval (Env.ofMachine d ((B m, 72) :: R') vars 0))) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ SameOutside m.dmem st.data.dmem (InRange (F m) (nF m)) ∧
      Saved m st.data := by
  have hd : st.data.dmem = d.dmem := hm.dmem_eq hwf hmem
  have hkm : Mapped d.dmem (B m) 72 := kmap hpre hcf.kept
  refine ⟨exit_ret (r := 0) rfl hkm (o := 64) (by decide) (hcf.word_at (by simp [ws])) hpc,
    exit_rsp hm rfl hsp (k := 72) (by rw [← bk m, BitVec.add_assoc]; congr 1), hd ▸ hfr,
    exit_saved hm rfl hkm hpo (fun p hp => ?_) (fun q hq hn => absurd ?_ hn), hd ▸ hcf.kept, hm.df.trans hcf.df⟩
  · simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hcf.word_at (by simp [ws])⟩
  · have h := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushes]

theorem mStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {v : BitVec 64} {x : Nat}
    {st : MachineState} (h : AtM k m v x st) :
    Eventually (stepX) (RetV m (mulF64 v (rowAt m x))) st := by
  obtain ⟨g1, g2, -, -⟩ := geo hpre
  have hkm := kmap hpre h.cf.kept
  pre_facts hpre
  have hnF : nF m = 64 * dOf m + 168 := rfl
  have g6 := hpre.rk
  unfold Apart at g6
  have hxl := h.xlt
  have hx64 : x < 2 ^ 64 := Nat.lt_of_lt_of_le hxl (Nat.le_of_lt (m.regs.get64 .rdx).isLt)
  have hem : Mapped st.data.dmem (rowOf m + BitVec.ofNat 64 (8 * x)) 8 :=
    (hpre.rMap.shift (by omega)).of_kept h.cf.kept
  have hen : (rowOf m + BitVec.ofNat 64 (8 * x)).toNat = (rowOf m).toNat + 8 * x := toNat_add_ofNat _ _ (by omega)
  have hbe : (rowOf m + BitVec.ofNat 64 (8 * x)).toNat + 8 ≤ (B m).toNat ∨
      (B m).toNat + 72 ≤ (rowOf m + BitVec.ofNat 64 (8 * x)).toNat := by omega
  have hb72 : (B m).toNat + 72 ≤ 2 ^ 64 := by omega
  let E := Env.ofMachine st.data [(B m, 72), (rowOf m + BitVec.ofNat 64 (8 * x), 8)] (fun _ => v) 0
  have hwf : E.WF := by
    clear g1 g2 g6 hpre_kNw
    env_auto
  have h0 : Match E (init [72, 8] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SM st.data := by
    refine (h0.withAlias ?_).withVReg .mm0 h.mm0
    rw [Env.base_eq (b := rowOf m + BitVec.ofNat 64 (8 * x)) (n := 8) rfl]
    show st.data.regs.get64 .rbx + BinOp.apply .mul .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 8) = _
    simp only [BinOp.apply, low_W64, ext_W64, h.rbx, h.r12, mul8, ofInt_natLit, add_ofNat_zero, lt64 hx64]
  ok_split wM_ok with hax hsp hpo hmem hr
  walk_leaves hp wM hwf h.pc hm []
  refine .done _ ?_
  obtain ⟨h1, h2, h3, h4⟩ := exitM hpre hwf h.cf h.frame hm' hmem hsp hpo hpc'
  refine ⟨h1, h2, ?_, h3, h4⟩
  rw [hm'.regs .rax _ hax, redT_eval]
  show mulF64 v (E.load 1 0 8) = _
  rw [load_eq (r := 1) rfl hem (by decide), add_ofNat_zero, keepF hpre h.frame (by omega) (by omega)]
  rfl

end

end X86.Pilot.LeafCoord
