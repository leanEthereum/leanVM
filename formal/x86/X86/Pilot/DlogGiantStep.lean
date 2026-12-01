module

public import X86.Pilot.DlogGiant

/-!
# `GPow::dlog`: the giant steps' walks to `get`

`preStep`: `At46` to the head at step 0. `getStep`: the head to `At60`, through `get`.
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg X86.Code.F.Dlog_53c7eb9e
  X86.Pilot.DlogWalks X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **To the giant steps**: from the box's head to the head at step 0, `y = x`. -/
theorem preStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hH : At46 k m st) :
    Eventually (stepX) (At54 k m (boxOf st.data.dmem (selfOf m)) 0 (xOf m)) st := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨fM, fN⟩ := hpre.frame hH.cf.kept
  have hM := hH.mem
  have bM := hM.ok.map
  have bW := hM.ok.nw
  have hBF : Apart (boxOf st.data.dmem (selfOf m)) 40 (F m) 104 := by
    have := hM.aw.b
    unfold Apart at this ⊢
    omega
  have fN' := fN
  have bW' := bW
  have hBF' := hBF
  try unfold NoWrap at fN'
  try unfold NoWrap at bW'
  unfold Apart at hBF'
  let E := Env.ofMachine st.data [(F m, 104), (boxOf st.data.dmem (selfOf m), 40)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hr12 : st.data.regs.get64 .r12 = boxOf st.data.dmem (selfOf m) := hH.r12
  have hm : Match E S46 st.data := by match_auto using [S46] [hH.rsp, hr12]
  ok_split w46_ok with f1 f2 f3 f4 f5 f6 f7 f8
  walk_leaves hp w46 hwf hH.pc hm []
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf f7
  have hl : ∀ o, o + 8 ≤ 40 → E.load 1 o 8 = word st.data.dmem (boxOf st.data.dmem (selfOf m) + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl bM ho
  have hr14 : st.data.regs.get64 .r14 = trunc32 (reg m .rcx) := hH.r14
  refine .done _ ⟨hpc', by rauto [], ?_, ?_, ?_, by rauto [], ?_, ?_, Nat.pos_of_ne_zero (by simp),
    by rw [Nat.sub_zero]; rfl, ⟨hd ▸ hH.cf.words, hm'.df.trans hH.cf.df, hd ▸ hH.cf.kept⟩, hd ▸ hM⟩
  · exact (reg_all hm' f6 (by simp)).trans hr12
  · simp only [reg]
    rw [reg_of hm' f3, hd]
    exact hl 8 (by decide)
  · simp only [reg]
    rw [reg_of hm' f2, hd]
    show E.load 1 16 8 = _
    rw [hl 16 (by decide)]
    unfold mN
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · simp only [reg]
    rw [reg_of hm' f4]
    show BinOp.apply .and .W32 (if CmpOp.apply .ult .W32 (st.data.regs.get64 .r14) (BitVec.ofNat 64 17) = true
      then BitVec.ofNat 64 0 else BinOp.apply .sub .W32 (st.data.regs.get64 .r14) (BitVec.ofNat 64 17))
      (BitVec.ofNat 64 63) = _
    rw [shS_val _ (by rw [hr14]; exact trunc32_lt _), hr14]
    rfl
  · exact (reg_all hm' f6 (by simp)).trans hH.r15

end

end

end X86.Pilot.Dlog
