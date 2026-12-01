module

public import X86.Pilot.ExecGrowGrow
public meta import X86.Code.F.Grow_f4b3744c
public meta import X86.Sym

/-!
# `cpu::execute::Mem::grow`: the fill done to the store

The walk `wE` from the fill done: the page's vector to its slot on the stack, the capacity test, `grow_one` when
full; both sides reach `St36`.
-/

namespace X86.Pilot.ExecGrow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.GrowKit
  X86.Pilot.ExecPages X86.Pilot.ExecGrowWalks X86.Code.F.Grow_f4b3744c

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The capacity test**: the store's point, through `grow_one` when full. -/
theorem capTest {k : Nat} (hp : Placed code k)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24)) {m : MachineData} (hpre : Pre m)
    {h : DataMem} {p : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 29))
    (hF : Fl m h p 65536 st.data) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 36) ∧ St36 m h p st'.data) st := by
  have g := geo hpre
  obtain ⟨hF0, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := geo hpre
  have hh := hF.hh
  obtain ⟨hFm0, hFn⟩ := frameH hpre hh
  have hFm : Mapped st.data.dmem (F m) 96 := hFm0.of_kept hF.kept
  have hMm : Mapped st.data.dmem (MOf m) 24 := (hh.mM.of_kept hF.kept).mono (by decide)
  have hal : (F m).toNat % 16 = 0 := by omega
  have hrsp := hF.fx.rsp
  have hr14 : reg st.data .r14 = MOf m := hF.fx.r14
  let E := Env.ofMachine st.data [(F m, 96), (MOf m, 24)] (fun _ => 0) (Host.addrOf (k + 36)).toBitVec
  have hFM : Apart (F m) 96 (MOf m) 24 := by unfold Apart; exec_omega
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hMm, hpre.mN.mono (n' := 24) (by decide)⟩, trivial⟩ (by simp [E, hFM])
  have hm : Match E SE st.data := by match_auto using [SE] [hrsp, hr14]
  ok_split wE_ok with hcs0 hsp0 hw32 hw24 hw16 hww0 hr0 hcs1 hdi1 hsp1 hret1 hw32' hw24' hw16' hww1 hr1
  -- the header at the test is the head's
  have hX := hF.ext
  have hw : ∀ o, o + 8 ≤ 24 → word st.data.dmem (MOf m + BitVec.ofNat 64 o) = word h (MOf m + BitVec.ofNat 64 o) :=
    fun o ho => ext_word hX (hh.mM.shift (by omega)) fun i hi hx => by
      rcases hx with hx | hx
      · revert hx; exec_range
      · revert hx; exec_range
  have hcapE : E.load 1 0 8 = BitVec.ofNat 64 (capAt h (MOf m)) := by
    rw [load_eq (r := 1) rfl hMm (by decide), BitVec.add_zero]
    have := hw 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold capAt
    rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (lenAt h (MOf m)) := hF.r15
  have hcapB := hh.pg.cap
  have hlB := hh.pg.len
  have hl48 : E.load 0 48 8 = p := by
    rw [load_eq (r := 0) rfl hFm (by decide)]
    exact hF.loc (48, p) (by simp)
  have hl40 : E.load 0 40 8 = BitVec.ofNat 64 65536 := by
    rw [load_eq (r := 0) rfl hFm (by decide)]
    exact hF.loc (40, _) (by simp)
  walk_leaves hp wE hwf hpc hm []
  · -- room in the array
    have hne : lenAt h (MOf m) ≠ capAt h (MOf m) := by leaf_nat hc [hcapE, hr15]
    have hW8 : ∀ o, o + 8 ≤ 96 → word st'.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym wE.S0.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 96) (by rw [hr0]; rfl) rfl ho
    refine .done _ ⟨hpc', noGrow hpre hF (hm'.kept hwf) (hm'.sameOutside_range hwf hww0 (r := 0) (sz := 96) rfl
      (hFn.mono (by decide)) (by decide)) (fun q hq => reg_cs hm' hcs0 hq)
      ((reg_of hm' hsp0).trans (eval_ptr rfl 16)) hm'.df (fun q hq => ?_) hne⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact (hW8 16 (by decide)).trans (by rw [hw16]; exact hl40)
    · exact (hW8 24 (by decide)).trans (by rw [hw24]; exact hl48)
    · exact (hW8 32 (by decide)).trans (by rw [hw32]; rfl)
  · -- full: `grow_one`
    have hfull : lenAt h (MOf m) = capAt h (MOf m) := by leaf_nat hc [hcapE, hr15]
    have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (F m + BitVec.ofNat 64 8) (40 - 8)) :=
      hm'.sameOutside_range hwf hww1 (r := 0) (sz := 96) rfl (hFn.mono (by decide)) (by decide)
    have hcs : ∀ q, calleeSaved q = true → reg st'.data q = reg st.data q := fun q hq => reg_cs hm' hcs1 hq
    have hsp1' : rspOf st'.data = F m + BitVec.ofNat 64 8 := (reg_of hm' hsp1).trans (eval_ptr rfl 8)
    have hW8 : ∀ o, o + 8 ≤ 96 → word st'.data.dmem (F m + BitVec.ofNat 64 o) =
        (loadSym wE.S1.mem 0 o 8).eval E := fun o ho => hm'.word hwf (r := 0) (sz := 96) (by rw [hr1]; rfl) rfl ho
    have pF : Apart p 1572864 (F m) 96 := apart_fresh hF.nw (by decide) (by decide) hF.fresh hFm0
    have pnw := hF.nw
    unfold Apart at pF
    unfold NoWrap at pnw
    have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx => by
      revert hx; exec_range
    have hA : AtCall m h p st'.data := by
      refine ⟨by rw [hcs _ rfl]; exact hF.fx.rbx, by rw [hcs _ rfl]; exact hF.fx.r14,
        by rw [hcs _ rfl]; exact hF.fx.rbp, by rw [hcs _ rfl]; exact hF.fx.r12, by rw [hcs _ rfl]; exact hF.fx.r13,
        by rw [hcs _ rfl]; exact hF.r15, ?_, fun q hq => ?_, hm'.df.trans hF.fx.df, hF.lt, hh, hF.p0, hF.nw,
        hF.fresh, hF.pG, fun i hi => ?_, by rw [hlv]; exact hF.lp, ?_, hF.kept.trans hk1, fun o ho => ?_,
        fun q hq => by rw [hlv]; exact hF.lq q hq⟩
      · exact hF.fx.words.keep hf1 fun q hq i hi hx => by
          have ho : 64 ≤ q.1 ∧ q.1 ≤ 88 := by
            simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl <;> simp
          revert hx
          exec_range
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact (hW8 16 (by decide)).trans (by rw [hw16']; exact hl40)
        · exact (hW8 24 (by decide)).trans (by rw [hw24']; exact hl48)
        · exact (hW8 32 (by decide)).trans (by rw [hw32']; rfl)
      · rw [hf1 _ fun hx => by revert hx; exec_range]
        exact hF.zero i (by omega)
      · exact (hF.ext.trans (Ext.of_same hf1)).mono fun q hx _ => by
          rcases hx with hx | hx
          · exact hx
          · exact .inr (fInW hpre (by decide) hx)
      · refine (hf1.word fun i hi hx => ?_).trans (hw o ho)
        revert hx
        exec_range
    exact call_leaf (env := E) hpc' hg (callPre hpre hA (reg_of hm' hdi1 |>.trans hr14) hsp1'
      (hm'.df.trans (hF.fx.df.trans hpre.stk.df)) hfull) fun st2 hpc2 hsp2 hq =>
      .done _ ⟨hpc2, afterGrow hpre hA (reg_of hm' hdi1 |>.trans hr14) hsp1' hfull hsp2 hq⟩

end

end X86.Pilot.ExecGrow
