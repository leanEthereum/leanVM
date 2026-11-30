module

public import X86.Pilot.NewCall0SSteps13
public import X86.Pilot.NewCall0SKit5
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a digit hint's `malloc`

`s1038`: hint `g`'s two words loaded from the digits' vector (R12, R15), then `malloc(16)`.
-/

namespace X86.Pilot.NewCall0SSteps14

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model X86.Pilot.ADCallees
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit5 X86.Pilot.NewCall0SKit6
  X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SSteps7 X86.Pilot.NewCall0SSteps13 X86.Pilot.NewCall0W4

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

theorem dg_wz (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (WZ m lim))
    {o : Nat} {e : List UInt8} (hl : offLim o 64 lim = true) (h : DgAt d (SP m + BitVec.ofNat 64 o) e) :
    DgAt d' (SP m + BitVec.ofNat 64 o) e := fun j hj => (hf _ (off_wz hpre hl j hj)).trans (h j hj)

variable [XHost]

/-- **`PK` through a change** inside `WZ` missing its words and bytes, keeping RBP. -/
theorem pk_wz (hpre : Pre m) {l : Nat} {d d' : MachineData} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d.dmem d'.dmem (WZ m lim)) (hl : pkLim lim = true) (h : PK m i l d)
    (rbp : d'.regs.get64 .rbp = d.regs.get64 .rbp) : PK m i l d' := by
  simp only [pkLim, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨⟨hw, h16⟩, h72⟩, h88⟩, h144⟩, h784⟩, h1216⟩ := hl
  have hw' := fun o (ho : o ∈ [56, 64, 80, 128, 248, 424, 440, 448, 456]) => List.all_eq_true.mp hw o ho
  exact ⟨⟨h.lf.lt, h.lf.ok, ws_wz hpre hf h.lf.ws (by simp [hw']), by rw [bytes_wz hpre hf h784]; exact h.lf.sg⟩,
    ⟨by rw [bytes_wz hpre hf h16]; exact h.kf.tr, by rw [bytes_wz hpre hf h72]; exact h.kf.ly,
      by rw [bytes_wz hpre hf h88]; exact h.kf.lf, ws_wz hpre hf h.kf.ws (by simp [hw'])⟩,
    h.cw, ws_wz hpre hf h.ws (by simp [hw']), by rw [bytes_wz hpre hf h144]; exact h.leaf,
    dg_wz hpre hf h1216 h.dg, rbp.trans h.rbp⟩

/-- **Hint `g`'s `malloc`** (1038 to 1043). -/
theorem s1038 {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") MallocPre (MallocKit.NonNull MallocPost)) : S1038 k := by
  intro m hpre _ i d0 ⟨l, g⟩ st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hg : g < 22 := hX.gk.lt
  have fb := hX.gk.blk
  have hcap := hX.gk.cap
  have hn16 : 16 * g + 16 ≤ (word st.data.dmem (SP m + BitVec.ofNat 64 24)).toNat * 16 := by omega
  have fnw := fb.nw
  unfold NoWrap at fnw
  have hB : st.data.regs.get64 .rbx = st.data.regs.get64 .r13 + BitVec.ofNat 64 (16 * g) := hX.gk.rbx
  have hBn : (st.data.regs.get64 .rbx).toNat = (st.data.regs.get64 .r13).toNat + 16 * g := by
    rw [hB, toNat_add_ofNat _ _ (by omega)]
  have hmB : Mapped st.data.dmem (st.data.regs.get64 .rbx) 16 := by
    rw [hB]
    exact NewCall0SBytes.mapped_shift fb.map hn16
  have hnB : NoWrap (st.data.regs.get64 .rbx) 16 := by
    unfold NoWrap
    omega
  have hfrB : ∀ j < 16, d0.get? (st.data.regs.get64 .rbx + BitVec.ofNat 64 j) = none := fun j hj => by
    rw [hB, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fb.fresh _ (by omega)
  have aRB : Apart (R m) 3392 (st.data.regs.get64 .rbx) 16 := by
    have h := apart_fresh (by decide) (by decide) hnB hfrB
      (part_ok (z_d0 hpre hX.sh.sb) hpre.kNw (Kept.refl _) (b := R m) (n := 3392) (by omega) (by omega)).1
    unfold Apart at h ⊢
    omega
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rbx, 16)] (fun _ => 0)
    (Host.addrOf (k + 1043)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmR, hnR⟩, ⟨hmB, hnB⟩, trivial⟩ (List.pairwise_pair.mpr aRB)
  have hm : Match E S1038 st.data := by
    have h0 : Match E (init [3392, 16] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      ?_
    rw [Env.base_eq (b := st.data.regs.get64 .rbx) (n := 16) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    rfl
  ok_split w1038_ok with kp di sp r12 r15 ra ww rg
  walk_open hp w1038 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have e1 : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], st1.data.regs.get64 r = st.data.regs.get64 r := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    all_goals exact reg_all hm1 kp (by simp)
  refine mal_call (n := 16) hpre hX.sh hf1 (fun q hq => stk_wy hpre (by decide) (by decide) hq) hk1 hm1.df
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) (by decide) (by rw [reg_of hm1 di]; rfl) hmal hpc1
    fun st2 hpc2 _ hsh2 hblk hcs hfr2 hfrH hlv2 hsep hbl2 hfr1 => ?_
  have hf2 : SameOutside st1.data.dmem st2.data.dmem (WZ m []) := fun q hq =>
    hfr2 q (Nat.le_of_not_lt fun h => hq (.inr (.inl h))) (Nat.lt_of_not_le fun h => hq (.inr (.inr h)))
  have hfA : SameOutside st.data.dmem st2.data.dmem (WZ m [(0, 8, 16)]) :=
    (hf1.trans hf2).mono fun q hq => by
      rcases hq with hq | hq
      · exact wz_of_wy (by simp) hq
      · rcases hq with ⟨p, hp, -⟩ | hq
        · simp at hp
        · exact .inr hq
  have e2 : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14], st2.data.regs.get64 r = st.data.regs.get64 r := by
    intro r hr'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    all_goals exact (hcs _ rfl).trans (e1 _ (by simp))
  have e13 := e2 .r13 (by simp)
  have hblkB : ∀ j < (word st.data.dmem (SP m + BitVec.ofNat 64 24)).toNat * 16,
      st2.data.dmem.get? (st.data.regs.get64 .r13 + BitVec.ofNat 64 j) =
        st.data.dmem.get? (st.data.regs.get64 .r13 + BitVec.ofNat 64 j) := fun j hj => by
    have hq1 := fresh_walk hpre hX.sh.sb hf1 (by decide) (fb.fresh j hj)
    rw [hfrH _ (by rw [hq1]; exact fb.map j hj) (not_in_of_apart fb.nw base_nw fb.rg hj) (fb.fresh j hj), hq1]
  have hwB : ∀ o, o + 8 ≤ 16 → word st2.data.dmem (st.data.regs.get64 .rbx + BitVec.ofNat 64 o) =
      word st.data.dmem (st.data.regs.get64 .rbx + BitVec.ofNat 64 o) := fun o ho => word_congr fun j hj => by
    rw [hB, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact hblkB _ (by omega)
  have hm13 : (st1.data.dmem.get? (st.data.regs.get64 .r13)).isSome := by
    have := hk1 _ (fb.map 0 fb.pos)
    rwa [BitVec.add_zero] at this
  refine .done _ ⟨hpc2, hsh2, ⟨pk_wz hpre hfA (by decide) hX.gk.pk (e2 .rbp (by simp)), hg,
    by rw [word_wz hpre hfA (by decide)]; exact hcap, ?_, ?_, by rw [e2 .r14 (by simp), e13]; exact hX.gk.r14,
    by rw [e2 .rbx (by simp), e13]; exact hX.gk.rbx⟩, ?_, ?_, hblk, hsep, ?_, ?_⟩
  · rw [e13, ← hX.gk.els]
    refine List.map_congr_left fun t ht => word128_congr fun j hj => ?_
    have := List.mem_range.mp ht
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hblkB _ (by omega)
  · rw [e13, word_wz hpre hfA (by decide)]
    exact ⟨fb.pos, fb.nw, fun j hj => by rw [hblkB j hj]; exact fb.map j hj, fb.rg, fb.fresh,
      by rw [hlv2 _ hm13, congrFun (live_walk hpre hf1 (by decide)) _]; exact fb.lv⟩
  · rw [hcs .r12 rfl, reg_of hm1 r12, e2 .rbx (by simp)]
    show E.load 1 0 8 = _
    rw [load_eq (r := 1) rfl hmB (by decide), ← hwB 0 (by decide), BitVec.add_zero]
  · rw [hcs .r15 rfl, reg_of hm1 r15, e2 .rbx (by simp)]
    show E.load 1 8 8 = _
    rw [load_eq (r := 1) rfl hmB (by decide), ← hwB 8 (by decide)]
  · intro x hx hx0
    rw [hbl2] at hx
    rw [e13, word_wz hpre hfA (by decide)]
    exact hX.db x hx hx0
  · rw [e13, word_wz hpre hfA (by decide)]
    exact NewCall0XKit.apart_fresh (by decide) (by omega) hblk.2.nw hfr1 fun j hj => hk1 _ (fb.map j hj)

end

end X86.Pilot.NewCall0SSteps14
