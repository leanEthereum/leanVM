module

public import X86.Pilot.NC4BodySteps6
public import X86.Pilot.NC4BodySteps2
public import X86.Pilot.NC4Steps2
public import X86.Pilot.EmbedRun

/-!
# `skip::sums`' fold body (`New_call_4`), stage 2: `embed_run`

Run `q`'s head (144) to `embed_run(block, js[q], extended[q])` and back (153, `qstep`): its precondition from the
body's (`er_pre`, the tables kept by `tabs_keep`), its packs as `emb`.
-/

namespace X86.Pilot.NC4BodySteps7

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4Steps2 X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyWalks2
open X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2 X86.Pilot.NC4BodySteps6

@[expose] public section

/-- A position's value as a number. -/
theorem js_toNat {r z q : Nat} (hr : r < 5) (hz : z < 8) (hq : q < 5) :
    (BitVec.ofNat 64 (jsN r z q)).toNat = jsN r z q := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by unfold jsN; omega)

/-- A frame pointer at a run's offset. -/
theorem ptr_q [Labels] {E : Env} {b : BitVec 64} {sz : Nat} (h : E.regions[0]? = some (b, sz)) (a q : Nat) :
    (Sym.ptr 0 ((a : Int) + 10368 * (q : Int))).eval E = b + BitVec.ofNat 64 (a + 10368 * q) := by
  rw [show (a : Int) + 10368 * (q : Int) = ((a + 10368 * q : Nat) : Int) by omega]
  exact eval_ptr h _

section
variable [XHostV]

theorem t0_mem : (EmbedRun.t0A, 32) ∈ EmbedRun.allTabs := List.mem_cons_self
theorem tab_mem {i : Nat} (hi : i < 16) :
    (EmbedRun.tabA i, (EmbedRunModel.tabB.getD i []).length) ∈ EmbedRun.allTabs :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

/-- **The tables kept** in memory the body reaches. -/
theorem tabs_keep {m : MachineData} (hpre : Pre m) (hb : BP2 m) {i : Nat} (hi : i ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Wr m i)) :
    BytesAt d EmbedRun.t0A EmbedRunModel.t0B ∧
      ∀ l < 16, BytesAt d (EmbedRun.tabA l) (EmbedRunModel.tabB.getD l []) := by
  refine ⟨fun o ho => (rdB hpre hi hf (hb.tNw _ t0_mem) (hb.tK _ t0_mem) (hb.tO _ t0_mem) (o := o) ?_).trans
    (hb.tAt o ho), fun l hl o ho => (rdB hpre hi hf (hb.tNw _ (tab_mem hl)) (hb.tK _ (tab_mem hl))
    (hb.tO _ (tab_mem hl)) (o := o) ho).trans (hb.tabAt l hl o ho)⟩
  exact Nat.lt_of_lt_of_eq ho rfl

/-- **`embed_run`'s precondition** at run `q` of step `z` of row `r`. -/
theorem er_pre {m : MachineData} (hpre : Pre m) (hb : BP2 m) {i j r z q : Nat} (ht : TP2 m j) (hi : i ≤ eOf m)
    {d : MachineData} (hf : SameOutside m.dmem d.dmem (Wr m i)) (hk : Kept m.dmem d.dmem)
    (hr : r < 5) (hz : z < 8) (hq : q < 5) (hdi : d.regs.get64 .rdi = blkT m j)
    (hsi : d.regs.get64 .rsi = BitVec.ofNat 64 (jsN r z q))
    (hdx : d.regs.get64 .rdx = F m + BitVec.ofNat 64 (6752 + 10368 * q))
    (hsp : rspOf d = F m + BitVec.ofNat 64 24) (hdf : d.df = false) : EmbedRun.Pre d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hjs : jsN r z q ≤ 1592 := by unfold jsN; omega
  have hj : EmbedRun.jOf d = jsN r z q := by
    unfold EmbedRun.jOf; rw [hsi]; exact js_toNat hr hz hq
  have bN := ht.bNw
  have bK := ht.bK
  unfold NoWrap at bN
  unfold Apart at bK
  have hsl : (EmbedRun.slice d).toNat = (blkT m j).toNat + 64 * jsN r z q := by
    unfold EmbedRun.slice EmbedRun.P; rw [hdi, hj, toNat_add_ofNat _ _ (by omega)]
  have hoa : (EmbedRun.outA d).toNat = (F m).toNat + (6752 + 10368 * q) := by
    unfold EmbedRun.outA; rw [hdx, f_add hpre (by omega)]
  have hsp' : (rspOf d).toNat = (F m).toNat + 24 := by rw [hsp, f_add hpre (by omega)]
  have hT : (EmbedRun.T d).toNat = (F m).toNat - 1776 := by
    unfold EmbedRun.T; rw [BitVec.toNat_sub, hsp', BitVec.toNat_ofNat]; omega
  have hmT : Mapped d.dmem (T0 m) 93896 := hpre.kMap.of_kept hk
  have hmB : Mapped d.dmem (blkT m j) 102400 := ht.bMap.of_kept hk
  obtain ⟨tA, tB⟩ := tabs_keep hpre hb hi hf
  have tab : ∀ e ∈ EmbedRun.allTabs, Apart e.1 e.2 (EmbedRun.slice d) 512 ∧ Apart e.1 e.2 (EmbedRun.outA d) 2048 ∧
      Apart e.1 e.2 (EmbedRun.T d) 1808 := fun e he => by
    have h1 := hb.tK e he
    have h2 := ht.bT e he
    unfold Apart at h1 h2 ⊢
    rw [hsl, hoa, hT]
    omega
  exact ⟨by rw [hj]; omega, mapped_sub hmB (by rw [NoWrap]; omega) (by rw [hsl]; omega) (by rw [hsl]; omega),
    by rw [NoWrap, hsl]; omega,
    mapped_sub hmT (by rw [NoWrap]; omega) (by rw [hoa]; omega) (by rw [hoa]; omega), by rw [NoWrap, hoa]; omega,
    by rw [hsp']; omega, mapped_sub hmT (by rw [NoWrap]; omega) (by rw [hT]; omega) (by rw [hT]; omega),
    by rw [NoWrap, hT]; omega, by unfold Apart; rw [hsl, hoa]; omega, by unfold Apart; rw [hsl, hT]; omega,
    by unfold Apart; rw [hoa, hT]; omega, tA, tB, hb.tNw, hb.tAp, tab, hb.al0, hb.al15, hb.al16, hdf⟩

omit [XHostV] in
/-- `embed_run`'s writes at run `q`, as frame bytes. -/
theorem erw {m : MachineData} (hpre : Pre m) {q : Nat} (hq : q < 5) {d : MachineData}
    (hdx : d.regs.get64 .rdx = F m + BitVec.ofNat 64 (6752 + 10368 * q))
    (hsp : rspOf d = F m + BitVec.ofNat 64 24) {p : BitVec 64} (h : EmbedRun.Wr d p) :
    (F m).toNat + 6752 + 10368 * q ≤ p.toNat ∧ p.toNat < (F m).toNat + 6752 + 10368 * q + 2048 ∨
      (F m).toNat - 1776 ≤ p.toNat ∧ p.toNat < (F m).toNat + 24 := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hoa : (EmbedRun.outA d).toNat = (F m).toNat + (6752 + 10368 * q) := by
    unfold EmbedRun.outA; rw [hdx, f_add hpre (by omega)]
  have hsp' : (rspOf d).toNat = (F m).toNat + 24 := by rw [hsp, f_add hpre (by omega)]
  have hT : (EmbedRun.T d).toNat = (F m).toNat - 1776 := by
    unfold EmbedRun.T; rw [BitVec.toNat_sub, hsp', BitVec.toNat_ofNat]; omega
  rcases h with h | h
  · rw [inRange_iff (by rw [hoa]; omega), hoa] at h; omega
  · rw [inRange_iff (by rw [hT]; omega), hT] at h; omega

/-- A block word in memory the body reaches. -/
theorem blk_word {m : MachineData} (hpre : Pre m) {i j : Nat} (ht : TP2 m j) (hi : i ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Wr m i)) {a b : Nat} (hab : a + b + 8 ≤ 102400) :
    word d (blkT m j + BitVec.ofNat 64 a + BitVec.ofNat 64 b) =
      word m.dmem (blkT m j + BitVec.ofNat 64 a + BitVec.ofNat 64 b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact rdW hpre hi hf ht.bNw ht.bK ht.bO hab

/-- **Run `q`**: from its head to `embed_run` and back. -/
theorem qstep {k : Nat} (hp : Placed code k) (her : Spec (Labels.label erL) EmbedRun.Pre EmbedRun.Post) {c : Cf}
    {m : MachineData} (hpre : Pre m) (hb : BP2 m) {i j r z q : Nat} (ht : TP2 m j) {ra : Nat → Nat → BitVec 64}
    (st : MachineState) (hH : H144 k c m i j r z q ra st) :
    Eventually (stepX) (C153 k c m i j r z q ra) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hR := hH.rz
  have hK := hR.kz
  have hI := hK.bk.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  have hq := hH.lq
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  obtain ⟨lf, hfe, hE⟩ := wQ_some hq
  unfold qLeaf at hE
  ok_split hE with hstop hreg hcall hdi hsi hdx h14 h15 hbx hkp hww
  unfold callOk at hcall
  ok_split hcall with hsp hbp
  unfold kp at hkp
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 153)).toBitVec
  have hwf : E.WF := by env_auto
  have hr := hR.lr
  have hz := hR.lz
  have hbx0 : st.data.regs.get64 .rbx = (Sym.ptr 0 (8736 + 10368 * (q : Int))).eval E := by
    rw [hH.rbx]; exact (ptr_q (E := E) rfl 8736 q).symm
  have hm : Match E (SQ q) st.data := by match_auto using [SQ, fr] [hI.rsp, hI.fx.rbp, hH.r15, hbx0]
  refine walk_then hp hfe hwf ⟨by simp only [hstop]; rfl, trivial⟩ hH.pc hm ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  rw [hstop] at hpc3
  have hf3 := frW hm3 hwf hww (m := m) (sz := 92032) rfl (by decide)
  have hk3 := hm3.kept hwf
  have hsp3 : rspOf st3.data = F m + BitVec.ofNat 64 24 := by reg_auto []
  have hrbp3 : st3.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by reg_auto [hI.fx.rbp]
  have hD3 := dn_keep hpre hle hI.dn hf3 (limF_lo g1 (by decide))
  have hF3 := fx_keep hpre hI.fx hf3 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
    hrbp3 hm3.df hk3
  have hdi3 : st3.data.regs.get64 .rdi = blkT m j := by
    rw [reg_of hm3 hdi, show (Sym.load 0 136 8).eval E = E.load 0 136 8 from rfl, load_eq rfl hmF (by decide)]
    exact hK.w136
  have hsi3 : st3.data.regs.get64 .rsi = BitVec.ofNat 64 (jsN r z q) := by
    rw [reg_of hm3 hsi, show (Sym.load 0 (160 + 8 * q) 8).eval E = E.load 0 (160 + 8 * q) 8 from rfl,
      load_eq rfl hmF (by omega)]
    exact hR.pos q hq
  have hdx3 : st3.data.regs.get64 .rdx = F m + BitVec.ofNat 64 (6752 + 10368 * q) := by
    rw [reg_of hm3 hdx]; exact ptr_q (E := E) rfl 6752 q
  have hdf3 : st3.data.df = false := hm3.df.trans (hI.fx.cf.df.trans hpre.df)
  have hP := er_pre hpre hb ht hle hD3.frame (hk.trans hk3) hR.lr hR.lz hq hdi3 hsi3 hdx3 hsp3 hdf3
  refine CallFrame.step (env := E) hF3.cf hpc3 her hP (fun d' hq' => ⟨hq'.2.1, hq'.2.2⟩)
    (ws_avoid hpre fun p hp => by have := erw hpre hq hdx3 hsp3 hp; unfold Lo; omega)
    fun st4 hpc4 hsp4 hq4 hcf4 hcs4 => .done _ ?_
  have hX : ∀ p, (limF m [(0, 24, 32)] p ∨ EmbedRun.Wr st3.data p) →
      (F m).toNat + 6752 + 10368 * q ≤ p.toNat ∧ p.toNat < (F m).toNat + 6752 + 10368 * q + 2048 ∨
        (F m).toNat - 1776 ≤ p.toNat ∧ p.toNat < (F m).toNat + 32 := fun p hp => by
    rcases hp with ⟨q', hq', a, b⟩ | hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      subst hq'
      simp only at a b
      omega
    · have := erw hpre hq hdx3 hsp3 hp; omega
  have hf4 : SameOutside st.data.dmem st4.data.dmem (fun p => limF m [(0, 24, 32)] p ∨ EmbedRun.Wr st3.data p) :=
    (hf3.trans hq4.2.1).mono fun _ h => h
  have hk4 : Kept st.data.dmem st4.data.dmem := hk3.trans hq4.2.2.2.1
  have hR4 := rz_keep hpre hR hf4 (fun p hp => by have := hX p hp; unfold Rw Kw Bw Lo Cs; omega)
    (rsp_back hsp3 hsp4) (by rw [hcs4 .r12 rfl]; reg_auto [hI.r12]) (by rw [hcs4 .rbp rfl]; exact hrbp3)
    (hcf4.df.trans hI.fx.cf.df.symm) hk4 (by rw [hcs4 .r13 rfl]; reg_auto [])
  refine ⟨hpc4, hR4, hq, by rw [hcs4 .r15 rfl]; reg_auto [hH.r15],
    by rw [hcs4 .rbx rfl, reg_of hm3 hbx]; exact ptr_q (E := E) rfl 8736 q,
    by rw [hcs4 .r14 rfl, reg_of hm3 h14]; exact ptr_q (E := E) rfl 6752 q, fun q' hq' n hn x hx => ?_,
    fun n hn x hx => ?_⟩
  · have htn : NC4BodyModel2.tern n ≤ 121 := by unfold NC4BodyModel2.tern; omega
    rw [fw_keep hpre hf4 (by omega) fun p hp => by have := hX p hp; omega]
    exact hH.ext q' hq' n hn x hx
  · have h1 := hq4.1 (n / 4) (by omega) (n % 4) (Nat.mod_lt _ (by decide)) x hx
    rw [show 4 * (n / 4) + n % 4 = n from Nat.div_add_mod n 4] at h1
    unfold EmbedRun.outA at h1
    rw [hdx3, BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    unfold fw
    rw [show 6752 + 10368 * q + 64 * n + 8 * x = 6752 + 10368 * q + (64 * n + 8 * x) by omega, h1]
    unfold EmbedRun.posW EmbedRun.slice EmbedRun.P EmbedRun.jOf emb
    rw [hdi3, hsi3, js_toNat hr hz hq, blk_word hpre ht hle hD3.frame (by unfold jsN; omega)]

end

end

end X86.Pilot.NC4BodySteps7
