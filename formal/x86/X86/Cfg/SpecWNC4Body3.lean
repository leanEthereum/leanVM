module

public import X86.Cfg.SpecWNC4Body2
public import X86.Cfg.SpecWNC4WWAll
public import X86.Pilot.NC4BodySteps11

/-!
# `skip::sums`' fold body, every step's writes confined: the runs' `memcpy` and the turns
-/

namespace X86.Pilot.NC4BodySteps9

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4Steps2 X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyModel3
open X86.Pilot.NC4BodyWalks3 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps6

@[expose] public section

section
variable [XHostV]

/-- **The weights' runs**: from 190 to 251, the runs at frame 288. -/
theorem wstepW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
  {c : Cf}
    {m : MachineData} (hpre : Pre m) (hb : BP3 m) {i j r z : Nat} {ra : Nat → Nat → BitVec 64} (st : MachineState)
    (hH : H190 k c m i j r z ra st) : Eventually (X86.wstep (Wt m)) (H251 k c m i j r z ra) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hR := hH.rz
  have hI := hR.kz.bk.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  have hr := hR.lr
  have hz := hR.lz
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmT : Mapped st.data.dmem (T0 m) 93896 := hpre.kMap.of_kept hk
  have hmW : Mapped st.data.dmem (wdP m) 25600 := hb.wMap.of_kept hk
  have wN := hb.wNw
  have wK := hb.wK
  rw [NoWrap] at hnF hnS wN
  unfold Apart at wK
  pre_facts hpre
  obtain ⟨lv, hlv, hall⟩ := wW_some hr hz
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56), (wdP m, 25600)] (fun _ => 0)
    (Host.addrOf (k + 251)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E (SW r z) st.data := by
    have h0 : Match E (init [92032, 56, 25600] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.r13, .ptr 2 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 32).symm,
        hI.fx.rbp.trans (eval_ptr rfl 40).symm,
        hR.kz.r13.trans ((eval_ptr (r := 2) rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by apply align_nat rfl; omega)).withKnownWords fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    have hx5 := List.mem_range.mp hx
    have hfo : (F m + BitVec.ofNat 64 (160 + 8 * x)).toNat = (F m).toNat + (160 + 8 * x) := f_add hpre (by omega)
    exact ⟨rfl, F m, 92032, rfl, mapped_sub hmF (by rw [NoWrap]; omega) (by rw [hfo]; omega) (by rw [hfo]; omega),
      hR.pos x hx5⟩
  refine walk_casesW hp hlv hwf (fun lf hlf => by rw [(hall lf hlf).1]; rfl)
    (fun lf hlf => mem_of_allOf
      (allWithin_box (r := 0) (lo := 0) (hi := 92032) hlv (wW_w hr hz) rfl (by decide) (covF hpre)) hlf) hH.pc hm
    fun lf hlf st1 ⟨hm1, hc1, hpc1⟩ => ?_
  have hgood : wLeaf r z lf = true := by
    rcases (hall lf hlf).2 with hgood | ⟨p, hp', hp2, hpf⟩
    · exact hgood
    · have h1 := hc1.of_mem (c := p.1) (b := true) (by rw [← hp2]; exact hp')
      rw [isFlagZ_false E hpf] at h1
      exact absurd h1 Bool.false_ne_true
  rw [(hall lf hlf).1] at hpc1
  unfold wLeaf at hgood
  ok_split hgood with hstop hreg hcall hdi hsi hdx hbx hkp h13 hvals hww
  unfold callOk at hcall
  ok_split hcall with hsp hbp
  unfold kp at hkp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 92032) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := by
    rw [reg_of hm1 hbp, hI.fx.rbp]; exact eval_ptr rfl 40
  have hsp1 : rspOf st1.data = F m + BitVec.ofNat 64 24 := by
    rw [← rsp_fold, reg_of hm1 hsp]; exact eval_ptr rfl 24
  have hF1 := fx_keep hpre hI.fx hf1 (fun p hp => ⟨limF_lo g1 (by decide) p hp, limF_cs (by decide) (by decide) p hp⟩)
    hrbp1 hm1.df hk1
  have hdst : Memcpy.dst st1.data = F m + BitVec.ofNat 64 288 := by
    unfold Memcpy.dst reg; rw [reg_of hm1 hdi]; exact eval_ptr rfl 288
  have hsrc : Memcpy.src st1.data = F m + BitVec.ofNat 64 928 := by
    unfold Memcpy.src reg; rw [reg_of hm1 hsi]; exact eval_ptr rfl 928
  have hlen : Memcpy.len st1.data = 640 := by
    unfold Memcpy.len reg; rw [reg_of hm1 hdx]; rfl
  have hzone : Memcpy.zone st1.data = F m + BitVec.ofNat 64 24 - BitVec.ofNat 64 40 := by
    unfold Memcpy.zone; rw [hsp1]
  have hdf1 : st1.data.df = false := hm1.df.trans (hI.fx.cf.df.trans hpre.df)
  have hP : Memcpy.Pre st1.data := by
    have hz := zoneP hpre
    pre_auto hk1 [hdst, hsrc, hlen, hzone, hsp1]
    all_goals first
      | exact (mapped_sub hmT (by rw [NoWrap]; omega) (by rw [hz]; omega) (by rw [hz]; omega)).of_kept hk1
      | (rw [NoWrap, hz]; omega)
      | (rw [Apart, hz, f_add hpre (by decide)]; omega)
      | (rw [Apart, f_add hpre (by decide), f_add hpre (by decide)]; omega)
      | (rw [f_add hpre (by decide)]; omega)
  have hX : ∀ p, InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p →
      Lo m p ∧ Cs m p := fun p h => callX hpre (a := 288) (n := 640) (by decide) (by decide)
    (by rwa [hdst, hlen, hzone] at h)
  have hXn : ∀ p, InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p →
      (F m).toNat + 288 ≤ p.toNat ∧ p.toNat < (F m).toNat + 928 ∨
        (F m).toNat - 16 ≤ p.toNat ∧ p.toNat < (F m).toNat + 24 := fun p h => by
    have hz := zoneP hpre
    rw [hdst, hlen, hzone] at h
    rcases h with h | h
    · rw [inRange_iff (by rw [f_add hpre (by omega)]; omega), f_add hpre (by omega)] at h; omega
    · rw [inRange_iff (by rw [hz]; omega), hz] at h; omega
  refine CallFrame.stepW (env := E) hF1.cf hpc1 hmc hP (fun p h => loW hpre (hX p h).1)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩)
    (ws_avoid hpre fun p hp => (hX p hp).1) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hlim : ∀ p, limF m [(0, 24, 32), (0, 144, 160), (0, 224, 264), (0, 288, 416), (0, 928, 1568)] p →
      (F m).toNat + 24 ≤ p.toNat ∧ p.toNat < (F m).toNat + 32 ∨
        (F m).toNat + 144 ≤ p.toNat ∧ p.toNat < (F m).toNat + 160 ∨
        (F m).toNat + 224 ≤ p.toNat ∧ p.toNat < (F m).toNat + 264 ∨
        (F m).toNat + 288 ≤ p.toNat ∧ p.toNat < (F m).toNat + 1568 := by
    rintro p ⟨q, hq, a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only at a b <;> omega
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun p =>
      limF m [(0, 24, 32), (0, 144, 160), (0, 224, 264), (0, 288, 416), (0, 928, 1568)] p ∨
        (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p)) :=
    (hf1.trans hq.2.2.1).mono fun _ h => h
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hq.2.2.2.2.1
  have hXa : ∀ p, (limF m [(0, 24, 32), (0, 144, 160), (0, 224, 264), (0, 288, 416), (0, 928, 1568)] p ∨
      (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p)) →
      (F m).toNat - 16 ≤ p.toNat ∧ p.toNat < (F m).toNat + 32 ∨
        (F m).toNat + 144 ≤ p.toNat ∧ p.toNat < (F m).toNat + 160 ∨
        (F m).toNat + 224 ≤ p.toNat ∧ p.toNat < (F m).toNat + 264 ∨
        (F m).toNat + 288 ≤ p.toNat ∧ p.toNat < (F m).toNat + 1568 := fun p h => by
    rcases h with h | h
    · have := hlim p h; omega
    · have := hXn p h; omega
  have hR2 := rz_keep hpre hR hf2 (fun p hp => by have := hXa p hp; unfold Rw Kw Bw Lo Cs; omega)
    (rsp_back hsp1 hsp2) (by rw [hcs2 .r12 rfl, reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp hkp .r12
      List.mem_cons_self))]; exact hI.r12) (by rw [hcs2 .rbp rfl]; exact hrbp1)
    (hcf2.df.trans hI.fx.cf.df.symm) hk2 (by
      rw [hcs2 .r13 rfl, reg_of hm1 h13, hR.kz.r13]
      exact (eval_ptr (r := 2) rfl 0).trans (BitVec.add_zero _))
  have hS : Mapped st1.data.dmem (Memcpy.src st1.data) (Memcpy.len st1.data) := by
    rw [hsrc, hlen]; mapped_auto hk1
  have hD : Mapped st2.data.dmem (Memcpy.dst st1.data) (Memcpy.len st1.data) := by
    rw [hdst, hlen]; mapped_auto hk2
  refine ⟨hpc2, hR2, fun q hq n hn x hx => ?_, ?_, fun x hx h hh e he => ?_⟩
  · have htn : NC4BodyModel2.tern n ≤ 121 := by unfold NC4BodyModel2.tern; omega
    rw [fw_keep hpre hf2 (by omega) fun p hp => by have := hXa p hp; omega]
    exact hH.ext q hq n hn x hx
  · rw [hcs2 .rbx rfl, reg_of hm1 hbx]
    show BinOp.apply .sub .W64 (E.load 0 128 8) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [load_eq rfl hmF (by decide)]
    rw [show word st.data.dmem (F m + BitVec.ofNat 64 128) = BitVec.ofNat 64 (8 - z) from hR.w128]
    exact sub_one_z hz
  · have ho : 128 * x + 64 * h + 8 * e + 8 ≤ 640 := by omega
    have h0 := word_of_bytesOf hq.1 hS hD (o := 128 * x + 64 * h + 8 * e) (by rw [hlen]; omega)
    rw [hdst, hsrc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h0
    unfold fw
    rw [show 288 + 128 * x + 64 * h + 8 * e = 288 + (128 * x + 64 * h + 8 * e) by omega, h0,
      show 928 + (128 * x + 64 * h + 8 * e) = 928 + 128 * x + 64 * h + 8 * e by omega]
    rw [hm1.word hwf (r := 0) (sz := 92032) (by rw [hreg]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hvals x (List.mem_range.mpr hx)) h
        (List.mem_range.mpr hh)) e (List.mem_range.mpr he)),
      show (Sym.load 2 (8 * (jsN r z x + 1600 * h + e)) 8).eval E =
        E.load 2 (8 * (jsN r z x + 1600 * h + e)) 8 from rfl, load_eq rfl hmW (by unfold jsN; omega)]
    unfold wdW
    exact rdW hpre hle hI.dn.frame hb.wNw hb.wK hb.wO (by unfold jsN; omega)

end

end

end X86.Pilot.NC4BodySteps9

namespace X86.Pilot.NC4BodySteps10

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyModel3 X86.Pilot.NC4BodyModel4
open X86.Pilot.NC4BodyModel5 X86.Pilot.NC4BodyWalks4 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2
open X86.Pilot.NC4BodySteps6 X86.Pilot.EmbedRunModel X86.Pilot.NC4BodyEval

@[expose] public section

section
variable [XHostV]

omit [XHostV] in
theorem w251_w : allWithin (run code jumps [254] 251 (fr [])) [(0, 0, 92032)] = true := by decide +kernel

/-- **From 251 to turn 0's head**: the binary slots filled. -/
theorem s251W {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j r z : Nat}
    {ra : Nat → Nat → BitVec 64} (st : MachineState) (hH : H251 k c m i j r z ra st) :
    Eventually (X86.wstep (Wt m)) (H254 k c m i j r z ra 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hR := hH.rz
  have hI := hR.kz.bk.it
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (fr []) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
  ok_split w251_ok with f0 rcx0 r100 kp0 ww0 rg0
  unfold kp at kp0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  walk_leavesW hp w251 hwf (allWithin_box (r := 0) (lo := 0) (hi := 92032) w251 w251_w rfl (by decide) (covF hpre))
    hH.pc hm []
  have hf1 := frW hm' hwf ww0 rfl (by decide)
  have hX : ∀ p, ¬limF m [] p := fun p ⟨q, hq, _⟩ => absurd hq List.not_mem_nil
  have hkp : ∀ o, o + 8 ≤ 92032 → fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho =>
    fw_keep hpre hf1 ho fun p hp => absurd hp (hX p)
  rw [← rowMix_zero m j r z ra] at hR
  refine .done _ ⟨hpc', rz_keep hpre hR hf1 (fun p hp => absurd hp (hX p)) (by reg_auto [hI.rsp])
    (by reg_auto [hI.r12]) (by reg_auto [hI.fx.rbp]) hm'.df (hm'.kept hwf) (by reg_auto []), by decide,
    by reg_auto [], by rw [reg_of hm' r100]; exact eval_ptr rfl 6784, by reg_auto [hH.rbx], ?_, ?_⟩
  · intro q hq s hs hd x hx
    rcases hd with hd | ⟨t', ht', -⟩
    · obtain ⟨h1, h2⟩ := bin_ok s hs hd
      rw [hkp _ (by omega), sv_bin hd, ← hH.ext q hq (binIdx s) h2 x hx, h1]
    · exact absurd ht' (Nat.not_lt_zero _)
  · intro x hx h hh e he
    rw [hkp _ (by omega)]
    exact hH.wt x hx h hh e he

/-! ## A turn -/

end

end

end X86.Pilot.NC4BodySteps10

namespace X86.Pilot.NC4BodySteps11

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyModel3 X86.Pilot.NC4BodyModel4
open X86.Pilot.NC4BodyModel5 X86.Pilot.NC4BodyWalks4 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2
open X86.Pilot.NC4BodySteps6 X86.Pilot.EmbedRunModel X86.Pilot.NC4BodyEval X86.Pilot.NC4BodySteps10

@[expose] public section

section
variable [XHostV]

omit [XHostV] in
/-- A turn's writes: its slots and its row, in the frame. -/
theorem memOk_cov {m : MachineData} (hpre : Pre m) {t : Nat} (ht : t < 130) {env : Env}
    (h0 : env.regions[0]? = some (F m, 92032)) {S : SState} (h : memOk t S = true) :
    ∀ a, Written env S a → Wt m a := by
  obtain ⟨tp1, tp2, tp3, tp4, tp5, tp6⟩ := tFacts ht
  unfold memOk at h
  ok_split h with hreg hfr hkp hsl hrw hww
  refine written_box (r := 0) (lo := 0) (hi := 92032) hww h0 (show limIn _ 0 92032 = true from ?_) (covF hpre)
  simp only [limIn, List.all_append, List.all_map, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, List.mem_range, Function.comp, beq_self_eq_true, decide_eq_true_eq, true_and]
  exact ⟨fun q hq => by omega, by omega⟩

/-- **A turn before the last.** -/
theorem mstepAW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb : BP4 m)
    {i j r z t : Nat} {ra : Nat → Nat → BitVec 64} (st : MachineState) (hH : H254 k c m i j r z ra t st)
    (ht : t < 129) : Eventually (X86.wstep (Wt m)) (H254 k c m i j r z ra (t + 1)) st := by
  obtain ⟨hwf, hm⟩ := m_match hpre hb hH
  obtain ⟨lv, hlv, hall⟩ := wM_some hH.lt
  refine walk_casesW hp hlv hwf (fun lf hlf => mLeaf_ret (hall lf hlf) _ k)
    (fun lf hlf => memOk_cov hpre hH.lt rfl (Bool.and_eq_true_iff.mp (hall lf hlf)).1) hH.pc hm
    fun lf hlf st' ⟨hm', _, hpc'⟩ => ?_
  have hL := hall lf hlf
  unfold mLeaf at hL
  obtain ⟨hmem, hif⟩ := Bool.and_eq_true_iff.mp hL
  rw [ite_eq_left_of_eq_true _ _ (eq_true ht)] at hif
  ok_split hif with hstop hrcx hr10
  obtain ⟨h1, h2, h3⟩ := mpost rowEval hpre hH rfl hwf hm' hmem
  rw [hstop] at hpc'
  exact .done _ ⟨hpc', h1, by omega, by rw [reg_of hm' hrcx]; rfl,
    by rw [reg_of hm' hr10]; exact eval_ptr rfl 6784, by rw [reg_of hm' (m_rbx hmem)]; exact hH.rbx, h2, h3⟩

/-- **The last turn**: the next step, the next row, or the end. -/
theorem mstepBW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb : BP4 m)
    {i j r z : Nat} {ra : Nat → Nat → BitVec 64} (st : MachineState) (hH : H254 k c m i j r z ra 129 st) :
    Eventually (X86.wstep (Wt m)) (fun st' => (z < 7 ∧ H126 k c m i j r (z + 1) (rowMix m j r z ra 130) st') ∨
      (z = 7 ∧ r < 4 ∧ H120 k c m i j (r + 1) (rowMix m j r z ra 130) st') ∨
      (z = 7 ∧ r = 4 ∧ H367 k c m i j (rowMix m j r z ra 130) st')) st := by
  have hR := hH.rz
  have hI := hR.kz.bk.it
  have hr := hR.lr
  have hz := hR.lz
  obtain ⟨hmF, -⟩ := mapF hpre hI.fx.cf.kept
  obtain ⟨hwf, hm⟩ := m_match hpre hb hH
  obtain ⟨lv, hlv, hall⟩ := wMF_some
  refine walk_casesW hp hlv hwf (fun lf hlf => mLeaf_ret (hall lf hlf).1 _ k)
    (fun lf hlf => memOk_cov hpre (by decide) rfl (Bool.and_eq_true_iff.mp (hall lf hlf).1).1) hH.pc hm
    fun lf hlf st' ⟨hm', hc, hpc'⟩ => ?_
  obtain ⟨hL, hF⟩ := hall lf hlf
  unfold mLeaf at hL
  obtain ⟨hmem, hif⟩ := Bool.and_eq_true_iff.mp hL
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))] at hif
  obtain ⟨h1, -, -⟩ := mpost rowEval hpre hH rfl hwf hm' hmem
  have hbx := m_rbx hmem
  have hl104 : (Env.ofMachine st.data (R4 m) (fun _ => 0) 0).load 0 104 8 = BitVec.ofNat 64 (r + 1) :=
    (load_eq rfl hmF (by decide)).trans hR.w104
  have hl112 : (Env.ofMachine st.data (R4 m) (fun _ => 0) 0).load 0 112 8 = BitVec.ofNat 64 (320 * r) :=
    (load_eq rfl hmF (by decide)).trans hR.w112
  have hl120 : (Env.ofMachine st.data (R4 m) (fun _ => 0) 0).load 0 120 8 = BitVec.ofNat 64 (jsN r z 0) :=
    (load_eq rfl hmF (by decide)).trans hR.w120
  have hrb : (Env.ofMachine st.data (R4 m) (fun _ => 0) 0).regs .rbx = BitVec.ofNat 64 (7 - z) := hH.rbx
  have hrbx : st'.data.regs.get64 .rbx = BitVec.ofNat 64 (7 - z) := by rw [reg_of hm' hbx]; exact hH.rbx
  unfold condsF at hF
  rcases Bool.or_eq_true_iff.mp hF with hF | hF
  · rcases Bool.or_eq_true_iff.mp hF with hF | hF
    · ok_split hF with hstop hcs
      rw [hcs] at hc
      simp only [NC4BodyWalks4.cB] at hc
      rw [hstop] at hpc'
      have hz7 : z < 7 := by leaf_nat hc [hrb]
      have hrax : lf.S.reg .rax = some (.bin .add .W64 (.lit 8) (.load 0 120 8)) := by
        rcases Bool.or_eq_true_iff.mp hif with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
          · have h' := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
            rw [hstop] at h'
            exact absurd (beq_iff_eq.mp h') (by simp)
        · rw [hstop] at h
          exact absurd (beq_iff_eq.mp h) (by simp)
      refine .done _ (.inl ⟨hz7, hpc', h1.kz, hr, by omega, ?_, ?_, h1.w104, h1.w112⟩)
      · rw [hrbx, show 7 - z = 8 - (z + 1) by omega]
      · rw [reg_of hm' hrax]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (Env.load _ 0 120 8) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [hl120, ← BitVec.ofNat_add, show 8 + jsN r z 0 = jsN r (z + 1) 0 by unfold jsN; omega]
    · ok_split hF with hstop hcs
      rw [hcs] at hc
      simp only [NC4BodyWalks4.cB, NC4BodyWalks4.c104] at hc
      rw [hstop] at hpc'
      have hz7 : z = 7 := by leaf_nat hc [hrb, hl104]
      have hr4 : r < 4 := by leaf_nat hc [hrb, hl104]
      have hreg : lf.S.reg .rax = some (.bin .add .W64 (.lit 320) (.load 0 112 8)) ∧
          lf.S.reg .rcx = some (.load 0 104 8) := by
        rcases Bool.or_eq_true_iff.mp hif with h | h
        · rcases Bool.or_eq_true_iff.mp h with h | h
          · have h' := (Bool.and_eq_true_iff.mp h).1
            rw [hstop] at h'
            exact absurd (beq_iff_eq.mp h') (by simp)
          · obtain ⟨⟨-, ha⟩, hc'⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
            exact ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hc'⟩
        · rw [hstop] at h
          exact absurd (beq_iff_eq.mp h) (by simp)
      refine .done _ (.inr (.inl ⟨hz7, hr4, hpc', h1.kz, by omega, ?_, ?_⟩))
      · rw [reg_of hm' hreg.2]
        exact hl104
      · rw [reg_of hm' hreg.1]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 320) (Env.load _ 0 112 8) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [hl112, ← BitVec.ofNat_add, show 320 + 320 * r = 320 * (r + 1) by omega]
  · ok_split hF with hstop hcs
    rw [hcs] at hc
    simp only [NC4BodyWalks4.cB, NC4BodyWalks4.c104] at hc
    rw [hstop] at hpc'
    have hz7 : z = 7 := by leaf_nat hc [hrb, hl104]
    have hr4 : r = 4 := by leaf_nat hc [hrb, hl104]
    exact .done _ (.inr (.inr ⟨hz7, hr4, hpc', h1.kz⟩))

end

end

end X86.Pilot.NC4BodySteps11
