module

public import X86.Pilot.NC4BodyModel5
public import X86.Pilot.NC4BodyEval
public import X86.Pilot.NC4BodyTurns
public import X86.Pilot.NC4BodySteps9
public import X86.Pilot.NC4BodySteps2
public meta import X86.Pilot.NC4BodyModel5

/-!
# `skip::sums`' fold body (`New_call_4`), stage 4: the mixed points' loop

`MIXED_POINTS`' facts (`tOk_all`: each point's place, its two slots filled before it; `bin_ok`: a binary slot is its
pack's), what a turn keeps while it changes its row (`rz_keep2`), 251 to turn 0's head (`s251`), a turn's memory
(`mpost`) and the turn (`mstep`), the row's value taken as `RowEval`.
-/

namespace X86.Pilot.NC4BodySteps10

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyModel3 X86.Pilot.NC4BodyModel4
open X86.Pilot.NC4BodyModel5 X86.Pilot.NC4BodyWalks4 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2
open X86.Pilot.NC4BodySteps6 X86.Pilot.EmbedRunModel X86.Pilot.NC4BodyEval

@[expose] public section

/-! ## Facts -/

theorem bin_ok : ∀ s < 162, hpl s = 0 → NC4BodyModel2.tern (binIdx s) = s ∧ binIdx s < 32 := by decide +kernel

theorem rowMix_zero (m : MachineData) (j r z : Nat) (ra : Nat → Nat → BitVec 64) : rowMix m j r z ra 0 = ra := by
  funext t w
  simp [rowMix]

/-- A write a turn's `Rz` survives, the rows aside. -/
def Rw2 (m : MachineData) (p : BitVec 64) : Prop :=
  Bw m p ∧ (p.toNat < (F m).toNat + 64 ∨ (F m).toNat + 80 ≤ p.toNat) ∧
    (p.toNat < (F m).toNat + 104 ∨ (F m).toNat + 144 ≤ p.toNat) ∧
    (p.toNat < (F m).toNat + 160 ∨ (F m).toNat + 200 ≤ p.toNat)

/-- **What `Rz` keeps while the rows change.** -/
theorem rz_keep2 {c : Cf} {m : MachineData} (hpre : Pre m) {i j r z : Nat} {ra ra' : Nat → Nat → BitVec 64}
    {st st' : MachineState} (hR : Rz c m i j r z ra st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → Rw2 m p)
    (hsp : rspOf st'.data = F m + BitVec.ofNat 64 32) (h12 : st'.data.regs.get64 .r12 = 0)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) (h13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hrows : ∀ t < 130, ∀ x < 32, fw m st'.data.dmem (58592 + 256 * t + 8 * x) = ra' t x) :
    Rz c m i j r z ra' st' := by
  have hK := hR.kz
  have hw : ∀ o, (64 ≤ o ∧ o + 8 ≤ 80 ∨ 104 ≤ o ∧ o + 8 ≤ 144 ∨ 160 ≤ o ∧ o + 8 ≤ 200) →
      fw m st'.data.dmem o = fw m st.data.dmem o := fun o h0 => fw_keep hpre hf (by omega) fun p hp => by
    have hp' := hX p hp
    unfold Rw2 at hp'
    omega
  exact ⟨⟨bk_keep hpre hK.bk hf (fun p hp => (hX p hp).1) hsp h12 hrbp hdf hk, h13.trans hK.r13,
    (hw 64 (by omega)).trans hK.w64, (hw 72 (by omega)).trans hK.w72, (hw 136 (by omega)).trans hK.w136, hrows⟩,
    hR.lr, hR.lz, (hw 104 (by omega)).trans hR.w104, (hw 112 (by omega)).trans hR.w112,
    (hw 120 (by omega)).trans hR.w120, (hw 128 (by omega)).trans hR.w128,
    fun c hc => (hw _ (by omega)).trans (hR.pos c hc)⟩

/-! ## Into the loop -/

sym_walk w251 := run code jumps [254] 251 (fr [])

theorem w251_ok : (frOk w251.S0 && w251.S0.reg .rcx == some (.lit 0) && w251.S0.reg .r10 == some (.ptr 0 6784) &&
    kp w251.S0 [.rbx, .r12, .r13] && writesWithin w251.S0 [] && w251.S0.regions == [92032, 56]) = true := by
  decide +kernel

section
variable [XHostV]

/-- **From 251 to turn 0's head**: the binary slots filled. -/
theorem s251 {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) {i j r z : Nat}
    {ra : Nat → Nat → BitVec 64} (st : MachineState) (hH : H251 k c m i j r z ra st) :
    Eventually (stepX) (H254 k c m i j r z ra 0) st := by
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
  walk_leaves hp w251 hwf hH.pc hm []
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

/-- A turn's leaf's stop needs no return address. -/
theorem mLeaf_ret {t : Nat} {lf : Leaf} (h : mLeaf t lf = true) (E : Env) (k : Nat) : lf.stop.RetOk E k := by
  unfold mLeaf at h
  obtain ⟨-, h⟩ := Bool.and_eq_true_iff.mp h
  split at h
  · rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1]; trivial
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1]; trivial
      · rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1]; trivial
    · rw [beq_iff_eq.mp h]; trivial

/-- The turns' regions. -/
abbrev R4 (m : MachineData) : List (BitVec 64 × Nat) := [(F m, 92032), (SA m, 56), (tab2, 2080), (tab5, 80)]

/-- **A turn's memory**: the rows with turn `t`'s, the slot filled, the weights kept. -/
theorem mpost (hev : RowEval) {c : Cf} {m : MachineData} (hpre : Pre m) {k i j r z t : Nat}
    {ra : Nat → Nat → BitVec 64} {st st' : MachineState} (hH : H254 k c m i j r z ra t st) {E : Env}
    (hE : E = Env.ofMachine st.data (R4 m) (fun _ => 0) 0) (hwf : E.WF) {S : SState} (hm' : Match E S st'.data)
    (hok : memOk t S = true) :
    Rz c m i j r z (rowMix m j r z ra (t + 1)) st' ∧ SlotD m st'.data.dmem j r z (t + 1) ∧
      WtD m st'.data.dmem r z := by
  subst hE
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hR := hH.rz
  have hI := hR.kz.bk.it
  have ht := hH.lt
  obtain ⟨hmF, hnF⟩ := mapF hpre hI.fx.cf.kept
  obtain ⟨tp1, tp2, tp3, tp4, tp5, tp6⟩ := tFacts ht
  unfold memOk at hok
  ok_split hok with hreg hfr hkp hsl hrw hww
  unfold frOk at hfr
  ok_split hfr with hsp hbp
  unfold kp at hkp
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hkp
  obtain ⟨h12, h13, hbx⟩ := hkp
  have hl : limIn (((List.range 5).map fun q => (0, 6752 + 10368 * q + 64 * mpP t, 6816 + 10368 * q + 64 * mpP t)) ++
      [(0, 58592 + 256 * t, 58848 + 256 * t)]) 0 92032 = true := by
    simp only [limIn, List.all_append, List.all_map, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      List.all_eq_true, List.mem_range, Function.comp, beq_self_eq_true, decide_eq_true_eq, true_and]
    exact ⟨fun q hq => by omega, by omega⟩
  have hf1 := frW hm' hwf hww (m := m) (sz := 92032) rfl hl
  have hX : ∀ p, limF m (((List.range 5).map fun q => (0, 6752 + 10368 * q + 64 * mpP t,
      6816 + 10368 * q + 64 * mpP t)) ++ [(0, 58592 + 256 * t, 58848 + 256 * t)]) p →
      (∃ q < 5, (F m).toNat + 6752 + 10368 * q + 64 * mpP t ≤ p.toNat ∧
        p.toNat < (F m).toNat + 6816 + 10368 * q + 64 * mpP t) ∨
      (F m).toNat + 58592 + 256 * t ≤ p.toNat ∧ p.toNat < (F m).toNat + 58848 + 256 * t := by
    rintro p ⟨e, he, a, b⟩
    rcases List.mem_append.mp he with he | he
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
      exact .inl ⟨q, List.mem_range.mp hq, by simp only at a; omega, by simp only at b; omega⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact .inr ⟨by simp only at a; omega, by simp only at b; omega⟩
  have hW : ∀ o, o + 8 ≤ 92032 → fw m st'.data.dmem o = (loadSym S.mem 0 o 8).eval
      (Env.ofMachine st.data (R4 m) (fun _ => 0) 0) :=
    fun o ho => hm'.word hwf (r := 0) (sz := 92032) (by rw [hreg]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 92032 → (Env.ofMachine st.data (R4 m) (fun _ => 0) 0).load 0 o 8 = fw m st.data.dmem o :=
    fun o ho => load_eq rfl hmF ho
  have hrows : ∀ t' < 130, ∀ x < 32, fw m st'.data.dmem (58592 + 256 * t' + 8 * x) =
      rowMix m j r z ra (t + 1) t' x := by
    intro t' ht' x hx
    rcases Nat.lt_trichotomy t' t with h | h | h
    · rw [fw_keep hpre hf1 (by omega) fun p hp => by have := hX p hp; omega, hR.kz.rows t' ht' x hx]
      simp only [rowMix, h, Nat.lt_succ_of_lt h, ite_true]
    · subst h
      rw [hW _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hrw x (List.mem_range.mpr hx))]
      have hld : RowLoads m j r z t' ra (Env.ofMachine st.data (R4 m) (fun _ => 0) 0) := by
        refine ⟨fun q hq e he => ⟨?_, ?_⟩, fun x' hx' h hh k' hk' e he => ?_, fun w hw => ?_⟩
        · rw [hL _ (by omega)]; exact hH.slots q hq _ (by omega) tp5 e he
        · rw [hL _ (by omega)]; exact hH.slots q hq _ (by omega) tp6 e he
        · rw [hL _ (by omega), show 288 + 128 * x' + 64 * h + 32 * k' + 8 * e =
            288 + 128 * x' + 64 * h + 8 * (4 * k' + e) by omega]
          exact hH.wt x' hx' h hh _ (by omega)
        · rw [hL _ (by omega), hR.kz.rows t' ht w hw]
          simp only [rowMix, Nat.lt_irrefl, ite_false]
      rw [hev m j r z t' ra _ ht hld x hx]
      simp only [rowMix, Nat.lt_succ_self, ite_true]
    · rw [fw_keep hpre hf1 (by omega) fun p hp => by have := hX p hp; omega, hR.kz.rows t' ht' x hx]
      have h1 : ¬ t' < t := by omega
      have h2 : ¬ t' < t + 1 := by omega
      simp only [rowMix, h1, h2, ite_false]
  refine ⟨rz_keep2 hpre hR hf1 (fun p hp => by
      rcases hX p hp with ⟨q, hq, h1, h2⟩ | ⟨h1, h2⟩ <;> (unfold Rw2 Bw Lo Cs; omega))
    (by rw [← rsp_fold, reg_of hm' hsp]; exact eval_ptr rfl 32) (by rw [reg_of hm' h12]; exact hI.r12)
    (by rw [reg_of hm' hbp, hI.fx.rbp]; exact eval_ptr rfl 40) hm'.df (hm'.kept hwf) (by rw [reg_of hm' h13]; rfl)
    hrows, fun q hq s hs hd e he => ?_, fun x hx h hh e he => ?_⟩
  · by_cases hsp' : s = mpP t
    · subst hsp'
      rw [hW _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hsl q (List.mem_range.mpr hq)) e
        (List.mem_range.mpr he)), sv_mix (by omega), tp1]
      show BinOp.apply .xor .W64 (Env.load _ 0 _ 8) (Env.load _ 0 _ 8) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hL _ (by omega), hL _ (by omega), hH.slots q hq _ (by omega) tp5 e he, hH.slots q hq _ (by omega) tp6 e he]
    · have hd' : Done t s := by
        rcases hd with hd | ⟨t', ht', he'⟩
        · exact .inl hd
        · rcases Nat.lt_or_ge t' t with h | h
          · exact .inr ⟨t', h, he'⟩
          · exact absurd (show s = mpP t by rw [← he', show t' = t by omega]) hsp'
      rw [fw_keep hpre hf1 (by omega) fun p hp => by
        have := hX p hp
        rcases this with ⟨q', hq', h1, h2⟩ | h
        · rcases Nat.lt_trichotomy q' q with h' | h' | h'
          · omega
          · subst h'
            omega
          · omega
        · omega]
      exact hH.slots q hq s hs hd' e he
  · rw [fw_keep hpre hf1 (by omega) fun p hp => by have := hX p hp; omega]
    exact hH.wt x hx h hh e he

end

end

end X86.Pilot.NC4BodySteps10
