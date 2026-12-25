/-
  LeanVM.Compiler.Check.Complete.Frame.Atoms

  The checks of the atoms are right.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Step

/-!
# An accepted atom holds on the frame

An atom the walk accepts leaves an extension of the fixed words that satisfies its instructions and has every value it
names in a place that has its word: `atomI_ok` for the instructions at the head, `atomD_ok` for an atom without any.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

/-- From the fixed words `Φ` and the placed statements `ps` to `st1` with `ps1`: the instructions passed hold, the words
fixed grow, and the values `vs` are in their places. -/
def Step (e : Env) (I : Inst) (Φ : PF) (ps : List PStmt) (st1 : CSt) (ps1 : List PStmt) (vs : List V) : Prop :=
  ∃ ops Φ1, ps = ops ++ ps1 ∧ Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ Ops I Φ1 ops ∧ ∀ v ∈ vs, Good I Φ1 v

section

variable {e : Env} {I : Inst} {st st1 : CSt} {Φ : PF} {ps ps1 : List PStmt} {ss : List Stmt}

/-! ## Pieces -/

/-- One instruction. -/
theorem Step.one {Φ1 : PF} {hh : List LHint} {o : LOp} {vs : List V} (hl : Le Φ Φ1) (h : Inv e I st1 Φ1)
    (ho : ∀ Ψ, Ext Φ1 Ψ → OpW I Ψ o) (hv : ∀ v ∈ vs, Good I Φ1 v) : Step e I Φ (.op hh o :: ps) st1 ps vs :=
  ⟨[.op hh o], Φ1, rfl, hl, h, Ops.cons ho (Ops.nil _ _), hv⟩

theorem andThen_some {r : Option CSt} (h : andThen ps r = some (st1, ps1)) : r = some st1 ∧ ps1 = ps := by
  cases r <;> cases h
  exact ⟨rfl, rfl⟩

/-- **A value computed into a cell**, by the instruction of a definition true of the value. -/
theorem putD_ok (hO : InstOK e I) (h : Inv e I st Φ) (ht : Through I ss) {d : V} {c : ℕ} {x : Def} {hh : List LHint}
    {vs : List V} (n1 : x ≠ .fpw) (n2 : x ≠ .self) (hv : ∀ v ∈ vs, Good I Φ v)
    (hd : ∀ Φ1, Le Φ Φ1 → Φ1 c = some (I.σ d) → DefOK I Φ1 c x) (hc : putD e ss st d c x ps = some (st1, ps1)) :
    Step e I Φ (.op hh (x.op c) :: ps) st1 ps1 (d :: vs) := by
  unfold putD at hc
  split at hc
  · cases hc
    obtain ⟨Φ1, h1, h2, h3, h4⟩ := put_ok hO h ht ‹_›
    have h5 := hd Φ1 h1 h4
    exact .one h1 (h2.df h5 _) (fun _ hΨ => h5.op hO h2 hΨ n1 n2)
      (List.forall_mem_cons.mpr ⟨h3, fun v hm => (hv v hm).mono h1⟩)
  · cases hc

/-- A value is known if its place has its word. -/
theorem knowIf_ok (hE : EnvOK e I) (h : Inv e I st Φ) {d : V} {p : ℕ → Bool} {vs : List V}
    (hd : ∀ y, IsPl I.locs d y → p y = true → Good I Φ d ∧ ∀ v ∈ vs, Good I Φ v) (hc : knowIf e st d p = some st1) :
    Inv e I st1 Φ ∧ ∀ v ∈ d :: vs, Good I Φ v := by
  obtain ⟨i, y, rfl, hp, hc⟩ := pl_some hE.P hc
  obtain ⟨h1, hc⟩ := ife_some hc
  cases hc
  exact ⟨h.know (hd y hp h1).1, List.forall_mem_cons.mpr (hd y hp h1)⟩

theorem pair_words (hE : EnvOK e I) (h : Inv e I st Φ) {a b : V} {x y : ℕ} (hc : pair e st a b x y = true) :
    Good I Φ a ∧ Good I Φ b ∧ ∃ wx wy, Φ x = some wx ∧ Φ y = some wy ∧ I.σ a + I.σ b = wx + wy ∧
      I.σ a * I.σ b = wx * wy := by
  obtain ⟨ga, gb, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := pair_ok hE h hc
  · exact ⟨ga, gb, _, _, h1, h2, rfl, rfl⟩
  · exact ⟨ga, gb, _, _, h1, h2, add_comm _ _, mul_comm _ _⟩

theorem timesOne_ok (hE : EnvOK e I) (h : Inv e I st Φ) {s : V} {x y : ℕ} (hc : timesOne e st s x y = true) :
    Good I Φ s ∧ ∃ wx wy, Φ x = some wx ∧ Φ y = some wy ∧ I.σ s = wx * wy := by
  simp only [timesOne, bor_iff, band_iff] at hc
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> obtain ⟨g, h1⟩ := atCell_ok hE h h1
  · exact ⟨g, _, _, h1, isOne_ok h h2, (mul_one _).symm⟩
  · exact ⟨g, _, _, isOne_ok h h2, h1, (one_mul _).symm⟩

theorem limbsB_ok {c : E} {x y z : ℕ} (h : limbsB c x y z = true) : c = Core.word x y z := by
  unfold limbsB at h
  simp only [band_iff, Nat.beq_eq] at h
  rw [← word_limbsOf c, ← h.1, ← h.2.1, ← h.2.2]

theorem same2_iff {x y a b : ℕ} : same2 x y a b = true ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [same2, bor_iff, band_iff, Nat.beq_eq]

theorem setsOne_ok (hO : InstOK e I) {C : ℕ} {o : LOp} (hs : setsOne C o = true) {Ψ : ℕ → E}
    (hlt : C < I.size) (hC : Complete.fw I Ψ C = 1) : OpW I Ψ o := by
  unfold setsOne at hs
  split at hs
  · simp only [band_iff, Nat.beq_eq] at hs
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
    refine .inl ⟨hlt, ?_⟩
    rw [hC, hO.kconst, word_one]
  · cases hs

/-- A temporary's load. -/
theorem tl_of (hE : EnvOK e I) (h : Inv e I st Φ) {a : Atom} (hes : Ev.atom a ∈ I.es) {t p : V} (ht : t ∈ atomTmps a)
    (htm : t ∈ I.tmps) (hp : p ∉ I.tmps)
    (hld : ∀ (rd : Reader) (σ : Val), a.Holds rd σ → LoadHolds rd (σ p) 0 (σ t)) {T : ℕ} (hT : cellV e t = some T)
    (hK : IsInK (I.σ p)) {A : ℕ} (hA : Φ A = some (I.σ p)) :
    ∀ Ψ, Ext Φ Ψ → OpW I Ψ (.deref A 0 T .cell) := by
  intro Ψ hΨ
  have hc : cellP I.locs t = some T := by unfold cellP; rw [cellV_loc hE.P hT]
  refine ⟨by rw [h.fw hA hΨ]; exact hK, fun _ => ⟨t, List.mem_flatMap.mpr ⟨_, hes, ht⟩, hc, rfl, ?_, ?_⟩,
    fun hn => absurd ⟨t, htm, hc⟩ hn⟩
  · rw [h.fw hA hΨ]; exact hK
  · intro σ1 rd hS hev
    have := (hld rd σ1 (hev _ hes)).2
    rw [hS p hp] at this
    rw [h.fw hA hΨ]; exact this

/-! ## By the instructions at the head -/

/-- **An atom accepted by its instructions.** -/
theorem atomI_ok (hO : InstOK e I) (h : Inv e I st Φ) (ht : Through I ss) {a : Atom} (hes : Ev.atom a ∈ I.es)
    (hu : ∀ v ∈ atomUses a, v ∉ I.tmps) (htm : ∀ t ∈ atomTmps a, t ∈ I.tmps)
    (ha : atomI e ss st a ps = some (st1, ps1)) : Step e I Φ ps st1 ps1 (atomUses a) := by
  have hE := hO.toEnvOK
  obtain ⟨rd, hrd⟩ := hO.rd
  have hN : evNT rd I.σ (.atom a) := hO.hRd rd hrd _ hes
  unfold atomI at ha
  split at ha
  swap
  · cases ha
  next hh o ps =>
  cases a with
  | const d c =>
    dsimp only at ha
    split at ha
    · replace ha := ife_some ha; obtain ⟨hc, ha⟩ := ha
      refine putD_ok hO h ht (x := .const _ _ _) (by simp) (by simp) (by simp) (fun Φ1 _ h1 => ?_) ha
      exact h1.trans (congrArg some ((show I.σ d = c from hN).trans (limbsB_ok hc)))
    · cases ha
  | add d a b =>
    dsimp only at ha
    split at ha
    · replace ha := ife_some ha; obtain ⟨hc, ha⟩ := ha
      obtain ⟨ga, gb, wx, wy, h1, h2, h3, -⟩ := pair_words hE h hc
      exact putD_ok hO h ht (x := .xor _ _) (by simp) (by simp) (by simp [ga, gb])
        (fun Φ1 hl h4 => ⟨wx, wy, hl _ _ h1, hl _ _ h2, by rw [h4, ← h3]; exact congrArg some hN⟩) ha
    · cases ha
  | mul d a b =>
    have hN1 : I.σ d = I.σ a * I.σ b := hN
    dsimp only at ha
    split at ha
    · next x y z =>
      replace ha := ife_cases ha; rcases ha with ⟨-, h1⟩ | ⟨-, h1⟩ <;> obtain ⟨hc, ha⟩ := ife_some h1
      · obtain ⟨ga, gb, wx, wy, h1, h2, -, h3⟩ := pair_words hE h hc
        exact putD_ok hO h ht (x := .mul _ _) (by simp) (by simp) (by simp [ga, gb])
          (fun Φ1 hl h4 => ⟨wx, wy, hl _ _ h1, hl _ _ h2, by rw [h4, ← h3, hN1]⟩) ha
      · replace ha := andThen_some ha; obtain ⟨ha, rfl⟩ := ha
        obtain ⟨gd, h1⟩ := atCell_ok hE h (band_iff.mp hc).1
        obtain ⟨Φ1, a1, a2, a3, a4, a5⟩ := put2_ok hO h ht ha
        refine .one a1 a2 (fun Ψ hΨ => ?_) (by simp [atomUses, gd.mono a1, a3, a4])
        show Complete.fw I Ψ z = _
        rw [a2.fw (a1 _ _ h1) hΨ, hN1]
        rcases a5 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [a2.fw h2 hΨ, a2.fw h3 hΨ]
        exact mul_comm _ _
    · cases ha
  | copy d s =>
    dsimp only at ha
    split at ha
    · replace ha := ife_some ha; obtain ⟨hc, ha⟩ := ha
      obtain ⟨gs, wx, wy, h1, h2, h3⟩ := timesOne_ok hE h hc
      exact putD_ok hO h ht (x := .mul _ _) (by simp) (by simp) (by simp [gs])
        (fun Φ1 hl h4 => ⟨wx, wy, hl _ _ h1, hl _ _ h2, by rw [h4, ← h3]; exact congrArg some hN⟩) ha
    · cases ha
  | assertEq a b =>
    have hN1 : I.σ a = I.σ b := by
      have h0 : I.σ a + I.σ b = 0 := hN
      rwa [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h0
    dsimp only at ha
    split at ha
    · next x y z =>
      replace ha := ife_some ha; obtain ⟨hc, ha⟩ := ha
      cases ha
      obtain ⟨ho, hc⟩ := band_iff.mp hc
      obtain ⟨ga, gb, hxz⟩ := pair_ok hE h hc
      refine .one (Le.refl _) h (fun Ψ hΨ => ?_) (by simp [atomUses, ga, gb])
      show Complete.fw I Ψ z = _
      rw [h.fw (isOne_ok h ho) hΨ, mul_one]
      rcases hxz with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rw [h.fw g1 hΨ, h.fw g2 hΨ, hN1]
    · cases ha
  | load d p off =>
    dsimp only at ha
    split at ha
    · split at ha
      · next A o hA =>
        replace ha := ife_some ha; obtain ⟨hc, ha⟩ := ha
        simp only [band_iff, Nat.beq_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨gp, wp, s, h1, hs, rfl⟩ := ptr_ok hE h hA
        refine putD_ok hO h ht (x := .load _ _) (by simp) (by simp) (by simp [gp])
          (fun Φ1 hl h2 => ⟨wp, _, hl _ _ h1, h2, fun rd hr => load_shift ?_⟩) ha
        rw [← hs]
        exact hO.hRd rd hr _ hes
      · cases ha
    · cases ha
  | rangeCheck x y t1 t2 k =>
    obtain ⟨hKx, hk, hKy⟩ : IsInK (I.σ x) ∧ I.σ k = I.σ x * I.σ y ∧ IsInK (I.σ y) := hN
    dsimp only at ha
    split at ha
    · next x1 d1 h2 x2 y2 z2 h3 x3 d3 ps2 =>
      split at ha
      · next Y T1 T2 hY hT1 hT2 =>
        replace ha := ife_some ha; obtain ⟨hc, ha⟩ := ha
        replace ha := andThen_some ha; obtain ⟨ha, rfl⟩ := ha
        simp only [band_iff, Nat.beq_eq, same2_iff] at hc
        obtain ⟨hX, hZ, rfl, hxy, rfl, rfl⟩ := hc
        obtain ⟨Φ1, g1, g2, gy, g4⟩ := put_ok hO h ht ha
        obtain ⟨gx, hX⟩ := atCell_ok hE h hX
        obtain ⟨gk, hZ⟩ := atCell_ok hE h hZ
        refine ⟨[_, .op h2 _, .op h3 _], Φ1, rfl, g1, g2, Ops.cons ?_ (Ops.cons (fun Ψ hΨ => ?_)
          (Ops.cons ?_ (Ops.nil _ _))), by simp [atomUses, gx.mono g1, gy, gk.mono g1]⟩
        · exact tl_of hE g2 hes (t := t1) (p := x) (by simp [atomTmps]) (htm t1 (by simp [atomTmps]))
            (hu x (by simp [atomUses])) (fun _ _ h => h.1) hT1 hKx (g1 _ _ hX)
        · show Complete.fw I Ψ z2 = _
          rw [g2.fw (g1 _ _ hZ) hΨ, hk]
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [g2.fw (g1 _ _ hX) hΨ, g2.fw g4 hΨ]
          exact mul_comm _ _
        · exact tl_of hE g2 hes (t := t2) (p := y) (by simp [atomTmps]) (htm t2 (by simp [atomTmps]))
            (hu y (by simp [atomUses])) (fun _ _ h => h.2.2) hT2 hKy g4
      · cases ha
    · cases ha
  | touch t p =>
    dsimp only at ha
    split at ha
    · split at ha
      · next T hT =>
        replace ha := ife_some ha; obtain ⟨hc, ha⟩ := ha
        cases ha
        simp only [band_iff, Nat.beq_eq] at hc
        obtain ⟨hA, rfl⟩ := hc
        obtain ⟨gp, hA⟩ := atCell_ok hE h hA
        exact .one (Le.refl _) h (tl_of hE h hes (t := t) (p := p) (by simp [atomTmps]) (htm t (by simp [atomTmps]))
          (hu p (by simp [atomUses])) (fun _ _ h => h) hT hN hA) (by simp [atomUses, gp])
      · cases ha
    · cases ha
  | assertInK a b =>
    dsimp only at ha
    split at ha
    · next z x y =>
      replace ha := ife_some ha; obtain ⟨hc, ha⟩ := ha
      cases ha
      simp only [band_iff] at hc
      obtain ⟨hz, ha, hb⟩ := hc
      obtain ⟨ga, ha⟩ := atCell_ok hE h ha
      obtain ⟨gb, hb⟩ := atCell_ok hE h hb
      refine .one (Le.refl _) h (fun Ψ hΨ => ?_) (by simp [atomUses, ga, gb])
      show Complete.fw I Ψ z = 0 ∧ IsInK (Complete.fw I Ψ x) ∧ IsInK (Complete.fw I Ψ y)
      rw [h.fw (show Φ z = _ from isDef_ok h hz) hΨ, h.fw ha hΨ, h.fw hb hΨ]
      exact ⟨word_zero, hN⟩
    · cases ha
  | assertNe x inv p =>
    obtain ⟨hp, hp1⟩ : I.σ p = I.σ x * I.σ inv ∧ I.σ p = 1 := hN
    dsimp only at ha
    split at ha
    · next C hC =>
      have hl := cellV_loc hE.P hC
      replace ha := ife_some ha; obtain ⟨hk, ha⟩ := ha
      obtain ⟨gx, gi⟩ := (band_iff.mp hk).imp (known_good h) (known_good h)
      replace ha := ife_cases ha; rcases ha with ⟨hc, ha⟩ | ⟨-, ha⟩
      · replace ha := andThen_some ha; obtain ⟨ha, rfl⟩ := ha
        obtain ⟨hs, hc⟩ := band_iff.mp hc
        obtain ⟨d, hd, hc⟩ := hit_ok h hc
        have hw : Φ C = some (I.σ p) := by
          split at hc
          · obtain ⟨wa, wb, h1, h2, h3⟩ := hd
            obtain ⟨-, -, wx, wy, g1, g2, -, g3⟩ := pair_words hE h hc
            rw [g1] at h1; rw [g2] at h2; cases h1; cases h2
            rw [h3, hp, g3]
          · cases hc
        obtain ⟨h1, gp⟩ := knowIf_ok (vs := []) hE h (fun _ _ _ => ⟨.of_cell hl hw, by simp⟩) ha
        exact .one (Le.refl _) h1 (fun Ψ hΨ => setsOne_ok hO hs (h.dom _ _ hw).2.2.1 ((h.fw hw hΨ).trans hp1))
          (by simp [atomUses, gx, gi, gp p (by simp)])
      · split at ha
        · next a b c h2 o ps2 =>
          replace ha := ife_some ha; obtain ⟨hc, ha⟩ := ha
          replace ha := andThen_some ha; obtain ⟨ha, rfl⟩ := ha
          simp only [band_iff, Nat.beq_eq] at hc
          obtain ⟨rfl, hc, hs⟩ := hc
          obtain ⟨-, -, wx, wy, g1, g2, -, g3⟩ := pair_words hE h hc
          obtain ⟨Φ1, a1, a2, a3, a4⟩ := put_ok hO h ht ha
          refine ⟨[_, .op h2 o], Φ1, rfl, a1, a2, Ops.cons (fun Ψ hΨ => ?_) (Ops.cons
            (fun Ψ hΨ => setsOne_ok hO hs (a2.dom _ _ a4).2.2.1 ((a2.fw a4 hΨ).trans hp1)) (Ops.nil _ _)),
            by simp [atomUses, gx.mono a1, gi.mono a1, a3]⟩
          show Complete.fw I Ψ c = _
          rw [a2.fw a4 hΨ, a2.fw (a1 _ _ g1) hΨ, a2.fw (a1 _ _ g2) hΨ, hp, g3]
        · cases ha
    · cases ha
  | keccak ins outs f =>
    obtain ⟨-, hol, hN⟩ : ins.length = 17 ∧ outs.length = keccakOutCount f ∧
      KeccakHolds f (ins.map I.σ) (outs.map I.σ) := hN
    dsimp only at ha
    split at ha
    · next m0 m1 m2 m3 t b8 cap out x0 x1 g =>
      replace ha := ife_some ha; obtain ⟨hc, ha⟩ := ha
      replace ha := andThen_some ha; obtain ⟨ha, rfl⟩ := ha
      obtain ⟨hfl, hin⟩ := band_iff.mp hc
      obtain rfl := CheckS.sameFlags_eq hfl
      obtain ⟨i1, i2⟩ := atCells_ok hE h hin
      obtain ⟨Φ1, a1, a2, a3, a4⟩ := putRun_ok hO ht h ha
      refine .one a1 a2 (fun Ψ hΨ => ?_) fun v hv => (List.mem_append.mp hv).elim (fun hv => (i2 v hv).mono a1) (a3 v)
      show KeccakHolds g _ _
      have e1 := h.fws (hΨ.mono a1) _ (ins.map I.σ) (by rw [i1, List.map_map]; rfl)
      have e2 := a2.fws hΨ _ (outs.map I.σ) (by rw [a4, List.map_map]; rfl)
      rw [hol, List.map_map] at e2
      rw [← e1, ← e2] at hN
      exact hN
    · cases ha
  | hint _ | frameAddr _ _ => cases ha

/-! ## By what the cells hold -/

theorem hint_uses (h : Hint) : ∀ v ∈ hintUses h, v ∈ hintIn h ∨ v ∈ hintOut h := by
  intro v hv
  have hd : ∀ (d : Dest), ∀ v ∈ destUses d, v ∈ hintIn.heapIn d ∨ v ∈ hintOut.stackOut d := fun d v hv => by
    cases d <;> simp_all [destUses, hintIn.heapIn, hintOut.stackOut]
  cases h <;> simp only [hintUses, hintIn, hintOut, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    List.cons_append] at hv ⊢ <;> first | tauto | (have := hd ‹Dest› v; tauto)

/-- **An atom accepted by its cells.** -/
theorem atomD_ok (hO : InstOK e I) (h : Inv e I st Φ) (ht : Through I ss) {a : Atom} (hes : Ev.atom a ∈ I.es)
    (ha : atomD e ss st a = some st1) : Step e I Φ ps st1 ps (atomUses a) := by
  have hE := hO.toEnvOK
  obtain ⟨rd, hrd⟩ := hO.rd
  have hN : evNT rd I.σ (.atom a) := hO.hRd rd hrd _ hes
  -- nothing is written
  have done : ∀ {vs : List V}, (Inv e I st1 Φ ∧ ∀ v ∈ vs, Good I Φ v) → Step e I Φ ps st1 ps vs :=
    fun h1 => ⟨[], Φ, rfl, Le.refl _, h1.1, Ops.nil _ _, h1.2⟩
  cases a with
  | const d c =>
    refine done (knowIf_ok hE h (fun y hp hc => ⟨?_, by simp⟩) ha)
    obtain ⟨hy, hc⟩ := band_iff.mp hc
    refine .of_cell (hp.cell hy) ((show Φ y = _ from isDef_ok h hc).trans (congrArg some ?_))
    exact (word_limbsOf c).trans (show I.σ d = c from hN).symm
  | add d a b =>
    refine done (knowIf_ok hE h (fun y hp hc => ?_) ha)
    obtain ⟨hy, hc⟩ := band_iff.mp hc
    obtain ⟨x, hx, hc⟩ := hit_ok h hc
    split at hc
    · obtain ⟨wa, wb, h1, h2, h3⟩ := hx
      obtain ⟨ga, gb, wx, wy, g1, g2, g3, -⟩ := pair_words hE h hc
      rw [g1] at h1; rw [g2] at h2; cases h1; cases h2
      exact ⟨.of_cell (hp.cell hy) (h3.trans (congrArg some ((show I.σ d = _ from hN).trans g3).symm)),
        by simp [ga, gb]⟩
    · cases hc
  | mul d a b =>
    refine done (knowIf_ok hE h (fun y hp hc => ?_) ha)
    obtain ⟨x, hx, hc⟩ := hit_ok h hc
    split at hc
    · obtain ⟨wa, wb, h1, h2, h3⟩ := hx
      obtain ⟨⟨ga, gb⟩, wx, wy, g1, g2, g3⟩ := prodIs_ok hE h hc
      rw [g1] at h1; rw [g2] at h2; cases h1; cases h2
      exact ⟨hp.good.mpr ⟨_, h3, (show I.σ d = _ from hN).trans g3⟩, by simp [ga, gb]⟩
    · cases hc
  | copy d s =>
    refine done (knowIf_ok hE h (fun y hp hc => ?_) ha)
    obtain ⟨hy, hc⟩ := band_iff.mp hc
    have key : Good I Φ s → Φ y = some (I.σ s) → Good I Φ d ∧ ∀ v ∈ [s], Good I Φ v := fun g h1 =>
      ⟨.of_cell (hp.cell hy) (h1.trans (congrArg some (show I.σ d = I.σ s from hN).symm)), by simp [g]⟩
    rcases bor_iff.mp hc with hc | hc
    · exact key (atCell_ok hE h hc).1 (atCell_ok hE h hc).2
    · obtain ⟨x, hx, hc⟩ := hit_ok h hc
      split at hc
      · obtain ⟨wa, wb, h1, h2, h3⟩ := hx
        obtain ⟨g, wx, wy, g1, g2, g3⟩ := timesOne_ok hE h hc
        rw [g1] at h1; rw [g2] at h2; cases h1; cases h2
        exact key g (h3.trans (congrArg some g3.symm))
      · cases hc
  | assertEq a b =>
    obtain ⟨hc, h1⟩ := ife_some ha
    cases h1
    refine done ⟨h, ?_⟩
    unfold sameCell at hc
    split at hc
    · obtain ⟨h1, h2⟩ := band_iff.mp hc
      simpa [atomUses] using ⟨(atCell_ok hE h h2).1, known_good h h1⟩
    · split at hc
      · obtain ⟨h1, h2⟩ := band_iff.mp hc
        simpa [atomUses] using ⟨known_good h h1, (atCell_ok hE h h2).1⟩
      · cases hc
  | load d p off =>
    dsimp only [atomD] at ha
    split at ha
    · next A o hA =>
      obtain ⟨gp, wp, s, h1, hs, rfl⟩ := ptr_ok hE h hA
      refine done (knowIf_ok hE h (fun y hp hc => ?_) ha)
      obtain ⟨hy, hc⟩ := band_iff.mp hc
      obtain ⟨wp1, w, h2, h3, h4⟩ := isDef_ok h hc
      rw [h1] at h2; cases h2
      have h5 : LoadHolds rd (I.σ p) off (I.σ d) := hN
      rw [hs] at h5
      have hw : w = I.σ d := Option.some.inj ((h4 rd hrd).2.symm.trans (load_shift h5).2)
      exact ⟨.of_cell (hp.cell hy) (hw ▸ h3), by simp [gp]⟩
    · cases ha
  | hint hi =>
    obtain ⟨hin, h1⟩ := ife_some ha
    obtain ⟨Φ1, a1, a2, a3⟩ := putOwn_ok hO ht h h1
    exact ⟨[], Φ1, rfl, a1, a2, Ops.nil _ _, fun v hv => (hint_uses hi v hv).elim
      (fun h4 => (allKnown_ok h hin v h4).mono a1) (a3 v)⟩
  | frameAddr p run =>
    dsimp only [atomD] at ha
    split at ha
    · next r rs =>
      split at ha
      · next c st2 hb hn =>
        obtain ⟨hc, h1⟩ := ife_some ha
        obtain ⟨Φ1, a1, a2, a3⟩ := putOwn_ok hO ht h hn
        have hσ : I.σ p = I.fpw * ofK (addressOfIndex c) := by
          have := hO.haddr (p, r) (List.mem_filterMap.mpr ⟨_, hes, rfl⟩)
          rw [Inst.fpw, ofK_gpow_add, this]
          simp [cellP, cellV_loc hE.P hb]
        obtain ⟨i, y, rfl, hp, hc⟩ := pl_true hE.P hc
        have gp : Good I Φ1 ⟨[], 0, i⟩ := by
          rcases ife_cases hc with ⟨hy, hc⟩ | ⟨-, hc⟩
          · obtain ⟨z, g1, g2⟩ := mat_ok a2 (fun x hx => isFp_ok hE a2 hx) _ _ _ hc
            rw [ofBits_one, mul_one] at g2
            exact .of_cell (hp.cell hy) (by rw [hσ, ← g2]; exact g1)
          · obtain ⟨h2, h3⟩ := band_iff.mp hc
            exact hp.good.mpr ⟨_, isFp_ok hE a2 h2, by rw [Nat.eq_of_beq_eq_true h3]; exact hσ⟩
        obtain ⟨h1, gv⟩ := knowIf_ok hE a2 (fun _ _ _ => ⟨gp, a3⟩) h1
        exact ⟨[], Φ1, rfl, a1, h1, Ops.nil _ _, gv⟩
      · cases ha
    · cases ha
  | assertNe | assertInK | keccak | rangeCheck | touch => cases ha

end

end
end LeanVM.Compiler.CheckC
