/-
  LeanVM.Compiler.Check.Complete.Frame.Step

  The words the walk's operations fix.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Inv

/-!
# The operations of the walk are right

Each operation that writes cells fixes words with which the state after it is true: `put`, for the values of the core
(`put_ok`), `news`, for the cells of a call or a chain (`news_ok`), and `drain`, for the instructions that define a cell
from cells already written (`drain_ok`).
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

/-- What the walk takes of the instance. -/
structure InstOK (e : Env) (I : Inst) : Prop extends EnvOK e I where
  kconst : ∀ x y z, I.kw (.const x y z) = Core.word x y z
  rd : ∃ rd, I.Rd rd
  hRd : ∀ rd, I.Rd rd → ∀ ev ∈ I.es, evNT rd I.σ ev
  /-- The path's frame addresses are those of their runs. -/
  haddr : ∀ q ∈ addrs I.es, I.σ q.1 = ofK (addressOfIndex (I.fp + (cellP I.locs q.2).getD 0))

/-- The path goes through the statements `ss`. -/
def Through (I : Inst) (ss : List Stmt) : Prop :=
  walk I.σ ss ≠ .stuck ∧ ∀ ev ∈ outEs (walk I.σ ss), ev ∈ I.es

theorem Through.nil (I : Inst) : Through I [] := ⟨by simp [walk], fun _ h => by simp [walk, outEs] at h⟩

theorem Through.tail {I : Inst} {s : Stmt} {ss : List Stmt} (h : Through I (s :: ss)) {es : List Ev}
    (hs : walk1 I.σ s = .fall es) : Through I ss ∧ ∀ ev ∈ es, ev ∈ I.es := by
  obtain ⟨hns, he⟩ := h
  have hw : walk I.σ (s :: ss) = (walk I.σ ss).pre es := by rw [walk, hs]; rfl
  have hns2 : walk I.σ ss ≠ .stuck := fun h => hns (by rw [hw, h]; rfl)
  rw [hw, outEs_pre hns2] at he
  exact ⟨⟨hns2, fun ev hev => he ev (List.mem_append_right _ hev)⟩, fun ev hev => he ev (List.mem_append_left _ hev)⟩

section

variable {e : Env} {I : Inst} {st st1 : CSt} {Φ : PF} {ps ps1 : List PStmt} {ss : List Stmt}

/-! ## Values that get their cells -/

/-- **The value is equal on the path** to one that satisfies `p`: the statement that equates them is passed. -/
theorem eqP_ok (hO : InstOK e I) {d : V} {p : V → Bool} : ∀ {ss : List Stmt}, eqP d p ss = true → Through I ss →
    ∃ y, p y = true ∧ I.σ d = I.σ y
  | .atom a :: ss, h, ht => by
    obtain ⟨ht1, hes⟩ := ht.tail (es := [.atom a]) rfl
    obtain ⟨rd, hrd⟩ := hO.rd
    have hev : evNT rd I.σ (.atom a) := hO.hRd rd hrd _ (hes _ (List.mem_singleton_self _))
    have key : ∀ u w : V, I.σ u = I.σ w → ife (band (decide (u = d)) (p w)) true
        (ife (band (decide (w = d)) (p u)) true (eqP d p ss)) = true → ∃ y, p y = true ∧ I.σ d = I.σ y := by
      intro u w he h
      rcases ife_cases h with ⟨h, -⟩ | ⟨-, h⟩
      · obtain ⟨h1, h2⟩ := band_iff.mp h
        obtain rfl := of_decide_eq_true h1
        exact ⟨w, h2, he⟩
      · rcases ife_cases h with ⟨h, -⟩ | ⟨-, h⟩
        · obtain ⟨h1, h2⟩ := band_iff.mp h
          obtain rfl := of_decide_eq_true h1
          exact ⟨u, h2, he.symm⟩
        · exact eqP_ok hO h ht1
    cases a with
    | assertEq u w =>
      refine key u w ?_ h
      have h1 : I.σ u + I.σ w = 0 := hev
      rwa [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h1
    | copy u w => exact key u w hev h
    | _ => exact eqP_ok hO (ss := ss) h ht1
  | .call f as rs :: ss, h, ht => eqP_ok hO (ss := ss) h (ht.tail (es := [.call f as rs]) rfl).1
  | [], h, _ | .ite _ _ _ :: _, h, _ | .match_ _ _ :: _, h, _ | .callIf _ _ _ :: _, h, _
  | .dispatch _ _ _ _ :: _, h, _ | .ret _ :: _, h, _ => by cases h

/-- **A value put in a cell** is there, and is known. -/
theorem put_ok (hO : InstOK e I) (h : Inv e I st Φ) (ht : Through I ss) {v : V} {c : ℕ}
    (hc : put e ss st v c = some st1) : ∃ Φ1, Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ Good I Φ1 v ∧ Φ1 c = some (I.σ v) := by
  have hE := hO.toEnvOK
  obtain ⟨i, y, rfl, hp, hc⟩ := pl_some hE.P hc
  rcases ife_cases hc with ⟨hk, hc⟩ | ⟨-, hc⟩
  · obtain ⟨ha, hc⟩ := ife_some hc
    cases hc
    exact ⟨Φ, Le.refl _, h, h.k i hk, isAt_ok h hp (h.k i hk) ha⟩
  · obtain ⟨hyc, hc⟩ := ife_some hc
    obtain ⟨hy, hyc⟩ := band_iff.mp hyc
    obtain rfl := Nat.eq_of_beq_eq_true hyc
    have hl := hp.cell hy
    rcases ife_cases hc with ⟨-, hc⟩ | ⟨hW, hc⟩
    · obtain ⟨hq, hc⟩ := ife_some hc
      cases hc
      obtain ⟨u, h1, h2⟩ := eqP_ok hO (band_iff.mp hq).2 ht
      have hw : Φ y = some (I.σ ⟨[], 0, i⟩) := by rw [h2]; exact (atCell_ok hE h h1).2
      exact ⟨Φ, Le.refl _, h.know (.of_cell hl hw), .of_cell hl hw, hw⟩
    · obtain ⟨hs, hc⟩ := ife_some hc
      cases hc
      obtain ⟨Φ1, h1, h2, h3⟩ := h.wr hE (fr_iff.mpr ⟨hW, Nat.blt_eq.mp hs⟩) (I.σ ⟨[], 0, i⟩)
      exact ⟨Φ1, h1, h2.know (.of_cell hl h3), .of_cell hl h3, h3⟩

theorem puts_ok (hO : InstOK e I) (ht : Through I ss) : ∀ {vs : List V} {cs : List ℕ} {st : CSt} {Φ : PF},
    Inv e I st Φ → puts e ss vs cs st = some st1 →
      ∃ Φ1, Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ (∀ v ∈ vs, Good I Φ1 v) ∧ cs.map Φ1 = vs.map fun v => some (I.σ v)
  | [], [], _, Φ, h, hc => by cases hc; exact ⟨Φ, Le.refl _, h, by simp, rfl⟩
  | v :: vs, c :: cs, st, Φ, h, hc => by
    rw [puts] at hc
    split at hc
    · next st2 h2 =>
      obtain ⟨Φ1, a1, a2, a3, a4⟩ := put_ok hO h ht h2
      obtain ⟨Φ2, b1, b2, b3, b4⟩ := puts_ok hO ht a2 hc
      exact ⟨Φ2, a1.trans b1, b2, List.forall_mem_cons.mpr ⟨a3.mono b1, b3⟩,
        by rw [List.map_cons, List.map_cons, b4, b1 _ _ a4]⟩
    · cases hc
  | [], _ :: _, _, _, _, hc | _ :: _, [], _, _, _, hc => by cases hc

theorem putRun_ok (hO : InstOK e I) (ht : Through I ss) : ∀ {vs : List V} {c : ℕ} {st : CSt} {Φ : PF},
    Inv e I st Φ → putRun e ss vs c st = some st1 → ∃ Φ1, Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ (∀ v ∈ vs, Good I Φ1 v) ∧
      ((List.range vs.length).map (c + ·)).map Φ1 = vs.map fun v => some (I.σ v)
  | [], _, _, Φ, h, hc => by cases hc; exact ⟨Φ, Le.refl _, h, by simp, rfl⟩
  | v :: vs, c, st, Φ, h, hc => by
    rw [putRun] at hc
    split at hc
    · next st2 h2 =>
      rw [natSeqK_eq] at hc
      obtain ⟨Φ1, a1, a2, a3, a4⟩ := put_ok hO h ht h2
      obtain ⟨Φ2, b1, b2, b3, b4⟩ := putRun_ok hO ht a2 hc
      refine ⟨Φ2, a1.trans b1, b2, List.forall_mem_cons.mpr ⟨a3.mono b1, b3⟩, ?_⟩
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_cons, ← b4]
      simp only [Nat.add_zero, b1 _ _ a4, List.map_map]
      congr 1
      refine List.map_congr_left fun k _ => congrArg Φ2 ?_
      show c + (k + 1) = c + 1 + k
      omega
    · cases hc

theorem putOwn_ok (hO : InstOK e I) (ht : Through I ss) : ∀ {vs : List V} {st : CSt} {Φ : PF},
    Inv e I st Φ → putOwn e ss vs st = some st1 → ∃ Φ1, Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ ∀ v ∈ vs, Good I Φ1 v
  | [], _, Φ, h, hc => by cases hc; exact ⟨Φ, Le.refl _, h, fun _ h => nomatch h⟩
  | v :: vs, st, Φ, h, hc => by
    rw [putOwn] at hc
    split at hc
    · split at hc
      · next st2 h2 =>
        obtain ⟨Φ1, a1, a2, a3, -⟩ := put_ok hO h ht h2
        obtain ⟨Φ2, b1, b2, b3⟩ := putOwn_ok hO ht a2 hc
        exact ⟨Φ2, a1.trans b1, b2, List.forall_mem_cons.mpr ⟨a3.mono b1, b3⟩⟩
      · cases hc
    · cases hc

theorem put2_ok (hO : InstOK e I) (h : Inv e I st Φ) (ht : Through I ss) {a b : V} {x y : ℕ}
    (hc : put2 e ss st a b x y = some st1) : ∃ Φ1, Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ Good I Φ1 a ∧ Good I Φ1 b ∧
      (Φ1 x = some (I.σ a) ∧ Φ1 y = some (I.σ b) ∨ Φ1 x = some (I.σ b) ∧ Φ1 y = some (I.σ a)) := by
  unfold put2 at hc
  split at hc
  · next h1 =>
    cases hc
    obtain ⟨Φ1, a1, a2, a3, a4⟩ := puts_ok hO ht h h1
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at a4
    exact ⟨Φ1, a1, a2, a3 a (by simp), a3 b (by simp), Or.inl a4⟩
  · obtain ⟨Φ1, a1, a2, a3, a4⟩ := puts_ok hO ht h hc
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at a4
    exact ⟨Φ1, a1, a2, a3 a (by simp), a3 b (by simp), Or.inr a4.symm⟩

/-- **New cells get any words.** -/
theorem news_ok (hE : EnvOK e I) : ∀ {cs : List ℕ} {st : CSt} {Φ : PF} (ws : List E), cs.length = ws.length →
    Inv e I st Φ → news e cs st = some st1 → ∃ Φ1, Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ cs.map Φ1 = ws.map some
  | [], _, Φ, [], _, h, hc => by cases hc; exact ⟨Φ, Le.refl _, h, rfl⟩
  | c :: cs, st, Φ, w :: ws, hl, h, hc => by
    obtain ⟨hf, hc⟩ := ife_some hc
    obtain ⟨Φ1, a1, a2, a3⟩ := h.wr hE hf w
    obtain ⟨Φ2, b1, b2, b3⟩ := news_ok hE ws (Nat.succ.inj hl) a2 hc
    exact ⟨Φ2, a1.trans b1, b2, by rw [List.map_cons, List.map_cons, b3, b1 _ _ a3]⟩

/-- The cells `cs` hold the words of `vs`. -/
theorem atCells_ok (hE : EnvOK e I) (h : Inv e I st Φ) : ∀ {vs : List V} {cs : List ℕ}, atCells e st vs cs = true →
    (cs.map Φ = vs.map fun v => some (I.σ v)) ∧ ∀ v ∈ vs, Good I Φ v
  | [], [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | v :: vs, c :: cs, hc => by
    obtain ⟨h1, h2⟩ := band_iff.mp hc
    obtain ⟨h3, h4⟩ := atCells_ok hE h (vs := vs) h2
    obtain ⟨h5, h6⟩ := atCell_ok hE h h1
    exact ⟨by rw [List.map_cons, List.map_cons, h3, h6], List.forall_mem_cons.mpr ⟨h5, h4⟩⟩
  | [], _ :: _, hc | _ :: _, [], hc => by cases hc

theorem words_get {vs : List V} {cs : List ℕ} (h : cs.map Φ = vs.map fun v => some (I.σ v)) :
    cs.length = vs.length ∧ ∀ k (hk : k < cs.length) (hk1 : k < vs.length), Φ cs[k] = some (I.σ vs[k]) := by
  refine ⟨by simpa using congrArg List.length h, fun k hk hk1 => ?_⟩
  have := congrArg (·[k]?) h
  simpa [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk1] using this

/-- Cells whose fixed words are known have them on the frame. -/
theorem Inv.fws (h : Inv e I st Φ) {Ψ : ℕ → E} (hΨ : Ext Φ Ψ) :
    ∀ (cs : List ℕ) (ws : List E), cs.map Φ = ws.map some → cs.map (Complete.fw I Ψ) = ws
  | [], [], _ => rfl
  | c :: cs, w :: ws, hc => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at hc
    rw [List.map_cons, h.fw hc.1 hΨ, h.fws hΨ cs ws hc.2]
  | [], _ :: _, hc | _ :: _, [], hc => by cases hc

/-! ## Straight-line instructions -/

/-- Straight-line instructions that hold on every frame the fixed words allow. -/
def Ops (I : Inst) (Φ : PF) (ops : List PStmt) : Prop :=
  ∀ s ∈ ops, ∃ h o, s = PStmt.op h o ∧ ∀ Ψ, Ext Φ Ψ → OpW I Ψ o

theorem Ops.nil (I : Inst) (Φ : PF) : Ops I Φ [] := fun _ h => nomatch h

theorem Ops.cons {h : List LHint} {o : LOp} {ops : List PStmt} (ho : ∀ Ψ, Ext Φ Ψ → OpW I Ψ o) (hs : Ops I Φ ops) :
    Ops I Φ (.op h o :: ops) := List.forall_mem_cons.mpr ⟨⟨h, o, rfl, ho⟩, hs⟩

theorem Ops.mono {Φ1 : PF} (hl : Le Φ Φ1) {ops : List PStmt} (h : Ops I Φ ops) : Ops I Φ1 ops := fun s hs =>
  let ⟨a, b, c, d⟩ := h s hs
  ⟨a, b, c, fun Ψ hΨ => d Ψ (hΨ.mono hl)⟩

/-- The instruction that computes the cell `n` by a definition. -/
def Def.op (n : ℕ) : Def → LOp
  | .const x y z => .set n (.const x y z)
  | .xor a b => .xor a b n
  | .mul a b => .mul a b n
  | .load p off => .deref p off n .cell
  | .fpw => .deref n 0 0 .fp
  | .self => .deref n 0 (n + 1) .cell

/-- **The instruction of a definition holds where the definition is true.** -/
theorem DefOK.op (hO : InstOK e I) (h : Inv e I st Φ) {n : ℕ} {Ψ : ℕ → E} (hΨ : Ext Φ Ψ) :
    ∀ {x : Def}, x ≠ .fpw → x ≠ .self → DefOK I Φ n x → OpW I Ψ (x.op n)
  | .const x y z, _, _, hd => .inl ⟨(h.dom _ _ hd).2.2.1, (h.fw hd hΨ).trans (hO.kconst x y z).symm⟩
  | .xor a b, _, _, ⟨wa, wb, h1, h2, h3⟩ | .mul a b, _, _, ⟨wa, wb, h1, h2, h3⟩ => by
    show Complete.fw I Ψ n = _
    rw [h.fw h1 hΨ, h.fw h2 hΨ, h.fw h3 hΨ]
  | .load p off, _, _, ⟨wp, w, h1, h2, h3⟩ => by
    obtain ⟨rd, hrd⟩ := hO.rd
    refine ⟨by rw [h.fw h1 hΨ]; exact (h3 rd hrd).1, fun ht => absurd ht (h.dom _ _ h2).2.2.2, fun _ rd _ hr => ?_⟩
    rw [h.fw h1 hΨ, h.fw h2 hΨ]
    exact (h3 rd hr).2
  | .fpw, h1, _, _ => absurd rfl h1
  | .self, _, h1, _ => absurd rfl h1

theorem defC_ok (hE : EnvOK e I) (h : Inv e I st Φ) {c : ℕ} {x : Def} (w : E)
    (hd : ∀ Φ1, Le Φ Φ1 → Φ1 c = some w → DefOK I Φ1 c x) (hc : defC e st c x = some st1) :
    ∃ Φ1, Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ DefOK I Φ1 c x := by
  obtain ⟨hf, hc⟩ := ife_some hc
  cases hc
  obtain ⟨Φ1, h1, h2, h3⟩ := h.wr hE hf w
  exact ⟨Φ1, h1, h2.df (hd Φ1 h1 h3) true, hd Φ1 h1 h3⟩

/-- **An instruction that needs no core statement holds**, its cell given its word. -/
theorem drainOp_ok (hO : InstOK e I) (h : Inv e I st Φ) {o : LOp} (hc : drainOp e st o = some st1) :
    ∃ Φ1, Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ ∀ Ψ, Ext Φ1 Ψ → OpW I Ψ o := by
  have hE := hO.toEnvOK
  have one : ∀ {c : ℕ} {x : Def} (w : E), x ≠ .fpw → x ≠ .self → (∀ Φ1, Le Φ Φ1 → Φ1 c = some w → DefOK I Φ1 c x) →
      defC e st c x = some st1 → ∃ Φ1, Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ ∀ Ψ, Ext Φ1 Ψ → OpW I Ψ (x.op c) :=
    fun w n1 n2 hd hc =>
      let ⟨Φ1, h1, h2, h3⟩ := defC_ok hE h w hd hc
      ⟨Φ1, h1, h2, fun _ hΨ => h3.op hO h2 hΨ n1 n2⟩
  -- the pointer to the next cell, which holds the frame pointer
  have ptr : ∀ {Φ1 : PF} {st2 : CSt} {q : ℕ}, Inv e I st2 Φ1 → DefOK I Φ1 q .self → DefOK I Φ1 (q + 1) .fpw →
      ∀ Ψ, Ext Φ1 Ψ → IsInK (Complete.fw I Ψ q) ∧ Complete.fw I Ψ q = ofK (addressOfIndex (I.fp + (q + 1))) ∧
        ∀ rd, FrameRd I Ψ rd → rd ((Complete.fw I Ψ q).limb 0 * addressOfIndex 0) = some I.fpw := by
    intro Φ1 st2 q h1 hq hf Ψ hΨ
    have hc := h1.dom _ _ hf
    rw [h1.fw hq hΨ]
    refine ⟨isInK_ofK _, rfl, fun rd hr => ?_⟩
    rw [Complete.limb_ofK, idx_mul, Nat.add_zero, hr.2.2 _ hc.2.1 hc.2.2.1 hc.2.2.2, hΨ _ _ hf]
  unfold drainOp at hc
  split at hc
  · next c x y z => exact one (x := .const x y z) _ (by simp) (by simp) (fun _ _ h => h) hc
  · next a b c =>
    obtain ⟨hl, hc⟩ := ife_some hc
    obtain ⟨⟨wa, ha⟩, wb, hb⟩ := (band_iff.mp hl).imp (h.lv a) (h.lv b)
    exact one (x := .xor a b) (wa + wb) (by simp) (by simp) (fun Φ1 hl h => ⟨wa, wb, hl _ _ ha, hl _ _ hb, h⟩) hc
  · next a b c =>
    obtain ⟨hl, hc⟩ := ife_some hc
    obtain ⟨⟨wa, ha⟩, wb, hb⟩ := (band_iff.mp hl).imp (h.lv a) (h.lv b)
    exact one (x := .mul a b) (wa * wb) (by simp) (by simp) (fun Φ1 hl h => ⟨wa, wb, hl _ _ ha, hl _ _ hb, h⟩) hc
  · next q =>
    split at hc
    · next st2 h2 =>
      obtain ⟨Φ1, a1, a2, a3⟩ := defC_ok hE h (x := .self) _ (fun _ _ h => h) h2
      obtain ⟨Φ2, b1, b2, b3⟩ := defC_ok hE a2 (x := .fpw) _ (fun _ _ h => h) hc
      exact ⟨Φ2, a1.trans b1, b2, fun Ψ hΨ =>
        let ⟨p1, p2, p3⟩ := ptr b2 (a3.mono b1) b3 Ψ hΨ
        ⟨p1, p2, fun rd hr _ => p3 rd hr⟩⟩
    · cases hc
  · next q d =>
    obtain ⟨hq, hc⟩ := ife_some hc
    cases hc
    simp only [band_iff, Nat.beq_eq] at hq
    obtain ⟨rfl, hq, hf⟩ := hq
    have hf := isDef_ok h hf
    refine ⟨Φ, Le.refl _, h, fun Ψ hΨ => ?_⟩
    obtain ⟨p1, -, p3⟩ := ptr h (isDef_ok h hq) hf Ψ hΨ
    exact ⟨p1, fun ht => absurd ht (h.dom _ _ hf).2.2.2, fun _ rd hr _ => by
      rw [h.fw hf hΨ]; exact p3 rd hr⟩
  · cases hc

/-- **The jump table slots a block writes past the frame** have their words. -/
theorem tabRun_ok (hE : EnvOK e I) (hc : tabRun e ps = true) (Φ : PF) : Ops I Φ ps := by
  have key : ∀ {ps : List PStmt} {vs : List KVal} {c : ℕ}, setsB c ps vs = true →
      (∀ i k, vs[i]? = some k → ((∃ f i, k = .at f i) ∨ ∃ f, k = .entry f) → I.tab (c + i) k) → Ops I Φ ps := by
    intro ps
    induction ps with
    | nil => exact fun _ _ => Ops.nil _ _
    | cons s ps ih =>
      intro vs c h ht
      unfold setsB at h
      split at h
      · exact absurd ‹s :: ps = []› (List.cons_ne_nil _ _)
      · next heq =>
        cases heq
        simp only [Bool.and_eq_true, Nat.beq_eq] at h
        obtain ⟨rfl, hk, h⟩ := h
        obtain ⟨rfl, hk⟩ := KVal.eq_of_entryEq hk
        refine Ops.cons (fun _ _ => .inr (ht 0 _ rfl hk)) (ih h fun i k hi hk => ?_)
        rw [Nat.succ_add_eq_add_succ]
        exact ht (i + 1) k hi hk
      · cases h
  unfold tabRun at hc
  split at hc
  · next c k ps' =>
    obtain ⟨h1, h2⟩ := band_iff.mp hc
    have h1 := Nat.le_of_ble_eq_true h1
    rw [hE.size] at h1
    refine key h2 fun i k hi hk => ?_
    rw [List.getElem?_take] at hi
    split at hi
    · rw [List.getElem?_drop, hE.size] at hi
      have := hE.tabs _ _ hi hk
      rwa [show I.size + (Nat.sub c I.size + i) = c + i by simp only [Nat.sub_eq]; omega] at this
    · cases hi
  · cases hc

/-- **The drained instructions define their cells.** -/
theorem drain_ok (hO : InstOK e I) : ∀ {ps : List PStmt} {st : CSt} {Φ : PF}, Inv e I st Φ →
    drain e ps st = (st1, ps1) → ∃ ops Φ1, ps = ops ++ ps1 ∧ Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ Ops I Φ1 ops := by
  have stop : ∀ {ps : List PStmt} {st : CSt} {Φ : PF}, Inv e I st Φ → (st, ps) = (st1, ps1) →
      ∃ ops Φ1, ps = ops ++ ps1 ∧ Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ Ops I Φ1 ops := fun {ps st Φ} h he => by
    cases he; exact ⟨[], Φ, rfl, Le.refl _, h, Ops.nil _ _⟩
  intro ps
  induction ps with
  | nil => exact fun h hc => stop h hc
  | cons s ps ih =>
    intro st Φ h hc
    cases s with
    | op hh o =>
      rw [drain] at hc
      split at hc
      · next st2 h2 =>
        obtain ⟨Φ1, a1, a2, a3⟩ := drainOp_ok hO h h2
        obtain ⟨ops, Φ2, rfl, b1, b2, b3⟩ := ih a2 hc
        exact ⟨_ :: ops, Φ2, rfl, a1.trans b1, b2, Ops.cons (fun Ψ hΨ => a3 Ψ (hΨ.mono b1)) b3⟩
      · exact stop h hc
    | _ => exact stop h hc

end

end
end LeanVM.Compiler.CheckC
