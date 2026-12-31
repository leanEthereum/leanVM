/-
  LeanVM.Compiler.Check.Complete.Frame.Walk

  What an accepted run of statements is, and how runs compose.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Atoms
public import LeanVM.Core.Memory.SelArm

/-!
# Accepted statements have their words

`Walks e ss st ps r`: the core statements `ss`, placed as `ps`, end as `r` from the state `st`. On the path of a
valuation, there are words fixing a frame that extends the one they start from; on every such frame the placed
statements have their words (`BlkW`), every value the path reads is in its place, and the state they end in is true of
the frame. The walk proves it of a whole block, a piece of the walk of a run of statements, and `Walks.append` puts
them together.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

/-- What the walk takes of the layout and of the memories. -/
structure SiteOK {κ₀ : ℕ} (Γ : Site κ₀) (Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop)
    (cl : List Call) (ctx : Compiler.Ctx) (e : Env) (I : Inst) : Prop extends InstOK e I where
  hok : OpOK Γ I Ag cl
  hI : I.Ok
  hAg : AgOwn I Ag
  hKid : AgKids ctx I Ag cl
  hkw : ∀ k, I.kw k = kwOf Γ k
  hent : ∀ g, kwOf Γ (.entry g) = ofK (addressOfIndex (Γ.ent g))
  hlocB : ∀ q, q ≤ I.ops.length → kwOf Γ (.local q) = Γ.tgt q
  hid : ctx.id = e.id
  hmain : ctx.isMain = (e.id == 1)
  /-- A registered loop helper's frame size in the layout is its own. -/
  hframe : e.reg = true → Γ.frame = I.size ∧ I.loopH = true
  /-- The constants given are constant parameters of the function. -/
  hkcs : ∀ x ∈ e.kcs, ∃ y ∈ constsOf ctx.loops e.id, x = (y.1, limbsOf y.2)
  /-- The jump tables of callees are in the layout. -/
  hshared : ∀ p ∈ e.shared, ∀ σ' Ψ kh κ (L : MemoryImage κ), Ag σ' Ψ kh κ L → ∀ j (hj : j < p.1.length),
    L.read (addressOfIndex (Γ.l.tablesBase + (p.2 + j))) = some (ofK (addressOfIndex (Γ.ent p.1[j])))

/-- The returned values are in the return cells. -/
def RetCells (e : Env) (I : Inst) (o : Out) : Prop :=
  ∀ es vs, o = .ret es vs → e.id ≠ 1 → ∀ k (hk : k < vs.length), I.locs[vs[k]]? = some (.cell (3 + e.nargs + k))

/-- The fixed words are cells of the frame past the header, none a temporary's. -/
def Bd (I : Inst) (Φ : PF) : Prop := ∀ n w, Φ n = some w → 2 ≤ n ∧ n < I.size ∧ ¬ I.tc n

theorem Inv.bd {e : Env} {I : Inst} {st : CSt} {Φ : PF} (h : Inv e I st Φ) : Bd I Φ := fun n w hn => (h.dom n w hn).2

section

variable {κ₀ : ℕ} (Γ : Site κ₀) (Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop) (cl : List Call)
  (ctx : Compiler.Ctx) (e : Env) (I : Inst)

/-- The result of the walk of `ss` from the placed statements `ps` at `pos`, on the path `o`. -/
def Post (Φ : PF) (ps : List PStmt) (r : Res) (ss tl : List Stmt) (o : Out) (i₀ pos : ℕ) : Prop :=
  ∃ blk ps1 Φ1, ps = blk ++ ps1 ∧ Le Φ Φ1 ∧ BlkW Γ I ctx Ag cl (Ext Φ1) blk ss tl o i₀ pos ∧
    (∀ v ∈ pathVals I.σ ss o, Good I Φ1 v) ∧ (∀ es, o = .fall es → ∃ st1, r = .fall st1 ps1 ∧ Inv e I st1 Φ1) ∧
    RetCells e I o ∧ Bd I Φ1

/-- What the walk of the core statements `ss` on the path `o` asks of where they are. -/
structure Pre (ps : List PStmt) (ss : List Stmt) (o : Out) (i₀ pos : ℕ) : Prop where
  uses : ∀ v ∈ Stmt.usesList ss, v ∉ I.tmps
  tmps : ∀ t ∈ Stmt.tmpsList ss, t ∈ I.tmps
  ns : o ≠ .stuck
  es : ∀ ev ∈ outEs o, ev ∈ I.es
  cl : ∀ j < (calls (outEs o)).length, cl[i₀ + j]? = (calls (outEs o))[j]?
  ops : OpsIn I pos (blockOps ps pos)
  fills : Complete.FillsIn Γ Ag pos ps

end

/-- **The statements `ss`, placed as `ps`, are accepted** from the state `st`, and end as `r`; `rest` are statements
after them, on the path if they fall through. -/
def Walks (e : Env) (ss : List Stmt) (st : CSt) (ps : List PStmt) (r : Res) (rest : List Stmt := []) : Prop :=
  ∀ ⦃κ₀ : ℕ⦄ ⦃Γ : Site κ₀⦄ ⦃Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop⦄ ⦃cl : List Call⦄
    ⦃ctx : Compiler.Ctx⦄ ⦃I : Inst⦄, SiteOK Γ Ag cl ctx e I → ∀ ⦃Φ : PF⦄ (tl : List Stmt) (i₀ pos : ℕ), Inv e I st Φ →
      (∀ es, walk I.σ ss = .fall es → Through I rest) → Pre Γ Ag cl I ps ss (walk I.σ ss) i₀ pos →
      Post Γ Ag cl ctx e I Φ ps r ss tl (walk I.σ ss) i₀ pos

section

variable {κ₀ : ℕ} {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {e : Env} {I : Inst} {st st1 : CSt} {Φ : PF} {ps ps1 : List PStmt} {r : Res}
  {a b ss rest : List Stmt}

/-! ## Pieces -/

theorem ext_le {Φ Φ1 : PF} (h : Le Φ Φ1) : Stronger (Ext Φ1) (Ext Φ) := fun _ hΨ => hΨ.mono h

/-- The word of a fixed cell on the patched frame. -/
theorem Inv.fwd (h : Inv e I st Φ) {n : ℕ} {w : E} (hn : Φ n = some w) {Ψ : ℕ → E} (hΨ : Ext Φ Ψ)
    (σ' : Val) (kh : ℕ → E × E) : Complete.fwd I.hdr ⟨patchT I Ψ σ', kh⟩ n = w :=
  (fwd_patchT (h.dom n w hn).2.1 (h.dom n w hn).2.2.2).trans (hΨ n w hn)

theorem Inv.slot (h : Inv e I st Φ) {n : ℕ} {w : E} (hn : Φ n = some w) {Φ1 : PF} (hl : Le Φ Φ1) :
    2 ≤ n ∧ n < I.size ∧ ∀ Ψ, Ext Φ1 Ψ → Ψ n = w :=
  ⟨(h.dom n w hn).2.1, (h.dom n w hn).2.2.1, fun _ hΨ => hΨ n w (hl _ _ hn)⟩

/-- The memories hold the patched frame. -/
theorem SiteOK.rds (hS : SiteOK Γ Ag cl ctx e I) (Ψ : ℕ → E) (σ' : Val) (kh : ℕ → E × E) :
    Rds (Ag σ' Ψ kh) I.fp I.size (Complete.fwd I.hdr ⟨patchT I Ψ σ', kh⟩) :=
  fun κ L hL n hn => hS.hAg σ' Ψ kh κ L hL n hn

theorem inK_of (hS : SiteOK Γ Ag cl ctx e I) {c : V} (h : Ev.inK c ∈ I.es) : IsInK (I.σ c) := by
  obtain ⟨rd, hrd⟩ := hS.rd
  simpa [evNT, Ev.Holds] using hS.hRd rd hrd (.inK c) h

/-- Straight-line instructions are the words of a block of atoms. -/
theorem blkW_ops (hok : OpOK Γ I Ag cl) {blk : List PStmt} {tl : List Stmt} {es : List Ev} {i₀ pos : ℕ}
    (hss : ctrlSplit (ss ++ tl) = ctrlSplit tl) (hc : calls es = []) (h : Ops I Φ blk) :
    BlkW Γ I ctx Ag cl (Ext Φ) blk ss tl (.fall es) i₀ pos := by
  refine ⟨[], by simp [outEs, hc], HsOk.nil _ _ _,
    fun _ _ Ψ hΨ σ' hσ kh cs ks next kj kret khalt hbo hcs _ hk => ?_⟩
  refine wLc_ops hok hΨ hσ kh blk h pos hbo cs ks next kj kret khalt ?_
  have := hk cs (hcs.trans hss)
  simpa [hc] using this

theorem Pre.drained {ops : List PStmt} {o : Out} {i₀ pos : ℕ} (h : Pre Γ Ag cl I (ops ++ ps) ss o i₀ pos) :
    Pre Γ Ag cl I ps ss o i₀ (pos + blockSize ops) :=
  { h with
    ops := by
      have := h.ops
      rw [bops_append] at this
      have := this.right
      rwa [blockOps_length] at this
    fills := h.fills.drop }

/-- What a placed statement and its core statement are checked for. -/
theorem Pre.first {X : PStmt} {o : Out} {i₀ pos : ℕ} (h : Pre Γ Ag cl I (X :: ps) ss o i₀ pos) :
    OpsIn I pos (stmtOps X pos) ∧ Complete.FillsIn Γ Ag pos [X] := by
  have ho := h.ops
  rw [← List.singleton_append, bops_append] at ho
  have hf := h.fills
  rw [← List.singleton_append] at hf
  exact ⟨by simpa [blockOps] using ho.left, hf.left⟩

/-- **A position in a placed statement, or right after it, is one of the function's**: the word of its `SET` is its
target. A call's return address is one. -/
theorem SiteOK.kwLocal (hS : SiteOK Γ Ag cl ctx e I) {X : PStmt} {o : Out} {i₀ pos q : ℕ}
    (hp : Pre Γ Ag cl I (X :: ps) ss o i₀ pos) (hq : pos < q ∧ q ≤ pos + stmtSize X) : I.kw (.local q) = Γ.tgt q := by
  have hl := stmtOps_length X pos
  have := hp.first.1.len fun h0 => by rw [h0, List.length_nil] at hl; omega
  exact (hS.hkw _).trans (hS.hlocB q (by omega))

theorem RetCells.pre {o : Out} {es : List Ev} (h : RetCells e I o) : RetCells e I (o.pre es) := by
  intro es1 vs he
  cases o with
  | ret es2 vs2 => cases he; exact h es2 vs rfl
  | fall _ | stuck => cases he

/-! ## Two runs of statements -/

/-- The selectors read on the path of two runs. -/
theorem pathSels_append {σ : Val} {b : List Stmt} {v : V} : ∀ {a : List Stmt}, v ∈ pathSels σ (a ++ b) →
    v ∈ pathSels σ a ∨ (∃ es, walk σ a = .fall es) ∧ v ∈ pathSels σ b
  | [], h => Or.inr ⟨⟨[], by rw [walk]⟩, h⟩
  | s :: a, h => by
    rw [List.cons_append, pathSels] at h
    rw [pathSels, walk]
    cases hs : walk1 σ s with
    | fall es =>
      simp only [hs, List.mem_append] at h ⊢
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · rcases pathSels_append h with h | ⟨⟨es1, he⟩, h⟩
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨⟨es ++ es1, by rw [he]; rfl⟩, h⟩
    | ret => simp only [hs] at h ⊢; exact Or.inl h
    | stuck => simp only [hs] at h ⊢; exact Or.inl h

theorem Pre.left {i₀ pos : ℕ} (h : Pre Γ Ag cl I ps (a ++ b) (walk I.σ (a ++ b)) i₀ pos) :
    Pre Γ Ag cl I ps a (walk I.σ a) i₀ pos ∧ ∀ es, walk I.σ a = .fall es → Through I b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [usesList_append] at h1
  rw [tmpsList_append] at h2
  rw [walk_append] at h3 h4 h5
  have hu := fun v hv => h1 v (List.mem_append_left _ hv)
  have ht := fun v hv => h2 v (List.mem_append_left _ hv)
  cases ha : walk I.σ a with
  | stuck => rw [ha] at h3; exact absurd rfl h3
  | ret es vs => rw [ha] at h3 h4 h5; exact ⟨⟨hu, ht, h3, h4, h5, h6, h7⟩, fun _ h => nomatch h⟩
  | fall es =>
    rw [ha] at h3 h4 h5
    have hb : walk I.σ b ≠ .stuck := fun hb => h3 (by rw [hb]; rfl)
    simp only [Out.seq, outEs_pre hb, calls_append'] at h4 h5
    refine ⟨⟨hu, ht, fun h => (nomatch h), fun ev hev => h4 ev (List.mem_append_left _ hev), fun j hj => ?_, h6, h7⟩,
      fun _ _ => ⟨hb, fun ev hev => h4 ev (List.mem_append_right _ hev)⟩⟩
    have hj : j < (calls es).length := hj
    rw [h5 j (by rw [List.length_append]; omega), List.getElem?_append_left hj]; rfl

theorem Pre.right {i₀ pos : ℕ} {es : List Ev} (h : Pre Γ Ag cl I ps (a ++ b) (walk I.σ (a ++ b)) i₀ pos)
    (ha : walk I.σ a = .fall es) : Pre Γ Ag cl I ps b (walk I.σ b) (i₀ + (calls es).length) pos := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [usesList_append] at h1
  rw [tmpsList_append] at h2
  rw [walk_append, ha] at h3 h4 h5
  have hb : walk I.σ b ≠ .stuck := fun hb => h3 (by rw [hb]; rfl)
  simp only [Out.seq, outEs_pre hb, calls_append'] at h4 h5
  refine ⟨fun v hv => h1 v (List.mem_append_right _ hv), fun v hv => h2 v (List.mem_append_right _ hv), hb,
    fun ev hev => h4 ev (List.mem_append_right _ hev), fun j hj => ?_, h6, h7⟩
  rw [Nat.add_assoc, h5 _ (by rw [List.length_append]; omega), List.getElem?_append_right (by omega)]
  simp

/-- The values read on the path of two runs, the second reached. -/
theorem pathVals_append {σ : Val} {es : List Ev} {o : Out} (ho : o ≠ .stuck) :
    ∀ v ∈ pathVals σ (a ++ b) (o.pre es), v ∈ pathVals σ a (.fall es) ∨ v ∈ pathVals σ b o := by
  intro v hv
  simp only [pathVals, outEs_pre ho, List.flatMap_append, List.mem_append] at hv ⊢
  rcases hv with (((h | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inr (Or.inl (Or.inl h))
  · refine Or.inr (Or.inl (Or.inr ?_))
    cases o <;> exact h
  · exact (pathSels_append h).imp Or.inr fun h => Or.inr h.2

theorem pathVals_append_ret {σ : Val} {es : List Ev} {vs : List V} (ha : walk σ a = .ret es vs) :
    ∀ v ∈ pathVals σ (a ++ b) (.ret es vs), v ∈ pathVals σ a (.ret es vs) := fun v hv => by
  simp only [pathVals, List.mem_append] at hv ⊢
  exact hv.imp_right fun h => (pathSels_append h).resolve_right fun ⟨⟨_, h⟩, _⟩ => by rw [ha] at h; cases h

/-- **Two runs of statements**, the first checked with the second after it. -/
theorem Walks.append (h1 : Walks e a st ps (.fall st1 ps1) b) (h2 : Walks e b st1 ps1 r rest) :
    Walks e (a ++ b) st ps r rest := by
  intro κ₀ Γ Ag cl ctx I hS Φ tl i₀ pos hi ht hp
  obtain ⟨hp1, hth⟩ := hp.left
  obtain ⟨blk, ps2, Φ1, rfl, a2, a3, a4, a5, a6, a7⟩ := h1 hS (b ++ tl) i₀ pos hi hth hp1
  rw [walk_append] at ht ⊢
  cases ha : walk I.σ a with
  | stuck => exact absurd ha hp1.ns
  | ret es vs =>
    rw [ha] at a3 a4 a6
    refine ⟨blk, ps2, Φ1, rfl, a2, ?_, fun v hv => a4 v (pathVals_append_ret ha v hv), fun _ h => (nomatch h), a6, a7⟩
    have := a3.append_ret (blk₂ := []) (ss₂ := b)
    rwa [List.append_nil] at this
  | fall es =>
    rw [ha] at a3 a4
    obtain ⟨st2, he, i2⟩ := a5 es ha
    cases he
    have hns : walk I.σ b ≠ .stuck := (hth es ha).1
    obtain ⟨blk2, ps3, Φ2, rfl, b2, b3, b4, b5, b6, b7⟩ := h2 hS tl (i₀ + (calls es).length) (pos + blockSize blk) i2
      (fun es1 h => ht (es ++ es1) (by rw [ha, h]; rfl)) (hp.right ha).drained
    refine ⟨blk ++ blk2, ps3, Φ2, by rw [List.append_assoc], a2.trans b2, (a3.mono (ext_le b2)).append_fall b3,
      fun v hv => (pathVals_append hns v hv).elim (fun h => (a4 v h).mono b2) (b4 v), fun es1 he => ?_, b6.pre, b7⟩
    cases ho : walk I.σ b with
    | fall es2 => exact b5 es2 ho
    | ret _ _ => rw [ho] at he; cases he
    | stuck => exact absurd ho hns

/-- The path returns in the first run. -/
theorem Walks.append_ret (h1 : Walks e a st ps .ret b) : Walks e (a ++ b) st ps .ret rest := by
  intro κ₀ Γ Ag cl ctx I hS Φ tl i₀ pos hi _ hp
  obtain ⟨hp1, hth⟩ := hp.left
  obtain ⟨blk, ps2, Φ1, rfl, a2, a3, a4, a5, a6, a7⟩ := h1 hS (b ++ tl) i₀ pos hi hth hp1
  rw [walk_append]
  cases ha : walk I.σ a with
  | stuck => exact absurd ha hp1.ns
  | fall es => obtain ⟨_, h, _⟩ := a5 es ha; cases h
  | ret es vs =>
    rw [ha] at a3 a4 a6
    refine ⟨blk, ps2, Φ1, rfl, a2, ?_, fun v hv => a4 v (pathVals_append_ret ha v hv), fun _ h => (nomatch h), a6, a7⟩
    have := a3.append_ret (blk₂ := []) (ss₂ := b)
    rwa [List.append_nil] at this

/-! ## Other ways to an accepted run -/

/-- The statements after a run are not needed. -/
theorem Walks.weaken (h : Walks e ss st ps r) : Walks e ss st ps r rest := fun _ _ _ _ _ _ hS _ tl i₀ pos hi _ hp =>
  h hS tl i₀ pos hi (fun _ _ => Through.nil _) hp

/-- A run is accepted from any state that says more. -/
theorem Walks.from (hst : ∀ I Φ, Inv e I st Φ → Inv e I st1 Φ) (h : Walks e ss st1 ps r rest) :
    Walks e ss st ps r rest := fun _ _ _ _ _ _ hS _ tl i₀ pos hi ht hp => h hS tl i₀ pos (hst _ _ hi) ht hp

/-- A statement, from the walk of it alone. -/
theorem Walks.single {s : Stmt} (h : ∀ {κ₀ : ℕ} {Γ : Site κ₀}
    {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call} {ctx : Compiler.Ctx}
    {I : Inst}, SiteOK Γ Ag cl ctx e I → ∀ {Φ : PF} (tl : List Stmt) (i₀ pos : ℕ), Inv e I st Φ →
      (∀ es, walk1 I.σ s = .fall es → Through I rest) → Pre Γ Ag cl I ps [s] (walk1 I.σ s) i₀ pos →
      Post Γ Ag cl ctx e I Φ ps r [s] tl (walk1 I.σ s) i₀ pos) : Walks e [s] st ps r rest := by
  intro κ₀ Γ Ag cl ctx I hS Φ tl i₀ pos hi ht hp
  rw [walk_singleC] at ht hp ⊢
  exact h hS tl i₀ pos hi ht hp

/-- **Drained instructions**, then the walk. -/
theorem Walks.drain (hd : CheckC.drain e ps st = (st1, ps1)) (h : Walks e ss st1 ps1 r rest) :
    Walks e ss st ps r rest := by
  intro κ₀ Γ Ag cl ctx I hS Φ tl i₀ pos hi ht hp
  obtain ⟨ops, Φ1, rfl, l1, i1, o1⟩ := drain_ok hS.toInstOK hi hd
  obtain ⟨blk, ps2, Φ2, rfl, h2, h3, h4, h5, h6⟩ := h hS tl i₀ _ i1 ht hp.drained
  refine ⟨ops ++ blk, ps2, Φ2, by rw [List.append_assoc], l1.trans h2, ?_, h4, h5, h6⟩
  have := BlkW.append_fall (ss₁ := []) (ss₂ := ss) (tl := tl) (es₁ := []) (o₂ := walk I.σ ss) (i₀ := i₀) (bx := ctx)
    (blkW_ops hS.hok rfl rfl (o1.mono h2)) h3
  rwa [show ∀ o : Out, o.pre [] = o from fun o => by cases o <;> rfl] at this

theorem Walks.nil : Walks e [] st ps (.fall st ps) rest := by
  intro κ₀ Γ Ag cl ctx I hS Φ tl i₀ pos hi _ hp
  rw [walk]
  exact ⟨[], ps, Φ, rfl, Le.refl _, blkW_ops hS.hok rfl rfl (Ops.nil _ _),
    fun v hv => by simp [pathVals, outEs, retVals, pathSels] at hv, fun _ _ => ⟨st, rfl, hi⟩,
    fun _ _ h => (nomatch h), hi.bd⟩

/-- **A block that writes jump table slots.** -/
theorem Walks.tabs (hc : tabRun e ps = true) : Walks e [] st ps (.fall st []) rest := by
  intro κ₀ Γ Ag cl ctx I hS Φ tl i₀ pos hi _ hp
  rw [walk]
  exact ⟨ps, [], Φ, by simp, Le.refl _, blkW_ops hS.hok rfl rfl (tabRun_ok hS.toEnvOK hc Φ),
    fun v hv => by simp [pathVals, outEs, retVals, pathSels] at hv, fun _ _ => ⟨st, rfl, hi⟩,
    fun _ _ h => (nomatch h), hi.bd⟩

/-- **An atom**, from its check. -/
theorem Walks.atom {a : Atom} (h : ∀ {I : Inst} {Φ : PF}, InstOK e I → Inv e I st Φ → Through I rest →
    Ev.atom a ∈ I.es → (∀ v ∈ atomUses a, v ∉ I.tmps) → (∀ t ∈ atomTmps a, t ∈ I.tmps) →
    Step e I Φ ps st1 ps1 (atomUses a)) : Walks e [.atom a] st ps (.fall st1 ps1) rest := by
  refine Walks.single fun {κ₀ Γ Ag cl ctx I} hS {Φ} tl i₀ pos hi ht hp => ?_
  obtain ⟨ops, Φ1, e1, l1, i1, o1, g1⟩ := h hS.toInstOK hi (ht _ rfl) (hp.es _ (by simp [walk1, outEs]))
    (fun v hv => hp.uses v (by simpa [Stmt.usesList, Stmt.uses] using hv))
    (fun v hv => hp.tmps v (by simpa [Stmt.tmpsList, Stmt.tmps] using hv))
  exact ⟨ops, ps1, Φ1, e1, l1, blkW_ops hS.hok rfl rfl o1, fun v hv => g1 v (by
    simpa [walk1, pathVals, outEs, retVals, pathSels, sels1, Ev.uses] using hv), fun es he => ⟨st1, rfl, i1⟩,
    fun _ _ h => (nomatch h), i1.bd⟩

end

end
end LeanVM.Compiler.CheckC
