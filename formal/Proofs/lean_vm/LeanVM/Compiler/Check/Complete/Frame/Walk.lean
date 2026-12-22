/-
  LeanVM.Compiler.Check.Complete.Frame.Walk

  The walk lemma of a block, from its statements.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Ctl

/-!
# An accepted block has its words

`blockOK`: a core block `checkC`'s walk accepts, on the path of a valuation, has words fixing a frame that extends the
one it starts from; on every such frame its placed statements have their words (`BlkW`), every value the path reads is
in its cell, and the state the walk ends in is true of the frame.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

variable {κ₀ : ℕ}

/-- What the walk takes of the layout and of the memories. -/
structure SiteOK (Γ : Site κ₀) (Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop) (cl : List Call)
    (ctx : Compiler.Ctx) (e : Env) (I : Inst) : Prop extends InstOK e I where
  hok : OpOK Γ I Ag cl
  hI : I.Ok
  hAg : AgOwn I Ag
  hKid : AgKids ctx I Ag cl
  hkw : ∀ k, I.kw k = kwOf Γ k
  hent : ∀ g, kwOf Γ (.entry g) = ofK (addressOfIndex (Γ.ent g))
  hlocB : ∀ q, q ≤ I.ops.length → kwOf Γ (.local q) = Γ.tgt q
  hreg : ∀ f, e.reg f = true → ((ctx.loops[f]?).any (·.registered)) = true
  hid : ctx.id = e.id
  hmain : ctx.isMain = (e.id == 1)
  /-- A registered loop helper's frame size in the layout is its own. -/
  hframe : e.reg e.id = true → Γ.frame = I.size ∧ I.loopH = true
  /-- The constants given are constant parameters of the function. -/
  hkcs : ∀ x ∈ e.kcs, ∃ y ∈ constsOf ctx.loops e.id, x = (y.1, limbsOf y.2)
  /-- The jump tables of callees are in the layout. -/
  hshared : ∀ p ∈ e.shared, ∀ σ' Ψ kh κ (L : MemoryImage κ), Ag σ' Ψ kh κ L → ∀ j (hj : j < p.1.length),
    L.read (addressOfIndex (Γ.l.tablesBase + (p.2 + j))) = some (ofK (addressOfIndex (Γ.ent p.1[j])))

section

variable {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {e : Env} {I : Inst}

/-- The returned values are in the return cells. -/
def RetCells (e : Env) (I : Inst) (o : Out) : Prop :=
  ∀ es vs, o = .ret es vs → e.id ≠ 1 → ∀ k (hk : k < vs.length), I.locs[vs[k]]? = some (.cell (2 + e.nargs + k))

/-- The fixed words are cells of the frame past the header, none a temporary's. -/
def Bd (I : Inst) (Φ : PF) : Prop := ∀ n w, Φ n = some w → 2 ≤ n ∧ n < I.size ∧ ¬ I.tc n

theorem Inv.bd {st : CSt} {Φ : PF} (h : Inv I st Φ) : Bd I Φ := fun n w hn => (h.dom n w hn).2

/-- The result of the walk of `ss` from the placed statements `ps` at `pos`, on the path `o`. -/
def Post (Γ : Site κ₀) (Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop) (cl : List Call)
    (ctx : Compiler.Ctx) (e : Env) (I : Inst) (Φ : PF) (ps : List PStmt) (r : Res) (ss tl : List Stmt) (o : Out)
    (i₀ pos : ℕ) : Prop :=
  ∃ blk ps1 Φ1, ps = blk ++ ps1 ∧ Le Φ Φ1 ∧ BlkW Γ I ctx Ag cl (Ext Φ1) blk ss tl o i₀ pos ∧
    (∀ v ∈ pathVals I.σ ss o, Good I Φ1 v) ∧ (∀ es, o = .fall es → ∃ st1, r = .fall st1 ps1 ∧ Inv I st1 Φ1) ∧
    RetCells e I o ∧ Bd I Φ1

/-- What the walk of the core statements `ss` on the path `o` asks of where they are. -/
structure Pre (Γ : Site κ₀) (Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop) (cl : List Call)
    (I : Inst) (ps : List PStmt) (ss : List Stmt) (o : Out) (i₀ pos : ℕ) : Prop where
  uses : ∀ v ∈ Stmt.usesList ss, v ∉ I.tmps
  tmps : ∀ t ∈ Stmt.tmpsList ss, t ∈ I.tmps
  ns : o ≠ .stuck
  es : ∀ ev ∈ outEs o, ev ∈ I.es
  cl : ∀ j < (calls (outEs o)).length, cl[i₀ + j]? = (calls (outEs o))[j]?
  ops : OpsIn I pos (blockOps ps pos)
  fills : Complete.FillsIn Γ Ag pos ps

variable (Γ Ag cl ctx e I) in
/-- The statement of the walk lemma for a statement whose definable instructions are drained. -/
def StmtOK (s : Stmt) : Prop := ∀ st ps r Φ tl i₀ pos, ckS e s st ps = some r → Inv I st Φ →
  Pre Γ Ag cl I ps [s] (walk1 I.σ s) i₀ pos → Post Γ Ag cl ctx e I Φ ps r [s] tl (walk1 I.σ s) i₀ pos

variable (Γ Ag cl ctx e I) in
/-- The statement of the walk lemma for a block. -/
def BlockOK (ss : List Stmt) : Prop := ∀ st ps r Φ tl i₀ pos, ckL e ss st ps = some r → Inv I st Φ →
  Pre Γ Ag cl I ps ss (walk I.σ ss) i₀ pos → Post Γ Ag cl ctx e I Φ ps r ss tl (walk I.σ ss) i₀ pos

/-! ## Pieces -/

theorem ext_le {Φ Φ1 : PF} (h : Le Φ Φ1) : Stronger (Ext Φ1) (Ext Φ) := fun _ hΨ => hΨ.mono h

/-- The word of a fixed cell on the patched frame. -/
theorem Inv.fwd {st : CSt} {Φ : PF} (h : Inv I st Φ) {n : ℕ} {w : E} (hn : Φ n = some w) {Ψ : ℕ → E} (hΨ : Ext Φ Ψ)
    (σ' : Val) (kh : ℕ → E × E) : Complete.fwd I.hdr ⟨patchT I Ψ σ', kh⟩ n = w :=
  (fwd_patchT (h.dom n w hn).2.1 (h.dom n w hn).2.2.2).trans (hΨ n w hn)

/-- Straight-line instructions are the words of a block of atoms. -/
theorem blkW_ops (hok : OpOK Γ I Ag cl) {Φ : PF} {blk : List PStmt} {ss tl : List Stmt} {es : List Ev} {i₀ pos : ℕ}
    (hss : ctrlSplit (ss ++ tl) = ctrlSplit tl) (hc : calls es = []) (h : Ops I Φ blk) :
    BlkW Γ I ctx Ag cl (Ext Φ) blk ss tl (.fall es) i₀ pos := by
  refine ⟨[], by simp [outEs, hc], HsOk.nil _ _ _,
    fun _ _ Ψ hΨ σ' hσ kh cs ks next kj kret khalt hbo hcs _ hk => ?_⟩
  refine wLc_ops hok hΨ hσ kh blk h pos hbo cs ks next kj kret khalt ?_
  have := hk cs (hcs.trans hss)
  simpa [hc] using this

theorem fall_pre_nil (o : Out) : o.pre [] = o := by cases o <;> rfl

/-- Drained instructions, then a block. -/
theorem Post.drained (hok : OpOK Γ I Ag cl) {Φ Φ1 : PF} {ops ps : List PStmt} {r : Res} {ss tl : List Stmt} {o : Out}
    {i₀ pos : ℕ} (hl : Le Φ Φ1) (hops : Ops I Φ1 ops)
    (h : Post Γ Ag cl ctx e I Φ1 ps r ss tl o i₀ (pos + blockSize ops)) :
    Post Γ Ag cl ctx e I Φ (ops ++ ps) r ss tl o i₀ pos := by
  obtain ⟨blk, ps1, Φ2, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨ops ++ blk, ps1, Φ2, by rw [h1, List.append_assoc], hl.trans h2, ?_, h4, h5, h6⟩
  have := BlkW.append_fall (ss₁ := []) (ss₂ := ss) (tl := tl) (es₁ := []) (o₂ := o) (i₀ := i₀) (bx := ctx)
    (blkW_ops hok rfl rfl (hops.mono h2)) h3
  rwa [fall_pre_nil] at this

theorem Pre.drained {ops ps : List PStmt} {ss : List Stmt} {o : Out} {i₀ pos : ℕ}
    (h : Pre Γ Ag cl I (ops ++ ps) ss o i₀ pos) : Pre Γ Ag cl I ps ss o i₀ (pos + blockSize ops) :=
  { h with
    ops := by
      have := h.ops
      rw [bops_append] at this
      have := this.right
      rwa [blockOps_length] at this
    fills := h.fills.drop }

theorem pathVals_cons {σ : Val} {s : Stmt} {ss : List Stmt} {es : List Ev} (hs : walk1 σ s = .fall es) {o : Out}
    (hns : o ≠ .stuck) : ∀ v ∈ pathVals σ (s :: ss) (o.pre es),
      v ∈ pathVals σ [s] (.fall es) ∨ v ∈ pathVals σ ss o := by
  intro v hv
  cases o <;> simp only [pathVals, Out.pre, pathSels, hs, outEs, retVals, List.mem_append, List.flatMap_append,
    List.append_nil] at hv ⊢ <;> tauto

theorem pathVals_cons_ret {σ : Val} {s : Stmt} {ss : List Stmt} {es : List Ev} {vs : List V}
    (hs : walk1 σ s = .ret es vs) : pathVals σ (s :: ss) (.ret es vs) = pathVals σ [s] (.ret es vs) := by
  simp only [pathVals, pathSels, hs]

/-- The value found is equal on the path: the statement that equates them is passed. -/
theorem eqP_ok (hO : InstOK e I) {d y : V} {p : V → Bool} : ∀ ss : List Stmt, eqP d p ss = some y →
    walk I.σ ss ≠ .stuck → (∀ ev ∈ outEs (walk I.σ ss), ev ∈ I.es) → p y = true ∧ I.σ d = I.σ y
  | [], h, _, _ => by simp [eqP] at h
  | .atom a :: ss, h0, hns, hes => by
    have hw : walk I.σ (.atom a :: ss) = (walk I.σ ss).pre [.atom a] := rfl
    have hns2 : walk I.σ ss ≠ .stuck := fun h => hns (by rw [hw, h]; rfl)
    rw [hw, outEs_pre hns2] at hes
    have ih := fun h : eqP d p ss = some y => eqP_ok hO ss h hns2 fun ev hev => hes ev (List.mem_append_right _ hev)
    obtain ⟨rd, hrd⟩ := hO.rd
    have hev : evNT rd I.σ (.atom a) := hO.hRd rd hrd _ (hes _ (List.mem_append_left _ (List.mem_singleton_self _)))
    have key : ∀ u w : V, I.σ u = I.σ w → (bif decide (u = d) && p w then some w else
        bif decide (w = d) && p u then some u else eqP d p ss) = some y → p y = true ∧ I.σ d = I.σ y := by
      intro u w he h
      rw [Bool.cond_eq_ite] at h
      split at h
      · next hc =>
        rw [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨rfl, hc⟩ := hc
        cases h
        exact ⟨hc, he⟩
      · rw [Bool.cond_eq_ite] at h
        split at h
        · next hc =>
          rw [Bool.and_eq_true, decide_eq_true_eq] at hc
          obtain ⟨rfl, hc⟩ := hc
          cases h
          exact ⟨hc, he.symm⟩
        · exact ih h
    cases a with
    | assertEq u w =>
      refine key u w ?_ h0
      have h1 : I.σ u + I.σ w = 0 := hev
      rwa [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h1
    | copy u w => exact key u w hev h0
    | _ => exact ih h0
  | .call f as rs :: ss, h, hns, hes => by
    have hw : walk I.σ (.call f as rs :: ss) = (walk I.σ ss).pre [.call f as rs] := rfl
    have hns2 : walk I.σ ss ≠ .stuck := fun h => hns (by rw [hw, h]; rfl)
    rw [hw, outEs_pre hns2] at hes
    exact eqP_ok hO ss h hns2 fun ev hev => hes ev (List.mem_append_right _ hev)
  | .ite _ _ _ :: _, h, _, _ | .match_ _ _ :: _, h, _, _ | .callIf _ _ _ :: _, h, _, _
  | .dispatch _ _ _ _ :: _, h, _, _ | .ret _ :: _, h, _, _ => by simp [eqP] at h

theorem joinV_ok (hO : InstOK e I) {st : CSt} {Φ : PF} (h : Inv I st Φ) {ss : List Stmt} (d : V)
    (hns : walk I.σ ss ≠ .stuck) (hes : ∀ ev ∈ outEs (walk I.σ ss), ev ∈ I.es) : Inv I (joinV e st ss d) Φ := by
  unfold joinV
  rw [Bool.cond_eq_ite]
  split
  · next hcn =>
    rw [Bool.and_eq_true] at hcn
    split
    · next c hc =>
      rw [Bool.cond_eq_ite]
      split
      · split
        · next y hy =>
          obtain ⟨h1, h2⟩ := eqP_ok hO ss hy hns hes
          exact h.know hcn.1 (.of_cell (cellV_loc hO.toEnvOK hc) (by rw [h2]; exact (atCell_ok hO.toEnvOK h h1).2))
        · exact h
      · exact h
    · exact h
  · exact h

/-- **The joined values a statement defines are in their cells.** -/
theorem joinVs_ok (hO : InstOK e I) {st : CSt} {Φ : PF} (h : Inv I st Φ) {s : Stmt} {ss : List Stmt}
    (hns : walk I.σ (s :: ss) ≠ .stuck) (hes : ∀ ev ∈ outEs (walk I.σ (s :: ss)), ev ∈ I.es) :
    Inv I (joinVs e ss (defsOf s) st) Φ := by
  have key : walk I.σ ss ≠ .stuck → (∀ ev ∈ outEs (walk I.σ ss), ev ∈ I.es) → ∀ (ds : List V) (st : CSt), Inv I st Φ →
      Inv I (joinVs e ss ds st) Φ := by
    intro h1 h2 ds
    induction ds with
    | nil => exact fun _ h => h
    | cons d ds ih => exact fun st h => ih _ (joinV_ok hO h d h1 h2)
  have fall : ∀ es, walk1 I.σ s = .fall es → Inv I (joinVs e ss (defsOf s) st) Φ := by
    intro es hw
    have hw1 : walk I.σ (s :: ss) = (walk I.σ ss).pre es := by rw [walk, hw]; rfl
    have hns2 : walk I.σ ss ≠ .stuck := fun h => hns (by rw [hw1, h]; rfl)
    rw [hw1, outEs_pre hns2] at hes
    exact key hns2 (fun ev hev => hes ev (List.mem_append_right _ hev)) _ _ h
  cases s with
  | atom a => exact fall _ rfl
  | call f as rs => exact fall _ rfl
  | dispatch x fs as rs =>
    cases hw : walk1 I.σ (.dispatch x fs as rs) with
    | fall es => exact fall es hw
    | stuck => exact absurd (by rw [walk, hw]; rfl) hns
    | ret es vs =>
      have hpk : pick I.σ x as rs 0 fs = .ret es vs := by rw [← hw, walk1]
      obtain ⟨j, hj, -, h1⟩ := pick_out 0 fs _ hpk (by simp)
      cases h1
  | _ => exact h

variable (Γ Ag cl ctx e I) in
/-- `closeS` is right on the block `s :: ss`. -/
def CloseOK (s : Stmt) (ss : List Stmt) : Prop := ∀ st ps r Φ tl i₀ pos, closeS e s ss st ps = some r → Inv I st Φ →
  Pre Γ Ag cl I ps (s :: ss) (walk I.σ (s :: ss)) i₀ pos →
    Post Γ Ag cl ctx e I Φ ps r (s :: ss) tl (walk I.σ (s :: ss)) i₀ pos

variable (Γ Ag cl ctx e I) in
/-- The statement of the walk lemma for a block that starts with the head of a chain of two stages or more. -/
def HeadOK (s : Stmt) (ss : List Stmt) : Prop := ∀ st ps o st1 ps1 r Φ tl i₀ pos,
  openAt e s ss st ps = some (o, st1, ps1) → ckO e (s :: ss) o st1 ps1 = some r → Inv I st Φ →
  Pre Γ Ag cl I ps (s :: ss) (walk I.σ (s :: ss)) i₀ pos →
    Post Γ Ag cl ctx e I Φ ps r (s :: ss) tl (walk I.σ (s :: ss)) i₀ pos

/-- **A block from its first statement.** -/
theorem block_cons (hS : SiteOK Γ Ag cl ctx e I) {s : Stmt} {ss : List Stmt} (h1 : StmtOK Γ Ag cl ctx e I s)
    (h2 : BlockOK Γ Ag cl ctx e I ss) (h3 : CloseOK Γ Ag cl ctx e I s ss) (h4 : HeadOK Γ Ag cl ctx e I s ss) :
    BlockOK Γ Ag cl ctx e I (s :: ss) := by
  intro st ps r Φ tl i₀ pos hc hi hp
  obtain ⟨ops, Φ1, e1, l1, i1, o1⟩ := drain_ok hS.toEnvOK hS.kconst st ps Φ hi
  generalize hstd : (drain e st ps).1 = std at i1
  generalize hps0 : (drain e st ps).2 = ps0 at e1
  rw [ckL, hstd, hps0] at hc
  subst e1
  refine Post.drained hS.hok l1 o1 ?_
  have hp1 := hp.drained
  generalize pos + blockSize ops = pos at hp1 ⊢
  cases hcc : closeS e s ss std ps0 with
  | some r1 => rw [hcc] at hc; cases hc; exact h3 std ps0 _ Φ1 tl i₀ pos hcc i1 hp1
  | none =>
  rw [hcc] at hc
  dsimp only at hc
  cases hop : openAt e s ss std ps0 with
  | some x =>
    obtain ⟨o, st1, ps1⟩ := x
    rw [hop] at hc
    exact h4 std ps0 o st1 ps1 r Φ1 tl i₀ pos hop (by rw [ckO]; exact hc) i1 hp1
  | none =>
  rw [hop] at hc
  dsimp only at hc
  have hns := hp1.ns
  have hus : ∀ v ∈ Stmt.usesList [s], v ∉ I.tmps := fun v hv => hp1.uses v (by
    simp only [Stmt.usesList, List.append_nil, List.mem_append] at hv ⊢; exact Or.inl hv)
  have hts : ∀ t ∈ Stmt.tmpsList [s], t ∈ I.tmps := fun v hv => hp1.tmps v (by
    simp only [Stmt.tmpsList, List.append_nil, List.mem_append] at hv ⊢; exact Or.inl hv)
  replace i1 := joinVs_ok hS.toInstOK i1 hns hp1.es
  generalize joinVs e ss (defsOf s) std = st0 at i1 hc
  cases hck : ckS e s st0 ps0 with
  | none => rw [hck] at hc; cases hc
  | some r1 =>
  rw [hck] at hc
  cases hw : walk1 I.σ s with
  | stuck => exact absurd (by rw [walk, hw]; rfl) hns
  | ret es vs =>
    have hw1 : walk I.σ (s :: ss) = .ret es vs := by rw [walk, hw]; rfl
    rw [hw1] at hp1 ⊢
    obtain ⟨blk, ps1, Φ2, a1, a2, a3, a4, -, a6, a7⟩ := h1 st0 ps0 r1 Φ1 (ss ++ tl) i₀ pos hck i1
      (by rw [hw]; exact { hp1 with uses := hus, tmps := hts })
    rw [hw] at a3 a4 a6
    refine ⟨blk, ps1, Φ2, a1, a2, ?_, by rw [pathVals_cons_ret hw]; exact a4, fun _ h => (nomatch h), a6, a7⟩
    have := a3.append_ret (blk₂ := []) (ss₂ := ss)
    rwa [List.append_nil] at this
  | fall es =>
    have hw1 : walk I.σ (s :: ss) = (walk I.σ ss).pre es := by rw [walk, hw]; rfl
    have hns2 : walk I.σ ss ≠ .stuck := fun h => hns (by rw [hw1, h]; rfl)
    have hE : outEs (walk I.σ (s :: ss)) = es ++ outEs (walk I.σ ss) := by rw [hw1, outEs_pre hns2]
    have hC : calls (outEs (walk I.σ (s :: ss))) = calls es ++ calls (outEs (walk I.σ ss)) := by
      rw [hE, calls_append']
    obtain ⟨blk, ps1, Φ2, rfl, a2, a3, a4, a5, -⟩ := h1 st0 ps0 r1 Φ1 (ss ++ tl) i₀ pos hck i1 (by
      rw [hw]
      refine ⟨hus, hts, fun h => (nomatch h), fun ev hev => hp1.es ev (by rw [hE]; exact List.mem_append_left _ hev),
        fun j hj => ?_, hp1.ops, hp1.fills⟩
      have hj1 : j < (calls es).length := hj
      rw [hp1.cl j (by rw [hC, List.length_append]; omega), hC, List.getElem?_append_left hj1]
      rfl)
    rw [hw] at a3 a4
    obtain ⟨st1, rfl, i2⟩ := a5 es hw
    have hc1 : ckL e ss st1 ps1 = some r := hc
    have hp2 := hp1.drained
    obtain ⟨blk2, ps2, Φ3, rfl, b2, b3, b4, b5, b6, b7⟩ := h2 st1 ps1 r Φ2 tl (i₀ + (calls es).length)
      (pos + blockSize blk) hc1 i2 ⟨fun v hv => hp1.uses v (by
          simp only [Stmt.usesList, List.mem_append]; exact Or.inr hv), fun v hv => hp1.tmps v (by
          simp only [Stmt.tmpsList, List.mem_append]; exact Or.inr hv), hns2,
        fun ev hev => hp1.es ev (by rw [hE]; exact List.mem_append_right _ hev), fun j hj => by
          rw [Nat.add_assoc, hp1.cl _ (by rw [hC, List.length_append]; omega), hC,
            List.getElem?_append_right (by omega)]
          simp, hp2.ops, hp2.fills⟩
    refine ⟨blk ++ blk2, ps2, Φ3, by rw [List.append_assoc], a2.trans b2, ?_, ?_, ?_, ?_, b7⟩
    · rw [hw1]
      exact BlkW.append_fall (ss₁ := [s]) (a3.mono (ext_le b2)) b3
    · intro v hv
      rw [hw1] at hv
      exact (pathVals_cons hw hns2 v hv).elim (fun h => (a4 v h).mono b2) (b4 v)
    · intro es1 he
      rw [hw1] at he
      cases ho : walk I.σ ss with
      | fall es2 => exact b5 es2 ho
      | ret _ _ => rw [ho] at he; cases he
      | stuck => exact absurd ho hns2
    · intro es1 vs1 he
      rw [hw1] at he
      cases ho : walk I.σ ss with
      | fall es2 => rw [ho] at he; cases he
      | ret es2 vs2 =>
        rw [ho] at he
        cases he
        exact b6 es2 vs1 ho
      | stuck => exact absurd ho hns2

theorem block_nil (hS : SiteOK Γ Ag cl ctx e I) : BlockOK Γ Ag cl ctx e I [] := by
  intro st ps r Φ tl i₀ pos hc hi hp
  obtain ⟨ops, Φ1, e1, l1, i1, o1⟩ := drain_ok hS.toEnvOK hS.kconst st ps Φ hi
  rw [ckL] at hc
  cases hc
  exact ⟨ops, _, Φ1, e1, l1, blkW_ops hS.hok rfl rfl o1,
    fun v hv => by simp [walk, pathVals, outEs, retVals, pathSels] at hv,
    fun es he => ⟨_, rfl, i1⟩, fun _ _ h => (nomatch h), i1.bd⟩

theorem stmt_atom (hS : SiteOK Γ Ag cl ctx e I) (a : Atom) : StmtOK Γ Ag cl ctx e I (.atom a) := by
  intro st ps r Φ tl i₀ pos hc hi hp
  rw [ckS] at hc
  split at hc
  · next st1 ps1 ha =>
    cases hc
    obtain ⟨ops, Φ1, e1, l1, i1, o1, g1⟩ := atomC_ok hS.toInstOK hi (hp.es _ (by simp [walk1, outEs]))
      (fun v hv => hp.uses v (by simpa [Stmt.usesList, Stmt.uses] using hv))
      (fun v hv => hp.tmps v (by simpa [Stmt.tmpsList, Stmt.tmps] using hv)) ha
    exact ⟨ops, ps1, Φ1, e1, l1, blkW_ops hS.hok rfl rfl o1, fun v hv => g1 v (by
      simpa [walk1, pathVals, outEs, retVals, pathSels, sels1, Ev.uses] using hv), fun es he => ⟨st1, rfl, i1⟩,
      fun _ _ h => (nomatch h), i1.bd⟩
  · cases hc

/-! ## Joins -/

/-- The state after the join is true of the frame of the branch taken, the first. -/
theorem joinR_left {st a : CSt} {Φ Φ1 : PF} (h0 : Inv I st Φ) (hl : Le Φ Φ1) (h : Inv I a Φ1) (ps p : List PStmt)
    (r : Res) : ∃ b, joinR st ps (.fall a p) r = .fall b ps ∧ Inv I b Φ1 := by
  have hd : ∀ n x, st.D.get? n = some x → DefOK I Φ1 n x := fun n x hx => (h0.d n x hx).mono hl
  have hr : ∀ n l, st.R.get? n = some l → ∀ q ∈ l, LdOK I Φ1 n q.1 q.2 := fun n l hx q hq => (h0.r n l hx q hq).mono hl
  cases r with
  | ret => exact ⟨_, rfl, h.dom, h.occ, h.lv, h.k, hd, hr⟩
  | fall b q =>
    refine ⟨_, rfl, fun n w hn => ⟨?_, (h.dom n w hn).2⟩, fun n hn => ?_, fun n hn => h.lv n ?_,
      fun i hn => h.k i ?_, hd, hr⟩
    · show (a.W ||| b.W).testBit n = true
      rw [Nat.testBit_or, (h.dom n w hn).1]; rfl
    · show (a.W ||| b.W).testBit n = true
      rw [Nat.testBit_or, h.occ n hn]; rfl
    · have hn1 : (a.L &&& b.L).testBit n = true := hn
      rw [Nat.testBit_and, Bool.and_eq_true] at hn1; exact hn1.1
    · have hn1 : (a.K &&& b.K).testBit i = true := hn
      rw [Nat.testBit_and, Bool.and_eq_true] at hn1; exact hn1.1

/-- The same, the second. -/
theorem joinR_right {st a : CSt} {Φ Φ1 : PF} (h0 : Inv I st Φ) (hl : Le Φ Φ1) (h : Inv I a Φ1) (ps p : List PStmt)
    (r : Res) : ∃ b, joinR st ps r (.fall a p) = .fall b ps ∧ Inv I b Φ1 := by
  have hd : ∀ n x, st.D.get? n = some x → DefOK I Φ1 n x := fun n x hx => (h0.d n x hx).mono hl
  have hr : ∀ n l, st.R.get? n = some l → ∀ q ∈ l, LdOK I Φ1 n q.1 q.2 := fun n l hx q hq => (h0.r n l hx q hq).mono hl
  cases r with
  | ret => exact ⟨_, rfl, h.dom, h.occ, h.lv, h.k, hd, hr⟩
  | fall b q =>
    refine ⟨_, rfl, fun n w hn => ⟨?_, (h.dom n w hn).2⟩, fun n hn => ?_, fun n hn => h.lv n ?_,
      fun i hn => h.k i ?_, hd, hr⟩
    · show (b.W ||| a.W).testBit n = true
      rw [Nat.testBit_or, (h.dom n w hn).1, Bool.or_true]
    · show (b.W ||| a.W).testBit n = true
      rw [Nat.testBit_or, h.occ n hn, Bool.or_true]
    · have hn1 : (b.L &&& a.L).testBit n = true := hn
      rw [Nat.testBit_and, Bool.and_eq_true] at hn1; exact hn1.2
    · have hn1 : (b.K &&& a.K).testBit i = true := hn
      rw [Nat.testBit_and, Bool.and_eq_true] at hn1; exact hn1.2

theorem done_fall {r : Res} {st : CSt} {ps : List PStmt} (h : r.done = true) (hr : r = .fall st ps) : ps = [] := by
  subst hr
  cases ps with
  | nil => rfl
  | cons _ _ => cases h

end

/-- The check `ck` of the statement `s` is right (`StmtOK`, for a check not yet in `ckS`). -/
def StmtSpec (ck : Env → CSt → List PStmt → Option Res) (s : Stmt) : Prop :=
  ∀ {κ₀ : ℕ} {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
    {ctx : Compiler.Ctx} {e : Env} {I : Inst}, SiteOK Γ Ag cl ctx e I →
    ∀ st ps r Φ tl i₀ pos, ck e st ps = some r → Inv I st Φ → Pre Γ Ag cl I ps [s] (walk1 I.σ s) i₀ pos →
      Post Γ Ag cl ctx e I Φ ps r [s] tl (walk1 I.σ s) i₀ pos

end
end LeanVM.Compiler.CheckC
