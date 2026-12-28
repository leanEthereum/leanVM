/-
  LeanVM.Compiler.Complete.BlkW

  The words of a placed block, and their composition.
-/

module

public import LeanVM.Compiler.Complete.PathInst
public import LeanVM.Compiler.Sound.Fills

/-!
# The words of a placed block

`BlkW`: a placed block has the words of a core block on a path, for every frame of a condition; `BlkWK` the same with
what comes after. Blocks compose (`append_fall`, `append_ret`), instructions are blocks (`blkW_ops_ctl`), and
`instK`, `agK` are the instance and the agreement of a whole function.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory

@[expose] public section

section

variable {κ₀ : ℕ} (Γ : Site κ₀) (fp : ℕ) (σ : Val) (hdr : E × E) (FS : FrameSpec)
  (Ag : (κ : ℕ) → MemoryImage κ → Prop) (cl : List Call)

/-- `wL` handing its continuation the core cursor too. -/
def wLc : List PStmt → List Stmt → ℕ → List (ℕ × ℕ) → (List Stmt → List (ℕ × ℕ) → Prop) →
    (List (ℕ × ℕ) → E → E → Prop) → Prop → Prop → Prop
  | [], cs, _, ks, next, _, _, _ => next cs ks
  | s :: ss, cs, pos, ks, next, kj, kret, khalt =>
      wS Γ fp σ hdr FS Ag cl s cs pos ks
        (fun cs' ks' => wLc ss cs' (pos + stmtSize s) ks' next kj kret khalt)
        (if ss.isEmpty then kj else fun _ _ _ => False) kret khalt

theorem wL_eq_wLc : ∀ (ps : List PStmt) (cs : List Stmt) (pos : ℕ) (ks : List (ℕ × ℕ))
    (next : List (ℕ × ℕ) → Prop) (kj : List (ℕ × ℕ) → E → E → Prop) (kret khalt : Prop),
    wL Γ fp σ hdr FS Ag cl ps cs pos ks next kj kret khalt =
      wLc Γ fp σ hdr FS Ag cl ps cs pos ks (fun _ ks' => next ks') kj kret khalt
  | [], _, _, _, _, _, _, _ => by unfold wL; rfl
  | s :: ss, cs, pos, ks, next, kj, kret, khalt => by
      unfold wL
      simp only [wLc]
      congr 1
      funext cs' ks'
      exact wL_eq_wLc ss cs' _ ks' next kj kret khalt

theorem wLc_append : ∀ (ps ps' : List PStmt), ps' ≠ [] → ∀ (cs : List Stmt) (pos : ℕ)
    (ks : List (ℕ × ℕ)) (next : List Stmt → List (ℕ × ℕ) → Prop)
    (kj : List (ℕ × ℕ) → E → E → Prop) (kret khalt : Prop),
    wLc Γ fp σ hdr FS Ag cl (ps ++ ps') cs pos ks next kj kret khalt =
      wLc Γ fp σ hdr FS Ag cl ps cs pos ks
        (fun cs' ks' => wLc Γ fp σ hdr FS Ag cl ps' cs' (pos + blockSize ps) ks' next kj kret khalt)
        (fun _ _ _ => False) kret khalt
  | [], ps', _, cs, pos, ks, next, kj, kret, khalt => by
      rw [List.nil_append, wLc, blockSize, Nat.add_zero]
  | s :: ss, ps', hps, cs, pos, ks, next, kj, kret, khalt => by
      rw [List.cons_append, wLc, wLc]
      have hk : (if (ss ++ ps').isEmpty then kj else fun _ _ _ => False) =
          (if ss.isEmpty then (fun _ _ _ => False : List (ℕ × ℕ) → E → E → Prop)
            else fun _ _ _ => False) := by
        cases ps' with
        | nil => exact absurd rfl hps
        | cons p ps'' => simp
      rw [hk]
      congr 1
      funext cs' ks'
      rw [wLc_append ss ps' hps cs' (pos + stmtSize s) ks' next kj kret khalt, blockSize,
        Nat.add_assoc]

end

/-- The events of an outcome. -/
def outEs : Out → List Ev
  | .fall es => es
  | .ret es _ => es
  | .stuck => []

/-- The final placement's instructions at `p₀`: `ops` from the absolute position `p₀` on. -/
def OpsIn (I : Inst) (p₀ : ℕ) (ops : List LOp) : Prop :=
  ∀ i (h : i < ops.length), I.ops[p₀ + i]? = some ops[i]

theorem OpsIn.mem {I : Inst} {p₀ : ℕ} {ops : List LOp} (h : OpsIn I p₀ ops) :
    ∀ o ∈ ops, o ∈ I.ops := fun o ho => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  exact List.mem_of_getElem? (h i hi)

theorem OpsIn.left {I : Inst} {p₀ : ℕ} {a b : List LOp} (h : OpsIn I p₀ (a ++ b)) :
    OpsIn I p₀ a := fun i hi => by
  have := h i (by rw [List.length_append]; omega)
  rwa [List.getElem_append_left hi] at this

theorem OpsIn.right {I : Inst} {p₀ : ℕ} {a b : List LOp} (h : OpsIn I p₀ (a ++ b)) :
    OpsIn I (p₀ + a.length) b := fun i hi => by
  have := h (a.length + i) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (by omega)] at this
  simpa [Nat.add_assoc] using this

/-- The values a path returns. -/
def retVals : Out → List V
  | .ret _ vs => vs
  | _ => []

/-- **The values the path through the core statements `ss` reads**, temporaries aside (the
frame words get theirs patched in): its events' values, its returned values, its selectors. -/
noncomputable def pathVals (σ : Val) (ss : List Stmt) (o : Out) : List V :=
  (outEs o).flatMap Memory.Ev.uses ++ retVals o ++ pathSels σ ss

/-- What the continuation of a block's words asks, by how the block's path ends: falling through,
`next` of every cursor that stands for the statements after it, with the calls left. -/
def OutK (o : Out) (tl : List Stmt) (next : List Stmt → List (ℕ × ℕ) → Prop) (kret : Prop)
    (ks : List (ℕ × ℕ)) : Prop :=
  match o with
  | .fall es => ∀ cs', ctrlSplit cs' = ctrlSplit tl → next cs' (ks.drop (calls es).length)
  | .ret _ _ => kret
  | .stuck => False

/-- The calls of a block's path, from call index `i₀` of the whole path `cl`: each takes a callee
frame from `ks` and its header `hs[j]` in `kh`. -/
def KsAt (cl : List Call) (kf : List ℕ) (kh : ℕ → E × E) (i₀ : ℕ) (bc : List Call)
    (hs : List (E × E)) (ks : List (ℕ × ℕ)) : Prop :=
  hs.length = bc.length ∧ ∀ j < bc.length,
    (∃ kfp, ks[j]? = some (i₀ + j, kfp) ∧ kf[i₀ + j]? = some kfp) ∧
    cl[i₀ + j]? = bc[j]? ∧ kh (i₀ + j) = hs.getD j (0, 0)

/-- **The callee headers of a block's calls** `bc`: in `K` once this frame's header is (a
function's), and this frame's header for a call of the function itself. -/
def HsOk (I : Inst) (bx : Ctx) (bc : List Call) (hs : List (E × E)) : Prop :=
  ((bx.isMain = false → IsInK I.hdr.1 ∧ IsInK I.hdr.2) → ∀ h ∈ hs, IsInK h.1 ∧ IsInK h.2) ∧
    ∀ j (hj : j < hs.length) c, bc[j]? = some c → c.f = bx.id → hs[j] = I.hdr

theorem HsOk.nil (I : Inst) (bx : Ctx) (bc : List Call) : HsOk I bx bc [] :=
  ⟨fun _ _ h => (nomatch h), fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

theorem HsOk.append {I : Inst} {bx : Ctx} {bc₁ bc₂ : List Call} {hs₁ hs₂ : List (E × E)}
    (h₁ : HsOk I bx bc₁ hs₁) (h₂ : HsOk I bx bc₂ hs₂) (hl : hs₁.length = bc₁.length) :
    HsOk I bx (bc₁ ++ bc₂) (hs₁ ++ hs₂) := by
  refine ⟨fun hk h hm => (List.mem_append.mp hm).elim (h₁.1 hk h) (h₂.1 hk h),
    fun j hj c hc hf => ?_⟩
  by_cases hj₁ : j < hs₁.length
  · rw [List.getElem_append_left hj₁]
    exact h₁.2 j hj₁ c (by rwa [List.getElem?_append_left (by omega)] at hc) hf
  · rw [List.length_append] at hj
    rw [List.getElem_append_right (by omega)]
    exact h₂.2 (j - hs₁.length) (by omega) c
      (by rwa [List.getElem?_append_right (by omega), ← hl] at hc) hf

/-- What the words of a path take of the frame: a function's header words in `K`, and a
registered loop helper's last callee frame right past its own. -/
def PremW (I : Inst) (bx : Ctx) : Prop :=
  (bx.isMain = false → IsInK I.hdr.1 ∧ IsInK I.hdr.2) ∧
    (I.loopH = true → ∀ kfp, I.kf.getLast? = some kfp → kfp = I.fp + I.size)

/-- A returning path's calls are the last of the whole path: the block's calls from `i₀` end at
the last callee frame. -/
def KLast (I : Inst) (o : Out) (i₀ : ℕ) : Prop :=
  ∀ es vs, o = .ret es vs → i₀ + (calls es).length = I.kf.length

/-- **The words of a placed block on the path**: the block `blk` placed at the absolute position
`pos` for the core statements `ss` (followed by `tl`) whose path under the instance's valuation is
`o`, its calls from index `i₀`; for every frame word the constraint allows and every valuation
`Same` as the instance's, its statements' words (`wLc`), the memories being `Ag σ' Ψ kh`, with
callee headers `hs`. -/
def BlkW {κ₀ : ℕ} (Γ : Site κ₀) (I : Inst) (bx : Ctx)
    (Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop) (cl : List Call)
    (C : (ℕ → E) → Prop) (blk : List PStmt) (ss tl : List Stmt) (o : Out) (i₀ pos : ℕ) : Prop :=
  ∃ hs : List (E × E), hs.length = (calls (outEs o)).length ∧ HsOk I bx (calls (outEs o)) hs ∧
  (PremW I bx → KLast I o i₀ → ∀ Ψ, C Ψ → ∀ σ', I.Same σ' → ∀ (kh : ℕ → E × E)
    (cs : List Stmt) (ks : List (ℕ × ℕ)) (next : List Stmt → List (ℕ × ℕ) → Prop)
    (kj : List (ℕ × ℕ) → E → E → Prop) (kret khalt : Prop),
    (∀ o' ∈ blockOps blk pos, o' ∈ I.ops) →
    ctrlSplit cs = ctrlSplit (ss ++ tl) → KsAt cl I.kf kh i₀ (calls (outEs o)) hs ks →
    OutK o tl next (if bx.isMain then khalt else kret) ks →
    wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl blk cs pos ks next kj kret khalt)

/-- **The jump table slots a placed block fills hold their targets** on every memory `Ag`
admits (a `match`'s arm entries, `blockFills`), the block's first instruction at the absolute
position `p₀`: the chain's `SLOT` reads them. -/
def FillsIn {κ₀ : ℕ} (Γ : Site κ₀) (Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) →
    MemoryImage κ → Prop) (p₀ : ℕ) (blk : List PStmt) : Prop :=
  ∀ f k i, (k, KVal.at f i) ∈ blockFills f blk p₀ → ∀ σ' Ψ kh κ (L : MemoryImage κ),
    Ag σ' Ψ kh κ L → L.read (addressOfIndex (Γ.l.tablesBase + k)) = some (Γ.tgt i)

theorem FillsIn.left {κ₀ : ℕ} {Γ : Site κ₀}
    {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {p₀ : ℕ}
    {a b : List PStmt} (h : FillsIn Γ Ag p₀ (a ++ b)) : FillsIn Γ Ag p₀ a :=
  fun f k i hm => h f k i (by rw [blockFills_append]; exact List.mem_append_left _ hm)

/-- A slot a block fills for the function `g` is filled for any other name at the same
position (the names only tag the targets). -/
def FillsAs (f g : FnId) (l : List Fill) (l' : List Fill) : Prop :=
  ∀ x ∈ l', ∃ i, x.2 = .at g i ∧ (x.1, KVal.at f i) ∈ l

mutual
theorem stmtFills_as (f g : FnId) : ∀ (s : PStmt) (pos : ℕ),
    FillsAs f g (stmtFills f s pos) (stmtFills g s pos)
  | .ite _ _ _ _ zero hasElse _ _ nonzero, pos, x, hx => by
      simp only [stmtFills, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · obtain ⟨i, h1, h2⟩ := blockFills_as f g zero _ x hx
        exact ⟨i, h1, Or.inl h2⟩
      · cases hasElse
        · simp at hx
        · obtain ⟨i, h1, h2⟩ := blockFills_as f g nonzero _ x (by simpa using hx)
          exact ⟨i, h1, Or.inr (by simpa using h2)⟩
  | .chain _ _ _ _ _ _ firsts stages, pos, x, hx => stagesFills_as f g firsts stages _ x hx
  | .op _ _, _, x, hx => by simp [stmtFills] at hx
  | .call _ _, _, x, hx => by simp [stmtFills] at hx
  | .loopNext _ _ _ _ _ _ _ _, _, x, hx => by simp [stmtFills] at hx
  | .dispatch _ _ _ _ _ _ _ _ _ _, _, x, hx => by simp [stmtFills] at hx
  | .ret _ _, _, x, hx => by simp [stmtFills] at hx
  | .halt _ _ _, _, x, hx => by simp [stmtFills] at hx

theorem blockFills_as (f g : FnId) : ∀ (b : List PStmt) (pos : ℕ),
    FillsAs f g (blockFills f b pos) (blockFills g b pos)
  | [], _, x, hx => by simp [blockFills] at hx
  | s :: ss, pos, x, hx => by
      simp only [blockFills, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · obtain ⟨i, h1, h2⟩ := stmtFills_as f g s pos x hx
        exact ⟨i, h1, Or.inl h2⟩
      · obtain ⟨i, h1, h2⟩ := blockFills_as f g ss _ x hx
        exact ⟨i, h1, Or.inr h2⟩

theorem armsFills_as (f g : FnId) (first : ℕ) : ∀ (as : List (List PStmt)) (j pos : ℕ),
    FillsAs f g (armsFills f first as j pos) (armsFills g first as j pos)
  | [], _, _, x, hx => by simp [armsFills] at hx
  | a :: as, j, pos, x, hx => by
      simp only [armsFills, List.mem_cons, List.mem_append] at hx ⊢
      rcases hx with rfl | hx | hx
      · exact ⟨pos, rfl, Or.inl rfl⟩
      · obtain ⟨i, h1, h2⟩ := blockFills_as f g a pos x hx
        exact ⟨i, h1, Or.inr (Or.inl h2)⟩
      · obtain ⟨i, h1, h2⟩ := armsFills_as f g first as _ _ x hx
        exact ⟨i, h1, Or.inr (Or.inr h2)⟩

theorem stagesFills_as (f g : FnId) : ∀ (firsts : List ℕ) (ss : List (List (List PStmt)))
    (pos : ℕ), FillsAs f g (stagesFills f firsts ss pos) (stagesFills g firsts ss pos)
  | _, [], _, x, hx => by simp [stagesFills] at hx
  | firsts, s :: ss, pos, x, hx => by
      simp only [stagesFills, List.mem_append] at hx ⊢
      rcases hx with hx | hx
      · obtain ⟨i, h1, h2⟩ := armsFills_as f g _ s 0 pos x hx
        exact ⟨i, h1, Or.inl h2⟩
      · obtain ⟨i, h1, h2⟩ := stagesFills_as f g firsts.tail ss _ x hx
        exact ⟨i, h1, Or.inr h2⟩
end

/-- `FillsIn` from the slots filled for one name (the function's own, as the layout gives
them). -/
theorem FillsIn.of_name {κ₀ : ℕ} {Γ : Site κ₀}
    {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {p₀ : ℕ}
    {blk : List PStmt} (name : FnId)
    (h : ∀ k i, (k, KVal.at name i) ∈ blockFills name blk p₀ → ∀ σ' Ψ kh κ (L : MemoryImage κ),
      Ag σ' Ψ kh κ L → L.read (addressOfIndex (Γ.l.tablesBase + k)) = some (Γ.tgt i)) :
    FillsIn Γ Ag p₀ blk := fun f k i hm => by
  obtain ⟨i', h1, h2⟩ := blockFills_as name f blk p₀ _ hm
  cases h1
  exact h k i h2

theorem bops_append (a b : List PStmt) (pos : ℕ) :
    blockOps (a ++ b) pos = blockOps a pos ++ blockOps b (pos + blockSize a) := by
  induction a generalizing pos with
  | nil => simp [blockOps, blockSize]
  | cons s ss ih => simp [blockOps, blockSize, ih, Nat.add_assoc]

section

variable {κ₀ : ℕ} {Γ : Site κ₀} {I : Inst}
  {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {bx : Ctx}

theorem BlkW.mono {C C' : (ℕ → E) → Prop} {blk : List PStmt} {ss tl : List Stmt} {o : Out}
    {i₀ pos : ℕ} (h : BlkW Γ I bx Ag cl C blk ss tl o i₀ pos) (hs : Stronger C' C) :
    BlkW Γ I bx Ag cl C' blk ss tl o i₀ pos := by
  obtain ⟨hs', hl, hh, h⟩ := h
  exact ⟨hs', hl, hh, fun hp hK Ψ hΨ => h hp hK Ψ (hs Ψ hΨ)⟩

/-- A block whose path returns, then statements off the path. -/
theorem BlkW.append_ret {C : (ℕ → E) → Prop} {blk₁ blk₂ : List PStmt} {ss₁ ss₂ tl : List Stmt}
    {es : List Ev} {vs : List V} {i₀ pos : ℕ}
    (h₁ : BlkW Γ I bx Ag cl C blk₁ ss₁ (ss₂ ++ tl) (.ret es vs) i₀ pos) :
    BlkW Γ I bx Ag cl C (blk₁ ++ blk₂) (ss₁ ++ ss₂) tl (.ret es vs) i₀ pos := by
  obtain ⟨hs, hl, hh, h⟩ := h₁
  refine ⟨hs, hl, hh, fun hp hK Ψ hΨ σ' hσ kh cs ks next kj kret khalt hops hcs hks hk => ?_⟩
  have hops₁ : ∀ o' ∈ blockOps blk₁ pos, o' ∈ I.ops := fun o' ho =>
    hops o' (by rw [bops_append]; exact List.mem_append_left _ ho)
  have hcs₁ : ctrlSplit cs = ctrlSplit (ss₁ ++ (ss₂ ++ tl)) := by rwa [← List.append_assoc]
  cases blk₂ with
  | nil =>
    rw [List.append_nil]
    exact h hp hK Ψ hΨ σ' hσ kh cs ks next kj kret khalt hops₁ hcs₁ hks hk
  | cons b bs =>
    rw [wLc_append _ _ _ _ _ _ _ blk₁ (b :: bs) (List.cons_ne_nil _ _)]
    exact h hp hK Ψ hΨ σ' hσ kh cs ks _ _ kret khalt hops₁ hcs₁ hks hk

theorem BlkW.append_core {C : (ℕ → E) → Prop} {blk₁ blk₂ : List PStmt} {ss₁ ss₂ tl : List Stmt}
    {es₁ : List Ev} {o o₂ : Out} {i₀ pos : ℕ}
    (hc : calls (outEs o) = calls es₁ ++ calls (outEs o₂))
    (hk : ∀ next kret ks, OutK o tl next kret ks →
      OutK o₂ tl next kret (ks.drop (calls es₁).length))
    (hkl : KLast I o i₀ → KLast I o₂ (i₀ + (calls es₁).length))
    (h₁ : BlkW Γ I bx Ag cl C blk₁ ss₁ (ss₂ ++ tl) (.fall es₁) i₀ pos)
    (h₂ : BlkW Γ I bx Ag cl C blk₂ ss₂ tl o₂ (i₀ + (calls es₁).length) (pos + blockSize blk₁)) :
    BlkW Γ I bx Ag cl C (blk₁ ++ blk₂) (ss₁ ++ ss₂) tl o i₀ pos := by
  obtain ⟨hs₁, hl₁, hh₁, h₁⟩ := h₁
  obtain ⟨hs₂, hl₂, hh₂, h₂⟩ := h₂
  simp only [outEs] at hl₁ hh₁
  refine ⟨hs₁ ++ hs₂, by rw [List.length_append, hl₁, hl₂, hc, List.length_append],
    by rw [hc]; exact hh₁.append hh₂ hl₁, ?_⟩
  intro hp hK Ψ hΨ σ' hσ kh cs ks next kj kret khalt hops hcs hks hk'
  obtain ⟨-, hks⟩ := hks
  rw [hc] at hks
  have hK₁ : KLast I (.fall es₁) i₀ := fun _ _ h => by cases h
  have hops₁ : ∀ o' ∈ blockOps blk₁ pos, o' ∈ I.ops := fun o' ho =>
    hops o' (by rw [bops_append]; exact List.mem_append_left _ ho)
  have hops₂ : ∀ o' ∈ blockOps blk₂ (pos + blockSize blk₁), o' ∈ I.ops := fun o' ho =>
    hops o' (by rw [bops_append]; exact List.mem_append_right _ ho)
  have hcs₁ : ctrlSplit cs = ctrlSplit (ss₁ ++ (ss₂ ++ tl)) := by rwa [← List.append_assoc]
  have hks₁ : KsAt cl I.kf kh i₀ (calls (outEs (.fall es₁))) hs₁ ks := by
    refine ⟨hl₁, fun j hj => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hks j (by rw [List.length_append]; simp only [outEs] at hj; omega)
    simp only [outEs] at hj ⊢
    refine ⟨h1, by rw [h2, List.getElem?_append_left hj], ?_⟩
    rw [h3, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hl₁]; exact hj)]
  have hnext : ∀ cs', ctrlSplit cs' = ctrlSplit (ss₂ ++ tl) →
      wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl blk₂ cs' (pos + blockSize blk₁)
        (ks.drop (calls es₁).length) next kj kret khalt := by
    intro cs' hcs'
    refine h₂ hp (hkl hK) Ψ hΨ σ' hσ kh cs' _ next kj kret khalt hops₂ hcs' ⟨hl₂, fun j hj => ?_⟩
      (hk next _ ks hk')
    obtain ⟨⟨kfp, h1, h1'⟩, h2, h3⟩ := hks ((calls es₁).length + j)
      (by rw [List.length_append]; omega)
    refine ⟨⟨kfp, by rw [List.getElem?_drop, h1, Nat.add_assoc], by rw [Nat.add_assoc]; exact h1'⟩,
      ?_, ?_⟩
    · rw [Nat.add_assoc, h2, List.getElem?_append_right (by omega)]
      simp
    · rw [Nat.add_assoc, h3, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hl₁]
      simp
  cases blk₂ with
  | nil =>
    rw [List.append_nil]
    refine h₁ hp hK₁ Ψ hΨ σ' hσ kh cs ks next kj kret khalt hops₁ hcs₁ hks₁ fun cs' hcs' => ?_
    have := hnext cs' hcs'
    rwa [wLc] at this
  | cons b bs =>
    rw [wLc_append _ _ _ _ _ _ _ blk₁ (b :: bs) (List.cons_ne_nil _ _)]
    exact h₁ hp hK₁ Ψ hΨ σ' hσ kh cs ks _ _ kret khalt hops₁ hcs₁ hks₁ hnext

/-- A block whose path falls through, then a block on the path. -/
theorem BlkW.append_fall {C : (ℕ → E) → Prop} {blk₁ blk₂ : List PStmt} {ss₁ ss₂ tl : List Stmt}
    {es₁ : List Ev} {o₂ : Out} {i₀ pos : ℕ}
    (h₁ : BlkW Γ I bx Ag cl C blk₁ ss₁ (ss₂ ++ tl) (.fall es₁) i₀ pos)
    (h₂ : BlkW Γ I bx Ag cl C blk₂ ss₂ tl o₂ (i₀ + (calls es₁).length) (pos + blockSize blk₁)) :
    BlkW Γ I bx Ag cl C (blk₁ ++ blk₂) (ss₁ ++ ss₂) tl (o₂.pre es₁) i₀ pos := by
  cases o₂ with
  | stuck =>
    exact ⟨[], by simp [outEs, Out.pre, calls], HsOk.nil _ _ _,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk => hk.elim⟩
  | fall es₂ =>
    refine BlkW.append_core (by simp [outEs, Out.pre, calls_append']) (fun next kret ks hk => ?_)
      (fun _ _ _ h => by cases h) h₁ h₂
    intro cs' hcs'
    have := hk cs' hcs'
    rwa [calls_append', List.length_append, ← List.drop_drop] at this
  | ret es₂ vs =>
    refine BlkW.append_core (by simp [outEs, Out.pre, calls_append']) (fun _ _ _ hk => hk)
      (fun hK es vs' he => ?_) h₁ h₂
    injection he with h1 h2
    subst h1 h2
    have := hK (es₁ ++ es₂) vs rfl
    rw [calls_append', List.length_append] at this
    omega

/-- **A straight-line instruction's relation gives its words** on the memories `Ag`, for every
frame word and valuation `Same` as the instance's (from `FrameHW.lean`'s lemmas and
`Inst.Ok`: a final instruction names no temporary's cell but a temporary's `DEREF`). -/
def OpOK (Γ : Site κ₀) (I : Inst)
    (Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop) (cl : List Call) : Prop :=
  ∀ (Ψ : ℕ → E) (σ' : Val), I.Same σ' → ∀ (kh : ℕ → E × E) (h : List LHint) (o : LOp) (pos : ℕ)
    (cs : List Stmt) (ks : List (ℕ × ℕ)) (next : List Stmt → List (ℕ × ℕ) → Prop)
    (kj : List (ℕ × ℕ) → E → E → Prop) (kret khalt : Prop),
    o ∈ I.ops → OpW I Ψ o → next cs ks →
    wS Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl (.op h o) cs pos ks next kj kret khalt

/-- Straight-line instructions whose relations the constraint gives hand the cursor on. -/
theorem wLc_ops (hok : OpOK Γ I Ag cl) {C : (ℕ → E) → Prop} {Ψ : ℕ → E} (hΨ : C Ψ) {σ' : Val}
    (hσ : I.Same σ') (kh : ℕ → E × E) :
    ∀ (blk : List PStmt), (∀ s ∈ blk, ∃ h o, s = PStmt.op h o ∧ ∀ Ψ, C Ψ → OpW I Ψ o) →
    ∀ (pos : ℕ), (∀ o' ∈ blockOps blk pos, o' ∈ I.ops) → ∀ (cs : List Stmt) (ks : List (ℕ × ℕ))
    (next : List Stmt → List (ℕ × ℕ) → Prop) (kj : List (ℕ × ℕ) → E → E → Prop)
    (kret khalt : Prop), next cs ks →
    wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl blk cs pos ks next kj kret khalt
  | [], _, _, _, _, _, _, _, _, _, hn => by rw [wLc]; exact hn
  | s :: ss, hs, pos, hops, cs, ks, next, kj, kret, khalt, hn => by
    obtain ⟨h, o, rfl, hw⟩ := hs s (List.mem_cons_self ..)
    rw [wLc]
    refine hok Ψ σ' hσ kh h o pos cs ks _ _ kret khalt
      (hops o (by simp [blockOps, stmtOps])) (hw Ψ hΨ) ?_
    exact wLc_ops hok hΨ hσ kh ss (fun s' hs' => hs s' (List.mem_cons_of_mem _ hs'))
      (pos + stmtSize (.op h o)) (fun o' ho' => hops o' (by
        simp only [blockOps, List.mem_append]; exact Or.inr ho')) cs ks next kj kret khalt hn

end

theorem outEs_pre {o : Out} (h : o ≠ .stuck) (es : List Ev) :
    outEs (o.pre es) = es ++ outEs o := by
  cases o <;> simp_all [outEs, Out.pre]

section

variable {κ₀ : ℕ} {Γ : Site κ₀}
  {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Ctx} {I : Inst}

/-- The words of straight-line instructions the constraint gives, then one control statement. -/
theorem blkW_ops_ctl (hok : OpOK Γ I Ag cl) {C : (ℕ → E) → Prop} {ops : List PStmt}
    {X : PStmt} {bx : Ctx} {ss tl : List Stmt} {es : List Ev} {vs : List V} {i₀ pos : ℕ}
    (hc : calls es = [])
    (hW : ∀ s ∈ ops, ∃ h o, s = PStmt.op h o ∧ ∀ Ψ, C Ψ → OpW I Ψ o)
    (hX : PremW I bx → ∀ Ψ, C Ψ → ∀ σ', I.Same σ' → ∀ (kh : ℕ → E × E) (cs : List Stmt) (pos : ℕ)
      (ks : List (ℕ × ℕ)) (next : List Stmt → List (ℕ × ℕ) → Prop)
      (kj : List (ℕ × ℕ) → E → E → Prop) (kret khalt : Prop),
      (∀ o' ∈ stmtOps X pos, o' ∈ I.ops) → (if bx.isMain then khalt else kret) →
      wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl [X] cs pos ks next kj kret khalt) :
    BlkW Γ I bx Ag cl C (ops ++ [X]) ss tl (.ret es vs) i₀ pos := by
  refine ⟨[], by simp [outEs, hc], HsOk.nil _ _ _,
    fun hp _ Ψ hΨ σ' hσ kh cs ks next kj kret khalt hbo _ _ hk => ?_⟩
  rw [wLc_append _ _ _ _ _ _ _ ops [X] (List.cons_ne_nil _ _)]
  have hbo₁ : ∀ o' ∈ blockOps ops pos, o' ∈ I.ops := fun o' ho =>
    hbo o' (by rw [bops_append]; exact List.mem_append_left _ ho)
  refine wLc_ops hok hΨ hσ kh ops hW pos hbo₁
    cs ks _ _ kret khalt (hX hp Ψ hΨ σ' hσ kh cs _ ks next kj kret khalt (fun o' ho => hbo o' (by
      rw [bops_append]
      exact List.mem_append_right _ (by simpa [blockOps] using ho))) hk)

end

/-- The memories `Ag` hold the frame words below the frame size (`AgOf`'s first part). -/
def AgOwn (I : Inst) (Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop) : Prop :=
  ∀ σ' Ψ kh κ (L : MemoryImage κ), Ag σ' Ψ kh κ L → ∀ n < I.size,
    L.read (addressOfIndex (I.fp + n)) = some (fwd I.hdr ⟨patchT I Ψ σ', kh⟩ n)

/-- The memories `Ag` hold the path's callee frames (`AgOf`'s `FrameOK.kid` and third part): call
`i` of `cl` at the callee frame `I.kf[i]` has its header `kh i` and its arguments (and a registered
loop helper's self pointer), an entered call its returns; and it passes its callee's constant
parameters as their words (`FrameOK.kcs`). -/
def AgKids (ctx : Compiler.Ctx) (I : Inst)
    (Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop) (cl : List Call) : Prop :=
  ∀ σ' Ψ kh κ (L : MemoryImage κ), Ag σ' Ψ kh κ L → ∀ (i : ℕ) (c : Call) (kfp : ℕ),
    cl[i]? = some c → I.kf[i]? = some kfp →
    L.read (addressOfIndex (kfp + 0)) = some (kh i).1 ∧
    L.read (addressOfIndex (kfp + 1)) = some (kh i).2 ∧
    (∀ k (hk : k < c.args.length), L.read (addressOfIndex (kfp + (2 + k))) = some (σ' c.args[k])) ∧
    (((ctx.loops[c.f]?).any (·.registered)) = true →
      L.read (addressOfIndex (kfp + (2 + c.args.length))) = some (ofK (addressOfIndex kfp))) ∧
    (c.taken = true → ∀ k (hk : k < c.rets.length),
      L.read (addressOfIndex (kfp + (2 + c.args.length + k))) = some (σ' c.rets[k])) ∧
    ∀ x ∈ constsOf ctx.loops c.f, ∀ hk : x.1 < c.args.length, σ' c.args[x.1] = x.2

section

variable {κ₀ : ℕ} {Γ : Site κ₀}
  {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {I : Inst}

/-- **The words of straight-line instructions, then one control statement**, for any path
outcome, at the absolute position `pos`: the headers `hs` of the control statement's calls. -/
theorem blkW_ops_ctl' (hok : OpOK Γ I Ag cl) {C : (ℕ → E) → Prop} {ops : List PStmt}
    {X : PStmt} {bx : Compiler.Ctx} {ss tl : List Stmt} {o : Out} {i₀ pos : ℕ}
    (hs : List (E × E)) (hlen : hs.length = (calls (outEs o)).length)
    (hHs : HsOk I bx (calls (outEs o)) hs)
    (hW : ∀ s ∈ ops, ∃ h o, s = PStmt.op h o ∧ ∀ Ψ, C Ψ → OpW I Ψ o)
    (hX : ∀ Ψ, C Ψ → ∀ σ', I.Same σ' → ∀ (kh : ℕ → E × E) (cs : List Stmt)
      (ks : List (ℕ × ℕ)) (next : List Stmt → List (ℕ × ℕ) → Prop)
      (kj : List (ℕ × ℕ) → E → E → Prop) (kret khalt : Prop),
      (∀ o' ∈ stmtOps X (pos + blockSize ops), o' ∈ I.ops) → ctrlSplit cs = ctrlSplit (ss ++ tl) →
      KsAt cl I.kf kh i₀ (calls (outEs o)) hs ks →
      OutK o tl next (if bx.isMain then khalt else kret) ks →
      wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl [X] cs (pos + blockSize ops) ks next
        kj kret khalt) :
    BlkW Γ I bx Ag cl C (ops ++ [X]) ss tl o i₀ pos := by
  refine ⟨hs, hlen, hHs, fun _ _ Ψ hΨ σ' hσ kh cs ks next kj kret khalt hbo hcs hks hk => ?_⟩
  rw [wLc_append _ _ _ _ _ _ _ ops [X] (List.cons_ne_nil _ _)]
  have hbo₁ : ∀ o' ∈ blockOps ops pos, o' ∈ I.ops := fun o' ho =>
    hbo o' (by rw [bops_append]; exact List.mem_append_left _ ho)
  refine wLc_ops hok hΨ hσ kh ops hW pos hbo₁ cs ks _ _ kret khalt
    (hX Ψ hΨ σ' hσ kh cs ks next kj kret khalt (fun o' ho => hbo o' (by
      rw [bops_append]
      exact List.mem_append_right _ (by simpa [blockOps] using ho))) hcs hks hk)

/-- **`BlkW` given the frame's return** (`main`'s closing jump for `main`): the words of a block
whose path falls through into a return of its own block, as a tail call needs them. -/
def BlkWK (Γ : Site κ₀) (I : Inst) (bx : Compiler.Ctx)
    (Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop) (cl : List Call)
    (C : (ℕ → E) → Prop) (blk : List PStmt) (ss tl : List Stmt) (o : Out) (i₀ pos : ℕ) : Prop :=
  ∃ hs : List (E × E), hs.length = (calls (outEs o)).length ∧ HsOk I bx (calls (outEs o)) hs ∧
  (PremW I bx → i₀ + (calls (outEs o)).length = I.kf.length → ∀ Ψ, C Ψ → ∀ σ', I.Same σ' → ∀ (kh : ℕ → E × E)
    (cs : List Stmt)
    (ks : List (ℕ × ℕ)) (next : List Stmt → List (ℕ × ℕ) → Prop)
    (kj : List (ℕ × ℕ) → E → E → Prop) (kret khalt : Prop),
    (∀ o' ∈ blockOps blk pos, o' ∈ I.ops) →
    ctrlSplit cs = ctrlSplit (ss ++ tl) → KsAt cl I.kf kh i₀ (calls (outEs o)) hs ks →
    OutK o tl next (if bx.isMain then khalt else kret) ks → (if bx.isMain then khalt else kret) →
    wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl blk cs pos ks next kj kret khalt)

theorem BlkWK.mono {C C' : (ℕ → E) → Prop} {bx : Compiler.Ctx} {blk : List PStmt}
    {ss tl : List Stmt} {o : Out} {i₀ pos : ℕ} (h : BlkWK Γ I bx Ag cl C blk ss tl o i₀ pos)
    (hs : Stronger C' C) : BlkWK Γ I bx Ag cl C' blk ss tl o i₀ pos := by
  obtain ⟨hs', hl, hh, h⟩ := h
  exact ⟨hs', hl, hh, fun hP hL Ψ hΨ => h hP hL Ψ (hs Ψ hΨ)⟩

/-- A block given the frame's return that falls through, then a block on the path that
returns. -/
theorem BlkWK.append_ret {C : (ℕ → E) → Prop} {bx : Compiler.Ctx} {blk₁ blk₂ : List PStmt}
    {ss₁ ss₂ tl : List Stmt} {es₁ es₂ : List Ev} {vs : List V} {i₀ pos : ℕ}
    (h₁ : BlkWK Γ I bx Ag cl C blk₁ ss₁ (ss₂ ++ tl) (.fall es₁) i₀ pos)
    (h₂ : BlkW Γ I bx Ag cl C blk₂ ss₂ tl (.ret es₂ vs) (i₀ + (calls es₁).length)
      (pos + blockSize blk₁)) (hc₂ : calls es₂ = []) :
    BlkW Γ I bx Ag cl C (blk₁ ++ blk₂) (ss₁ ++ ss₂) tl (.ret (es₁ ++ es₂) vs) i₀ pos := by
  obtain ⟨hs₁, hl₁, hh₁, h₁⟩ := h₁
  obtain ⟨hs₂, hl₂, hh₂, h₂⟩ := h₂
  have hc : calls (outEs (.ret (es₁ ++ es₂) vs)) = calls es₁ ++ calls (outEs (.ret es₂ vs)) := by
    simp [outEs, calls_append']
  simp only [outEs] at hl₁ hh₁
  refine ⟨hs₁ ++ hs₂, by rw [List.length_append, hl₁, hl₂, hc, List.length_append],
    by rw [hc]; exact HsOk.append hh₁ hh₂ hl₁, ?_⟩
  intro hP hK Ψ hΨ σ' hσ kh cs ks next kj kret khalt hops hcs hks hk'
  have hK₀ := hK (es₁ ++ es₂) vs rfl
  rw [calls_append', List.length_append] at hK₀
  have hK₂ : KLast I (.ret es₂ vs) (i₀ + (calls es₁).length) := fun _ _ he => by
    injection he with h1 h2
    subst h1 h2
    omega
  have hK₁ : i₀ + (calls (outEs (.fall es₁))).length = I.kf.length := by
    simp only [outEs]
    rw [hc₂] at hK₀
    simpa using hK₀
  obtain ⟨-, hks⟩ := hks
  rw [hc] at hks
  have hops₁ : ∀ o' ∈ blockOps blk₁ pos, o' ∈ I.ops := fun o' ho =>
    hops o' (by rw [bops_append]; exact List.mem_append_left _ ho)
  have hops₂ : ∀ o' ∈ blockOps blk₂ (pos + blockSize blk₁), o' ∈ I.ops := fun o' ho =>
    hops o' (by rw [bops_append]; exact List.mem_append_right _ ho)
  have hcs₁ : ctrlSplit cs = ctrlSplit (ss₁ ++ (ss₂ ++ tl)) := by rwa [← List.append_assoc]
  have hks₁ : KsAt cl I.kf kh i₀ (calls (outEs (.fall es₁))) hs₁ ks := by
    refine ⟨hl₁, fun j hj => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hks j (by rw [List.length_append]; simp only [outEs] at hj; omega)
    simp only [outEs] at hj ⊢
    refine ⟨h1, by rw [h2, List.getElem?_append_left hj], ?_⟩
    rw [h3, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hl₁]; exact hj)]
  have hnext : ∀ cs', ctrlSplit cs' = ctrlSplit (ss₂ ++ tl) →
      wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl blk₂ cs' (pos + blockSize blk₁)
        (ks.drop (calls es₁).length) next kj kret khalt := by
    intro cs' hcs'
    refine h₂ hP hK₂ Ψ hΨ σ' hσ kh cs' _ next kj kret khalt hops₂ hcs' ⟨hl₂, fun j hj => ?_⟩ hk'
    obtain ⟨⟨kfp, h1, h1'⟩, h2, h3⟩ := hks ((calls es₁).length + j)
      (by rw [List.length_append]; omega)
    refine ⟨⟨kfp, by rw [List.getElem?_drop, h1, Nat.add_assoc], by rw [Nat.add_assoc]; exact h1'⟩,
      ?_, ?_⟩
    · rw [Nat.add_assoc, h2, List.getElem?_append_right (by omega)]
      simp
    · rw [Nat.add_assoc, h3, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hl₁]
      simp
  cases blk₂ with
  | nil =>
    rw [List.append_nil]
    refine h₁ hP hK₁ Ψ hΨ σ' hσ kh cs ks next kj kret khalt hops₁ hcs₁ hks₁ (fun cs' hcs' => ?_) hk'
    have := hnext cs' hcs'
    rwa [wLc] at this
  | cons b bs =>
    rw [wLc_append _ _ _ _ _ _ _ blk₁ (b :: bs) (List.cons_ne_nil _ _)]
    exact h₁ hP hK₁ Ψ hΨ σ' hσ kh cs ks _ _ kret khalt hops₁ hcs₁ hks₁ hnext hk'

/-- `blkW_ops_ctl'` given the frame's return. -/
theorem blkWK_ops_ctl (hok : OpOK Γ I Ag cl) {C : (ℕ → E) → Prop} {ops : List PStmt}
    {X : PStmt} {bx : Compiler.Ctx} {ss tl : List Stmt} {o : Out} {i₀ pos : ℕ}
    (hs : List (E × E)) (hlen : hs.length = (calls (outEs o)).length)
    (hHs : HsOk I bx (calls (outEs o)) hs)
    (hW : ∀ s ∈ ops, ∃ h o, s = PStmt.op h o ∧ ∀ Ψ, C Ψ → OpW I Ψ o)
    (hX : PremW I bx → i₀ + (calls (outEs o)).length = I.kf.length → ∀ Ψ, C Ψ → ∀ σ',
      I.Same σ' → ∀ (kh : ℕ → E × E) (cs : List Stmt)
      (ks : List (ℕ × ℕ)) (next : List Stmt → List (ℕ × ℕ) → Prop)
      (kj : List (ℕ × ℕ) → E → E → Prop) (kret khalt : Prop),
      (∀ o' ∈ stmtOps X (pos + blockSize ops), o' ∈ I.ops) → ctrlSplit cs = ctrlSplit (ss ++ tl) →
      KsAt cl I.kf kh i₀ (calls (outEs o)) hs ks →
      OutK o tl next (if bx.isMain then khalt else kret) ks → (if bx.isMain then khalt else kret) →
      wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl [X] cs (pos + blockSize ops) ks next
        kj kret khalt) :
    BlkWK Γ I bx Ag cl C (ops ++ [X]) ss tl o i₀ pos := by
  refine ⟨hs, hlen, hHs, fun hP hL Ψ hΨ σ' hσ kh cs ks next kj kret khalt hbo hcs hks hk hK => ?_⟩
  rw [wLc_append _ _ _ _ _ _ _ ops [X] (List.cons_ne_nil _ _)]
  have hbo₁ : ∀ o' ∈ blockOps ops pos, o' ∈ I.ops := fun o' ho =>
    hbo o' (by rw [bops_append]; exact List.mem_append_left _ ho)
  refine wLc_ops hok hΨ hσ kh ops hW pos hbo₁ cs ks _ _ kret khalt
    (hX hP hL Ψ hΨ σ' hσ kh cs ks next kj kret khalt (fun o' ho => hbo o' (by
      rw [bops_append]
      exact List.mem_append_right _ (by simpa [blockOps] using ho))) hcs hks hk hK)

end



section

variable {σ σ' : Val}

mutual
/-- The selectors on a statement's path depend only on its uses. -/
theorem sels1_congr : ∀ (s : Stmt), (∀ v ∈ Stmt.uses s, σ' v = σ v) → sels1 σ' s = sels1 σ s
  | .atom _, _ => rfl
  | .ite c z n, h => by
      simp only [Stmt.uses, List.mem_cons, List.mem_append] at h
      rw [sels1, sels1, h c (Or.inl rfl), pathSels_congr z fun v hv => h v (Or.inr (Or.inl hv)),
        pathSels_congr n fun v hv => h v (Or.inr (Or.inr hv))]
  | .match_ x arms, h => by
      simp only [Stmt.uses, List.mem_cons] at h
      rw [sels1, sels1, armSels_congr x (h x (Or.inl rfl)) arms 0 fun v hv => h v (Or.inr hv)]
  | .call .., _ => rfl
  | .callIf .., _ => rfl
  | .dispatch .., _ => rfl
  | .ret _, _ => rfl

/-- The selectors on a block's path depend only on its uses. -/
theorem pathSels_congr : ∀ (ss : List Stmt), (∀ v ∈ Stmt.usesList ss, σ' v = σ v) →
    pathSels σ' ss = pathSels σ ss
  | [], _ => rfl
  | s :: ss, h => by
      simp only [Stmt.usesList, List.mem_append] at h
      rw [pathSels, pathSels, walk1_congr s fun v hv => h v (Or.inl hv),
        sels1_congr s fun v hv => h v (Or.inl hv), pathSels_congr ss fun v hv => h v (Or.inr hv)]

theorem armSels_congr (x : V) (hx : σ' x = σ x) : ∀ (arms : List (List Stmt)) (j : ℕ),
    (∀ v ∈ Stmt.usesArms arms, σ' v = σ v) → armSels σ' x j arms = armSels σ x j arms
  | [], _, _ => rfl
  | a :: as, j, h => by
      simp only [Stmt.usesArms, List.mem_append] at h
      rw [armSels, armSels, hx, pathSels_congr a fun v hv => h v (Or.inl hv),
        armSels_congr x hx as (j + 1) fun v hv => h v (Or.inr hv)]
end

mutual
/-- The selectors on a statement's path are among its uses. -/
theorem sels1_sub : ∀ (s : Stmt), ∀ v ∈ sels1 σ s, v ∈ Stmt.uses s
  | .atom _, _, h => by simp [sels1] at h
  | .ite c z n, v, h => by
      simp only [sels1] at h
      simp only [Stmt.uses, List.mem_cons, List.mem_append]
      split at h
      · exact Or.inr (Or.inl (pathSels_sub z v h))
      · exact Or.inr (Or.inr (pathSels_sub n v h))
  | .match_ x arms, v, h => by
      simp only [sels1, List.mem_cons] at h
      simp only [Stmt.uses, List.mem_cons]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (armSels_sub x arms 0 v h)
  | .call .., _, h => by simp [sels1] at h
  | .callIf .., _, h => by simp [sels1] at h
  | .dispatch x .., v, h => by
      simp only [sels1, List.mem_singleton] at h
      simp [Stmt.uses, h]
  | .ret _, _, h => by simp [sels1] at h

/-- The selectors on a block's path are among its uses. -/
theorem pathSels_sub : ∀ (ss : List Stmt), ∀ v ∈ pathSels σ ss, v ∈ Stmt.usesList ss
  | [], _, h => by simp [pathSels] at h
  | s :: ss, v, h => by
      simp only [pathSels] at h
      simp only [Stmt.usesList, List.mem_append]
      split at h
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl (sels1_sub s v h)
        · exact Or.inr (pathSels_sub ss v h)
      · exact Or.inl (sels1_sub s v h)

theorem armSels_sub (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ),
    ∀ v ∈ armSels σ x j arms, v ∈ Stmt.usesArms arms
  | [], _, _, h => by simp [armSels] at h
  | a :: as, j, v, h => by
      simp only [armSels] at h
      simp only [Stmt.usesArms, List.mem_append]
      split at h
      · exact Or.inl (pathSels_sub a v h)
      · exact Or.inr (armSels_sub x as (j + 1) v h)
end

end

/-- The walk's instance of a path with the callee frames `kfps`. -/
noncomputable def instK {κ₀ : ℕ} (W : World κ₀) (tf : TracedFn) (pf : Placed) (fp : ℕ)
    (hdr : E × E) (σ : Val) (es : List Ev) (kfps : List ℕ) : Inst :=
  { instOf W tf pf fp hdr σ es with kf := kfps }

/-- The memories of the walk's words: the frame words patched at the temporaries' cells. -/
def agK {κ₀ : ℕ} (W : World κ₀) (tf : TracedFn) (pf : Placed) (fp : ℕ) (hdr : E × E)
    (es : List Ev) (kfps : List ℕ) (I : Inst) :
    Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop :=
  fun σ' Ψ kh => AgOf W tf fp σ' es kfps hdr ⟨patchT I Ψ σ', kh⟩ pf.fn.frameSize

mutual
theorem stmtFills_lt (f : FnId) : ∀ (s : PStmt) (pos k i : ℕ), (k, KVal.at f i) ∈ stmtFills f s pos →
    i ≤ pos + stmtSize s
  | .ite _ _ _ _ zero hasElse _ _ nonzero, pos, k, i, h => by
      simp only [stmtFills, List.mem_append] at h
      simp only [stmtSize]
      rcases h with h | h
      · have := blockFills_lt f zero (pos + 2) k i h
        omega
      · cases hasElse
        · simp at h
        · simp only [↓reduceIte] at h
          have := blockFills_lt f nonzero _ k i h
          simp only [elseAt, ↓reduceIte] at this
          simp only [↓reduceIte]
          omega
  | .chain _ _ _ _ _ _ firsts stages, pos, k, i, h => by
      simp only [stmtFills] at h
      simp only [stmtSize]
      have := stagesFills_lt f firsts stages (pos + 3) k i h
      omega
  | .op .., _, _, _, h => by simp [stmtFills] at h
  | .call .., _, _, _, h => by simp [stmtFills] at h
  | .loopNext .., _, _, _, h => by simp [stmtFills] at h
  | .dispatch .., _, _, _, h => by simp [stmtFills] at h
  | .ret .., _, _, _, h => by simp [stmtFills] at h
  | .halt .., _, _, _, h => by simp [stmtFills] at h

theorem blockFills_lt (f : FnId) : ∀ (b : List PStmt) (pos k i : ℕ),
    (k, KVal.at f i) ∈ blockFills f b pos → i ≤ pos + blockSize b
  | [], _, _, _, h => by simp [blockFills] at h
  | s :: ss, pos, k, i, h => by
      simp only [blockFills, List.mem_append] at h
      simp only [blockSize]
      rcases h with h | h
      · have := stmtFills_lt f s pos k i h
        omega
      · have := blockFills_lt f ss _ k i h
        omega

theorem armsFills_lt (f : FnId) (first : ℕ) : ∀ (as : List (List PStmt)) (j pos k i : ℕ),
    (k, KVal.at f i) ∈ armsFills f first as j pos → i ≤ pos + armsSize as
  | [], _, _, _, _, h => by simp [armsFills] at h
  | a :: as, j, pos, k, i, h => by
      simp only [armsFills, List.mem_cons, List.mem_append, Prod.mk.injEq, KVal.at.injEq] at h
      simp only [armsSize]
      rcases h with ⟨-, -, rfl⟩ | h | h
      · omega
      · have := blockFills_lt f a pos k i h
        omega
      · have := armsFills_lt f first as (j + 1) _ k i h
        omega

theorem stagesFills_lt (f : FnId) : ∀ (firsts : List ℕ) (sts : List (List (List PStmt)))
    (pos k i : ℕ), (k, KVal.at f i) ∈ stagesFills f firsts sts pos → i ≤ pos + stagesSize sts
  | _, [], _, _, _, h => by simp [stagesFills] at h
  | firsts, st :: sts, pos, k, i, h => by
      simp only [stagesFills, List.mem_append] at h
      simp only [stagesSize]
      rcases h with h | h
      · have := armsFills_lt f _ st 0 pos k i h
        omega
      · have := stagesFills_lt f firsts.tail sts _ k i h
        omega
end

section

variable {κ₀ : ℕ} {W : World κ₀} {tf : TracedFn} {pf : Placed} {fp : ℕ} {hdr : E × E} {σ : Val}
  {es : List Ev} {kfps : List ℕ}

theorem agOwn_K : AgOwn (instK W tf pf fp hdr σ es kfps)
    (agK W tf pf fp hdr es kfps (instK W tf pf fp hdr σ es kfps)) :=
  fun _ _ _ _ _ hA n hn => hA.1 n hn

theorem agKids_K : AgKids (ctxOf (loopTable W.p) (sigTable W.p) tf) (instK W tf pf fp hdr σ es kfps)
    (agK W tf pf fp hdr es kfps (instK W tf pf fp hdr σ es kfps)) (calls es) := by
  intro σ' Ψ kh κ L hA i c kfp hc hk
  obtain ⟨h0, h1, h2, h3⟩ := hA.2.1.kid i c kfp hc hk
  exact ⟨h0, h1, h2, h3, fun ht k hk' => hA.2.2.1 i c kfp hc hk ht k hk',
    hA.2.1.kcs c (List.mem_of_getElem? hc)⟩

end

end
end LeanVM.Compiler.Complete
