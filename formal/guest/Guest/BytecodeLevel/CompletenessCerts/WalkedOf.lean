/-
  Guest.BytecodeLevel.CompletenessCerts.WalkedOf

  The skeleton's walk shows what `Walked` says: each step's state at its position, each block it
  opens an arm of a branch, each control record a control statement's.
-/

module

public import Guest.BytecodeLevel.CompletenessCerts.Walked
public import Guest.BytecodeLevel.CompletenessCerts.SoundPc

/-!
# What the walk shows

By induction on the walk (`SkS`, `SkL`, `SkA`), from a state whose block has the walk's context:
the statements' states (`StAt`: block, selectors named and step; a branch's arms' slots), the
blocks opened (`ArmOf`: an arm of a branch, its record the arm's context, kind and index, its
chained read the branch's), the control records passed (`WPost`).
-/

namespace LeanVM.Guest.BytecodeLevel.CompletenessCerts

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec

@[expose] public section

variable {X : SX}

/-- A block record's fields, as `blkOk` checks them. -/
theorem blkOk_spec {b par sa se br kd arm : ℕ} (h : blkOk X b par sa se br kd arm = true) :
    (X.D.L.blk b).par = par ∧ (X.D.L.blk b).ctx = ⟨se, br, sa⟩ ∧ (X.D.L.blk b).kind = kd ∧
      (X.D.L.blk b).arm = arm := by
  unfold blkOk at h
  simp only [natSeq_eq, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  simp only [Local.Layout.blk, Local.Block.ofNat, Local.Block.ctx, ← bits_fld, ← gv_eq]
  exact ⟨h1, by rw [h2, h3, h4], h5, h6⟩

/-- The kind of a branch's arm `k` (`Local.Block.kind`). -/
def kindOf : Stmt → ℕ → ℕ
  | .ite .., 0 => Local.kindZero
  | .ite .., _ => Local.kindNonzero
  | _, _ => Local.kindArm

/-- The state at position `q` of statement `s` of context `c`: its block that context's, its
selectors named, its step passing. -/
def StAt (X : SX) (body : List Stmt) (q : ℕ) (s : Stmt) (c : Local.Ctx) (st : SkSt) : Prop :=
  (X.D.L.blk st.B).ctx = c ∧ NmOk X body st ∧
    ((∃ a, s = .atom a ∧ ∃ st', atomStep X st q a = some st') ∨ ((∀ a, s ≠ .atom a) ∧ ∃ st', ctlStep X st q s = some st'))

/-- Arm `k`'s chained table read, as the branch `s` at state `st0` names it. -/
def ChainOf (X : SX) (s : Stmt) (st0 : SkSt) (b k : ℕ) : Prop :=
  match s with
  | .match_ x arms => ∃ ct chn, chainPreS X st0.nm x (arms.length - 1 + 1) = some (ct, chn) ∧
      chainRowOk X b (ct.drop k) chn = true
  | _ => chainRowOk X b [] 0 = true

/-- **Block `b` is an arm** of a branch `s` at a position `Pos` holds (at the state `st0` of its
parent's block): its record the arm's context, kind and index, its chained read the branch's. -/
def ArmOf (X : SX) (body : List Stmt) (Pos : ℕ → Stmt → Local.Ctx → Prop) (b : ℕ) : Prop :=
  (X.D.L.blk b).par < b ∧ ∃ s st0, Pos (X.D.L.blk b).br s (X.D.L.blk st0.B).ctx ∧ st0.B = (X.D.L.blk b).par ∧
    StAt X body (X.D.L.blk b).br s (X.D.L.blk st0.B).ctx st0 ∧ (X.D.L.blk b).arm < (armsOf s).length ∧
    (X.D.L.blk b).kind = kindOf s (X.D.L.blk b).arm ∧
    (X.D.L.blk b).ctx = ⟨armAt (X.D.L.blk b).br (armsOf s) (X.D.L.blk b).arm +
      Local.sizeL ((armsOf s).getD (X.D.L.blk b).arm []), (X.D.L.blk b).br, armAt (X.D.L.blk b).br (armsOf s) (X.D.L.blk b).arm⟩ ∧
    ChainOf X s st0 b (X.D.L.blk b).arm

/-- **What a walk from `st` to `st'` shows** of the positions `Pos`, the blocks it opens arms of
branches at `Br`. -/
structure WPost (X : SX) (body : List Stmt) (Pos Br : ℕ → Stmt → Local.Ctx → Prop) (st st' : SkSt) : Prop where
  nb : st.nb ≤ st'.nb
  ci : st.ci ≤ st'.ci
  pos : ∀ q s c, Pos q s c → ∃ st0, st0.B < st'.nb ∧ StAt X body q s c st0 ∧ Slots X s st0
  ctl : ∀ i, st.ci ≤ i → i < st'.ci → ∃ q s c st0, Pos q s c ∧ st0.B < st'.nb ∧ StAt X body q s c st0 ∧
    Slots X s st0 ∧ (∀ a, s ≠ .atom a) ∧ st0.ci = i
  blk : ∀ b, st.nb ≤ b → b < st'.nb → ArmOf X body Br b

variable {body : List Stmt}

theorem ArmOf.mono {P P' : ℕ → Stmt → Local.Ctx → Prop} (h : ∀ q s c, P q s c → P' q s c) {b : ℕ}
    (hb : ArmOf X body P b) : ArmOf X body P' b := by
  obtain ⟨h1, s, st0, h2, h3⟩ := hb
  exact ⟨h1, s, st0, h _ _ _ h2, h3⟩

/-- A walk of no position. -/
theorem WPost.refl {P Q : ℕ → Stmt → Local.Ctx → Prop} (st : SkSt) (hP : ∀ q s c, ¬ P q s c) : WPost X body P Q st st where
  nb := le_rfl
  ci := le_rfl
  pos q s c h := (hP q s c h).elim
  ctl i h1 h2 := by omega
  blk b h1 h2 := by omega

/-! ## Selectors named -/

theorem bitK_setK (m n s : ℕ) : bitK (setK m n) s = (bitK m s || decide (n = s)) := by
  have h : ∀ x k, bitK x k = x.testBit k := fun x k ↦ by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    show Nat.beq (Nat.land (x >>> k) 1) 1 = _
    rw [show Nat.land (x >>> k) 1 = (x >>> k) &&& 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
    cases h : Nat.beq (x / 2 ^ k % 2) 1
    · simp only [Bool.false_eq, decide_eq_false_iff_not]
      exact fun h' ↦ by rw [h', Nat.beq_refl] at h; cases h
    · exact (decide_eq_true (Nat.eq_of_beq_eq_true h)).symm
  rw [h, h]
  show (m ||| 1 <<< n).testBit s = _
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

/-- The selectors `nameV` adds: those of the values `V.n` of `vs`. -/
theorem nameV_spec (X : SX) : ∀ (vs : List V) (nm s : ℕ), bitK (nameV X vs nm) s = true →
    bitK nm s = true ∨ ∃ u ∈ vs, u.path = [] ∧ u.tag = 0 ∧ bits (vlane X.vc u.idx) 16 16 = s
  | [], _, _, h => .inl h
  | v :: vs, nm, s, h => by
    have e : nameV X (v :: vs) nm = nameV X vs (bif Nat.beq (bits (vlane X.vc v.idx) 16 16) 0 ||
        !v.path.isEmpty || !Nat.beq v.tag 0 then nm else setK nm (bits (vlane X.vc v.idx) 16 16)) := by
      simp only [nameV, natSeq_eq]
    rw [e] at h
    rcases nameV_spec X vs _ s h with h | ⟨u, hu, h⟩
    · cases hc : (Nat.beq (bits (vlane X.vc v.idx) 16 16) 0 || !v.path.isEmpty || !Nat.beq v.tag 0)
      · rw [hc, Bool.cond_false, bitK_setK, Bool.or_eq_true, decide_eq_true_eq] at h
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff, Nat.beq_eq] at hc
        rcases h with h | h
        · exact .inl h
        · exact .inr ⟨v, List.mem_cons_self, hc.1.2, hc.2, h⟩
      · rw [hc, Bool.cond_true] at h; exact .inl h
    · exact .inr ⟨u, List.mem_cons_of_mem _ hu, h⟩

theorem Up.trans {L : Local.Layout} {a b c : ℕ} (h1 : Up L a b) (h2 : Up L b c) : Up L a c := by
  induction h2 with
  | refl => exact h1
  | par h0 _ ih => exact .par h0 ih

/-- `NmOk` of a state with the selectors of one whose block is the same or an ancestor. -/
theorem NmOk.lift {st st' : SkSt} (h : NmOk X body st) (hnm : st'.nm = st.nm) (hB : Up X.D.L st.B st'.B) :
    NmOk X body st' := fun s hs ↦ by
  rw [hnm] at hs
  obtain ⟨b, q, s', u, hu, h⟩ := h s hs
  exact ⟨b, q, s', u, hu.trans hB, h⟩

/-- `NmOk` after statement `s` of the state's block names the selectors of `vs`. -/
theorem NmOk.name {st st' : SkSt} {q : ℕ} {s : Stmt} {vs : List V} (h : NmOk X body st) (hB : st'.B = st.B)
    (hq : Local.AtL (bodyCtx (Local.sizeL body)) 0 body q s (X.D.L.blk st.B).ctx) (hn : ∀ u ∈ vs, Names s u)
    (hnm : st'.nm = nameV X vs st.nm) : NmOk X body st' := fun s0 hs ↦ by
  rw [hnm] at hs
  rcases nameV_spec X vs _ _ hs with hs | ⟨u, hu, h1, h2, h3⟩
  · obtain ⟨b, q', s', u, hu, h⟩ := h s0 hs
    exact ⟨b, q', s', u, hB ▸ hu, h⟩
  · exact ⟨st.B, q, s, u, hB ▸ .refl, hq, hn u hu, h1, h2, h3⟩

/-- A leaf's arms' slots: none. -/
theorem slots_nil {s : Stmt} (h : armsOf s = []) (st : SkSt) : Slots X s st := fun k hk ↦ by
  rw [h] at hk; exact absurd hk (Nat.not_lt_zero _)

/-! ## The steps' effects on the block, the block count and the control cursor -/

theorem atomStep_eff {st st' : SkSt} {q : ℕ} {a : Core.Atom} (h : atomStep X st q a = some st') :
    st'.B = st.B ∧ st'.nb = st.nb ∧ st'.ci = st.ci ∧ st'.stk = st.stk := by
  obtain ⟨-, rfl⟩ := atomStep_spec h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem leafCtl_eff {st st' : SkSt} {q : ℕ} {s : Stmt} (hs : LeafCtl s) (h : ctlStep X st q s = some st') :
    st'.B = st.B ∧ st'.nb = st.nb ∧ st'.ci = st.ci + 1 ∧ ∃ vs, (∀ u ∈ vs, Names s u) ∧ st'.nm = nameV X vs st.nm := by
  have h := (ctlStep_spec h).2
  cases s with
  | call f args rets =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := call_spec h
    exact ⟨rfl, rfl, rfl, rets, fun _ h ↦ h, rfl⟩
  | dispatch v fs args rets =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := dispatch_spec h
    exact ⟨rfl, rfl, rfl, rets, fun _ h ↦ h, rfl⟩
  | callIf cv f args =>
    by_cases hk : cKind (gv Local.ctlW X.D.T.ctls st.ci) = ctlTail
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := tail_spec h hk
      exact ⟨rfl, rfl, rfl, [], fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := callIf_spec h hk
      exact ⟨rfl, rfl, rfl, [], fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
  | ret vs =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := ret_spec h
    exact ⟨rfl, rfl, rfl, [], fun _ h ↦ absurd h List.not_mem_nil, rfl⟩
  | atom _ => simp [LeafCtl] at hs
  | ite _ _ _ => simp [LeafCtl] at hs
  | match_ _ _ => simp [LeafCtl] at hs

/-- The chained table data of a branch: a `match`'s from `chainPreS`, none for an `ite`. -/
def ChainData (X : SX) (s : Stmt) (st : SkSt) (ct : List ℕ) (chn : ℕ) : Prop :=
  match s with
  | .match_ x arms => chainPreS X st.nm x (arms.length - 1 + 1) = some (ct, chn)
  | _ => ct = [] ∧ chn = 0

theorem chainOf_of {s : Stmt} {st : SkSt} {ct : List ℕ} {chn b k : ℕ} (hd : ChainData X s st ct chn)
    (h : chainRowOk X b (ct.drop k) chn = true) : ChainOf X s st b k := by
  cases s with
  | match_ x arms => exact ⟨ct, chn, hd, h⟩
  | _ => obtain ⟨rfl, rfl⟩ := hd; show chainRowOk X b [] 0 = true; simpa using h

/-- The pend a branch `s` at `q` (state `st`) opens its arms with. -/
structure Opened (X : SX) (s : Stmt) (st : SkSt) (q : ℕ) (P : Pend) : Prop where
  par : P.par = st.B
  pos : P.q = q
  k : P.k = 0
  left : P.left + 1 = (armsOf s).length
  t : P.t = 0 ↔ ∃ x arms, s = .match_ x arms
  data : ChainData X s st P.ct P.chn
  row : chainRowOk X st.nb P.ct P.chn = true
  blk : blkOk X st.nb st.B (q + 1) P.e q (kindOf s 0) 0 = true
  nm0 : P.nm0 = st.nm
  base : P.base = baseOf X s st
  slot : ∃ a, slotOk X P.base 0 a = true

theorem branch_eff {st A : SkSt} {q : ℕ} {s : Stmt} (h : ctlStep X st q s = some A) (hs : LeafCtl s → False)
    (ha : ∀ a, s ≠ .atom a) :
    A.B = st.nb ∧ A.nb = st.nb + 1 ∧ A.ci = st.ci + 1 ∧ A.nm = st.nm ∧ ∃ P, A.stk = P :: st.stk ∧ Opened X s st q P := by
  have h := (ctlStep_spec h).2
  cases s with
  | ite x z m =>
    obtain ⟨xs, r, c0, hx, -, -, -, -, ho⟩ := ite_spec h
    obtain ⟨e, es, -, hs, h2, h3, rfl⟩ := openArms_spec ho
    refine ⟨rfl, rfl, rfl, rfl, _, rfl, ⟨rfl, rfl, rfl, rfl, ⟨fun h ↦ by simp at h, fun ⟨_, _, h⟩ ↦ by cases h⟩,
      ⟨rfl, rfl⟩, h2, ?_, rfl, rfl, ⟨_, hs⟩⟩⟩
    have : Nat.beq (sTgt xs + 1) 0 = false := rfl
    simpa [this, kindOf] using h3
  | match_ x arms =>
    obtain ⟨-, -, -, hlen, ct, chn, hch, h⟩ := match_spec h
    have hl : arms.length - 1 + 1 = arms.length := by omega
    rcases h with ⟨hc, -, -, -, ho⟩ | ⟨hc, xs, r, c0, hx, -, -, -, -, ho⟩
    · obtain ⟨e, es, -, hs, h2, h3, rfl⟩ := openArms_spec ho
      exact ⟨rfl, rfl, rfl, rfl, _, rfl, ⟨rfl, rfl, rfl, hl, ⟨fun _ ↦ ⟨x, arms, rfl⟩, fun _ ↦ rfl⟩, hch, h2,
        by simpa [kindOf] using h3, rfl, by simp [baseOf, hc], ⟨_, hs⟩⟩⟩
    · obtain ⟨e, es, -, hs, h2, h3, rfl⟩ := openArms_spec ho
      obtain ⟨-, rfl, -⟩ := exitAt_spec hx
      exact ⟨rfl, rfl, rfl, rfl, _, rfl, ⟨rfl, rfl, rfl, hl, ⟨fun _ ↦ ⟨x, arms, rfl⟩, fun _ ↦ rfl⟩, hch, h2,
        by simpa [kindOf] using h3, rfl, by simp [baseOf, hc], ⟨_, hs⟩⟩⟩
  | atom a => exact absurd rfl (ha a)
  | call _ _ _ => exact (hs trivial).elim
  | callIf _ _ _ => exact (hs trivial).elim
  | dispatch _ _ _ _ => exact (hs trivial).elim
  | ret _ => exact (hs trivial).elim

/-- An arm closes: the next arm's block opened, or the branch's block back. -/
theorem closeArm_eff {Z st1 : SkSt} {P : Pend} {ps : List Pend} (h : closeArm X Z P ps = some st1) :
    st1.ci = Z.ci ∧ st1.nm = P.nm0 ∧ ((P.left = 0 ∧ st1.B = P.par ∧ st1.nb = Z.nb ∧ st1.stk = ps) ∨
      (P.left ≠ 0 ∧ st1.B = Z.nb ∧ st1.nb = Z.nb + 1 ∧ ∃ P', st1.stk = P' :: ps ∧ P'.par = P.par ∧ P'.q = P.q ∧
        P'.k = P.k + 1 ∧ P'.t = P.t ∧ P'.left = P.left - 1 ∧ P'.ct = P.ct.tail ∧ P'.chn = P.chn ∧
        P'.nm0 = P.nm0 ∧ P'.base = P.base ∧ (∃ a, slotOk X P.base (P.k + 1) a = true) ∧
        blkOk X Z.nb P.par P.e P'.e P.q (bif Nat.beq P.t 0 then Local.kindArm else Local.kindNonzero) (P.k + 1) = true ∧
        chainRowOk X Z.nb P.ct.tail P.chn = true)) := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := closeArmB_spec (closeArm_spec h)
  rcases h with ⟨hl, _, rfl⟩ | ⟨hl, _, _, rfl⟩ | ⟨hl, e, es, -, hb, rfl⟩
  · exact ⟨rfl, rfl, .inl ⟨hl, rfl, rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, .inl ⟨hl, rfl, rfl, rfl⟩⟩
  · simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨⟨-, hs⟩, h3⟩, h4⟩ := hb
    exact ⟨rfl, rfl, .inr ⟨hl, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, hs⟩, h4, h3⟩⟩

/-! ## The walk's stacks -/

mutual
theorem stkS : ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt} {s : Stmt}, SkS X c p st s st' → st'.stk = st.stk
  | _, _, _, _, _, .atom h => (atomStep_eff h).2.2.2
  | _, _, _, _, _, .ctl hs h => (leafCtl_shape hs h).1
  | _, _, _, _, _, .ite h ha => by
    obtain ⟨-, -, -, -, P, hP, hO⟩ := branch_eff h (by simp [LeafCtl]) (fun _ h ↦ Stmt.noConfusion h)
    have hl := hO.left
    exact stkA ha (fun h ↦ nomatch h) fun b bs hb ↦ ⟨P, hP, by
      simp only [armsOf, List.length_cons, List.length_nil] at hl; cases hb; simp; omega⟩
  | _, _, _, _, _, .match_ h ha => by
    obtain ⟨-, -, -, -, P, hP, hO⟩ := branch_eff h (by simp [LeafCtl]) (fun _ h ↦ Stmt.noConfusion h)
    have hl := hO.left
    exact stkA ha (fun h ↦ by subst h; simp [armsOf] at hl) fun b bs hb ↦ ⟨P, hP, by
      subst hb; simp only [armsOf, List.length_cons] at hl; omega⟩

theorem stkL : ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt} {ss : List Stmt}, SkL X c p st ss st' → st'.stk = st.stk
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .cons h1 h2 => (stkL h2).trans (stkS h1)

theorem stkA : ∀ {t a : ℕ} {st st' : SkSt} {bs : List (List Stmt)} {ps : List Pend}, SkA X t a st bs st' →
    (bs = [] → st.stk = ps) → (∀ b bs', bs = b :: bs' → ∃ P, st.stk = P :: ps ∧ P.left = bs'.length) → st'.stk = ps
  | _, _, _, _, _, _, .nil, h0, _ => h0 rfl
  | _, _, _, _, _, ps, .cons (bs := bs) hL hZ _ hN hrest, _, h1 => by
    obtain ⟨P, hP, hl⟩ := h1 _ _ rfl
    rw [stkL hL, hP] at hZ
    cases hZ
    rcases (closeArm_eff hN).2.2 with ⟨hl0, -, -, hs⟩ | ⟨hl0, -, -, P', hs, -, -, -, -, hl', -⟩
    · exact stkA hrest (fun _ ↦ hs) fun b bs' hb ↦ by subst hb; simp at hl; omega
    · exact stkA hrest (fun hb ↦ by subst hb; simp at hl; omega) fun b bs' hb ↦ ⟨P', hs, by subst hb; simp at hl; omega⟩
end

/-! ## Gluing walks -/

theorem WPost.congr_end {P Q : ℕ → Stmt → Local.Ctx → Prop} {st st1 st' : SkSt} (h : WPost X body P Q st st1)
    (hnb : st1.nb = st'.nb) (hci : st1.ci = st'.ci) : WPost X body P Q st st' where
  nb := hnb ▸ h.nb
  ci := hci ▸ h.ci
  pos q s c hq := hnb ▸ h.pos q s c hq
  ctl i h1 h2 := hnb ▸ h.ctl i h1 (hci ▸ h2)
  blk b h1 h2 := h.blk b h1 (hnb ▸ h2)

/-- A walk, a step opening blocks `[Z.nb, st1.nb)`, a walk. -/
theorem WPost.glue {P P1 P2 Q Q1 Q2 : ℕ → Stmt → Local.Ctx → Prop} {st Z st1 st' : SkSt} (h1 : WPost X body P1 Q1 st Z)
    (hnb : Z.nb ≤ st1.nb) (hci : st1.ci = Z.ci) (hb : ∀ b, Z.nb ≤ b → b < st1.nb → ArmOf X body Q b)
    (h2 : WPost X body P2 Q2 st1 st') (hP : ∀ q s c, P q s c → P1 q s c ∨ P2 q s c) (hP1 : ∀ q s c, P1 q s c → P q s c)
    (hP2 : ∀ q s c, P2 q s c → P q s c) (hQ1 : ∀ q s c, Q1 q s c → Q q s c) (hQ2 : ∀ q s c, Q2 q s c → Q q s c) :
    WPost X body P Q st st' where
  nb := h1.nb.trans (hnb.trans h2.nb)
  ci := h1.ci.trans (hci ▸ h2.ci)
  pos q s c hq := by
    rcases hP q s c hq with h | h
    · obtain ⟨st0, h3, h4⟩ := h1.pos q s c h; exact ⟨st0, by have := h2.nb; omega, h4⟩
    · exact h2.pos q s c h
  ctl i hi1 hi2 := by
    by_cases hi : i < Z.ci
    · obtain ⟨q, s, c, st0, h3, h4, h5⟩ := h1.ctl i hi1 hi
      exact ⟨q, s, c, st0, hP1 q s c h3, by have := h2.nb; omega, h5⟩
    · obtain ⟨q, s, c, st0, h3, h4⟩ := h2.ctl i (by omega) hi2
      exact ⟨q, s, c, st0, hP2 q s c h3, h4⟩
  blk b hb1 hb2 := by
    by_cases hz : b < Z.nb
    · exact (h1.blk b hb1 hz).mono hQ1
    · by_cases hs : b < st1.nb
      · exact hb b (by omega) hs
      · exact (h2.blk b (by omega) hb2).mono hQ2

theorem armAt_succ (t : ℕ) (all : List (List Stmt)) (k : ℕ) :
    armAt t all (k + 1) = armAt t all k + Local.sizeL (all.getD k []) := by
  unfold armAt
  induction all generalizing t k with
  | nil => simp [Local.sizeA, Local.sizeL]
  | cons b bs ih =>
    cases k with
    | zero => simp [Local.sizeA]
    | succ k =>
      have := ih (t + Local.sizeL b) k
      simp only [List.take_succ_cons, Local.sizeA, List.getD_cons_succ] at this ⊢
      omega

theorem drop_cons_getD {α : Type} {l : List α} {k : ℕ} {b : α} {bs : List α} (h : l.drop k = b :: bs) (d : α) :
    l.getD k d = b ∧ l.drop (k + 1) = bs ∧ k < l.length := by
  have hk : k < l.length := by
    by_contra hk; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  refine ⟨?_, by rw [← List.drop_drop, h]; rfl, hk⟩
  have h2 : (l.drop k)[0]? = some b := by rw [h]; rfl
  rw [List.getElem?_drop, Nat.add_zero] at h2
  rw [List.getD_eq_getElem?_getD, h2]; rfl

/-- The positions of a statement at `p`: itself, and those of its blocks. -/
def PosS (c : Local.Ctx) (p : ℕ) (s : Stmt) (q : ℕ) (s' : Stmt) (c' : Local.Ctx) : Prop :=
  (q = p ∧ s' = s ∧ c' = c) ∨ Local.AtS p s q s' c'

/-- A branch's positions inside: its arms'. -/
theorem atS_iff_atA {p q : ℕ} {s s' : Stmt} {c' : Local.Ctx} (hs : (∃ x z m, s = .ite x z m) ∨ ∃ x arms, s = .match_ x arms) :
    Local.AtS p s q s' c' ↔ Local.AtA p (p + 1) (armsOf s) q s' c' := by
  rcases hs with ⟨x, z, m, rfl⟩ | ⟨x, arms, rfl⟩
  · constructor
    · intro h
      cases h with
      | zero h => exact .here h
      | nonzero h => exact .next (.here h)
    · intro h
      cases h with
      | here h => exact .zero h
      | next h =>
        cases h with
        | here h => exact .nonzero (by simpa [Nat.add_assoc] using h)
        | next h => cases h
  · constructor
    · intro h; cases h with | arm h => exact h
    · intro h; exact .arm h

/-- The branch of an arms' walk: `sb` at `t` of context `cb`, at state `st0`, its chained data. -/
structure Branch (X : SX) (body : List Stmt) (sb : Stmt) (t : ℕ) (cb : Local.Ctx) (st0 : SkSt) (ct0 : List ℕ)
    (chn0 : ℕ) : Prop where
  st : StAt X body t sb cb st0
  ctx : (X.D.L.blk st0.B).ctx = cb
  data : ChainData X sb st0 ct0 chn0
  kind : (∃ x z m, sb = .ite x z m) ∨ ∃ x arms, sb = .match_ x arms

/-- The state at arm `k`'s start: the branch's pend on top, its block the arm's, its selectors
named, the arm's slot. -/
def ArmPre (X : SX) (body : List Stmt) (sb : Stmt) (t : ℕ) (st0 : SkSt) (ct0 : List ℕ) (chn0 k : ℕ) (ps : List Pend)
    (st : SkSt) : Prop :=
  ∃ P, st.stk = P :: ps ∧ P.par = st0.B ∧ P.q = t ∧ P.k = k ∧ P.left + 1 = ((armsOf sb).drop k).length ∧
    (P.t = 0 ↔ ∃ x arms, sb = .match_ x arms) ∧ P.ct = ct0.drop k ∧ P.chn = chn0 ∧ st.B < st.nb ∧
    (X.D.L.blk st.B).ctx = ⟨armAt t (armsOf sb) k + Local.sizeL ((armsOf sb).getD k []), t, armAt t (armsOf sb) k⟩ ∧
    P.nm0 = st0.nm ∧ P.base = baseOf X sb st0 ∧ (∃ a, slotOk X P.base k a = true) ∧ NmOk X body st

/-- The branch's position, or `P`'s. -/
def BrPos (sb : Stmt) (t : ℕ) (cb : Local.Ctx) (P : ℕ → Stmt → Local.Ctx → Prop) (q : ℕ) (s : Stmt)
    (c : Local.Ctx) : Prop :=
  (q = t ∧ s = sb ∧ c = cb) ∨ P q s c

theorem kindOf_succ_ite {x : V} {z m : List Stmt} (k : ℕ) : kindOf (.ite x z m) (k + 1) = Local.kindNonzero := rfl

/-- The block a closing arm opens, the next arm of the branch. -/
theorem armOf_next {sb : Stmt} {t : ℕ} {cb : Local.Ctx} {st0 Z : SkSt} {ct0 : List ℕ} {chn0 k : ℕ} {P P' : Pend}
    {Q : ℕ → Stmt → Local.Ctx → Prop} (hb : Branch X body sb t cb st0 ct0 chn0) (hQ : Q t sb cb) (h0 : st0.B < Z.nb)
    (hpar : P.par = st0.B) (hq : P.q = t) (hk : P.k = k) (ht : P.t = 0 ↔ ∃ x arms, sb = .match_ x arms)
    (hct : P.ct = ct0.drop k) (hchn : P.chn = chn0) (hlen : k + 1 < (armsOf sb).length)
    (hPe : P.e = armAt t (armsOf sb) (k + 1))
    (hP'e : P'.e = armAt t (armsOf sb) (k + 1) + Local.sizeL ((armsOf sb).getD (k + 1) []))
    (hblk : blkOk X Z.nb P.par P.e P'.e P.q (bif Nat.beq P.t 0 then Local.kindArm else Local.kindNonzero) (P.k + 1) = true)
    (hrow : chainRowOk X Z.nb P.ct.tail P.chn = true) : ArmOf X body Q Z.nb := by
  obtain ⟨h1, h2, h3, h4⟩ := blkOk_spec hblk
  rw [hpar] at h1
  have hbr : (X.D.L.blk Z.nb).br = t := by
    have := congrArg Local.Ctx.t h2; simpa [Local.Block.ctx, hq] using this
  rw [hk] at h4
  refine ⟨by omega, sb, st0, by rw [hbr, hb.ctx]; exact hQ, h1.symm, by rw [hbr, hb.ctx]; exact hb.st,
    by rw [h4]; exact hlen, ?_, ?_, ?_⟩
  · rw [h3, h4]
    rcases hb.kind with ⟨x, z, m, rfl⟩ | ⟨x, arms, rfl⟩
    · have : Nat.beq P.t 0 = false := Bool.eq_false_iff.mpr fun e ↦ by
        obtain ⟨_, _, h⟩ := ht.mp (Nat.eq_of_beq_eq_true e); cases h
      rw [this]; rfl
    · have : Nat.beq P.t 0 = true := Nat.beq_eq_true_eq _ _ ▸ ht.mpr ⟨x, arms, rfl⟩
      rw [this]; rfl
  · rw [h2, hbr, h4, hP'e, hPe, hq]
  · rw [h4]
    refine chainOf_of hb.data ?_
    rw [hct, hchn, List.tail_drop] at hrow
    exact hrow

/-- The first arm a walk of arms closes ends where it does. -/
theorem skA_head_e {t a : ℕ} {st st' : SkSt} {b : List Stmt} {bs : List (List Stmt)} (h : SkA X t a st (b :: bs) st')
    {P : Pend} {ps : List Pend} (hs : st.stk = P :: ps) : P.e = a + Local.sizeL b := by
  cases h with
  | cons hL hZ hPe _ _ => rw [stkL hL, hs] at hZ; cases hZ; exact hPe

theorem armsOf_leaf {s : Stmt} (h : LeafCtl s) : armsOf s = [] := by
  cases s <;> first | rfl | simp [LeafCtl] at h

/-- **A branch's walk**, from its arms' (`hwA`). -/
theorem branch_case {c : Local.Ctx} {p : ℕ} {st A st' : SkSt} {s : Stmt} (h : ctlStep X st p s = some A)
    (hk : (∃ x z m, s = .ite x z m) ∨ ∃ x arms, s = .match_ x arms) (hB : st.B < st.nb)
    (hc : (X.D.L.blk st.B).ctx = c) (hN : NmOk X body st)
    (hPe : ∀ P ps, A.stk = P :: ps → P.e = p + 1 + Local.sizeL ((armsOf s).getD 0 []))
    (hwA : ∀ {ct0 : List ℕ} {chn0 : ℕ}, Branch X body s p c st ct0 chn0 → st.B < A.nb →
      ArmPre X body s p st ct0 chn0 0 st.stk A → st'.B = st.B ∧ st'.stk = st.stk ∧ st'.nm = st.nm ∧
        (∀ k', 0 ≤ k' → k' < (armsOf s).length → ∃ a, slotOk X (baseOf X s st) k' a = true) ∧
        WPost X body (Local.AtA p (p + 1) (armsOf s)) (BrPos s p c (Local.AtA p (p + 1) (armsOf s))) A st') :
    st'.B = st.B ∧ NmOk X body st' ∧ WPost X body (PosS c p s) (PosS c p s) st st' := by
  have hna : ∀ a, s ≠ .atom a := fun a e ↦ by rcases hk with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ <;> rw [e] at h <;> cases h
  have hnl : LeafCtl s → False := fun hl ↦ by rcases hk with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [LeafCtl] at hl
  obtain ⟨hAB, hAnb, hAci, hAnm, P, hP, hO⟩ := branch_eff h hnl hna
  have hst : StAt X body p s c st := ⟨hc, hN, .inr ⟨hna, A, h⟩⟩
  have hbr : Branch X body s p c st P.ct P.chn := ⟨hst, hc, hO.data, hk⟩
  obtain ⟨b1, b2, b3, b4⟩ := blkOk_spec hO.blk
  have hctx : (X.D.L.blk st.nb).ctx =
      ⟨armAt p (armsOf s) 0 + Local.sizeL ((armsOf s).getD 0 []), p, armAt p (armsOf s) 0⟩ := by
    rw [b2, hPe P _ hP]; simp [armAt, Local.sizeA]
  have hNA : NmOk X body A := hN.lift hAnm (by rw [hAB]; exact .par (by omega) (by rw [b1]; exact .refl))
  have hpre : ArmPre X body s p st P.ct P.chn 0 st.stk A :=
    ⟨P, hP, hO.par, hO.pos, hO.k, by rw [List.drop_zero]; exact hO.left, hO.t, by rw [List.drop_zero], rfl,
      by rw [hAB, hAnb]; omega, by rw [hAB]; exact hctx, hO.nm0, hO.base, hO.slot, hNA⟩
  obtain ⟨h1, -, hnm, hsl, hW⟩ := hwA hbr (by rw [hAnb]; omega) hpre
  have hsl' : Slots X s st := fun k hk ↦ hsl k (Nat.zero_le _) hk
  have hiff := fun q s' c' ↦ atS_iff_atA (p := p) (q := q) (s' := s') (c' := c') hk
  refine ⟨h1, hN.lift hnm (by rw [h1]; exact .refl), ⟨by have := hW.nb; omega, by have := hW.ci; omega,
    fun q s' c' hq ↦ ?_, fun i hi1 hi2 ↦ ?_, fun b hb1 hb2 ↦ ?_⟩⟩
  · rcases hq with ⟨rfl, rfl, rfl⟩ | hq
    · exact ⟨st, by have := hW.nb; omega, hst, hsl'⟩
    · exact hW.pos q s' c' ((hiff q s' c').mp hq)
  · by_cases hi : i = st.ci
    · exact ⟨p, s, c, st, .inl ⟨rfl, rfl, rfl⟩, by have := hW.nb; omega, hst, hsl', hna, hi.symm⟩
    · obtain ⟨q, s', c', st0, hq, h2⟩ := hW.ctl i (by omega) hi2
      exact ⟨q, s', c', st0, .inr ((hiff q s' c').mpr hq), h2⟩
  · by_cases hb : b = st.nb
    · subst hb
      have hbr' : (X.D.L.blk st.nb).br = p := by have := congrArg Local.Ctx.t b2; simpa [Local.Block.ctx] using this
      refine ⟨by rw [b1]; exact hB, s, st, by rw [hbr', hc]; exact .inl ⟨rfl, rfl, rfl⟩, b1.symm,
        by rw [hbr', hc]; exact hst, ?_, by rw [b3, b4], by rw [hbr', b4]; exact hctx, ?_⟩
      · rw [b4]
        have := hO.left; omega
      · rw [b4]; exact chainOf_of hO.data (by rw [List.drop_zero]; exact hO.row)
    · exact (hW.blk b (by rw [hAnb]; omega) hb2).mono fun q s' c' hq ↦ by
        rcases hq with h | h
        · exact .inl h
        · exact .inr ((hiff q s' c').mpr h)

/-- The positions of `ss` at `p` in context `c` are `body`'s. -/
def InBody (body : List Stmt) (P : ℕ → Stmt → Local.Ctx → Prop) : Prop :=
  ∀ q s c, P q s c → Local.AtL (bodyCtx (Local.sizeL body)) 0 body q s c

/-- What the walk of a block shows (`walkL`). -/
def WalkLc (X : SX) (body ss : List Stmt) : Prop :=
  ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt}, SkL X c p st ss st' → st.B < st.nb → (X.D.L.blk st.B).ctx = c →
    NmOk X body st → InBody body (Local.AtL c p ss) →
    st'.B = st.B ∧ NmOk X body st' ∧ WPost X body (Local.AtL c p ss) (Local.AtL c p ss) st st'

/-- What the walk of a statement shows (`walkS`). -/
def WalkSc (X : SX) (body : List Stmt) (s : Stmt) : Prop :=
  ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt}, SkS X c p st s st' → st.B < st.nb → (X.D.L.blk st.B).ctx = c →
    NmOk X body st → InBody body (PosS c p s) →
    st'.B = st.B ∧ NmOk X body st' ∧ WPost X body (PosS c p s) (PosS c p s) st st'

/-- What the walk of a branch's arms from arm `k` shows (`walkA`). -/
def WalkAc (X : SX) (body : List Stmt) (bs : List (List Stmt)) : Prop :=
  ∀ {t a : ℕ} {st st' : SkSt}, SkA X t a st bs st' →
    ∀ {sb : Stmt} {cb : Local.Ctx} {st0 : SkSt} {ct0 : List ℕ} {chn0 k : ℕ} {ps : List Pend},
    Branch X body sb t cb st0 ct0 chn0 → st0.B < st.nb → bs = (armsOf sb).drop k → a = armAt t (armsOf sb) k →
    InBody body (Local.AtA t a bs) → (bs ≠ [] → ArmPre X body sb t st0 ct0 chn0 k ps st) →
    (bs = [] → st.stk = ps ∧ st.B = st0.B ∧ st.nm = st0.nm) →
    st'.B = st0.B ∧ st'.stk = ps ∧ st'.nm = st0.nm ∧
      (∀ k', k ≤ k' → k' < (armsOf sb).length → ∃ a, slotOk X (baseOf X sb st0) k' a = true) ∧
      WPost X body (Local.AtA t a bs) (BrPos sb t cb (Local.AtA t a bs)) st st'

theorem walkA_nil : WalkAc X body [] := by
  intro t a st st' h sb cb st0 ct0 chn0 k ps hb h0 hbs ha _ _ hnil
  cases h
  obtain ⟨h1, h2, h3⟩ := hnil rfl
  refine ⟨h2, h1, h3, fun k' hk hk' ↦ ?_, .refl st fun q s c h ↦ nomatch h⟩
  have := List.drop_eq_nil_iff.mp hbs.symm; omega

theorem walkA_cons {b : List Stmt} {bs' : List (List Stmt)} (hwL : WalkLc X body b) (hwA : WalkAc X body bs') :
    WalkAc X body (b :: bs') := by
  intro t a st st' h sb cb st0 ct0 chn0 k ps hb h0 hbs ha hG hcons _
  cases h with
  | cons hL hZ hPe hN hrest =>
  rename_i Z st1 P1 ps1
  obtain ⟨P, hP, hpar, hq, hk, hleft, ht, hct, hchn, hBnb, hctx, hnm0, hbase, hslot, hNst⟩ := hcons (by simp)
  obtain ⟨hgd, hdrop, hklt⟩ := drop_cons_getD hbs.symm []
  rw [hgd, ← ha] at hctx
  obtain ⟨hZB, -, hW1⟩ := hwL hL hBnb hctx hNst fun q s c h ↦ hG q s c (.here h)
  rw [stkL hL, hP] at hZ
  obtain ⟨hPP, hps⟩ := List.cons.inj hZ
  subst hPP hps
  obtain ⟨hci, h1nm, hcl⟩ := closeArm_eff hN
  rw [← hbs] at hleft
  have hslk : ∃ a', slotOk X (baseOf X sb st0) k a' = true := by rw [← hbase]; exact hslot
  rcases hcl with ⟨hl0, h1B, h1nb, h1s⟩ | ⟨hl0, h1B, h1nb, P', h1s, h'par, h'q, h'k, h't, h'left, h'ct, h'chn,
    h'nm0, h'base, h'slot, hblk, hrow⟩
  · -- the last arm
    have hbs' : bs' = [] := List.eq_nil_of_length_eq_zero (by simp at hleft; omega)
    subst hbs'
    cases hrest
    refine ⟨by rw [h1B, hpar], h1s, by rw [h1nm, hnm0], fun k' hk1 hk2 ↦ ?_,
      hW1.glue (le_of_eq h1nb.symm) hci (fun b h1 h2 ↦ by omega)
        (.refl (P := fun _ _ _ ↦ False) (Q := fun _ _ _ ↦ False) _ fun _ _ _ h ↦ h) ?_ ?_ ?_ ?_ ?_⟩
    · obtain rfl : k' = k := by have := List.drop_eq_nil_iff.mp hdrop; omega
      exact hslk
    · intro q s c hq
      cases hq with
      | here h => exact .inl h
      | next h => cases h
    · intro q s c hq; exact .here hq
    · intro q s c hq; exact hq.elim
    · intro q s c hq; exact .inr (.here hq)
    · intro q s c hq; exact hq.elim
  · -- the next arm
    obtain ⟨b', bs'', rfl⟩ : ∃ b' bs'', bs' = b' :: bs'' := by
      cases bs' with
      | nil => simp at hleft; omega
      | cons b' bs'' => exact ⟨b', bs'', rfl⟩
    obtain ⟨hgd', hdrop', hklt'⟩ := drop_cons_getD hdrop []
    have hPe1 : P.e = armAt t (armsOf sb) (k + 1) := by rw [hPe, armAt_succ, hgd, ha]
    have hP'e : P'.e = armAt t (armsOf sb) (k + 1) + Local.sizeL ((armsOf sb).getD (k + 1) []) := by
      rw [skA_head_e hrest h1s, hgd', ← hPe1, hPe]
    have hZnb : st.nb ≤ Z.nb := hW1.nb
    have harm : ArmOf X body (BrPos sb t cb (Local.AtA t a (b :: b' :: bs''))) Z.nb :=
      armOf_next hb (.inl ⟨rfl, rfl, rfl⟩) (by omega) hpar hq hk ht hct hchn hklt' hPe1 hP'e hblk hrow
    have ha' : a + Local.sizeL b = armAt t (armsOf sb) (k + 1) := by rw [armAt_succ, hgd, ha]
    have hN1 : NmOk X body st1 := hb.st.2.1.lift (by rw [h1nm, hnm0])
      (by rw [h1B]; exact .par (by omega) (by rw [(blkOk_spec hblk).1, hpar]; exact .refl))
    obtain ⟨hB2, hs2, hnm2, hsl2, hW2⟩ := hwA hrest hb (by rw [h1nb]; omega) hdrop.symm ha'
      (fun q s c h ↦ hG q s c (.next h))
      (fun _ ↦ ⟨P', h1s, by rw [h'par, hpar], by rw [h'q, hq], by rw [h'k, hk],
        by rw [h'left, hdrop]; simp at hleft ⊢; omega, by rw [h't]; exact ht,
        by rw [h'ct, hct, List.tail_drop], by rw [h'chn, hchn], by rw [h1B, h1nb]; omega,
        by rw [h1B]; obtain ⟨-, b2, -, -⟩ := blkOk_spec hblk; rw [b2, hP'e, hPe1, hq],
        by rw [h'nm0, hnm0], by rw [h'base, hbase], by rw [h'base, ← hk]; exact h'slot, hN1⟩) (fun h ↦ nomatch h)
    refine ⟨hB2, hs2, hnm2, fun k' hk1 hk2 ↦ ?_, hW1.glue (by rw [h1nb]; omega) hci (fun b' h1 h2 ↦ ?_) hW2 ?_ ?_ ?_ ?_ ?_⟩
    · rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt
      · exact hslk
      · exact hsl2 k' hlt hk2
    · obtain rfl : b' = Z.nb := by rw [h1nb] at h2; omega
      exact harm
    · intro q s c hq
      cases hq with
      | here h => exact .inl h
      | next h => exact .inr h
    · intro q s c hq; exact .here hq
    · intro q s c hq; exact .next hq
    · intro q s c hq; exact .inr (.here hq)
    · intro q s c hq
      rcases hq with h | h
      · exact .inl h
      · exact .inr (.next h)

theorem walkL_nil : WalkLc X body [] := by
  intro c p st st' h hB hc hN _
  cases h
  exact ⟨rfl, hN, .refl st fun q s c' h ↦ nomatch h⟩

theorem walkL_cons {s : Stmt} {ss : List Stmt} (hwS : WalkSc X body s) (hwL : WalkLc X body ss) :
    WalkLc X body (s :: ss) := by
  intro c p st st' h hB hc hN hG
  cases h with
  | cons h1 h2 =>
  rename_i st1
  obtain ⟨e1, hN1, hW1⟩ := hwS h1 hB hc hN fun q s' c' hq ↦ hG q s' c' (by
    rcases hq with ⟨rfl, rfl, rfl⟩ | hq
    · exact .head _ _ _ _
    · exact .inside hq)
  obtain ⟨e2, hN2, hW2⟩ := hwL h2 (by rw [e1]; have := hW1.nb; omega) (by rw [e1]; exact hc) hN1
    fun q s' c' hq ↦ hG q s' c' (.tail hq)
  refine ⟨e2.trans e1, hN2, hW1.glue le_rfl rfl (fun b h1 h2 ↦ by omega) hW2 ?_ ?_ ?_ ?_ ?_⟩
  · intro q s' c' hq
    cases hq with
    | head => exact .inl (.inl ⟨rfl, rfl, rfl⟩)
    | inside h => exact .inl (.inr h)
    | tail h => exact .inr h
  · intro q s' c' hq
    rcases hq with ⟨rfl, rfl, rfl⟩ | hq
    · exact .head _ _ _ _
    · exact .inside hq
  · intro q s' c' hq; exact .tail hq
  · intro q s' c' hq
    rcases hq with ⟨rfl, rfl, rfl⟩ | hq
    · exact .head _ _ _ _
    · exact .inside hq
  · intro q s' c' hq; exact .tail hq

theorem walkS_leaf {s : Stmt} (hs : (∀ a, s ≠ .atom a) → LeafCtl s) : WalkSc X body s := by
  intro c p st st' h hB hc hN hG
  have hq : Local.AtL (bodyCtx (Local.sizeL body)) 0 body p s (X.D.L.blk st.B).ctx := by
    rw [hc]; exact hG p s c (.inl ⟨rfl, rfl, rfl⟩)
  cases h with
  | atom h =>
    rename_i a
    obtain ⟨e1, e2, e3, -⟩ := atomStep_eff h
    have hN' : NmOk X body st' := by
      obtain ⟨-, he⟩ := atomStep_spec h
      cases hh : Nat.beq (bits (atomRow X.D p) 180 1) 0
      · rw [hh, Bool.cond_false] at he
        exact hN.name (by rw [he]) hq (fun _ h ↦ h) (by rw [he])
      · rw [hh, Bool.cond_true] at he
        exact hN.lift (by rw [he]) (by rw [he]; exact .refl)
    refine ⟨e1, hN', ⟨e2.ge, e3.ge, fun q s' c' hq' ↦ ?_, fun i h1 h2 ↦ by omega, fun b h1 h2 ↦ by omega⟩⟩
    rcases hq' with ⟨rfl, rfl, rfl⟩ | hq'
    · exact ⟨st, by omega, ⟨hc, hN, .inl ⟨a, rfl, st', h⟩⟩, slots_nil rfl st⟩
    · cases hq'
  | ctl hl h =>
    obtain ⟨e1, e2, e3, vs, hvs, hnm⟩ := leafCtl_eff hl h
    have hna : ∀ a, s ≠ .atom a := fun a h' ↦ by subst h'; simp [LeafCtl] at hl
    have hsl := slots_nil (X := X) (armsOf_leaf hl) st
    refine ⟨e1, hN.name e1 hq hvs hnm, ⟨e2.ge, by omega, fun q s' c' hq' ↦ ?_, fun i h1 h2 ↦ ⟨p, s, c, st,
      .inl ⟨rfl, rfl, rfl⟩, by omega, ⟨hc, hN, .inr ⟨hna, st', h⟩⟩, hsl, hna, by omega⟩, fun b h1 h2 ↦ by omega⟩⟩
    rcases hq' with ⟨rfl, rfl, rfl⟩ | hq'
    · exact ⟨st, by omega, ⟨hc, hN, .inr ⟨hna, st', h⟩⟩, hsl⟩
    · cases hq' <;> simp [LeafCtl] at hl
  | ite h ha => exact absurd (hs fun _ h ↦ Stmt.noConfusion h) (by simp [LeafCtl])
  | match_ h ha => exact absurd (hs fun _ h ↦ Stmt.noConfusion h) (by simp [LeafCtl])

mutual
theorem walkS : ∀ (s : Stmt), WalkSc X body s
  | .ite x z m => by
    have hz : WalkLc X body z := walkL z
    have hm : WalkLc X body m := walkL m
    intro h hB hc hN hG
    cases h with
    | ite h ha =>
      exact branch_case h (.inl ⟨x, z, m, rfl⟩) hB hc hN (fun P ps hs ↦ by rw [skA_head_e ha hs]; rfl)
        fun hbr h0 hpre ↦ walkA_cons hz (walkA_cons hm walkA_nil) ha hbr h0 (by rw [List.drop_zero]; rfl)
          (by simp [armAt, Local.sizeA])
          (fun q s c' hq ↦ hG q s c' (.inr ((atS_iff_atA (.inl ⟨x, z, m, rfl⟩)).mpr hq))) (fun _ ↦ hpre)
          (fun h ↦ nomatch h)
    | ctl hl _ => simp [LeafCtl] at hl
  | .match_ x arms => by
    have ha' : WalkAc X body arms := walkA arms
    intro h hB hc hN hG
    cases h with
    | match_ h ha =>
      have hne : arms ≠ [] := by
        intro e; subst e
        obtain ⟨-, -, -, -, P, -, hO⟩ := branch_eff h (by simp [LeafCtl]) (fun _ h ↦ Stmt.noConfusion h)
        have := hO.left; simp [armsOf] at this
      exact branch_case h (.inr ⟨x, arms, rfl⟩) hB hc hN (fun P ps hs ↦ by
          obtain ⟨b0, bs0, rfl⟩ : ∃ b0 bs0, arms = b0 :: bs0 := by
            cases arms with
            | nil => exact absurd rfl hne
            | cons b0 bs0 => exact ⟨b0, bs0, rfl⟩
          rw [skA_head_e ha hs]; rfl)
        fun hbr h0 hpre ↦ ha' ha hbr h0 (by rw [List.drop_zero]; rfl) (by simp [armAt, Local.sizeA])
          (fun q s c' hq ↦ hG q s c' (.inr ((atS_iff_atA (.inr ⟨x, arms, rfl⟩)).mpr hq))) (fun _ ↦ hpre)
          (fun h ↦ absurd h hne)
    | ctl hl _ => simp [LeafCtl] at hl
  | .atom a => walkS_leaf fun h ↦ absurd rfl (h a)
  | .call f args rets => walkS_leaf fun _ ↦ by simp [LeafCtl]
  | .callIf cv f args => walkS_leaf fun _ ↦ by simp [LeafCtl]
  | .dispatch v fs args rets => walkS_leaf fun _ ↦ by simp [LeafCtl]
  | .ret vs => walkS_leaf fun _ ↦ by simp [LeafCtl]
termination_by structural s => s

theorem walkL : ∀ (ss : List Stmt), WalkLc X body ss
  | [] => walkL_nil
  | s :: ss => walkL_cons (walkS s) (walkL ss)
termination_by structural ss => ss

theorem walkA : ∀ (bs : List (List Stmt)), WalkAc X body bs
  | [] => walkA_nil
  | b :: bs => walkA_cons (walkL b) (walkA bs)
termination_by structural bs => bs
end

end
end LeanVM.Guest.BytecodeLevel.CompletenessCerts
