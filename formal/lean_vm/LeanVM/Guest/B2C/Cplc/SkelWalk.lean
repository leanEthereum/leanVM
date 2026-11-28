/-
  LeanVM.Guest.B2C.Cplc.SkelWalk

  The run along the completeness skeleton's whole walk: a block the skeleton walks runs from the
  walk's state at its start to its state at its end, and a function's body runs to its return.
-/

module

public import LeanVM.Guest.B2C.Cplc.ForceTab
public import LeanVM.Guest.B2C.Cplc.WalkedBody
public import LeanVM.Guest.B2C.Cplc.SkelArms

/-!
# The run along the walk

The walk's segment index only grows (`siS`, `siL`, `siA`), so a state before the walk's last reads a
segment of the function. `atom_run`, `leaf_run`: an atom, or a control statement without blocks
other than the return and a loop's tail call, moves the run from the walk's state before it to the
state after.

`runS`, `runL`, `runA`, by induction on the statement tree: on a path that falls through a block
without a return (a loop's tail call excluded by its position), the run goes from the walk's state
at the block's start (`AtSt`) to its state at the end, the separately counted arms the path passes
added (`costW`). A branch's arms are all walked, only the one the path takes run: its start found
by the branch's jump (its slot or target), its close (`closePicked`) to the join or into the chained
table every arm closes to.
-/

namespace LeanVM.Guest.B2C.Cplc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Memory
open LeanVM.Guest.Check

@[expose] public section

/-! ## The segment index grows -/

section Si

variable {X : SX} {st st' : SkSt} {q : ℕ}

theorem leafCtl_si {s : Stmt} (hs : LeafCtl s) (h : ctlStep X st q s = some st') : st.si ≤ st'.si := by
  have h := (ctlStep_spec h).2
  cases s with
  | call f args rets =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := call_spec h; exact Nat.le_succ _
  | dispatch v fs args rets =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := dispatch_spec h
    exact Nat.le_succ _
  | callIf cv f args =>
    by_cases hk : cKind (gv Local.ctlW X.D.T.ctls st.ci) = ctlTail
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := tail_spec h hk; exact Nat.le_succ _
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := callIf_spec h hk
      exact Nat.le_add_right _ _
  | ret vs => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := ret_spec h; exact le_rfl
  | atom _ => simp [LeafCtl] at hs
  | ite _ _ _ => simp [LeafCtl] at hs
  | match_ _ _ => simp [LeafCtl] at hs

theorem ite_si {x : V} {z m : List Stmt} (h : ctlStep X st q (.ite x z m) = some st') : st.si ≤ st'.si := by
  obtain ⟨_, _, _, _, _, _, _, _, ho⟩ := ite_spec (ctlStep_spec h).2
  obtain ⟨_, _, _, _, _, _, rfl⟩ := openArms_spec ho
  exact Nat.le_succ _

theorem match_si {x : V} {arms : List (List Stmt)} (h : ctlStep X st q (.match_ x arms) = some st') :
    st.si ≤ st'.si := by
  obtain ⟨-, -, -, -, _, _, -, hc⟩ := match_spec (ctlStep_spec h).2
  rcases hc with ⟨-, -, -, -, ho⟩ | ⟨-, _, _, _, -, -, -, -, -, ho⟩
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := openArms_spec ho; exact le_rfl
  · obtain ⟨_, _, _, _, _, _, rfl⟩ := openArms_spec ho; exact Nat.le_succ _

theorem closeArm_si {P : Pend} {ps : List Pend} (h : closeArm X st P ps = some st') : st.si ≤ st'.si := by
  obtain ⟨_, _, _, _, _, _, _, h⟩ := closeArmB_spec (closeArm_spec h)
  rcases h with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, _, _, -, -, rfl⟩ <;>
    cases Nat.beq (sBlk (segR X.D st.si)) st.B <;> simp

mutual
theorem siS : ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt} {s : Stmt}, SkS X c p st s st' → st.si ≤ st'.si
  | _, _, _, _, _, .atom h => by obtain ⟨-, rfl⟩ := atomStep_spec h; exact le_rfl
  | _, _, _, _, _, .ctl hs h => leafCtl_si hs h
  | _, _, _, _, _, .ite h ha => (ite_si h).trans (siA ha)
  | _, _, _, _, _, .match_ h ha => (match_si h).trans (siA ha)

theorem siL : ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt} {ss : List Stmt}, SkL X c p st ss st' → st.si ≤ st'.si
  | _, _, _, _, _, .nil => le_rfl
  | _, _, _, _, _, .cons h1 h2 => (siS h1).trans (siL h2)

theorem siA : ∀ {t a : ℕ} {st st' : SkSt} {bs : List (List Stmt)}, SkA X t a st bs st' → st.si ≤ st'.si
  | _, _, _, _, _, .nil => le_rfl
  | _, _, _, _, _, .cons hL _ _ hN hrest => ((siL hL).trans (closeArm_si hN)).trans (siA hrest)
end

end Si

/-! ## Statements without blocks -/

section Leaf

variable {κ : ℕ} {L : MemoryImage κ} {X : SX} {f : CompiledFunction} {j fp : ℕ} {σ : Val} {es : List Ev}
  {vs : List V} {kfps : List ℕ} {hdr : E × E} {ck : List (Opcode → ℕ)}

/-- **An atom** runs nothing: the run is at the state after it as before, only its selectors named. -/
theorem atom_run {st st' : SkSt} {q : ℕ} {a : Core.Atom} (h : atomStep X st q a = some st') {ebef : List Ev}
    {x : Opcode → ℕ} (hp : AtSt L X fp st (bnd ck st.c x (calls ebef).length)) :
    AtSt L X fp st' (bnd ck st'.c x (calls (ebef ++ [.atom a])).length) := by
  obtain ⟨-, rfl⟩ := atomStep_spec h
  rw [calls_append_none rfl]
  exact hp

/-- **A control statement without blocks**, other than the return and a loop's tail call (the
statement two positions before the end): the run goes from the walk's state before it to the state
after, its call's callee counted. -/
theorem leaf_run (H : RunH L X f j fp σ es vs kfps hdr ck) {st st' : SkSt} {q : ℕ} {s : Stmt} (hs : LeafCtl s)
    (h : ctlStep X st q s = some st') (hnr : Stmt.noRet s = true) (hlp : X.loop = true → q + 3 ≤ X.np)
    (hT : Taken X.D.L σ (coreOf j).body st.B) (hsn : st'.si < X.D.T.nseg) {ebef es' eaft : List Ev}
    (hes : es = ebef ++ es' ++ eaft) (hw : walk1 σ s = .fall es') {x : Opcode → ℕ}
    (hp : AtSt L X fp st (bnd ck st.c x (calls ebef).length)) :
    AtSt L X fp st' (bnd ck st'.c x (calls (ebef ++ es')).length) := by
  have hsi := leafCtl_si hs h
  cases s with
  | call g args rets =>
    injection hw with he
    subst he
    rw [calls_append_one (c := ⟨g, args, rets, true⟩) rfl]
    exact call_run H h hT (by omega) (rest := eaft) (by rw [hes]; simp) hp
  | dispatch v gs args rets =>
    have hw' : pick σ v args rets 0 gs = .fall es' := hw
    obtain ⟨g, hg, hpk⟩ := pick_some gs 0 (by rw [hw']; nofun)
    rw [hpk] at hw'
    injection hw' with he
    subst he
    rw [calls_append_one (c := ⟨g, args, rets, true⟩) rfl]
    exact dispatch_run H h hT (by omega) hg (rest := eaft) (by rw [hes]; simp) hp
  | callIf cv g args =>
    by_cases hk : cKind (gv Local.ctlW X.D.T.ctls st.ci) = ctlTail
    · obtain ⟨hl, hq, -⟩ := tail_spec_end (ctlStep_spec h).2 hk
      have := hlp hl
      omega
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hst⟩ := callIf_spec (ctlStep_spec h).2 hk
    injection hw with he
    subst he
    have hn : (calls (ebef ++ [Ev.inK cv, if σ cv = 0 then Ev.skip g args else Ev.call g args []])).length =
        (calls ebef).length + 1 := by
      split <;> simp [calls, List.filterMap_append, List.filterMap_cons, Ev.call?]
    rw [hn]
    exact callIf_run H h hk hT (by rw [hst] at hsn; exact (Nat.lt_succ_self _).trans hsn) (rest := eaft)
      (by rw [hes]; simp) hp
  | ret _ => simp [Stmt.noRet] at hnr
  | atom _ => simp [LeafCtl] at hs
  | ite _ _ _ => simp [LeafCtl] at hs
  | match_ _ _ => simp [LeafCtl] at hs

end Leaf


/-! ## Helpers -/

section Help

variable {X : SX} {st st' : SkSt} {q : ℕ}

theorem leafCtl_ch {s : Stmt} (hs : LeafCtl s) (h : ctlStep X st q s = some st') : st'.ch = false := by
  have h := (ctlStep_spec h).2
  cases s with
  | call f args rets => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := call_spec h; rfl
  | dispatch v fs args rets =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := dispatch_spec h; rfl
  | callIf cv f args =>
    by_cases hk : cKind (gv Local.ctlW X.D.T.ctls st.ci) = ctlTail
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := tail_spec h hk; rfl
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := callIf_spec h hk; rfl
  | ret vs => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := ret_spec h; rfl
  | atom _ => simp [LeafCtl] at hs
  | ite _ _ _ => simp [LeafCtl] at hs
  | match_ _ _ => simp [LeafCtl] at hs

theorem size_leaf {s : Stmt} (hs : LeafCtl s) : Local.size s = 1 := by
  cases s <;> first | rfl | simp [LeafCtl] at hs

theorem cost1_leaf {acs : List (ℕ × List (List ℕ))} {σ : Val} {s : Stmt} (hs : LeafCtl s ∨ ∃ a, s = .atom a) :
    cost1 acs σ s = 0 := by
  cases s <;> first | rfl | (rcases hs with hs | ⟨_, hs⟩ <;> simp [LeafCtl] at hs)

theorem opF_eq (op : Opcode) : opF op = opIdx op := by cases op <;> rfl

theorem cnt_zero (op : Opcode) : cnt 0 op = 0 := by
  unfold cnt; rw [cF_eq]; simp

/-- Slot `k` of a `match`'s table at `base`. -/
theorem slotOk_base {base k s : ℕ} (h : slotOk X (base + 1) k s = true) : X.G.jt.get (base + k) = some (X.entry + s) := by
  unfold slotOk at h
  simpa using h

/-- A chained `match`'s data: its targets below `2^16`, its next selector's cell in the frame. -/
theorem chainPreS_spec {nm n : ℕ} {v : V} {ct : List ℕ} {chn : ℕ} (h : chainPreS X nm v n = some (ct, chn))
    (hfs : X.fs ≤ 65536) : (∀ c ∈ ct, c < 2 ^ 16) ∧ (chn ≠ 0 → 2 ≤ bits chn 0 16 ∧ bits chn 0 16 < X.fs) := by
  unfold chainPreS at h
  cases hc : chainOfS X v.idx with
  | none =>
    rw [hc] at h
    cases h
    exact ⟨fun _ h ↦ absurd h List.not_mem_nil, fun h ↦ absurd rfl h⟩
  | some ch =>
    rw [hc] at h
    simp only [natSeq_eq] at h
    obtain ⟨hb, h⟩ := cond_none h
    cases h
    simp only [Bool.and_eq_true] at hb
    have hfr := inFr_mem hb.2
    refine ⟨fun c hc ↦ by have := (hfr c (List.mem_cons_of_mem _ hc)).2; omega, fun _ ↦ ?_⟩
    have hy := hfr _ List.mem_cons_self
    have hy16 : vcell X (V.n ch.2.1) < 2 ^ 16 := by omega
    rw [lor_shift hy16, bits_eq, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy16]
    exact hy

/-- The first arm a selector picks, from arm `j`: its walk, and the arms' separately counted cost. -/
def capF (key : Option (List (List ℕ))) (k : ℕ) (op : Opcode) : ℕ :=
  match key with
  | some cs => (listElementOrDefault cs k []).getD (opIdx op) 0
  | none => 0

theorem walkArms_take {σ : Val} {acs : List (ℕ × List (List ℕ))} {x : V} {key : Option (List (List ℕ))}
    {es' : List Ev} : ∀ (arms : List (List Stmt)) (j : ℕ), walkArms σ x j arms = .fall es' →
    ∃ i < arms.length, σ x = ofK (addressOfIndex (j + i)) ∧ (∀ i' < i, σ x ≠ ofK (addressOfIndex (j + i'))) ∧
      walk σ (arms.getD i []) = .fall es' ∧ costArms acs σ x key j arms = capF key (j + i) + costW acs σ (arms.getD i [])
  | [], _, h => by unfold walkArms at h; cases h
  | b :: bs, j, h => by
    unfold walkArms at h
    by_cases hx : σ x = ofK (addressOfIndex j)
    · simp only [hx, ↓reduceIte] at h
      refine ⟨0, by simp, by simpa using hx, fun _ h ↦ absurd h (Nat.not_lt_zero _), by simpa using h, ?_⟩
      rw [costArms]; simp only [hx, ↓reduceIte, Nat.add_zero]
      rfl
    · simp only [hx, ↓reduceIte] at h
      obtain ⟨i, hi, h1, h2, h3, h4⟩ := walkArms_take bs (j + 1) h
      refine ⟨i + 1, by simpa using hi, by rw [h1]; congr 2; omega, fun i' hi' ↦ ?_, by simpa using h3, ?_⟩
      · cases i' with
        | zero => simpa using hx
        | succ i' => rw [show j + (i' + 1) = j + 1 + i' by omega]; exact h2 i' (by omega)
      · rw [costArms]; simp only [hx, ↓reduceIte]; rw [h4, show j + 1 + i = j + (i + 1) by omega]
        rfl

/-- The arm a selector picks runs a position of the arms if it runs it. -/
theorem runsA_of_pick {σ : Val} {x : V} : ∀ (bs : List (List Stmt)) (j p i : ℕ), i < bs.length →
    (∀ i' < i, σ x ≠ ofK (addressOfIndex (j + i'))) → σ x = ofK (addressOfIndex (j + i)) → ∀ {y : ℕ},
    Local.RunsL σ (p + Local.sizeA (bs.take i)) (bs.getD i []) y → Local.RunsA σ x j p bs y
  | [], _, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | b :: bs, j, p, 0, _, _, hx, _, hy => by
    simp only [Local.RunsA]
    exact .inl ⟨by simpa using hx, by simpa [Local.sizeA] using hy⟩
  | b :: bs, j, p, i + 1, hi, hlt, hx, _, hy => by
    simp only [Local.RunsA]
    refine .inr ⟨by simpa using hlt 0 (by omega), runsA_of_pick bs (j + 1) (p + Local.sizeL b) i (by simpa using hi)
      (fun i' hi' ↦ by rw [show j + 1 + i' = j + (i' + 1) by omega]; exact hlt _ (by omega))
      (by rw [hx]; congr 2; omega) ?_⟩
    simpa [Local.sizeA, Nat.add_assoc] using hy

theorem headD_drop {α : Type} : ∀ (l : List α) (i : ℕ) (d : α), (l.drop i).headD d = listElementOrDefault l i d
  | [], _, _ => by cases ‹ℕ› <;> rfl
  | a :: l, 0, _ => rfl
  | a :: l, i + 1, d => headD_drop l i d

theorem listElement_mem {α : Type} : ∀ (l : List α) (i : ℕ) (d : α), listElementOrDefault l i d = d ∨
    listElementOrDefault l i d ∈ l
  | [], _, _ => by cases ‹ℕ› <;> exact .inl rfl
  | a :: l, 0, _ => .inr List.mem_cons_self
  | a :: l, i + 1, d => (listElement_mem l i d).imp_right (List.mem_cons_of_mem _)

/-- A `match`'s arms' caps, each count below `2^24` (`tabsOk`). -/
theorem armKey_lt {v : V} {cs : List (List ℕ)} (ht : tabsOk X = true) (h : armKey X.acs v = some cs) :
    ∀ l ∈ cs, ∀ y ∈ l, y < 2 ^ 24 := by
  unfold tabsOk at ht
  simp only [Bool.and_eq_true] at ht
  have ha := ht.1.1.1.1.2
  unfold armKey at h
  obtain ⟨a, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have := List.all_eq_true.mp ha a (List.mem_of_find?_eq_some hf)
  intro l hl y hy
  have := List.all_eq_true.mp (List.all_eq_true.mp this l hl) y hy
  simpa using this

end Help

/-! ## The run at a walk's state -/

section Claim

variable {κ : ℕ} {L : MemoryImage κ} {X : SX} {f : CompiledFunction} {j fp : ℕ} {σ : Val} {es : List Ev}
  {vs : List V} {kfps : List ℕ} {hdr : E × E} {ck : List (Opcode → ℕ)}

theorem AtSt.mono {st : SkSt} {b b' : Opcode → ℕ} (h : AtSt L X fp st b) (hb : ∀ op, b op ≤ b' op) :
    AtSt L X fp st b' :=
  ⟨fun hc ↦ (h.1 hc).mono hb, fun hc ↦ by
    obtain ⟨p, w, h1, h2, h3, h4⟩ := h.2 hc
    exact ⟨p, w, h1, h2, h3, h4.mono hb⟩⟩

/-- A chained `match` coming next has its selector's cell in the frame. -/
def ChOk (X : SX) (st : SkSt) : Prop := st.ch = true → 2 ≤ bits st.cn 0 16 ∧ bits st.cn 0 16 < X.fs

/-- **The walk's state at a block's start** on the path of `σ`: its block taken, numbered, of context
`c`, its selectors named, a chained `match`'s selector cell in the frame. -/
structure StOk (X : SX) (σ : Val) (body : List Stmt) (c : Local.Ctx) (st : SkSt) : Prop where
  taken : Taken X.D.L σ body st.B
  nb : st.B < st.nb
  ctx : (X.D.L.blk st.B).ctx = c
  nm : NmOk X body st
  ch : ChOk X st

/-- The kind of arm `k` of a branch whose pend has `t` (`0` for a `match`). -/
def kindAt (t k : ℕ) : ℕ :=
  bif Nat.beq t 0 then Local.kindArm else bif Nat.beq k 0 then Local.kindZero else Local.kindNonzero

/-- **The walk's state at the start of the arm at `a`** of the branch at `t`, its pend `P` on top:
the arm's block opened with the arm's record, the branch's counts, no chained `match` pending, its
chained read and selectors the branch's. -/
structure ArmSt (X : SX) (body : List Stmt) (t a : ℕ) (P : Pend) (ps : List Pend) (st : SkSt) : Prop where
  stk : st.stk = P :: ps
  q : P.q = t
  blk : blkOk X st.B P.par a P.e t (kindAt P.t P.k) P.k = true
  par : P.par < st.B
  nb : st.B < st.nb
  c : st.c = P.c0
  c0 : P.c0 = bif P.cnt then 0 else P.cj
  ch : st.ch = false
  row : chainRowOk X st.B P.ct P.chn = true
  ct : ∀ c ∈ P.ct, c < 2 ^ 16
  nm : st.nm = P.nm0
  nm0 : ∃ st0, NmOk X body st0 ∧ st0.nm = P.nm0 ∧ st0.B = P.par

/-- The cap of the arm `r` after `P`'s, if the arms are counted apart. -/
def capAt (P : Pend) (r : ℕ) (op : Opcode) : ℕ := bif P.cnt then cnt (cOfL ((P.caps.drop r).headD [])) op else 0

variable (L X) in
/-- **What the run along a statement's walk gives** (`runS`): from the walk's state before it, on a
path that falls through it, the run at the state after it, the arms it passes counted. -/
def RunSc (j fp : ℕ) (σ : Val) (es : List Ev) (ck : List (Opcode → ℕ)) (s : Stmt) : Prop :=
  ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt}, SkS X c p st s st' → Stmt.noRet s = true →
    (X.loop = true → p + Local.size s + 2 ≤ X.np) → ∀ {ebef es' eaft : List Ev}, walk1 σ s = .fall es' →
    es = ebef ++ es' ++ eaft → StOk X σ (coreOf j).body c st → st'.si < X.D.T.nseg → st'.nb ≤ X.D.L.nb →
    InBody (coreOf j).body (PosS c p s) → (∀ y, Local.RunsS σ p s y → Local.RunsL σ 0 (coreOf j).body y) →
    ∀ {x : Opcode → ℕ}, AtSt L X fp st (bnd ck st.c x (calls ebef).length) →
    AtSt L X fp st' (bnd ck st'.c (x + cost1 X.acs σ s) (calls (ebef ++ es')).length) ∧ ChOk X st'

variable (L X) in
/-- **What the run along a block's walk gives** (`runL`). -/
def RunLc (j fp : ℕ) (σ : Val) (es : List Ev) (ck : List (Opcode → ℕ)) (ss : List Stmt) : Prop :=
  ∀ {c : Local.Ctx} {p : ℕ} {st st' : SkSt}, SkL X c p st ss st' → Stmt.noRetList ss = true →
    (X.loop = true → p + Local.sizeL ss + 2 ≤ X.np) → ∀ {ebef es' eaft : List Ev}, walk σ ss = .fall es' →
    es = ebef ++ es' ++ eaft → StOk X σ (coreOf j).body c st → st'.si < X.D.T.nseg → st'.nb ≤ X.D.L.nb →
    InBody (coreOf j).body (Local.AtL c p ss) → (∀ y, Local.RunsL σ p ss y → Local.RunsL σ 0 (coreOf j).body y) →
    ∀ {x : Opcode → ℕ}, AtSt L X fp st (bnd ck st.c x (calls ebef).length) →
    AtSt L X fp st' (bnd ck st'.c (x + costW X.acs σ ss) (calls (ebef ++ es')).length) ∧ ChOk X st'

variable (L X) in
/-- **What the run along the walk of a branch's arms gives** (`runA`), from the arm at `a`, the
path taking the arm `r` after it: from the run at that arm's start (the current one's, or one
its slot or target names), the run after the branch, the taken arm and its cap counted. -/
def RunAc (j fp : ℕ) (σ : Val) (es : List Ev) (ck : List (Opcode → ℕ)) (bs : List (List Stmt)) : Prop :=
  ∀ {t a : ℕ} {st st' : SkSt}, SkA X t a st bs st' → ∀ {P : Pend} {ps : List Pend} {r : ℕ},
    ArmSt X (coreOf j).body t a P ps st → P.left + 1 = bs.length → r < bs.length → Stmt.noRetArms bs = true →
    (X.loop = true → a + Local.sizeA bs + 2 ≤ X.np) → ∀ {ebef es' eaft : List Ev}, walk σ (bs.getD r []) = .fall es' →
    es = ebef ++ es' ++ eaft →
    (∀ b, b < X.D.L.nb → (X.D.L.blk b).br = t → (X.D.L.blk b).arm = P.k + r →
      (X.D.L.blk b).kind = kindAt P.t (P.k + r) → Taken X.D.L σ (coreOf j).body b) →
    st'.si < X.D.T.nseg → st'.nb ≤ X.D.L.nb → InBody (coreOf j).body (Local.AtA t a bs) →
    (∀ y, Local.RunsL σ (a + Local.sizeA (bs.take r)) (bs.getD r []) y → Local.RunsL σ 0 (coreOf j).body y) →
    ∀ {x : Opcode → ℕ}, (r = 0 → AtSt L X fp st (bnd ck P.cj x (calls ebef).length)) →
    (0 < r → ∀ st0 : SkSt, slotOk X P.base (P.k + r) (sStart (segR X.D st0.si)) = true →
      (P.t = 0 ∨ sStart (segR X.D st0.si) + 1 = P.t) → st0.ch = false →
      AtSt L X fp st0 (bnd ck P.cj x (calls ebef).length)) →
    AtSt L X fp st' (bnd ck st'.c (x + capAt P r + costW X.acs σ (bs.getD r [])) (calls (ebef ++ es')).length) ∧
      (st'.ch = true → st'.cn = P.chn ∧ P.chn ≠ 0)

end Claim


/-! ## The run along the walk -/

section Run

variable {κ : ℕ} {L : MemoryImage κ} {X : SX} {f : CompiledFunction} {j fp : ℕ} {σ : Val} {es : List Ev}
  {vs : List V} {kfps : List ℕ} {hdr : E × E} {ck : List (Opcode → ℕ)}

theorem kindAt_zero (t : ℕ) : kindAt t 0 = bif Nat.beq t 0 then Local.kindArm else Local.kindZero := by
  unfold kindAt; cases Nat.beq t 0 <;> rfl

theorem kindAt_succ (t k : ℕ) : kindAt t (k + 1) = bif Nat.beq t 0 then Local.kindArm else Local.kindNonzero := by
  unfold kindAt; cases Nat.beq t 0 <;> rfl

theorem br_of_blkOk {b par sa se br kd arm : ℕ} (h : blkOk X b par sa se br kd arm = true) : (X.D.L.blk b).br = br := by
  have := congrArg Local.Ctx.t (blkOk_spec h).2.1
  simpa [Local.Block.ctx] using this

theorem capAt_open {key : Option (List (List ℕ))} {P : Pend} (hc : P.cnt = key.isSome) (hcaps : P.caps = key.getD [])
    (hk : ∀ cs, key = some cs → ∀ l ∈ cs, ∀ y ∈ l, y < 2 ^ 24) (i : ℕ) : capAt P i = capF key i := by
  funext op
  unfold capAt capF
  cases key with
  | none => rw [hc]; rfl
  | some cs =>
    rw [hc, hcaps]
    simp only [Option.isSome_some, Bool.cond_true, Option.getD_some]
    rw [headD_drop, cnt_cOfL, opF_eq]
    intro y hy
    rcases listElement_mem cs i [] with h | h
    · rw [h] at hy; cases hy
    · exact hk cs rfl _ h y hy

theorem runL_nil : RunLc L X j fp σ es ck [] := by
  intro c p st st' h _ _ ebef es' eaft hw _ hS _ _ _ _ x hp
  cases h
  rw [walk] at hw
  cases hw
  rw [List.append_nil, costW, add_zero]
  exact ⟨hp, hS.ch⟩

theorem runL_cons {s : Stmt} {ss : List Stmt} (hs : RunSc L X j fp σ es ck s) (hss : RunLc L X j fp σ es ck ss) :
    RunLc L X j fp σ es ck (s :: ss) := by
  intro c p st st' h hnr hlp ebef es' eaft hw hes hS hsn hnb hIn hR x hp
  cases h with
  | cons h1 h2 =>
  rename_i st1
  simp only [Stmt.noRetList, Bool.and_eq_true] at hnr
  rw [walk] at hw
  obtain ⟨e1, he1⟩ : ∃ e1, walk1 σ s = .fall e1 := by
    rcases walk1_fall s hnr.1 with ⟨e1, he⟩ | he
    · exact ⟨e1, he⟩
    · rw [he] at hw; cases hw
  rw [he1] at hw
  obtain ⟨e2, he2, rfl⟩ : ∃ e2, walk σ ss = .fall e2 ∧ es' = e1 ++ e2 := by
    rcases walk_fall ss hnr.2 with ⟨e2, he⟩ | he
    · rw [he] at hw; exact ⟨e2, he, by simpa [Out.seq, Out.pre] using hw.symm⟩
    · rw [he] at hw; cases hw
  have hsz : Local.sizeL (s :: ss) = Local.size s + Local.sizeL ss := rfl
  have hIn1 : InBody (coreOf j).body (PosS c p s) := fun q s' c' hq ↦ hIn q s' c' (by
    rcases hq with ⟨rfl, rfl, rfl⟩ | hq
    · exact .head _ _ _ _
    · exact .inside hq)
  obtain ⟨hB1, hN1, hW1⟩ := walkS s h1 hS.nb hS.ctx hS.nm hIn1
  obtain ⟨hp1, hch1⟩ := hs h1 hnr.1 (fun hl ↦ by have := hlp hl; omega) he1
    (show es = ebef ++ e1 ++ (e2 ++ eaft) by rw [hes]; simp) hS ((siL h2).trans_lt hsn) ((nbL h2).trans hnb) hIn1
    (fun y hy ↦ hR y (by simp only [Local.RunsL]; exact .inl hy)) hp
  have hS1 : StOk X σ (coreOf j).body c st1 :=
    ⟨by rw [hB1]; exact hS.taken, by rw [hB1]; exact lt_of_lt_of_le hS.nb hW1.nb, by rw [hB1]; exact hS.ctx, hN1, hch1⟩
  obtain ⟨hp2, hch2⟩ := hss h2 hnr.2 (fun hl ↦ by have := hlp hl; omega) he2
    (show es = (ebef ++ e1) ++ e2 ++ eaft by rw [hes]; simp) hS1 hsn hnb (fun q s' c' hq ↦ hIn q s' c' (.tail hq))
    (fun y hy ↦ hR y (by simp only [Local.RunsL]; exact .inr ⟨⟨e1, he1⟩, hy⟩)) hp1
  rw [List.append_assoc, add_assoc] at hp2
  exact ⟨hp2, hch2⟩

theorem runS_atom {a : Core.Atom} : RunSc L X j fp σ es ck (.atom a) := by
  intro c p st st' h _ _ ebef es' eaft hw _ hS _ _ _ _ x hp
  cases h with
  | atom h =>
    rw [walk1] at hw
    cases hw
    have hr := atom_run h hp
    obtain ⟨-, rfl⟩ := atomStep_spec h
    rw [cost1_leaf (.inr ⟨a, rfl⟩), add_zero]
    exact ⟨hr, hS.ch⟩
  | ctl hl _ => simp [LeafCtl] at hl

theorem runS_ctl (H : RunH L X f j fp σ es vs kfps hdr ck) {s : Stmt} (hs : LeafCtl s) :
    RunSc L X j fp σ es ck s := by
  intro c p st st' h hnr hlp ebef es' eaft hw hes hS hsn _ _ _ x hp
  cases h with
  | atom h => simp [LeafCtl] at hs
  | ctl _ h =>
    refine ⟨?_, fun hc ↦ by rw [leafCtl_ch hs h] at hc; cases hc⟩
    rw [cost1_leaf (.inl hs), add_zero]
    exact leaf_run H hs h hnr (fun hl ↦ by have := hlp hl; rw [size_leaf hs] at this; omega) hS.taken hsn hes hw hp
  | ite h _ => simp [LeafCtl] at hs
  | match_ h _ => simp [LeafCtl] at hs

theorem runA_nil : RunAc L X j fp σ es ck [] := by
  intro t a st st' _ P ps r _ _ hr
  exact absurd hr (Nat.not_lt_zero _)

/-- **The arms**: those before the taken one walked, its start found by its slot or target; the taken
one run, its close, then those after it (`closePicked`). -/
theorem runA_cons (H : RunH L X f j fp σ es vs kfps hdr ck) {b : List Stmt} {bs : List (List Stmt)}
    (hb : RunLc L X j fp σ es ck b) (hbs : RunAc L X j fp σ es ck bs) : RunAc L X j fp σ es ck (b :: bs) := by
  intro t a st st' h P ps r hA hl hr hnr hlp ebef es' eaft hw hes hT hsn hnb hIn hR x h0 hgo
  cases h with
  | cons hL hZ hPe hN hrest =>
  rename_i Z st1 P1 ps1
  rw [stkL hL, hA.stk] at hZ
  obtain ⟨rfl, rfl⟩ := List.cons.inj hZ
  simp only [Stmt.noRetArms, Bool.and_eq_true] at hnr
  have hsZ : Z.si < X.D.T.nseg := ((closeArm_si hN).trans (siA hrest)).trans_lt hsn
  have hnZ : Z.nb ≤ X.D.L.nb := ((closeArm_nb hN).trans (nbA hrest)).trans hnb
  have hZB : Z.B = st.B := (skL_frame hL).1
  have hbnb : st.nb ≤ Z.nb := nbL hL
  obtain ⟨b1, b2, b3, b4⟩ := blkOk_spec hA.blk
  cases r with
  | zero =>
    simp only [List.getD_cons_zero] at hw ⊢
    have hT0 : Taken X.D.L σ (coreOf j).body st.B :=
      hT st.B (by have := hA.nb; omega) (br_of_blkOk hA.blk) (by rw [b4, Nat.add_zero]) (by rw [b3, Nat.add_zero])
    have hN0 : NmOk X (coreOf j).body st := by
      obtain ⟨st0, hN0, h0nm, h0B⟩ := hA.nm0
      exact hN0.lift (by rw [hA.nm, h0nm]) (.par (by have := hA.par; omega) (by rw [b1, h0B]; exact .refl))
    have hS : StOk X σ (coreOf j).body ⟨a + Local.sizeL b, t, a⟩ st :=
      ⟨hT0, hA.nb, by rw [b2, hPe], hN0, fun h ↦ by rw [hA.ch] at h; cases h⟩
    have hst : bnd ck st.c (x + fun op ↦ bif P.cnt then cnt P.cj op else 0) (calls ebef).length =
        bnd ck P.cj x (calls ebef).length := by
      funext op
      simp only [bnd, Pi.add_apply, hA.c, hA.c0]
      cases P.cnt <;> simp [cnt_zero]; omega
    obtain ⟨hpZ, -⟩ := hb hL hnr.1 (fun hl ↦ by have := hlp hl; simp only [Local.sizeA] at this; omega) hw hes hS
      hsZ hnZ (fun q s c hq ↦ hIn q s c (.here hq)) (fun y hy ↦ hR y (by simpa [Local.sizeA] using hy))
      (by rw [hst]; exact h0 rfl)
    obtain ⟨ca, J, ch, hca, hJ, hch, hZch, hcap, hchn, e1, e2, e3, e4, e5, e6⟩ :=
      closePicked hN hrest (by simp at hl; omega)
    have hTZ : Taken X.D.L σ (coreOf j).body Z.B := by rw [hZB]; exact hT0
    have hbd : ∀ c', (∀ op, cnt c' op ≤ cnt ca op) → ∀ op,
        bnd ck c' ((x + fun op ↦ bif P.cnt then cnt P.cj op else 0) + costW X.acs σ b) (calls (ebef ++ es')).length op ≤
        bnd ck st'.c (x + capAt P 0 + costW X.acs σ b) (calls (ebef ++ es')).length op := by
      intro c' hc' op
      have := hc' op
      simp only [bnd, Pi.add_apply, capAt, List.drop_zero]
      cases hc : P.cnt
      · simp only [Bool.cond_false]; have := e6 hc op; omega
      · simp only [Bool.cond_true]; rw [e5 hc]; have := cnt_le_of_cLe (hcap hc) op; omega
    refine ⟨?_, fun h ↦ ⟨e3 (e2 ▸ h), hchn (e2 ▸ h)⟩⟩
    cases hc : ch
    · obtain ⟨hJ0, hjs⟩ := e4 hc
      have hRJ := arm_end_run H hTZ hsZ hZch hpZ hca hJ hJ0
      refine atSt_of (by rw [e2, hc]) ?_
      rw [show sStart (segR X.D st'.si) = J - 1 by omega]
      exact hRJ.mono (hbd ca fun _ ↦ le_rfl)
    · rw [hc] at hch
      have hob : Nat.beq (sBlk (segR X.D Z.si)) Z.B = true := (Bool.and_eq_true _ _).mp hch.symm |>.1
      have hex : sExit (segR X.D Z.si) = Local.exTbl := Nat.eq_of_beq_eq_true ((Bool.and_eq_true _ _).mp hch.symm).2
      have hcl := closeArm_spec hN
      rw [hob] at hcl hca
      rw [Bool.cond_true] at hca
      have hct : P.ct.headD 0 < 2 ^ 16 := by
        cases hpc : P.ct with
        | nil => simp
        | cons c0 cs => exact hA.ct c0 (by rw [hpc]; exact List.mem_cons_self)
      have := hA.nb
      obtain ⟨ca', hca', p', w, h1, h2, h3, h4⟩ := arm_chain_run H hTZ (by rw [hZB]; omega) hsZ hZch hpZ hcl
        (Nat.eq_of_beq_eq_true hob) hex (by rw [hZB]; exact hA.row) hct
      rw [hca] at hca'
      cases hca'
      refine ⟨fun h ↦ (by rw [e2, hc] at h; cases h), fun _ ↦ ?_⟩
      rw [e3 hc]
      exact ⟨p', w, h1, h2, h3, h4.mono (hbd ca fun _ ↦ le_rfl)⟩
  | succ r =>
    obtain ⟨b', bs', rfl⟩ : ∃ b' bs', bs = b' :: bs' := by
      cases bs with
      | nil => simp at hr
      | cons b' bs' => exact ⟨b', bs', rfl⟩
    obtain ⟨ca, J, ch, -, -, -, -, hc⟩ := closeArmB_spec (closeArm_spec hN)
    have hl0 : P.left ≠ 0 := by simp at hl; omega
    rcases hc with ⟨h0', -⟩ | ⟨h0', -⟩ | ⟨-, e', es1, -, hbk, rfl⟩
    · exact absurd h0' hl0
    · exact absurd h0' hl0
    obtain ⟨⟨⟨hbt, hbsl⟩, hbr⟩, hbb⟩ := by simpa only [Bool.and_eq_true] using hbk
    have ht' : P.t = 0 ∨ sStart (segR X.D (bif Nat.beq (sBlk (segR X.D Z.si)) Z.B then Z.si + 1 else Z.si)) + 1 = P.t := by
      rcases Bool.or_eq_true _ _ |>.mp hbt with h | h
      · exact .inl (Nat.eq_of_beq_eq_true h)
      · exact .inr (Nat.eq_of_beq_eq_true h)
    have hA' : ArmSt X (coreOf j).body t (a + Local.sizeL b) ⟨e', P.left - 1, P.c0, P.cj, cMax P.cm ca, J, P.t,
        P.caps.tail, P.cnt, ch, P.k + 1, P.par, P.u0, P.um ||| Z.uq, P.nm0, P.base, P.ct.tail, P.chn, P.q⟩ ps
        ⟨bif Nat.beq (sBlk (segR X.D Z.si)) Z.B then Z.si + 1 else Z.si, bif P.cnt then 0 else P.c0, Z.ci, false, false,
          ⟨e', P.left - 1, P.c0, P.cj, cMax P.cm ca, J, P.t, P.caps.tail, P.cnt, ch, P.k + 1, P.par, P.u0,
            P.um ||| Z.uq, P.nm0, P.base, P.ct.tail, P.chn, P.q⟩ :: ps, Z.nb, Z.nb + 1, es1, P.u0, P.nm0, 0⟩ := {
      stk := rfl
      q := hA.q
      blk := by
        show blkOk X Z.nb P.par (a + Local.sizeL b) e' t (kindAt P.t (P.k + 1)) (P.k + 1) = true
        rw [kindAt_succ, ← hPe, ← hA.q]
        exact hbb
      par := by have := hA.par; have := hA.nb; show P.par < Z.nb; omega
      nb := Nat.lt_succ_self _
      c := by
        show (bif P.cnt then 0 else P.c0) = P.c0
        have h0c := hA.c0
        cases hc : P.cnt
        · rfl
        · rw [hc] at h0c; rw [h0c]; rfl
      c0 := hA.c0
      ch := rfl
      row := hbr
      ct := fun c hc ↦ hA.ct c (List.mem_of_mem_tail hc)
      nm := rfl
      nm0 := hA.nm0 }
    have hk' : P.k + 1 + r = P.k + (r + 1) := by omega
    obtain ⟨h1, h2⟩ := hbs hrest hA' (by show P.left - 1 + 1 = _; simp at hl ⊢; omega) (by simpa using hr) hnr.2
      (fun hl' ↦ by have := hlp hl'; simp only [Local.sizeA] at this ⊢; omega) (by simpa using hw) hes
      (fun b0 h1 h2 h3 h4 ↦ hT b0 h1 h2 (by rw [h3]; exact hk') (by rw [h4]; show kindAt P.t (P.k + 1 + r) = _; rw [hk']))
      hsn hnb (fun q s c hq ↦ hIn q s c (.next hq))
      (fun y hy ↦ hR y (by simpa [Local.sizeA, Nat.add_assoc] using hy))
      (fun hr0 ↦ by subst hr0; exact hgo (Nat.succ_pos 0) _ hbsl ht' rfl)
      (fun _ st0 hs0 ht0 hc0 ↦ hgo (Nat.succ_pos r) st0 (by rw [← hk']; exact hs0) ht0 hc0)
    have e : P.caps.tail.drop r = P.caps.drop (r + 1) := by cases P.caps <;> simp
    have hc : ∀ P : Pend, capAt P = fun r op ↦ bif P.cnt then cnt (cOfL ((P.caps.drop r).headD [])) op else 0 :=
      fun _ ↦ rfl
    simp only [hc, e] at h1 ⊢
    exact ⟨h1, h2⟩


/-- **An `ite`**: its segment branches on its condition, into the arm the path takes. -/
theorem runS_ite (H : RunH L X f j fp σ es vs kfps hdr ck) {cv : V} {z m : List Stmt}
    (hA : RunAc L X j fp σ es ck [z, m]) : RunSc L X j fp σ es ck (.ite cv z m) := by
  intro c p st st' h hnr hlp ebef es' eaft hw hes hS hsn hnb hIn hR x hp
  cases h with
  | ctl hl _ => simp [LeafCtl] at hl
  | ite h ha =>
  rename_i A
  simp only [Stmt.noRet, Bool.and_eq_true] at hnr
  have hsi : st.si < X.D.T.nseg := ((ite_si h).trans (siA ha)).trans_lt hsn
  obtain ⟨x0, r0, c0, hx, -, -, -, -, ho⟩ := ite_spec (ctlStep_spec h).2
  have hx0 := (exitAt_spec hx).1
  obtain ⟨e, es1, -, -, hrow, hblk, rfl⟩ := openArms_spec ho
  obtain ⟨r, hr⟩ : ∃ r, r = if σ cv = 0 then 0 else 1 := ⟨_, rfl⟩
  have hr0 : r = 0 ↔ σ cv = 0 := by rw [hr]; split <;> simp_all
  have hrl : r < 2 := by rw [hr]; split <;> omega
  have harm : [z, m].getD r [] = if σ cv = 0 then z else m := by rw [hr]; split <;> rfl
  obtain ⟨ea, hwa, rfl⟩ : ∃ ea, walk σ ([z, m].getD r []) = .fall ea ∧ es' = Ev.inK cv :: ea := by
    rw [walk1, show (if σ cv = 0 then walk σ z else walk σ m) = walk σ (if σ cv = 0 then z else m) by
      split <;> rfl] at hw
    rw [harm]
    cases ho' : walk σ (if σ cv = 0 then z else m) with
    | fall ea => rw [ho'] at hw; exact ⟨ea, rfl, by simpa [Out.pre] using hw.symm⟩
    | ret _ _ => rw [ho'] at hw; cases hw
    | stuck => rw [ho'] at hw; cases hw
  have hm : Ev.inK cv ∈ es := by rw [hes]; simp
  have hrun := ite_run H h hS.taken hsi hm hp
  have hpk : Picks σ (.ite cv z m) (kindAt (sTgt x0 + 1) (0 + r)) (0 + r) := by
    by_cases h0 : σ cv = 0
    · obtain rfl : r = 0 := hr0.mpr h0
      exact .inl ⟨rfl, h0⟩
    · obtain rfl : r = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hrl) (Nat.pos_of_ne_zero fun e ↦ h0 (hr0.mp e))
      exact .inr ⟨rfl, h0⟩
  have hcalls : (calls (ebef ++ [Ev.inK cv])).length = (calls ebef).length := by rw [calls_append_none rfl]
  obtain ⟨h1, h2⟩ := hA ha (P := ⟨e, 1, c0, c0, 0, 0, sTgt x0 + 1, [], false, false, 0, st.B, st.uq, 0, st.nm, 0, [],
      0, p⟩) (ps := st.stk) (r := r)
    { stk := rfl, q := rfl, blk := by rw [kindAt_zero]; exact hblk, par := hS.nb, nb := Nat.lt_succ_self _,
      c := rfl, c0 := rfl, ch := rfl, row := hrow, ct := fun _ h ↦ absurd h List.not_mem_nil, nm := rfl,
      nm0 := ⟨st, hS.nm, rfl, rfl⟩ }
    rfl hrl (by simp [Stmt.noRetArms, hnr.1, hnr.2])
    (fun hl ↦ by have := hlp hl; simp only [Local.size, Local.sizeA] at this ⊢; omega) hwa
    (show es = (ebef ++ [Ev.inK cv]) ++ ea ++ eaft by rw [hes]; simp)
    (fun b0 hb0 hbr hka hkd ↦ ⟨hb0, .inr ⟨.ite cv z m, c, by rw [hbr]; exact hIn p _ c (.inl ⟨rfl, rfl, rfl⟩),
      by rw [hbr]; exact hR p (Local.runsS_self σ p _), by rw [hkd, hka]; exact hpk⟩⟩) hsn hnb
    (fun q s c' hq ↦ hIn q s c' (.inr ((atS_iff_atA (.inl ⟨cv, z, m, rfl⟩)).mpr hq)))
    (fun y hy ↦ hR y (by
      simp only [Local.RunsS]
      by_cases h0 : σ cv = 0
      · obtain rfl : r = 0 := hr0.mpr h0
        exact .inr (.inl ⟨h0, by simpa [Local.sizeA] using hy⟩)
      · obtain rfl : r = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hrl) (Nat.pos_of_ne_zero fun e ↦ h0 (hr0.mp e))
        exact .inr (.inr ⟨h0, by simpa [Local.sizeA] using hy⟩)))
    (fun h0 ↦ by rw [hcalls]; exact hrun.1 (hr0.mp h0))
    (fun h0 st0 _ ht hc ↦ by
      rw [hcalls]
      refine atSt_of hc ?_
      rcases ht with ht | ht
      · cases ht
      · rw [show sStart (segR X.D st0.si) = sTgt (segR X.D st.si) by rw [← hx0]; simp only at ht; omega]
        exact hrun.2 fun h ↦ by have := hr0.mpr h; omega)
  refine ⟨?_, fun h ↦ absurd rfl (h2 h).2⟩
  have hc : x + capAt ⟨e, 1, c0, c0, 0, 0, sTgt x0 + 1, [], false, false, 0, st.B, st.uq, 0, st.nm, 0, [], 0, p⟩ r +
      costW X.acs σ ([z, m].getD r []) = x + cost1 X.acs σ (.ite cv z m) := by
    rw [add_assoc, cost1, harm]
    congr 1
    funext op
    simp only [capAt, Bool.cond_false, Pi.add_apply, zero_add]
    split <;> rfl
  rw [hc, show ebef ++ [Ev.inK cv] ++ ea = ebef ++ Ev.inK cv :: ea by simp] at h1
  exact h1

/-- **A `match`**: through its own table jump or the last arms' chained one, into the arm its
selector picks. -/
theorem runS_match (H : RunH L X f j fp σ es vs kfps hdr ck) (F : ForceH L X j fp σ es vs kfps hdr ck) {v : V}
    {arms : List (List Stmt)} (hA : RunAc L X j fp σ es ck arms) : RunSc L X j fp σ es ck (.match_ v arms) := by
  intro c p st st' h hnr hlp ebef es' eaft hw hes hS hsn hnb hIn hR x hp
  cases h with
  | ctl hl _ => simp [LeafCtl] at hl
  | match_ h ha =>
  rename_i A
  simp only [Stmt.noRet] at hnr
  rw [walk1] at hw
  obtain ⟨i, hi, hσ, hlt, hwa, hcost⟩ := walkArms_take (acs := X.acs) (key := armKey X.acs v) arms 0 hw
  have hsi : st.si < X.D.T.nseg := ((match_si h).trans (siA ha)).trans_lt hsn
  obtain ⟨-, -, hsel, hlen, ct, chn, hpre, hc⟩ := match_spec (ctlStep_spec h).2
  obtain ⟨hct, hchn⟩ := chainPreS_spec hpre (tabsOk_fs F.tabs)
  have fin : ∀ si c0 base, openArms X st p si c0 0 (arms.length - 1) (armKey X.acs v) (base + 1) ct chn = some A →
      (∀ k s, σ v = ofK (addressOfIndex k) → X.G.jt.get (base + k) = some (X.entry + s) →
        Reach L X fp (sReg X.D fp s) (bnd ck c0 x (calls ebef).length)) →
      AtSt L X fp st' (bnd ck st'.c (x + cost1 X.acs σ (.match_ v arms)) (calls (ebef ++ es')).length) ∧
        ChOk X st' := by
    intro si c0 base ho hreach
    obtain ⟨e, es1, -, hsl, hrow, hblk, rfl⟩ := openArms_spec ho
    obtain ⟨h1, h2⟩ := hA ha (r := i)
      { stk := rfl, q := rfl, blk := hblk, par := hS.nb, nb := Nat.lt_succ_self _, c := rfl,
        c0 := by cases armKey X.acs v <;> rfl, ch := rfl, row := hrow, ct := hct, nm := rfl,
        nm0 := ⟨st, hS.nm, rfl, rfl⟩ }
      (by show arms.length - 1 + 1 = _; omega) hi hnr
      (fun hl ↦ by have := hlp hl; simp only [Local.size] at this; omega) hwa hes
      (fun b0 hb0 hbr hka hkd ↦ ⟨hb0, .inr ⟨.match_ v arms, c, by rw [hbr]; exact hIn p _ c (.inl ⟨rfl, rfl, rfl⟩),
        by rw [hbr]; exact hR p (Local.runsS_self σ p _), by rw [hkd, hka]; exact ⟨rfl, hσ⟩⟩⟩) hsn hnb
      (fun q s c' hq ↦ hIn q s c' (.inr ((atS_iff_atA (.inr ⟨v, arms, rfl⟩)).mpr hq)))
      (fun y hy ↦ hR y (by simp only [Local.RunsS]; exact .inr (runsA_of_pick arms 0 (p + 1) i hi hlt hσ hy)))
      (fun h0 ↦ by
        subst h0
        exact atSt_of rfl (hreach 0 _ hσ (slotOk_base hsl)))
      (fun _ st0 hs0 _ hc0 ↦ atSt_of hc0 (hreach (0 + i) _ hσ (slotOk_base hs0)))
    refine ⟨?_, fun h ↦ by obtain ⟨e1, e2⟩ := h2 h; rw [e1]; exact hchn e2⟩
    have hraw : armRaw X.acs v.idx = armKey X.acs v := rfl
    rw [cost1, hraw, hcost, Nat.zero_add, ← add_assoc,
      ← capAt_open (P := ⟨e, arms.length - 1, ((armKey X.acs v).map fun _ ↦ 0).getD c0, c0, 0, 0, 0,
        (armKey X.acs v).getD [], (armKey X.acs v).isSome, false, 0, st.B, st.uq, 0, st.nm, base + 1, ct, chn, p⟩)
        rfl rfl (fun cs hcs ↦ armKey_lt F.tabs hcs)]
    exact h1
  rcases hc with ⟨hch, -, -, hcell, ho⟩ | ⟨hch, x0, r0, c0, hx, -, -, -, -, ho⟩
  · have hv := F.named_sel hS.nm hS.taken hsel
    obtain ⟨-, hP, hre⟩ := chain_run H h hch hv (by rw [hcell]; exact hS.ch hch) hp
    refine fin st.si st.c (st.cn >>> 16) ho fun k s hk hj ↦ hre k s hk hj
  · obtain ⟨base, c0', hP, hre⟩ := match_run H h hch hS.taken hsi hp
    have hP' := openArms_spec ho
    obtain ⟨e, es1, -, -, -, -, hA'⟩ := hP'
    obtain ⟨hb, hc0⟩ := hP _ (by rw [hA']; rfl)
    simp only at hb hc0
    obtain rfl : base = cBase r0 := by omega
    subst hc0
    exact fin (st.si + 1) c0 (cBase r0) ho hre


mutual
/-- **The run along a statement's walk.** -/
theorem runS (H : RunH L X f j fp σ es vs kfps hdr ck) (F : ForceH L X j fp σ es vs kfps hdr ck) :
    ∀ s : Stmt, RunSc L X j fp σ es ck s
  | .ite _ z m => runS_ite H (runA_cons H (runL H F z) (runA_cons H (runL H F m) runA_nil))
  | .match_ _ arms => runS_match H F (runA H F arms)
  | .atom _ => runS_atom
  | .call .. => runS_ctl H (by simp [LeafCtl])
  | .callIf .. => runS_ctl H (by simp [LeafCtl])
  | .dispatch .. => runS_ctl H (by simp [LeafCtl])
  | .ret _ => runS_ctl H (by simp [LeafCtl])
termination_by structural s => s

/-- **The run along a block's walk.** -/
theorem runL (H : RunH L X f j fp σ es vs kfps hdr ck) (F : ForceH L X j fp σ es vs kfps hdr ck) :
    ∀ ss : List Stmt, RunLc L X j fp σ es ck ss
  | [] => runL_nil
  | s :: ss => runL_cons (runS H F s) (runL H F ss)
termination_by structural ss => ss

/-- **The run along the walk of a branch's arms.** -/
theorem runA (H : RunH L X f j fp σ es vs kfps hdr ck) (F : ForceH L X j fp σ es vs kfps hdr ck) :
    ∀ bs : List (List Stmt), RunAc L X j fp σ es ck bs
  | [] => runA_nil
  | b :: bs => runA_cons H (runL H F b) (runA H F bs)
termination_by structural bs => bs
end

end Run


end
end LeanVM.Guest.B2C.Cplc
