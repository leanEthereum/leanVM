/-
  LeanVM.Guest.B2C.Cplc.SkelWalk

  The run along the completeness skeleton's whole walk: a block the skeleton walks runs from the
  walk's state at its start to its state at its end, and a function's body runs to its return.
-/

module

public import LeanVM.Guest.B2C.Cplc.ForceTab
public import LeanVM.Guest.B2C.Cplc.WalkedBody

/-!
# The run along the walk

The walk's segment index only grows (`siS`, `siL`, `siA`), so a state before the walk's last reads a
segment of the function. `atom_run`, `leaf_run`: an atom, or a control statement without blocks
other than the return and a loop's tail call, moves the run from the walk's state before it to the
state after.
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

end
end LeanVM.Guest.B2C.Cplc
