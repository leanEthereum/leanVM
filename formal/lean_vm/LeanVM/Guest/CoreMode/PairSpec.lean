/-
  LeanVM.Guest.CoreMode.PairSpec

  What the core route reads of the pairing: the body position at each offset and what each offset's
  hints and instruction do to it, by positions only (`PairSpec`); the pass (`pairOk`) meets it.
-/

module

public import LeanVM.Guest.CoreMode.PairJump
public import LeanVM.Guest.Bridge.JumpCellsSound

/-!
# The pairing's interface

`formal/notes/core-mode.md`, the pairing. The core route reads the pairing only through `PairSpec X H O S body code d pa`: `pa o` is the body position at offset `o` (the statements left to run), `pa 0` the body, and at an offset with a position (`StepAt`) its hints consume the position's head atoms (the flow ones compiling its flow hints one for one, the others no stores, `stopS`), then

* an instruction other than a jump (`PlainAt`): a `DEREF o1 o2 o3 .cell` consuming a `load` at its cells past reads, the oracle naming it a read or a store, the next offset past it and atoms that are no heap events; or nothing, the next offset at the same position, the oracle naming neither (a `DEREF` reading the jump table, `jtd`, may be in `O`);
* a jump (`JumpAt`), the oracle naming neither: never taken, the next offset at the same position; a forward jump in the frame, its target at the same position; or, past reads, a jump by the head statement (`HeadAt`), a statement of the body (`HeadIn`), each successor at the side it enters past atoms that are no heap events (`Lands`).

Every statement is about positions, none about the pass's zippers, so any check of the pairing can meet it. `pairOk_spec`: the pass meets it at its positions (`pairAt`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Bridge
open LeanVM.Guest.Check (getF)

@[expose] public section

/-! ## The interface -/

/-- **`p` is atoms that are no heap events, then `p'`.** -/
def Skips (p p' : List Stmt) : Prop := ∃ as : List Atom, (∀ a ∈ as, stopL a = false) ∧ p = as.map Stmt.atom ++ p'

/-- **Offset `o` is at `p`**, past atoms that are no heap events. -/
def Lands (pa : ℕ → Option (List Stmt)) (o : ℕ) (p : List Stmt) : Prop := ∃ p', Skips p p' ∧ pa o = some p'

/-- **`s` is a statement of the body**, at a cursor into it, `rest` what runs after it. -/
def HeadIn (body : List Stmt) (s : Stmt) (rest : List Stmt) : Prop :=
  ∃ z ss, ZOk body z ∧ z.cur = s :: ss ∧ rest = (z.next ss).pos

/-- **A `JUMP oc od of` at offset `i` by its head statement `s`**, `rest` after it: the cells it reads,
its successors at the sides they enter. -/
def HeadAt (X : AlignCtx) (pa : ℕ → Option (List Stmt)) (i oc od of : ℕ) : Stmt → List Stmt → Prop
  | .ite c zb nb, rest => X.locAt c.idx = oc ∧ X.selfAt of = true ∧ ∃ t o, X.pcAt od = some t ∧
      X.fwdOff i t = some o ∧ Lands pa (i + 1) (zb ++ rest) ∧ Lands pa o (nb ++ rest)
  | .match_ x arms, rest => X.nzAt oc = true ∧ X.selfAt of = true ∧ ∃ a, getF X.arms od = some a ∧ a.1 = x.idx ∧
      ∀ j (hj : j < arms.length), ∃ t, getF X.jt (a.2 + j) = some t ∧ X.entry + i < t ∧
        Lands pa (t - X.entry) (arms[j] ++ rest)
  | .call f args rets, rest => X.nzAt oc = true ∧ ∃ s t o, X.siteAt of args rets = some s ∧ X.pcAt od = some t ∧
      X.entOk t f = true ∧ X.fwdOff i s.r = some o ∧ Lands pa o rest
  | .callIf c f args, rest => X.locAt c.idx = oc ∧ ∃ t, X.pcAt od = some t ∧ X.entOk t f = true ∧ ∃ p, Skips rest p ∧
      pa (i + 1) = some p ∧ ((X.nextAt of = true ∧ retNil p = true) ∨
        (X.nextAt of = false ∧ ∃ s, X.siteAt of args [] = some s ∧ s.r = X.entry + i + 1))
  | .dispatch _ _ args rets, rest => X.nzAt oc = true ∧ od ≠ 0 ∧ ∃ s o, X.siteAt of args rets = some s ∧
      s.tgt = od ∧ X.fwdOff i s.r = some o ∧ Lands pa o rest
  | .ret _, _ => X.nzAt oc = true ∧
      if X.main then X.selfAt of = true ∧ X.pcAt od = some X.halt else od = 0 ∧ of = 1
  | .atom _, _ => False

/-- **A `JUMP oc od of` at offset `i`**, at `p` past its hints: never taken, the next offset at `p`; a
forward jump in the frame, its target at `p`; or, past reads, by the head statement. -/
def JumpAt (X : AlignCtx) (H : HCert) (body : List Stmt) (pa : ℕ → Option (List Stmt)) (i oc od of : ℕ)
    (p : List Stmt) : Prop :=
  (X.zeroAt oc = true ∧ pa (i + 1) = some p) ∨
  (X.zeroAt oc = false ∧ fwdJ X i oc od of = true ∧ X.nzAt oc = true ∧ X.selfAt of = true ∧
    ∃ t o, X.pcAt od = some t ∧ X.fwdOff i t = some o ∧ pa o = some p) ∨
  (X.zeroAt oc = false ∧ fwdJ X i oc od of = false ∧ ∃ (bs : List Atom) (s : Stmt) (rest : List Stmt), (∀ a ∈ bs, stopS H.readT a = false) ∧
    p = bs.map Stmt.atom ++ s :: rest ∧ HeadIn body s rest ∧ HeadAt X pa i oc od of s rest)

/-- **An instruction other than a jump** at offset `i`, at `p` past its hints: a `DEREF` of mode `cell`
consuming the `load` at its cells past reads, the oracle naming it a read or a store; or nothing, the
oracle naming neither, but a `DEREF` reading the jump table may be in `O`. -/
def PlainAt (X : AlignCtx) (H : HCert) (O S : Exec.Trie Unit) (pa : ℕ → Option (List Stmt)) (i : ℕ)
    (ins : OffsetInstruction) (p : List Stmt) : Prop :=
  (∃ (o1 o2 o3 : ℕ) (bs : List Atom) (dv pv : V) (off : ℕ) (cs : List Atom) (p' : List Stmt),
      ins = .deref o1 o2 o3 .cell ∧ p = bs.map Stmt.atom ++ .atom (.load dv pv off) :: (cs.map Stmt.atom ++ p') ∧
      (∀ a ∈ bs, stopS H.readT a = false) ∧ (∀ a ∈ cs, stopL a = false) ∧ cellsAt X o1 o2 o3 dv pv off = true ∧
      pa (i + 1) = some p' ∧ hasP O i = (H.readWit dv pv off).isSome ∧ hasP S i = !(H.readWit dv pv off).isSome) ∨
    (pa (i + 1) = some p ∧ hasP S i = false ∧
      (hasP O i = false ∨ ∃ o1 o2 o3, ins = .deref o1 o2 o3 .cell ∧ jtd X o1 o2 o3 = true))

/-- **Offset `i` at `pos`**: its hints consume `pos`'s head atoms (the flow ones compiling its flow
hints one for one, the others no stores), then its instruction steps from the position past them. -/
def StepAt (X : AlignCtx) (H : HCert) (O S : Exec.Trie Unit) (body : List Stmt) (code : List OffsetInstruction)
    (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)) (pa : ℕ → Option (List Stmt)) (i : ℕ) (pos : List Stmt) : Prop :=
  ∃ (ins : OffsetInstruction) (as : List Atom) (p : List Stmt), code[i]? = some ins ∧ pos = as.map Stmt.atom ++ p ∧
    (∀ a ∈ as, flowAtom a = false → stopS H.readT a = false) ∧
    List.Forall₂ (Pairs X) (as.filter flowAtom) (((d.2.2.lookup (X.entry + i)).getD []).filter isaFlowHint) ∧
    (((∀ oc od of, ins ≠ .jump oc od of) ∧ PlainAt X H O S pa i ins p) ∨
      ∃ oc od of, ins = .jump oc od of ∧ hasP O i = false ∧ hasP S i = false ∧ JumpAt X H body pa i oc od of p)

/-- **The pairing's interface**: `pa o`, the body position at offset `o`, is the body at offset `0`, and
each offset with a position steps as `StepAt` says. -/
structure PairSpec (X : AlignCtx) (H : HCert) (O S : Exec.Trie Unit) (body : List Stmt)
    (code : List OffsetInstruction) (d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint))
    (pa : ℕ → Option (List Stmt)) : Prop where
  zero : pa 0 = some body
  step : ∀ {i : ℕ} {pos : List Stmt}, pa i = some pos → StepAt X H O S body code d pa i pos

end

public section

/-! ## What it gives -/

/-- A head statement is one of the body's. -/
theorem HeadIn.mem {body : List Stmt} {s : Stmt} {rest : List Stmt} (h : HeadIn body s rest) : s ∈ stmtsOf body := by
  obtain ⟨z, ss, hz, hcur, -⟩ := h
  exact zok_stmts hz (by rw [Zip.pos_head hcur]; exact List.mem_cons_self)

namespace PairSpec

variable {X : AlignCtx} {H : HCert} {O S : Exec.Trie Unit} {body : List Stmt} {code : List OffsetInstruction}
  {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} {pa : ℕ → Option (List Stmt)}
  (hs : PairSpec X H O S body code d pa)
include hs

/-- An offset with a position is one of the code's. -/
theorem lt {o : ℕ} {pos : List Stmt} (hat : pa o = some pos) : o < code.length := by
  obtain ⟨ins, -, -, hins, -⟩ := hs.step hat
  exact (List.getElem?_eq_some_iff.mp hins).1

/-- **Past an instruction other than a jump**: the next offset's position, after atoms. -/
theorem next {i : ℕ} {pos : List Stmt} (hat : pa i = some pos) (hnj : ∀ oc od of, code[i]? ≠ some (.jump oc od of)) :
    ∃ (pos' : List Stmt) (bs : List Atom), pa (i + 1) = some pos' ∧ pos = bs.map Stmt.atom ++ pos' := by
  obtain ⟨ins, as, p, hins, hpos, -, -, hcase⟩ := hs.step hat
  rcases hcase with ⟨-, ⟨o1, o2, o3, bs, dv, pv, off, cs, pos', -, hp, -, -, -, hat', -⟩ | ⟨hat', -⟩⟩ |
    ⟨oc, od, of, rfl, -⟩
  · exact ⟨pos', as ++ bs ++ .load dv pv off :: cs, hat', by rw [hpos, hp]; simp⟩
  · exact ⟨p, as, hat', hpos⟩
  · exact absurd hins (hnj oc od of)

/-- **At a jump**: its hints' atoms, then the jump's step. -/
theorem jump {i oc od of : ℕ} {pos : List Stmt} (hat : pa i = some pos) (hins : code[i]? = some (.jump oc od of)) :
    ∃ (as : List Atom) (p : List Stmt), pos = as.map Stmt.atom ++ p ∧
      (∀ a ∈ as, flowAtom a = false → stopS H.readT a = false) ∧
      List.Forall₂ (Pairs X) (as.filter flowAtom) (((d.2.2.lookup (X.entry + i)).getD []).filter isaFlowHint) ∧
      JumpAt X H body pa i oc od of p := by
  obtain ⟨ins, as, p, hins', hpos, hq, hpairs, hcase⟩ := hs.step hat
  rw [hins] at hins'
  cases hins'
  rcases hcase with ⟨hnj, -⟩ | ⟨oc', od', of', heq, -, -, hj⟩
  · exact absurd rfl (hnj oc od of)
  simp only [OffsetInstruction.jump.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  exact ⟨as, p, hpos, hq, hpairs, hj⟩

/-- **At a jump never zero, not forward**: its hints' atoms and reads, then the head statement. -/
theorem head {i oc od of : ℕ} {pos : List Stmt} (hat : pa i = some pos) (hins : code[i]? = some (.jump oc od of))
    (hz : X.zeroAt oc = false) (hf : fwdJ X i oc od of = false) :
    ∃ (as bs : List Atom) (s : Stmt) (rest : List Stmt), pos = (as ++ bs).map Stmt.atom ++ s :: rest ∧
      (∀ a ∈ as, flowAtom a = false → stopS H.readT a = false) ∧ (∀ a ∈ bs, stopS H.readT a = false) ∧
      List.Forall₂ (Pairs X) (as.filter flowAtom) (((d.2.2.lookup (X.entry + i)).getD []).filter isaFlowHint) ∧
      HeadIn body s rest ∧ HeadAt X pa i oc od of s rest := by
  obtain ⟨as, p, hpos, hq, hpairs, hj⟩ := hs.jump hat hins
  rcases hj with ⟨hz', -⟩ | ⟨-, hf', -⟩ | ⟨-, -, bs, s, rest, hbs, hp, hin, hh⟩
  · rw [hz] at hz'; cases hz'
  · rw [hf] at hf'; cases hf'
  · exact ⟨as, bs, s, rest, by rw [hpos, hp]; simp, hq, hbs, hpairs, hin, hh⟩

end PairSpec

/-! ## The pass meets it -/

/-- The normalization skips atoms that are no heap events. -/
theorem skips_nL {P : PairCtx} {z c : Zip} (h : P.nL z = some c) : Skips z.pos c.pos := by
  obtain ⟨as, has, hp, -⟩ := normG_pos _ _ h
  exact ⟨as, has, hp⟩

/-- **The pass's jump at its positions**: a step of `jumpStepH` whose arrivals are recorded is `JumpAt`. -/
theorem jumpAt_of {X : AlignCtx} {H : HCert} {O S : Exec.Trie Unit} {body : List Stmt}
    {pa : ℕ → Option (List Stmt)} {i oc od of : ℕ} {tabs : List (ℕ × Zip × ℕ)} {z zs : Zip}
    {r : Option Zip × List (ℕ × Zip)} (hzsok : ZOk body zs) {bs : List Atom} (hzpos : z.pos = bs.map Stmt.atom ++ zs.pos)
    (hbs : ∀ a ∈ bs, stopS H.readT a = false) (hr : jumpStepH (PairCtx.ofH X H O S) i oc od of tabs z zs = some r)
    (h1 : ∀ z1 ∈ r.1, pa (i + 1) = some z1.pos) (h2 : ∀ p ∈ r.2, pa p.1 = some p.2.pos)
    (h3 : ∀ x arms ss a, zs.cur = .match_ x arms :: ss → X.zeroAt oc = false →
      fwdJ X i oc od of = false → getF X.arms od = some a →
      ∀ j < arms.length, ∃ t, getF X.jt (a.2 + j) = some t ∧ X.entry + i < t ∧ ∃ c',
        (PairCtx.ofH X H O S).nL (zs.enter (.match_ x arms) ss j) = some c' ∧ pa (t - X.entry) = some c'.pos) :
    JumpAt X H body pa i oc od of z.pos := by
  cases hz : X.zeroAt oc
  swap
  · exact Or.inl ⟨hz, h1 z (by rw [jumpH_zero hr hz]; rfl)⟩
  cases hf : fwdJ X i oc od of
  swap
  · obtain ⟨hnz, hsf, t, o, ht, ho, rfl⟩ := jumpH_fwd hr hz hf
    exact Or.inr (Or.inl ⟨hz, hf, hnz, hsf, t, o, ht, ho, h2 _ List.mem_cons_self⟩)
  have hh := headH_of hr hz hf
  obtain ⟨s, ss, hcur, hna⟩ := headH_stmt hh
  refine Or.inr (Or.inr ⟨hz, hf, bs, s, (zs.next ss).pos, hbs, by rw [hzpos, Zip.pos_head hcur],
    ⟨zs, ss, hzsok, hcur, rfl⟩, ?_⟩)
  cases s with
  | atom a => exact absurd rfl (hna a)
  | ite c zb nb =>
    obtain ⟨hloc, hsf, t, cz, cn, o, ht, hcz, hcn, ho, rfl⟩ := headH_ite hh hcur
    refine ⟨hloc, hsf, t, o, ht, ho, ⟨cz.pos, ?_, h1 cz rfl⟩, ⟨cn.pos, ?_, h2 _ List.mem_cons_self⟩⟩
    · simpa [Zip.enter_pos, subBlock] using skips_nL hcz
    · simpa [Zip.enter_pos, subBlock] using skips_nL hcn
  | match_ x arms =>
    obtain ⟨-, -, a, ha⟩ := headH_match_nz hh hcur
    obtain ⟨hnz, hsf, hax, -⟩ := jumpH_match hr hcur hz hf ha
    refine ⟨hnz, hsf, a, ha, hax, fun j hj ↦ ?_⟩
    obtain ⟨t, ht, hlt, c', hc', hat'⟩ := h3 x arms ss a hcur hz hf ha j hj
    refine ⟨t, ht, hlt, c'.pos, ?_, hat'⟩
    simpa [Zip.enter_pos, subBlock, List.getD_eq_getElem?_getD, hj] using skips_nL hc'
  | call f args rets =>
    obtain ⟨hnz, s, t, c, o, hsite, ht, hent, hc, ho, rfl⟩ := headH_call hh hcur
    exact ⟨hnz, s, t, o, hsite, ht, hent, ho, c.pos, skips_nL hc, h2 _ List.mem_cons_self⟩
  | callIf c f args =>
    obtain ⟨hloc, t, ca, ht, hent, hca, rfl, hcase⟩ := headH_callIf hh hcur
    exact ⟨hloc, t, ht, hent, ca.pos, skips_nL hca, h1 ca rfl, hcase⟩
  | dispatch x fs args rets =>
    obtain ⟨hnz, hd0, s, c, o, hsite, htg, hc, ho, rfl⟩ := headH_dispatch hh hcur
    exact ⟨hnz, hd0, s, o, hsite, htg, ho, c.pos, skips_nL hc, h2 _ List.mem_cons_self⟩
  | ret vs =>
    obtain ⟨-, hnz, h01⟩ := headH_ret hh hcur
    exact ⟨hnz, h01⟩

/-- **The pass meets the interface** at its positions. -/
theorem pairOk_spec {X : AlignCtx} {H : HCert} {O S : Exec.Trie Unit} {body : List Stmt}
    {code : List OffsetInstruction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)}
    (hok : pairOk X H O S body code d = true) :
    PairSpec X H O S body code d (pairAt (PairCtx.ofH X H O S) body code d) where
  zero := pairAt_zero hok
  step {i pos} hat := by
    obtain ⟨ins, z, as, hins, -, hpos, hq, hpairs, hcase⟩ := pairAt_step hok hat
    refine ⟨ins, as, z.pos, hins, hpos, hq, hpairs, ?_⟩
    rcases hcase with ⟨hnj, hc⟩ | ⟨oc, od, of, zs, rfl, hO, hS, -, hzsok, ⟨bs, hzpos, hbs⟩, tabs, r, hr, h1, h2, h3⟩
    · exact Or.inl ⟨hnj, hc⟩
    · exact Or.inr ⟨oc, od, of, rfl, hO, hS, jumpAt_of hzsok hzpos hbs hr h1 h2 h3⟩

end

end LeanVM.Guest.CoreMode
