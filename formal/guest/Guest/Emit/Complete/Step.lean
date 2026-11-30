/-
  Guest.Emit.Complete.Step

  What the walk's induction carries: the hypotheses and conclusion at one block, statement or arm,
  and the facts every step reads (the callee headers, the loop's returned values).
-/

module

public import Guest.Emit.Complete.Call
public import Guest.Emit.Complete.Hook
public import Guest.BytecodeLevel.FnIdx

/-!
# The induction's statement

`Concl j X cl q σ es vs p p' pre o`: a step of the walk from the pair `p` (state, companion) to `p'`,
at a block whose path `o` follows the events `pre`, passes on its path: the values named, its call
sites written fresh (`Good`), and on any memory `CplRun` assumes (`MEnv`), a counted run from `p`'s
offset to `p'`'s, or to the function's return (`Done`), within the companion's counts and the
callees' (`kS`).

`kidHdr_site`, `kidHdr_last`: a callee's header is its site's unless it is a loop helper's tail call.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.BytecodeLevel LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

/-- **What one step of the walk gives on its path.** -/
def Concl (j : ℕ) (X : Ctx) (σ : Val) (es : List Ev) (vs : List V) (p p' : St × CplK.CS) (pre : List Ev)
    (o : Out) : Prop :=
  (∀ e, o = .fall e → NmOk (coreOf j).params (pre ++ e) p'.2.nm) ∧ Good j p.1 p'.1 o.evs ∧
  ∀ {κ : ℕ} (L : MemoryImage κ) (fp : ℕ) (kfps : List ℕ) (hdr : Parameters.E × Parameters.E) (ck : List (Opcode → ℕ)),
    MEnv j L fp σ es vs kfps hdr ck → ScOk X L fp p.1.sc →
    ∃ (r : Registers K) (c : Opcode → ℕ), RunC guestProgram L (reg X fp p.1.pc) r c ∧
      (∀ op, Eff p.2 p.1 op + kS ck (calls pre).length op + c op ≤
        Eff p'.2 p'.1 op + kS ck (calls (pre ++ o.evs)).length op) ∧
      (Done j L fp σ vs r ∨ ((∃ e, o = .fall e) ∧ r = reg X fp p'.1.pc ∧ ScOk X L fp p'.1.sc))

section

variable {j : ℕ} {X : Ctx} {cl : V → ℕ} {q : Q} {fin : St} {σ : Val} {es : List Ev} {vs : List V}

/-- A loop helper returns nothing. -/
theorem SEnv.loop_vs (S : SEnv j X cl q fin σ es vs) (hl : (coreOf j).loop = true) : vs = [] := by
  obtain ⟨A, c, args, hb⟩ := loop_split hl
  obtain ⟨A', vs', hb', hA'⟩ := lastOkC_split S.last
  rw [hb, show A ++ [Stmt.callIf c (coreOf j).id args, .ret []] =
    (A ++ [.callIf c (coreOf j).id args]) ++ [.ret []] by simp] at hb'
  obtain ⟨rfl, -⟩ := List.append_inj' hb' rfl
  rw [noRetList_append] at hA'
  have hw := S.walk
  rw [hb, walk_appendC] at hw
  have hw2 : Memory.walk σ [Stmt.callIf c (coreOf j).id args, .ret []] =
      Out.ret [Ev.inK c, if σ c = 0 then Ev.skip (coreOf j).id args else Ev.call (coreOf j).id args []] [] := rfl
  rw [hw2] at hw
  rcases walk_noRetC A ((Bool.and_eq_true _ _).mp hA').1 with ⟨eA, h1⟩ | h1 <;> rw [h1] at hw <;>
    simp [Out.seq, Out.pre] at hw
  exact hw.2

theorem kidHdr_site {fp : ℕ} {hdr : Parameters.E × Parameters.E} {i : ℕ} {c : Call} {s : BytecodeLevel.Site} (hc : (calls es)[i]? = some c)
    (hs : siteOf j c = some s) (hn : ¬((coreOf j).loop = true ∧ i + 1 = (calls es).length)) :
    kidHdr j fp hdr es i = (ofK (addressOfIndex s.r), ofK (addressOfIndex fp)) := by
  simp [kidHdr, hc, hs, hn]

theorem kidHdr_last {fp : ℕ} {hdr : Parameters.E × Parameters.E} {i : ℕ} {c : Call} (hc : (calls es)[i]? = some c)
    (hl : (coreOf j).loop = true) (hi : i + 1 = (calls es).length) : kidHdr j fp hdr es i = hdr := by
  simp [kidHdr, hc, hl, hi]

/-- A call of `f` other than the function itself is not a loop helper's last. -/
theorem SEnv.notLast (S : SEnv j X cl q fin σ es vs) {i : ℕ} {c : Call} (hc : (calls es)[i]? = some c)
    (hf : c.f ≠ (coreOf j).id) : ¬((coreOf j).loop = true ∧ i + 1 = (calls es).length) := by
  rintro ⟨hl, hi⟩
  refine hf (lastCall_of S.walk hl S.last c ?_)
  rw [List.getLast?_eq_getElem?, ← hi, Nat.add_sub_cancel]
  exact hc

/-- `entryOf` of the context is the program's. -/
theorem SEnv.entry (S : SEnv j X cl q fin σ es vs) {f : FnId} {e : ℕ} (h : entryOf X f = some e) :
    BytecodeLevel.entryOf f = e := by
  obtain ⟨i, h1, h2, hn, he⟩ := S.ctx.2.2.2.1 f e h
  rw [← hn, ← he]
  unfold BytecodeLevel.entryOf
  rw [idxOf_coreOf h1 h2]

end

end
end LeanVM.Guest.Emit
