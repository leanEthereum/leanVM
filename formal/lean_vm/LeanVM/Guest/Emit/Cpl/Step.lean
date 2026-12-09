/-
  LeanVM.Guest.Emit.Cpl.Step

  What the walk's induction carries: the hypotheses and conclusion at one block, statement or arm,
  and the facts every step reads (the callee headers, the loop's returned values).
-/

module

public import LeanVM.Guest.Emit.Cpl.Hook
import LeanVM.Guest.B2C.FnIdx
public import LeanVM.Guest.Emit.Cpl.Frame
public import LeanVM.Guest.Emit.Cpl.Env
import LeanVM.Guest.B2C.CplPath

/-!
# The induction's statement

`Concl j X cl q σ es vs p p' pre o`: a step of the walk from the pair `p` (state, companion) to `p'`,
at a block whose path `o` follows the events `pre`, passes on its path: the values named, its call
sites written fresh (`Good`), and on any memory `CplRunT` assumes (`MEnv`), a traced run from `p`'s
offset to `p'`'s, or to the function's return (`Done`), within the companion's counts and the
callees' (`kS`), its `KECCAK` steps the path's demands (`evDems`).

`kidHdr_site`, `kidHdr_last`: a callee's header is its site's unless it is a loop helper's tail call.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

/-- **What one step of the walk gives on its path.** -/
def Concl (j : ℕ) (X : Ctx) (σ : Val) (es : List Ev) (vs : List V) (p p' : St × CplK.CS) (pre : List Ev)
    (o : Out) : Prop :=
  (∀ e, o = .fall e → NmOk (coreOf j).params (pre ++ e) p'.2.nm) ∧ Good j p.1 p'.1 o.evs ∧
  ∀ {P : Registers K → Prop} {Dk : ℕ → List (Registers K → Prop)} {κ : ℕ} (L : MemoryImage κ) (fp : ℕ)
    (kfps : List ℕ) (hdr : Parameters.E × Parameters.E) (ck : List (Opcode → ℕ)),
    MEnv j L fp σ es vs kfps hdr ck P Dk → ScOk X L fp p.1.sc →
    ∃ (r : Registers K) (c : Opcode → ℕ),
      RunT guestProgram L P (evDems L j fp σ Dk (calls pre).length o.evs) (reg X fp p.1.pc) r c ∧
      (∀ op, Eff p.2 p.1 op + kS ck (calls pre).length op + c op ≤
        Eff p'.2 p'.1 op + kS ck (calls (pre ++ o.evs)).length op) ∧
      ((Done j L fp σ vs r ∧ ((∃ e v, o = .ret e v) ∨ p'.1.tail = true)) ∨
        ((∃ e, o = .fall e) ∧ r = reg X fp p'.1.pc ∧ ScOk X L fp p'.1.sc))

/-- A chain's jump at `st` (`st.chain`, which a `match` chained into the next writes): the cells `one`,
`jn` and `fpc` hold `1`, the join's address and the frame pointer, and `r` is at the arm of the next
`match` its selector, in cell `xn`, picks from the table at `nf`. -/
def PendAt (X : Ctx) {κ : ℕ} (L : MemoryImage κ) (fp : ℕ) (st : St) (r : Registers K) : Prop :=
  match st.chain with
  | [jn, fpc, one, tJ, xn, nf] =>
    L.read (addressOfIndex fp * addressOfIndex one) = some (ofK 1) ∧
      L.read (addressOfIndex fp * addressOfIndex jn) = some (ofK (addressOfIndex (X.entry + tJ))) ∧
      L.read (addressOfIndex fp * addressOfIndex fpc) = some (ofK (addressOfIndex fp)) ∧
      ∀ k t, L.read (addressOfIndex fp * addressOfIndex xn) = some (ofK (addressOfIndex k)) →
        glob.jt.get (X.tblBase + nf + k) = some (X.entry + t) → r = reg X fp t
  | _ => False

/-- **Where the path stands** at the pair `p`: at its state's offset, or, past a `match` chained into the
next (`pend`), at its chain's jump. -/
def At (X : Ctx) {κ : ℕ} (L : MemoryImage κ) (fp : ℕ) (p : St × CplK.CS) (r : Registers K) : Prop :=
  if p.2.pend = 0 then r = reg X fp p.1.pc else PendAt X L fp p.1 r

/-- **What one step of the walk gives on its path**, `Concl` from where the path stands, the separately
counted arms it passes adding at most `w` (`B2C.costW`). -/
def ConclW (j : ℕ) (X : Ctx) (σ : Val) (es : List Ev) (vs : List V) (w : Opcode → ℕ) (p p' : St × CplK.CS)
    (pre : List Ev) (o : Out) : Prop :=
  (∀ e, o = .fall e → NmOk (coreOf j).params (pre ++ e) p'.2.nm) ∧ Good j p.1 p'.1 o.evs ∧
  ∀ {P : Registers K → Prop} {Dk : ℕ → List (Registers K → Prop)} {κ : ℕ} (L : MemoryImage κ) (fp : ℕ)
    (kfps : List ℕ) (hdr : Parameters.E × Parameters.E) (ck : List (Opcode → ℕ)),
    MEnv j L fp σ es vs kfps hdr ck P Dk → ScOk X L fp p.1.sc → ∀ r0, At X L fp p r0 →
    ∃ (r : Registers K) (c : Opcode → ℕ), RunT guestProgram L P (evDems L j fp σ Dk (calls pre).length o.evs) r0 r c ∧
      (∀ op, Eff p.2 p.1 op + kS ck (calls pre).length op + c op ≤
        Eff p'.2 p'.1 op + kS ck (calls (pre ++ o.evs)).length op + w op) ∧
      ((Done j L fp σ vs r ∧ ((∃ e v, o = .ret e v) ∨ p'.1.tail = true)) ∨
        ((∃ e, o = .fall e) ∧ At X L fp p' r ∧ ScOk X L fp p'.1.sc))

section

variable {X : Ctx} {κ : ℕ} {L : MemoryImage κ} {fp : ℕ} {r : Registers K}

theorem at_reg {st : St} {c : CplK.CS} (h : c.pend = 0) : At X L fp (st, c) r ↔ r = reg X fp st.pc := by
  simp only [At, h, ↓reduceIte]

/-- With no chain pending, the path stands at the state's offset. -/
theorem at_of_chain {p : St × CplK.CS} (h : p.1.chain = []) (hr : At X L fp p r) : r = reg X fp p.1.pc := by
  unfold At at hr
  split at hr
  · exact hr
  · unfold PendAt at hr; rw [h] at hr; exact hr.elim

/-- Where the path stands depends on the state's offset and chain alone. -/
theorem at_congr {st st' : St} {c : CplK.CS} (hp : st'.pc = st.pc) (hc : st'.chain = st.chain) :
    At X L fp (st', c) r ↔ At X L fp (st, c) r := by
  unfold At PendAt; rw [hp, hc]

end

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

theorem kidHdr_site {fp : ℕ} {hdr : Parameters.E × Parameters.E} {i : ℕ} {c : Call} {s : B2C.Site} (hc : (calls es)[i]? = some c)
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
    B2C.entryOf f = e := by
  obtain ⟨i, h1, h2, hn, he⟩ := S.ctx.2.2.2.1 f e h
  rw [← hn, ← he]
  unfold B2C.entryOf
  rw [idxOf_coreOf h1 h2]

/-- A step that starts with no chain pending and ends at its state's offset. -/
theorem ConclW.of_concl {p p' : St × CplK.CS} {pre : List Ev} {o : Out} (h : Concl j X σ es vs p p' pre o)
    (hc : p.1.chain = []) (hp' : p'.2.pend = 0) : ConclW j X σ es vs 0 p p' pre o := by
  obtain ⟨n, g, r⟩ := h
  refine ⟨n, g, fun L fp kfps hdr ck M hsc r0 h0 ↦ ?_⟩
  rw [at_of_chain hc h0]
  obtain ⟨r, c, h1, h2, h3⟩ := r L fp kfps hdr ck M hsc
  refine ⟨r, c, h1, fun op ↦ by have := h2 op; simp only [Pi.zero_apply]; omega, ?_⟩
  rcases h3 with h3 | ⟨he, hr, hs⟩
  · exact Or.inl h3
  · exact Or.inr ⟨he, (at_reg hp').mpr hr, hs⟩

end

end
end LeanVM.Guest.Emit
