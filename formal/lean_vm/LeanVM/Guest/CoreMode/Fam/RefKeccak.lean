/-
  LeanVM.Guest.CoreMode.Fam.RefKeccak

  `KeccakChainExact` by function: the node predicate (`KeccakExactAt`), the obligation of each function with
  `KECCAK` atoms (`KeccakChainExactFn`), and their assembly (`keccakChainExact_of_fns`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefOpen
public import LeanVM.Guest.CoreMode.Fam.RefKeccakFns
public import LeanVM.Guest.Bridge.PairEvery
public import LeanVM.Guest.Value.KeccakChain
import LeanVM.Guest.Memory.GuestFresh

/-!
# `KECCAK` chains, function by function

`KeccakChainExact r` (`RefOpen.lean`) asks each `KECCAK` atom of each instance of the reference tree to be
`KeccakExact` on one table of chain states `rd` (`⟨r.img.read, N, out, true⟩`, `N ≤ 2^30`). It is a property of
nodes:

* `KeccakExactAt P rd f σ`: every `KECCAK` atom on the path of the node `(f, σ)` is `KeccakExact` on `rd`. It reads
  the table only (`rows`, `out`), never the memory.
* `KeccakChainExactFn rd t f`: every node of `f` in the tree `t` satisfies it. This is the obligation of `f`.
* A function without `KECCAK` atoms satisfies it for free (`keccakExactAt_free`): only the functions of `keccakFns`
  (`RefKeccakFns.lean`, checked against `coreProgram` by the kernel) carry an obligation.
* `keccakChainExact_of_fns`: the obligations of the functions of `keccakFns` on a tree `t` give `KeccakChainExact r`
  for the reference tree `r.T = t.retemp …` of `Ref.Ok.tree` (`KeccakExact` reads no temporary,
  `every_keccakExactAt_retemp`).

**The interface across calls is the table.** A chain crossing a call carries a token word. The producer's atom
names its output with that word (`KeccakExact`'s `more` clause: `rd.TokenOf w O`), and the consumer's linked atom
continues the state its word names (`rd.TokenOf w prev`). A callee's obligation therefore takes the state of a
passed-in token as a hypothesis `rd.TokenOf (σ p) S` on its parameter or loaded value `p`, and the caller
discharges it from its own atom's `more` clause or its own incoming state. A chain inside one instance is the same,
with both ends in one node.

**A function's proof** is a node lemma with conclusion `KeccakExactAt coreProgram rd f σ`, from the node's path
holding on any reader of the memory, the meaning of its returned or written words (B1's output relation), and the
token words of its own chains naming the sponge's intermediate states; `keccakExact_block` is the step for a plain
sponge block. `B1/Digest/StatementKeccak.lean` is the worked example (`statement_digest`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-- **A node's `KECCAK` atoms are exact** on the table of `rd`: each `KECCAK` atom of its path is `KeccakExact`. -/
def KeccakExactAt (P : Core.Program) (rd : Reader) (f : FnId) (σ : Val) : Prop :=
  ∀ a, Ev.atom a ∈ (Memory.Tree.node f σ [] []).events P → KeccakExact rd σ a

/-- **The obligation of function `f`**: every node of `f` in the tree `t` is exact on the table of `rd`. -/
def KeccakChainExactFn (rd : Reader) (t : Memory.Tree) (f : FnId) : Prop :=
  t.Every fun g σ => g = f → KeccakExactAt coreProgram rd g σ

variable {rd : Reader} {σ σ' : Val}

/-- An atom other than a `KECCAK` is exact. -/
theorem keccakExact_of_not : ∀ {a : Atom}, a.isKeccak = false → KeccakExact rd σ a
  | .keccak .., h => by simp [Atom.isKeccak] at h
  | .const .., _ | .add .., _ | .mul .., _ | .copy .., _ | .load .., _ | .assertEq .., _ | .assertNe .., _
  | .rangeCheck .., _ | .assertInK .., _ | .frameAddr .., _ | .hint _, _ | .touch .., _ => trivial

/-- **`KeccakExact` reads only the values the atom names.** -/
theorem KeccakExact.congr : ∀ {a : Atom}, (∀ v ∈ atomUses a, σ' v = σ v) → KeccakExact rd σ a →
    KeccakExact rd σ' a
  | .keccak msgs tok outs imm flags, hu, h => by
    have hm : msgs.map σ' = msgs.map σ :=
      List.map_congr_left fun v hv => hu v (by simp [atomUses, hv])
    have ht : σ' tok = σ tok := hu tok (by simp [atomUses])
    have ho : outs.map σ' = outs.map σ :=
      List.map_congr_left fun v hv => hu v (by simp [atomUses, hv])
    simp only [KeccakExact] at h ⊢
    rw [hm, ht, ho]
    exact h
  | .const .., _, _ | .add .., _, _ | .mul .., _, _ | .copy .., _, _ | .load .., _, _ | .assertEq .., _, _
  | .assertNe .., _, _ | .rangeCheck .., _, _ | .assertInK .., _, _ | .frameAddr .., _, _ | .hint _, _, _
  | .touch .., _, _ => trivial

/-! ## Functions without `KECCAK` atoms -/

/-- **A function outside `keccakFns` is exact for free**, on every table. -/
theorem keccakExactAt_free {f : FnId} (hf : f ∉ keccakFns) (rd : Reader) (σ : Val) :
    KeccakExactAt coreProgram rd f σ := by
  unfold KeccakExactAt
  intro a ha
  unfold Tree.events at ha
  simp only [Tree.name, Tree.val] at ha
  cases hfind : coreProgram.find? f with
  | none => simp [hfind] at ha
  | some fn =>
    simp only [hfind] at ha
    have hn : fn.id = f := by simpa using List.find?_some hfind
    have hk : fn.hasKeccak = false := by
      cases h : fn.hasKeccak
      · rfl
      · exact absurd (hn ▸ hasKeccak_of_mem (List.mem_of_find?_eq_some hfind) h) hf
    cases hw : walk σ fn.body with
    | ret es vs =>
      simp only [hw] at ha
      exact keccakExact_of_not (walk_noKeccak hk hw a ha)
    | fall _ => simp [hw] at ha
    | stuck => simp [hw] at ha

/-- Predicates of every node, one for each entry of a list, are one. -/
theorem every_forall {α : Type} {Q : α → FnId → Val → Prop} {t : Memory.Tree} :
    ∀ {L : List α}, (∀ x ∈ L, t.Every (Q x)) → t.Every fun f σ => ∀ x ∈ L, Q x f σ
  | [], _ => (Tree.every_true t).mono fun _ _ _ _ hx => (List.not_mem_nil hx).elim
  | y :: L, h => by
    have h1 := h y List.mem_cons_self
    have h2 := every_forall fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine (h1.and h2).mono fun f σ hq x hx => ?_
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hq.1
    · exact hq.2 x hx

/-- **The obligations of the functions of `keccakFns` make every node exact.** -/
theorem every_keccakExactAt {t : Memory.Tree} (h : ∀ f ∈ keccakFns, KeccakChainExactFn rd t f) :
    t.Every (KeccakExactAt coreProgram rd) :=
  (every_forall h).mono fun f σ hf => by
    by_cases hm : f ∈ keccakFns
    · exact hf f hm rfl
    · exact keccakExactAt_free hm rd σ

/-! ## The re-choice of temporaries -/

section Retemp

variable {P : Core.Program} {fs : FnId → ℕ} {ν : ℕ → FnId → Val → V → E}

mutual
/-- **An exact tree's re-choice of temporaries is exact**: a `KECCAK` atom names no temporary. -/
theorem every_keccakExactAt_retemp (hF : P.Fresh) : ∀ (t : Memory.Tree) (pos : ℕ × ℕ),
    t.Every (KeccakExactAt P rd) → (t.retemp P fs ν pos).Every (KeccakExactAt P rd)
  | .node f σ bufs kids, pos, h => by
    rw [Tree.every_node] at h
    rw [retemp_node, Tree.every_node]
    refine ⟨?_, everyKids_keccakExactAt_retemp hF _ kids h.2⟩
    have h1 := h.1
    unfold KeccakExactAt at h1 ⊢
    intro a ha
    rw [events_retemp hF (bufs' := []) (ks' := [])] at ha
    have hx := h1 a ha
    unfold Tree.events at ha
    simp only [Tree.name, Tree.val] at ha
    cases hf : P.find? f with
    | none => simp [hf] at ha
    | some fn =>
      simp only [hf] at ha
      cases hw : walk σ fn.body with
      | ret es vs =>
        simp only [hw] at ha
        exact KeccakExact.congr (evAgree_retemp hF hf hw (.atom a) ha) hx
      | fall _ => simp [hw] at ha
      | stuck => simp [hw] at ha
  | .phantom f σ, pos, _ => by rw [retemp_phantom]; exact Tree.every_phantom

/-- `every_keccakExactAt_retemp` for the callees. -/
theorem everyKids_keccakExactAt_retemp (hF : P.Fresh) : ∀ (ps : List (ℕ × ℕ)) (ks : List Memory.Tree),
    Tree.EveryKids (KeccakExactAt P rd) ks → Tree.EveryKids (KeccakExactAt P rd) (Tree.retempKids P fs ν ps ks)
  | _, [], h => by rw [retempKids_nil]; exact h
  | [], k :: ks, h => by rw [Tree.retempKids]; exact h
  | p :: ps, k :: ks, h => by
    rw [Tree.EveryKids] at h
    rw [retempKids_cons, Tree.EveryKids]
    exact ⟨every_keccakExactAt_retemp hF k p h.1, everyKids_keccakExactAt_retemp hF ps ks h.2⟩
end

end Retemp

/-! ## The assembly -/

/-- **`KeccakChainExact` from every node of the reference tree.** -/
theorem keccakChainExact_of_every {r : Ref} {N : ℕ} {out : ℕ → KeccakState} (hN : N ≤ 2 ^ 30)
    (h : r.T.Every (KeccakExactAt coreProgram ⟨r.img.read, N, out, true⟩)) : KeccakChainExact r :=
  ⟨N, out, hN, fun I hI f σ bufs kids hIt a ha => by
    have hx := Bridge.every_insts r.T (0, r.T.block B2C.fs coreProgram.loop) r.hdr h I hI f σ bufs kids hIt
    unfold KeccakExactAt at hx
    rw [hIt] at ha
    exact hx a ha⟩

/-- **`KeccakChainExact` from the obligations of the functions with `KECCAK` atoms**, on the tree `t` of
`Ref.Ok.tree` whose re-choice of temporaries is the reference tree, for a table of at most `2^30` rows. -/
theorem keccakChainExact_of_fns {r : Ref} {N : ℕ} {out : ℕ → KeccakState} (hN : N ≤ 2 ^ 30) {t : Memory.Tree}
    {ν : ℕ → FnId → Val → V → E}
    (hT : r.T = t.retemp coreProgram B2C.fs ν (0, t.block B2C.fs coreProgram.loop))
    (h : ∀ f ∈ keccakFns, KeccakChainExactFn ⟨r.img.read, N, out, true⟩ t f) : KeccakChainExact r := by
  have he := every_keccakExactAt_retemp (fs := B2C.fs) (ν := ν) coreProgram_fresh t
    (0, t.block B2C.fs coreProgram.loop) (every_keccakExactAt h)
  rw [← hT] at he
  exact keccakChainExact_of_every hN he

/-! ## A straight body -/

/-- A body of atoms then a `ret`: its atoms and its returned values. -/
def straightOf : List Stmt → Option (List Atom × List V)
  | [] => none
  | .atom a :: rest => (straightOf rest).map fun p => (a :: p.1, p.2)
  | .ret vs :: rest => if rest.isEmpty then some ([], vs) else none
  | .ite .. :: _ | .match_ .. :: _ | .call .. :: _ | .callIf .. :: _ | .dispatch .. :: _ => none

/-- **The path of a straight body** is its atoms. -/
theorem walk_straight {σ : Val} : ∀ {ss : List Stmt} {as : List Atom} {vs : List V},
    straightOf ss = some (as, vs) → walk σ ss = .ret (as.map Ev.atom) vs
  | [], _, _, h => by simp [straightOf] at h
  | .atom a :: rest, as, vs, h => by
    rw [straightOf] at h
    obtain ⟨⟨as', vs'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [walk, walk1, walk_straight h']
    rfl
  | .ret vs' :: rest, as, vs, h => by
    rw [straightOf] at h
    cases rest with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | cons _ _ => simp at h
  | .ite .. :: _, _, _, h | .match_ .. :: _, _, _, h | .call .. :: _, _, _, h | .callIf .. :: _, _, _, h
  | .dispatch .. :: _, _, _, h => by simp [straightOf] at h

/-! ## A plain sponge block -/

/-- A block's nine message words are the first nine of `blk`. -/
theorem cells9_eq_blockMsg {ws blk : List E} (h : ws = blk.take 9) : cells9 ws = blockMsg blk := by
  funext c
  subst h
  simp [cells9, blockMsg, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt c.isLt]

/-- The state after block `k` of a chain over the cells `P` from `S0`: block `k` absorbs its cells into the state
after `k` blocks. -/
theorem absorb_step (P : List E) (S0 : KeccakState) (k : ℕ) :
    absorbBlock (absorbChunks k S0 (cellsBytes P)) (blockBytes (inLayout k) (P.drop (17 * k / 2))) =
      absorbChunks (k + 1) S0 (cellsBytes P) := by
  rw [blockBytes_drop, ← absorbBlock_take, ← absorbChunks_succ]

/-- **Block `k` of a sponge chain is exact**: a plain block in the layout of `k`, its cells block `k` of `P`,
continuing the state after `k` blocks from `S0` (named by its token when it continues one, else the zero state);
its output is the state after `k + 1` blocks, which its written cells and its token word carry. -/
theorem keccakExact_block {msgs : List V} {tok : V} {outs : List V} {imm : ℕ} {flags : KeccakFlags}
    {P : List E} {S0 : KeccakState} {k : ℕ} (hf : plainFlags flags = true) (hodd : flags.odd = inLayout k)
    (hcells : withImmediate (cells9 (msgs.map σ)) (K.ofBits imm) = blockMsg (P.drop (17 * k / 2)))
    (hprev : flags.cont = true → rd.TokenOf (σ tok) (absorbChunks k S0 (cellsBytes P)))
    (hfresh : flags.cont = false → absorbChunks k S0 (cellsBytes P) = zeroState)
    (hsw : flags.sw = none)
    (h0 : flags.w0 = true → (outs.map σ).getD 0 0 = firstOutputCell (absorbChunks (k + 1) S0 (cellsBytes P)))
    (h1 : flags.w1 = true →
      (outs.map σ).getD 1 0 = secondOutputCell flags.trunc (absorbChunks (k + 1) S0 (cellsBytes P)))
    (hmore : flags.more = true → rd.TokenOf ((outs.map σ).getD 2 0) (absorbChunks (k + 1) S0 (cellsBytes P))) :
    KeccakExact rd σ (.keccak msgs tok outs imm flags) := by
  have hlink : flags.linked = flags.cont := by
    simp only [plainFlags, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hf
    simp [KeccakFlagBits.linked, hf]
  have hO : keccakF1600 (if flags.cont then
      addStates (messageState (withImmediate (cellsOf flags (msgs.map σ)) (K.ofBits imm)) flags.odd)
        (absorbChunks k S0 (cellsBytes P))
      else messageState (withImmediate (cellsOf flags (msgs.map σ)) (K.ofBits imm)) flags.odd) =
      absorbChunks (k + 1) S0 (cellsBytes P) := by
    rw [cellsOf_plain hf, hcells, hodd, ← absorb_step]
    by_cases hc : flags.cont = true
    · simp only [hc, ↓reduceIte]
      exact keccak_cont _ _ _
    · have hc' : flags.cont = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte]
      rw [hfresh hc']
      exact keccak_fresh _ _
  unfold KeccakExact
  refine ⟨absorbChunks k S0 (cellsBytes P), default, _, ?_, keccakInput_plain hf _ _ _ _, ?_⟩
  · rw [hlink]
    cases hc : flags.cont
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hfresh hc
    · simp only [↓reduceIte]; exact hprev hc
  dsimp only
  rw [hO, hsw]
  exact ⟨⟨h0, h1⟩, hmore⟩

end

end LeanVM.Guest.EndExec
