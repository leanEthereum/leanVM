/-
  LeanVM.Guest.B1.Tables.KeccakT

  A node's `KECCAK` exactness given its tokens, as a completeness predicate; trees with no node of a function.
-/

module

public import LeanVM.Guest.B1.Fs.ChainData
public import LeanVM.Guest.Exact.Every
public import LeanVM.Guest.Memory.Family
import LeanVM.Guest.Memory.CalleeIdx
import LeanVM.Guest.CoreIds
import LeanVM.Guest.Compiled
public import LeanVM.Guest.Count.RatioBase
import LeanVM.Guest.B1.Common.Find

/-!
# Exactness given the tokens

`KeccakTokFn Tok t f`: every node of `f` in `t` is exact on any reader on whose table `Tok` holds of its
valuation. A completeness proof carries it in its tree's predicate; with `Tok` on a table it is
`KeccakChainExactFn` (`KeccakTokFn.chainExact`).

`coverIn M`: each function of `M` calls only functions `Data.calleesJ` lists (the one check reading bodies, by
the recursors). `avoidIn f L`, `L` within `M`: the functions of `L` list only callees of `L`, none of them `f`, so a
valid tree of one has no node of `f` (`keccakTokFn_avoid`, `everyKids_ne_of_avoid`). `reachIdx` lists a function's
callees' closure, for the checks.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.Value

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## The predicate -/

/-- **`f`'s `KECCAK`s exact given the tokens**: every node of `f` in `t` is exact on any reader on whose table
`Tok` holds of its valuation. -/
def KeccakTokFn (Tok : Reader → Val → Prop) (t : Memory.Tree) (f : FnId) : Prop :=
  t.Every fun g σ => g = f → ∀ rd, Tok rd σ → KeccakExactAt coreProgram rd g σ

variable {Tok : Reader → Val → Prop} {t : Memory.Tree} {f : FnId}

/-- **`KeccakChainExactFn` from the tokens**: on a reader whose table `Tok` holds of every node of `f`. -/
theorem KeccakTokFn.chainExact (h : KeccakTokFn Tok t f) (ht : t.Every fun g σ => g = f → Tok rd σ) :
    KeccakChainExactFn rd t f :=
  (h.and ht).mono fun _ _ hq hg => hq.1 hg rd (hq.2 hg)

/-- A node of `f`, exact given the tokens, over callees with no node of `f`. -/
theorem keccakTokFn_node {bufs : List ℕ} {ks : List Memory.Tree}
    (h : ∀ rd, Tok rd σ → KeccakExactAt coreProgram rd f σ) (hk : Memory.Tree.EveryKids (fun g _ => g ≠ f) ks) :
    KeccakTokFn Tok (Memory.Tree.node f σ bufs ks) f :=
  Memory.Tree.every_node.mpr ⟨fun _ => h, hk.mono fun _ _ hg he => absurd he hg⟩

/-! ## Trees with no node of a function -/

/-- One round of the closure: each callee of `js` not in the mask `m` added to it, to the found ones `acc` and to
the next round's `nx`. -/
noncomputable def reachStep (js : List ℕ) (m : ℕ) (acc nx : List ℕ) : ℕ × List ℕ × List ℕ :=
  js.foldl (fun st j => (Data.calleesJ j).foldl (fun st k =>
    bif Nat.beq (Nat.land (Nat.shiftRight st.1 k) 1) 1 then st
    else (Nat.lor st.1 (Nat.shiftLeft 1 k), k :: st.2.1, k :: st.2.2)) st) (m, acc, nx)

/-- **The closure of the callees**: the indices reached from `js` in at most `fuel` rounds, each once, with the
mask `m` of those found `acc`. -/
noncomputable def reachIdx : ℕ → List ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | fuel + 1, js, m, acc =>
    let st := reachStep js m acc []
    bif st.2.2.isEmpty then st.2.1 else reachIdx fuel st.2.2 st.1 st.2.1

/-- The callees of function `i`'s body, by the recursors. -/
noncomputable def calleesR (i : ℕ) : List FnId :=
  CoreMode.stmtsFold Count.ownCalleesK (elemR coreProgram i default).body []

/-- A function index of the mask `m`, below the program's length. -/
noncomputable def inMask (m k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m k) 1) 1 && Nat.blt k coreProgram.length

/-- **The callees of each function of `L` are among its listed callees** (`Data.calleesJ`): the one check that reads
the bodies. -/
noncomputable def coverIn (L : List ℕ) : Bool :=
  L.all fun i => Nat.blt i coreProgram.length &&
    (calleesR i).all fun g => Nat.blt 0 g && (Data.calleesJ i).contains (g - 1)

/-- **No function of `L` is `f`, each lists only callees of `L`**, membership a bit of `Count.idxMask L`. -/
noncomputable def avoidIn (f : FnId) (L : List ℕ) : Bool :=
  L.all fun i => !Nat.beq (i + 1) f && (Data.calleesJ i).all (inMask (Count.idxMask L))

/-- `L` within `M`. -/
noncomputable def subIn (L M : List ℕ) : Bool := L.all (inMask (Count.idxMask M))

/-- The functions of indices `L`. -/
def InL (L : List ℕ) (g : FnId) : Prop := ∃ i ∈ L, i < coreProgram.length ∧ g = i + 1

theorem calleesR_eq (i : ℕ) : calleesR i = Stmt.blockCallees ((coreProgram[i]?).getD default).body := by
  rw [calleesR, Count.ownCalleesK_eq]
  change Count.blockCalleesK _ = _
  rw [Count.blockCalleesK_eq, elemR_getD, List.getD_eq_getElem?_getD]

theorem inMask_sound {L : List ℕ} {k : ℕ} (h : inMask (Count.idxMask L) k = true) : k ∈ L ∧ k < coreProgram.length := by
  simp only [inMask, Bool.and_eq_true, Nat.blt_eq] at h
  refine ⟨?_, h.2⟩
  have h1 : Nat.land (Nat.shiftRight (Count.idxMask L) k) 1 = (Count.idxMask L >>> k) % 2 := Nat.and_one_is_mod _
  have h2 := h.1
  rw [Nat.beq_eq, h1] at h2
  have ht : (Count.idxMask L).testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h2]; rfl
  rw [Count.testBit_idxMask] at ht
  exact of_decide_eq_true ht

/-- A function of a covered set calls only functions it lists. -/
theorem coverIn_sound {M : List ℕ} (hM : coverIn M = true) {i : ℕ} (hi : i ∈ M) :
    i < coreProgram.length ∧ ∀ g ∈ Stmt.blockCallees coreProgram[i]?.get!.body, 0 < g ∧ g - 1 ∈ Data.calleesJ i := by
  have h := List.all_eq_true.mp hM i hi
  simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨hlt, hc⟩ := h
  refine ⟨hlt, fun g hg => ?_⟩
  rw [calleesR_eq, List.getElem?_eq_getElem hlt, Option.getD_some] at hc
  rw [List.getElem?_eq_getElem hlt, Option.get!_some] at hg
  exact hc g hg

/-- **The functions of a set within a covered one passing the check are call-closed, and none is `f`.** -/
theorem coreProgram_avoidIn {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true)
    (hL : avoidIn f L = true) (rd : Reader) : coreProgram.EveryIn rd (fun g _ => g ≠ f) (InL L) := by
  rintro g ⟨i, hi, hlt, rfl⟩ fn hf
  rw [← coreProgram_getElem_id hlt, coreProgram_find_getElem hlt, Option.some.injEq] at hf
  subst hf
  have h := List.all_eq_true.mp hL i hi
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨hne, hcal⟩ := h
  have hne' : i + 1 ≠ f := fun e => by subst e; simp at hne
  refine ⟨fun g hg => ?_, fun _ _ _ _ _ => hne'⟩
  have hc := (coverIn_sound hM ((inMask_sound (List.all_eq_true.mp hLM i hi)).1)).2 g
    (by rw [List.getElem?_eq_getElem hlt, Option.get!_some]; exact hg)
  obtain ⟨hk, hkl⟩ := inMask_sound (hcal _ hc.2)
  exact ⟨g - 1, hk, hkl, by omega⟩

/-- **A valid tree of a function of a set passing the check has no node of `f`.** -/
theorem every_ne_of_avoid {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true)
    (hL : avoidIn f L = true) {rd : Reader} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hn : InL L t.name) : t.Every fun g _ => g ≠ f :=
  every_of_everyIn (coreProgram_avoidIn hM hLM hL rd) t hv hn

/-- **A valid tree of a function of a set passing the check is `f`'s `KECCAK`s exact**, having no node of `f`. -/
theorem keccakTokFn_avoid {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true)
    (hL : avoidIn f L = true) {rd : Reader} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hn : InL L t.name) : KeccakTokFn Tok t f :=
  (every_ne_of_avoid hM hLM hL hv hn).mono fun _ _ hg he => absurd he hg

/-- **Function `i`'s listed callees are functions of `L`.** -/
noncomputable def calleesIn (i : ℕ) (L : List ℕ) : Bool := (Data.calleesJ i).all (inMask (Count.idxMask L))

theorem calleesIn_sound {i : ℕ} {L M : List ℕ} (hM : coverIn M = true) (hiM : i ∈ M) (h : calleesIn i L = true) :
    ∀ g ∈ Stmt.blockCallees coreProgram[i]?.get!.body, InL L g := by
  intro g hg
  have hc := (coverIn_sound hM hiM).2 g hg
  obtain ⟨hk, hkl⟩ := inMask_sound (List.all_eq_true.mp h _ hc.2)
  exact ⟨g - 1, hk, hkl, by omega⟩

/-- **Function `i`'s listed callees are `f'` or functions of `L`.** -/
noncomputable def calleesInEx (i : ℕ) (f' : FnId) (L : List ℕ) : Bool :=
  (Data.calleesJ i).all fun k => Nat.beq (k + 1) f' || inMask (Count.idxMask L) k

theorem calleesInEx_sound {i : ℕ} {f' : FnId} {L M : List ℕ} (hM : coverIn M = true) (hiM : i ∈ M)
    (h : calleesInEx i f' L = true) : ∀ g ∈ Stmt.blockCallees coreProgram[i]?.get!.body, g = f' ∨ InL L g := by
  intro g hg
  have hc := (coverIn_sound hM hiM).2 g hg
  have h' := List.all_eq_true.mp h _ hc.2
  simp only [Bool.or_eq_true, Nat.beq_eq] at h'
  rcases h' with he | hm
  · exact Or.inl (by omega)
  · obtain ⟨hk, hkl⟩ := inMask_sound hm
    exact Or.inr ⟨g - 1, hk, hkl, by omega⟩

/-- **A node's callees, of functions of a set passing the check, have no node of `f`.** -/
theorem everyKids_ne_of_avoid {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true)
    (hL : avoidIn f L = true) {rd : Reader} {g : FnId} {fn : Fn}
    (hf : coreProgram.find? g = some fn) (hc : ∀ g' ∈ Stmt.blockCallees fn.body, InL L g') {σ : Val}
    {bufs : List ℕ} {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node g σ bufs ks).Valid coreProgram rd args rets) :
    Memory.Tree.EveryKids (fun g _ => g ≠ f) ks := by
  obtain ⟨fn', hf', -, es, vs, hw, -, -, hk⟩ := hv
  rw [hf] at hf'
  cases hf'
  exact everyKids_of_everyIn (coreProgram_avoidIn hM hLM hL rd) ks σ (calls es) hk fun c hc' =>
    hc c.f (walk_callees (σ := σ) fn.body (by rw [hw]; exact hc'))

/-- Callees of functions of a set passing the check or of `f'`, those of `f'` exact given the tokens: their trees
are `f`'s `KECCAK`s exact. -/
theorem everyKids_tok_except {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true)
    (hL : avoidIn f L = true) {f' : FnId} {rd : Reader} {σ : Val} :
    ∀ (cs : List Call) (ks : List Memory.Tree), Memory.Tree.KidsValid coreProgram rd σ cs ks →
      (∀ c ∈ cs, c.f = f' ∨ InL L c.f) →
      (∀ k ∈ ks, k.name = f' → (∃ a r, k.Valid coreProgram rd a r) → KeccakTokFn Tok k f) →
      Memory.Tree.EveryKids (fun g σ => g = f → ∀ rd, Tok rd σ → KeccakExactAt coreProgram rd g σ) ks
  | [], [], _, _, _ => by rw [Memory.Tree.EveryKids]; trivial
  | c :: cs, k :: ks, ⟨hn, hc, hks⟩, hC, hK => by
    rw [Memory.Tree.EveryKids]
    refine ⟨?_, everyKids_tok_except hM hLM hL cs ks hks (fun c' h => hC c' (List.mem_cons_of_mem _ h))
      fun k' h => hK k' (List.mem_cons_of_mem _ h)⟩
    by_cases ht : c.taken = true
    · rw [ite_eq_left ht] at hc
      rcases hC c List.mem_cons_self with he | hin
      · exact hK k List.mem_cons_self (hn.trans he) ⟨_, _, hc⟩
      · exact keccakTokFn_avoid hM hLM hL hc (hn ▸ hin)
    · rw [ite_eq_right ht] at hc
      obtain ⟨⟨_, _, rfl⟩, -⟩ := hc
      exact Memory.Tree.every_phantom
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

/-- **A node not of `f`, its callees of a set passing the check or `f'`**, those of `f'` exact given the tokens:
`f`'s `KECCAK`s exact given the tokens. -/
theorem keccakTokFn_node_except {L M : List ℕ} (hM : coverIn M = true) (hLM : subIn L M = true)
    (hL : avoidIn f L = true) {f' g : FnId} {fn : Fn} (hf : coreProgram.find? g = some fn) (hg : g ≠ f)
    (hc : ∀ g' ∈ Stmt.blockCallees fn.body, g' = f' ∨ InL L g') {rd : Reader} {σ : Val} {bufs : List ℕ}
    {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node g σ bufs ks).Valid coreProgram rd args rets)
    (hK : ∀ k ∈ ks, k.name = f' → (∃ a r, k.Valid coreProgram rd a r) → KeccakTokFn Tok k f) :
    KeccakTokFn Tok (Memory.Tree.node g σ bufs ks) f := by
  obtain ⟨fn', hf', -, es, vs, hw, -, -, hk⟩ := hv
  rw [hf] at hf'
  cases hf'
  exact Memory.Tree.every_node.mpr ⟨fun he => absurd he hg, everyKids_tok_except hM hLM hL (calls es) ks hk
    (fun c hc' => hc c.f (walk_callees (σ := σ) fn.body (by rw [hw]; exact hc'))) hK⟩

end
end LeanVM.Guest.B1
