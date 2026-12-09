/-
  LeanVM.Guest.B1.Gkr.GlKS

  Every node of a radix-four layer's re-chosen tree is decorated on its own over a heap holding the Spec's states at
  its slots and round records.
-/

module

public import LeanVM.Guest.B1.Gkr.GlKSData
public import LeanVM.Guest.B1.Gkr.GlKSSpec
public import LeanVM.Guest.B1.VerifySub.FamKinds
import LeanVM.Guest.Bridge.Pair
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# A radix-four layer's tree, node by node

Layer `j = 4m + p` at the parity `o` reads slot `k = j + 1 - o` (its token at `.n 14`), runs its combiner and `2p`
head rounds from the slot's state, stores the last token in record `0`, runs its loop over records `0 .. m`, loads
record `m`'s token, runs its `2 - o` tail rounds, the children's three blocks and the second squeeze, and stores the
last token in slot `k + 1`. An iteration at `y = g^i` loads record `i`'s token, runs eight rounds and stores the last
in record `i + 1`. Over a heap holding the Spec's states there (`gkSlotS`, `gkRecS`), each node re-chosen as `gkU`,
`gkNu` say is decorated on its own (`NodeKH`): its chains from those states, their kept challenges (the combiner,
pinned by `glQ`, and the rounds' and the children's last two, read from the next point row) the Spec's.

* `nodeKH_chains`: a node whose chains decorate it, its token loads at their states.
* `gl_nodeKH`, `glLoop_nodeKH`: a layer's node and an iteration's.
* `glLoop_every`, `gl_everyKH`: the loop's tree and the layer's.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1.VerifySub (chainOuts chainLast chainOuts_append chainOuts_length)

@[expose] public section

/-! ## A node decorated by its chains -/

/-- **A node decorated by its chains over a heap**: `KNode` on a decoration of its chains from `Sch`, their tokens
distinct, no token parameter, return or copy, each token load's state the heap's at its cell. -/
theorem nodeKH_chains {H : K → KeccakState} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {σ : Val} {Sch : ℕ → KeccakState} {cs : List (List PermSpec)}
    (hK : ∀ sp, ChainsSp sp σ Sch cs → KNode coreProgram guestTk f σ sp []) (hnd : (chainsToks cs).Nodup)
    (hpar : ∀ v ∈ fn.params, guestTk f v = false) (hcp : tokCopies (guestTk f) fn.body = [])
    {L : List (V × V × ℕ)} (hL : tokLoads (guestTk f) fn.body = L)
    (hret : ∀ es vs, walk σ fn.body = .ret es vs → vs = [])
    (hld : ∀ q ∈ L, chainsSpOf σ Sch cs (fun _ => zeroState) q.1 =
      H ((σ q.2.1).limb 0 * addressOfIndex q.2.2)) :
    NodeKH coreProgram guestTk H f σ := by
  refine ⟨chainsSpOf σ Sch cs fun _ => zeroState, hK _ (chainsSp_of _ hnd), fun fn' es vs hf' hw => ?_⟩
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  refine ⟨hpar, fun p hp => absurd (hret es vs hw ▸ hp) List.not_mem_nil, fun x y hx ht => ?_,
    fun x p off hx ht => hld _ (hL ▸ mem_tokLoads hw hx ht)⟩
  have := mem_tokCopies hw hx ht
  rw [hcp] at this
  exact absurd this List.not_mem_nil

/-! ## Words and blocks -/

theorem spine_holds {rd : Reader} {σ : Val} {body : List Stmt} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) : ∀ a ∈ Bridge.spine body, a.Holds rd σ :=
  fun a ha => hes (.atom a) (Bridge.spine_on_path body hw a ha)

theorem flatten_drop_four : ∀ (cs : List (List E)) (n : ℕ), (∀ c ∈ cs, c.length = 4) →
    cs.flatten.drop (4 * n) = (cs.drop n).flatten
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | c :: cs, n + 1, h => by
    rw [List.flatten_cons, show 4 * (n + 1) = c.length + 4 * n by rw [h c List.mem_cons_self]; ring,
      List.drop_append, List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
      flatten_drop_four cs n fun c' hc => h c' (List.mem_cons_of_mem _ hc), List.drop_succ_cons]

variable {s : Fs} {st : GkrState} {D : GkStepD}

theorem gkXs_length (h : D.Ok s st 2) : D.xs.length = 4 * D.cs.length + 12 := by
  obtain ⟨-, h4, h0, h1, h2, -⟩ := h
  simp [GkStepD.xs, flatten_length_four h4, h0, h1, h2]

/-- **Round `n`'s words**: four at `4n` of a step's words. -/
theorem gkBlk_cs (h : D.Ok s st 2) {n : ℕ} (hn : n < D.cs.length) :
    (D.xs.drop (4 * n)).take 4 = D.cs[n] := by
  obtain ⟨-, h4, -⟩ := h
  rw [GkStepD.xs, List.drop_append_of_le_length (by rw [flatten_length_four h4]; omega),
    flatten_drop_four _ _ h4, List.drop_eq_getElem_cons hn, List.flatten_cons, List.append_assoc,
    List.take_left' (h4 _ (List.getElem_mem hn))]

/-- **The children's words**: block `b` past the rounds'. -/
theorem gkBlk_ch (h : D.Ok s st 2) {b : ℕ} (hb : b < 3) :
    (D.xs.drop (4 * (D.cs.length + b))).take 4 = [D.ch0, D.ch1, D.ch2].getD b [] := by
  obtain ⟨-, h4, h0, h1, h2, -⟩ := h
  have h0' : D.ch0.length = 4 := by rw [h0]; rfl
  have h1' : D.ch1.length = 4 := by rw [h1]; rfl
  have h2' : D.ch2.length = 4 := by rw [h2]; rfl
  rw [GkStepD.xs, List.drop_append, List.drop_of_length_le (by rw [flatten_length_four h4]; omega),
    List.nil_append, flatten_length_four h4, show 4 * (D.cs.length + b) - 4 * D.cs.length = 4 * b by omega]
  interval_cases b
  · rw [Nat.mul_zero, List.drop_zero, List.take_left' h0']
    rfl
  · rw [Nat.mul_one, List.drop_left' h0', List.take_left' h1']
    rfl
  · rw [← List.append_assoc, show 4 * 2 = (D.ch0 ++ D.ch1).length by simp [h0', h1'], List.drop_left' rfl,
      List.take_of_length_le (by omega)]
    rfl

/-- **The scalars of a permutation `cellsAt` block `n`'s cursor**: the block's words, observed. -/
theorem pend_blk {sp : List Atom} {rd : Reader} {σ : Val} (hA : ∀ a ∈ sp, a.Holds rd σ) {ptr : V} {base : ℕ}
    {p : PermSpec} (hc : cellsAt sp ptr base p = true) {cur : E} (hwd : ReadsAt rd cur D.xs) (hok : D.Ok s st 2)
    {n : ℕ} (hn : n < D.cs.length + 3) (hptr : σ ptr * gen ^ base = cur * gen ^ (4 * n)) :
    p.pend σ = gkObs ((D.xs.drop (4 * n)).take 4) := by
  have hl := gkXs_length hok
  have hr := readsAt_seg hwd (a := 4 * n) (by omega) 4
  rw [← hptr] at hr
  rw [pend_of_cellsAt hc hA hr (by simp; omega), List.take_take, Nat.min_self]
  rfl

/-- A loaded word of a run in memory: the load at `a + k` through `q`, the run at `q·g^a`. -/
theorem load_of_readsAt {rd : Reader} {q : E} {a : ℕ} {ws : List E} (hr : ReadsAt rd (q * gen ^ a) ws) {k : ℕ}
    (hk : k < ws.length) {w : E} (hw : LoadHolds rd q (a + k) w) : w = ws.getD k 0 := by
  rw [List.getD_eq_getElem _ _ hk]
  exact loadHolds_unique hw ((loadHolds_mul_gen_pow _ _ _ _ _).mp (hr k hk))

/-- A chain's list equals a list of the same length agreeing at each position. -/
theorem map_pend_eq {σ : Val} {ps : List PermSpec} {Ps : List (List (E × ℕ))} (hl : ps.length = Ps.length)
    (h : ∀ r < ps.length, (ps.getD r psDflt).pend σ = Ps.getD r []) : ps.map (PermSpec.pend σ) = Ps :=
  List.ext_getElem (by simp [hl]) fun r h1 h2 => by
    have := h r (by simpa using h1)
    rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getD_eq_getElem _ _ h2] at this
    simpa using this

theorem getD_of_getElem? {ps : List PermSpec} {r : ℕ} {p : PermSpec} (h : ps[r]? = some p) :
    ps.getD r psDflt = p := by
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some]

theorem lt_of_getElem? {ps : List PermSpec} {r : ℕ} {p : PermSpec} (h : ps[r]? = some p) : r < ps.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-! ## The re-choice at a member -/

theorem gkU_layer {p o : ℕ} (hp : p < 4) (ho : o < 2) : gkU (glLayerName p o) = glU p o := by
  have hi := glIdx_name (p + 4 * o) (by omega)
  rw [show (p + 4 * o) % 4 = p by omega, show (p + 4 * o) / 4 = o by omega] at hi
  simp only [gkU, (glOk hp ho).nvbg, ↓reduceIte, hi, glU]

theorem gkNu_layer {S : KeccakState} {xs : List E} {sh p o : ℕ} (hp : p < 4) (ho : o < 2) :
    gkNu S xs sh (glLayerName p o) = fun σ => specOut σ (fun k => if k = 0 then
      gkSlotS S xs sh (logG (σ (.n 4)) + 1 - sh) else gkRecS S xs sh (logG (σ (.n 4))) (logG (σ (.n 3))))
      (glChains (p + 4 * o)) := by
  have hi := glIdx_name (p + 4 * o) (by omega)
  rw [show (p + 4 * o) % 4 = p by omega, show (p + 4 * o) / 4 = o by omega] at hi
  funext σ
  simp only [gkNu, (glOk hp ho).nvbg, ↓reduceIte, hi]

theorem gkU_loop {p o : ℕ} (hp : p < 4) (ho : o < 2) : gkU (glLoopName p o) = glLU p o := by
  have hi := glLoopIdx_name (p + 4 * o) (by omega)
  rw [show (p + 4 * o) % 4 = p by omega, show (p + 4 * o) / 4 = o by omega] at hi
  simp only [gkU, (glOk hp ho).nvbgL, ↓reduceIte, (glOk hp ho).idxL, hi, glLU]

theorem gkNu_loop {S : KeccakState} {xs : List E} {sh p o : ℕ} (hp : p < 4) (ho : o < 2) :
    gkNu S xs sh (glLoopName p o) = fun σ => specOut σ
      (fun _ => gkRecS S xs sh (4 * logG (σ (.n 1)) + (p + 4 * o) % 4) (logG (σ (.n 0))))
      (glLoopChains (p + 4 * o)) := by
  have hi := glLoopIdx_name (p + 4 * o) (by omega)
  rw [show (p + 4 * o) % 4 = p by omega, show (p + 4 * o) / 4 = o by omega] at hi
  funext σ
  simp only [gkNu, (glOk hp ho).nvbgL, ↓reduceIte, (glOk hp ho).idxL, hi]

theorem glKS_find {p o : ℕ} (hp : p < 4) (ho : o < 2) :
    coreProgram.find? (glLayerName p o) = some (glMemFn (p + 4 * o)) := by
  have := glMemFn_find (i := p + 4 * o) (by omega)
  rwa [show (p + 4 * o) % 4 = p by omega, show (p + 4 * o) / 4 = o by omega] at this

theorem glKSLoop_find {p o : ℕ} (hp : p < 4) (ho : o < 2) :
    coreProgram.find? (glLoopName p o) = some (glLoopMemFn (p + 4 * o)) := by
  have := glLoopMemFn_find (i := p + 4 * o) (by omega)
  rwa [show (p + 4 * o) % 4 = p by omega, show (p + 4 * o) / 4 = o by omega] at this

theorem glMem_name {p o : ℕ} (hp : p < 4) (ho : o < 2) :
    (glMem (p + 4 * o)).f = glLayerName p o ∧ (glLoopMem (p + 4 * o)).f = glLoopName p o := by
  have := glMem_f (p + 4 * o) (by omega)
  rwa [show (p + 4 * o) % 4 = p by omega, show (p + 4 * o) / 4 = o by omega] at this

/-- A message of a member's chain is kept by the re-choice. -/
theorem pend_reout {U : FnId → List V} {ν : FnId → Val → V → E} {g : FnId} {σ : Val}
    {cs : List (List PermSpec)} (hok : dataOk cs (U g) = true) {ps : List PermSpec} (hps : ps ∈ cs) :
    ps.map (PermSpec.pend (reoutVal U ν g σ)) = ps.map (PermSpec.pend σ) :=
  List.map_congr_left fun q hq => List.map_congr_left fun c hc => by
    rw [reoutVal_eq (keep_of_dataOk hok (List.mem_flatten.mpr ⟨ps, hps, hq⟩)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨c, hc, List.mem_cons_self⟩)))))]

theorem getD_append_lt {α : Type} {A B : List α} {d : α} {r : ℕ} (h : r < A.length) :
    (A ++ B).getD r d = A.getD r d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_ge {α : Type} {A B : List α} {d : α} {r : ℕ} (h : A.length ≤ r) :
    (A ++ B).getD r d = B.getD (r - A.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

/-! ## The Spec's chains of a layer -/

theorem chainLast_append' : ∀ (S : KeccakState) (A B : List (List (E × ℕ))),
    chainLast S (A ++ B) = chainLast (chainLast S A) B
  | _, [], _ => rfl
  | S, P :: A, B => by rw [List.cons_append, chainLast_cons, chainLast_cons, chainLast_append']

/-- **The first chain's states**: the combiner's, then the head's rounds'. -/
theorem gk_chain0 (hp : s.pend = []) (n : ℕ) :
    chainOuts s.state ([] :: (D.cs.take n).map gkObs) = s.perm :: (gkOuts s D).take n := by
  rw [chainOuts, ← fs_eta_nil hp, List.map_take, chainOuts_take]
  rfl

/-- **The second chain's states**: the rounds' from `a` on, then the children's and the second squeeze's. -/
theorem gk_chain1 (a : ℕ) :
    chainOuts (chainLast s.perm ((D.cs.take a).map gkObs))
        ((D.cs.drop a).map gkObs ++ [gkObs D.ch0, gkObs D.ch1, gkObs D.ch2, []]) =
      (gkOuts s D).drop a ++ gkKids s D := by
  rw [chainOuts_append, List.map_take, List.map_drop, chainOuts_drop, ← chainLast_append', List.take_append_drop]
  rfl

/-- **The second chain's end** is the last child's state. -/
theorem gk_chain1_last (a : ℕ) :
    chainLast (chainLast s.perm ((D.cs.take a).map gkObs))
        ((D.cs.drop a).map gkObs ++ [gkObs D.ch0, gkObs D.ch1, gkObs D.ch2, []]) = gkK4 s D := by
  rw [List.map_take, List.map_drop, chainLast_append', ← chainLast_append' s.perm, List.take_append_drop]
  rfl

/-- **Eight rounds' states** from record `y`'s: the chain's from `a` on. -/
theorem gk_chainL (a n : ℕ) :
    chainOuts (chainLast s.perm ((D.cs.take a).map gkObs)) (((D.cs.drop a).take n).map gkObs) =
      ((gkOuts s D).drop a).take n := by
  simp only [List.map_take, List.map_drop]
  rw [chainOuts_take, chainOuts_drop]
  rfl

theorem gk_chainL_last (a n : ℕ) :
    chainLast (chainLast s.perm ((D.cs.take a).map gkObs)) (((D.cs.drop a).take n).map gkObs) =
      chainLast s.perm ((D.cs.take (a + n)).map gkObs) := by
  rw [← chainLast_append', ← List.map_append, ← List.take_add]

/-- A layer's record state, as a chain's end. -/
theorem gkRecS_eq {S : KeccakState} {xs : List E} {o j : ℕ}
    (h : (gkD S xs o (j + 1 - o)).Ok (gkSl S xs o (j + 1 - o)).1 (gkSl S xs o (j + 1 - o)).2.1 2) (y : ℕ) :
    gkRecS S xs o j y = chainLast (gkSl S xs o (j + 1 - o)).1.perm
      (((gkD S xs o (j + 1 - o)).cs.take (2 * (j % 4) + 8 * y)).map gkObs) :=
  gkRunL_state h _

/-! ## Facts of a node's chains -/

theorem lastTok_spec {ps : List PermSpec} (h : ps ≠ []) : ps.getLast?.map PermSpec.t' = some (lastTok ps) := by
  rw [lastTok, List.getLast?_eq_some_getLast h]
  rfl

theorem chainsSp_headTok {sp : V → KeccakState} {σ : Val} {Sch : ℕ → KeccakState} {cs : List (List PermSpec)}
    (hsp : ChainsSp sp σ Sch cs) {k : ℕ} (hk : k < cs.length) (hne : cs.getD k [] ≠ []) :
    sp ((cs.getD k []).getD 0 psDflt).tok = Sch k := by
  have e : cs.getD k [] = cs[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  refine (hsp k hk).1 _ ?_
  rw [← e]
  obtain ⟨q, l, hq⟩ := List.exists_cons_of_ne_nil hne
  rw [hq]
  rfl

theorem chainsSp_lastTok {sp : V → KeccakState} {σ : Val} {Sch : ℕ → KeccakState} {cs : List (List PermSpec)}
    (hsp : ChainsSp sp σ Sch cs) {k : ℕ} (hk : k < cs.length) (hne : cs.getD k [] ≠ []) :
    sp (lastTok (cs.getD k [])) = chainLast (Sch k) ((cs.getD k []).map (PermSpec.pend σ)) := by
  rw [chainsSp_lastE hsp hk (lastTok_spec hne), chainEndState_eq]

theorem getD_take_lt {α : Type} {L : List α} {d : α} {n r : ℕ} (h : r < n) : (L.take n).getD r d = L.getD r d := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_drop' {α : Type} {L : List α} {d : α} {a r : ℕ} : (L.drop a).getD r d = L.getD (a + r) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_map_obs {L : List (List E)} {r : ℕ} (h : r < L.length) : (L.map gkObs).getD r [] = gkObs L[r] := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]

theorem getD_mem_of_lt {cs : List (List PermSpec)} {k : ℕ} (h : k < cs.length) : cs.getD k [] ∈ cs := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem getD_map_chOf {L : List KeccakState} {r : ℕ} (h : r < L.length) :
    (L.map challengeOf).getD r 0 = challengeOf (L.getD r default) := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]

/-! ## A layer's node -/

/-- **A layer's kept chain cells hold the Spec's words**: the combiner the slot's challenge, the rounds' and the
children's last two the next point's. -/
theorem gl_pin {p o m : ℕ} (hp4 : p < 4) (ho : o < 2) (hok : D.Ok s st 2)
    (hL : D.cs.length = 2 * p + 8 * m + 2 - o) (hpend : s.pend = []) {σ : Val} {Sch : ℕ → KeccakState}
    (hS0 : Sch 0 = s.state) (hS1 : Sch 1 = chainLast s.perm ((D.cs.take (2 * p + 8 * m)).map gkObs))
    (hc0 : (glC0 p o).map (PermSpec.pend σ) = [] :: (D.cs.take (2 * p)).map gkObs)
    (hc1 : (glC1 p o).map (PermSpec.pend σ) =
      (D.cs.drop (2 * p + 8 * m)).map gkObs ++ [gkObs D.ch0, gkObs D.ch1, gkObs D.ch2, []])
    (h20 : σ (.n 20) = challengeOf s.perm)
    (hhead : ∀ r < 2 * p, σ ((glC0 p o).getD (r + 1) psDflt).c = (D.st' s st 2).point.getD (2 + r) 0)
    (htail : ∀ r < 2 - o,
      σ ((glC1 p o).getD r psDflt).c = (D.st' s st 2).point.getD (2 + (2 * p + 8 * m + r)) 0)
    (hy0 : σ ((glC1 p o).getD (4 - o) psDflt).c = (D.st' s st 2).point.getD 0 0)
    (hy1 : σ ((glC1 p o).getD (5 - o) psDflt).c = (D.st' s st 2).point.getD 1 0) :
    ∀ q ∈ specWords σ Sch (glChains (p + 4 * o)), q.1 ∉ glU p o → σ q.1 = q.2 := by
  have ok := glOk hp4 ho
  have hpt := (gkStep_kids hok).1
  have hOl : (gkOuts s D).length = D.cs.length := gkOuts_length
  intro q hq hu
  obtain ⟨k, ps, hk, r, pp, hr, hq⟩ := mem_specWords hq
  have hkl : k < (glChains (p + 4 * o)).length := (List.getElem?_eq_some_iff.mp hk).1
  rw [ok.len] at hkl
  have hps : ps ∈ glChains (p + 4 * o) := List.mem_of_getElem? hk
  have hpp : pp ∈ (glChains (p + 4 * o)).flatten := List.mem_flatten.mpr ⟨ps, hps, List.mem_of_getElem? hr⟩
  have hrl := lt_of_getElem? hr
  have hpg := getD_of_getElem? hr
  have hpsk : ps = (glChains (p + 4 * o)).getD k [] := by
    rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
  rcases hq with rfl | rfl
  swap
  · exact absurd (ok.ds pp hpp) hu
  simp only at hu ⊢
  interval_cases k
  · -- the combiner and the head's rounds
    have e : ps = glC0 p o := hpsk
    subst e
    rw [hc0, hS0, gk_chain0 hpend]
    rcases r with _ | r
    · rw [← hpg, ok.lam, h20, List.getD_cons_zero]
    · have hr' : r < 2 * p := by have := ok.len0; omega
      rw [List.getD_cons_succ, ← hpg, hhead r hr', getD_take_lt hr', hpt, getD_append_ge (by simp),
        show 2 + r - [challengeOf (gkK3 s D), challengeOf (gkK4 s D)].length = r by simp,
        getD_map_chOf (by omega)]
  · -- the tail's rounds, the children, the second squeeze
    have e : ps = glC1 p o := hpsk
    subst e
    have hl1 := ok.len1
    have hdl : ((gkOuts s D).drop (2 * p + 8 * m)).length = 2 - o := by simp [hOl]; omega
    rw [hc1, hS1, gk_chain1, gkKids_eq]
    rcases (by omega : r < 2 - o ∨ r = 2 - o ∨ r = 3 - o ∨ r = 4 - o ∨ r = 5 - o) with h | rfl | rfl | rfl | rfl
    · rw [getD_append_lt (by omega), getD_drop', ← hpg, htail r h, hpt, getD_append_ge (by simp),
        show 2 + (2 * p + 8 * m + r) - [challengeOf (gkK3 s D), challengeOf (gkK4 s D)].length =
          2 * p + 8 * m + r by simp, getD_map_chOf (by omega)]
    · exact absurd (hpg ▸ ok.re2) hu
    · exact absurd (hpg ▸ ok.re3) hu
    · rw [getD_append_ge (by omega), hdl, show 4 - o - (2 - o) = 2 by omega, ← hpg, hy0, hpt,
        getD_append_lt (by simp)]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
    · rw [getD_append_ge (by omega), hdl, show 5 - o - (2 - o) = 3 by omega, ← hpg, hy1, hpt,
        getD_append_lt (by simp)]
      simp only [List.getD_cons_zero, List.getD_cons_succ]

/-- A cell kept by the re-choice. -/
theorem reoutVal_keep {U : FnId → List V} {ν : FnId → Val → V → E} {g : FnId} {σ : Val} {u : List V}
    (hU : U g = u) {v : V} (hv : v ∉ u) : reoutVal U ν g σ v = σ v :=
  reoutVal_eq (by rw [hU]; exact hv)

/-- **A layer's pointers**: its slot, the slot's cursor, the point row, its first record. -/
theorem gl_ptrs {p o m j : ℕ} (hp4 : p < 4) (ho : o < 2) {rd : Reader} {σ : Val} {es : List Memory.Ev}
    {vs : List V} (hw : walk σ (glMemFn (p + 4 * o)).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ)
    {layers rounds pts cur gmu tabs stream : E}
    (hpar : (glMemFn (p + 4 * o)).params.map σ =
      [layers, rounds, pts, gen ^ m, gen ^ j, gen ^ (2 - o), gmu, tabs, stream])
    {tl : ℕ → E} {vals : List E} {P : ℕ} (hvlen : vals.length = 3)
    (hslot : ReadsAt rd (layers * gen ^ (6 * (2 * j + 2 - o))) ([tl (2 * j + 2 - o), cur] ++ vals ++ [gen ^ (3 * P)])) :
    σ (.n 14) = layers * gen ^ (6 * (2 * j + 2 - o)) ∧ σ (.n 16) = cur ∧
      σ (.n 35) = pts * gen ^ (40 * (j + 1)) ∧ σ (.n 36) = rounds * gen ^ (3 * P) := by
  have ok := glOk hp4 ho
  have A1 : ∀ a ∈ glPre, a.Holds rd σ := fun a ha =>
    spine_holds hw hes a (ok.atoms a (List.mem_append_left _ ha))
  rw [ok.params] at hpar
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hpar
  obtain ⟨p0, p1, p2, -, p4, p5, -, -, -⟩ := hpar
  obtain ⟨v0, v1, v2, hv⟩ := tb_list3_eq hvlen
  rw [hv] at hslot
  -- the slot, its cursor, the point row, the first record
  have m9 : σ (.n 9) = σ (.n 4) * σ (.n 4) := A1 (.mul (.n 9) (.n 4) (.n 4)) (by simp [glPre])
  have m10 : σ (.n 10) = σ (.n 9) * σ (.n 5) := A1 (.mul (.n 10) (.n 9) (.n 5)) (by simp [glPre])
  have m11 : σ (.n 11) = σ (.n 10) * σ (.n 10) := A1 (.mul (.n 11) (.n 10) (.n 10)) (by simp [glPre])
  have m12 : σ (.n 12) = σ (.n 11) * σ (.n 10) := A1 (.mul (.n 12) (.n 11) (.n 10)) (by simp [glPre])
  have m13 : σ (.n 13) = σ (.n 12) * σ (.n 12) := A1 (.mul (.n 13) (.n 12) (.n 12)) (by simp [glPre])
  have m14 : σ (.n 14) = σ (.n 0) * σ (.n 13) := A1 (.mul (.n 14) (.n 0) (.n 13)) (by simp [glPre])
  have h14 : σ (.n 14) = layers * gen ^ (6 * (2 * j + 2 - o)) := by
    rw [m14, m13, m12, m11, m10, m9, p0, p4, p5, show 6 * (2 * j + 2 - o) = 12 * j + 6 * (2 - o) by omega]
    ring
  have l16 : LoadHolds rd (σ (.n 14)) 1 (σ (.n 16)) := A1 (.load (.n 16) (.n 14) 1) (by simp [glPre])
  have l26 : LoadHolds rd (σ (.n 14)) 5 (σ (.n 26)) := A1 (.load (.n 26) (.n 14) 5) (by simp [glPre])
  rw [h14] at l16 l26
  have h16 : σ (.n 16) = cur := loadHolds_unique l16 (by simpa using hslot 1 (by simp))
  have h26 : σ (.n 26) = gen ^ (3 * P) := loadHolds_unique l26 (by simpa using hslot 5 (by simp))
  have c27 : σ (.n 27) = word 2 0 := A1 (.const (.n 27) (word 2 0)) (by simp [glPre])
  have m28 : σ (.n 28) = σ (.n 4) * σ (.n 27) := A1 (.mul (.n 28) (.n 4) (.n 27)) (by simp [glPre])
  have m29 : σ (.n 29) = σ (.n 28) * σ (.n 28) := A1 (.mul (.n 29) (.n 28) (.n 28)) (by simp [glPre])
  have m30 : σ (.n 30) = σ (.n 29) * σ (.n 29) := A1 (.mul (.n 30) (.n 29) (.n 29)) (by simp [glPre])
  have m31 : σ (.n 31) = σ (.n 30) * σ (.n 28) := A1 (.mul (.n 31) (.n 30) (.n 28)) (by simp [glPre])
  have m32 : σ (.n 32) = σ (.n 31) * σ (.n 31) := A1 (.mul (.n 32) (.n 31) (.n 31)) (by simp [glPre])
  have m33 : σ (.n 33) = σ (.n 32) * σ (.n 32) := A1 (.mul (.n 33) (.n 32) (.n 32)) (by simp [glPre])
  have m34 : σ (.n 34) = σ (.n 33) * σ (.n 33) := A1 (.mul (.n 34) (.n 33) (.n 33)) (by simp [glPre])
  have m35 : σ (.n 35) = σ (.n 2) * σ (.n 34) := A1 (.mul (.n 35) (.n 2) (.n 34)) (by simp [glPre])
  have m36 : σ (.n 36) = σ (.n 1) * σ (.n 26) := A1 (.mul (.n 36) (.n 1) (.n 26)) (by simp [glPre])
  have h35 : σ (.n 35) = pts * gen ^ (40 * (j + 1)) := by
    rw [m35, m34, m33, m32, m31, m30, m29, m28, c27, B1.word_gen, p2, p4]
    ring
  exact ⟨h14, h16, h35, by rw [m36, p1, h26]⟩

/-- **A layer's node, re-chosen, is decorated on its own** over a heap holding the Spec's states at its slots and its
first and last records: layer `j = 4m + p` at the parity `o`, its memory `GlM`, its slot's sponge with nothing
waiting, its combiner pinned (`glQ`). -/
theorem gl_nodeKH {S : KeccakState} {xs : List E} {p o m j : ℕ} (hp4 : p < 4) (ho : o < 2)
    (hjp : j = 4 * m + p) (hj : j < 2 ^ 30) {rd : Reader} {layers rounds pts cur gmu tabs stream : E}
    {tl tr : ℕ → E}
    (hM : GlM rd o j layers rounds pts cur (gkSl S xs o (j + 1 - o)).1 (gkSl S xs o (j + 1 - o)).2.1
      (gkD S xs o (j + 1 - o)) (gkPos o (j + 1 - o)) tl tr)
    (hpend : (gkSl S xs o (j + 1 - o)).1.pend = []) {H : K → KeccakState}
    (hH0 : H (gkSlotCell layers o (j + 1 - o)) = gkSlotS S xs o (j + 1 - o))
    (hHr0 : H (gkRecCell rounds o j 0) = gkRecS S xs o j 0)
    (hHrm : H (gkRecCell rounds o j m) = gkRecS S xs o j m)
    (hH1 : H (gkSlotCell layers o (j + 2 - o)) = gkSlotS S xs o (j + 2 - o))
    {σ : Val} {es : List Memory.Ev} {vs : List V} (hw : walk σ (glMemFn (p + 4 * o)).body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ)
    (hpar : (glMemFn (p + 4 * o)).params.map σ =
      [layers, rounds, pts, gen ^ m, gen ^ j, gen ^ (2 - o), gmu, tabs, stream])
    (hQ : glQ S xs o (glLayerName p o) σ) :
    NodeKH coreProgram guestTk H (glLayerName p o) (reoutVal gkU (gkNu S xs o) (glLayerName p o) σ) := by
  have ok := glOk hp4 ho
  have hjp4 : j % 4 = p := by omega
  have SA : ∀ a ∈ glSp p o, a.Holds rd σ := fun a ha => spine_holds hw hes a ha
  have A2 : ∀ a ∈ (glVars p).atoms p, a.Holds rd σ := fun a ha =>
    SA a (ok.atoms a (List.mem_append_right _ ha))
  have hpar0 := hpar
  rw [ok.params] at hpar
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hpar
  obtain ⟨p0, p1, p2, p3, p4, p5, -, -, -⟩ := hpar
  have hlogj : logG (σ (.n 4)) = j := by rw [p4]; exact logG_gen_pow (by omega)
  have hlogm : logG (σ (.n 3)) = m := by rw [p3]; exact logG_gen_pow (by omega)
  have h20 : σ (.n 20) = challengeOf (gkSl S xs o (j + 1 - o)).1.perm := by
    rw [hQ p hp4 o ho rfl, hlogj]
    rfl
  obtain ⟨hok, hplen, hvlen, hslot, -, hnrow, -, hwords, hrecs, -⟩ := hM
  have hrec := gkRecS_eq (S := S) (xs := xs) (o := o) (j := j) hok
  rw [hjp4] at hrec
  have hnext : gkSlotS S xs o (j + 2 - o) =
      ((gkD S xs o (j + 1 - o)).s' (gkSl S xs o (j + 1 - o)).1 (gkSl S xs o (j + 1 - o)).2.1 2).state := by
    rw [show j + 2 - o = j + 1 - o + 1 by omega]
    rfl
  set s := (gkSl S xs o (j + 1 - o)).1 with hs
  set st := (gkSl S xs o (j + 1 - o)).2.1 with hst
  set D := gkD S xs o (j + 1 - o) with hD
  have hL : D.cs.length = 2 * p + 8 * m + 2 - o := by rw [hok.1, hplen]; omega
  obtain ⟨h14, h16, h35, h36⟩ := gl_ptrs hp4 ho hw hes hpar0 hvlen hslot
  -- record `m`, the tail's challenge row
  have mul2 : ∀ d a b : ℕ, Atom.mul (.n d) (.n a) (.n b) ∈ (glVars p).atoms p →
      σ (.n d) = σ (.n a) * σ (.n b) := fun d a b h => A2 _ h
  have ma := mul2 (glVars p).a 3 3 (by simp [GlVars.atoms])
  have mb := mul2 (glVars p).b (glVars p).a 3 (by simp [GlVars.atoms])
  have mlp := mul2 (glVars p).lp 36 (glVars p).b (by simp [GlVars.atoms])
  have mc := mul2 (glVars p).c 3 3 (by simp [GlVars.atoms])
  have md := mul2 (glVars p).d (glVars p).c (glVars p).c (by simp [GlVars.atoms])
  have me := mul2 (glVars p).e (glVars p).d (glVars p).d (by simp [GlVars.atoms])
  have ckv : σ (.n (glVars p).kv) = word (2 ^ (42 + 2 * p)) 0 :=
    A2 (.const (.n (glVars p).kv) (word (2 ^ (42 + 2 * p)) 0)) (by simp [GlVars.atoms])
  have mf := mul2 (glVars p).f 35 (glVars p).kv (by simp [GlVars.atoms])
  have mtr := mul2 (glVars p).tr (glVars p).f (glVars p).e (by simp [GlVars.atoms])
  have ltc : LoadHolds rd (σ (.n (glVars p).lp)) 1 (σ (.n (glVars p).tc)) :=
    A2 (.load (.n (glVars p).tc) (.n (glVars p).lp) 1) (by simp [GlVars.atoms])
  have hlp : σ (.n (glVars p).lp) = rounds * gen ^ (3 * (gkPos o (j + 1 - o) + m)) := by
    rw [mlp, mb, ma, h36, p3]
    ring
  have htr : σ (.n (glVars p).tr) = pts * gen ^ (40 * (j + 1)) * gen ^ (42 + 2 * p + 8 * m) := by
    rw [mtr, mf, me, md, mc, ckv, B1.word_two_pow (by omega), h35, p3]
    ring
  have hrm := hrecs m (by omega)
  rw [hjp4] at hrm
  rw [hlp] at ltc
  have htc : σ (.n (glVars p).tc) = cur * gen ^ (4 * (2 * p + 8 * m)) :=
    loadHolds_unique ltc (by simpa using hrm 1 (by simp))
  -- the next point row and the kept challenges
  have hNR : ReadsAt rd (pts * gen ^ (40 * (j + 1)) * gen ^ 40) (D.st' s st 2).point := by
    rw [show pts * gen ^ (40 * (j + 1)) * gen ^ 40 = pts * gen ^ (40 * (j + 2)) by ring]
    exact hnrow
  have hNRl : (D.st' s st 2).point.length = 2 * p + 8 * m + 4 - o := by
    rw [gkStepD_point_length hok, hplen]
    omega
  have hhead : ∀ r < 2 * p, σ ((glC0 p o).getD (r + 1) psDflt).c = (D.st' s st 2).point.getD (2 + r) 0 :=
    fun r hr => by
      have l := loadOf_holds SA (ok.head r hr).2
      rw [h35, show 42 + r = 40 + (2 + r) by omega] at l
      exact load_of_readsAt hNR (by omega) l
  have htail : ∀ r < 2 - o,
      σ ((glC1 p o).getD r psDflt).c = (D.st' s st 2).point.getD (2 + (2 * p + 8 * m + r)) 0 := fun r hr => by
    have l := loadOf_holds SA (ok.tail r hr)
    rw [htr, loadHolds_mul_gen_pow,
      show 42 + 2 * p + 8 * m + r = 40 + (2 + (2 * p + 8 * m + r)) by omega] at l
    exact load_of_readsAt hNR (by omega) l
  have hy0 : σ ((glC1 p o).getD (4 - o) psDflt).c = (D.st' s st 2).point.getD 0 0 := by
    have l := loadOf_holds SA ok.y0
    rw [h35] at l
    exact load_of_readsAt (k := 0) hNR (by omega) l
  have hy1 : σ ((glC1 p o).getD (5 - o) psDflt).c = (D.st' s st 2).point.getD 1 0 := by
    have l := loadOf_holds SA ok.y1
    rw [h35] at l
    exact load_of_readsAt (k := 1) hNR (by omega) l
  -- the chains' scalars
  have hc0 : (glC0 p o).map (PermSpec.pend σ) = [] :: (D.cs.take (2 * p)).map gkObs := by
    refine map_pend_eq (by rw [ok.len0]; simp; omega) fun r hr => ?_
    rcases r with _ | r
    · rw [PermSpec.pend, ok.comb]
      rfl
    · have hr' : r < 2 * p := by have := ok.len0; omega
      rw [pend_blk SA (ok.head r hr').1 hwords hok (n := r) (by omega) (by rw [h16]), gkBlk_cs hok (by omega),
        List.getD_cons_succ, getD_map_obs (by simp; omega), List.getElem_take]
  have hc1 : (glC1 p o).map (PermSpec.pend σ) =
      (D.cs.drop (2 * p + 8 * m)).map gkObs ++ [gkObs D.ch0, gkObs D.ch1, gkObs D.ch2, []] := by
    have hl1 := ok.len1
    have hdl : ((D.cs.drop (2 * p + 8 * m)).map gkObs).length = 2 - o := by simp; omega
    refine map_pend_eq (by simp; omega) fun r hr => ?_
    rcases (by omega : r < 2 - o ∨ (2 - o ≤ r ∧ r < 5 - o) ∨ r = 5 - o) with h | ⟨h1, h2⟩ | rfl
    · rw [pend_blk SA (ok.cells1 r (by omega)) hwords hok (n := 2 * p + 8 * m + r) (by omega)
          (by rw [htc]; ring), gkBlk_cs hok (by omega), getD_append_lt (by omega),
        getD_map_obs (by simp; omega), List.getElem_drop]
    · rw [pend_blk SA (ok.cells1 r (by omega)) hwords hok (n := D.cs.length + (r - (2 - o))) (by omega)
          (by rw [htc, show D.cs.length + (r - (2 - o)) = 2 * p + 8 * m + r by omega]; ring),
        gkBlk_ch hok (by omega), getD_append_ge (by omega), hdl]
      have hb : r - (2 - o) < 3 := by omega
      generalize r - (2 - o) = b at hb ⊢
      interval_cases b <;> rfl
    · rw [getD_append_ge (by omega), hdl, show 5 - o - (2 - o) = 3 by omega]
      rw [PermSpec.pend, ok.ysq]
      rfl
  -- the Spec's states of the chains
  set Sch : ℕ → KeccakState := fun k => if k = 0 then gkSlotS S xs o (logG (σ (.n 4)) + 1 - o)
    else gkRecS S xs o (logG (σ (.n 4))) (logG (σ (.n 3))) with hSch
  have hS0 : Sch 0 = s.state := by simp only [hSch, ↓reduceIte, hlogj]; rfl
  have hS1 : Sch 1 = gkRecS S xs o j m := by simp only [hSch, one_ne_zero, ↓reduceIte, hlogj, hlogm]
  have hpin := gl_pin hp4 ho hok hL hpend hS0 (hS1.trans (hrec m)) hc0 hc1 h20 hhead htail hy0 hy1
  -- the re-choice
  have hU := gkU_layer hp4 ho
  have hdok : dataOk (glChains (p + 4 * o)) (gkU (glLayerName p o)) = true := by
    rw [hU]
    exact (gkU_ok.2 (p + 4 * o) (by omega)).2.2.1
  have hO := gkU_outOnly _ _ (glKS_find hp4 ho)
  set σ' := reoutVal gkU (gkNu S xs o) (glLayerName p o) σ with hσ'
  have hd : ChainsData σ' Sch (glChains (p + 4 * o)) :=
    chainsData_reoutVal hdok (fun v _ => by rw [gkNu_layer hp4 ho]) fun q hq hu => hpin q hq (by rwa [hU] at hu)
  have hq := (glMem_mem (i := p + 4 * o) (by omega)).1
  have hK : ∀ sp, ChainsSp sp σ' Sch (glChains (p + 4 * o)) →
      KNode coreProgram guestTk (glLayerName p o) σ' sp [] := fun sp hsp => by
      have := gkr_layer_knode (σ := σ') hq (gkrLayer_keep_guest _ hq) (gkrLayer_tok_guest _ hq)
        (fun _ a ha => by rw [ok.ext] at ha; exact absurd ha List.not_mem_nil) hd hsp
      rwa [(glMem_name hp4 ho).1] at this
  have hsp := chainsSp_of (σ := σ') (S := Sch) (cs := glChains (p + 4 * o)) (fun _ => zeroState) ok.nodup
  have hl2 : (glChains (p + 4 * o)).length = 2 := ok.len
  have hne0 : glC0 p o ≠ [] := fun h => by have := ok.len0; rw [h] at this; simp at this
  have hne1 : glC1 p o ≠ [] := fun h => by have := ok.len1; rw [h] at this; simp at this; omega
  have hm0 : glC0 p o ∈ glChains (p + 4 * o) := getD_mem_of_lt (by omega)
  have hm1 : glC1 p o ∈ glChains (p + 4 * o) := getD_mem_of_lt (by omega)
  have hpe0 := pend_reout (ν := gkNu S xs o) (σ := σ) hdok hm0
  have hpe1 := pend_reout (ν := gkNu S xs o) (σ := σ) hdok hm1
  have k14 : σ' (.n 14) = σ (.n 14) := reoutVal_keep hU ok.k14
  have k36 : σ' (.n 36) = σ (.n 36) := reoutVal_keep hU ok.k36
  have klp : σ' (.n (glVars p).lp) = σ (.n (glVars p).lp) := reoutVal_keep hU ok.klp
  have t0 : chainsSpOf σ' Sch (glChains (p + 4 * o)) (fun _ => zeroState) ((glC0 p o).getD 0 psDflt).tok =
      Sch 0 := chainsSp_headTok hsp (k := 0) (by omega) hne0
  have t1 : chainsSpOf σ' Sch (glChains (p + 4 * o)) (fun _ => zeroState) (lastTok (glC0 p o)) =
      chainLast (Sch 0) ((glC0 p o).map (PermSpec.pend σ')) := chainsSp_lastTok hsp (k := 0) (by omega) hne0
  have t2 : chainsSpOf σ' Sch (glChains (p + 4 * o)) (fun _ => zeroState) ((glC1 p o).getD 0 psDflt).tok =
      Sch 1 := chainsSp_headTok hsp (k := 1) (by omega) hne1
  have t3 : chainsSpOf σ' Sch (glChains (p + 4 * o)) (fun _ => zeroState) (lastTok (glC1 p o)) =
      chainLast (Sch 1) ((glC1 p o).map (PermSpec.pend σ')) := chainsSp_lastTok hsp (k := 1) (by omega) hne1
  refine nodeKH_chains (glKS_find hp4 ho) hK ok.nodup ok.ptok ok.copies ok.loads (fun es' vs' h => ?_) ?_
  · rw [walk_reout hO, ok.body, walk_flat σ [] _ ok.flat fun s hs =>
      dispOk_of_noDisp (List.all_eq_true.mp ok.noDisp s hs)] at h
    exact (Memory.Out.ret.inj h).2.symm
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · -- the slot's token
    rw [t0, hS0, k14, h14, recCell_gen_pow,
      show recCell layers (6 * (2 * j + 2 - o) + 0) = gkSlotCell layers o (j + 1 - o) by
        simp only [gkSlotCell]; congr 1; omega, hH0]
    rfl
  · -- record `0`, the first chain's end
    rw [t1, hpe0, hc0, hS0, chainLast_cons, ← fs_eta_nil hpend, k36, h36, recCell_gen_pow,
      show recCell rounds (3 * gkPos o (j + 1 - o) + 0) = gkRecCell rounds o j 0 by simp [gkRecCell], hHr0,
      hrec 0, Nat.mul_zero, Nat.add_zero]
  · -- record `m`, the second chain's start
    rw [t2, hS1, klp, hlp, recCell_gen_pow,
      show recCell rounds (3 * (gkPos o (j + 1 - o) + m) + 0) = gkRecCell rounds o j m by simp [gkRecCell], hHrm]
  · -- the next slot, the second chain's end
    rw [t3, hpe1, hc1, hS1, hrec m, gk_chain1_last, k14, h14, recCell_gen_pow,
      show recCell layers (6 * (2 * j + 2 - o) + 12) = gkSlotCell layers o (j + 2 - o) by
        simp only [gkSlotCell]; congr 1; omega, hH1, hnext, (gkStep_kids hok).2]

/-! ## An iteration of a layer's loop -/

/-- **An iteration of a layer's loop, re-chosen, is decorated on its own** over a heap holding records `y` and
`y + 1`: at the counter `g^y`, `y < m`, the records from `rounds·g^(3P)`, the challenges' row past the point row. -/
theorem glLoop_nodeKH {S : KeccakState} {xs : List E} {p o m j y : ℕ} (hp4 : p < 4) (ho : o < 2)
    (hjp : j = 4 * m + p) (hj : j < 2 ^ 30) (hy : y < m) {rd : Reader} {layers rounds pts cur qrow tabs : E}
    {tl tr : ℕ → E}
    (hM : GlM rd o j layers rounds pts cur (gkSl S xs o (j + 1 - o)).1 (gkSl S xs o (j + 1 - o)).2.1
      (gkD S xs o (j + 1 - o)) (gkPos o (j + 1 - o)) tl tr) {H : K → KeccakState}
    (hHy : H (gkRecCell rounds o j y) = gkRecS S xs o j y)
    (hHy1 : H (gkRecCell rounds o j (y + 1)) = gkRecS S xs o j (y + 1))
    {σ : Val} {es : List Memory.Ev} {vs : List V} (hw : walk σ (glLoopMemFn (p + 4 * o)).body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ)
    (hpar : (glLoopMemFn (p + 4 * o)).params.map σ = [gen ^ y, gen ^ m, rounds * gen ^ (3 * gkPos o (j + 1 - o)),
      qrow, pts * gen ^ (40 * (j + 1)) * gen ^ (42 + 2 * p), tabs]) :
    NodeKH coreProgram guestTk H (glLoopName p o) (reoutVal gkU (gkNu S xs o) (glLoopName p o) σ) := by
  have ok := glLoopOk hp4 ho
  have hjp4 : j % 4 = p := by omega
  have SA : ∀ a ∈ glLSp p o, a.Holds rd σ := fun a ha => spine_holds hw hes a ha
  have A : ∀ a ∈ glLoopAtoms, a.Holds rd σ := fun a ha => SA a (ok.atoms a ha)
  rw [ok.params] at hpar
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true] at hpar
  obtain ⟨p0, p1, p2, -, p4, -⟩ := hpar
  have hlog0 : logG (σ (.n 0)) = y := by rw [p0]; exact logG_gen_pow (by omega)
  have hlog1 : logG (σ (.n 1)) = m := by rw [p1]; exact logG_gen_pow (by omega)
  obtain ⟨hok, hplen, -, -, -, hnrow, -, hwords, hrecs, -⟩ := hM
  have hrec := gkRecS_eq (S := S) (xs := xs) (o := o) (j := j) hok
  rw [hjp4] at hrec
  set s := (gkSl S xs o (j + 1 - o)).1 with hs
  set st := (gkSl S xs o (j + 1 - o)).2.1 with hst
  set D := gkD S xs o (j + 1 - o) with hD
  have hL : D.cs.length = 2 * p + 8 * m + 2 - o := by rw [hok.1, hplen]; omega
  -- the record, the cursor, the challenges' row
  have mul : ∀ d a b : ℕ, Atom.mul (.n d) (.n a) (.n b) ∈ glLoopAtoms → σ (.n d) = σ (.n a) * σ (.n b) :=
    fun d a b h => A _ h
  have m6 := mul 6 0 0 (by simp [glLoopAtoms])
  have m7 := mul 7 6 0 (by simp [glLoopAtoms])
  have m8 := mul 8 2 7 (by simp [glLoopAtoms])
  have m9 := mul 9 0 0 (by simp [glLoopAtoms])
  have m10 := mul 10 9 9 (by simp [glLoopAtoms])
  have m11 := mul 11 10 10 (by simp [glLoopAtoms])
  have m13 := mul 13 4 11 (by simp [glLoopAtoms])
  have l15 : LoadHolds rd (σ (.n 8)) 1 (σ (.n 15)) := A (.load (.n 15) (.n 8) 1) (by simp [glLoopAtoms])
  have h8 : σ (.n 8) = rounds * gen ^ (3 * (gkPos o (j + 1 - o) + y)) := by
    rw [m8, m7, m6, p2, p0]
    ring
  have h13 : σ (.n 13) = pts * gen ^ (40 * (j + 1)) * gen ^ (42 + 2 * p + 8 * y) := by
    rw [m13, m11, m10, m9, p4, p0]
    ring
  have hry := hrecs y (by omega)
  rw [hjp4] at hry
  rw [h8] at l15
  have h15 : σ (.n 15) = cur * gen ^ (4 * (2 * p + 8 * y)) := loadHolds_unique l15 (by simpa using hry 1 (by simp))
  have hNR : ReadsAt rd (pts * gen ^ (40 * (j + 1)) * gen ^ 40) (D.st' s st 2).point := by
    rw [show pts * gen ^ (40 * (j + 1)) * gen ^ 40 = pts * gen ^ (40 * (j + 2)) by ring]
    exact hnrow
  have hNRl : (D.st' s st 2).point.length = 2 * p + 8 * m + 4 - o := by
    rw [gkStepD_point_length hok, hplen]
    omega
  have hc : ∀ r < 8, σ ((glLC p o).getD r psDflt).c = (D.st' s st 2).point.getD (2 + (2 * p + 8 * y + r)) 0 :=
    fun r hr => by
      have l := loadOf_holds SA (ok.rounds r hr).2
      rw [h13, loadHolds_mul_gen_pow, show 42 + 2 * p + 8 * y + r = 40 + (2 + (2 * p + 8 * y + r)) by omega] at l
      exact load_of_readsAt hNR (by omega) l
  -- the chain's scalars
  have hcl : (glLC p o).map (PermSpec.pend σ) = ((D.cs.drop (2 * p + 8 * y)).take 8).map gkObs := by
    refine map_pend_eq (by simp [ok.len0]; omega) fun r hr => ?_
    have hr8 : r < 8 := by have := ok.len0; omega
    rw [pend_blk SA (ok.rounds r hr8).1 hwords hok (n := 2 * p + 8 * y + r) (by omega) (by rw [h15]; ring),
      gkBlk_cs hok (by omega), getD_map_obs (by simp; omega), List.getElem_take, List.getElem_drop]
  -- the Spec's states
  set Sch : ℕ → KeccakState := fun _ => gkRecS S xs o (4 * logG (σ (.n 1)) + (p + 4 * o) % 4) (logG (σ (.n 0)))
    with hSch
  have hS : ∀ k, Sch k = chainLast s.perm ((D.cs.take (2 * p + 8 * y)).map gkObs) := fun _ => by
    simp only [hSch, hlog0, hlog1, show (p + 4 * o) % 4 = p by omega, ← hjp]
    exact hrec y
  have hpt := (gkStep_kids hok).1
  have hpin : ∀ q ∈ specWords σ Sch (glLoopChains (p + 4 * o)), q.1 ∉ glLU p o → σ q.1 = q.2 := by
    intro q hq hu
    obtain ⟨k, ps, hk, r, pp, hr, hq⟩ := mem_specWords hq
    have hkl : k < (glLoopChains (p + 4 * o)).length := (List.getElem?_eq_some_iff.mp hk).1
    rw [ok.len] at hkl
    have hps : ps ∈ glLoopChains (p + 4 * o) := List.mem_of_getElem? hk
    have hpp : pp ∈ (glLoopChains (p + 4 * o)).flatten :=
      List.mem_flatten.mpr ⟨ps, hps, List.mem_of_getElem? hr⟩
    have hrl := lt_of_getElem? hr
    have hpg := getD_of_getElem? hr
    have hpsk : ps = (glLoopChains (p + 4 * o)).getD k [] := by
      rw [List.getD_eq_getElem?_getD, hk, Option.getD_some]
    rcases hq with rfl | rfl
    swap
    · exact absurd (ok.ds pp hpp) hu
    simp only at hu ⊢
    obtain rfl : k = 0 := by omega
    have e : ps = glLC p o := hpsk
    subst e
    have hr8 : r < 8 := by have := ok.len0; omega
    have hlt : 2 * p + 8 * y + r < (gkOuts s D).length := by rw [gkOuts_length]; omega
    rw [hcl, hS 0, gk_chainL (2 * p + 8 * y) 8, ← hpg, hc r hr8, getD_take_lt hr8, getD_drop', hpt,
      getD_append_ge (by simp), show 2 + (2 * p + 8 * y + r) - [challengeOf (gkK3 s D), challengeOf (gkK4 s D)].length =
        2 * p + 8 * y + r by simp]
    exact getD_map_chOf hlt
  -- the re-choice
  have hU := gkU_loop hp4 ho
  have hdok : dataOk (glLoopChains (p + 4 * o)) (gkU (glLoopName p o)) = true := by
    rw [hU]
    exact (gkU_ok.2 (p + 4 * o) (by omega)).2.2.2
  have hO := gkU_outOnly _ _ (glKSLoop_find hp4 ho)
  set σ' := reoutVal gkU (gkNu S xs o) (glLoopName p o) σ with hσ'
  have hd : ChainsData σ' Sch (glLoopChains (p + 4 * o)) :=
    chainsData_reoutVal hdok (fun v _ => by rw [gkNu_loop hp4 ho]) fun q hq hu => hpin q hq (by rwa [hU] at hu)
  have hq := (glMem_mem (i := p + 4 * o) (by omega)).2
  have hK : ∀ sp, ChainsSp sp σ' Sch (glLoopChains (p + 4 * o)) →
      KNode coreProgram guestTk (glLoopName p o) σ' sp [] := fun sp hsp => by
    have := gkr_layer_loop0_knode (σ := σ') hq (gkrLayerLoop_keep_guest _ hq) (gkrLayerLoop_tok_guest _ hq)
      (fun _ a ha => by rw [ok.ext] at ha; exact absurd ha List.not_mem_nil) hd hsp
    rwa [(glMem_name hp4 ho).2] at this
  have hsp := chainsSp_of (σ := σ') (S := Sch) (cs := glLoopChains (p + 4 * o)) (fun _ => zeroState) ok.nodup
  have hl1 : (glLoopChains (p + 4 * o)).length = 1 := ok.len
  have hne : glLC p o ≠ [] := fun h => by have := ok.len0; rw [h] at this; simp at this
  have hm0 : glLC p o ∈ glLoopChains (p + 4 * o) := getD_mem_of_lt (by omega)
  have hpe := pend_reout (ν := gkNu S xs o) (σ := σ) hdok hm0
  have k8 : σ' (.n 8) = σ (.n 8) := reoutVal_keep hU ok.k8
  have t0 : chainsSpOf σ' Sch (glLoopChains (p + 4 * o)) (fun _ => zeroState) ((glLC p o).getD 0 psDflt).tok =
      Sch 0 := chainsSp_headTok hsp (k := 0) (by omega) hne
  have t1 : chainsSpOf σ' Sch (glLoopChains (p + 4 * o)) (fun _ => zeroState) (lastTok (glLC p o)) =
      chainLast (Sch 0) ((glLC p o).map (PermSpec.pend σ')) := chainsSp_lastTok hsp (k := 0) (by omega) hne
  refine nodeKH_chains (glKSLoop_find hp4 ho) hK ok.nodup ok.ptok ok.copies ok.loads (fun es' vs' h => ?_) ?_
  · rw [walk_reout hO, ok.body, walk_flat σ [] _ ok.flat fun s hs =>
      dispOk_of_noDisp (List.all_eq_true.mp ok.noDisp s hs)] at h
    exact (Memory.Out.ret.inj h).2.symm
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [t0, hS 0, k8, h8, recCell_gen_pow,
      show recCell rounds (3 * (gkPos o (j + 1 - o) + y) + 0) = gkRecCell rounds o j y by simp [gkRecCell], hHy,
      hrec y]
  · rw [t1, hpe, hcl, hS 0, gk_chainL_last, k8, h8, recCell_gen_pow,
      show recCell rounds (3 * (gkPos o (j + 1 - o) + y) + 3) = gkRecCell rounds o j (y + 1) by
        simp only [gkRecCell]; congr 1, hHy1, hrec (y + 1), show 2 * p + 8 * y + 8 = 2 * p + 8 * (y + 1) by ring]

/-- **Every iteration of a layer's loop from `y` on, re-chosen, is decorated on its own**, `d + 1` iterations
left. -/
theorem glLoop_every {S : KeccakState} {xs : List E} {p o m j : ℕ} (hp4 : p < 4) (ho : o < 2)
    (hjp : j = 4 * m + p) (hj : j < 2 ^ 30) {rd : Reader} {layers rounds pts cur qrow tabs : E} {tl tr : ℕ → E}
    (hM : GlM rd o j layers rounds pts cur (gkSl S xs o (j + 1 - o)).1 (gkSl S xs o (j + 1 - o)).2.1
      (gkD S xs o (j + 1 - o)) (gkPos o (j + 1 - o)) tl tr) {H : K → KeccakState}
    (hHr : ∀ y ≤ m, H (gkRecCell rounds o j y) = gkRecS S xs o j y) :
    ∀ (d y : ℕ) (t : Memory.Tree) {rets : List E}, y + d + 1 = m → t.name = glLoopName p o →
      t.Valid coreProgram rd [gen ^ y, gen ^ m, rounds * gen ^ (3 * gkPos o (j + 1 - o)), qrow,
        pts * gen ^ (40 * (j + 1)) * gen ^ (42 + 2 * p), tabs] rets →
      t.Every fun g σ => NodeKH coreProgram guestTk H g (reoutVal gkU (gkNu S xs o) g σ) := by
  have ok := glLoopOk hp4 ho
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro y t rets hyd hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    simp only [Memory.Tree.name] at hn
    subst hn
    obtain ⟨fn, hf, hpar, es, vs, hw, -, hes, hk⟩ := hv
    rw [glKSLoop_find hp4 ho, Option.some.injEq] at hf
    subst hf
    rw [Memory.Tree.every_node]
    refine ⟨glLoop_nodeKH hp4 ho hjp hj (by omega) hM (hHr y (by omega)) (hHr (y + 1) (by omega)) hw hes
      hpar, ?_⟩
    have A : ∀ a ∈ glLoopAtoms, a.Holds rd σ := fun a ha => spine_holds hw hes a (ok.atoms a ha)
    rw [ok.params] at hpar
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hpar
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hpar
    have c254 : σ (.n 254) = word 2 0 := A (.const (.n 254) (word 2 0)) (by simp [glLoopAtoms])
    have m255 : σ (.n 255) = σ (.n 0) * σ (.n 254) := A (.mul (.n 255) (.n 0) (.n 254)) (by simp [glLoopAtoms])
    have a256 : σ (.n 256) = σ (.n 255) + σ (.n 1) := A (.add (.n 256) (.n 255) (.n 1)) (by simp [glLoopAtoms])
    have c257 : σ (.n 257) = word 2 0 := A (.const (.n 257) (word 2 0)) (by simp [glLoopAtoms])
    have m258 : σ (.n 258) = σ (.n 0) * σ (.n 257) := A (.mul (.n 258) (.n 0) (.n 257)) (by simp [glLoopAtoms])
    have e258 : σ (.n 258) = gen ^ (y + 1) := by rw [m258, c257, B1.word_gen, p0, pow_succ]
    have e256 : σ (.n 256) = gen ^ (y + 1) + gen ^ m := by rw [a256, m255, c254, B1.word_gen, p0, p1, pow_succ]
    rw [calls_of_walk_flat (glKSLoop_find hp4 ho) ok.body ok.flat
      (fun s hs => dispOk_of_noDisp (List.all_eq_true.mp ok.noDisp s hs)) _ es vs (glKSLoop_find hp4 ho) hw,
      flatCalls, filterMap_callSF ok.noDisp, ok.calls] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Memory.Tree.EveryKids, Memory.Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h256 : σ (.n 256) = 0
      · simp only [h256, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        exact Memory.Tree.every_phantom
      · simp only [h256, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e258, p1, p2, p3, p4, p5] at hkv
        first
          | exact ih (y + 1) k (by omega) hkn hkv
          | exact absurd (by rw [e256, show y + 1 = m by omega]; exact e_add_eq_zero_iff.mpr rfl) h256
    · exact hk.2.2.elim


/-! ## A layer's tree -/

/-- **Every node of a radix-four layer's re-chosen tree is decorated on its own** over a heap holding the Spec's
states at the slot it reads, at its round records and at the slot it writes: layer `j` at the parity `sh`, its memory
`GlM`, its slot's sponge with nothing waiting, its combiner pinned (`glQ`). -/
theorem gl_everyKH {S : KeccakState} {xs : List E} {sh : ℕ} (hsh : sh < 2) {j : ℕ} (hj : j < 2 ^ 30)
    {rd : Reader} {layers rounds pts cur gmu tabs stream : E} {tl tr : ℕ → E}
    (hM : GlM rd sh j layers rounds pts cur (gkSl S xs sh (j + 1 - sh)).1 (gkSl S xs sh (j + 1 - sh)).2.1
      (gkD S xs sh (j + 1 - sh)) (gkPos sh (j + 1 - sh)) tl tr)
    (hpend : (gkSl S xs sh (j + 1 - sh)).1.pend = [])
    {H : K → KeccakState}
    (hH0 : H (gkSlotCell layers sh (j + 1 - sh)) = gkSlotS S xs sh (j + 1 - sh))
    (hHr : ∀ y ≤ j / 4, H (gkRecCell rounds sh j y) = gkRecS S xs sh j y)
    (hH1 : H (gkSlotCell layers sh (j + 2 - sh)) = gkSlotS S xs sh (j + 2 - sh))
    {t : Memory.Tree} {rets : List E} (hn : t.name = glLayerName (j % 4) sh)
    (hv : t.Valid coreProgram rd [layers, rounds, pts, gen ^ (j / 4), gen ^ j, gen ^ (2 - sh), gmu, tabs, stream]
      rets)
    (hQ : t.Every (glQ S xs sh)) :
    (t.reout gkU (gkNu S xs sh)).Every (NodeKH coreProgram guestTk H) := by
  obtain ⟨m, p, hp4, hjp⟩ : ∃ m p, p < 4 ∧ j = 4 * m + p :=
    ⟨j / 4, j % 4, Nat.mod_lt _ (by norm_num), by omega⟩
  have hjp4 : j % 4 = p := by omega
  have hjm : j / 4 = m := by omega
  rw [hjp4] at hn
  rw [hjm] at hv hHr
  refine every_reout (Q := fun g σ => NodeKH coreProgram guestTk H g (reoutVal gkU (gkNu S xs sh) g σ)) t ?_
    fun _ _ h => h
  have ok := glOk hp4 hsh
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
    simp only [Memory.Tree.name] at hn
    subst hn
    rw [Memory.Tree.every_node] at hQ ⊢
    obtain ⟨fn, hf, hpar, es, vs, hw, -, hes, hk⟩ := hv
    rw [glKS_find hp4 hsh, Option.some.injEq] at hf
    subst hf
    refine ⟨gl_nodeKH hp4 hsh hjp hj hM hpend hH0 (hHr 0 (Nat.zero_le _)) (hHr m le_rfl) hH1 hw hes hpar hQ.1, ?_⟩
    obtain ⟨-, -, h35, h36⟩ := gl_ptrs hp4 hsh hw hes hpar hM.vlen hM.slot
    have A2 : ∀ a ∈ (glVars p).atoms p, a.Holds rd σ := fun a ha =>
      spine_holds hw hes a (ok.atoms a (List.mem_append_right _ ha))
    rw [ok.params] at hpar
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hpar
    obtain ⟨-, -, -, p3, -, -, -, p7, -⟩ := hpar
    have cone : σ (.n (glVars p).one) = word 1 0 :=
      A2 (.const (.n (glVars p).one) (word 1 0)) (by simp [GlVars.atoms])
    have acond : σ (.n (glVars p).cond) = σ (.n (glVars p).one) + σ (.n 3) :=
      A2 (.add (.n (glVars p).cond) (.n (glVars p).one) (.n 3)) (by simp [GlVars.atoms])
    have ca0 : σ (.n (glVars p).a0) = word 1 0 := A2 (.const (.n (glVars p).a0) (word 1 0)) (by simp [GlVars.atoms])
    have ckn : σ (.n (glVars p).kn) = word (2 ^ (42 + 2 * p)) 0 :=
      A2 (.const (.n (glVars p).kn) (word (2 ^ (42 + 2 * p)) 0)) (by simp [GlVars.atoms])
    have mnq : σ (.n (glVars p).nq) = σ (.n 35) * σ (.n (glVars p).kn) :=
      A2 (.mul (.n (glVars p).nq) (.n 35) (.n (glVars p).kn)) (by simp [GlVars.atoms])
    have ea0 : σ (.n (glVars p).a0) = gen ^ 0 := by rw [ca0, B1.word_one, pow_zero]
    have enq : σ (.n (glVars p).nq) = pts * gen ^ (40 * (j + 1)) * gen ^ (42 + 2 * p) := by
      rw [mnq, ckn, B1.word_two_pow (by omega), h35]
    have econd : σ (.n (glVars p).cond) = gen ^ 0 + gen ^ m := by rw [acond, cone, B1.word_one, p3, pow_zero]
    rw [calls_of_walk_flat (glKS_find hp4 hsh) ok.body ok.flat
      (fun s hs => dispOk_of_noDisp (List.all_eq_true.mp ok.noDisp s hs)) _ es vs (glKS_find hp4 hsh) hw,
      flatCalls, filterMap_callSF ok.noDisp, ok.calls] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Memory.Tree.EveryKids, Memory.Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases hc : σ (.n (glVars p).cond) = 0
      · simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        exact Memory.Tree.every_phantom
      · simp only [hc, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [ea0, p3, h36, enq, p7] at hkv
        have hm0 : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h0 | h0
          · exact absurd (by rw [econd, h0, e_add_self]) hc
          · exact h0
        exact glLoop_every hp4 hsh hjp hj hM hHr (m - 1) 0 k (by omega) hkn hkv
    · exact hk.2.2.elim

end
end LeanVM.Guest.B1.Tables
