/-
  LeanVM.Guest.B1.Digest.ClaimOwnLoop

  A claim list's frame loop owns no token cell but reads and writes its chain buffer's records: its token
  accesses and its spec decoration, iteration by iteration.
-/

module

public import LeanVM.Guest.B1.Common.StaticAccs
public import LeanVM.Guest.B1.Digest.ChainSpOf
public import LeanVM.Guest.B1.Digest.ChainKNode
public import LeanVM.Guest.B1.Digest.ClaimLastTok
public import LeanVM.Guest.B1.Common.PathKeccak
public import LeanVM.Guest.Memory.RetokCheck
import LeanVM.Guest.B1.Da.AtBase
import Mathlib.Tactic.Ring

/-!
# A frame loop's tokens

Iteration `j` of a frame loop (`claim_list_chain_loop{0,1,2}`, the child lists' loops) on `[g^j, g^m, g^cb, g^eb]`
reads the token of record `j` of the buffer at `g^cb` (`recTok cb j`), hashes the `G` claims of frame `j` from
`g^eb`, and stores the token of record `j + 1`; then it continues at `g^(j + 1)` while `j + 1 ≠ m`.

`LoopOk`: the static shape of such a loop, its kinds read through the token bits `B` (`tb B`), decided on its body.
`loop_own`: on a valid tree from iteration `j`, the accesses are record `i`'s read and record `i + 1`'s store for
each `j ≤ i < m`, and every heap giving record `i` the state `T i` decorates it, when `T` steps by each frame.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The address of record `i`'s token in a chain buffer at `g^cb`. -/
def recTok (cb i : ℕ) : K := addressOfIndex (cb + keccakState * i + fsToken)

/-- The accesses of a frame loop's iterations `j … j + d`: each reads its record's token, stores the next one's. -/
def loopAccs (cb j d : ℕ) : List TokAcc :=
  (List.range' j (d + 1)).flatMap fun i => [(false, recTok cb i), (true, recTok cb (i + 1))]

/-- The token loads of a run's atoms. -/
def tokLoads (tkf : V → Bool) (l : List Stmt) : List (V × V × ℕ) :=
  l.filterMap fun s => match s with
    | .atom (.load x p off) => if tkf x then some (x, p, off) else none
    | _ => none

theorem mem_tokLoads {tkf : V → Bool} {l : List Stmt} {x p : V} {off : ℕ} (h : Stmt.atom (.load x p off) ∈ l)
    (hx : tkf x = true) : (x, p, off) ∈ tokLoads tkf l :=
  List.mem_filterMap.mpr ⟨_, h, by simp [hx]⟩

/-- A run copying no token. -/
def noTokCopy (tkf : V → Bool) (l : List Stmt) : Bool :=
  l.all fun s => match s with
    | .atom (.copy x _) => !tkf x
    | _ => true

/-- **A frame loop's shape**: parameters `[x, n, c, e]`, a straight body then `ret []` whose one call continues
the loop at `nx = x·g` under `cond = x·g + n`; its record `rec = c·x^KECCAK_STATE`, its block `blk = e·x^(cells)`;
its frame's `G` claims loaded from `blk`, its chain continuing the token `tin` loaded from record `rec`, storing
its last token `tout` at the next record; its kinds (`tb B`): no token parameter or copy, the token loads `tin`,
`tout`, the values `KNode.of_paths` reads data, its chain's tokens tokens. -/
noncomputable def LoopOk (L : FnId) (fn : Fn) (B : ℕ) (rec blk tin tout cond m k1 nx k2 : V) (G : ℕ) : Bool :=
  let lp := fn.body.dropLast
  let as := leadAtoms fn.body
  let s := loopSpec fn
  decide (fn.params = [.n 0, .n 1, .n 2, .n 3]) && (match fn.body.getLast? with | some (.ret []) => true | _ => false) &&
    lp.all Stmt.straight && lp.all sFlat &&
    decide (lp.filterMap Stmt.callS = [(some cond, L, [nx, .n 1, .n 2, .n 3], [])]) &&
    (monoOf as 40 rec).isPerm (.n 2 :: List.replicate keccakState (.n 0)) &&
    (monoOf as 40 blk).isPerm (.n 3 :: List.replicate (claimCells * G) (.n 0)) &&
    as.any (isConstAt k1 2 0) && (monoOf as 40 m).isPerm [.n 0, k1] && as.any (isAddAt cond m (.n 1)) &&
    as.any (isConstAt k2 2 0) && (monoOf as 40 nx).isPerm [.n 0, k2] &&
    frameLoopOk fn tin && decide (s.msg.length = claimCells * G) &&
    (List.range (claimCells * G)).all (fun i => match s.msg.getD i none with
      | some v => loadedAt as v blk i
      | none => false) &&
    decide (16 * (claimCells * G) = rate * s.nb) && decide (0 < s.nb) && s.spOk &&
    decide (s.outTok (s.nb - 1) = tout) && s.more (s.nb - 1) &&
    decide (sItems (tb B) [] lp = [.ld false tin rec fsToken, .ld true tout rec (keccakState + fsToken), .kid]) &&
    decide (tokLoads (tb B) lp = [(tin, rec, fsToken), (tout, rec, keccakState + fsToken)]) &&
    noTokCopy (tb B) lp && fn.params.all (fun v => !tb B v) &&
    (pathsKeep fn.body [([], s)]).all (fun v => !tb B v && !(Stmt.tmpsList fn.body).contains v) &&
    (pathsToks [([], s)]).all (tb B) &&
    (pathsK fn.body).all (fun p => p.1.all fun c => !tb B c.1 && !(Stmt.tmpsList fn.body).contains c.1)

section

variable {L : FnId} {fn : Fn} {B : ℕ} {rec blk tin tout cond m k1 nx k2 : V} {G : ℕ}

/-- The parts of `LoopOk`. -/
theorem LoopOk.parts (h : LoopOk L fn B rec blk tin tout cond m k1 nx k2 G = true) :
    fn.params = [.n 0, .n 1, .n 2, .n 3] ∧ fn.body = fn.body.dropLast ++ [.ret []] ∧
    fn.body.dropLast.all Stmt.straight = true ∧ fn.body.dropLast.all sFlat = true ∧
    fn.body.dropLast.filterMap Stmt.callS = [(some cond, L, [nx, .n 1, .n 2, .n 3], [])] ∧
    (monoOf (leadAtoms fn.body) 40 rec).isPerm (.n 2 :: List.replicate keccakState (.n 0)) = true ∧
    (monoOf (leadAtoms fn.body) 40 blk).isPerm (.n 3 :: List.replicate (claimCells * G) (.n 0)) = true ∧
    (leadAtoms fn.body).any (isConstAt k1 2 0) = true ∧ (monoOf (leadAtoms fn.body) 40 m).isPerm [.n 0, k1] = true ∧
    (leadAtoms fn.body).any (isAddAt cond m (.n 1)) = true ∧ (leadAtoms fn.body).any (isConstAt k2 2 0) = true ∧
    (monoOf (leadAtoms fn.body) 40 nx).isPerm [.n 0, k2] = true ∧
    frameLoopOk fn tin = true ∧ (loopSpec fn).msg.length = claimCells * G ∧
    (∀ i < claimCells * G, ∃ v, (loopSpec fn).msg.getD i none = some v ∧ loadedAt (leadAtoms fn.body) v blk i = true) ∧
    16 * (claimCells * G) = rate * (loopSpec fn).nb ∧ 0 < (loopSpec fn).nb ∧ (loopSpec fn).spOk = true ∧
    (loopSpec fn).outTok ((loopSpec fn).nb - 1) = tout ∧ (loopSpec fn).more ((loopSpec fn).nb - 1) = true ∧
    sItems (tb B) [] fn.body.dropLast = [.ld false tin rec fsToken, .ld true tout rec (keccakState + fsToken), .kid] ∧
    tokLoads (tb B) fn.body.dropLast = [(tin, rec, fsToken), (tout, rec, keccakState + fsToken)] ∧
    noTokCopy (tb B) fn.body.dropLast = true ∧ fn.params.all (fun v => !tb B v) = true ∧
    (∀ v ∈ pathsKeep fn.body [([], loopSpec fn)], tb B v = false ∧ v ∉ Stmt.tmpsList fn.body) ∧
    (∀ v ∈ pathsToks [([], loopSpec fn)], tb B v = true) ∧
    (∀ p ∈ pathsL fn.body, ∀ c ∈ p.1, tb B c.1 = false ∧ c.1 ∉ Stmt.tmpsList fn.body) := by
  simp only [LoopOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hp, hl, hs, hf, hc, hr, hb, h1, hm, ha, h2, hn, hfl, hml, hld, hnb, hnb0, hsp, ht, hmo, hsi, htl, hcp, hpa,
    hkp, htk, hgd⟩ := h
  refine ⟨hp, ?_, hs, hf, hc, hr, hb, h1, hm, ha, h2, hn, hfl, hml, fun i hi => ?_, hnb, hnb0, hsp, ht, hmo, hsi, htl,
    hcp, hpa, fun v hv => ?_, fun v hv => List.all_eq_true.mp htk v hv, fun p hp c hc => ?_⟩
  · split at hl
    · rename_i h'
      rw [List.getLast?_eq_some_iff] at h'
      obtain ⟨l, hl'⟩ := h'
      rw [hl', List.dropLast_concat]
    · exact absurd hl (by simp)
  · have := List.all_eq_true.mp hld i (List.mem_range.mpr hi)
    split at this
    · exact ⟨_, by assumption, this⟩
    · exact absurd this (by simp)
  · have := List.all_eq_true.mp hkp v hv
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this
  · rw [← pathsK_eq] at hp
    have := List.all_eq_true.mp (List.all_eq_true.mp hgd p hp) c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this

end

/-! ## A frame's message -/

/-- **A frame's message is the words its block holds**, each message value loaded from it. -/
theorem frame_vals {s : ChainSpec} {as : List Atom} {b : V} {M : ℕ} (hl : s.msg.length = M)
    (hld : ∀ i < M, ∃ v, s.msg.getD i none = some v ∧ loadedAt as v b i = true) {rd : Reader} {σ : Val}
    (hat : ∀ a ∈ as, a.Holds rd σ) {xs : List E} (hxs : ReadsAt rd (σ b) xs) (hxl : xs.length = M) :
    s.vals σ = xs := by
  have hv : ReadsAt rd (σ b) (s.vals σ) := by
    intro i hi
    have hi' : i < M := by simpa [ChainSpec.vals, hl] using hi
    obtain ⟨v, hv, hlv⟩ := hld i hi'
    have hm : s.msg[i]'(by simpa [ChainSpec.vals] using hi) = some v := by
      rw [← hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [ChainSpec.vals] using hi)]
      rfl
    simp only [ChainSpec.vals, List.getElem_map, hm, srcVal]
    exact loadedAt_sound hlv hat
  exact readsAt_unique hv hxs (by simp [ChainSpec.vals, hl, hxl])

/-! ## An iteration -/

theorem flEvs_straight (σ : Val) : ∀ l : List Stmt, l.all Stmt.straight = true →
    l.flatMap (Main.slEvs σ) = l.flatMap (flEvs σ)
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, List.flatMap_cons, flEvs_straight σ l h.2]
    cases s <;> first | rfl | simp [Stmt.straight] at h

theorem recTok_eq (cb j off : ℕ) : (gen ^ cb * (gen ^ j) ^ keccakState : E).limb 0 * addressOfIndex off =
    addressOfIndex (cb + keccakState * j + off) := by
  rw [← pow_mul, ← pow_add, Da.limb0_gen_pow_mul, Nat.mul_comm j]

/-- **A frame loop from iteration `j`, `d + 1` iterations left**: its accesses and its decoration, from record
`i`'s state `T i` for `j ≤ i ≤ m`, each frame stepping it. -/
theorem loop_own {L : FnId} {fn : Fn} {B : ℕ} {rec blk tin tout cond m k1 nx k2 : V} {G : ℕ}
    (hfind : coreProgram.find? L = some fn) (hfree : L ∉ freeFns)
    (hok : LoopOk L fn B rec blk tin tout cond m k1 nx k2 G = true) {tk : FnId → V → Bool}
    (htk : ∀ v, tk L v = tb B v) {rdm : Reader} {M cb eb : ℕ} (hM : M < 2 ^ 64 - 1) {xs : List E}
    (hxs : ReadsAt rdm (gen ^ eb) xs) (hxl : M * (claimCells * G) ≤ xs.length) {T : ℕ → KeccakState}
    (hT : ∀ i < M, T (i + 1) = absorbChunks (loopSpec fn).nb (T i)
      (cellsBytes ((xs.drop (claimCells * G * i)).take (claimCells * G)))) :
    ∀ (d j : ℕ) (t : Tree), j + d + 1 = M → t.name = L →
      t.Valid coreProgram rdm [gen ^ j, gen ^ M, gen ^ cb, gen ^ eb] [] →
      t.accs coreProgram tk = loopAccs cb j d ∧
      ∀ H : K → KeccakState, (∀ i, j ≤ i → i ≤ M → H (recTok cb i) = T i) →
        ∃ dd, ∀ ins outs, t.KSpec coreProgram tk H dd ins outs := by
  obtain ⟨hpar, hbody, hst, hfl, hcs, hrec, hblk, hk1, hmm, hcond, hk2, hnx, hflo, hml, hld, hnb, hnb0, hsp, hto,
    hmo, hsi, htl, hcp, hpa, hkp, htks, hgd⟩ := LoopOk.parts hok
  have hstruct : ∀ σ, walk σ fn.body = .ret (fn.body.dropLast.flatMap (flEvs σ)) [] := fun σ => by
    rw [hbody, walk_straight σ [] _ hst, flEvs_straight σ _ hst, List.dropLast_concat]
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t hjd hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    simp only [Tree.name] at hn
    subst f
    obtain ⟨fn, hf', hp, es, vs, hw, -, hes, hk⟩ := hv
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    rw [hpar] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3⟩ := hp
    have hw0 := hw
    rw [hstruct σ, Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    have hat : ∀ a ∈ leadAtoms fn.body, a.Holds rdm σ := fun a ha =>
      lead_holds hw hes (List.any_eq_true.mpr ⟨a, ha, atomEqb_self a⟩)
    -- the node's words
    have vrec : σ rec = gen ^ cb * (gen ^ j) ^ keccakState := by
      rw [mono_sound hat 40, (List.isPerm_iff.mp hrec).map σ |>.prod_eq]
      simp [p0, p2, List.prod_replicate]
    have vblk : σ blk = gen ^ (eb + claimCells * G * j) := by
      rw [mono_sound hat 40, (List.isPerm_iff.mp hblk).map σ |>.prod_eq]
      simp only [List.map_cons, List.map_replicate, List.prod_cons, List.prod_replicate, p0, p3, ← pow_mul,
        ← pow_add]
      congr 1; ring
    have vnx : σ nx = gen ^ (j + 1) := by
      rw [mono_sound hat 40, (List.isPerm_iff.mp hnx).map σ |>.prod_eq]
      simp [p0, const_sound hk2 hat, word_gen, pow_succ]
    have vcond : σ cond = gen ^ (j + 1) + gen ^ M := by
      rw [add_sound hcond hat, mono_sound hat 40 m, (List.isPerm_iff.mp hmm).map σ |>.prod_eq]
      simp [p0, p1, const_sound hk1 hat, word_gen, pow_succ]
    -- the frame's message
    have hvals : (loopSpec fn).vals σ = (xs.drop (claimCells * G * j)).take (claimCells * G) := by
      refine frame_vals hml hld hat ?_ ?_
      · rw [vblk]; exact readsAt_takeG (readsAt_dropG hxs _) _
      · simp only [List.length_take, List.length_drop]
        have : claimCells * G * j + claimCells * G ≤ xs.length := by
          have h1 : (j + 1) * (claimCells * G) ≤ M * (claimCells * G) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at h1
          rw [Nat.mul_comm (claimCells * G) j]; omega
        omega
    have hstate : (loopSpec fn).state σ (T j) (loopSpec fn).nb = T (j + 1) := by
      rw [hT j (by omega), ChainSpec.state, ChainSpec.words, show (loopSpec fn).final = false from rfl, hvals]
      rfl
    -- the call
    have htk' : tk L = tb B := funext htk
    -- the decoration
    set sp := (loopSpec fn).spOf σ (T j) with hsp_def
    have hspS : (loopSpec fn).Sp sp σ (T j) := ChainSpec.sp_spOf hsp σ (fun h => by
      simp only [frameLoopOk, Bool.and_eq_true, decide_eq_true_eq] at hflo
      rw [hflo.2] at h; cases h)
    have hinit : (loopSpec fn).init = some tin := by
      simp only [frameLoopOk, Bool.and_eq_true, decide_eq_true_eq] at hflo; exact hflo.2
    have hspin : sp tin = T j := hspS.1 tin hinit
    have hspout : sp tout = T (j + 1) := by
      have hlt : (loopSpec fn).nb - 1 < (loopSpec fn).nb := by omega
      have := (hspS.2.2 _ hlt hmo).2
      rw [show (loopSpec fn).nb - 1 + 1 = (loopSpec fn).nb by omega, hstate] at this
      rw [← hto]; exact this
    have hknode : KNode coreProgram tk L σ sp [] := by
      simp only [frameLoopOk, Bool.and_eq_true] at hflo
      refine KNode.of_paths hfind hfree hflo.1.1 hflo.1.2 (fun v hv => ?_) (fun p hp c hc => ?_)
        (fun v hv => by rw [htk]; exact htks v hv) (hstruct σ) fun gs hgs _ _ _ _ _ => ?_
      · have := hkp v hv
        refine ⟨by rw [htk]; exact this.1, ?_⟩
        simp only [Program.temps, hfind]; exact this.2
      · have := hgd p hp c hc
        refine ⟨by rw [htk]; exact this.1, ?_⟩
        simp only [Program.temps, hfind]; exact this.2
      · rw [List.mem_singleton] at hgs
        subst hgs
        exact ⟨T j, hspS, fun h => absurd h (by simp [loopSpec, frameSpec])⟩
    -- the accesses of the node
    have hacc : ∀ kacc : List (List TokAcc), (Memory.Tree.node L σ bufs kids).accs coreProgram tk =
        realize σ (sItems (tk L) [] fn.body.dropLast) (Tree.accsKids coreProgram tk kids) := fun _ => by
      rw [accs_node hfind (hstruct σ), hpar]
      have hnil : [V.n 0, V.n 1, V.n 2, V.n 3].filter (tk L) = [] := by
        have := hpa; rw [hpar] at this
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at this
        simp [htk, this.1, this.2.1, this.2.2.1, this.2.2.2]
      rw [hnil, evAccs_flat _ _ _ hfl]
    rw [htk'] at hacc
    -- the loads' clause
    have hload : ∀ (H : K → KeccakState), H (recTok cb j) = T j → H (recTok cb (j + 1)) = T (j + 1) →
        ∀ x p off, Ev.atom (.load x p off) ∈ fn.body.dropLast.flatMap (flEvs σ) → tk L x = true →
          sp x = H ((σ p).limb 0 * addressOfIndex off) := by
      intro H h0 h1 x p off hx ht
      rw [htk] at ht
      have hm := mem_tokLoads (atom_mem_flat hfl hx) ht
      rw [htl] at hm
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [hspin, vrec, recTok_eq, ← h0]; rfl
      · rw [hspout, vrec, recTok_eq, ← h1, recTok]
        congr 1
    -- the node's clauses but its callee
    have hnode : ∀ (H : K → KeccakState) (ds : List KDec) ins outs,
        H (recTok cb j) = T j → H (recTok cb (j + 1)) = T (j + 1) →
        Tree.KSpecKids coreProgram tk H sp (calls (fn.body.dropLast.flatMap (flEvs σ))) kids ds →
        (Memory.Tree.node L σ bufs kids).KSpec coreProgram tk H (.node sp [] ds) ins outs := by
      intro H ds ins outs h0 h1 hks
      rw [Tree.KSpec]
      refine ⟨hknode, fn, fn.body.dropLast.flatMap (flEvs σ), [], hfind, hstruct σ, fun i p hp ht => ?_,
        fun i p hp => by simp at hp, fun x y hx ht => ?_, hload H h0 h1, hks⟩
      · rw [htk] at ht
        have := List.all_eq_true.mp hpa p (List.mem_of_getElem? hp)
        rw [ht] at this; cases this
      · have hm := atom_mem_flat hfl hx
        have := List.all_eq_true.mp hcp _ hm
        simp only [htk] at ht
        simp [ht] at this
    have hcalls : calls (fn.body.dropLast.flatMap (flEvs σ)) =
        [⟨L, [nx, .n 1, .n 2, .n 3], [], decide (σ cond ≠ 0)⟩] := by
      rw [← flEvs_straight σ _ hst, (straight_parts σ _ hst).2.2.2, hcs]; rfl
    rw [hcalls] at hk
    have hsl : ldAddr σ rec fsToken = recTok cb j := by
      rw [ldAddr, vrec, recTok_eq]; rfl
    have hsl' : ldAddr σ rec (keccakState + fsToken) = recTok cb (j + 1) := by
      rw [ldAddr, vrec, recTok_eq, recTok]; congr 1
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      by_cases hlast : j + 1 = M
      · first
        | exact absurd hjd (by omega)
        | (have hc0 : σ cond = 0 := vcond.trans (hlast ▸ CharTwo.add_self_eq_zero _)
           simp only [hc0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
           obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
           refine ⟨?_, fun H hH => ⟨.node sp [] [KDec.none], fun ins outs => hnode H _ ins outs (hH j le_rfl (by omega))
             (hH (j + 1) (by omega) (by omega)) ?_⟩⟩
           · rw [hacc [], hsi, Tree.accsKids, accs_phantom, Tree.accsKids]
             simp [realize, loopAccs, hsl, hsl']
           · rw [hcalls, Tree.KSpecKids, Tree.KSpecKids]
             exact ⟨fun _ => by rw [Tree.KSpec]; trivial, trivial⟩)
      · first
        | exact absurd hjd (by omega)
        | (have hc0 : σ cond ≠ 0 := fun h => absurd ((gen_add_gen_eq_zero (by omega) hM).mp (vcond ▸ h)) (by omega)
           simp only [hc0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
           rw [vnx, p1, p2, p3] at hkv
           obtain ⟨hka, hkk⟩ := ih (j + 1) k (by omega) hkn hkv
           refine ⟨?_, fun H hH => ?_⟩
           · rw [hacc [], hsi, Tree.accsKids, Tree.accsKids, hka]
             simp only [realize, List.append_nil, loopAccs, hsl, hsl']
             rw [List.range'_succ, List.flatMap_cons]
             rfl
           · obtain ⟨dk, hdk⟩ := hkk H fun i h1 h2 => hH i (by omega) h2
             refine ⟨.node sp [] [dk], fun ins outs => hnode H _ ins outs (hH j le_rfl (by omega))
               (hH (j + 1) (by omega) (by omega)) ?_⟩
             rw [hcalls, Tree.KSpecKids, Tree.KSpecKids]
             exact ⟨fun _ => hdk _ _, trivial⟩)
    · exact hk.2.2.elim

end

end LeanVM.Guest.B1.Digest
