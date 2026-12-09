/-
  LeanVM.Guest.B1.Digest.AnyOwnLoop

  A frame loop of the walk by hinted indices reads and writes its chain buffer's records: its token accesses and its
  spec decoration, iteration by iteration, each frame's claims read at the indices it pops.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimOwnLast
public import LeanVM.Guest.B1.Digest.AnyLastTok
import LeanVM.Guest.B1.Da.AtBase
import Mathlib.Tactic.Ring

/-!
# A frame loop of the walk by hinted indices

Iteration `j` of `child_claim_list_any_loop{0,1,2}` on `[g^j, g^m, g^cb, g^e, region, marks, last_g]` reads the
token of record `j` of the buffer at `g^cb` (`recTok cb j`), hashes the `G` claims at the indices it pops (cell `c`
of its claim `i` loaded at offset `c` of `g^e · h_i²`, `h_i` its `i`-th witness hint), and stores the token of
record `j + 1`; then it continues at `g^(j + 1)` while `j + 1 ≠ m`.

* `idx_vals`: a chain's message read at popped indices is the claims' cells.
* `AnyLoopOk`: the static shape of such a loop, decided on its body.
* `anyLoop_own`: on a valid tree from iteration `j`, it pops `G` entries an iteration; popping the indices of claims
  `I0 + G j, …`, its accesses are `loopAccs`, and every heap giving record `i` the state `T i` decorates it, when
  `T` steps by each frame's claims.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## A message at popped indices -/

/-- **A chain's message read at popped indices is the claims' cells**: claims `S ..< S + G` of a child's list. -/
theorem idx_vals {s : ChainSpec} {as : List Atom} {e : V} {G : ℕ} (hlen : s.msg.length = claimCells * G)
    (hall : ∀ i < claimCells * G, msgCellOk as e (i % claimCells) (s.msg.getD i none)
      (witVar (as.flatMap atomWit) (i / claimCells)) = true)
    {rdm : Reader} {σ : Val} (hat : ∀ a ∈ as, a.Holds rdm σ) {eP : ℕ} (he : σ e = gen ^ eP) {o : ℕ → ℕ} {S : ℕ}
    (hpops : (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o S G)
    {rg L N : ℕ} {cells : List E} {mks : ℕ → E} (hmem : ChildMem rdm rg eP L N o cells mks) (hSk : S + G ≤ N) :
    s.vals σ = cellsOf cells S G := by
  refine List.ext_getElem (by simp [ChainSpec.vals, hlen, cellsOf]) fun i h1 h2 => ?_
  have hi : i < claimCells * G := by simpa [cellsOf] using h2
  obtain ⟨v, h, hv, hh, hc⟩ := msgCellOk_sound (hall i hi)
  have hj : i / claimCells < G := by
    have : claimCells = 2 := rfl
    rw [this] at hi ⊢; omega
  obtain ⟨s', hws⟩ := witVar_sound hh
  have hpj := congrArg (·[i / claimCells]?) hpops
  simp only [List.getElem?_map, hws, Option.map_some, idxPops, List.getElem?_range hj, Option.some.injEq,
    Prod.mk.injEq, Dest.words, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpj
  have hld := sqLoadedAt_sound hc hat
  rw [he, hpj.2, ← pow_add, loadHolds_mul_gen_pow] at hld
  have hlt : i < s.msg.length := by rw [hlen]; exact hi
  have hm : s.msg[i] = some v := by
    rw [← hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  simp only [ChainSpec.vals, List.getElem_map, hm, srcVal, cellsOf, List.getElem_range]
  obtain ⟨-, -, hcell⟩ := hmem (S + i / claimCells) (by omega)
  have hc' := hcell (i % claimCells) (Nat.mod_lt _ (by decide))
  have e1 : o (S + i / claimCells) + o (S + i / claimCells) + i % claimCells =
      claimCells * o (S + i / claimCells) + i % claimCells := by
    have : claimCells = 2 := rfl
    rw [this]; ring
  have e2 : claimCells * (S + i / claimCells) + i % claimCells = claimCells * S + i := by
    have := Nat.div_add_mod i claimCells
    rw [Nat.mul_add]; omega
  rw [e1] at hld
  rw [e2] at hc'
  exact loadHolds_eq hld hc'

/-- Claims `S ..< S + G`' cells, in the list's order. -/
theorem cellsOf_take {cells : List E} {S G : ℕ} (h : claimCells * (S + G) ≤ cells.length) :
    cellsOf cells S G = (cells.drop (claimCells * S)).take (claimCells * G) := by
  have h' : claimCells * S + claimCells * G ≤ cells.length := by rw [← Nat.mul_add]; exact h
  have hl : (cellsOf cells S G).length = ((cells.drop (claimCells * S)).take (claimCells * G)).length := by
    simp only [cellsOf, List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  refine List.ext_getElem hl fun i h1 h2 => ?_
  simp only [cellsOf, List.length_map, List.length_range] at h1
  simp only [cellsOf, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
    List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

theorem length_idxPops (o : ℕ → ℕ) (s m : ℕ) : (idxPops o s m).length = m := by simp [idxPops]

/-! ## The loop's shape -/

/-- **A frame loop of the walk by hinted indices**: parameters `[x, n, c, e, r, b, l]`, its body its atoms `as`,
then the call continuing the loop at `nx = x·g` under `cond = x·g + n`, then `ret []`; its record
`rec = c·x^KECCAK_STATE`; its chain's `G` claims' cells read at its `G` witness hints from `e`; its chain continuing
the token `tin` loaded from record `rec`, storing its last token `tout` at the next record; its kinds (`tb B`): no
token parameter or copy, the token loads `tin`, `tout`, the values `KNode.of_paths` reads data, its chain's tokens
tokens. -/
noncomputable def AnyLoopOk (L : FnId) (fn : Fn) (B : ℕ) (rec tin tout cond m k1 nx k2 : V) (G : ℕ) : Bool :=
  let lp := fn.body.dropLast
  let as := leadAtoms fn.body
  let s := loopSpec fn
  decide (fn.params = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]) &&
    (match fn.body.getLast? with | some (.ret []) => true | _ => false) &&
    decide (((splitLoop fn.body).map fun p => p.2) = some (cond, L, [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6])) &&
    lp.all Stmt.straight && lp.all sFlat &&
    decide (lp.filterMap Stmt.callS = [(some cond, L, [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6], [])]) &&
    (monoOf as 40 rec).isPerm (.n 2 :: List.replicate keccakState (.n 0)) &&
    as.any (isConstAt k1 2 0) && (monoOf as 40 m).isPerm [.n 0, k1] && as.any (isAddAt cond m (.n 1)) &&
    as.any (isConstAt k2 2 0) && (monoOf as 40 nx).isPerm [.n 0, k2] &&
    frameLoopOk fn tin && decide (s.msg.length = claimCells * G) &&
    (List.range (claimCells * G)).all (fun i => msgCellOk as (.n 3) (i % claimCells) (s.msg.getD i none)
      (witVar (as.flatMap atomWit) (i / claimCells))) &&
    decide ((as.flatMap atomWit).length = G) &&
    decide (16 * (claimCells * G) = rate * s.nb) && decide (0 < s.nb) && s.spOk &&
    decide (s.outTok (s.nb - 1) = tout) && s.more (s.nb - 1) &&
    decide (sItems (tb B) [] lp = [.ld false tin rec fsToken, .ld true tout rec (keccakState + fsToken), .kid]) &&
    decide (tokLoads (tb B) lp = [(tin, rec, fsToken), (tout, rec, keccakState + fsToken)]) &&
    noTokCopy (tb B) lp && fn.params.all (fun v => !tb B v) &&
    (pathsKeep fn.body [([], s)]).all (fun v => !tb B v && !(Stmt.tmpsList fn.body).contains v) &&
    (pathsToks [([], s)]).all (tb B) &&
    (pathsK fn.body).all (fun p => p.1.all fun c => !tb B c.1 && !(Stmt.tmpsList fn.body).contains c.1)

theorem leadAtoms_loop (c : V) (g : FnId) (args : List V) : ∀ as : List Atom,
    leadAtoms (as.map Stmt.atom ++ [Stmt.callIf c g args, Stmt.ret []]) = as
  | [] => rfl
  | a :: as => by rw [List.map_cons, List.cons_append, leadAtoms, leadAtoms_loop c g args as]

section

variable {L : FnId} {fn : Fn} {B : ℕ} {rec tin tout cond m k1 nx k2 : V} {G : ℕ}

/-- The parts of `AnyLoopOk`. -/
theorem AnyLoopOk.parts (h : AnyLoopOk L fn B rec tin tout cond m k1 nx k2 G = true) :
    fn.params = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6] ∧ fn.body = fn.body.dropLast ++ [.ret []] ∧
    fn.body.dropLast = (leadAtoms fn.body).map Stmt.atom ++
      [.callIf cond L [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]] ∧
    fn.body.dropLast.all Stmt.straight = true ∧ fn.body.dropLast.all sFlat = true ∧
    fn.body.dropLast.filterMap Stmt.callS = [(some cond, L, [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6], [])] ∧
    (monoOf (leadAtoms fn.body) 40 rec).isPerm (.n 2 :: List.replicate keccakState (.n 0)) = true ∧
    (leadAtoms fn.body).any (isConstAt k1 2 0) = true ∧ (monoOf (leadAtoms fn.body) 40 m).isPerm [.n 0, k1] = true ∧
    (leadAtoms fn.body).any (isAddAt cond m (.n 1)) = true ∧ (leadAtoms fn.body).any (isConstAt k2 2 0) = true ∧
    (monoOf (leadAtoms fn.body) 40 nx).isPerm [.n 0, k2] = true ∧
    frameLoopOk fn tin = true ∧ (loopSpec fn).msg.length = claimCells * G ∧
    (∀ i < claimCells * G, msgCellOk (leadAtoms fn.body) (.n 3) (i % claimCells) ((loopSpec fn).msg.getD i none)
      (witVar ((leadAtoms fn.body).flatMap atomWit) (i / claimCells)) = true) ∧
    ((leadAtoms fn.body).flatMap atomWit).length = G ∧
    16 * (claimCells * G) = rate * (loopSpec fn).nb ∧ 0 < (loopSpec fn).nb ∧ (loopSpec fn).spOk = true ∧
    (loopSpec fn).outTok ((loopSpec fn).nb - 1) = tout ∧ (loopSpec fn).more ((loopSpec fn).nb - 1) = true ∧
    sItems (tb B) [] fn.body.dropLast = [.ld false tin rec fsToken, .ld true tout rec (keccakState + fsToken), .kid] ∧
    tokLoads (tb B) fn.body.dropLast = [(tin, rec, fsToken), (tout, rec, keccakState + fsToken)] ∧
    noTokCopy (tb B) fn.body.dropLast = true ∧ fn.params.all (fun v => !tb B v) = true ∧
    (∀ v ∈ pathsKeep fn.body [([], loopSpec fn)], tb B v = false ∧ v ∉ Stmt.tmpsList fn.body) ∧
    (∀ v ∈ pathsToks [([], loopSpec fn)], tb B v = true) ∧
    (∀ p ∈ pathsL fn.body, ∀ c ∈ p.1, tb B c.1 = false ∧ c.1 ∉ Stmt.tmpsList fn.body) := by
  simp only [AnyLoopOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hp, hl, hlp, hs, hf, hc, hr, h1, hm, ha, h2, hn, hfl, hml, hld, hW, hnb, hnb0, hsp, ht, hmo, hsi, htl, hcp,
    hpa, hkp, htk, hgd⟩ := h
  refine ⟨hp, ?_, ?_, hs, hf, hc, hr, h1, hm, ha, h2, hn, hfl, hml,
    fun i hi => List.all_eq_true.mp hld i (List.mem_range.mpr hi), hW, hnb, hnb0, hsp, ht, hmo, hsi, htl,
    hcp, hpa, fun v hv => ?_, fun v hv => List.all_eq_true.mp htk v hv, fun p hp c hc => ?_⟩
  · split at hl
    · rename_i h'
      rw [List.getLast?_eq_some_iff] at h'
      obtain ⟨l, hl'⟩ := h'
      rw [hl', List.dropLast_concat]
    · exact absurd hl (by simp)
  · obtain ⟨⟨as', q⟩, hsl, he⟩ := Option.map_eq_some_iff.mp hlp
    obtain rfl : q = (cond, L, [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]) := he
    rw [splitLoop_eq hsl, leadAtoms_loop, show as'.map Stmt.atom ++
      [Stmt.callIf cond L [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6], Stmt.ret []] = (as'.map Stmt.atom ++
      [Stmt.callIf cond L [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]]) ++ [Stmt.ret []] by simp, List.dropLast_concat]
  · have := List.all_eq_true.mp hkp v hv
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this
  · rw [← pathsK_eq] at hp
    have := List.all_eq_true.mp (List.all_eq_true.mp hgd p hp) c hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
    exact this

end

/-! ## The iterations -/

/-- **A frame loop of the walk by hinted indices from iteration `j`, `d + 1` iterations left**: it pops `G (d + 1)`
entries; popping the indices of claims `I0 + G j ..< I0 + G (j + d + 1)` (`idxPops`) of a child's list on the
memory (`ChildMem`), its accesses are record `i`'s read and record `i + 1`'s store for each `j ≤ i < m`, and every
heap giving record `i` the state `T i` decorates it, when `T` steps by each frame's claims. -/
theorem anyLoop_own {L : FnId} {fn : Fn} {B : ℕ} {rec tin tout cond m k1 nx k2 : V} {G : ℕ}
    (hfind : coreProgram.find? L = some fn) (hfree : L ∉ freeFns)
    (hok : AnyLoopOk L fn B rec tin tout cond m k1 nx k2 G = true) {tk : FnId → V → Bool}
    (htk : ∀ v, tk L v = tb B v) {rdm : Reader} {M cb eP rg Lr N I0 : ℕ} {o : ℕ → ℕ} {cells : List E}
    {mks : ℕ → E} (hM : M < 2 ^ 64 - 1) (hmem : ChildMem rdm rg eP Lr N o cells mks) (hN : I0 + G * M ≤ N)
    {T : ℕ → KeccakState}
    (hT : ∀ i < M, T (i + 1) = absorbChunks (loopSpec fn).nb (T i) (cellsBytes (cellsOf cells (I0 + G * i) G)))
    {rv mk lg : E} :
    ∀ (d j : ℕ) (t : Tree), j + d + 1 = M → t.name = L →
      t.Valid coreProgram rdm [gen ^ j, gen ^ M, gen ^ cb, gen ^ eP, rv, mk, lg] [] →
      (t.pops coreProgram rdm).length = G * (d + 1) ∧
      (t.pops coreProgram rdm = idxPops o (I0 + G * j) (G * (d + 1)) →
        t.accs coreProgram tk = loopAccs cb j d ∧
        ∀ H : K → KeccakState, (∀ i, j ≤ i → i ≤ M → H (recTok cb i) = T i) →
          ∃ dd, ∀ ins outs, t.KSpec coreProgram tk H dd ins outs) := by
  obtain ⟨hpar, hbody, hlp, hst, hfl, hcs, hrec, hk1, hmm, hcond, hk2, hnx, hflo, hml, hmsg, hW, hnb, hnb0, hsp,
    hto, hmo, hsi, htl, hcp, hpa, hkp, htks, hgd⟩ := AnyLoopOk.parts hok
  set as := leadAtoms fn.body with has
  have hstruct : ∀ σ, walk σ fn.body = .ret (fn.body.dropLast.flatMap (flEvs σ)) [] := fun σ => by
    rw [hbody, walk_straight σ [] _ hst, flEvs_straight σ _ hst, List.dropLast_concat]
  have hown : ∀ (σ : Val) (ks : List (List Pop)), splice rdm σ (fn.body.dropLast.flatMap (flEvs σ)) ks =
      (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) ++ ks.headD [] := by
    intro σ ks
    have he : flEvs σ (.callIf cond L [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]) =
        [.inK cond, if σ cond = 0 then .skip L [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]
          else .call L [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6] []] := rfl
    rw [hlp, List.flatMap_append, atoms_flEvs, List.flatMap_cons, List.flatMap_nil, List.append_nil, he,
      splice_append_of_calls_nil _ _ (vp_calls_atoms as), vp_evPops_atoms, flatMap_atom_pops]
    congr 1
    split <;> simp [splice]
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
    have hv0 := hv
    obtain ⟨fn, hf', hp, es, vs, hw, -, hes, hk⟩ := hv
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    rw [hpar] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hp
    have hw0 := hw
    rw [hstruct σ, Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    have hat : ∀ a ∈ as, a.Holds rdm σ := fun a ha =>
      lead_holds hw hes (List.any_eq_true.mpr ⟨a, ha, atomEqb_self a⟩)
    -- the node's words
    have vrec : σ rec = gen ^ cb * (gen ^ j) ^ keccakState := by
      rw [mono_sound hat 40, (List.isPerm_iff.mp hrec).map σ |>.prod_eq]
      simp [p0, p2, List.prod_replicate]
    have vnx : σ nx = gen ^ (j + 1) := by
      rw [mono_sound hat 40, (List.isPerm_iff.mp hnx).map σ |>.prod_eq]
      simp [p0, const_sound hk2 hat, word_gen, pow_succ]
    have vcond : σ cond = gen ^ (j + 1) + gen ^ M := by
      rw [add_sound hcond hat, mono_sound hat 40 m, (List.isPerm_iff.mp hmm).map σ |>.prod_eq]
      simp [p0, p1, const_sound hk1 hat, word_gen, pow_succ]
    -- the node's pops
    have hpk : (Memory.Tree.node L σ bufs kids).pops coreProgram rdm =
        (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) ++
          (Tree.popsKids coreProgram rdm kids).headD [] := by
      rw [Tree.pops_node hfind (hstruct σ), hown]
    have hlenW : ((as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ))).length = G := by
      rw [List.length_map, hW]
    -- the frame's message and state, from its pops
    have hstate : ((as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o (I0 + G * j) G) →
        (loopSpec fn).state σ (T j) (loopSpec fn).nb = T (j + 1) := by
      intro hpo
      have hvals : (loopSpec fn).vals σ = cellsOf cells (I0 + G * j) G := by
        refine idx_vals hml hmsg hat p3 hpo hmem ?_
        have : G * (j + 1) ≤ G * M := Nat.mul_le_mul_left _ (by omega)
        rw [Nat.mul_succ] at this; omega
      rw [hT j (by omega), ChainSpec.state, ChainSpec.words, show (loopSpec fn).final = false from rfl, hvals]
      rfl
    have htk' : tk L = tb B := funext htk
    -- the decoration
    set sp := (loopSpec fn).spOf σ (T j) with hsp_def
    have hspS : (loopSpec fn).Sp sp σ (T j) := ChainSpec.sp_spOf hsp σ (fun h => by
      simp only [frameLoopOk, Bool.and_eq_true, decide_eq_true_eq] at hflo
      rw [hflo.2] at h; cases h)
    have hinit : (loopSpec fn).init = some tin := by
      simp only [frameLoopOk, Bool.and_eq_true, decide_eq_true_eq] at hflo; exact hflo.2
    have hspin : sp tin = T j := hspS.1 tin hinit
    have hspout : (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o (I0 + G * j) G →
        sp tout = T (j + 1) := by
      intro hpo
      have hlt : (loopSpec fn).nb - 1 < (loopSpec fn).nb := by omega
      have := (hspS.2.2 _ hlt hmo).2
      rw [show (loopSpec fn).nb - 1 + 1 = (loopSpec fn).nb by omega, hstate hpo] at this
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
    have hacc : (Memory.Tree.node L σ bufs kids).accs coreProgram tk =
        realize σ (sItems (tk L) [] fn.body.dropLast) (Tree.accsKids coreProgram tk kids) := by
      rw [accs_node hfind (hstruct σ), hpar]
      have hnil : [V.n 0, V.n 1, V.n 2, V.n 3, V.n 4, V.n 5, V.n 6].filter (tk L) = [] := by
        have := hpa; rw [hpar] at this
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at this
        simp [htk, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2]
      rw [hnil, evAccs_flat _ _ _ hfl]
    rw [htk'] at hacc
    -- the loads' clause
    have hload : ∀ (H : K → KeccakState), H (recTok cb j) = T j → H (recTok cb (j + 1)) = T (j + 1) →
        (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o (I0 + G * j) G →
        ∀ x p off, Ev.atom (.load x p off) ∈ fn.body.dropLast.flatMap (flEvs σ) → tk L x = true →
          sp x = H ((σ p).limb 0 * addressOfIndex off) := by
      intro H h0 h1 hpo x p off hx ht
      rw [htk] at ht
      have hm := mem_tokLoads (atom_mem_flat hfl hx) ht
      rw [htl] at hm
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [hspin, vrec, recTok_eq, ← h0]; rfl
      · rw [hspout hpo, vrec, recTok_eq, ← h1, recTok]
        congr 1
    -- the node's clauses but its callee
    have hnode : ∀ (H : K → KeccakState) (ds : List KDec) ins outs,
        H (recTok cb j) = T j → H (recTok cb (j + 1)) = T (j + 1) →
        (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o (I0 + G * j) G →
        Tree.KSpecKids coreProgram tk H sp (calls (fn.body.dropLast.flatMap (flEvs σ))) kids ds →
        (Memory.Tree.node L σ bufs kids).KSpec coreProgram tk H (.node sp [] ds) ins outs := by
      intro H ds ins outs h0 h1 hpo hks
      rw [Tree.KSpec]
      refine ⟨hknode, fn, fn.body.dropLast.flatMap (flEvs σ), [], hfind, hstruct σ, fun i p hp ht => ?_,
        fun i p hp => by simp at hp, fun x y hx ht => ?_, hload H h0 h1 hpo, hks⟩
      · rw [htk] at ht
        have := List.all_eq_true.mp hpa p (List.mem_of_getElem? hp)
        rw [ht] at this; cases this
      · have hm := atom_mem_flat hfl hx
        have := List.all_eq_true.mp hcp _ hm
        simp only [htk] at ht
        simp [ht] at this
    have hcalls : calls (fn.body.dropLast.flatMap (flEvs σ)) =
        [⟨L, [nx, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6], [], decide (σ cond ≠ 0)⟩] := by
      rw [← flEvs_straight σ _ hst, (straight_parts σ _ hst).2.2.2, hcs]; rfl
    rw [hcalls] at hk
    have hsl : ldAddr σ rec fsToken = recTok cb j := by
      rw [ldAddr, vrec, recTok_eq]; rfl
    have hsl' : ldAddr σ rec (keccakState + fsToken) = recTok cb (j + 1) := by
      rw [ldAddr, vrec, recTok_eq, recTok]; congr 1
    have hsplit : ∀ (P : List Pop) (D : ℕ), (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) ++ P =
        idxPops o (I0 + G * j) (G * (D + 1)) →
        (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = idxPops o (I0 + G * j) G ∧
          P = idxPops o (I0 + G * (j + 1)) (G * D) := by
      intro P D h
      rw [show G * (D + 1) = G + G * D by ring, ← idxPops_append,
        show I0 + G * j + G = I0 + G * (j + 1) by ring] at h
      exact List.append_inj h (by rw [hlenW, length_idxPops])
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      by_cases hlast : j + 1 = M
      · first
        | exact absurd hjd (by omega)
        | (have hc0 : σ cond = 0 := vcond.trans (hlast ▸ CharTwo.add_self_eq_zero _)
           simp only [hc0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
           obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
           have hpk' : (Memory.Tree.node L σ bufs [Memory.Tree.phantom g σk]).pops coreProgram rdm =
               (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) ++ [] := by
             rw [hpk, Tree.popsKids, Tree.popsKids, Tree.pops]; rfl
           refine ⟨by rw [hpk', List.append_nil, hlenW]; ring, fun hpo => ?_⟩
           obtain ⟨hpo1, -⟩ := hsplit [] 0 (by rw [← hpk']; exact hpo)
           refine ⟨?_, fun H hH => ⟨.node sp [] [KDec.none], fun ins outs => hnode H _ ins outs
             (hH j le_rfl (by omega)) (hH (j + 1) (by omega) (by omega)) hpo1 ?_⟩⟩
           · rw [hacc, hsi, Tree.accsKids, accs_phantom, Tree.accsKids]
             simp [realize, loopAccs, hsl, hsl']
           · rw [hcalls, Tree.KSpecKids, Tree.KSpecKids]
             exact ⟨fun _ => by rw [Tree.KSpec]; trivial, trivial⟩)
      · first
        | exact absurd hjd (by omega)
        | (have hc0 : σ cond ≠ 0 := fun h => absurd ((gen_add_gen_eq_zero (by omega) hM).mp (vcond ▸ h)) (by omega)
           simp only [hc0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
           rw [vnx, p1, p2, p3, p4, p5, p6] at hkv
           obtain ⟨hkl, hkk⟩ := ih (j + 1) k (by omega) hkn hkv
           have hpk' : (Memory.Tree.node L σ bufs [k]).pops coreProgram rdm =
               (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) ++ k.pops coreProgram rdm := by
             rw [hpk, Tree.popsKids, Tree.popsKids]; rfl
           refine ⟨by rw [hpk', List.length_append, hlenW, hkl]; ring, fun hpo => ?_⟩
           obtain ⟨hpo1, hpo2⟩ := hsplit _ (d + 1) (by rw [← hpk']; exact hpo)
           obtain ⟨hka, hkK⟩ := hkk hpo2
           refine ⟨?_, fun H hH => ?_⟩
           · rw [hacc, hsi, Tree.accsKids, Tree.accsKids, hka]
             simp only [realize, List.append_nil, loopAccs, hsl, hsl']
             rw [List.range'_succ, List.flatMap_cons]
             rfl
           · obtain ⟨dk, hdk⟩ := hkK H fun i h1 h2 => hH i (by omega) h2
             refine ⟨.node sp [] [dk], fun ins outs => hnode H _ ins outs (hH j le_rfl (by omega))
               (hH (j + 1) (by omega) (by omega)) hpo1 ?_⟩
             rw [hcalls, Tree.KSpecKids, Tree.KSpecKids]
             exact ⟨fun _ => hdk _ _, trivial⟩)
    · exact hk.2.2.elim

end

end LeanVM.Guest.B1.Digest
