/-
  LeanVM.Guest.B1.Digest.MonoOwnLoop

  A gap walk's frame loop owns no token cell but reads and writes its chain's records: its token accesses, the walk's
  slot and entry it leaves in the last record, and its spec decoration, iteration by iteration.
-/

module

public import LeanVM.Guest.B1.Digest.MonoOwnWalk
import LeanVM.Guest.B1.Da.AtBase
import Mathlib.Tactic.Ring

/-!
# A gap walk's frame loop

Iteration `j` of `child_claim_list_mono_loop{0,1,2}` on `[g^j, g^M, g^c, base]` reads record `j` of the chain at
`g^c` (records of `MONO_REC` words: the token at `FS_TOKEN`, the walk's slot and entry after it), walks `G` claims
past its popped gaps, hashes their cells continuing record `j`'s token, and stores the token and the walk's next slot
and entry in record `j + 1`; then it continues at `g^(j + 1)` while `j + 1 ≠ M`.

`MLoopOk`: the static shape of such a loop, its kinds read through the token bits `B` (`tb B`), decided on its body.
`mloop_own`: on a valid tree from iteration `j` popping the gaps of its claims, record `j` holding the walk's slot
and entry before claim `s0 + G j` (`RecWalk`), the accesses are record `i`'s read and record `i + 1`'s store for each
`j ≤ i < M`, record `M` holds the walk's before claim `s0 + G M`, and every heap giving record `i` the state `T i`
decorates the tree, when `T` steps by each frame's claims.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The address of record `i`'s token in a gap walk's chain at `g^c`. -/
def mrecTok (c i : ℕ) : K := addressOfIndex (c + monoRec * i + fsToken)

/-- Iterations `j … j + n - 1` of a gap walk's frame loop: each reads its record's token, stores the next one's. -/
def mrecRun (c j n : ℕ) : List TokAcc :=
  (List.range' j n).flatMap fun i => [(false, mrecTok c i), (true, mrecTok c (i + 1))]

theorem mrecTok_shift (c a i : ℕ) : mrecTok (c + monoRec * a) i = mrecTok c (a + i) := by
  simp only [mrecTok]; ring_nf

theorem mrecRun_shift (c a j n : ℕ) : mrecRun (c + monoRec * a) j n = mrecRun c (a + j) n := by
  simp only [mrecRun]
  rw [← List.map_add_range']
  simp only [List.flatMap_map, mrecTok_shift, Nat.add_assoc]

theorem mrecRun_append (c j m n : ℕ) : mrecRun c j m ++ mrecRun c (j + m) n = mrecRun c j (m + n) := by
  simp only [mrecRun]
  rw [← List.flatMap_append, List.range'_append_1]

theorem mrecRun_succ (c j m : ℕ) :
    mrecRun c j (m + 1) = (false, mrecTok c j) :: (true, mrecTok c (j + 1)) :: mrecRun c (j + 1) m := by
  simp [mrecRun, List.range'_succ]

/-- **A gap walk's frame loop's shape**: parameters `[x, n, c, mark]`, its atoms then the call continuing the loop at
`nx = x·g` under `cond = x·g + n`, then `ret []`; its record `rec = c·x^MONO_REC`, the walk's slot `cp` and entry `ep`
loaded from it; its `G` gap hints; the next slot `cv` and entry `ev` (the walk's after the gaps, times `g^G` and
`g^(2 G)`, the constants `kc`, `ke`) stored in the next record; its frame's message the claims' cells past the gaps;
its chain continuing the token `tin` loaded from the record, storing its last token `tout` in the next; its kinds
(`tb B`) as for `LoopOk`. -/
noncomputable def MLoopOk (L : FnId) (fn : Fn) (B : ℕ) (rec cp ep tin tout cond m k1 nx k2 kc ke cv ev : V)
    (G cw ew : ℕ) : Bool :=
  let lp := fn.body.dropLast
  let as := leadAtoms fn.body
  let ws := as.flatMap atomWit
  let s := loopSpec fn
  decide (fn.params = [.n 0, .n 1, .n 2, .n 3]) &&
    stmtsEqb fn.body (as.map Stmt.atom ++ [Stmt.callIf cond L [nx, .n 1, .n 2, .n 3], Stmt.ret []]) &&
    lp.all Stmt.straight && lp.all sFlat &&
    decide (lp.filterMap Stmt.callS = [(some cond, L, [nx, .n 1, .n 2, .n 3], [])]) &&
    (monoOf as 40 rec).isPerm (.n 2 :: List.replicate monoRec (.n 0)) &&
    as.any (isConstAt k1 2 0) && (monoOf as 40 m).isPerm [.n 0, k1] && as.any (isAddAt cond m (.n 1)) &&
    as.any (isConstAt k2 2 0) && (monoOf as 40 nx).isPerm [.n 0, k2] &&
    loadedAt as cp rec keccakState && loadedAt as ep rec (keccakState + 1) && decide (ws.length = G) &&
    (match covPtr as ws cp G, gapPtr as ws ep G with
      | some cq, some eq => decide (mulBy as cq kc = some cv) && decide (mulBy as eq ke = some ev)
      | _, _ => false) &&
    as.any (isConstAt kc cw 0) && as.any (isConstAt ke ew 0) &&
    loadedAt as cv rec (monoRec + keccakState) && loadedAt as ev rec (monoRec + keccakState + 1) &&
    frameLoopOk fn tin && decide (s.msg.length = claimCells * G) &&
    (List.range (claimCells * G)).all (fun i =>
      msgCellAt as i (s.msg.getD i none) (gapPtr as ws ep (i / claimCells + 1))) &&
    decide (16 * (claimCells * G) = rate * s.nb) && decide (0 < s.nb) && s.spOk &&
    decide (s.outTok (s.nb - 1) = tout) && s.more (s.nb - 1) &&
    decide (sItems (tb B) [] lp = [.ld false tin rec fsToken, .ld true tout rec (monoRec + fsToken), .kid]) &&
    decide (tokLoads (tb B) lp = [(tin, rec, fsToken), (tout, rec, monoRec + fsToken)]) &&
    noTokCopy (tb B) lp && fn.params.all (fun v => !tb B v) &&
    (pathsKeep fn.body [([], s)]).all (fun v => !tb B v && !(Stmt.tmpsList fn.body).contains v) &&
    (pathsToks [([], s)]).all (tb B) &&
    (pathsK fn.body).all (fun p => p.1.all fun c => !tb B c.1 && !(Stmt.tmpsList fn.body).contains c.1)

theorem splice_atoms_callIf {rd : Reader} {σ : Val} (as : List Atom) (c : V) (g : FnId) (args : List V)
    (ks : List (List Pop)) :
    splice rd σ ((as.map Stmt.atom ++ [Stmt.callIf c g args]).flatMap (flEvs σ)) ks =
      as.flatMap (Atom.pops rd σ) ++ ks.headD [] := by
  induction as with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, flEvs,
      Main.slEvs, List.flatMap_nil]
    split <;> simp [splice]
  | cons a as ih =>
    simp only [List.map_cons, List.cons_append, List.flatMap_cons, List.append_assoc] at ih ⊢
    rw [show flEvs σ (Stmt.atom a) = [Ev.atom a] from rfl, List.singleton_append, splice, ih]

/-- **A gap walk's frame loop from iteration `j`, `d + 1` iterations left**: its accesses, the walk it leaves in
record `M`, and its decoration, from record `i`'s state `T i` for `j ≤ i ≤ M`, each frame stepping it. -/
theorem mloop_own {L : FnId} {fn : Fn} {B : ℕ} {rec cp ep tin tout cond m k1 nx k2 kc ke cv ev : V}
    {G cw ew : ℕ} (hfind : coreProgram.find? L = some fn) (hfree : L ∉ freeFns)
    (hok : MLoopOk L fn B rec cp ep tin tout cond m k1 nx k2 kc ke cv ev G cw ew = true)
    (hcw : word cw 0 = gen ^ G) (hew : word ew 0 = gen ^ (claimCells * G)) (hG : 0 < G) {tk : FnId → V → Bool}
    (htk : ∀ v, tk L v = tb B v) {rd : Reader} {rg eP Ln n : ℕ} {o : ℕ → ℕ} {cells : List E} {mks : ℕ → E}
    (hmem : ChildMem rd rg eP Ln n o cells mks) (hinc : ∀ i < n, mStart o i ≤ o i) {M c s0 : ℕ} {base : E}
    (hM : M < 2 ^ 64 - 1) (hn : s0 + G * M ≤ n) {T : ℕ → KeccakState}
    (hT : ∀ i < M, T (i + 1) = absorbChunks (loopSpec fn).nb (T i) (cellsBytes (cellsOf cells (s0 + G * i) G))) :
    ∀ (d j : ℕ) (t : Tree) (rest : List Pop) (R : ℕ), j + d + 1 = M → t.name = L →
      t.Valid coreProgram rd [gen ^ j, gen ^ M, gen ^ c, base] [] →
      t.pops coreProgram rd ++ rest = gapPops o (s0 + G * j) (G * (d + 1) + R) →
      RecWalk rd c rg eP o j (s0 + G * j) →
      t.pops coreProgram rd = gapPops o (s0 + G * j) (G * (d + 1)) ∧ t.accs coreProgram tk = mrecRun c j (d + 1) ∧ RecWalk rd c rg eP o M (s0 + G * M) ∧
      ∀ H : K → KeccakState, (∀ i, j ≤ i → i ≤ M → H (mrecTok c i) = T i) →
        ∃ dd, ∀ ins outs, t.KSpec coreProgram tk H dd ins outs := by
  simp only [MLoopOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hpar, hbody', hst, hfl, hcs, hrec, hk1, hmm, hcond, hk2, hnx, hlc, hle, hwl, hcq, hkc, hke, hsc, hse, hflo,
    hml, hld, hnb, hnb0, hsp, hto, hmo, hsi, htl, hcp, hpa, hkp, htks, hgd⟩ := hok
  obtain ⟨cq, eq, hcq', heq', hcv, hev⟩ : ∃ cq eq, covPtr (leadAtoms fn.body) ((leadAtoms fn.body).flatMap atomWit) cp G
      = some cq ∧ gapPtr (leadAtoms fn.body) ((leadAtoms fn.body).flatMap atomWit) ep G = some eq ∧
      mulBy (leadAtoms fn.body) cq kc = some cv ∧ mulBy (leadAtoms fn.body) eq ke = some ev := by
    split at hcq
    · rename_i cq eq h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcq
      exact ⟨cq, eq, h1, h2, hcq.1, hcq.2⟩
    · exact absurd hcq (by simp)
  replace hbody' := stmtsEqb_sound hbody'
  set as := leadAtoms fn.body with has
  have hdl : fn.body.dropLast = as.map Stmt.atom ++ [Stmt.callIf cond L [nx, .n 1, .n 2, .n 3]] := by
    rw [hbody', show as.map Stmt.atom ++ [Stmt.callIf cond L [nx, .n 1, .n 2, .n 3], Stmt.ret []] =
      (as.map Stmt.atom ++ [Stmt.callIf cond L [nx, .n 1, .n 2, .n 3]]) ++ [Stmt.ret []] by simp, List.dropLast_concat]
  have hbody : fn.body = fn.body.dropLast ++ [.ret []] := by
    rw [hdl, hbody']; simp
  have hstruct : ∀ σ, walk σ fn.body = .ret (fn.body.dropLast.flatMap (flEvs σ)) [] := fun σ => by
    rw [hbody, walk_straight σ [] _ hst, flEvs_straight σ _ hst, List.dropLast_concat]
  have hld' : ∀ i < claimCells * G, msgCellAt as i ((loopSpec fn).msg.getD i none)
      (gapPtr as (as.flatMap atomWit) ep (i / claimCells + 1)) = true := fun i hi =>
    List.all_eq_true.mp hld i (List.mem_range.mpr hi)
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rest R hjd hn hv hpo hrw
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
    obtain ⟨p0, p1, p2, p3⟩ := hp
    have hw0 := hw
    rw [hstruct σ, Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    have hat : ∀ a ∈ as, a.Holds rd σ := fun a ha =>
      lead_holds hw hes (List.any_eq_true.mpr ⟨a, ha, atomEqb_self a⟩)
    set S := s0 + G * j with hS
    have hSG : S + G ≤ n := by
      have : G * (j + 1) ≤ G * M := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ] at this; omega
    have hinc' : ∀ i < G, mStart o (S + i) ≤ o (S + i) := fun i hi => hinc _ (by omega)
    -- the node's words
    have vrec : σ rec = gen ^ (c + monoRec * j) := by
      rw [mono_sound hat 40, (List.isPerm_iff.mp hrec).map σ |>.prod_eq]
      simp only [List.map_cons, List.map_replicate, List.prod_cons, List.prod_replicate, p0, p2]
      exact rec_pow c j
    have vnx : σ nx = gen ^ (j + 1) := by
      rw [mono_sound hat 40, (List.isPerm_iff.mp hnx).map σ |>.prod_eq]
      simp [p0, const_sound hk2 hat, word_gen, pow_succ]
    have vcond : σ cond = gen ^ (j + 1) + gen ^ M := by
      rw [add_sound hcond hat, mono_sound hat 40 m, (List.isPerm_iff.mp hmm).map σ |>.prod_eq]
      simp [p0, p1, const_sound hk1 hat, word_gen, pow_succ]
    -- the pops
    obtain ⟨k, rest, rfl⟩ : ∃ k rest, kids = k :: rest := by
      have hcalls : calls (fn.body.dropLast.flatMap (flEvs σ)) = [⟨L, [nx, .n 1, .n 2, .n 3], [], decide (σ cond ≠ 0)⟩] := by
        rw [← flEvs_straight σ _ hst, (straight_parts σ _ hst).2.2.2, hcs]; rfl
      rw [hcalls] at hk
      cases kids with
      | nil => exact hk.elim
      | cons k rest => exact ⟨k, rest, rfl⟩
    have hpops0 : (Memory.Tree.node L σ bufs (k :: rest)).pops coreProgram rd =
        ((as.flatMap atomWit).map fun q => (q.1, q.2.words rd σ)) ++ k.pops coreProgram rd := by
      rw [Tree.pops_node hfind (hstruct σ), hdl, splice_atoms_callIf, flatMap_atom_pops]
      rfl
    rw [hpops0, List.append_assoc, show ∀ x, G * (x + 1) + R = G + (G * x + R) from fun x => by ring] at hpo
    obtain ⟨hown, hkp0⟩ := gapPops_split hpo (by rw [List.length_map]; exact hwl)
    -- the walk
    have vcp : σ cp = gen ^ (rg + mStart o S) := by
      have := loadedAt_sound hlc hat
      rw [vrec] at this
      exact loadHolds_eq this hrw.1
    have vep : σ ep = gen ^ (eP + claimCells * mStart o S) := by
      have := loadedAt_sound hle hat
      rw [vrec] at this
      exact loadHolds_eq this hrw.2
    obtain ⟨vcv, vev⟩ := walk_next hat hG hown hinc' vcp vep hcq' heq' hcv hev
      (by rw [const_sound hkc hat, hcw]) (by rw [const_sound hke hat, hew])
    have hrw' : RecWalk rd c rg eP o (j + 1) (s0 + G * (j + 1)) := by
      have h1 := loadedAt_sound hsc hat
      have h2 := loadedAt_sound hse hat
      rw [vrec, vcv, loadHolds_gpow (a' := c + monoRec * (j + 1)) (off' := keccakState) (by ring)] at h1
      rw [vrec, vev, loadHolds_gpow (a' := c + monoRec * (j + 1)) (off' := keccakState + 1) (by ring)] at h2
      rw [show s0 + G * (j + 1) = S + G by rw [hS]; ring]
      exact ⟨h1, h2⟩
    -- the frame's message
    have hvals : (loopSpec fn).vals σ = cellsOf cells S G :=
      gap_vals hml hld' hat vep hown hinc' hmem hSG
    have hstate : (loopSpec fn).state σ (T j) (loopSpec fn).nb = T (j + 1) := by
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
    have hspout : sp tout = T (j + 1) := by
      have hlt : (loopSpec fn).nb - 1 < (loopSpec fn).nb := by omega
      have := (hspS.2.2 _ hlt hmo).2
      rw [show (loopSpec fn).nb - 1 + 1 = (loopSpec fn).nb by omega, hstate] at this
      rw [← hto]; exact this
    have hknode : KNode coreProgram tk L σ sp [] := by
      simp only [frameLoopOk, Bool.and_eq_true] at hflo
      refine KNode.of_paths hfind hfree hflo.1.1 hflo.1.2 (fun v hv => ?_) (fun p hp c hc => ?_)
        (fun v hv => by rw [htk]; exact List.all_eq_true.mp htks v hv) (hstruct σ) fun gs hgs _ _ _ _ _ => ?_
      · have := List.all_eq_true.mp hkp v hv
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
        refine ⟨by rw [htk]; exact this.1, ?_⟩
        simp only [Program.temps, hfind]; exact this.2
      · rw [← pathsK_eq] at hp
        have := List.all_eq_true.mp (List.all_eq_true.mp hgd p hp) c hc
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at this
        refine ⟨by rw [htk]; exact this.1, ?_⟩
        simp only [Program.temps, hfind]; exact this.2
      · rw [List.mem_singleton] at hgs
        subst hgs
        exact ⟨T j, hspS, fun h => absurd h (by simp [loopSpec, frameSpec])⟩
    -- the accesses of the node
    have hacc : (Memory.Tree.node L σ bufs (k :: rest)).accs coreProgram tk =
        realize σ (sItems (tb B) [] fn.body.dropLast) (Tree.accsKids coreProgram tk (k :: rest)) := by
      rw [accs_node hfind (hstruct σ), hpar]
      have hnil : [V.n 0, V.n 1, V.n 2, V.n 3].filter (tk L) = [] := by
        have := hpa; rw [hpar] at this
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at this
        simp [htk, this.1, this.2.1, this.2.2.1, this.2.2.2]
      rw [hnil, evAccs_flat _ _ _ hfl, htk']
    have hsl : ldAddr σ rec fsToken = mrecTok c j := by
      rw [ldAddr, vrec, Da.limb0_gen_pow_mul]; rfl
    have hsl' : ldAddr σ rec (monoRec + fsToken) = mrecTok c (j + 1) := by
      rw [ldAddr, vrec, Da.limb0_gen_pow_mul, mrecTok]; ring_nf
    -- the loads' clause
    have hload : ∀ (H : K → KeccakState), H (mrecTok c j) = T j → H (mrecTok c (j + 1)) = T (j + 1) →
        ∀ x p off, Ev.atom (.load x p off) ∈ fn.body.dropLast.flatMap (flEvs σ) → tk L x = true →
          sp x = H ((σ p).limb 0 * addressOfIndex off) := by
      intro H h0 h1 x p off hx ht
      rw [htk] at ht
      have hm := mem_tokLoads (atom_mem_flat hfl hx) ht
      rw [htl] at hm
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [hspin, ← h0, ← hsl]; rfl
      · rw [hspout, ← h1, ← hsl']; rfl
    -- the node's clauses but its callee
    have hnode : ∀ (H : K → KeccakState) (ds : List KDec) ins outs,
        H (mrecTok c j) = T j → H (mrecTok c (j + 1)) = T (j + 1) →
        Tree.KSpecKids coreProgram tk H sp (calls (fn.body.dropLast.flatMap (flEvs σ))) (k :: rest) ds →
        (Memory.Tree.node L σ bufs (k :: rest)).KSpec coreProgram tk H (.node sp [] ds) ins outs := by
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
    obtain _ | ⟨k', ks⟩ := rest
    · obtain ⟨hkn, hkv, -⟩ := hk
      by_cases hlast : j + 1 = M
      · first
        | exact absurd hjd (by omega)
        | (have hc0 : σ cond = 0 := vcond.trans (hlast ▸ CharTwo.add_self_eq_zero _)
           simp only [hc0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
           obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
           refine ⟨by rw [hpops0, hown, show (Tree.phantom g σk).pops coreProgram rd = [] by rw [Tree.pops],
             List.append_nil, hS, Nat.zero_add, Nat.mul_one], ?_, by rw [← hlast]; exact hrw', fun H hH => ⟨.node sp [] [KDec.none], fun ins outs =>
             hnode H _ ins outs (hH j le_rfl (by omega)) (hH (j + 1) (by omega) (by omega)) ?_⟩⟩
           · rw [hacc, hsi, Tree.accsKids, accs_phantom, Tree.accsKids]
             simp [realize, mrecRun, hsl, hsl']
           · rw [hcalls, Tree.KSpecKids, Tree.KSpecKids]
             exact ⟨fun _ => by rw [Tree.KSpec]; trivial, trivial⟩)
      · first
        | exact absurd hjd (by omega)
        | (have hc0 : σ cond ≠ 0 := fun h => absurd ((gen_add_gen_eq_zero (by omega) hM).mp (vcond ▸ h)) (by omega)
           simp only [hc0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
           rw [vnx, p1, p2, p3] at hkv
           obtain ⟨hkpo, hka, hkw, hkk⟩ := ih (j + 1) k rest R (by omega) hkn hkv
             (by rw [hkp0, show s0 + G * (j + 1) = S + G by rw [hS]; ring]) hrw'
           refine ⟨?_, ?_, hkw, fun H hH => ?_⟩
           · rw [hpops0, hown, hkpo, show s0 + G * (j + 1) = S + G by rw [hS]; ring, gapPops_append]
             congr 1; ring
           · rw [hacc, hsi, Tree.accsKids, Tree.accsKids, hka]
             simp only [realize, List.append_nil, hsl, hsl']
             rw [mrecRun_succ]
             rfl
           · obtain ⟨dk, hdk⟩ := hkk H fun i h1 h2 => hH i (by omega) h2
             refine ⟨.node sp [] [dk], fun ins outs => hnode H _ ins outs (hH j le_rfl (by omega))
               (hH (j + 1) (by omega) (by omega)) ?_⟩
             rw [hcalls, Tree.KSpecKids, Tree.KSpecKids]
             exact ⟨fun _ => hdk _ _, trivial⟩)
    · exact hk.2.2.elim

end

end LeanVM.Guest.B1.Digest
