/-
  LeanVM.Guest.B1.Digest.MonoPlain

  `child_claim_list_mono`'s tree reads, but its token loads, only its claims' coverage slots and cells and the walk's
  slot and entry its records hold, and its token loads only its records' token cells; so its plain reads miss its
  token cells.
-/

module

public import LeanVM.Guest.B1.Digest.ChildPtrs
public import LeanVM.Guest.B1.Digest.MonoOwnK
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_mono
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.Memory.RetokWin
import Mathlib.Tactic.Ring

/-!
# The gap walk's plain reads

A child's list on `n` claims at slots `o j` of a coverage table at `g^rg` and a claims table at `g^eP`, its gaps
popped, its chain buffer at `g^c0` of records `0 … F` (`F` frames): every read of the walk's tree but a token load
is a coverage word `rg + o j`, a cell `eP + 2 o j + c`, or word `3` or `4` of a record (`mData`), and every token
access is at word `2` of a record (`mTok`). Each function reads through its claims' pointers (`monoPtrs`) and its
records, decided on its body: a frame loop (`mloop_plain`), a last claims' function (`mlast_plain`),
`child_claim_list_mono` (`mono_plain`). `mono_plainIn`: on a placed tree, `Tree.PlainIn` on the tables.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## The records' words -/

/-- **Word `3` or `4` of record `r ≤ F`** of a chain at `c`: the walk's slot and entry. -/
def mData (c F i : ℕ) : Prop :=
  ∃ r ≤ F, i = c + monoRec * r + keccakState ∨ i = c + monoRec * r + keccakState + 1

/-- **The token word of record `r ≤ F`** of a chain at `c`. -/
def mTok (c F i : ℕ) : Prop := ∃ r ≤ F, i = c + monoRec * r + fsToken

theorem mData_shift {c a F i : ℕ} (h : mData (c + monoRec * a) F i) : mData c (a + F) i := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨a + r, by omega, by simp only [monoRec, keccakState] at h ⊢; omega⟩

theorem mTok_shift {c a F i : ℕ} (h : mTok (c + monoRec * a) F i) : mTok c (a + F) i := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨a + r, by omega, by simp only [monoRec, fsToken] at h ⊢; omega⟩

theorem mData_mono {c F F' i : ℕ} (hF : F ≤ F') (h : mData c F i) : mData c F' i :=
  let ⟨r, hr, h⟩ := h
  ⟨r, le_trans hr hF, h⟩

theorem mTok_mono {c F F' i : ℕ} (hF : F ≤ F') (h : mTok c F i) : mTok c F' i :=
  let ⟨r, hr, h⟩ := h
  ⟨r, le_trans hr hF, h⟩

/-- A record's words at offsets `[lo, hi)` of its pointer `g^(c + MONO_REC r)`. -/
theorem rec_ptrsIn {σ : Val} {p : V} {c r lo hi : ℕ} {Y : ℕ → Prop} (hp : σ p = gen ^ (c + monoRec * r))
    (h : ∀ k, lo ≤ k → k < hi → Y (c + monoRec * r + k)) : PtrsIn σ [(p, lo, hi)] Y := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  exact ⟨_, hp, h⟩

/-! ## The frame loops -/

/-- **A gap walk's frame loop reads through its claims' pointers and its records**: its claims' slots and cells
from the slot `cp` and entry `ep` it loads, words `3`, `4` of its record and the next; its token loads at their
word `2`. -/
noncomputable def mloopVia (fn : Fn) (B : ℕ) (rec cp ep : V) (G : ℕ) : Bool :=
  fn.body.dropLast.all (plainVia (tb B) (monoPtrs (leadAtoms fn.body) cp ep G ++
      [(rec, keccakState, keccakState + 2), (rec, monoRec + keccakState, monoRec + keccakState + 2)])) &&
    fn.body.dropLast.all (tokVia (tb B) [(rec, fsToken, fsToken + 1), (rec, monoRec + fsToken, monoRec + fsToken + 1)])

theorem mloops_via :
    mloopVia Fn.«child_claim_list_mono_loop0».core mlGroupBits (.n 7) (.n 8) (.n 9) claimGroup = true ∧
    mloopVia Fn.«child_claim_list_mono_loop1».core mlBigBits (.n 7) (.n 8) (.n 9) claimBig = true ∧
    mloopVia Fn.«child_claim_list_mono_loop2».core mlGroupBits (.n 7) (.n 8) (.n 9) claimGroup = true := by
  decide +kernel

/-- **A gap walk's frame loop from iteration `j`, `d + 1` iterations left**: its pops, the walk it leaves in record
`M`; its reads, but its tokens, of its claims' slots and cells and of words `3`, `4` of records `j … M`; its token
accesses at their word `2`. -/
theorem mloop_plain {L : FnId} {fn : Fn} {B : ℕ} {rec cp ep tin tout cond m k1 nx k2 kc ke cv ev : V}
    {G cw ew : ℕ} (hfind : coreProgram.find? L = some fn)
    (hok : MLoopOk L fn B rec cp ep tin tout cond m k1 nx k2 kc ke cv ev G cw ew = true)
    (hvia : mloopVia fn B rec cp ep G = true)
    (hcw : word cw 0 = gen ^ G) (hew : word ew 0 = gen ^ (claimCells * G)) (hG : 0 < G) {tk : FnId → V → Bool}
    (htk : ∀ v, tk L v = tb B v) {rd : Reader} {rg eP n : ℕ} {o : ℕ → ℕ} (hinc : ∀ i < n, mStart o i ≤ o i)
    {M c s0 : ℕ} {base : E} (hM : M < 2 ^ 64 - 1) (hn : s0 + G * M ≤ n) {X : ℕ → Prop}
    (hRc : ∀ j < n, X (rg + o j)) (hRe : ∀ j < n, ∀ c' < claimCells, X (eP + claimCells * o j + c')) :
    ∀ (d j : ℕ) (t : Tree) (rest : List Pop) (R : ℕ), j + d + 1 = M → t.name = L →
      t.Valid coreProgram rd [gen ^ j, gen ^ M, gen ^ c, base] [] →
      t.pops coreProgram rd ++ rest = gapPops o (s0 + G * j) (G * (d + 1) + R) →
      RecWalk rd c rg eP o j (s0 + G * j) →
      t.pops coreProgram rd = gapPops o (s0 + G * j) (G * (d + 1)) ∧ RecWalk rd c rg eP o M (s0 + G * M) ∧
        t.PlainAt coreProgram tk (fun i => X i ∨ mData c M i) ∧ t.TokAt coreProgram tk (mTok c M) := by
  simp only [mloopVia, Bool.and_eq_true] at hvia
  obtain ⟨hvP, hvT⟩ := hvia
  simp only [MLoopOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hpar, hbody', hst, hfl, hcs, hrec, hk1, hmm, hcond, hk2, hnx, hlc, hle, hwl, hcq, hkc, hke, hsc, hse, -⟩ :=
    hok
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
    obtain ⟨k, rest, rfl⟩ : ∃ k rest, kids = k :: rest := by
      have hcalls : calls (fn.body.dropLast.flatMap (flEvs σ)) =
          [⟨L, [nx, .n 1, .n 2, .n 3], [], decide (σ cond ≠ 0)⟩] := by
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
    -- the node's own reads and token loads
    have hownP : ∀ e ∈ (Memory.Tree.node L σ bufs (k :: rest)).events coreProgram, ∀ A ∈ e.plainAddrs (tk L) σ,
        ∃ i, A = addressOfIndex i ∧ (X i ∨ mData c M i) := by
      rw [Memory.events_node hfind (hstruct σ), funext htk]
      refine plain_via hfl hvP (PtrsIn.append ((monoPtrs_in hat hown hinc hSG vcp vep hRc hRe).mono
        fun i h => Or.inl h) (PtrsIn.append (rec_ptrsIn vrec fun k h1 h2 => Or.inr ⟨j, by omega, ?_⟩)
        (rec_ptrsIn vrec fun k h1 h2 => Or.inr ⟨j + 1, by omega, ?_⟩)))
      · simp only [monoRec, keccakState] at h1 h2 ⊢; omega
      · simp only [monoRec, keccakState] at h1 h2 ⊢; omega
    have hownT : ∀ e ∈ (Memory.Tree.node L σ bufs (k :: rest)).events coreProgram, ∀ A ∈ e.tokAddrs (tk L) σ,
        ∃ i, A = addressOfIndex i ∧ mTok c M i := by
      rw [Memory.events_node hfind (hstruct σ), funext htk]
      refine tok_via hfl hvT (PtrsIn.append (rec_ptrsIn vrec fun k h1 h2 => ⟨j, by omega, ?_⟩)
        (rec_ptrsIn vrec fun k h1 h2 => ⟨j + 1, by omega, ?_⟩))
      · simp only [monoRec, fsToken] at h1 h2 ⊢; omega
      · simp only [monoRec, fsToken] at h1 h2 ⊢; omega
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
             List.append_nil, hS, Nat.zero_add, Nat.mul_one], by rw [← hlast]; exact hrw',
             plainAt_node hownP fun k'' hk'' => ?_, tokAt_node hownT fun k'' hk'' => ?_⟩
           · rw [List.mem_singleton] at hk''; subst hk''; exact plainAt_phantom
           · rw [List.mem_singleton] at hk''; subst hk''; exact tokAt_phantom)
      · first
        | exact absurd hjd (by omega)
        | (have hc0 : σ cond ≠ 0 := fun h => absurd ((gen_add_gen_eq_zero (by omega) hM).mp (vcond ▸ h)) (by omega)
           simp only [hc0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
           rw [vnx, p1, p2, p3] at hkv
           obtain ⟨hkpo, hkw, hkP, hkT⟩ := ih (j + 1) k rest R (by omega) hkn hkv
             (by rw [hkp0, show s0 + G * (j + 1) = S + G by rw [hS]; ring]) hrw'
           refine ⟨?_, hkw, plainAt_node hownP fun k'' hk'' => ?_, tokAt_node hownT fun k'' hk'' => ?_⟩
           · rw [hpops0, hown, hkpo, show s0 + G * (j + 1) = S + G by rw [hS]; ring, gapPops_append]
             congr 1; ring
           · rw [List.mem_singleton] at hk''; subst hk''; exact hkP
           · rw [List.mem_singleton] at hk''; subst hk''; exact hkT)
    · exact hk.2.2.elim

/-! ## The last claims -/

/-- **A gap walk's last claims' function reads through its claims' pointers** from its second and third
parameters, its token loads, unless fresh, at word `2` of its first. -/
noncomputable def mlastVia (fn : Fn) (k B : ℕ) (fresh : Bool) : Bool :=
  match atomsRet fn.body, fn.params with
  | some (as, _), p0 :: p1 :: p2 :: _ => (as.map Stmt.atom).all (plainVia (tb B) (monoPtrs as p1 p2 k)) &&
      (as.map Stmt.atom).all (tokVia (tb B) (if fresh then [] else [(p0, fsToken, fsToken + 1)]))
  | _, _ => false

theorem mlast_viaOk : (List.range claimGroup).all (fun k => (List.range 2).all fun f =>
    mlastVia (ccmLastFn k f) k (mlastBits k f) (f == 1)) = true := by
  decide +kernel

/-- **A gap walk's last claims' node**: on `[st, g^(rg + s), g^(eP + 2 s), …]` with `s` the slot after claim
`S - 1`, popping the gaps of claims `S ..< S + k`, it reads, but its token, only their coverage words and cells,
and its token, unless fresh, at word `2` of `st = g^(c + MONO_REC F)`. -/
theorem mlast_plain {tk : FnId → V → Bool} (hK : MonoKinds tk) {k f : ℕ} (hk : k < claimGroup) (hf : f < 2)
    {rdm : Reader} {t : Tree} {x0 x3 x4 x5 : E} {rets : List E} {eP rg S n c F : ℕ} {o : ℕ → ℕ}
    {X : ℕ → Prop} (hn : t.name = ccmLastIdx k f + 1)
    (hv : t.Valid coreProgram rdm [x0, gen ^ (rg + mStart o S), gen ^ (eP + claimCells * mStart o S), x3, x4, x5]
      rets)
    (hpo : t.pops coreProgram rdm = gapPops o S k) (hinc : ∀ j < n, mStart o j ≤ o j) (hSk : S + k ≤ n)
    (hx0 : f = 0 → x0 = gen ^ (c + monoRec * F)) (hRc : ∀ j < n, X (rg + o j))
    (hRe : ∀ j < n, ∀ c' < claimCells, X (eP + claimCells * o j + c')) :
    t.PlainAt coreProgram tk X ∧ t.TokAt coreProgram tk (mTok c F) := by
  have hok := List.all_eq_true.mp (List.all_eq_true.mp mlast_viaOk k (List.mem_range.mpr hk)) f
    (List.mem_range.mpr hf)
  have htk : tk (ccmLastIdx k f + 1) = tb (mlastBits k f) := funext (hK.2.2.2.2 k hk f hf)
  obtain ⟨as, vs, p0, p1, p2, ps, has, hpar, hokP, hokT⟩ : ∃ as vs p0 p1 p2 ps,
      atomsRet (ccmLastFn k f).body = some (as, vs) ∧ (ccmLastFn k f).params = p0 :: p1 :: p2 :: ps ∧
      (as.map Stmt.atom).all (plainVia (tb (mlastBits k f)) (monoPtrs as p1 p2 k)) = true ∧
      (as.map Stmt.atom).all (tokVia (tb (mlastBits k f))
        (if (f == 1) = true then [] else [(p0, fsToken, fsToken + 1)])) = true := by
    unfold mlastVia at hok
    split at hok
    · simp only [Bool.and_eq_true] at hok
      exact ⟨_, _, _, _, _, _, by assumption, by assumption, hok.1, hok.2⟩
    · exact absurd hok (by simp)
  have hfind := ccmLast_find (f := f) hk
  have hbody : (ccmLastFn k f).body = as.map Stmt.atom ++ [.ret vs] := atomsRet_eq has
  have hstruct : ∀ σ, walk σ (ccmLastFn k f).body = .ret ((as.map Stmt.atom).flatMap (flEvs σ)) vs := fun σ => by
    rw [atoms_flEvs, hbody, vp_walk_atoms]
    simp [walk, walk1, Out.seq, Out.pre]
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs ks =>
    simp only [Tree.name] at hn
    subst g
    have hv0 := hv
    obtain ⟨fn', hf', hp, es, vs', hw, -, hes, -⟩ := hv
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    have hw0 := hw
    rw [hstruct σ, Out.ret.injEq] at hw0
    obtain ⟨rfl, rfl⟩ := hw0
    obtain rfl : ks = [] := kids_nil_of_atoms hfind has hv0
    rw [hpar] at hp
    simp only [List.map_cons, List.cons.injEq] at hp
    obtain ⟨h0, h1, h2, -⟩ := hp
    have hat : ∀ a ∈ as, a.Holds rdm σ := fun a ha =>
      hes (.atom a) (by rw [atoms_flEvs]; exact List.mem_map_of_mem ha)
    have hw' : walk σ (ccmLastFn k f).body = .ret (as.map Ev.atom) vs := by rw [hstruct σ, atoms_flEvs]
    have hpops : (as.flatMap atomWit).map (fun p => (p.1, p.2.words rdm σ)) = gapPops o S k := by
      rw [← flatMap_atom_pops, ← hpo, Tree.pops_node hfind hw', ← vp_evPops_atoms,
        ← splice_nil_of_calls _ (vp_calls_atoms as)]
      rfl
    refine ⟨plainAt_node ?_ fun k hk => (List.not_mem_nil hk).elim,
      tokAt_node ?_ fun k hk => (List.not_mem_nil hk).elim⟩
    · rw [Memory.events_node hfind (hstruct σ), htk]
      exact plain_via (all_atom_sFlat as) hokP (monoPtrs_in hat hpops hinc hSk h1 h2 hRc hRe)
    · rw [Memory.events_node hfind (hstruct σ), htk]
      refine tok_via (all_atom_sFlat as) hokT ?_
      rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl
      · exact rec_ptrsIn (by rw [h0, hx0 rfl]) fun k h1 h2 => ⟨F, le_rfl, by
          simp only [fsToken] at h1 h2 ⊢; omega⟩
      · intro q hq; simp at hq

/-! ## The walk -/

/-- The walk's slot and entry before claim `S`, loaded from record `q`. -/
abbrev mbLastV : V := .n (val% «child_claim_list_mono» "last")

theorem mbSel_via :
    mbSel0.all (plainVia (tb mcBits) []) = true ∧ mbSel0.all (tokVia (tb mcBits) []) = true ∧
    mbSel1.all (plainVia (tb mcBits) (monoPtrs (mbAs mbSel1) (.n (val% «child_claim_list_mono» "region"))
      (.n (val% «child_claim_list_mono» "entries_ptr")) claimGroup ++
        [(mbCh, monoRec + keccakState, monoRec + keccakState + 2), (mbLastV, keccakState, keccakState + 2)])) = true ∧
    mbSel1.all (tokVia (tb mcBits) [(mbCh, monoRec + fsToken, monoRec + fsToken + 1)]) = true ∧
    mbSel2.all (plainVia (tb mcBits) (monoPtrs (mbAs mbSel2) (.n (val% «child_claim_list_mono» "region"))
      (.n (val% «child_claim_list_mono» "entries_ptr")) claimBig ++
        [(mbCh, monoRec + keccakState, monoRec + keccakState + 2), (mbLastV, keccakState, keccakState + 2)])) = true ∧
    mbSel2.all (tokVia (tb mcBits) [(mbCh, monoRec + fsToken, monoRec + fsToken + 1)]) = true := by
  decide +kernel

/-- **A run's first frame stores the walk in record `1`**: popping the gaps of the first `G` claims from `region`
and `entries`. -/
theorem first_walk {l : List Stmt} {s : ChainSpec} {G cw ew : ℕ} {kc ke cv ev tout : V}
    (hok : frameOk l s G cw ew kc ke cv ev tout = true) (hcw : word cw 0 = gen ^ G)
    (hew : word ew 0 = gen ^ (claimCells * G)) (hG : 0 < G) {rd : Reader} {σ : Val}
    (hat : ∀ a ∈ mbAs l, a.Holds rd σ) {rg eP c0 n : ℕ} {o : ℕ → ℕ} (hinc : ∀ j < n, mStart o j ≤ o j)
    (hGn : G ≤ n) (hR : σ (.n (val% «child_claim_list_mono» "region")) = gen ^ rg)
    (hE : σ (.n (val% «child_claim_list_mono» "entries_ptr")) = gen ^ eP)
    (hC : σ (.n (val% «child_claim_list_mono» "chain")) = gen ^ c0)
    (hpo : ((mbAs l).flatMap atomWit).map (fun p => (p.1, p.2.words rd σ)) = gapPops o 0 G) :
    RecWalk rd c0 rg eP o 1 G := by
  simp only [frameOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨-, -, hcq, hkc, hke, hsc, hse, -⟩ := hok
  obtain ⟨cq, eq, hcq', heq', hcv, hev⟩ : ∃ cq eq, covPtr (mbAs l) ((mbAs l).flatMap atomWit)
      (.n (val% «child_claim_list_mono» "region")) G = some cq ∧
      gapPtr (mbAs l) ((mbAs l).flatMap atomWit) (.n (val% «child_claim_list_mono» "entries_ptr")) G = some eq ∧
      mulBy (mbAs l) cq kc = some cv ∧ mulBy (mbAs l) eq ke = some ev := by
    split at hcq
    · rename_i cq eq h1 h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcq
      exact ⟨cq, eq, h1, h2, hcq.1, hcq.2⟩
    · exact absurd hcq (by simp)
  have hinc' : ∀ i < G, mStart o (0 + i) ≤ o (0 + i) := fun i hi => hinc _ (by omega)
  have hm0 : mStart o 0 = 0 := by simp [mStart]
  obtain ⟨vcv, vev⟩ := walk_next (rg := rg) (eP := eP) hat hG hpo hinc' (by rw [hR, hm0, Nat.add_zero])
    (by rw [hE, hm0, Nat.mul_zero, Nat.add_zero]) hcq' heq' hcv hev
    (by rw [const_sound hkc hat, hcw]) (by rw [const_sound hke hat, hew])
  have h1 := loadedAt_sound hsc hat
  have h2 := loadedAt_sound hse hat
  rw [hC, vcv, loadHolds_gpow (a := c0) (off := monoRec + keccakState) (a' := c0 + monoRec * 1)
    (off' := keccakState) (by ring), Nat.zero_add] at h1
  rw [hC, vev, loadHolds_gpow (a := c0) (off := monoRec + keccakState + 1) (a' := c0 + monoRec * 1)
    (off' := keccakState + 1) (by ring), Nat.zero_add] at h2
  exact ⟨h1, h2⟩

set_option hygiene false in
/-- Arithmetic on the list's split `hn'`. -/
local macro "ar" : tactic => `(tactic| (simp only [claimBig, claimGroup, claimCells] at hn' ⊢ <;> omega))

/-- **A valid `child_claim_list_mono` tree of honest shape** on `n` claims at slots `o j` of a coverage table at
`g^rg` and a claims table at `g^eP`, popping their gaps, its chain buffer at `g^c0`: it reads, but its tokens,
only those claims' coverage words and cells and words `3`, `4` of its records, and its token accesses are at their
word `2`. -/
theorem mono_plain {tk : FnId → V → Bool} (hK : MonoKinds tk) {n eP rg c0 : ℕ} {o : ℕ → ℕ} (hn0 : 0 < n)
    (hn : n < 2 ^ 23) {rd : Reader} (hinc : ∀ j < n, mStart o j ≤ o j) {t : Tree} {base lim : E} {rets : List E}
    (hv : t.Valid coreProgram rd [gen ^ eP, gen ^ rg, base, lim, gen ^ bigsOf n, gen ^ groupsOf n,
      gen ^ (n % claimGroup)] rets)
    (hH : monoHonest n t) (hp : t.pops coreProgram rd = gapPops o 0 n)
    (hc0 : ∀ σ bufs ks, t = .node fn_idx% «child_claim_list_mono» σ bufs ks → σ mbCh = gen ^ c0) {X : ℕ → Prop}
    (hRc : ∀ j < n, X (rg + o j)) (hRe : ∀ j < n, ∀ c' < claimCells, X (eP + claimCells * o j + c')) :
    t.PlainAt coreProgram tk (fun i => X i ∨ mData c0 (bigsOf n + groupsOf n) i) ∧
      t.TokAt coreProgram tk (mTok c0 (bigsOf n + groupsOf n)) := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, -⟩ := hH
  have hσc := hc0 σ _ ks rfl
  obtain ⟨hb, hg, hr, -, h1, h0⟩ := hQ
  obtain ⟨fn', hf', hp0, es, vs, hw, -, hes, hk⟩ := hv
  rw [mb_find] at hf'
  obtain rfl := Option.some.inj hf'
  have hn' := split_eq n
  have hr17 : n % claimGroup < claimGroup := Nat.mod_lt _ (by decide)
  have hw' := hw
  rw [mb_walk hr17 hr] at hw'
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
  have hwk := mb_walk (σ := σ) hr17 hr
  have hcalls := hcs _ _ _ mb_find hw
  rw [hcalls] at hk
  have hkl := B1.kidsValid_length hk
  rw [mb_params] at hp0
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp0
  obtain ⟨pE, pR, pB, -, -, -, -⟩ := hp0
  rw [Tree.pops_node mb_find hw] at hp
  have htk : tk fn_idx% «child_claim_list_mono» = tb mcBits := funext hK.1
  obtain ⟨sv0, st0, sv1, st1, sv2, st2⟩ := mbSel_via
  obtain ⟨lv0, lv1, lv2⟩ := mloops_via
  set F := bigsOf n + groupsOf n with hF
  have hb34 : bigsOf n < 2 ^ 34 := by simp only [bigsOf]; omega
  have hg34 : groupsOf n < 2 ^ 34 := by simp only [groupsOf]; omega
  have vlast : ∀ l dd0 dd1, runOk l dd0 dd1 = true → (∀ a ∈ atomsIn l, a.Holds rd σ) →
      σ mbLastV = gen ^ (c0 + monoRec * F) := by
    intro l dd0 dd1 hro hat
    simp only [runOk, Bool.and_eq_true, and_assoc] at hro
    rw [mono_sound hat 40, (List.isPerm_iff.mp hro.2.2.1).map σ |>.prod_eq]
    simp only [List.map_cons, List.map_append, List.map_replicate, List.prod_cons, List.prod_append,
      List.prod_replicate, hσc, hb, hg, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  -- the node's own reads and token loads on the run it selects
  have hownS : ∀ (sel : List Stmt) (ptrs tptrs : List (V × ℕ × ℕ)), sel.all sFlat = true →
      sel.all (plainVia (tb mcBits) ptrs) = true → sel.all (tokVia (tb mcBits) tptrs) = true →
      (if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2) = sel →
      PtrsIn σ ptrs (fun i => X i ∨ mData c0 F i) → PtrsIn σ tptrs (mTok c0 F) →
      (∀ e ∈ (Memory.Tree.node fn_idx% «child_claim_list_mono» σ (monoBufs n σ) ks).events coreProgram,
        ∀ A ∈ e.plainAddrs (tk fn_idx% «child_claim_list_mono») σ,
          ∃ i, A = addressOfIndex i ∧ (X i ∨ mData c0 F i)) ∧
      (∀ e ∈ (Memory.Tree.node fn_idx% «child_claim_list_mono» σ (monoBufs n σ) ks).events coreProgram,
        ∀ A ∈ e.tokAddrs (tk fn_idx% «child_claim_list_mono») σ, ∃ i, A = addressOfIndex i ∧ mTok c0 F i) := by
    intro sel ptrs tptrs hfl hvP hvT hsel hX hY
    rw [Memory.events_node mb_find hwk, hsel, htk]
    exact ⟨plain_via hfl hvP hX, tok_via hfl hvT hY⟩
  -- the records' pointers
  have hrecs : 1 ≤ F → σ mbLastV = gen ^ (c0 + monoRec * F) →
      PtrsIn σ [(mbCh, monoRec + keccakState, monoRec + keccakState + 2), (mbLastV, keccakState, keccakState + 2)]
        (fun i => X i ∨ mData c0 F i) ∧
      PtrsIn σ [(mbCh, monoRec + fsToken, monoRec + fsToken + 1)] (mTok c0 F) := by
    intro hF1 hl
    refine ⟨PtrsIn.append (rec_ptrsIn (r := 0) (by rw [hσc, Nat.mul_zero, Nat.add_zero]) fun k h1 h2 =>
      Or.inr ⟨1, hF1, ?_⟩) (rec_ptrsIn hl fun k h1 h2 => Or.inr ⟨F, le_rfl, ?_⟩),
      rec_ptrsIn (r := 0) (by rw [hσc, Nat.mul_zero, Nat.add_zero]) fun k h1 h2 => ⟨1, hF1, ?_⟩⟩
    · simp only [monoRec, keccakState] at h1 h2 ⊢; omega
    · simp only [monoRec] at h1 h2 ⊢; omega
    · simp only [monoRec] at h1 h2 ⊢; omega
  -- the last claims' callee on the list's last claims
  have htail : ∀ (k : Tree) (lc le dd0 dd1 : V), k.name = mlNames[lastIdx n]! →
      σ lc = gen ^ (rg + mStart o (n - n % claimGroup)) →
      σ le = gen ^ (eP + claimCells * mStart o (n - n % claimGroup)) →
      (¬(bigsOf n = 0 ∧ groupsOf n = 0) → σ mbLastV = gen ^ (c0 + monoRec * F)) →
      k.Valid coreProgram rd [σ mbLastV, σ lc, σ le,
        σ (.n (val% «child_claim_list_mono» "region")), σ (.n (val% «child_claim_list_mono» "base")),
        σ (.n (val% «child_claim_list_mono» "limit_g"))] [σ dd0, σ dd1] →
      k.pops coreProgram rd = gapPops o (n - n % claimGroup) (n % claimGroup) →
      k.PlainAt coreProgram tk (fun i => X i ∨ mData c0 F i) ∧ k.TokAt coreProgram tk (mTok c0 F) := by
    intro k lc le dd0 dd1 hkn hlc hle hla hkv hkp
    have hf : (if bigsOf n = 0 ∧ groupsOf n = 0 then 1 else 0) < 2 := by split_ifs <;> decide
    have hli : lastIdx n < 34 := by rw [lastIdx_eq]; split_ifs <;> simp only [claimGroup] at hr17 ⊢ <;> omega
    have hname : k.name = ccmLastIdx (n % claimGroup) (if bigsOf n = 0 ∧ groupsOf n = 0 then 1 else 0) + 1 := by
      rw [hkn, mlNames_getElem! _ hli, lastIdx_eq, ← mlNames_idx _ hr17 _ hf]
    rw [hlc, hle] at hkv
    have := mlast_plain hK hr17 hf hname hkv hkp hinc (by omega) (c := c0) (F := F) (fun h => by
      apply hla
      intro h'
      simp [h'] at h) hRc hRe
    exact ⟨this.1.mono fun i h => Or.inl h, this.2⟩
  have hfl_of : ∀ (sel : List Stmt) (dd0 dd1 : V), runOk sel dd0 dd1 = true → sel.all sFlat = true := by
    intro sel dd0 dd1 h
    simp only [runOk, Bool.and_eq_true, and_assoc] at h
    exact h.1
  have hC_of : ∀ (sel : List Stmt) (dd0 dd1 : V), runOk sel dd0 dd1 = true → (∀ a ∈ atomsIn sel, a.Holds rd σ) →
      (σ mbC = 0 ↔ bigsOf n = 0) := by
    intro sel dd0 dd1 h hat
    simp only [runOk, Bool.and_eq_true, and_assoc] at h
    rw [add_sound h.2.2.2.2.2.2.2.2.1 hat, const_sound h.2.2.2.2.2.2.2.2.2 hat]
    exact one_add_ne hb hb34
  by_cases hC : σ mbC = 0
  · by_cases hC2 : σ mbC2 = 0
    · -- the fresh last claims
      have hsel : (if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2) = mbSel0 := by
        simp [hC, hC2]
      rw [hsel] at hes hcalls hp
      have hat := atoms_hold_of hes
      obtain ⟨hro, -, -, hwit, hadd2, hc24⟩ := mbo_sel0
      have hfl := hfl_of _ _ _ hro
      have ha0 : bigsOf n = 0 := (hC_of _ _ _ hro hat).mp hC
      have hb0 : groupsOf n = 0 := (one_add_ne hg hg34).mp (by
        rw [← const_sound hc24 hat, ← add_sound hadd2 hat]; exact hC2)
      simp only [monoCalls, ha0, hb0, ↓reduceIte] at hk hcalls
      obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
        match ks, hkl with
        | [k], _ => exact ⟨k, rfl⟩
      obtain ⟨hkn, hkv, -⟩ := hk
      simp only [monoLast, ↓reduceIte, List.map_cons, List.map_nil] at hkv
      have hnw : mbSel0.all noWitStmt = true := List.all_eq_true.mpr fun s hs => by
        cases s with
        | atom a =>
          simp only [noWitStmt, List.isEmpty_iff]
          refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
          have : x ∈ (atomsIn mbSel0).flatMap atomWit :=
            List.mem_flatMap.mpr ⟨a, List.mem_filterMap.mpr ⟨_, hs, rfl⟩, hx⟩
          rw [hwit] at this; simp at this
        | _ => rfl
      rw [splice_noPops _ _ (noWit_pops _ hfl hnw), hcalls] at hp
      simp only [Tree.popsKids, List.length_cons, List.length_nil, List.take_succ_cons, List.take_zero,
        List.flatten_cons, List.flatten_nil, List.append_nil] at hp
      have hr0 : n % claimGroup = n := by rw [ha0, hb0] at hn'; ar
      have hS0 : n - n % claimGroup = 0 := by omega
      obtain ⟨hkP, hkT⟩ := htail k _ _ _ _ hkn (by rw [pR, hS0]; simp [mStart]) (by rw [pE, hS0]; simp [mStart])
        (fun h => absurd ⟨ha0, hb0⟩ h) hkv (by rw [hp, hS0, hr0])
      obtain ⟨hoP, hoT⟩ := hownS mbSel0 [] [] hfl sv0 st0 hsel (fun q hq => (List.not_mem_nil hq).elim)
        (fun q hq => (List.not_mem_nil hq).elim)
      refine ⟨plainAt_node hoP fun k' hk' => ?_, tokAt_node hoT fun k' hk' => ?_⟩ <;>
        rw [List.mem_singleton] at hk' <;> subst hk'
      · exact hkP
      · exact hkT
    · -- a first group frame, the groups' loop, the last claims
      have hsel : (if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2) = mbSel1 := by
        simp [hC, hC2]
      rw [hsel] at hes hcalls hp
      have hat := atoms_hold_of hes
      obtain ⟨hro, hll, hfo, hadd2, hc24⟩ := mbo_sel1
      have hfl := hfl_of _ _ _ hro
      have ha0 : bigsOf n = 0 := (hC_of _ _ _ hro hat).mp hC
      have hb0 : groupsOf n ≠ 0 := fun h => hC2 (by
        rw [add_sound hadd2 hat, const_sound hc24 hat]; exact (one_add_ne hg hg34).mpr h)
      simp only [monoCalls, ha0, hb0, ↓reduceIte] at hk hcalls
      obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
        match ks, hkl with
        | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
      obtain ⟨hn1, hv1, hn2, hv2, -⟩ := hk
      simp only [monoLast, ↓reduceIte, List.map_cons, List.map_nil] at hv2
      obtain ⟨hwf, hwl, -, -⟩ := frameOk_parts hfo
      rw [splice_witSplit hfl hwf _ (by rw [hcalls, popsKids_length]; rfl)] at hp
      simp only [Tree.popsKids, List.flatten_cons, List.flatten_nil, List.append_nil] at hp
      rw [ha0] at hn'
      have hp' : ((mbAs mbSel1).flatMap atomWit).map (fun p => (p.1, p.2.words rd σ)) ++
          (k1.pops coreProgram rd ++ k2.pops coreProgram rd) =
          gapPops o 0 (claimGroup + (n - claimGroup)) := by rw [show claimGroup + (n - claimGroup) = n by ar]; exact hp
      obtain ⟨hown, hrest⟩ := gapPops_split hp' (by rw [List.length_map]; exact hwl)
      have hrw1 := first_walk hfo cGroup_eq eGroup_eq (by decide) (mbAs_holds hat) hinc (by ar) pR pE hσc hown
      have hloop : k1.pops coreProgram rd = gapPops o claimGroup (claimGroup * (groupsOf n - 1)) ∧
          RecWalk rd c0 rg eP o (groupsOf n) (claimGroup * groupsOf n) ∧
          k1.PlainAt coreProgram tk (fun i => X i ∨ mData c0 F i) ∧ k1.TokAt coreProgram tk (mTok c0 F) := by
        by_cases hb1 : groupsOf n = 1
        · simp only [hb1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv1
          obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
          exact ⟨by rw [pops_phantom, hb1, Nat.sub_self, Nat.mul_zero, gapPops_zero],
            by rw [hb1, Nat.mul_one]; exact hrw1, plainAt_phantom, tokAt_phantom⟩
        · simp only [hb1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv1
          rw [h0 ha0, hg, hσc, pB, ← pow_one gen] at hv1
          have := mloop_plain mlp_find0 mlo0_ok lv0 cGroup_eq eGroup_eq (by decide) hK.2.1 hinc
            (M := groupsOf n) (c := c0) (s0 := 0) (base := base) (by omega) (by ar) hRc hRe
            (groupsOf n - 2) 1 k1 (k2.pops coreProgram rd) (n % claimGroup) (by omega) hn1 hv1
            (by rw [hrest, show claimGroup * (groupsOf n - 2 + 1) + n % claimGroup = n - claimGroup by ar]; rfl)
            (by simpa using hrw1)
          obtain ⟨h1p, h1w, h1P, h1T⟩ := this
          refine ⟨by rw [h1p, show groupsOf n - 2 + 1 = groupsOf n - 1 by omega]; simp, by simpa using h1w,
            h1P.mono fun i h => h.imp_right (mData_mono (by omega)), h1T.mono fun i h => mTok_mono (by omega) h⟩
      have hk2p : k2.pops coreProgram rd = gapPops o (n - n % claimGroup) (n % claimGroup) := by
        rw [Nat.zero_add, hloop.1, show n - claimGroup = claimGroup * (groupsOf n - 1) + n % claimGroup by ar] at hrest
        rw [gapPops_cancel hrest, show claimGroup + claimGroup * (groupsOf n - 1) = n - n % claimGroup by ar]
      have vl := vlast _ _ _ hro hat
      simp only [lastLoadsB, Bool.and_eq_true] at hll
      have hlc : σ (.n (val% «child_claim_list_mono» "s4.e.s0.t.s3#0")) =
          gen ^ (rg + mStart o (n - n % claimGroup)) := by
        have h := loadedAt_sound hll.1 hat
        rw [vl, hF, ha0, Nat.zero_add] at h
        rw [loadHolds_eq h hloop.2.1.1, show claimGroup * groupsOf n = n - n % claimGroup by ar]
      have hle : σ (.n (val% «child_claim_list_mono» "s4.e.s0.t.s4#0")) =
          gen ^ (eP + claimCells * mStart o (n - n % claimGroup)) := by
        have h := loadedAt_sound hll.2 hat
        rw [vl, hF, ha0, Nat.zero_add] at h
        rw [loadHolds_eq h hloop.2.1.2, show claimGroup * groupsOf n = n - n % claimGroup by ar]
      obtain ⟨hkP, hkT⟩ := htail k2 _ _ _ _ hn2 hlc hle (fun _ => vl) hv2 hk2p
      obtain ⟨hrP, hrT⟩ := hrecs (by omega) vl
      obtain ⟨hoP, hoT⟩ := hownS mbSel1 _ _ hfl sv1 st1 hsel
        (PtrsIn.append ((monoPtrs_in (mbAs_holds hat) hown hinc (by ar) (by rw [pR]; simp [mStart])
          (by rw [pE]; simp [mStart]) hRc hRe).mono fun i h => Or.inl h) hrP) hrT
      refine ⟨plainAt_node hoP fun k' hk' => ?_, tokAt_node hoT fun k' hk' => ?_⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk' <;> rcases hk' with rfl | rfl
      · exact hloop.2.2.1
      · exact hkP
      · exact hloop.2.2.2
      · exact hkT
  · -- a first big frame, the big frames' loop, the groups' loop, the last claims
    have hsel : (if σ mbC = 0 then (if σ mbC2 = 0 then mbSel0 else mbSel1) else mbSel2) = mbSel2 := by
      simp [hC]
    rw [hsel] at hes hcalls hp
    have hat := atoms_hold_of hes
    obtain ⟨hro, hll, hfo⟩ := mbo_sel2
    have hfl := hfl_of _ _ _ hro
    have ha0 : bigsOf n ≠ 0 := fun h => hC ((hC_of _ _ _ hro hat).mpr h)
    simp only [monoCalls, ha0, ↓reduceIte] at hk hcalls
    obtain ⟨k1, k2, k3, rfl⟩ : ∃ k1 k2 k3, ks = [k1, k2, k3] := by
      match ks, hkl with
      | [k1, k2, k3], _ => exact ⟨k1, k2, k3, rfl⟩
    obtain ⟨hn1, hv1, hn2, hv2, hn3, hv3, -⟩ := hk
    simp only [monoLast, ↓reduceIte, List.map_cons, List.map_nil] at hv3
    obtain ⟨hwf, hwl, -, -⟩ := frameOk_parts hfo
    obtain ⟨hq1, hq2⟩ := h1 ha0
    rw [splice_witSplit hfl hwf _ (by rw [hcalls, popsKids_length]; rfl)] at hp
    simp only [Tree.popsKids, List.flatten_cons, List.flatten_nil, List.append_nil] at hp
    have hp' : ((mbAs mbSel2).flatMap atomWit).map (fun p => (p.1, p.2.words rd σ)) ++
        (k1.pops coreProgram rd ++ (k2.pops coreProgram rd ++ k3.pops coreProgram rd)) =
        gapPops o 0 (claimBig + (n - claimBig)) := by rw [show claimBig + (n - claimBig) = n by ar]; exact hp
    obtain ⟨hown, hrest⟩ := gapPops_split hp' (by rw [List.length_map]; exact hwl)
    rw [Nat.zero_add] at hrest
    have hrw1 := first_walk hfo cBig_eq eBig_eq (by decide) (mbAs_holds hat) hinc (by ar) pR pE hσc hown
    have hloop1 : k1.pops coreProgram rd = gapPops o claimBig (claimBig * (bigsOf n - 1)) ∧
        RecWalk rd c0 rg eP o (bigsOf n) (claimBig * bigsOf n) ∧
        k1.PlainAt coreProgram tk (fun i => X i ∨ mData c0 F i) ∧ k1.TokAt coreProgram tk (mTok c0 F) := by
      by_cases ha1 : bigsOf n = 1
      · simp only [ha1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv1
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv1
        exact ⟨by rw [pops_phantom, ha1, Nat.sub_self, Nat.mul_zero, gapPops_zero],
          by rw [ha1, Nat.mul_one]; exact hrw1, plainAt_phantom, tokAt_phantom⟩
      · simp only [ha1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv1
        rw [hq1, hb, hσc, pB, ← pow_one gen] at hv1
        have := mloop_plain (G := claimBig) (cw := 83200) (ew := 4564516864) mlp_find1 mlo1_ok lv1
          cBig_eq eBig_eq (by decide) hK.2.2.1 hinc
          (M := bigsOf n) (c := c0) (s0 := 0) (base := base) (by omega) (by ar) hRc hRe
          (bigsOf n - 2) 1 k1 (k2.pops coreProgram rd ++ k3.pops coreProgram rd) (n - claimBig * bigsOf n)
          (by omega) hn1 hv1
          (by rw [hrest, show claimBig * (bigsOf n - 2 + 1) + (n - claimBig * bigsOf n) = n - claimBig by ar]; rfl)
          (by simpa using hrw1)
        obtain ⟨h1p, h1w, h1P, h1T⟩ := this
        refine ⟨by rw [h1p, show bigsOf n - 2 + 1 = bigsOf n - 1 by omega]; simp, by simpa using h1w,
          h1P.mono fun i h => h.imp_right (mData_mono (by omega)), h1T.mono fun i h => mTok_mono (by omega) h⟩
    have hrest2 : k2.pops coreProgram rd ++ k3.pops coreProgram rd =
        gapPops o (claimBig * bigsOf n) (n - claimBig * bigsOf n) := by
      rw [hloop1.1, show n - claimBig = claimBig * (bigsOf n - 1) + (n - claimBig * bigsOf n) by ar] at hrest
      rw [gapPops_cancel hrest, show claimBig + claimBig * (bigsOf n - 1) = claimBig * bigsOf n by ar]
    have vmid : σ (.n (val% «child_claim_list_mono» "mid")) = gen ^ (c0 + monoRec * bigsOf n) := by
      have h := hro
      simp only [runOk, Bool.and_eq_true, and_assoc] at h
      rw [monoIs_sound h.2.2.2.1 hat, hσc, hb, rec_pow]
    have hloop2 : k2.pops coreProgram rd = gapPops o (claimBig * bigsOf n) (claimGroup * groupsOf n) ∧
        RecWalk rd c0 rg eP o (bigsOf n + groupsOf n) (claimBig * bigsOf n + claimGroup * groupsOf n) ∧
        k2.PlainAt coreProgram tk (fun i => X i ∨ mData c0 F i) ∧ k2.TokAt coreProgram tk (mTok c0 F) := by
      by_cases hb0 : groupsOf n = 0
      · simp only [hb0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hv2
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hv2
        exact ⟨by rw [pops_phantom, hb0, Nat.mul_zero, gapPops_zero],
          by rw [hb0, Nat.mul_zero, Nat.add_zero, Nat.add_zero]; exact hloop1.2.1, plainAt_phantom, tokAt_phantom⟩
      · simp only [hb0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hv2
        rw [hq2, hg, vmid, pB, ← pow_zero gen] at hv2
        have := mloop_plain mlp_find2 mlo2_ok lv2 cGroup_eq eGroup_eq (by decide) hK.2.2.2.1 hinc
          (M := groupsOf n) (c := c0 + monoRec * bigsOf n) (s0 := claimBig * bigsOf n) (base := base) (by omega)
          (by ar) hRc hRe (groupsOf n - 1) 0 k2 (k3.pops coreProgram rd) (n % claimGroup) (by omega) hn2 hv2
          (by rw [hrest2, show claimGroup * (groupsOf n - 1 + 1) + n % claimGroup = n - claimBig * bigsOf n by ar,
            Nat.mul_zero, Nat.add_zero])
          (by rw [recWalk_shift, Nat.add_zero, Nat.mul_zero, Nat.add_zero]; exact hloop1.2.1)
        obtain ⟨h2p, h2w, h2P, h2T⟩ := this
        refine ⟨by rw [h2p, show groupsOf n - 1 + 1 = groupsOf n by omega, Nat.mul_zero, Nat.add_zero],
          by rw [recWalk_shift] at h2w; exact h2w,
          h2P.mono fun i h => h.imp_right fun h => mData_shift h, h2T.mono fun i h => mTok_shift h⟩
    have hk3p : k3.pops coreProgram rd = gapPops o (n - n % claimGroup) (n % claimGroup) := by
      rw [hloop2.1, show n - claimBig * bigsOf n = claimGroup * groupsOf n + n % claimGroup by ar] at hrest2
      rw [gapPops_cancel hrest2, show claimBig * bigsOf n + claimGroup * groupsOf n = n - n % claimGroup by ar]
    have vl := vlast _ _ _ hro hat
    simp only [lastLoadsB, Bool.and_eq_true] at hll
    have hlc : σ (.n (val% «child_claim_list_mono» "s4.t.s4#0")) = gen ^ (rg + mStart o (n - n % claimGroup)) := by
      have h := loadedAt_sound hll.1 hat
      rw [vl] at h
      rw [loadHolds_eq h hloop2.2.1.1, show claimBig * bigsOf n + claimGroup * groupsOf n = n - n % claimGroup by ar]
    have hle : σ (.n (val% «child_claim_list_mono» "s4.t.s5#0")) =
        gen ^ (eP + claimCells * mStart o (n - n % claimGroup)) := by
      have h := loadedAt_sound hll.2 hat
      rw [vl] at h
      rw [loadHolds_eq h hloop2.2.1.2, show claimBig * bigsOf n + claimGroup * groupsOf n = n - n % claimGroup by ar]
    obtain ⟨hkP, hkT⟩ := htail k3 _ _ _ _ hn3 hlc hle (fun _ => vl) hv3 hk3p
    obtain ⟨hrP, hrT⟩ := hrecs (by omega) vl
    obtain ⟨hoP, hoT⟩ := hownS mbSel2 _ _ hfl sv2 st2 hsel
      (PtrsIn.append ((monoPtrs_in (mbAs_holds hat) hown hinc (by ar) (by rw [pR]; simp [mStart])
        (by rw [pE]; simp [mStart]) hRc hRe).mono fun i h => Or.inl h) hrP) hrT
    refine ⟨plainAt_node hoP fun k' hk' => ?_, tokAt_node hoT fun k' hk' => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk' <;> rcases hk' with rfl | rfl | rfl
    · exact hloop1.2.2.1
    · exact hloop2.2.2.1
    · exact hkP
    · exact hloop1.2.2.2
    · exact hloop2.2.2.2
    · exact hkT

/-! ## Off the token cells -/

/-- **A placed valid `child_claim_list_mono` tree of honest shape reads in its tables or off its token cells**: on
`n` claims at slots `o j` of a coverage table at `g^rg` and a claims table at `g^eP`, popping their gaps. -/
theorem mono_plainIn {n eP rg : ℕ} {o : ℕ → ℕ} (hn0 : 0 < n) (hn : n < 2 ^ 23) {rd : Reader}
    (hinc : ∀ j < n, mStart o j ≤ o j) {t : Tree} {base lim : E} {rets : List E}
    (hv : t.Valid coreProgram rd [gen ^ eP, gen ^ rg, base, lim, gen ^ bigsOf n, gen ^ groupsOf n,
      gen ^ (n % claimGroup)] rets)
    (hH : monoHonest n t) (hp : t.pops coreProgram rd = gapPops o 0 n) {fs : FnId → ℕ} {cert : FnId → V → ℕ}
    {q : ℕ × ℕ} (hpl : t.Placed coreProgram fs cert q) {X : ℕ → Prop} (hRc : ∀ j < n, X (rg + o j))
    (hRe : ∀ j < n, ∀ c' < claimCells, X (eP + claimCells * o j + c')) : t.PlainIn coreProgram guestTk X := by
  obtain ⟨σ, ks, rfl, hQ, -, -, -⟩ := id hH
  have hwk := mb_walk (Nat.mod_lt n (by decide : 0 < claimGroup)) hQ.2.2.1
  have hc0 := mono_placed hwk hpl
  obtain ⟨hX, hY⟩ := mono_plain monoKinds_guest hn0 hn hinc hv hH hp (c0 := q.2)
    (fun σ' bufs ks' he => by cases he; exact hc0) hRc hRe
  have hF : bigsOf n + groupsOf n < 2 ^ 23 := by simp only [bigsOf, groupsOf]; omega
  refine plainIn_of_at hX hY fun i hi => ?_
  rcases hi with hi | ⟨r, hr, hi⟩
  · exact Or.inl hi
  · refine Or.inr ⟨Or.inl (bufAddrs_node.mpr (Or.inl ⟨(mbCh, monoRec * frames n), ?_, i - q.2, ?_, ?_⟩)), ?_⟩
    · rw [Memory.events_node (P := coreProgram) mb_find hwk, allocDsts_flat (mb_selAllocs σ).2,
        (mb_selAllocs σ).1]
      simp [monoBufs]
    · simp only [frames, monoRec, keccakState] at hi ⊢; omega
    · rw [hc0, Da.limb0_gen_pow_mul]
      congr 1
      simp only [monoRec, keccakState] at hi; omega
    · rintro j ⟨r', hr', rfl⟩ heq
      have hij := gpow_eq_win (a := q.2) heq
        (by simp only [monoRec, fsToken] at hr' ⊢; omega) (by simp only [monoRec, keccakState] at hi ⊢; omega)
      simp only [monoRec, keccakState, fsToken] at hi hij; omega

end

end LeanVM.Guest.B1.Digest
