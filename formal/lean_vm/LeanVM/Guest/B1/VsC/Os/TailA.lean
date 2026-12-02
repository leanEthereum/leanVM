/-
  LeanVM.Guest.B1.VsC.Os.TailA

  `opening_tail_round` completes and is placed: its grind's windows hinted honestly, its table
  reads in the window tables.
-/

module

public import LeanVM.Guest.B1.VsC.LeavesA
public import LeanVM.Guest.B1.Fs.TailRound
public import LeanVM.Guest.B1.Bits.GrindFwd
public import LeanVM.Guest.B1.Bits.GrindWin
public import LeanVM.Guest.B1.Bits.GrindRc
public import LeanVM.Guest.B1.Bits.QueryWindowsLib
public import LeanVM.Guest.B1.VsC.SqueezeFwd
import LeanVM.Guest.CoreRef

/-!
# `opening_tail_round`, completely

`opening_tail_round` reads three words, permutes, and checks its proof of work by `grind_check` of
one bit inlined (`otrBody`, `Fs/TailRoundP.lean`): a straight body with hints, so it is completed on
its forward valuation (`fwdVal`) with the windows of the grind's word as the hints' oracle
(`otrWin`).

* `otr_complete0`: on a memory defined below `2^κ`, `11 ≤ κ` (the windows' range checks pass),
  holding the round's words `c0, c2, n` at the cursor and the window tables at `tabs`, the grind
  passing, the call returns `otrRets`, pops nothing and is exact, and its valuation's table
  pointers are the tables' words `tabs·g^e` (`OtrPtrs`).
* `opening_tail_round_leafA`: placed in any region holding the cursor's three cells and the
  tables' `2^winTabBits`: its loads are through the cursor or `grind_check`'s table pointers
  (`otrLoadOk`, by the kernel).
-/

namespace LeanVM.Guest.B1.VsC

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.Complete LeanVM.Guest.Value LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `opening_tail_round`'s returns on the round's words `c0, c2` and nonce `n`. -/
def otrRets (f0 f1 f2 f3 f4 cur claim c0 c2 n : E) : List E :=
  let g := ((⟨[f0, f1, f2, f3, f4], []⟩ : Fs).absorbAll [c0, c2] dsObserve).grindSqueeze tailGrind n
  g.2.cap ++ [cur * gen ^ 3, c0 + g.1 * (claim + (1 + g.1) * c2), g.1]

/-- The hints' oracle: the honest windows of the grind's word `W`. -/
noncomputable def otrWin (W : E) (k : ℕ) : E := gcWin 1 W (k - 37)

/-- The atoms before the return. -/
def otrAtoms : List Stmt := otrHead ++ gcInlineT 1 37 (.n 25) (.n 7) ++ otrTailA

/-- A call's table pointers are the tables' words. -/
def OtrPtrs (tabs : E) (σ : Val) : Prop := ∀ p ∈ gcPtrs 1 37, ∃ e < 2 ^ 11, σ p = tabs * gen ^ e

theorem otr_split : (Fn.«opening_tail_round».core).body = otrAtoms ++ [.ret otrVs] := by
  rw [otr_body]
  simp only [otrBody, otrTail, otrAtoms, List.append_assoc]

set_option maxRecDepth 100000 in
theorem otr_chk : (chk 8 otrBody).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem otr_stores : storesOf 8 otrBody = [] := by decide +kernel

set_option maxRecDepth 100000 in
theorem otr_atoms : AllAtoms otrAtoms := allAtoms_of_all (by decide +kernel)

theorem otr_body_atoms :
    (Fn.«opening_tail_round».core).body = (atomsOf otrAtoms).map Stmt.atom ++ [.ret otrVs] := by
  rw [otr_split, ← eq_map_atomsOf otr_atoms]

set_option maxRecDepth 100000 in
theorem otr_quiet : (atomsOf otrAtoms).all atomQuiet = true := by decide +kernel

theorem otr_gcAtoms : AllAtoms (gcInlineT 1 37 (.n 25) (.n 7)) := fun s hs ↦
  otr_atoms s (by simp only [otrAtoms, List.mem_append]; exact Or.inl (Or.inr hs))

/-- The head's and tail's atoms: no hint, and every load at the cursor below `3`. -/
def otrPlainOk : Atom → Bool
  | .load _ p off => p == .n 5 && decide (off < 3)
  | .hint _ => false
  | a => !needsSide a

set_option maxRecDepth 100000 in
theorem otr_plain : (atomsOf (otrHead ++ otrTailA)).all otrPlainOk = true := by decide +kernel

theorem mem_otrBody_head {s : Stmt} (h : s ∈ otrHead) : s ∈ otrBody := by
  simp only [otrBody, List.mem_append]; exact Or.inl (Or.inl h)

theorem mem_otrBody_gc {s : Stmt} (h : s ∈ gcInlineT 1 37 (.n 25) (.n 7)) : s ∈ otrBody := by
  simp only [otrBody, List.mem_append]; exact Or.inl (Or.inr h)

theorem mem_otrBody_tail {s : Stmt} (h : s ∈ otrTailA) : s ∈ otrBody := by
  simp only [otrBody, otrTail, List.mem_append]; exact Or.inr (Or.inl h)

/-- **`opening_tail_round` completes**, its grind passing, on a memory holding its three words and
the window tables: its returns `otrRets`, nothing popped, every hint exact, its table pointers the
tables'. -/
theorem otr_complete0 {kd : ℕ} (hkd : 11 ≤ kd) (f0 f1 f2 f3 f4 cur claim tabs c0 c2 n : E)
    (hok : ((⟨[f0, f1, f2, f3, f4], []⟩ : Fs).absorbAll [c0, c2] dsObserve).GrindOk tailGrind n) :
    CallCompletes0 kd "opening_tail_round" [f0, f1, f2, f3, f4, cur, claim, tabs]
      (otrRets f0 f1 f2 f3 f4 cur claim c0 c2 n) (fun rd ↦ ReadsAt rd cur [c0, c2, n] ∧ WinTabs rd tabs)
      (fun rd t ↦ PostQuiet rd t ∧ OtrPtrs tabs t.val) := by
  intro rd hl ⟨hrd, ht⟩
  set args : List E := [f0, f1, f2, f3, f4, cur, claim, tabs] with hargs
  set s := (⟨[f0, f1, f2, f3, f4], []⟩ : Fs).absorbAll [c0, c2] dsObserve with hs
  set W := cellsOfState (s.nonceState n) false 1 with hW
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = fwdVal rd (otrWin W) args otrBody := ⟨_, rfl⟩
  obtain ⟨c', hc⟩ := Option.isSome_iff_exists.mp otr_chk
  have hg : ∀ a, Stmt.atom a ∈ otrBody → Good rd [] (otrWin W) σ a := by
    intro a ha
    have := fwd_good (rd := rd) (w := otrWin W) (args := args) (body := otrBody)
      (show chk args.length otrBody = some c' from hc) a ha
    rwa [show args.length = 8 from rfl, otr_stores, ← hσ] at this
  have hp : ∀ i < 8, σ (.n i) = args.getD i 0 := fun i hi ↦ by
    rw [hσ]
    exact fwd_param (rd := rd) (w := otrWin W) (args := args) (body := otrBody)
      (show chk args.length otrBody = some c' from hc) hi
  clear hσ
  have p0 : σ (.n 0) = f0 := hp 0 (by decide)
  have p1 : σ (.n 1) = f1 := hp 1 (by decide)
  have p2 : σ (.n 2) = f2 := hp 2 (by decide)
  have p3 : σ (.n 3) = f3 := hp 3 (by decide)
  have p4 : σ (.n 4) = f4 := hp 4 (by decide)
  have p5 : σ (.n 5) = cur := hp 5 (by decide)
  have p6 : σ (.n 6) = claim := hp 6 (by decide)
  have p7 : σ (.n 7) = tabs := hp 7 (by decide)
  -- the head's equations
  have gH : ∀ a, Stmt.atom a ∈ otrHead → Good rd [] (otrWin W) σ a := fun a ha ↦ hg a (mem_otrBody_head ha)
  simp only [otrHead, fsNextT, fsNonceT, fsPackT, keccakA, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
    or_false, Stmt.atom.injEq, forall_eq_or_imp, forall_eq, Good] at gH
  obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, -⟩ := gH
  have l13 : σ (.n 13) = c0 := by
    rcases e13 with h | h
    · simp at h
    · rw [h, p5]; exact rdAt_of_loadHolds (hrd 0 (by simp))
  have l16 : σ (.n 16) = c2 := by
    rcases e16 with h | h
    · simp at h
    · rw [h, p5]; exact rdAt_of_loadHolds (hrd 1 (by simp))
  have l19 : σ (.n 19) = n := by
    rcases e19 with h | h
    · simp at h
    · rw [h, p5]; exact rdAt_of_loadHolds (hrd 2 (by simp))
  -- the permutation
  have gk : Good rd [] (otrWin W) σ (.keccak ([14, 15, 17, 18, 20, 21, 22, 23, 8, 9, 10, 11, 12].map V.n)
      ((List.range 13).map fun k ↦ .n (24 + k)) false false) :=
    hg _ (mem_otrBody_head (by simp [otrHead, keccakA]))
  have hk := (keccakA_perm (rd := rd) (holds_of_good gk trivial)).2.2
  have hN : s.nonceState n = permOf [c0, word 0 1, c2, word 0 1, n, word 0 4, 0, 0, f0, f1, f2, f3, f4] := by
    rw [hs, tail_sponge]
    simp [Fs.nonceState, Fs.absorb, rateScalars, perm_eq_cells, pendCells, scalarCells_eq,
      word_dsObserve]
    rfl
  have hins : List.map σ ([14, 15, 17, 18, 20, 21, 22, 23, 8, 9, 10, 11, 12].map V.n) =
      [c0, word 0 1, c2, word 0 1, n, word 0 4, 0, 0, f0, f1, f2, f3, f4] := by
    simp only [List.map_cons, List.map_nil]
    rw [e14, e15, e17, e18, e20, e21, e22, e23, e8, e9, e10, e11, e12, l13, l16, l19, p0, p1, p2, p3,
      p4, word_zero, word_dsObserve]
    rfl
  rw [hins, ← hN] at hk
  have oK : ∀ k (hk' : k < 13), σ (.n (24 + k)) = cellsOfState (s.nonceState n) false ⟨k, hk'⟩ :=
    fun k hk' ↦ by
      have h := outs_eq hk ⟨k, hk'⟩ (by simp [hk'])
      simpa using h
  have h25 : σ (.n 25) = W := oK 1 (by decide)
  -- the grind
  have hrc := gcRc_of_lowDef (le_trans (by decide) hkd) hl
  have hb : (1 : ℕ) ∈ grindBitsDeployed := by decide
  have hgi : ∀ st ∈ gcInlineT 1 37 (.n 25) (.n 7), GoodS rd [] (otrWin W) σ st := by
    intro st hst
    obtain ⟨a, rfl⟩ := otr_gcAtoms st hst
    exact hg a (mem_otrBody_gc hst)
  have hwin : ∀ j ≤ gcW 1, otrWin W (37 + j) = gcWin 1 (σ (.n 25)) j := fun j _ ↦ by
    rw [h25, otrWin, Nat.add_sub_cancel_left]
  have hlow : ((σ (.n 25)).limb 0).lane.toNat % 2 ^ 1 = 0 := by
    rw [h25, hW]
    exact (grindOk_iff (show (1 : ℕ) ≠ 0 by decide) n).mp (by rw [← tailGrind_eq]; exact hok)
  have ht' : WinTabs rd (σ (.n 7)) := by rw [p7]; exact ht
  have hvals := gcInline_vals_of_good hb (show (V.n 25).idx < 37 by decide) (show (V.n 7).idx < 37 by decide)
    hgi (fun a ha ↦ absurd ha (by simp)) hrc ht' hwin
  have hgH : Stmt.HoldsList (fun _ _ _ => True) rd σ (gcInlineT 1 37 (.n 25) (.n 7)) True (fun _ => True) :=
    gcInline_holds_of_good hb (by decide) (by decide) hgi (fun a ha ↦ absurd ha (by simp)) hrc ht' hwin
      hlow trivial
  have hgA := ((holdsList_atoms otr_gcAtoms _ _).mp hgH).1
  have hptrs : OtrPtrs tabs σ := by
    intro p hp'
    rw [← p7]
    exact gcPtrs_of_good hb (by decide) (by decide) hgi (fun a ha ↦ absurd ha (by simp)) hrc ht' hwin p hp'
  -- every atom
  have hA : ∀ a, Stmt.atom a ∈ otrAtoms → a.Holds rd σ ∧ a.Exact rd σ := by
    intro a ha
    simp only [otrAtoms, List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · have hok' := List.all_eq_true.mp otr_plain a (mem_atomsOf' (List.mem_append_left _ ha))
      have hgood := hg a (mem_otrBody_head ha)
      refine ⟨?_, ?_⟩
      · cases a with
        | load d p off =>
          simp only [otrPlainOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok'
          obtain ⟨rfl, hoff⟩ := hok'
          rcases hgood with h | h
          · simp at h
          · obtain ⟨v, hv⟩ : ∃ v, LoadHolds rd cur off v :=
              ⟨[c0, c2, n][off]'(by simpa using hoff), hrd off (by simpa using hoff)⟩
            show LoadHolds rd (σ (.n 5)) off (σ d)
            rw [h, p5, rdAt_of_loadHolds hv]
            exact hv
        | hint h => simp [otrPlainOk] at hok'
        | _ => exact holds_of_good' hgood (by simpa [otrPlainOk] using hok')
      · cases a with
        | hint h => simp [otrPlainOk] at hok'
        | _ => trivial
    · refine ⟨hgA a ha, ?_⟩
      obtain ⟨a', e, hx⟩ := gcInline_exact_of_vals hb hvals _ ha
      cases e
      exact hx rd
    · have hok' := List.all_eq_true.mp otr_plain a (mem_atomsOf' (List.mem_append_right _ ha))
      have hgood := hg a (mem_otrBody_tail ha)
      refine ⟨?_, ?_⟩
      · cases a with
        | load d p off =>
          simp only [otrPlainOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok'
          obtain ⟨rfl, hoff⟩ := hok'
          rcases hgood with h | h
          · simp at h
          · obtain ⟨v, hv⟩ : ∃ v, LoadHolds rd cur off v :=
              ⟨[c0, c2, n][off]'(by simpa using hoff), hrd off (by simpa using hoff)⟩
            show LoadHolds rd (σ (.n 5)) off (σ d)
            rw [h, p5, rdAt_of_loadHolds hv]
            exact hv
        | hint h => simp [otrPlainOk] at hok'
        | _ => exact holds_of_good' hgood (by simpa [otrPlainOk] using hok')
      · cases a with
        | hint h => simp [otrPlainOk] at hok'
        | _ => trivial
  -- the returns
  have gT : ∀ a, Stmt.atom a ∈ otrTailA → Good rd [] (otrWin W) σ a := fun a ha ↦ hg a (mem_otrBody_tail ha)
  simp only [otrTailA, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq, forall_eq_or_imp,
    forall_eq, Good] at gT
  obtain ⟨t101, t102, t103, t104, t105, t106, t107, t108, t109, t110, t111, t112, t113, t114, t115⟩ := gT
  have hrets : otrVs.map σ = otrRets f0 f1 f2 f3 f4 cur claim c0 c2 n := by
    simp only [otrRets, Fs.grindSqueeze_pos _ (show tailGrind ≠ 0 by decide), ← hs, otrVs,
      List.map_cons, List.map_nil]
    simp only [and_self, ↓reduceIte, show (5 : ℕ) < 107 from by decide,
      show (106 : ℕ) < 107 from by decide, show (110 : ℕ) < 111 from by decide,
      show (16 : ℕ) < 111 from by decide, show (24 : ℕ) < 113 from by decide,
      show (112 : ℕ) < 113 from by decide] at t107 t111 t113
    rw [t101, t102, t103, t104, t105, t108, t107, t106, t114, t113, t112, t111, t110, t109, t115,
      oK 8 (by decide), oK 9 (by decide), oK 10 (by decide), oK 11 (by decide), oK 12 (by decide),
      oK 0 (by decide), p5, p6, l13, l16, word_eight, word_one, Keccak.challengeOf_cells]
    rfl
  -- the tree
  have hb' := otr_body_atoms
  have hw : walk σ (Fn.«opening_tail_round».core).body = .ret ((atomsOf otrAtoms).map Ev.atom) otrVs := by
    rw [hb']; exact walk_atoms _ _ _
  have hfind := find_opening_tail_round
  have hev : ∀ bufs, Tree.events coreProgram (.node "opening_tail_round" σ bufs []) =
      (atomsOf otrAtoms).map Ev.atom := by
    intro bufs; simp only [Tree.events, Tree.name, Tree.val, hfind, hw]
  have hpar : (Fn.«opening_tail_round».core).params.map σ = args := by
    rw [otr_params]
    refine List.ext_getElem (by simp [hargs]) fun i h1 h2 ↦ ?_
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    rw [hp i h1, List.getD_eq_getElem _ _ h2]
  refine ⟨.node "opening_tail_round" σ (allocs σ ((atomsOf otrAtoms).map Ev.atom)) [], rfl,
    ⟨_, hfind, hpar, (atomsOf otrAtoms).map Ev.atom, otrVs, hw, hrets,
      holds_atoms fun a h' => (hA a (mem_of_mem_atomsOf h')).1, ?_⟩, ?_, ⟨?_, ?_⟩, hptrs⟩
  · rw [calls_atoms, Tree.KidsValid]; trivial
  · rw [Tree.BufsOk, hev]; exact ⟨rfl, by rw [Tree.BufsOkKids]; trivial⟩
  · rw [Tree.pops_node (P := coreProgram) hfind hw]; exact splice_quiet _ otr_quiet _
  · rw [Tree.every_node]
    refine ⟨fun e he => ?_, by rw [Tree.EveryKids]; trivial⟩
    rw [hev] at he
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp he
    exact (hA a (mem_of_mem_atomsOf ha')).2

/-! ## Placed -/

/-- A load at the cursor below `3`, or one of `grind_check`'s table reads; no heap hint. -/
def otrLoadOk : Atom → Bool
  | .load _ p off => (p == .n 5 && decide (off < 3)) || ((gcPtrs 1 37).contains p && off == 0)
  | a => (atomHeapDest? a).isNone

set_option maxRecDepth 100000 in
theorem otr_loads : (atomsOf otrAtoms).all otrLoadOk = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem otr_pure : Stmt.pureList ["opening_tail_round"] (Fn.«opening_tail_round».core).body = true := by
  decide +kernel

theorem otr_loop : coreProgram.loop "opening_tail_round" = false := by
  rw [Program.loop_of_find? find_opening_tail_round]
  decide +kernel

/-- A table word `tabs·g^e`'s cell is the tables' cell `e`. -/
theorem tab_addr (tabs : E) (e : ℕ) :
    (tabs * gen ^ e).limb 0 * addressOfIndex 0 = tabs.limb 0 * addressOfIndex e := by
  rw [gen_pow_eq_ofK, limb0_mul_ofK]
  simp [Parameters.addressOfIndex]

/-- **`opening_tail_round` completes placed**, its cursor's three cells and the window tables in
`R`. -/
theorem opening_tail_round_leafA (fs : String → ℕ) (al : String → Bool) (cert : String → V → ℕ)
    {kd : ℕ} (hkd : 11 ≤ kd) (f0 f1 f2 f3 f4 cur claim tabs c0 c2 n : E)
    (hok : ((⟨[f0, f1, f2, f3, f4], []⟩ : Fs).absorbAll [c0, c2] dsObserve).GrindOk tailGrind n)
    {R : ℕ → Prop} (hc : ArrIn R cur 3) (ht : ArrIn R tabs (2 ^ winTabBits)) :
    LeafAtA fs al cert kd "opening_tail_round" [f0, f1, f2, f3, f4, cur, claim, tabs]
      (otrRets f0 f1 f2 f3 f4 cur claim c0 c2 n) R (fun _ => True)
      (fun rd ↦ ReadsAt rd cur [c0, c2, n] ∧ WinTabs rd tabs) PostQuiet := by
  have hS : coreProgram.PureIn ["opening_tail_round"] := fun g hg fn' hf' => by
    rw [List.mem_singleton] at hg
    subst hg
    rw [find_opening_tail_round] at hf'
    cases hf'
    exact otr_pure
  have h := leafAtA_of_callCompletes0_leaf (fs := fs) (al := al) (cert := cert) (R := R) hS
    List.mem_cons_self otr_loop (fun fn' σ es vs hfn hw => ?_) (otr_complete0 hkd f0 f1 f2 f3 f4 cur claim tabs c0 c2 n hok)
    (fun rd t _ hpre hn hv _ hq => ?_)
  · exact fun fp c hc' ↦ (h fp c hc').mono (fun _ h => h) (fun _ h => h) (fun _ h => h) (fun _ h => h)
      (fun _ _ _ h => h.1)
  · rw [find_opening_tail_round] at hfn
    cases hfn
    rw [otr_body_atoms, walk_atoms] at hw
    cases hw
    exact calls_atoms _
  · cases t with
    | phantom _ _ => exact hv.elim
    | node g σ bufs kids =>
      obtain ⟨fn', hfn, hpar, es, vs, hw, _, _, hk⟩ := hv
      simp only [Tree.name] at hn
      subst hn
      rw [find_opening_tail_round] at hfn
      cases hfn
      have hb' := otr_body_atoms
      have hw' : walk σ (Fn.«opening_tail_round».core).body = .ret ((atomsOf otrAtoms).map Ev.atom) otrVs := by
        rw [hb']; exact walk_atoms _ _ _
      rw [hw'] at hw
      cases hw
      have hev : (Memory.Tree.node "opening_tail_round" σ bufs kids).events coreProgram =
          (atomsOf otrAtoms).map Ev.atom := by
        simp only [Tree.events, Tree.name, Tree.val, find_opening_tail_round, hw']
      rw [calls_atoms] at hk
      have hkids : kids = [] := by
        cases kids with
        | nil => rfl
        | cons _ _ => simp [Tree.KidsValid] at hk
      subst hkids
      have hσ : ∀ j < 8, σ (.n j) = [f0, f1, f2, f3, f4, cur, claim, tabs].getD j 0 := by
        intro j hj
        have hj' : ((((List.range 8).map V.n).map σ))[j]? = [f0, f1, f2, f3, f4, cur, claim, tabs][j]? := by
          rw [← otr_params, hpar]
        simp [hj] at hj'
        simpa [List.getD_eq_getElem?_getD, hj] using hj'
      have hptrs : OtrPtrs tabs σ := hq.2
      refine ⟨?_, ?_⟩
      · rw [Tree.LoadsR, hev]
        refine ⟨fun A hA => ?_, by rw [Tree.LoadsRKids]; trivial⟩
        simp only [loadAddrs, List.filterMap_map, List.mem_filterMap, Function.comp] at hA
        obtain ⟨a, ha, hA⟩ := hA
        have hk' := List.all_eq_true.mp otr_loads a ha
        cases a with
        | load d p off =>
          simp only [Ev.loadAddr?, Option.some.injEq] at hA
          simp only [otrLoadOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            List.contains_iff_mem] at hk'
          rcases hk' with ⟨rfl, hoff⟩ | ⟨hp, rfl⟩
          · obtain ⟨i, hi, hR⟩ := hc off hoff
            exact ⟨i, by rw [← hA, hσ 5 (by decide)]; exact hi, hR⟩
          · obtain ⟨e, he, hpe⟩ := hptrs p hp
            obtain ⟨i, hi, hR⟩ := ht e (lt_of_lt_of_le he (by decide))
            refine ⟨i, ?_, hR⟩
            rw [← hA, hpe, ← hi]
            exact tab_addr tabs e
        | _ => simp [Ev.loadAddr?] at hA
      · rw [Tree.HintsR, hev]
        refine ⟨fun A hA => ?_, by rw [Tree.HintsRKids]; trivial⟩
        simp only [heapHintAddrs, List.flatMap_map, List.mem_flatMap] at hA
        obtain ⟨a, ha, hA⟩ := hA
        have hk' := List.all_eq_true.mp otr_loads a ha
        rw [hintAddrs_atom_eq] at hA
        cases a with
        | load d p off => simp [atomHeapDest?] at hA
        | _ =>
          simp only [otrLoadOk, Option.isNone_iff_eq_none] at hk'
          rw [hk'] at hA
          simp at hA

end
end LeanVM.Guest.B1.VsC
