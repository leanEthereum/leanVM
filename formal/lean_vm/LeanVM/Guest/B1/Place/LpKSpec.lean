/-
  LeanVM.Guest.B1.Place.LpKSpec

  `level_positions`' tree decorated on spec states at its squeeze run's rows, and owning them.
-/

module

public import LeanVM.Guest.B1.Place.LpProof
public import LeanVM.Guest.B1.Whir.LevelPositionsKNode
public import LeanVM.Guest.B1.Whir.HelperAll
public import LeanVM.Guest.B1.Common.KSpecAcc
public import LeanVM.Guest.B1.Common.KSpecHeap
public import LeanVM.Guest.B1.Common.KSpecPlain
public import LeanVM.Guest.B1.Common.StaticAccs
public import LeanVM.Guest.CoreMode.Fam.RefKinds
public import LeanVM.Guest.B1.Whir.WhKinds
import LeanVM.Guest.Memory.RetokWin
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.CoreIds

/-!
# `level_positions`, decorated

`level_positions` (`lpBody`) allocates its squeeze run at `g^sqzE`, stores its token parameter (`1`) in row `1`,
runs its loop from `g` and reads row `S` back; the loop's iteration `t` reads row `1 + t`, squeezes it and stores the
permutation's token in row `2 + t`. So row `1 + i` holds the state `lpR S0 i`: `S0` the parameter's, each the
squeeze of the one before.

`LpNQ`: the node predicate `level_positions`' completeness gives (`lp_placedQ`): exact, each iteration at its words
with its squeeze's challenge and second cell row `t`'s permutation's (`SqIterF`), the owner at its words
(`LpOwnF`). `lp_kspec`: a valid tree of it, `BufsOk`, every node `LpNQ`, has spec states on its rows from the
parameter's state `S0`, returning row `S`'s, and owns its accesses (`Tree.TokOwn`: store row `1`, then each
iteration's read and store, then the read of row `S`). `lp_loop`: the loop from iteration `t`, its accesses and
its decoration on every heap holding the rows' states.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.B1.Whir LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **Row `1 + i`'s state** from the parameter's `S0`: each the squeeze of the one before. -/
def lpR (S0 : KeccakState) : ℕ → KeccakState
  | 0 => S0
  | i + 1 => (⟨lpR S0 i, []⟩ : Fs).perm

theorem lpR_succ' (S0 : KeccakState) : ∀ t, lpR S0 (t + 1) = lpR (⟨S0, []⟩ : Fs).perm t
  | 0 => by rw [lpR.eq_2, lpR.eq_1, lpR.eq_1]
  | t + 1 =>
    calc lpR S0 (t + 1 + 1) = (⟨lpR S0 (t + 1), []⟩ : Fs).perm := lpR.eq_2 S0 (t + 1)
      _ = (⟨lpR (⟨S0, []⟩ : Fs).perm t, []⟩ : Fs).perm := by rw [lpR_succ' S0 t]
      _ = lpR (⟨S0, []⟩ : Fs).perm (t + 1) := (lpR.eq_2 _ t).symm

/-- **Row `1 + t`'s state is the sponge's after `t` squeezes from `S0`.** -/
theorem squeezeN_lpR : ∀ (t : ℕ) (S0 : KeccakState), ((⟨S0, []⟩ : Fs).squeezeN t).2 = ⟨lpR S0 t, []⟩
  | 0, _ => rfl
  | t + 1, S0 => by
    rw [lpR_succ', ← squeezeN_lpR t]
    rfl

/-- **A level's sample `1 + t` is row `1 + t`'s squeeze's challenge.** -/
theorem sqSample_lpR (w0 : E) (S0 : KeccakState) (t : ℕ) :
    sqSample w0 S0 (1 + t) = challengeOf (⟨lpR S0 t, []⟩ : Fs).perm := by
  have h : 1 + t ≠ 0 := by omega
  simp only [sqSample, h, ↓reduceIte, Nat.add_sub_cancel_left, squeezeN_lpR]
  rfl

/-- **`level_positions`' node predicate** on the entry `e`, its squeeze run at `g^sqzE` of `S` rows from `S0`, the
loop's records at `qp`: exact; an iteration `t < S - 1` at its words, its squeeze's challenge and second cell row
`1 + t`'s permutation's; the owner at its words. -/
def LpNQ (e : FnId × FnId × ℕ × ℕ) (S sqzE : ℕ) (S0 : KeccakState) (qp tabs : E) (rd : Reader) (f : FnId)
    (σ : Val) : Prop :=
  ExactAt coreProgram rd f σ ∧
    (f = e.2.1 → ∃ t, t < S - 1 ∧ SqIterF (lpLvP e.2.2.1 e.2.2.2) (gen ^ (1 + t)) (gen ^ S)
      (ofK (addressOfIndex sqzE)) qp tabs (challengeOf (⟨lpR S0 t, []⟩ : Fs).perm)
      (powCell (⟨lpR S0 t, []⟩ : Fs).perm) σ) ∧
    (f = e.1 → LpOwnF sqzE S σ)

/-! ## Static facts -/

/-- The owner's and the loop's token facts, per entry. -/
noncomputable def lpStaticB (e : FnId × FnId × ℕ × ℕ) : Bool :=
  (osParams 5).filter (guestTk e.1) == [.n 1] &&
    sItems (guestTk e.1) [.n 1] (lpBodyA e.2.2.1 e.2.2.2 e.2.1) ==
      [.ld true (.n 1) (.n 7) 1, .kid, .kid, .ld false (.n 12) (.n 11) 0] &&
    (lpBodyA e.2.2.1 e.2.2.2 e.2.1).all sFlat &&
    tokLoads (guestTk e.1) (lpBody e.2.2.1 e.2.2.2 e.2.1) == [(.n 1, .n 7, 1), (.n 12, .n 11, 0)] &&
    tokCopies (guestTk e.1) (lpBody e.2.2.1 e.2.2.2 e.2.1) == [(.n 13, .n 12)] &&
    guestTk e.1 (.n 13) &&
    (osParams 5).filter (guestTk e.2.1) == [] &&
    sItems (guestTk e.2.1) [] (sqLoopPre (lpLvP e.2.2.1 e.2.2.2) e.2.1) ==
      [.ld false (.n 6) (.n 5) 0, .ld true (.n 12) (.n 5) 1, .kid, .kid] &&
    (sqLoopPre (lpLvP e.2.2.1 e.2.2.2) e.2.1).all sFlat &&
    tokLoads (guestTk e.2.1) (lpLoopBody e.2.2.1 e.2.2.2 e.2.1) == [(.n 6, .n 5, 0), (.n 12, .n 5, 1)] &&
    tokCopies (guestTk e.2.1) (lpLoopBody e.2.2.1 e.2.2.2 e.2.1) == [] &&
    sqDecArgs (lpLvP e.2.2.1 e.2.2.2) == [.n 10, .n (sqLoopE (lpLvP e.2.2.1 e.2.2.2)), .n 4]

theorem lpStatic_ok : lpTable.all lpStaticB = true := by
  decide +kernel

/-- The decoders' functions, by index. -/
noncomputable def lpDecRoots : List ℕ := lpTable.map fun e => dqwName e.2.2.1 e.2.2.2 - 1

/-- The decoders and the functions below them, by index. -/
noncomputable def lpDecL : List ℕ := lpDecRoots ++ reachIdx 12 lpDecRoots 0 []

theorem lpDec_ok : (coverIn lpDecL && subIn lpDecL lpDecL && plainIn lpDecL &&
    lpTable.all fun e => Nat.blt (dqwName e.2.2.1 e.2.2.2 - 1) coreProgram.length &&
      Nat.blt 0 (dqwName e.2.2.1 e.2.2.2)) = true := by
  decide +kernel

variable {e : FnId × FnId × ℕ × ℕ}

theorem lpStatic {e : FnId × FnId × ℕ × ℕ} (he : e ∈ lpTable) :
    (osParams 5).filter (guestTk e.1) = [.n 1] ∧
    sItems (guestTk e.1) [.n 1] (lpBodyA e.2.2.1 e.2.2.2 e.2.1) =
      [.ld true (.n 1) (.n 7) 1, .kid, .kid, .ld false (.n 12) (.n 11) 0] ∧
    (lpBodyA e.2.2.1 e.2.2.2 e.2.1).all sFlat = true ∧
    tokLoads (guestTk e.1) (lpBody e.2.2.1 e.2.2.2 e.2.1) = [(.n 1, .n 7, 1), (.n 12, .n 11, 0)] ∧
    tokCopies (guestTk e.1) (lpBody e.2.2.1 e.2.2.2 e.2.1) = [(.n 13, .n 12)] ∧
    guestTk e.1 (.n 13) = true ∧
    (osParams 5).filter (guestTk e.2.1) = [] ∧
    sItems (guestTk e.2.1) [] (sqLoopPre (lpLvP e.2.2.1 e.2.2.2) e.2.1) =
      [.ld false (.n 6) (.n 5) 0, .ld true (.n 12) (.n 5) 1, .kid, .kid] ∧
    (sqLoopPre (lpLvP e.2.2.1 e.2.2.2) e.2.1).all sFlat = true ∧
    tokLoads (guestTk e.2.1) (lpLoopBody e.2.2.1 e.2.2.2 e.2.1) = [(.n 6, .n 5, 0), (.n 12, .n 5, 1)] ∧
    tokCopies (guestTk e.2.1) (lpLoopBody e.2.2.1 e.2.2.2 e.2.1) = [] ∧
    sqDecArgs (lpLvP e.2.2.1 e.2.2.2) = [.n 10, .n (sqLoopE (lpLvP e.2.2.1 e.2.2.2)), .n 4] := by
  have h := List.all_eq_true.mp lpStatic_ok e he
  simp only [lpStaticB, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-! ## Plain decoders -/

mutual
/-- A valid tree no node of which has a token value accesses no token cell. -/
theorem accs_nil_of_noTok {rd : Reader} : ∀ (t : Tree) {args rets : List E}, t.Valid coreProgram rd args rets →
    t.Every (fun f _ => ∀ v, guestTk f v = false) → t.accs coreProgram guestTk = []
  | .node f σ b ks, _, _, hv, hE => by
    rw [Tree.every_node] at hE
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := id hv
    rw [accs_noLoad hv (fun e he => by
      rw [Memory.events_node (bufs := b) (kids := ks) hf hw] at he
      cases e with
      | atom a => cases a with
        | load d p off => exact hE.1 d
        | _ => trivial
      | _ => trivial)]
    exact List.flatten_eq_nil_iff.mpr fun l hl => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
      exact accs_nil_of_noTokKids (calls es) ks hkv hE.2 k hk
  | .phantom .., _, _, hv, _ => hv.elim

/-- `accs_nil_of_noTok` of the callees. -/
theorem accs_nil_of_noTokKids {rd : Reader} {σ : Val} : ∀ (cs : List Call) (ks : List Tree),
    Tree.KidsValid coreProgram rd σ cs ks → Tree.EveryKids (fun f _ => ∀ v, guestTk f v = false) ks →
    ∀ k ∈ ks, k.accs coreProgram guestTk = []
  | [], [], _, _ => fun _ h => (List.not_mem_nil h).elim
  | c :: cs, k :: ks, ⟨_, hkv, hv⟩, hE => by
    rw [Tree.EveryKids] at hE
    have h0 : k.accs coreProgram guestTk = [] := by
      by_cases ht : c.taken = true
      · simp only [ht, ↓reduceIte] at hkv
        exact accs_nil_of_noTok k hkv hE.1
      · simp only [ht] at hkv
        obtain ⟨⟨_, _, rfl⟩, -⟩ := hkv
        exact accs_phantom
    have h1 := accs_nil_of_noTokKids cs ks hv hE.2
    intro k' h
    rcases List.mem_cons.mp h with rfl | h
    · exact h0
    · exact h1 k' h
  | [], _ :: _, hv, _ => hv.elim
  | _ :: _, [], hv, _ => hv.elim
end

/-- **A decoder's tree** has no token value at any node: it accesses no token cell, is decorated at every heap,
and has no node of an owner or a loop of `lpTable`. -/
theorem lp_dec {e : FnId × FnId × ℕ × ℕ} (he : e ∈ lpTable) {rd : Reader} {t : Tree} {args rets : List E}
    (hn : t.name = dqwName e.2.2.1 e.2.2.2) (hv : t.Valid coreProgram rd args rets) :
    t.Every (fun f _ => ∀ v, guestTk f v = false) ∧ t.accs coreProgram guestTk = [] ∧
      t.KSpecAll coreProgram guestTk := by
  have h := lpDec_ok
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨hM, hLM⟩, hL⟩, hR⟩ := h
  have hin : InL lpDecL t.name := ⟨dqwName e.2.2.1 e.2.2.2 - 1,
    List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩), (hR e he).1, by rw [hn]; have := (hR e he).2; omega⟩
  have hE := (every_of_everyIn (coreProgram_plainIn hM hLM hL rd) t hv hin).mono fun _ _ h => h.1
  exact ⟨hE, accs_nil_of_noTok t hv hE, Tree.KSpecAll.of_plain hM hLM hL hv hin⟩

/-! ## Rows -/

/-- Row `i` of the run at `g^sqzE`. -/
abbrev lpRow (sqzE i : ℕ) : K := addressOfIndex (sqzE + i)

theorem lpRow_inj {sqzE S i j : ℕ} (hS : S < 2 ^ 64 - 1) (hi : i < S) (hj : j < S)
    (h : lpRow sqzE (1 + i) = lpRow sqzE (1 + j)) : i = j := by
  have := gpow_eq_win (a := sqzE + 1) h ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  omega

theorem flEvs_eq (σ : Val) : ∀ l : List Stmt, l.all Main.Stmt.straight = true →
    l.flatMap (Main.slEvs σ) = l.flatMap (flEvs σ)
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons, List.flatMap_cons, flEvs_eq σ l h.2]
    cases s <;> first | rfl | simp [Main.Stmt.straight] at h

/-! ## The loop -/

/-- The accesses of rows `j … j + m - 1`'s iterations: each reads its row, stores the next. -/
def lpRun (sqzE j m : ℕ) : List TokAcc :=
  (List.range' j m).flatMap fun i => [(false, lpRow sqzE i), (true, lpRow sqzE (i + 1))]

theorem lpRun_succ (sqzE j m : ℕ) :
    lpRun sqzE j (m + 1) = (false, lpRow sqzE j) :: (true, lpRow sqzE (j + 1)) :: lpRun sqzE (j + 1) m := by
  simp [lpRun, List.range'_succ]

theorem mem_lpRun {sqzE : ℕ} : ∀ {j m : ℕ} {a : TokAcc}, a ∈ lpRun sqzE j m →
    ∃ i, j ≤ i ∧ i ≤ j + m ∧ a.2 = lpRow sqzE i
  | _, 0, _, h => by simp [lpRun] at h
  | j, m + 1, a, h => by
    rw [lpRun_succ] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨j, le_rfl, by omega, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨j + 1, by omega, by omega, rfl⟩
    · obtain ⟨i, h1, h2, h3⟩ := mem_lpRun h
      exact ⟨i, by omega, by omega, h3⟩

theorem readAddrs_lpRun (sqzE : ℕ) : ∀ j m : ℕ, readAddrs (lpRun sqzE j m) = (List.range' j m).map (lpRow sqzE)
  | _, 0 => by simp [lpRun, readAddrs]
  | j, m + 1 => by
    rw [lpRun_succ, List.range'_succ, List.map_cons, ← readAddrs_lpRun sqzE (j + 1) m]
    simp [readAddrs]

/-- **The loop from iteration `t`, `d + 1` iterations left**: its accesses are its rows' reads and stores, and every
heap holding row `1 + i`'s state `lpR S0 i` decorates it. -/
theorem lp_loop {e : FnId × FnId × ℕ × ℕ} (he : e ∈ lpTable) {S sqzE : ℕ} {S0 : KeccakState} {qp tabs : E}
    (hS : S ≤ 64) {rd : Reader} {H : K → KeccakState}
    (hH : ∀ i, i < S → H (lpRow sqzE (1 + i)) = lpR S0 i) :
    ∀ (d t : ℕ) (k : Tree), t + d + 2 = S → k.name = e.2.1 →
      k.Valid coreProgram rd [gen ^ (1 + t), gen ^ S, ofK (addressOfIndex sqzE), qp, tabs] [] →
      k.Every (LpNQ e S sqzE S0 qp tabs rd) →
      k.accs coreProgram guestTk = lpRun sqzE (1 + t) (d + 1) ∧
        ∃ dd, ∀ ins outs, k.KSpec coreProgram guestTk H dd ins outs := by
  obtain ⟨-, fn0, hf0, hp0, hb0⟩ := lpTable_ok e he
  obtain ⟨-, -, -, -, -, -, hpk, hsi, hfl, hld, hcp, hda⟩ := lpStatic he
  have hkk := lp_kinds e he
  set lv := lpLvP e.2.2.1 e.2.2.2 with hlv
  have hst := sqLoopPre_straight lv e.2.1
  have hbody : fn0.body = sqLoopPre lv e.2.1 ⧺ [.ret []] := hb0.trans (sqLoopBody_pre _ _)
  have hwL : ∀ σ, walk σ fn0.body = .ret ((sqLoopPre lv e.2.1).flatMap (Main.slEvs σ)) [] := fun σ => by
    rw [hbody]; exact Main.walk_straight σ [] _ hst
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro t k htd hn hv hE
    cases k with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    simp only [Tree.name] at hn
    subst f
    rw [Tree.every_node] at hE
    obtain ⟨⟨-, hQl, -⟩, hEk⟩ := hE
    have hv0 := hv
    obtain ⟨fn, hf, hpar, es, vs, hw, -, -, hkv⟩ := hv
    rw [hf0, Option.some.injEq] at hf
    subst hf
    have hw' := hw
    rw [hwL σ, Out.ret.injEq] at hw'
    obtain ⟨rfl, rfl⟩ := hw'
    obtain ⟨t', ht', hpar', h5, hdec, hg, hta, h11⟩ := hQl rfl
    have ht't : t' = t := by
      rw [hp0] at hpar
      rw [hpar] at hpar'
      have h0 := (List.cons.inj hpar').1
      have := gen_pow_inj (by omega) (by omega) h0.symm
      omega
    subst ht't
    have h10 : σ (.n 10) = challengeOf (⟨lpR S0 t', []⟩ : Fs).perm := by
      rw [hda] at hdec
      exact (List.cons.inj hdec).1
    -- the accesses
    have hcalls : calls ((sqLoopPre lv e.2.1).flatMap (Main.slEvs σ)) =
        [⟨sqDecName lv, sqDecArgs lv, [], true⟩,
          ⟨e.2.1, sqTailArgs lv, [], decide (σ (.n (sqLoopE lv + 1 + 2)) ≠ 0)⟩] := by
      rw [(Main.straight_parts σ _ hst).2.2.2, sqLoopPre_calls]; rfl
    rw [hcalls] at hkv
    obtain ⟨k0, k1, rfl⟩ : ∃ k0 k1, kids = [k0, k1] := by
      match kids, hkv with
      | [k0, k1], _ => exact ⟨k0, k1, rfl⟩
      | [], h => exact h.elim
      | [_], h => exact h.2.2.elim
      | _ :: _ :: _ :: _, h => exact h.2.2.2.2.elim
    obtain ⟨hn0, hkv0, hn1, hkv1, -⟩ := hkv
    simp only [↓reduceIte] at hkv0
    have hd0 := lp_dec he hn0 hkv0
    have hacc : (Memory.Tree.node e.2.1 σ bufs [k0, k1]).accs coreProgram guestTk =
        (false, lpRow sqzE (1 + t')) :: (true, lpRow sqzE (2 + t')) :: k1.accs coreProgram guestTk := by
      have a0 : ldAddr σ (.n 5) 0 = lpRow sqzE (1 + t') := by
        rw [ldAddr, h5, lp_addr]; rfl
      have a1 : ldAddr σ (.n 5) 1 = lpRow sqzE (2 + t') := by
        rw [ldAddr, h5, lp_addr, lpRow, show sqzE + (1 + t') + 1 = sqzE + (2 + t') by omega]
      rw [accs_node (P := coreProgram) (bufs := bufs) (kids := [k0, k1]) hf0 hw, hp0, hpk,
        flEvs_eq σ _ hst, evAccs_flat _ _ _ hfl, hsi]
      simp only [Tree.accsKids, realize, hd0.2.1, List.nil_append, List.append_nil, a0, a1]
    have hkn : KNode coreProgram guestTk e.2.1 σ (lpSp (lpR S0 t')) [] :=
      lp_loop_knode he hkk.1 hkk.2 ⟨h10, h11⟩
    have hspec : ∀ (D1 : ∃ dd, ∀ ins outs, k1.KSpec coreProgram guestTk H dd ins outs),
        ∃ dd, ∀ ins outs, (Memory.Tree.node e.2.1 σ bufs [k0, k1]).KSpec coreProgram guestTk H dd ins outs := by
      intro D1
      obtain ⟨dd, hdd⟩ := Tree.KSpec.of_nodeP (H := H) hv0 hkn (fun _ _ => True) fun fn es vs hf hw2 => by
        rw [hf0, Option.some.injEq] at hf
        subst hf
        refine ⟨fun _ _ _ => ⟨fun i p hp htk => ?_, fun i p hp _ => ?_⟩, fun x y hxy htk => ?_,
          fun x p off hx htk => ?_, fun c k hc ht => ?_⟩
        · have hm : p ∈ (osParams 5).filter (guestTk e.2.1) :=
            List.mem_filter.mpr ⟨by rw [← hp0]; exact List.mem_of_getElem? hp, htk⟩
          rw [hpk] at hm; exact absurd hm List.not_mem_nil
        · rw [hwL σ, Out.ret.injEq] at hw2
          rw [← hw2.2] at hp; simp at hp
        · have := mem_tokCopies (hb0 ▸ hw2) hxy htk
          rw [hcp] at this; exact absurd this List.not_mem_nil
        · have hm := mem_tokLoads (hb0 ▸ hw2) hx htk
          rw [hld] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · rw [h5, lp_addr, show sqzE + (1 + t') + 0 = sqzE + (1 + t') by omega,
              (hH t' (by omega) : H (addressOfIndex (sqzE + (1 + t'))) = lpR S0 t')]
            simp [lpSp]
          · rw [h5, lp_addr, show sqzE + (1 + t') + 1 = sqzE + (1 + (t' + 1)) by omega,
              (hH (t' + 1) (by omega) : H (addressOfIndex (sqzE + (1 + (t' + 1)))) = lpR S0 (t' + 1))]
            simp [lpSp, lpR]
        · rw [hwL σ, Out.ret.injEq] at hw2
          rw [← hw2.1, hcalls] at hc
          rcases List.mem_cons.mp hc with e1 | hc
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
            obtain ⟨dk, hdk⟩ := hd0.2.2 H
            exact ⟨dk, hdk _ _⟩
          · rcases List.mem_cons.mp hc with e1 | hc
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
              obtain ⟨dk, hdk⟩ := D1
              exact ⟨dk, hdk _ _⟩
            · exact absurd hc List.not_mem_nil
      exact ⟨dd, fun ins outs => hdd ins outs trivial⟩
  · -- the last iteration: the tail is not entered
    have hg0 : σ (.n (sqLoopE lv + 1 + 2)) = 0 := by
      rw [hg, gen_pow_add_eq_zero_iff]; congr 1; omega
    simp only [hg0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv1
    obtain ⟨⟨g, σ', rfl⟩, -⟩ := hkv1
    refine ⟨?_, hspec ⟨KDec.none, fun _ _ => by rw [Tree.KSpec]; trivial⟩⟩
    rw [hacc, accs_phantom, lpRun_succ]
    simp [lpRun, show 1 + t' + 1 = 2 + t' by omega]
  · -- a later iteration
    have hne : σ (.n (sqLoopE lv + 1 + 2)) ≠ 0 := by
      rw [hg, ne_eq, gen_pow_add_eq_zero_iff]
      intro h0
      have := gen_pow_inj (by omega) (by omega) h0
      omega
    simp only [hne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hkv1
    have hargs : (sqTailArgs lv).map σ = [gen ^ (1 + (t' + 1)), gen ^ S, ofK (addressOfIndex sqzE), qp, tabs] := by
      rw [hta, ← pow_succ, show 1 + t' + 1 = 1 + (t' + 1) by omega]
    rw [hargs] at hkv1
    have hE1 : k1.Every (LpNQ e S sqzE S0 qp tabs rd) := by
      rw [Tree.EveryKids, Tree.EveryKids] at hEk
      exact hEk.2.1
    obtain ⟨ha1, hs1⟩ := ih (t' + 1) k1 (by omega) hn1 hkv1 hE1
    refine ⟨?_, hspec hs1⟩
    rw [hacc, ha1, lpRun_succ sqzE (1 + t') (d + 1), show 1 + t' + 1 = 2 + t' by omega,
      show 1 + (t' + 1) = 2 + t' by omega]

/-! ## The owner -/

theorem accsOk_rows {r : ℕ → K} {N : ℕ} (hr : ∀ i j, i ≤ N → j ≤ N → r i = r j → i = j) :
    ∀ (m j : ℕ) (L0 : List TokAcc), j + m ≤ N → (true, r j) ∈ L0 → (∀ i, j < i → i ≤ N → (true, r i) ∉ L0) →
      AccsOk L0 (((List.range' j m).flatMap fun i => [(false, r i), (true, r (i + 1))]) ++ [(false, r (j + m))])
  | 0, j, L0, _, hj, _ => by
    simp only [List.range'_zero, List.flatMap_nil, List.nil_append, Nat.add_zero, AccsOk, Bool.false_eq_true,
      ↓reduceIte, and_true]
    exact hj
  | m + 1, j, L0, hm, hj, hn => by
    have hj1 : (true, r (j + 1)) ∉ L0 := hn (j + 1) (by omega) (by omega)
    have := accsOk_rows hr m (j + 1) (L0 ++ [(false, r j)] ++ [(true, r (j + 1))]) (by omega) (by simp)
      (fun i hi hiN h => by
        simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, Bool.true_eq_false, false_and,
          true_and, or_false] at h
        rcases h with h | h
        · exact hn i (by omega) hiN h
        · exact absurd (hr i (j + 1) hiN (by omega) h) (by omega))
    rw [show j + 1 + m = j + (m + 1) by omega] at this
    simp only [List.range'_succ, List.flatMap_cons, List.cons_append, List.nil_append, AccsOk, Bool.false_eq_true,
      ↓reduceIte, List.append_assoc]
    refine ⟨hj, by simp [hj1], ?_⟩
    simpa [List.append_assoc] using this

/-- **`level_positions`' tree, decorated and owning its rows**: a valid tree of the entry `e` on `S` squeezes, its
words' buffers, every node `LpNQ` from the parameter's state `S0`: on its rows' states, from `ins 1 = S0` to
`outs 0 = lpR S0 (S - 1)` (row `S`'s), covered by itself as an owner, accessing only its rows `1 .. S`. -/
theorem lp_kspec {e : FnId × FnId × ℕ × ℕ} (he : e ∈ lpTable) {S sqzE : ℕ} {S0 : KeccakState} {qv tabs w0 t0 : E}
    (hS1 : 1 ≤ S) (hS : S ≤ 64) {rd : Reader} {t : Tree} {rets : List E}
    (hv : t.Valid coreProgram rd [w0, t0, qv, tabs, gen ^ S] rets) (hb : t.BufsOk coreProgram)
    (hn : t.name = e.1)
    (hE : t.Every (LpNQ e S sqzE S0 (qv * gen ^ (lpLvP e.2.2.1 e.2.2.2).posOff) tabs rd)) :
    (∀ ins outs, ins 1 = S0 → outs 0 = lpR S0 (S - 1) → t.KSpecAcc coreProgram guestTk ins outs) ∧
      t.TokCover coreProgram guestTk ∧
      ∀ a ∈ t.accs coreProgram guestTk, ∃ i, 1 ≤ i ∧ i ≤ S ∧ a.2 = lpRow sqzE i := by
  obtain ⟨⟨fn0, hf0, hp0, hb0⟩, -⟩ := lpTable_ok e he
  obtain ⟨hpo, hsi, hfl, hld, hcp, h13, -⟩ := lpStatic he
  have hst := lpBodyA_straight e.2.2.1 e.2.2.2 e.2.1
  have hbody : fn0.body = lpBodyA e.2.2.1 e.2.2.2 e.2.1 ⧺ [.ret [.n 13]] := hb0.trans (lpBody_split _ _ _)
  have hwO : ∀ σ, walk σ fn0.body = .ret ((lpBodyA e.2.2.1 e.2.2.2 e.2.1).flatMap (Main.slEvs σ)) [.n 13] :=
    fun σ => by rw [hbody]; exact Main.walk_straight σ _ _ hst
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids => ?_
  simp only [Tree.name] at hn
  subst f
  rw [Tree.every_node] at hE
  obtain ⟨⟨-, -, hQo⟩, hEk⟩ := hE
  obtain ⟨h6, h7, h9, h10, h11⟩ := hQo rfl
  have hv0 := hv
  obtain ⟨fn, hf, hpar, es, vs, hw, -, -, hkv⟩ := hv
  rw [hf0, Option.some.injEq] at hf
  subst hf
  have hw' := hw
  rw [hwO σ, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  rw [hp0] at hpar
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.cons.injEq] at hpar
  obtain ⟨-, -, h2, h3, h4, -⟩ := hpar
  have hcalls : calls ((lpBodyA e.2.2.1 e.2.2.2 e.2.1).flatMap (Main.slEvs σ)) =
      [⟨dqwName e.2.2.1 e.2.2.2, [.n 0, .n 2, .n 3], [], true⟩,
        ⟨e.2.1, [.n 10, .n 4, .n 7, .n 2, .n 3], [], decide (σ (.n 9) ≠ 0)⟩] := by
    rw [(Main.straight_parts σ _ hst).2.2.2, lpBodyA_calls]; rfl
  rw [hcalls] at hkv
  obtain ⟨k0, k1, rfl⟩ : ∃ k0 k1, kids = [k0, k1] := by
    match kids, hkv with
    | [k0, k1], _ => exact ⟨k0, k1, rfl⟩
    | [], h => exact h.elim
    | [_], h => exact h.2.2.elim
    | _ :: _ :: _ :: _, h => exact h.2.2.2.2.elim
  obtain ⟨hn0, hkv0, hn1, hkv1, -⟩ := hkv
  simp only [↓reduceIte] at hkv0
  have hd0 := lp_dec he hn0 hkv0
  -- the loop, entered when `S ≥ 2`
  have hloop : ∀ H : K → KeccakState, (∀ i, i < S → H (lpRow sqzE (1 + i)) = lpR S0 i) →
      k1.accs coreProgram guestTk = lpRun sqzE 1 (S - 1) ∧
        ∃ dd, ∀ ins outs, k1.KSpec coreProgram guestTk H dd ins outs := by
    intro H hH
    by_cases h1 : S = 1
    · subst h1
      have hz : σ (.n 9) = 0 := by rw [h9, pow_one]; exact e_add_eq_zero_iff.mpr rfl
      simp only [hz, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv1
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hkv1
      exact ⟨by simp [accs_phantom, lpRun], KDec.none, fun _ _ => by rw [Tree.KSpec]; trivial⟩
    · have hnz : σ (.n 9) ≠ 0 := by
        rw [h9]
        intro h0
        have h1' : gen ^ 1 = gen ^ S := by rw [pow_one]; exact e_add_eq_zero_iff.mp h0
        have := gen_pow_inj (by omega) (by omega) h1'
        omega
      simp only [hnz, ne_eq, not_false_eq_true, decide_true, ↓reduceIte] at hkv1
      have hargs : ([.n 10, .n 4, .n 7, .n 2, .n 3] : List V).map σ =
          [gen ^ (1 + 0), gen ^ S, ofK (addressOfIndex sqzE), qv * gen ^ (lpLvP e.2.2.1 e.2.2.2).posOff, tabs] := by
        have hpo0 : (lpLvP e.2.2.1 e.2.2.2).posOff = 0 := rfl
        simp [h10, h4, h7, h2, h3, hpo0]
      rw [hargs] at hkv1
      have hE1 : k1.Every (LpNQ e S sqzE S0 (qv * gen ^ (lpLvP e.2.2.1 e.2.2.2).posOff) tabs rd) := by
        rw [Tree.EveryKids, Tree.EveryKids] at hEk
        exact hEk.2.1
      obtain ⟨ha, hs⟩ := lp_loop he hS hH (S - 2) 0 k1 (by omega) hn1 hkv1 hE1
      exact ⟨by rw [ha]; congr 1; omega, hs⟩
  -- the accesses
  have hacc : (Memory.Tree.node e.1 σ bufs [k0, k1]).accs coreProgram guestTk =
      (true, lpRow sqzE 1) :: k1.accs coreProgram guestTk ++ [(false, lpRow sqzE S)] := by
    rw [accs_node (P := coreProgram) (bufs := bufs) (kids := [k0, k1]) hf0 hw, hp0, hpo,
      flEvs_eq σ _ hst, evAccs_flat _ _ _ hfl, hsi]
    simp only [Tree.accsKids, realize, hd0.2.1, List.nil_append, ldAddr, h7, h11]
    rw [addr_gpow, lp_addr]
    simp [lpRow]
  -- the rows' states
  set L : List (K × KeccakState) := (List.range S).map fun i => (lpRow sqzE (1 + i), lpR S0 i) with hL
  have hLk : ∀ q ∈ L, ∀ q' ∈ L, q.1 = q'.1 → q = q' := by
    intro q hq q' hq' h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq'
    rw [List.mem_range] at hi hj
    obtain rfl := lpRow_inj (S := S) (by omega) hi hj h
    rfl
  let Hp : K → Option KeccakState := fun A => (L.find? fun q => decide (q.1 = A)).map Prod.snd
  have hHp : ∀ H, HExt Hp H → ∀ i, i < S → H (lpRow sqzE (1 + i)) = lpR S0 i := by
    intro H hH i hi
    refine hH _ _ ?_
    have hm : (lpRow sqzE (1 + i), lpR S0 i) ∈ L := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have hfs : (L.find? fun q => decide (q.1 = lpRow sqzE (1 + i))).isSome = true :=
      List.find?_isSome.mpr ⟨_, hm, by simp⟩
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hfs
    have hq1 : q.1 = lpRow sqzE (1 + i) := by simpa using List.find?_some hq
    simp only [Hp, hq, Option.map_some]
    rw [hLk q (List.mem_of_find?_eq_some hq) _ hm hq1]
  let H0 : K → KeccakState := fun A => (Hp A).getD zeroState
  have hH0 : HExt Hp H0 := fun A s h => by simp only [H0, h, Option.getD_some]
  have hk1acc := (hloop H0 (hHp H0 hH0)).1
  rw [hk1acc] at hacc
  -- the rows are accessed
  have hsup : ∀ A, (Hp A).isSome = true →
      ∃ b, (b, A) ∈ (Memory.Tree.node e.1 σ bufs [k0, k1]).accs coreProgram guestTk := by
    intro A hA
    simp only [Hp, Option.isSome_map] at hA
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hA
    have hqA : q.1 = A := by simpa using List.find?_some hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hq)
    rw [List.mem_range] at hi
    subst hqA
    rw [hacc]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨true, List.mem_cons_self⟩
    · refine ⟨true, List.mem_cons_of_mem _ (List.mem_append_left _ ?_)⟩
      obtain ⟨m, hm⟩ : ∃ m, S - 1 = (i - 1) + 1 + m := ⟨S - 1 - i, by omega⟩
      rw [hm]
      have key : ∀ j a b, (true, lpRow sqzE (j + a + 1)) ∈ lpRun sqzE j (a + 1 + b) := by
        intro j a
        induction a generalizing j with
        | zero => intro b; rw [show 0 + 1 + b = b + 1 by omega, lpRun_succ]; simp
        | succ a ih =>
          intro b
          rw [show a + 1 + 1 + b = (a + 1 + b) + 1 by omega, lpRun_succ]
          refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
          have := ih (j + 1) b
          rwa [show j + 1 + a + 1 = j + (a + 1) + 1 by omega] at this
      have := key 1 (i - 1) m
      rwa [show 1 + (i - 1) + 1 = 1 + i by omega] at this
  -- injectivity of the rows
  have hrow : ∀ i j, i ≤ S → j ≤ S → lpRow sqzE i = lpRow sqzE j → i = j := fun i j hi hj h => by
    have := gpow_eq_win (a := sqzE) (h : addressOfIndex (sqzE + i) = addressOfIndex (sqzE + j))
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    omega
  -- the accesses' rows
  have hrows : ∀ a ∈ (Memory.Tree.node e.1 σ bufs [k0, k1]).accs coreProgram guestTk,
      ∃ i, 1 ≤ i ∧ i ≤ S ∧ a.2 = lpRow sqzE i := by
    intro a ha
    rw [hacc] at ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨1, le_rfl, hS1, rfl⟩
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨i, h1, h2, h3⟩ := mem_lpRun ha
      exact ⟨i, h1, by omega, h3⟩
    · rw [List.mem_singleton] at ha
      subst ha
      exact ⟨S, hS1, le_rfl, rfl⟩
  refine ⟨fun ins outs hins houts => ⟨Hp, hsup, fun H hH => ?_⟩, ?_, hrows⟩
  · -- the decoration
    obtain ⟨-, hs1⟩ := hloop H (hHp H hH)
    have hH' := hHp H hH
    refine Tree.KSpec.of_node hv0 (lp_knode he (sp := fun v => if v = .n 1 then S0 else lpR S0 (S - 1)))
      fun fn es vs hf hw2 => ?_
    rw [hf0, Option.some.injEq] at hf
    subst hf
    have hw3 := hw2
    rw [hwO σ, Out.ret.injEq] at hw3
    obtain ⟨rfl, rfl⟩ := hw3
    refine ⟨fun i p hp htk => ?_, fun i p hp _ => ?_, fun x y hxy htk => ?_, fun x p off hx htk => ?_,
      fun c k hc ht => ?_⟩
    · have hm : p ∈ (osParams 5).filter (guestTk e.1) :=
        List.mem_filter.mpr ⟨by rw [← hp0]; exact List.mem_of_getElem? hp, htk⟩
      rw [hpo, List.mem_singleton] at hm
      subst hm
      rw [hp0, show osParams 5 = [.n 0, .n 1, .n 2, .n 3, .n 4] from rfl] at hp
      rcases i with _ | _ | i
      · simp at hp
      · simp [hins]
      · rcases i with _ | _ | _ | i <;> simp at hp
    · rcases i with _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        simp [houts]
      · simp at hp
    · have := mem_tokCopies (hb0 ▸ hw2) hxy htk
      rw [hcp, List.mem_singleton, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      simp
    · have hm := mem_tokLoads (hb0 ▸ hw2) hx htk
      rw [hld] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · rw [h7, addr_gpow, show sqzE + 1 = sqzE + (1 + 0) by omega, hH' 0 (by omega)]
        simp [lpR]
      · rw [h11, lp_addr, show sqzE + S + 0 = sqzE + (1 + (S - 1)) by omega, hH' (S - 1) (by omega)]
        simp
    · rw [hcalls] at hc
      rcases List.mem_cons.mp hc with e1 | hc
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
        obtain ⟨dk, hdk⟩ := hd0.2.2 H
        exact ⟨dk, hdk _ _⟩
      · rcases List.mem_cons.mp hc with e1 | hc
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
          obtain ⟨dk, hdk⟩ := hs1
          exact ⟨dk, hdk _ _⟩
        · exact absurd hc List.not_mem_nil
  · -- the owner
    refine tokCover_node.mpr (.inl ⟨fun a ha => ?_, ?_, ?_⟩)
    · have hb1 : bufs = [S + 1] := by
        have h := hb.1
        rw [Memory.events_node hf0 hw, (Main.straight_parts σ _ hst).2.1, lpBodyA_allocs] at h
        simpa [h6, logG_gen_pow (show S + 1 < 2 ^ 64 - 1 by omega)] using h
      obtain ⟨i, hi1, hi2, hia⟩ := hrows a ha
      refine bufAddrs_node.mpr (.inl ⟨(.n 7, S + 1), ?_, i, by omega, ?_⟩)
      · rw [Memory.events_node hf0 hw, (Main.straight_parts σ _ hst).1, lpBodyA_allocs, hb1]
        simp
      · rw [hia, h7, addr_gpow]
    · rw [hacc]
      refine ⟨by simp, ?_⟩
      have := accsOk_rows hrow (S - 1) 1 [(true, lpRow sqzE 1)] (by omega) (by simp)
        (fun i hi hiS h => by
          simp only [List.mem_singleton, Prod.mk.injEq, true_and] at h
          exact absurd (hrow i 1 hiS hS1 h) (by omega))
      simpa [lpRun, show 1 + (S - 1) = S by omega] using this
    · rw [hacc]
      have hr : readAddrs ((true, lpRow sqzE 1) :: lpRun sqzE 1 (S - 1) ++ [(false, lpRow sqzE S)]) =
          (List.range' 1 S).map (lpRow sqzE) := by
        have e1 : readAddrs ((true, lpRow sqzE 1) :: lpRun sqzE 1 (S - 1) ++ [(false, lpRow sqzE S)]) =
            readAddrs (lpRun sqzE 1 (S - 1)) ++ [lpRow sqzE S] := by
          simp [readAddrs, List.filter_append]
        rw [e1, readAddrs_lpRun, show S = (S - 1) + 1 by omega, List.range'_concat, List.map_append]
        simp [show 1 + (S - 1) = S - 1 + 1 by omega]
      rw [hr]
      refine (List.nodup_range' (s := 1) (n := S)).map_on fun i hi j hj h => ?_
      rw [List.mem_range'_1] at hi hj
      exact hrow i j (by omega) (by omega) h
end
end LeanVM.Guest.B1
