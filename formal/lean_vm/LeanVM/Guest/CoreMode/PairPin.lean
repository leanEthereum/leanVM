/-
  LeanVM.Guest.CoreMode.PairPin

  A chain of windows of the pinned pairing pass passes the pairing, and its positions pin each hinted value's hint
  to its `KECCAK` (`Bridge.PinOk`).
-/

module

public import LeanVM.Guest.CoreMode.PairPinDefs
public import LeanVM.Guest.CoreMode.PairRun
public import LeanVM.Guest.CoreMode.PairSound
import LeanVM.Guest.CoreMode.PairKEq
import LeanVM.Guest.CoreMode.PairHeap

/-!
# The pinned pass

`RunP P code st`: every step of the pass over `code` from `st` is pinned (`pinStep`). The pinned pass is the pass
where it runs, every step pinned (`pairGoP_spec`); hints past a run's offsets keep it (`RunP.appHs`), and runs
compose (`RunP.append`), so a chain of windows of it (`ChainPHS`) is a chain of the pass's (`chainHS_of_P`) whose
whole pass is pinned (`chainPHS_run`). Each offset the pass records was visited at a pinned step
(`pairGo_visitP`); the position recorded at a `KECCAK` taking a hinted value then splits after its hints' flow
atoms, which compile the flow hints at its pc (`pairAt_step`) and are as many: the position pins it
(`pinOk_of_chainP`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest.Bridge
open LeanVM.Guest.Core (Stmt Atom)
open LeanVM.Guest.Exec (Trie)

@[expose] public section

/-- **Every step of the pass over `code` from `st` is pinned.** -/
def RunP (P : PairCtx) : List OffsetInstruction → St → Prop
  | [], _ => True
  | ins :: code, st => ∀ p, stepIH P ins st = some p → pinStep P ins st p.2 = true ∧ RunP P code p.1

end

public section

/-! ## Positions -/

/-- **A pinned position**: atoms, the `n`-th flow atom among them followed at once by a `KECCAK` atom taking a
hinted value. -/
theorem pinPos_spec : ∀ {pos : List Stmt} {n : ℕ}, pinPos pos n = true →
    ∃ (as : List Atom) (a κ : Atom) (p : List Stmt), pos = (as ++ [a, κ]).map Stmt.atom ++ p ∧
      flowAtom a = true ∧ freeKAtom κ = true ∧ ((as ++ [a]).filter flowAtom).length = n
  | [], _, h => by simp [pinPos] at h
  | .atom a :: rest, n, h => by
    unfold pinPos at h
    cases ha : flowAtom a <;> simp only [ha, Bool.cond_true, Bool.cond_false] at h
    · obtain ⟨as, a', κ, p, rfl, h1, h2, h3⟩ := pinPos_spec h
      exact ⟨a :: as, a', κ, p, by simp, h1, h2, by
        rw [← h3, List.cons_append, List.filter_cons_of_neg (by simp [ha])]⟩
    · cases hn : Nat.beq n 1 <;> simp only [hn, Bool.cond_true, Bool.cond_false] at h
      · obtain ⟨as, a', κ, p, rfl, h1, h2, h3⟩ := pinPos_spec h
        refine ⟨a :: as, a', κ, p, by simp, h1, h2, ?_⟩
        have hpos : 0 < ((as ++ [a']).filter flowAtom).length := by simp [List.filter_append, h1]
        have hn1 : n ≠ 1 := fun e ↦ by simp [e] at hn
        rw [List.cons_append, List.filter_cons_of_pos ha, List.length_cons, h3]
        omega
      · obtain rfl : n = 1 := Nat.eq_of_beq_eq_true hn
        match rest, h with
        | .atom κ :: p, h => exact ⟨[], a, κ, p, rfl, ha, h, by simp [ha]⟩
  | .ite .. :: _, _, h | .match_ .. :: _, _, h | .call .. :: _, _, h | .callIf .. :: _, _, h
  | .dispatch .. :: _, _, h | .ret .. :: _, _, h => by simp [pinPos] at h

/-- Two splits of a list of statements after atoms: one run of atoms a prefix of the other. -/
theorem atoms_prefix : ∀ {xs ys : List Atom} {p q : List Stmt}, xs.map Stmt.atom ++ p = ys.map Stmt.atom ++ q →
    xs <+: ys ∨ ys <+: xs
  | [], _, _, _, _ => Or.inl (List.nil_prefix)
  | _ :: _, [], _, _, _ => Or.inr (List.nil_prefix)
  | x :: xs, y :: ys, p, q, h => by
    simp only [List.map_cons, List.cons_append, List.cons.injEq, Stmt.atom.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases atoms_prefix h with h | h
    · exact Or.inl (List.prefix_cons_inj _ |>.mpr h)
    · exact Or.inr (List.prefix_cons_inj _ |>.mpr h)

/-- Two splits after atoms with as many flow atoms: the same flow atoms. -/
theorem filter_flow_eq {xs ys : List Atom} {p q : List Stmt} (h : xs.map Stmt.atom ++ p = ys.map Stmt.atom ++ q)
    (hl : (xs.filter flowAtom).length = (ys.filter flowAtom).length) : xs.filter flowAtom = ys.filter flowAtom := by
  rcases atoms_prefix h with h | h
  · exact (h.filter flowAtom).eq_of_length hl
  · exact ((h.filter flowAtom).eq_of_length hl.symm).symm

/-! ## The pinned pass is the pass -/

private theorem toList_append_eq (o : Option (ℕ × Zip)) (acc : List (ℕ × Zip)) :
    Option.rec (motive := fun _ ↦ List (ℕ × Zip)) acc (fun x ↦ x :: acc) o = o.toList ++ acc := by
  cases o <;> rfl

/-- **The pinned pass is the pass, every step pinned.** -/
theorem pairGoP_spec (P : PairCtx) : ∀ (code : List OffsetInstruction) (st : St) (acc : List (ℕ × Zip))
    {r : St × List (ℕ × Zip)}, pairGoP P code st acc = some r → pairGo P code st acc = some r ∧ RunP P code st
  | [], _, _, _, h => ⟨h, trivial⟩
  | ins :: code, st, acc, r, h => by
    change goP P ins (pairGoP P code) st acc = some r at h
    unfold goP at h
    rw [stepK_eq] at h
    rw [pairGo_cons]
    cases hs : stepIH P ins st with
    | none => rw [hs] at h; cases h
    | some p =>
      rw [hs] at h
      obtain ⟨st', o⟩ := p
      dsimp only at h
      cases hpin : pinStep P ins st o with
      | false => rw [hpin] at h; cases h
      | true =>
        rw [hpin, toList_append_eq] at h
        obtain ⟨h1, h2⟩ := pairGoP_spec P code st' _ h
        refine ⟨by simpa using h1, fun q hq ↦ ?_⟩
        rw [hs] at hq
        cases hq
        exact ⟨hpin, h2⟩

/-- **Runs compose.** -/
theorem RunP.append (P : PairCtx) : ∀ (c1 c2 : List OffsetInstruction) (st : St) (acc : List (ℕ × Zip)),
    RunP P c1 st → (∀ r, pairGo P c1 st acc = some r → RunP P c2 r.1) → RunP P (c1 ++ c2) st
  | [], _, st, acc, _, h2 => h2 (st, acc) rfl
  | ins :: c1, c2, st, acc, h1, h2 => fun p hp ↦ by
    obtain ⟨hpin, hr⟩ := h1 p hp
    refine ⟨hpin, RunP.append P c1 c2 p.1 (p.2.toList ++ acc) hr fun r hr' ↦ h2 r ?_⟩
    rw [pairGo_cons, hp, Option.bind_some]
    exact hr'

/-- **Hints past a run's offsets keep it pinned.** -/
theorem RunP.appHs (P : PairCtx) (rest : List (ℕ × List Prover.Exec.Hint)) :
    ∀ (c : List OffsetInstruction) (st : St), (∀ p ∈ rest, P.X.entry + st.i + c.length ≤ p.1) → RunP P c st →
      RunP P c (appHs rest st)
  | [], _, _, _ => trivial
  | ins :: c, st, hr, h => fun p hp ↦ by
    have hr' : ∀ p ∈ rest, P.X.entry + st.i < p.1 := fun p hp ↦ by
      have := hr p hp; simp only [List.length_cons] at this; omega
    change stepIH P ins ⟨st.i, st.hs ++ rest, st.cur, st.pend, st.tabs⟩ = some p at hp
    rw [stepIH_append P ins st rest hr'] at hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨h1, h2⟩ := h q hq
    refine ⟨?_, ?_⟩
    · show (!isKeccak ins || !lastKf (hintsAt (Nat.add P.X.entry st.i) (st.hs ++ rest)).1 || match q.2 with
          | some e => pinPos e.2.pos (flowN (hintsAt (Nat.add P.X.entry st.i) (st.hs ++ rest)).1)
          | none => true) = true
      rw [hintsAt_append (Nat.add P.X.entry st.i) st.hs rest hr']
      exact h1
    · have hi := (stepIH_next P ins hq).1
      exact RunP.appHs P rest c q.1 (fun p hp ↦ by
        have := hr p hp; simp only [List.length_cons] at this; rw [hi]; omega) h2

/-! ## Windows -/

theorem winPinHS_run {X : AlignCtx} {H : HCert} {O S OT ST : Trie Unit} {body : List Stmt}
    {C : List (List OffsetInstruction)} {A : List (List (ℕ × List Prover.Exec.Hint))} {a b ha hb : PCut}
    {Ka Kb : KSt} (h : winPinHS X H O S OT ST body C A a b ha hb Ka Kb = true) :
    sliceOk C a b = true ∧ sliceOk A ha hb = true ∧ ∃ st acc,
      pairGo (PairCtx.ofH X H O S OT ST) (slice C a b) (stOfK body (slice A ha hb) Ka) [] = some (st, acc) ∧
        st.hs = [] ∧ keyOfSt st = Kb ∧
        RunP (PairCtx.ofH X H O S OT ST) (slice C a b) (stOfK body (slice A ha hb) Ka) := by
  simp only [winPinHS, Bool.and_eq_true, PairCtx.seq_eq, sliceOkK_eq, sliceK_eq] at h
  obtain ⟨⟨hc, hs⟩, h⟩ := h
  refine ⟨hc, hs, ?_⟩
  cases hr : pairGoP (PairCtx.ofH X H O S OT ST) (slice C a b) (stOfK body (slice A ha hb) Ka) [] with
  | none => rw [hr] at h; cases h
  | some r =>
    rw [hr] at h
    obtain ⟨h1, h2⟩ := pairGoP_spec _ _ _ _ hr
    simp only [Option.any_some, Bool.and_eq_true, List.isEmpty_iff, kstEqK_iff] at h
    exact ⟨r.1, r.2, h1, h.1, h.2, h2⟩

/-- A window of the pinned pass is one of the pass. -/
theorem winOkHS_of_pin {X : AlignCtx} {H : HCert} {O S OT ST : Trie Unit} {body : List Stmt}
    {C : List (List OffsetInstruction)} {A : List (List (ℕ × List Prover.Exec.Hint))} {a b ha hb : PCut}
    {Ka Kb : KSt} (h : winPinHS X H O S OT ST body C A a b ha hb Ka Kb = true) :
    winOkHS X H O S OT ST body C A a b ha hb Ka Kb = true := by
  obtain ⟨hc, hh, st, acc, hrun, hnil, hK, -⟩ := winPinHS_run h
  simp only [winOkHS, Bool.and_eq_true, PairCtx.seq_eq, sliceOkK_eq, sliceK_eq, pairGoK_eq]
  refine ⟨⟨hc, hh⟩, ?_⟩
  rw [hrun]
  simp [hnil, hK, kstEqK_iff]

/-- A chain of windows of the pinned pass is one of the pass. -/
theorem chainHS_of_P {X : AlignCtx} {H : HCert} {O S OT ST : Trie Unit} {body : List Stmt}
    {C : List (List OffsetInstruction)} {A : List (List (ℕ × List Prover.Exec.Hint))} :
    ∀ {s : PCut × PCut × KSt} {ks : List (PCut × PCut × KSt)}, ChainPHS X H O S OT ST body C A s ks →
      ChainHS X H O S OT ST body C A s ks
  | (_, _, _), [], h => h
  | (_, _, _), (_, _, _) :: _, ⟨hw, h⟩ => ⟨winOkHS_of_pin hw, chainHS_of_P h⟩

/-- **A chain of windows of the pinned pass is pinned through.** -/
theorem chainPHS_run {X : AlignCtx} {H : HCert} {O S OT ST : Trie Unit} {body : List Stmt}
    {C : List (List OffsetInstruction)} {A : List (List (ℕ × List Prover.Exec.Hint))} :
    ∀ (ks : List (PCut × PCut × KSt)) (c h : PCut) (K : KSt), ChainPHS X H O S OT ST body C A (c, h, K) ks →
      StOk body (restL A h) (stOfK body (restL A h) K) →
      RunP (PairCtx.ofH X H O S OT ST) (restL C c) (stOfK body (restL A h) K)
  | [], c, h, K, hc, _ => by
    simp only [ChainPHS, chainEndS, Bool.and_eq_true, Nat.beq_eq, Option.isNone_iff_eq_none,
      List.isEmpty_iff, lenTR_eq, Nat.add_zero] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, -⟩ := hc
    obtain ⟨c1, c2⟩ := c
    simp only at h1 h2
    subst h1 h2
    rw [restL_end]
    trivial
  | (c', h', K') :: ks, c, h, K, hc, hst => by
    obtain ⟨hw, hc⟩ := hc
    have hrest := chainHS_rest _ _ _ _ (chainHS_of_P hc)
    obtain ⟨hcs, hhs, st1, acc1, h1, hnil, hK, hR⟩ := winPinHS_run hw
    have hst0 : StOk body (slice A h h') (stOfK body (slice A h h') K) :=
      ⟨⟨0, rfl⟩, hst.cur, hst.pend, hst.tabs⟩
    obtain ⟨hst1, hi⟩ := pairGo_ok _ _ hst0 h1
    have happ : stOfK body (restL A h) K = appHs (restL A h') (stOfK body (slice A h h') K) := by
      simp only [stOfK, appHs, ← slice_rest hhs]
    have hb : ∀ p ∈ restL A h', (PairCtx.ofH X H O S OT ST).X.entry + (stOfK body (slice A h h') K).i +
        (slice C c c').length ≤ p.1 := fun p hp ↦ by
      have := hrest p hp
      rw [← hK] at this
      change X.entry + st1.i ≤ p.1 at this
      change _ = K.i + _ at hi
      change X.entry + K.i + _ ≤ p.1
      omega
    have hrun := pairGo_appHs (PairCtx.ofH X H O S OT ST) (restL A h') (slice C c c')
      (stOfK body (slice A h h') K) [] hb
    rw [h1] at hrun
    have hend : appHs (restL A h') st1 = stOfK body (restL A h') K' := by
      have := stOfK_keyOfSt hst1
      rw [hK, hnil] at this
      rw [← this]
      rfl
    rw [← slice_rest hcs, happ]
    refine RunP.append _ _ _ _ [] (RunP.appHs _ _ _ _ hb hR) fun r hr ↦ ?_
    rw [hrun] at hr
    simp only [Option.map_some, Option.some.injEq] at hr
    subst hr
    simp only [hend]
    refine chainPHS_run ks c' h' K' hc ⟨⟨0, rfl⟩, ?_, ?_, ?_⟩
    all_goals rw [← hend]
    · exact hst1.cur
    · exact hst1.pend
    · exact hst1.tabs

/-- **A chain of windows of the pinned pass passes the pairing.** -/
theorem pairOk_of_chainP {X : AlignCtx} {H : HCert} {O S OT ST : Trie Unit} {body : List Stmt}
    {C : List (List OffsetInstruction)} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (hpre : alignPre X d = true)
    {A : List (List (ℕ × List Prover.Exec.Hint))} (hA : A.flatten = d.2.2) {ks : List (PCut × PCut × KSt)}
    (hc : ChainPHS X H O S OT ST body C A ((0, 0), (0, 0), ⟨0, some ([], 0), [], []⟩) ks) :
    pairOk X H O S OT ST body C.flatten d = true :=
  pairOk_of_chainS hpre hA (chainHS_of_P hc)

/-! ## The positions pin -/

/-- **Each offset recorded was visited at a pinned step** of the pass. -/
theorem pairGo_visitP (P : PairCtx) {body : List Stmt} {hs0 : List (ℕ × List Prover.Exec.Hint)} :
    ∀ (code : List OffsetInstruction) {st st' : St} {acc acc' : List (ℕ × Zip)}, PInvH P body hs0 st →
      RunP P code st → pairGo P code st acc = some (st', acc') → ∀ e ∈ acc', e ∈ acc ∨
        ∃ sti ins p, PInvH P body hs0 sti ∧ st.i ≤ sti.i ∧ code[sti.i - st.i]? = some ins ∧
          stepIH P ins sti = some p ∧ p.2 = some e ∧ pinStep P ins sti p.2 = true
  | [], _, _, _, _, _, _, h, e, he => by
    simp only [pairGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact Or.inl he
  | ins :: code, st, st', acc, acc', hI, hR, h, e, he => by
    rw [pairGo_cons] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hI', hi⟩ := stepIH_inv hI hp
    obtain ⟨hpin, hR'⟩ := hR p hp
    rcases pairGo_visitP P code hI' hR' h e he with he | ⟨sti, ins', q, h1, h2, h3, h4, h5, h6⟩
    · rcases List.mem_append.mp he with he | he
      · exact Or.inr ⟨st, ins, p, hI, Nat.le_refl _, by simp, hp, Option.mem_toList.mp he, hpin⟩
      · exact Or.inl he
    · refine Or.inr ⟨sti, ins', q, h1, by omega, ?_, h4, h5, h6⟩
      rw [show sti.i - st.i = (sti.i - p.1.i) + 1 by omega, List.getElem?_cons_succ]
      exact h3

private theorem forall₂_length {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → l₁.length = l₂.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => congrArg (· + 1) (forall₂_length h)

private theorem lookup_mem {α : Type} : ∀ {l : List (ℕ × α)} {i : ℕ} {c : α}, l.lookup i = some c → (i, c) ∈ l
  | [], _, _, h => by simp [List.lookup] at h
  | (j, x) :: l, i, c, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hij
      obtain rfl : i = j := by simpa using hij
      cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- **A chain of windows of the pinned pass pins each hinted value's hint to its `KECCAK`**, at the pairing's
positions. -/
theorem pinOk_of_chainP {X : AlignCtx} {H : HCert} {O S OT ST : Trie Unit} {body : List Stmt}
    {C : List (List OffsetInstruction)} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (hpre : alignPre X d = true)
    {A : List (List (ℕ × List Prover.Exec.Hint))} (hA : A.flatten = d.2.2) {ks : List (PCut × PCut × KSt)}
    (hc : ChainPHS X H O S OT ST body C A ((0, 0), (0, 0), ⟨0, some ([], 0), [], []⟩) ks) :
    PinOk X C.flatten d (pairAt (PairCtx.ofH X H O S OT ST) body C.flatten d) := by
  intro i pos ins hat hins hk hlk
  have hok := pairOk_of_chainP hpre hA hc
  have h0 : stOfK body (restL A (0, 0)) ⟨0, some ([], 0), [], []⟩ = ⟨0, d.2.2, some (Zip.init body), [], []⟩ := by
    simp [stOfK, zipOfR_eq, zipOf, zUp, blockAt, Zip.init, restL, hA]
  have hst : StOk body (restL A (0, 0)) (stOfK body (restL A (0, 0)) ⟨0, some ([], 0), [], []⟩) := by
    rw [h0]
    exact ⟨⟨0, by simp [restL, hA]⟩, by simpa using zOk_init body, by simp, by simp⟩
  have hR := chainPHS_run ks _ _ _ hc hst
  rw [h0, show restL C (0, 0) = C.flatten by simp [restL]] at hR
  have hpre' : alignPre (PairCtx.ofH X H O S OT ST).X d = true := hpre
  simp only [alignPre, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.ble_eq] at hpre'
  obtain ⟨⟨⟨-, -⟩, hup⟩, hge⟩ := hpre'
  have hI0 : PInvH (PairCtx.ofH X H O S OT ST) body d.2.2 ⟨0, d.2.2, some (Zip.init body), [], []⟩ :=
    ⟨⟨⟨0, rfl⟩, by simpa using zOk_init body, by simp, by simp⟩, by simp [TabInvH],
      ⟨[], rfl, by simp, fun q hq ↦ by simpa using hge q hq, hup⟩⟩
  have hat' := hat
  simp only [pairAt] at hat'
  obtain ⟨c, hcl, rfl⟩ := Option.map_eq_some_iff.mp hat'
  obtain ⟨l, hl, hlook⟩ := Option.bind_eq_some_iff.mp hcl
  simp only [pairRun] at hl
  obtain ⟨⟨st', acc'⟩, hgo, hend⟩ := Option.bind_eq_some_iff.mp hl
  simp only [alignEnd, Bool.cond_eq_ite, Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hend
  obtain rfl : acc' = l := by
    split at hend
    · exact Option.some.inj hend
    · cases hend
  rcases pairGo_visitP _ C.flatten hI0 hR hgo (i, c) (lookup_mem hlook) with
    he | ⟨sti, ins', p, hI, -, hins', hp, hp2, hpin⟩
  · simp at he
  rcases stepIH_eq hp with ⟨-, -, rfl⟩ | ⟨c', -, -, hv⟩
  · cases hp2
  obtain ⟨_, _, _, hpe⟩ := visitH_shape hv
  have hci : (i, c) = (sti.i, c') := by rw [hpe] at hp2; exact (Option.some.inj hp2).symm
  simp only [Prod.mk.injEq] at hci
  obtain ⟨rfl, -⟩ := hci
  rw [Nat.sub_zero, hins] at hins'
  obtain rfl := Option.some.inj hins'
  simp only [pinStep, hk, Bool.not_true, Bool.false_or, hp2] at hpin
  rw [hsInv_lookup hI.hs] at hpin
  have hlk' : lastKf ((d.2.2.lookup ((PairCtx.ofH X H O S OT ST).X.entry + sti.i)).getD []) = true := hlk
  simp only [hlk', Bool.not_true, Bool.false_or] at hpin
  obtain ⟨as, a, κ, q, hpos, ha, hκ, hn⟩ := pinPos_spec hpin
  obtain ⟨-, z, as', -, -, hpos', -, hpairs, -⟩ := pairAt_step hok hat
  have hsplit : (as ++ [a]).map Stmt.atom ++ (Stmt.atom κ :: q) = as'.map Stmt.atom ++ z.pos := by
    rw [← hpos', hpos]; simp
  have hfl := filter_flow_eq hsplit (by rw [hn, forall₂_length hpairs]; rfl)
  exact ⟨as, a, κ, q, hpos, ha, hκ, hfl ▸ hpairs⟩

end

end LeanVM.Guest.CoreMode
