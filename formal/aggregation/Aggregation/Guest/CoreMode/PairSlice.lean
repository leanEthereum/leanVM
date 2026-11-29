/-
  Aggregation.Guest.CoreMode.PairSlice

  A long function's pairing pass checked in windows over slices of its code chunks and of its advice's
  parts: no window walks the code or the hints before it.
-/

module

public import Aggregation.Guest.CoreMode.PairRun
public import Aggregation.Guest.CoreMode.PairKEq
public import Aggregation.Guest.Bridge.ProgAlSlice

/-!
# The pairing's windows over slices

A window of the pass over the whole code would drop the offsets before it, which the kernel walks
every time; for a long function the walk outweighs a late window. `winOkHS` hands a window the slice
of the code's chunks between two cuts (`Bridge.slice`, built from the chunks it touches), and the
slice of the advice's parts its offsets consume (the parts the advice is written in, `Statement.Data`),
which it must consume whole. The hints after them are at later offsets, so the window's run is the
whole pass's there (`pairGo_appHs`), and a chain of such windows (`ChainHS`) from the chunks' start to
their end is the whole pass (`pairOk_of_chainS`, by `Bridge.slice_rest` and `pairGo_append`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest.Bridge
open LeanVM.Guest.Core (Stmt)
open LeanVM.Guest.Exec (Trie natSeq natSeq_eq)

@[expose] public section

/-! ## Slices and states by the recursors

The kernel walks `slice`'s `List.drop`, `take` and `flatten`, `sliceOk`'s lengths and the derived equality of the named
states by their compiled recursion; a window reads them by the recursors instead (`sliceK_eq`, `sliceOkK_eq`, `kstEqK_iff`). -/

/-- `l.drop n`, by the recursors. -/
noncomputable def dropK {α : Type} (l : List α) (n : ℕ) : List α :=
  List.rec (motive := fun _ ↦ ℕ → List α) (fun _ ↦ [])
    (fun a as r n ↦ Nat.rec (motive := fun _ ↦ List α) (a :: as) (fun m _ ↦ r m) n) l n

/-- `l.take n`, by the recursors. -/
noncomputable def takeK {α : Type} (l : List α) (n : ℕ) : List α :=
  List.rec (motive := fun _ ↦ ℕ → List α) (fun _ ↦ [])
    (fun a _ r n ↦ Nat.rec (motive := fun _ ↦ List α) [] (fun m _ ↦ a :: r m) n) l n

/-- `l.length + n`, by the recursor, the count evaluated at each element. -/
noncomputable def lenK {α : Type} (l : List α) (n : ℕ) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun n ↦ n) (fun _ _ r n ↦ natSeq (Nat.succ n) r) l n

/-- What a slice cuts from: the parts it spans whole, then the last one's prefix. -/
noncomputable def sliceBody {α : Type} (L : List (List α)) (a b : PCut) : List α :=
  Core.appR (Core.flatR (takeK (dropK L a.1) (Nat.sub b.1 a.1))) (takeK (getR L b.1 []) b.2)

/-- `slice`, by the recursors. -/
noncomputable def sliceK {α : Type} (L : List (List α)) (a b : PCut) : List α := dropK (sliceBody L a b) a.2

/-- `sliceOk`, by the recursors. -/
noncomputable def sliceOkK {α : Type} (L : List (List α)) (a b : PCut) : Bool :=
  Nat.ble a.1 b.1 && Nat.ble a.2 (lenK (sliceBody L a b) 0) && Nat.ble b.2 (lenK (getR L b.1 []) 0)

/-- Two lists agree, entry by entry by `e`. -/
noncomputable def eqLK {α : Type} (e : α → α → Bool) (l m : List α) : Bool :=
  List.rec (motive := fun _ ↦ List α → Bool) (fun m ↦ List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) m)
    (fun a _ r m ↦ List.rec (motive := fun _ ↦ Bool) false (fun b bs _ ↦ Bool.rec false (r bs) (e a b)) m) l m

/-- Two cursors agree. -/
noncomputable def curEqK (c d : Cur) : Bool :=
  Bool.rec false (eqLK (fun x y ↦ Bool.rec false (Nat.beq x.2 y.2) (Nat.beq x.1 y.1)) c.1 d.1) (Nat.beq c.2 d.2)

/-- Two named states agree. -/
noncomputable def kstEqK (K L : KSt) : Bool :=
  Bool.rec false (Bool.rec false (Bool.rec false
    (eqLK (fun x y ↦ Bool.rec false (Bool.rec false (Nat.beq x.2.2 y.2.2) (curEqK x.2.1 y.2.1)) (Nat.beq x.1 y.1)) K.tabs L.tabs)
    (eqLK (fun x y ↦ Bool.rec false (curEqK x.2 y.2) (Nat.beq x.1 y.1)) K.pend L.pend))
    (Option.rec (motive := fun _ ↦ Bool) (Option.rec (motive := fun _ ↦ Bool) true (fun _ ↦ false) L.cur)
      (fun c ↦ Option.rec (motive := fun _ ↦ Bool) false (fun d ↦ curEqK c d) L.cur) K.cur)) (Nat.beq K.i L.i)

/-- **A window of the pairing over a slice**: from the named state `Ka`, the pass over the code's
chunks `C` between the cuts `a` and `b`, with the hints of the advice's parts `A` between the cuts
`ha` and `hb`, consumes them all and reaches `Kb`. -/
noncomputable def winOkHS (X : AlignCtx) (H : HCert) (O S : Trie Unit) (body : List Stmt)
    (C : List (List OffsetInstruction)) (A : List (List (ℕ × List Prover.Exec.Hint))) (a b ha hb : PCut)
    (Ka Kb : KSt) : Bool :=
  sliceOkK C a b && sliceOkK A ha hb && (PairCtx.ofH X H O S).seq fun P ↦
    (pairGoK P (sliceK C a b) (stOfK body (sliceK A ha hb) Ka) []).any fun p ↦
      p.1.hs.isEmpty && kstEqK (keyOfSt p.1) Kb

/-- The last cuts and state: at the chunks' end, no hint left, nothing pending. -/
def chainEndS (C : List (List OffsetInstruction)) (A : List (List (ℕ × List Prover.Exec.Hint))) (c h : PCut)
    (K : KSt) : Bool :=
  Nat.beq c.1 (lenTR C 0) && Nat.beq c.2 0 && (restL A h).isEmpty && K.cur.isNone && K.pend.isEmpty

/-- **A chain of cuts and named states**: each window over the slices from one to the next, the last
at the end. -/
def ChainHS (X : AlignCtx) (H : HCert) (O S : Trie Unit) (body : List Stmt) (C : List (List OffsetInstruction))
    (A : List (List (ℕ × List Prover.Exec.Hint))) : PCut × PCut × KSt → List (PCut × PCut × KSt) → Prop
  | (c, h, K), [] => chainEndS C A c h K = true
  | (c, h, K), (c', h', K') :: ks =>
    winOkHS X H O S body C A c c' h h' K K' = true ∧ ChainHS X H O S body C A (c', h', K') ks

end

public section

theorem dropK_eq {α : Type} : ∀ (l : List α) (n : ℕ), dropK l n = l.drop n
  | [], n => by cases n <;> rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => dropK_eq l n

theorem takeK_eq {α : Type} : ∀ (l : List α) (n : ℕ), takeK l n = l.take n
  | [], n => by cases n <;> rfl
  | _ :: _, 0 => rfl
  | a :: l, n + 1 => congrArg (a :: ·) (takeK_eq l n)

theorem lenK_eq {α : Type} : ∀ (l : List α) (n : ℕ), lenK l n = l.length + n
  | [], _ => by simp [lenK]
  | _ :: l, n => by
    show natSeq (Nat.succ n) (lenK l) = _
    rw [natSeq_eq, lenK_eq l]; simp; omega

theorem sliceBody_eq {α : Type} (L : List (List α)) (a b : PCut) :
    sliceBody L a b = ((L.drop a.1).take (b.1 - a.1)).flatten ++ (L.getD b.1 []).take b.2 := by
  simp only [sliceBody, Core.appR_eq, Core.flatR_eq, takeK_eq, dropK_eq, getR_eq]; rfl

theorem sliceK_eq {α : Type} (L : List (List α)) (a b : PCut) : sliceK L a b = slice L a b := by
  rw [sliceK, dropK_eq, sliceBody_eq, slice]

theorem sliceOkK_eq {α : Type} (L : List (List α)) (a b : PCut) : sliceOkK L a b = sliceOk L a b := by
  rw [sliceOkK, sliceOk, lenK_eq, lenK_eq, lenTR_eq, lenTR_eq, sliceBody_eq, getR_eq]

private theorem beq_iff' (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h ↦ h ▸ Nat.beq_refl a⟩

private theorem rec_and_iff {a b : Bool} {P Q : Prop} (ha : a = true ↔ P) (hb : b = true ↔ Q) :
    Bool.rec false b a = true ↔ P ∧ Q := by
  cases a <;> cases b <;> simp_all

theorem eqLK_iff {α : Type} {e : α → α → Bool} (he : ∀ a b, e a b = true ↔ a = b) :
    ∀ l m : List α, eqLK e l m = true ↔ l = m
  | [], [] => by simp [eqLK]
  | [], _ :: _ => by simp [eqLK]
  | _ :: _, [] => by simp [eqLK]
  | a :: l, b :: m => by
    show Bool.rec false (eqLK e l m) (e a b) = true ↔ _
    rw [rec_and_iff (he a b) (eqLK_iff he l m), List.cons.injEq]

theorem curEqK_iff (c d : Cur) : curEqK c d = true ↔ c = d := by
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  have he : ∀ x y : ℕ × ℕ, Bool.rec false (Nat.beq x.2 y.2) (Nat.beq x.1 y.1) = true ↔ x = y := fun x y ↦ by
    rw [rec_and_iff (beq_iff' _ _) (beq_iff' _ _), Prod.ext_iff]
  show Bool.rec false (eqLK _ c1 d1) (Nat.beq c2 d2) = true ↔ _
  rw [rec_and_iff (beq_iff' _ _) (eqLK_iff he c1 d1), Prod.mk.injEq, and_comm]

theorem kstEqK_iff (K L : KSt) : kstEqK K L = true ↔ K = L := by
  obtain ⟨i, cur, pend, tabs⟩ := K
  obtain ⟨i', cur', pend', tabs'⟩ := L
  have hcur : Option.rec (motive := fun _ ↦ Bool) (Option.rec (motive := fun _ ↦ Bool) true (fun _ ↦ false) cur')
      (fun c ↦ Option.rec (motive := fun _ ↦ Bool) false (fun d ↦ curEqK c d) cur') cur = true ↔ cur = cur' := by
    cases cur <;> cases cur' <;> simp [curEqK_iff]
  have hp : ∀ x y : ℕ × Cur, Bool.rec false (curEqK x.2 y.2) (Nat.beq x.1 y.1) = true ↔ x = y := fun x y ↦ by
    rw [rec_and_iff (beq_iff' _ _) (curEqK_iff _ _)]; exact Prod.ext_iff.symm
  have ht : ∀ x y : ℕ × Cur × ℕ,
      Bool.rec false (Bool.rec false (Nat.beq x.2.2 y.2.2) (curEqK x.2.1 y.2.1)) (Nat.beq x.1 y.1) = true ↔ x = y :=
    fun x y ↦ by
      rw [rec_and_iff (beq_iff' _ _) (rec_and_iff (curEqK_iff _ _) (beq_iff' _ _))]
      obtain ⟨x1, x2, x3⟩ := x
      obtain ⟨y1, y2, y3⟩ := y
      simp
  show Bool.rec false (Bool.rec false (Bool.rec false (eqLK _ tabs tabs') (eqLK _ pend pend')) (Option.rec _ _ cur))
    (Nat.beq i i') = true ↔ _
  rw [rec_and_iff (beq_iff' _ _) (rec_and_iff hcur (rec_and_iff (eqLK_iff hp pend pend') (eqLK_iff ht tabs tabs'))),
    KSt.mk.injEq]

theorem winOkHS_run {X : AlignCtx} {H : HCert} {O S : Trie Unit} {body : List Stmt}
    {C : List (List OffsetInstruction)} {A : List (List (ℕ × List Prover.Exec.Hint))} {a b ha hb : PCut}
    {Ka Kb : KSt} (h : winOkHS X H O S body C A a b ha hb Ka Kb = true) :
    sliceOk C a b = true ∧ sliceOk A ha hb = true ∧ ∃ st acc,
      pairGo (PairCtx.ofH X H O S) (slice C a b) (stOfK body (slice A ha hb) Ka) [] = some (st, acc) ∧
        st.hs = [] ∧ keyOfSt st = Kb := by
  simp only [winOkHS, Bool.and_eq_true, PairCtx.seq_eq, sliceOkK_eq, sliceK_eq, pairGoK_eq] at h
  obtain ⟨⟨hc, ha⟩, h⟩ := h
  refine ⟨hc, ha, ?_⟩
  generalize pairGo _ _ _ _ = r at h
  obtain _ | ⟨st, acc⟩ := r
  · cases h
  · simp only [Option.any_some, Bool.and_eq_true, List.isEmpty_iff, kstEqK_iff] at h
    exact ⟨st, acc, rfl, h⟩

/-- The hints a chain leaves are at its first state's offsets or later. -/
theorem chainHS_rest {X : AlignCtx} {H : HCert} {O S : Trie Unit} {body : List Stmt}
    {C : List (List OffsetInstruction)} {A : List (List (ℕ × List Prover.Exec.Hint))} :
    ∀ (ks : List (PCut × PCut × KSt)) (c h : PCut) (K : KSt), ChainHS X H O S body C A (c, h, K) ks →
      ∀ p ∈ restL A h, X.entry + K.i ≤ p.1
  | [], c, h, K, hc => by
    simp only [ChainHS, chainEndS, Bool.and_eq_true, List.isEmpty_iff] at hc
    simp [hc.1.1.2]
  | (c', h', K') :: ks, c, h, K, hc => by
    obtain ⟨hw, hc⟩ := hc
    obtain ⟨-, hs, st, acc, hrun, hnil, hK⟩ := winOkHS_run hw
    obtain ⟨hi, hcons⟩ := pairGo_eq _ _ hrun
    have ih := chainHS_rest ks c' h' K' hc
    intro p hp
    rw [← slice_rest hs, List.mem_append] at hp
    rcases hp with hp | hp
    · rcases hcons p hp with hp | hp
      · simp [hnil] at hp
      · exact hp
    · have := ih p hp
      rw [← hK] at this
      change X.entry + st.i ≤ p.1 at this
      change _ = K.i + _ at hi
      omega

theorem chainHS_go {X : AlignCtx} {H : HCert} {O S : Trie Unit} {body : List Stmt}
    {C : List (List OffsetInstruction)} {A : List (List (ℕ × List Prover.Exec.Hint))} :
    ∀ (ks : List (PCut × PCut × KSt)) (c h : PCut) (K : KSt) (acc : List (ℕ × Zip)),
      ChainHS X H O S body C A (c, h, K) ks → StOk body (restL A h) (stOfK body (restL A h) K) →
      ((pairGo (PairCtx.ofH X H O S) (restL C c) (stOfK body (restL A h) K) acc).bind
        fun p ↦ alignEnd p.1 p.2).isSome
  | [], c, h, K, acc, hc, _ => by
    simp only [ChainHS, chainEndS, Bool.and_eq_true, Nat.beq_eq, Option.isNone_iff_eq_none,
      List.isEmpty_iff, lenTR_eq, Nat.add_zero] at hc
    obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, hcur⟩, hpend⟩ := hc
    obtain ⟨c1, c2⟩ := c
    simp only at h1 h2
    subst h1 h2
    rw [restL_end]
    simp [pairGo, alignEnd, stOfK, hcur, hpend]
  | (c', h', K') :: ks, c, h, K, acc, hc, hst => by
    obtain ⟨hw, hc⟩ := hc
    have hrest := chainHS_rest _ _ _ _ hc
    obtain ⟨hcs, hhs, st1, acc1, h1, hnil, hK⟩ := winOkHS_run hw
    have hst0 : StOk body (slice A h h') (stOfK body (slice A h h') K) :=
      ⟨⟨0, rfl⟩, hst.cur, hst.pend, hst.tabs⟩
    obtain ⟨hst1, hi⟩ := pairGo_ok _ _ hst0 h1
    have happ : stOfK body (restL A h) K = appHs (restL A h') (stOfK body (slice A h h') K) := by
      simp only [stOfK, appHs, ← slice_rest hhs]
    have hrun := pairGo_appHs (PairCtx.ofH X H O S) (restL A h') (slice C c c') (stOfK body (slice A h h') K) acc
      fun p hp ↦ by
        have := hrest p hp
        rw [← hK] at this
        change X.entry + st1.i ≤ p.1 at this
        change _ = K.i + _ at hi
        change X.entry + K.i + _ ≤ p.1
        omega
    rw [pairGo_acc _ _ (stOfK body (slice A h h') K) acc, h1] at hrun
    have hend : appHs (restL A h') st1 = stOfK body (restL A h') K' := by
      have := stOfK_keyOfSt hst1
      rw [hK, hnil] at this
      rw [← this]
      rfl
    rw [← slice_rest hcs, pairGo_append, happ, hrun]
    simp only [Option.map_some, Option.bind_some, hend]
    refine chainHS_go ks c' h' K' (acc1 ++ acc) hc ⟨⟨0, rfl⟩, ?_, ?_, ?_⟩
    all_goals rw [← hend]
    · exact hst1.cur
    · exact hst1.pend
    · exact hst1.tabs

/-- **A chain of windows over slices is the whole pass.** -/
theorem pairOk_of_chainS {X : AlignCtx} {H : HCert} {O S : Trie Unit} {body : List Stmt}
    {C : List (List OffsetInstruction)} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (hpre : alignPre X d = true)
    {A : List (List (ℕ × List Prover.Exec.Hint))} (hA : A.flatten = d.2.2) {ks : List (PCut × PCut × KSt)}
    (hc : ChainHS X H O S body C A ((0, 0), (0, 0), ⟨0, some ([], 0), [], []⟩) ks) :
    pairOk X H O S body C.flatten d = true := by
  rw [pairOk, PairCtx.seq_eq, pairRunK_eq]
  change (alignPre X d && (pairRun (PairCtx.ofH X H O S) body C.flatten d).isSome) = true
  rw [hpre, Bool.true_and]
  have h0 : stOfK body (restL A (0, 0)) ⟨0, some ([], 0), [], []⟩ = ⟨0, d.2.2, some (Zip.init body), [], []⟩ := by
    simp [stOfK, zipOfR_eq, zipOf, zUp, blockAt, Zip.init, restL, hA]
  have hst : StOk body (restL A (0, 0)) (stOfK body (restL A (0, 0)) ⟨0, some ([], 0), [], []⟩) := by
    rw [h0]
    exact ⟨⟨0, by simp [restL, hA]⟩, by simpa using zOk_init body, by simp, by simp⟩
  have := chainHS_go ks _ _ _ [] hc hst
  rw [h0] at this
  simpa [pairRun, restL] using this

end

end LeanVM.Guest.CoreMode
