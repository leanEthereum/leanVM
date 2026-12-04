/-
  LeanVM.Guest.B1.Opening.QueriesPlaced5

  A deeper iteration's honest valuation.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesPlaced2
import LeanVM.Guest.StmtsAppend

/-!
## Where an honest query reads, and the walk of a body with one branch.
-/

/-!
## The statements of `opening_queries`' loop bodies, by kind; a flat body's walk.
-/

/-!
# One iteration, placed: its statements by kind

An iteration's body is flat: its atoms and its path's `match`es of quiet arms (`oqLoop1A`,
`oqLoop0A`; no call, the walk inline), then the tail's `callIf` and `ret []`. `AtomsOk.matchOk`, `AtomsOk.evs_holds`: a body
holding statement by statement (`BlockOk`) walks (`walk_flatM`) with every event holding.
`oqLoop1A_ok`, `oqLoop0A_ok`: its atoms by kind, its loads through the challenges, the final
coefficients, the positions, the window pointers and windows, the flags, the cap leaves and the
chain; no `frameAddr`, no `HeapBuf`, no call.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Statements by kind -/

theorem AtomsOk.mono {P Q : Atom → Prop} {ss : List Stmt} (h : AtomsOk P ss)
    (hPQ : ∀ a, P a → Q a) : AtomsOk Q ss := fun x hx ↦ by
  rcases h x hx with ⟨a, rfl, ha⟩ | hm
  · exact Or.inl ⟨a, rfl, hPQ a ha⟩
  · exact Or.inr hm

theorem AtomsOk.allocSz {L : V → ℕ → Prop} {F : V → List V → Prop} {ss : List Stmt}
    (h : AtomsOk (AtomKind L F) ss) : ss.filterMap Stmt.allocSz = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  rcases h x hx with ⟨a, rfl, ha⟩ | ⟨y, arms, rfl, -⟩ | ⟨f, args, rets, rfl⟩
  · cases a with
    | hint hh => cases hh <;> first | exact ha.elim | rfl
    | _ => rfl
  · rfl
  · rfl

/-- No call in a list of atoms. -/
theorem callS_atoms {ss : List Stmt} (h : AllAtoms ss) : ss.filterMap Stmt.callS = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := h x hx
  rfl

/-- No call in a flat body. -/
theorem callS_flat {ss : List Stmt} (h : Flat ss) : ss.filterMap Stmt.callS = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  rcases h x hx with ⟨a, rfl⟩ | ⟨y, arms, rfl, -⟩ <;> rfl

theorem AtomsOk.load {L : V → ℕ → Prop} {F : V → List V → Prop} {ss : List Stmt}
    (h : AtomsOk (AtomKind L F) ss) {q : V × ℕ} (hq : q ∈ ss.filterMap stmtLoad?) : L q.1 q.2 := by
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hq
  rcases h x hx with ⟨a, rfl, ha⟩ | ⟨y, arms, rfl, -⟩ | ⟨f, args, rets, rfl⟩
  · cases a with
    | load d p off =>
      simp only [stmtLoad?, Option.some.injEq] at he
      subst he; exact ha
    | _ => simp [stmtLoad?] at he
  · simp [stmtLoad?] at he
  · simp [stmtLoad?] at he

/-- No `frameAddr` in a body whose `frameAddr`s are none (`F = False`). -/
theorem AtomsOk.addrS {L : V → ℕ → Prop} {ss : List Stmt}
    (h : AtomsOk (AtomKind L fun _ _ ↦ False) ss) : ss.filterMap Stmt.addrS = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  rcases h x hx with ⟨a, rfl, ha⟩ | ⟨y, arms, rfl, -⟩ | ⟨f, args, rets, rfl⟩
  · cases a with
    | frameAddr p run => exact ha.elim
    | _ => rfl
  · rfl
  · rfl

/-- **A body holding statement by statement names the arms its `match`es take.** -/
theorem AtomsOk.matchOk {P : Atom → Prop} {ss : List Stmt} (h : AtomsOk P ss) {C : CallRel}
    {rd : Reader} {σ : Val} (hb : BlockOkC C rd σ ss) : ∀ x ∈ ss, MatchOk σ x := fun x hx ↦ by
  rcases h x hx with ⟨a, rfl, -⟩ | ⟨y, arms, rfl, -, hl⟩ | ⟨f, args, rets, rfl⟩
  · trivial
  · obtain ⟨j, hj, hy, -⟩ := hb _ hx
    exact ⟨hl, j, hj, hy⟩
  · trivial

/-- **A body holding statement by statement: its walk's events hold.** -/
theorem AtomsOk.evs_holds {P : Atom → Prop} {ss : List Stmt} (h : AtomsOk P ss) {C : CallRel}
    {rd : Reader} {σ : Val} (hb : BlockOkC C rd σ ss) : ∀ e ∈ ss.flatMap (fmEvs σ), e.Holds rd σ := by
  intro e he
  obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp he
  rcases h x hx with ⟨a, rfl, -⟩ | ⟨y, arms, rfl, -, hl⟩ | ⟨f, args, rets, rfl⟩
  · simp only [fmEvs, slEvs, List.mem_singleton] at he
    subst he
    exact hb _ hx
  · obtain ⟨j, hj, hy, ha⟩ := hb _ hx
    exact fmEvs_match hj hl hy ha e he
  · simp only [fmEvs, slEvs, List.mem_singleton] at he
    subst he
    trivial

/-- An address of the region `R`. -/
def OqIn (R : ℕ → Prop) (A : K) : Prop := ∃ i, A = Parameters.addressOfIndex i ∧ R i

theorem addr_gpow (c k off : ℕ) :
    (ofK (Parameters.addressOfIndex c) * gen ^ k).limb 0 * Parameters.addressOfIndex off =
      Parameters.addressOfIndex (c + k + off) := by
  rw [gen_pow_eq_ofK, ← ofK_mul, gpow_add', limb_ofK]
  simp [gpow_add']

/-- A loop's guard, by kind: no load. -/
theorem oqGuardA_ok {L : V → ℕ → Prop} {F : V → List V → Prop} (g : ℕ) :
    AtomsOk (AtomKind L F) (oqGuardA g) :=
  atomsOk_cons trivial (atomsOk_cons trivial (atomsOk_cons trivial (atomsOk_cons trivial
    (atomsOk_cons trivial atomsOk_nil))))

/-! ## A level-0 iteration's atoms by kind -/

/-- The loads of a level-0 iteration: its queries', the points and the window pointers at
`positions·x²`, `qptrs·x²` offsets `0`, `1`, the chain (non-final levels). -/
def OqIt1L (s : Oq) (p : V) (off : ℕ) : Prop :=
  OqQLoad s (.n oqCoefs) (.n oqHs) (.n 14) (oqCh s 15 true) p off ∨
    OqQLoad s (.n oqCoefs) (.n oqHs) (.n (oqE1 s + 1)) (oqCh s (oqE1 s + 2) false) p off ∨
    (p = .n 11 ∧ off < 2) ∨ (p = .n 12 ∧ off < 2) ∨ (s.final ≠ 1 ∧ p = .n (oqC1 s) ∧ off = 0) ∨
    (s.final ≠ 1 ∧ p = .n (oqC1 s + 6) ∧ off = 1)

theorem oqLoop1A_ok (s : Oq) : AtomsOk (AtomKind (OqIt1L s) fun _ _ ↦ False) (oqLoop1A s) := by
  unfold oqLoop1A
  dsimp only
  refine atomsOk_append (atomsOk_append (atomsOk_append (atomsOk_append (atomsOk_append ?_ ?_) ?_)
    ?_) ?_) (oqGuardA_ok _)
  · exact atomsOk_cons trivial (atomsOk_cons trivial (atomsOk_cons trivial
      (atomsOk_cons (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
      (atomsOk_cons (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))) atomsOk_nil))))
  · exact (oqQuery_atoms_ok _ _ _ _ _ _ _ _ _).mono fun a ha ↦
      AtomKind.mono (fun p off h ↦ Or.inl h) (fun p run h ↦ h) ha
  · exact atomsOk_cons (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
      (atomsOk_cons (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))) atomsOk_nil)
  · exact (oqQuery_atoms_ok _ _ _ _ _ _ _ _ _).mono fun a ha ↦
      AtomKind.mono (fun p off h ↦ Or.inr (Or.inl h)) (fun p run h ↦ h) ha
  · split
    · exact atomsOk_nil
    · rename_i h
      exact atomsOk_cons trivial (atomsOk_cons (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl, rfl⟩)))))
        (atomsOk_cons trivial (atomsOk_cons trivial (atomsOk_cons trivial (atomsOk_cons trivial
        (atomsOk_cons trivial (atomsOk_cons (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl, rfl⟩)))))
        atomsOk_nil)))))))

/-! ## A deeper iteration's atoms by kind -/

/-- The loads of a deeper iteration: its query's, its point `positions[x]`, its window pointer
`qptrs[x]`, the chain (non-final levels). -/
def OqIt0L (s : Oq) (p : V) (off : ℕ) : Prop :=
  OqQLoad s (.n oqCoefs) (.n oqHs) (.n 13) (oqCh s 14 true) p off ∨ (p = .n 10 ∧ off = 0) ∨
    (p = .n 12 ∧ off = 0) ∨ (s.final ≠ 1 ∧ p = .n (oqC0 s) ∧ off = 0) ∨
    (s.final ≠ 1 ∧ p = .n (oqC0 s + 4) ∧ off = 1)

theorem oqLoop0A_ok (s : Oq) : AtomsOk (AtomKind (OqIt0L s) fun _ _ ↦ False) (oqLoop0A s) := by
  unfold oqLoop0A
  dsimp only
  refine atomsOk_append (atomsOk_append (atomsOk_append ?_ ?_) ?_) (oqGuardA_ok _)
  · exact atomsOk_cons trivial (atomsOk_cons (Or.inr (Or.inl ⟨rfl, rfl⟩)) (atomsOk_cons trivial
      (atomsOk_cons (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) atomsOk_nil)))
  · exact (oqQuery_atoms_ok _ _ _ _ _ _ _ _ _).mono fun a ha ↦
      AtomKind.mono (fun p off h ↦ Or.inl h) (fun p run h ↦ h) ha
  · split
    · exact atomsOk_nil
    · rename_i h
      exact atomsOk_cons trivial (atomsOk_cons (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl, rfl⟩))))
        (atomsOk_cons trivial (atomsOk_cons trivial (atomsOk_cons trivial
        (atomsOk_cons (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl, rfl⟩)))) atomsOk_nil)))))

end
end LeanVM.Guest.B1

/-!
# Where a query reads; a body with one branch

`OqQReg`: what a query reads from the caller's region: its challenges, its final coefficients
(final level), its windows (the path's and the cap's two), its flag and its cap leaf.
`oqQLoad_in`: at its honest values each load of a query (`OqQLoad`) reads that region.

`walk_ite_flatM`: a body of flat statements around one branch walks the branch taken;
`ite_parts`: its buffers, frame addresses, calls and loads are those of the flat statements
before, in and after the branch taken (the condition's event has none).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- What a query reads from the caller's region: its challenges, its final coefficients (final
level), its windows (the path's and the cap's two), its flag and its cap leaf. -/
structure OqQReg (R : ℕ → Prop) (s : Oq) (cap flags coefs hs bp : E) (q : ℕ) : Prop where
  co : ∀ off < 2 * s.folds, OqIn R (coefs.limb 0 * Parameters.addressOfIndex off)
  h : s.final = 1 → ∀ off < s.nHs, OqIn R (hs.limb 0 * Parameters.addressOfIndex off)
  b : ∀ off < oqNpw s + 2, OqIn R (bp.limb 0 * Parameters.addressOfIndex off)
  f : OqIn R ((flags * gen ^ (q / 2 ^ (s.pd + 1))).limb 0 * Parameters.addressOfIndex 0)
  c : ∀ e < 2, OqIn R ((cap * gen ^ (4 * (q / 2 ^ (s.pd + 1)) +
    (if q.testBit s.pd then 2 else 0))).limb 0 * Parameters.addressOfIndex e)

theorem OqQReg.mono {R R' : ℕ → Prop} {s : Oq} {cap flags coefs hs bp : E} {q : ℕ}
    (h : OqQReg R s cap flags coefs hs bp q) (hR : ∀ i, R i → R' i) :
    OqQReg R' s cap flags coefs hs bp q :=
  ⟨fun o ho ↦ let ⟨i, h1, h2⟩ := h.co o ho; ⟨i, h1, hR i h2⟩,
    fun hf o ho ↦ let ⟨i, h1, h2⟩ := h.h hf o ho; ⟨i, h1, hR i h2⟩,
    fun o ho ↦ let ⟨i, h1, h2⟩ := h.b o ho; ⟨i, h1, hR i h2⟩,
    let ⟨i, h1, h2⟩ := h.f; ⟨i, h1, hR i h2⟩,
    fun e he ↦ let ⟨i, h1, h2⟩ := h.c e he; ⟨i, h1, hR i h2⟩⟩

/-- **A query's load reads the caller's region**, at its honest values. -/
theorem oqQLoad_in {R : ℕ → Prop} {d : QD} {σ : Val} (hv : d.Hv σ) {coefs hs bp : V}
    (hreg : OqQReg R d.s d.capv d.flagsv (σ coefs) (σ hs) (σ bp) d.q) {p : V} {off : ℕ}
    (hl : OqQLoad d.s coefs hs bp d.ch p off) : OqIn R ((σ p).limb 0 * Parameters.addressOfIndex off) := by
  rcases hl with ⟨rfl, ho⟩ | ⟨hf, rfl, ho⟩ | ⟨rfl, ho⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ho⟩
  · exact hreg.co off ho
  · exact hreg.h hf off ho
  · exact hreg.b off ho
  · rw [d.ptr_flag hv]; exact hreg.f
  · rw [d.ptr_cap hv]; exact hreg.c off ho

/-! ## One branch -/

theorem walk_flatM_fall (σ : Val) : ∀ pre : List Stmt, pre.all Stmt.flatM = true →
    (∀ s ∈ pre, MatchOk σ s) → walk σ pre = .fall (pre.flatMap (fmEvs σ))
  | [], _, _ => rfl
  | s :: pre, h, hd => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [walk, walk_flatM_fall σ pre h.2 (fun s' hs' => hd s' (by simp [hs'])),
      walk1_flatM σ s h.1 (hd s (by simp)), Out.seq, Out.pre, List.flatMap_cons]

/-- **A body of flat statements around one branch** walks the branch taken. -/
theorem walk_ite_flatM (σ : Val) (c : V) (z n post : List Stmt) (vs : List V)
    (hb : (if σ c = 0 then z else n).all Stmt.flatM = true)
    (hbm : ∀ s ∈ (if σ c = 0 then z else n), MatchOk σ s)
    (hp : post.all Stmt.flatM = true) (hpm : ∀ s ∈ post, MatchOk σ s) :
    ∀ pre : List Stmt, pre.all Stmt.flatM = true → (∀ s ∈ pre, MatchOk σ s) →
    walk σ (pre ++ .ite c z n :: (post ⧺ [.ret vs])) =
      .ret (pre.flatMap (fmEvs σ) ++ .inK c :: ((if σ c = 0 then z else n).flatMap (fmEvs σ) ++
        post.flatMap (fmEvs σ))) vs
  | [], _, _ => by
    rw [List.nil_append, walk, walk1,
      show (if σ c = 0 then walk σ z else walk σ n) = walk σ (if σ c = 0 then z else n) by
        split <;> rfl,
      walk_flatM_fall σ _ hb hbm, walk_flatM σ vs post hp hpm]
    simp [Out.seq, Out.pre]
  | s :: pre, h, hd => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.cons_append, walk, walk_ite_flatM σ c z n post vs hb hbm hp hpm pre h.2
      (fun s' hs' => hd s' (by simp [hs'])), walk1_flatM σ s h.1 (hd s (by simp)), Out.seq, Out.pre,
      List.flatMap_cons, List.append_assoc]

/-- **A one-branch body's parts** are those of its flat statements before, in and after the branch
taken. -/
theorem ite_parts (σ : Val) (c : V) (pre br post : List Stmt) :
    let es := pre.flatMap (fmEvs σ) ++ .inK c :: (br.flatMap (fmEvs σ) ++ post.flatMap (fmEvs σ))
    let fl := (pre ++ br ++ post).flatMap (fmEvs σ)
    allocDsts es = allocDsts fl ∧ allocs σ es = allocs σ fl ∧ addrs es = addrs fl ∧
      calls es = calls fl ∧ loadAddrs σ es = loadAddrs σ fl := by
  simp only [allocDsts, allocs, addrs, calls, loadAddrs, List.flatMap_append, List.filterMap_append,
    List.filterMap_cons, Ev.allocDst?, Ev.alloc?, Ev.addr?, Ev.call?, Ev.loadAddr?, List.append_assoc]
  trivial

end
end LeanVM.Guest.B1

/-!
# A deeper iteration's valuation

`oqIter0F`: a deeper iteration's honest values (one query, its point `positions[x]` and its window
pointer `qptrs[x]`), from its query and the chain's word. `oqIter0_at`: its body holds statement by
statement, its tail's guard and arguments, its loads' pointers.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader}


/-- The chain step's values of a deeper iteration. -/
def oqStep0V (x ch mu v d : E) : List E := [ch * x, v, v + d, (v + d) * mu, ch * x]

/-- The tail's values of a deeper iteration: the chain step (non-final levels), the guard. -/
def oqIter0C (fin : ℕ) (x N ch mu v d : E) : List E :=
  (if fin = 1 then [] else oqStep0V x ch mu v d) ++ oqGuardV x N

theorem oqG0_eq (s : Oq) : oqG0 s = oqC0 s + (if s.final = 1 then 0 else 5) := by
  unfold oqG0; split <;> rfl

theorem oqIter0C_guard (fin : ℕ) (x N ch mu v d : E) (o : ℕ) :
    (oqIter0C fin x N ch mu v d).getD ((if fin = 1 then 0 else 5) + o) 0 =
      (oqGuardV x N).getD o 0 := by
  unfold oqIter0C
  split
  · rw [List.nil_append, Nat.zero_add]
  · rw [List.getD_append_right _ _ _ _ (by simp [oqStep0V])]
    simp [oqStep0V]

theorem oqIter0C_step {fin : ℕ} (hf : fin ≠ 1) (x N ch mu v d : E) {o : ℕ} (ho : o < 5) :
    (oqIter0C fin x N ch mu v d).getD o 0 = (oqStep0V x ch mu v d).getD o 0 := by
  unfold oqIter0C
  simp only [hf, ↓reduceIte]
  exact List.getD_append _ _ _ _ (by simp [oqStep0V, ho])

/-- **A deeper iteration's honest values**, from its arguments, its query, its window pointer and
the chain's word. -/
def oqIter0F (s : Oq) (args : List E) (D : QD) (v : E) (i : ℕ) : E :=
  let x := args.getD 0 0
  if i < 10 then args.getD i 0
  else if i = 10 then args.getD 2 0 * x
  else if i = 11 then D.x
  else if i = 12 then args.getD 3 0 * x
  else if i = 13 then D.bpv
  else if i < oqC0 s then D.val i
  else (oqIter0C s.final x (args.getD 1 0) (args.getD 8 0) (args.getD 9 0) v
    (oqResV s D.rounds (D.q, D.row, D.sibs))).getD (i - oqC0 s) 0

/-- **A deeper iteration at its honest values.** -/
theorem oqIter0_at {s : Oq} (hs : s.RowShape) (hfin : s.FinOk) {cd j : ℕ}
    {N positions qptrs cap flags coefs hsp ch mu : E} {rounds : List FoldRound} {hsv : List E}
    {w : QW} {bp v : E}
    (hok : (oqQD s cd 14 true 0 bp cap flags rounds hsv w).Ok rd coefs hsp)
    (hx : LoadHolds rd positions j (eOfNat w.1)) (hb : LoadHolds rd qptrs j bp)
    (hv : s.final ≠ 1 → LoadHolds rd ch j v ∧ LoadHolds rd ch (j + 1) ((v + oqResV s rounds w) * mu))
    {σ : Val} (hσ : ∀ i, σ (.n i) = oqIter0F s
      [gen ^ j, N, positions, qptrs, cap, flags, coefs, hsp, ch, mu]
      (oqQD s cd 14 true 0 bp cap flags rounds hsv w) v i) :
    oqLoopParams.map σ = [gen ^ j, N, positions, qptrs, cap, flags, coefs, hsp, ch, mu] ∧
      BlockOkC anyCall rd σ (oqLoop0A s) ∧ (oqQD s cd 14 true 0 bp cap flags rounds hsv w).Hv σ ∧
      σ (.n 10) = positions * gen ^ j ∧ σ (.n 12) = qptrs * gen ^ j ∧ σ (.n 13) = bp ∧
      (s.final ≠ 1 → σ (.n (oqC0 s)) = ch * gen ^ j ∧ σ (.n (oqC0 s + 4)) = ch * gen ^ j) ∧
      σ (.n (oqG0 s + 2)) = gen ^ j * gen + N ∧ σ (.n (oqG0 s + 4)) = gen ^ j * gen := by
  set D := oqQD s cd 14 true 0 bp cap flags rounds hsv w with hD
  set args : List E := [gen ^ j, N, positions, qptrs, cap, flags, coefs, hsp, ch, mu] with hargs
  have hb' : D.b = 14 := rfl
  have he' : D.e = oqC0 s := rfl
  have i1 := D.b_le_ch
  have i2 := D.ch_lt_e
  have eP : ∀ i < 10, σ (.n i) = args.getD i 0 := fun i hi => by
    rw [hσ]; simp only [oqIter0F, hi, ↓reduceIte]
  have e10 : σ (.n 10) = positions * gen ^ j := by rw [hσ]; simp [oqIter0F, hargs]
  have e11 : σ (.n 11) = D.x := by rw [hσ]; simp [oqIter0F]
  have e12 : σ (.n 12) = qptrs * gen ^ j := by rw [hσ]; simp [oqIter0F, hargs]
  have e13 : σ (.n 13) = bp := by rw [hσ]; simp [oqIter0F, hD, oqQD]
  have eQ : D.Hv σ := fun i h1 h2 => by
    rw [hσ]
    simp only [oqIter0F, show ¬ i < 10 by omega, show i ≠ 10 by omega, show i ≠ 11 by omega,
      show i ≠ 12 by omega, show i ≠ 13 by omega, show i < oqC0 s by omega, ↓reduceIte]
  have eC : ∀ o, σ (.n (oqC0 s + o)) = (oqIter0C s.final (gen ^ j) N ch mu v
      (oqResV s rounds w)).getD o 0 := fun o => by
    rw [hσ]
    simp only [oqIter0F, show ¬ oqC0 s + o < 10 by omega, show oqC0 s + o ≠ 10 by omega,
      show oqC0 s + o ≠ 11 by omega, show oqC0 s + o ≠ 12 by omega, show oqC0 s + o ≠ 13 by omega,
      show ¬ oqC0 s + o < oqC0 s by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rfl
  have hp := D.pad_of_emit rfl eQ
  obtain ⟨hA, hres, -⟩ := D.query_complete (σ := σ) (x := .n 11) (bp := .n 13) (cap := .n oqCap)
    (flags := .n oqFlags) (coefs := .n oqCoefs) (hsp := .n oqHs) (C := anyCall) hs hfin
    (by rw [eP 6 (by omega), eP 7 (by omega)]; exact hok) eQ e11 hp.1 hp.2 e13
    (eP 4 (by omega)) (eP 5 (by omega))
  replace hres : s.final ≠ 1 → σ (.n (oqRes s 14 true)) = oqResV s rounds w := fun hf ↦ by
    simp only [oqResV, hf, ↓reduceIte]; exact hres hf
  have eG : ∀ o < 5, σ (.n (oqG0 s + o)) = (oqGuardV (gen ^ j) N).getD o 0 := fun o _ ↦ by
    rw [oqG0_eq, Nat.add_assoc, eC, oqIter0C_guard]
  obtain ⟨hG, eG2, eG4⟩ := oqGuardA_okC (rd := rd) (C := anyCall) (eP 0 (by omega))
    (eP 1 (by omega)) eG
  have eS : s.final ≠ 1 → ∀ o < 5, σ (.n (oqC0 s + o)) =
      (oqStep0V (gen ^ j) ch mu v (oqResV s rounds w)).getD o 0 :=
    fun hf o ho ↦ by rw [eC, oqIter0C_step hf _ _ _ _ _ _ ho]
  refine ⟨?_, fun a ha => ?_, eQ, e10, e12, e13, fun hf ↦ ⟨?_, ?_⟩, eG2, eG4⟩
  · simp only [oqLoopParams, List.map_cons, List.map_nil]
    rw [eP 0 (by omega), eP 1 (by omega), eP 2 (by omega), eP 3 (by omega), eP 4 (by omega),
      eP 5 (by omega), eP 6 (by omega), eP 7 (by omega), eP 8 (by omega), eP 9 (by omega)]
    rfl
  rotate_left
  · have := eS hf 0 (by omega); rw [Nat.add_zero] at this; exact this
  · exact eS hf 4 (by omega)
  simp only [oqLoop0A, List.mem_append] at ha
  rcases ha with (((ha | ha) | ha) | ha)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · show σ (.n 10) = σ (.n oqPos) * σ (.n oqX)
      rw [e10, eP 2 (by omega), eP 0 (by omega)]; rfl
    · show LoadHolds rd (σ (.n 10)) 0 (σ (.n 11))
      rw [e10, e11, loadHolds_mul_gen_pow, Nat.add_zero]
      exact hx
    · show σ (.n 12) = σ (.n oqQp) * σ (.n oqX)
      rw [e12, eP 3 (by omega), eP 0 (by omega)]; rfl
    · show LoadHolds rd (σ (.n 12)) 0 (σ (.n 13))
      rw [e12, e13, loadHolds_mul_gen_pow, Nat.add_zero]
      exact hb
  · exact hA a ha
  · split at ha
    · simp at ha
    · rename_i hf
      obtain ⟨hv0, hv1⟩ := hv hf
      have c0 := eS hf 0 (by omega)
      have c1 : σ (.n (oqC0 s + 1)) = v := eS hf 1 (by omega)
      have c2 : σ (.n (oqC0 s + 2)) = v + oqResV s rounds w := eS hf 2 (by omega)
      have c3 : σ (.n (oqC0 s + 3)) = (v + oqResV s rounds w) * mu := eS hf 3 (by omega)
      have c4 : σ (.n (oqC0 s + 4)) = ch * gen ^ j := eS hf 4 (by omega)
      rw [Nat.add_zero] at c0
      change σ (.n (oqC0 s)) = ch * gen ^ j at c0
      set c := oqC0 s with hc'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · show σ (.n c) = σ (.n oqChainP) * σ (.n oqX)
        rw [c0, eP 8 (by omega), eP 0 (by omega)]; rfl
      · show LoadHolds rd (σ (.n c)) 0 (σ (.n (c + 1)))
        rw [c0, c1, loadHolds_mul_gen_pow]; exact hv0
      · show σ (.n (c + 2)) = σ (.n (c + 1)) + σ (.n (oqRes s 14 true))
        rw [c2, c1, hres hf]
      · show σ (.n (c + 3)) = σ (.n (c + 2)) * σ (.n oqLamInv)
        rw [c3, c2, eP 9 (by omega)]; rfl
      · show σ (.n (c + 4)) = σ (.n oqChainP) * σ (.n oqX)
        rw [c4, eP 8 (by omega), eP 0 (by omega)]; rfl
      · show LoadHolds rd (σ (.n (c + 4))) 1 (σ (.n (c + 3)))
        rw [c4, c3, loadHolds_mul_gen_pow]; exact hv1
  · exact hG a ha


end
end LeanVM.Guest.B1
