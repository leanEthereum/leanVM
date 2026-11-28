/-
  LeanVM.Compiler.Complete.ExecFire

  The hints at an instruction fire on the track: each finds what the executor needs (`HintAt`),
  from the check's state (its inputs), D/E (the words of witness and computed hints), C (the
  `HeapBuf` reservations) and (a) (heap bits a `log2Ceil` reads).
-/

module

public import LeanVM.Compiler.Complete.ExecOp
public import LeanVM.Compiler.ModedHint

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

/-! ## Hints on a track -/

theorem hintOf_exec (rh : RHint) : LeanVM.Compiler.HintOf (.resolved rh) (execHint rh) := by
  cases rh <;> constructor

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem hintAt_grows {C : LeanVM.Prover.Exec.Ctx} {M : ℕ → E} {U fp : ℕ} {a a' : Track} {h : XHint}
    (hh : HintAt C M U fp a h a') : LeanVM.Compiler.Grows a a' := by
  intro c hc
  cases h <;> simp only [HintAt] at hh
  all_goals first
    | (obtain ⟨-, rfl⟩ := hh; first | exact hc | exact Or.inl hc)
    | (obtain ⟨_, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨_, _, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨_, _, -, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨_, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨_, _, -, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨_, -, -, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, _, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, _, _, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, _, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, _, _, _, -, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, _, _, _, -, -, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, _, _, -, -, -, -, -, rfl⟩ := hh; exact Or.inl hc)
    | (obtain ⟨-, -, -, rfl⟩ := hh; exact Or.inl hc)

/-- The entries a hint pops from stream `s`. -/
def curInc (s : String) : XHint → ℕ
  | .witnessStack name _ _ => if s = name then 1 else 0
  | .witnessHeap name _ _ _ => if s = name then 1 else 0
  | _ => 0

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- A hint keeps the cursors but a witness's, which moves one entry on. -/
theorem hintAt_cur {C : LeanVM.Prover.Exec.Ctx} {M : ℕ → E} {U fp : ℕ} {a a' : Track} {h : XHint}
    (hh : HintAt C M U fp a h a') :
    ∀ s, a'.cur s = a.cur s + curInc s h := by
  intro s
  cases h <;> simp only [HintAt] at hh
  case witnessStack name base len =>
    obtain ⟨_, -, -, -, -, rfl⟩ := hh
    by_cases e : s = name
    · subst e; simp [Track.addRun, Track.add, Track.pop, curInc]
    · simp [Track.addRun, Track.add, Track.pop, e, curInc]
  case witnessHeap name ptr lo len =>
    obtain ⟨_, _, -, -, -, -, -, rfl⟩ := hh
    by_cases e : s = name
    · subst e; simp [Track.addRun, Track.add, Track.pop, curInc]
    · simp [Track.addRun, Track.add, Track.pop, e, curInc]
  all_goals first
    | (obtain ⟨-, rfl⟩ := hh; rfl)
    | (obtain ⟨_, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨_, _, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨_, _, -, -, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨_, -, -, -, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, _, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, _, _, -, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, _, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, _, _, _, -, -, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, _, _, _, -, -, -, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, _, _, -, -, -, -, -, rfl⟩ := hh; rfl)
    | (obtain ⟨-, -, -, rfl⟩ := hh; rfl)

/-! ## Lists -/

theorem bases_get : ∀ (b : ℕ) (ss : List ℕ) (k : ℕ), k < ss.length →
    (bases b ss)[k]? = some (b + (ss.take k).sum)
  | _, [], _, h => absurd h (Nat.not_lt_zero _)
  | b, s :: ss, 0, _ => by simp [bases]
  | b, s :: ss, k + 1, h => by
      simp only [bases, List.getElem?_cons_succ, List.take_succ_cons, List.sum_cons]
      rw [bases_get (b + s) ss k (by simpa using h)]
      simp [Nat.add_assoc]

theorem sum_take_add (l : List ℕ) (m n : ℕ) :
    (l.take (m + n)).sum = (l.take m).sum + ((l.drop m).take n).sum := by
  rw [← List.sum_append, List.take_add]

/-- The `j`-th core hint queued by atoms, and the atoms before it. -/
theorem split_q : ∀ (as : List Atom) (j : ℕ), j < (as.flatMap qOf).length →
    ∃ pre ch post, as = pre ++ .hint ch :: post ∧ pre.flatMap qOf = (as.flatMap qOf).take j ∧
      (as.flatMap qOf)[j]? = some ch ∧ isHeapBufB ch = false
  | [], j, h => by simp at h
  | a :: as, j, h => by
      by_cases ha : qOf a = []
      · have h' : j < (as.flatMap qOf).length := by simpa [ha] using h
        obtain ⟨pre, ch, post, e1, e2, e3, e4⟩ := split_q as j h'
        refine ⟨a :: pre, ch, post, by rw [e1]; rfl, ?_, by simpa [ha] using e3, e4⟩
        simp [ha, e2]
      · obtain ⟨g, hg, hb⟩ : ∃ g, a = .hint g ∧ isHeapBufB g = false := by
          cases a with
          | hint g => refine ⟨g, rfl, ?_⟩; simp only [qOf] at ha; split at ha <;> simp_all
          | _ => simp [qOf] at ha
        subst hg
        have hq : qOf (.hint g) = [g] := by simp [qOf, hb]
        cases j with
        | zero => exact ⟨[], g, as, by simp, by simp, by simp [hq], hb⟩
        | succ j =>
            have h' : j < (as.flatMap qOf).length := by
              simp only [List.flatMap_cons, hq, List.length_append, List.length_singleton] at h; omega
            obtain ⟨pre, ch, post, e1, e2, e3, e4⟩ := split_q as j h'
            refine ⟨.hint g :: pre, ch, post, by rw [e1]; rfl, ?_, by simpa [hq] using e3, e4⟩
            simp [hq, e2]

theorem atom_pops_qOf (rd : Reader) (σ : Val) (a : Atom) :
    Atom.pops rd σ a = (qOf a).flatMap (Hint.pops rd σ) := by
  cases a with
  | hint g => cases hb : isHeapBufB g <;> cases g <;> simp_all [qOf, Atom.pops, Hint.pops, isHeapBufB]
  | _ => rfl

theorem flatMap_pops_qOf (rd : Reader) (σ : Val) (as : List Atom) :
    as.flatMap (Atom.pops rd σ) = (as.flatMap qOf).flatMap (Hint.pops rd σ) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [atom_pops_qOf, ih]

/-! ## `fire` -/

/-- **What `fire` checked.** -/
theorem fire_spec {cx : MCx} {st st2 : MSt} {hs : List LHint} (h : fire cx st hs = some st2) :
    ∃ st1, hs.foldlM (lhintIn cx (st.hq.take (hs.countP isCoreHint))) st = some st1 ∧
      (st.hq.take (hs.countP isCoreHint)).length = hs.countP isCoreHint ∧
      firedOk cx hs (st.hq.take (hs.countP isCoreHint)) = true ∧
      pairBufs cx (firedSt st st1 hs) = some st2 ∧
      (st.res = false ∨ hs.filterMap bufHint? = []) := by
  unfold fire at h
  split at h
  · cases h
  · next hres =>
    dsimp only at h
    split at h
    · next st1 hf =>
      split at h
      · next hok =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        refine ⟨st1, hf, hok.1.1, hok.2, h, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
          List.isEmpty_eq_false_iff, ne_eq, not_and] at hres
        cases hr : st.res
        · exact Or.inl rfl
        · exact Or.inr (by by_contra hne; exact absurd (hres hr) (by simpa using hne))
      · cases h
    · cases h

theorem pairQ_len {locs : VMap Loc} : ∀ {bq : List RHint} {cq : List Core.Hint} {q},
    pairQ locs bq cq = some q → bq.length + q.2.length = cq.length + q.1.length
  | [], _, q, h => by simp [pairQ] at h; subst h; simp
  | _ :: _, [], q, h => by simp [pairQ] at h; subst h; simp
  | rh :: bq, ch :: cq, q, h => by
      simp only [pairQ] at h
      split at h
      · have := pairQ_len h; simp; omega
      · cases h

theorem pairBufs_eq {cx : MCx} {st st' : MSt} (h : pairBufs cx st = some st') :
    st'.S = st.S ∧ st'.H = st.H ∧ st'.ones = st.ones ∧ st'.hq = st.hq ∧ st'.cur = st.cur ∧
      st.bq.length + st'.cq.length = st.cq.length + st'.bq.length := by
  unfold pairBufs at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl, rfl, rfl, rfl, pairQ_len hq⟩

/-- Two check states with the same queues and atom. -/
def SameQ (st st' : MSt) : Prop := st'.hq = st.hq ∧ st'.cur = st.cur ∧ st'.bq = st.bq ∧ st'.cq = st.cq

theorem SameQ.trans {st st' st'' : MSt} (h : SameQ st st') (h' : SameQ st' st'') : SameQ st st'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

theorem sameQ_refl (st : MSt) : SameQ st st := ⟨rfl, rfl, rfl, rfl⟩

theorem sameQ_add (st : MSt) (c : ℕ) : SameQ st (st.add c) := ⟨rfl, rfl, rfl, rfl⟩

theorem sameQ_res (st : MSt) (b : Bool) (c : ℕ) : SameQ st ({ st with res := b }.add c) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem sameQ_foldAdd (b : ℕ) : ∀ (l : List ℕ) (st : MSt), SameQ st (l.foldl (fun st k => st.add (b + k)) st)
  | [], st => sameQ_refl st
  | k :: l, st => (sameQ_add st (b + k)).trans (sameQ_foldAdd b l _)

theorem sameQ_foldAddH (o lo : ℕ) :
    ∀ (l : List ℕ) (st : MSt), SameQ st (l.foldl (fun st k => st.addH o (lo + k)) st)
  | [], st => sameQ_refl st
  | k :: l, st => (show SameQ st (st.addH o (lo + k)) from ⟨rfl, rfl, rfl, rfl⟩).trans
      (sameQ_foldAddH o lo l _)

theorem sameQ_addRun (st : MSt) (b len : ℕ) : SameQ st (st.addRun b len) := sameQ_foldAdd b _ st

theorem sameQ_addHRun (st : MSt) (o lo len : ℕ) : SameQ st (st.addHRun o lo len) :=
  sameQ_foldAddH o lo _ st

theorem sameQ_destIn {st st' : MSt} {d : BitsDest} {pos len : ℕ} (h : destIn st d pos len = some st') :
    SameQ st st' := by
  cases d with
  | stack base => cases h; exact sameQ_addRun _ _ _
  | heap ptr =>
      simp only [destIn] at h
      split at h
      · cases h; exact sameQ_addHRun _ _ _ _
      · cases h

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem lhintIn_keeps {cx : MCx} {fired : List Core.Hint} {st st' : MSt} {lh : LHint}
    (h : lhintIn cx fired st lh = some st') : SameQ st st' := by
  cases lh with
  | nextFrameAddress => cases h; exact sameQ_refl _
  | allocLoopFrames ptr f count tail =>
      cases count <;> simp only [lhintIn] at h
      · cases h; exact sameQ_res _ _ _
      · obtain ⟨-, rfl⟩ := need_some h; exact sameQ_res _ _ _
  | allocFrame => cases h; exact sameQ_res _ _ _
  | allocFrameSel => obtain ⟨-, rfl⟩ := need_some h; exact sameQ_res _ _ _
  | resolved rh =>
      simp only [lhintIn] at h
      cases rh <;> simp only [rhintIn] at h
      all_goals first
        | (cases h; first | exact sameQ_refl _ | exact sameQ_add _ _ | exact sameQ_addRun _ _ _)
        | (obtain ⟨-, rfl⟩ := need_some h
           first | exact sameQ_add _ _ | exact sameQ_addRun _ _ _ | exact sameQ_addHRun _ _ _ _)
        | (split at h
           · exact sameQ_destIn h
           · cases h)

theorem foldl_keeps {cx : MCx} {fired : List Core.Hint} :
    ∀ (hs : List LHint) {st st' : MSt}, hs.foldlM (lhintIn cx fired) st = some st' → SameQ st st'
  | [], st, st', h => by cases h; exact sameQ_refl _
  | lh :: hs, st, st', h => by
      rw [List.foldlM_cons] at h
      cases e : lhintIn cx fired st lh with
      | none => rw [e] at h; cases h
      | some st1 => rw [e] at h; exact (lhintIn_keeps e).trans (foldl_keeps hs h)

/-! ## One core hint -/

namespace IW

variable {X : IW}

theorem Ok.rd_M (hX : X.Ok) : ∀ i < X.U, X.rd (addressOfIndex i) = some (X.M i) := by
  intro i hi
  have h28 := hX.log28
  refine (MemoryImage.read_eq_some_iff (by omega) X.L).mpr ⟨⟨i, hi⟩, rfl, ?_⟩
  simp [refMem, hi]

theorem Ok.cellAt_eq' (hX : X.Ok) {p : V} {off n o2 : ℕ} (hp : p ∈ X.reads)
    (hl : (X.pf.locs[p]? = some (.cell n) ∧ o2 = off) ∨
      ∃ ex, X.pf.locs[p]? = some (.shifted n ex) ∧ o2 = ex + off) :
    Memory.cellAt X.σ p off = (X.M (X.fp + n)).limb 0 * addressOfIndex o2 := by
  unfold Memory.cellAt
  rcases hl with ⟨hc, rfl⟩ | ⟨ex, hc, rfl⟩
  · have hcp : cellP X.pf.locs p = some n := by simp [cellP, hc]
    rw [(hX.cell p hp n hcp).2]
  · obtain ⟨-, hσ, b', hb', -⟩ := hX.shifted p hp n ex hc
    rw [hσ, LeanVM.Compiler.limb_mul_ofK (by rw [hb']; exact isInK_ofK _), mul_assoc, addressOfIndex,
      addressOfIndex, addressOfIndex, ← pow_add]

theorem hint_uses_reads (hX : X.Ok) {ch : Core.Hint} (he : Ev.atom (.hint ch) ∈ X.es) {v : V}
    (hv : v ∈ hintUses ch) : v ∈ X.reads :=
  hX.mem_reads_uses he (by simpa [Ev.uses, atomUses] using hv)

/-- The step of an atom event of the path, in the run's steps. -/
theorem Ok.step_mem (hX : X.Ok) {evs : List Ev} {e : Ev} (he : e.call? = none) (hp : evs ++ [e] <+: X.es) :
    (⟨X.id, X.σ, X.tf.core.params, evs, e⟩ : Step) ∈ X.T.steps X.W.core [] := by
  obtain ⟨post, hpost⟩ := hX.place
  obtain ⟨rest, hrest⟩ := hp
  rw [hpost, ← hrest]
  apply List.mem_append_left
  apply List.mem_append_right
  rw [stepsOf, List.append_assoc, weave_append]
  apply List.mem_append_right
  simp [weave, he]

/-- The pops up to an atom event and its own. -/
theorem Ok.pops_split (hX : X.Ok) {evs : List Ev} {a : Atom} (hp : evs ++ [Ev.atom a] <+: X.es) :
    ∃ post, X.T.pops X.W.core X.rd = X.pops ++ X.popsOf evs ++ Atom.pops X.rd X.σ a ++ post := by
  obtain ⟨post, hpost⟩ := hX.pplace
  obtain ⟨rest, hrest⟩ := hp
  refine ⟨splice X.rd X.σ rest (X.kps.drop (calls (evs ++ [Ev.atom a])).length) ++ post, ?_⟩
  rw [hpost, ← hrest, popsOf, splice_append, splice_append]
  simp [splice, popsOf, List.append_assoc]

theorem pops_inc {locs : VMap Loc} {ch : Core.Hint} {rh : RHint} (hf : hintForB locs ch rh = true)
    (rd : Reader) (σ : Val) (s : String) :
    curInc s (execHint rh) = ((Hint.pops rd σ ch).filter (·.1 == s)).length := by
  cases ch with
  | witness s' d =>
      cases d <;> cases rh <;> simp only [hintForB, Bool.and_eq_true, beq_iff_eq,
        Bool.false_eq_true, decide_eq_true_eq] at hf
      all_goals
        obtain ⟨⟨⟨rfl, -⟩, -⟩, -⟩ := hf
        by_cases e : s = s'
        · subst e; simp [execHint, Hint.pops, curInc]
        · simp [execHint, Hint.pops, e, Ne.symm e, curInc]
  | _ => cases rh <;> simp_all [hintForB, execHint, Hint.pops, curInc]

theorem heapDest_uses {h : Core.Hint} {p : V} {off len : ℕ}
    (hd : Memory.Hint.heapDest h = some (p, off, len)) : p ∈ hintUses h := by
  cases h with
  | witness s d => cases d <;> simp_all [Memory.Hint.heapDest, hintUses, destUses]
  | bits v st n d => cases d <;> simp_all [Memory.Hint.heapDest, hintUses, destUses]
  | bitsExp v n d => cases d <;> simp_all [Memory.Hint.heapDest, hintUses, destUses]
  | digitsExp v n nd db st sc d => cases d <;> simp_all [Memory.Hint.heapDest, hintUses, destUses]
  | windowsExp v st w c d => cases d <;> simp_all [Memory.Hint.heapDest, hintUses, destUses]
  | _ => simp [Memory.Hint.heapDest] at hd

set_option linter.unusedSimpArgs false in
/-- **A core hint fires on the track**: placed as `rh`, its inputs written (the check's state, or
(a) through `hbits` for heap bits), its words by D/E; the track after it holds the check's state
after it, its values' cells and heap run written, its cursor past its entries. -/
theorem Ok.core_step (hX : X.Ok) {evs : List Ev} {ch : Core.Hint} {rh : RHint}
    {fired : List Core.Hint} {stj stj' : MSt} {aj : Track}
    (hpfx : evs ++ [Ev.atom (.hint ch)] <+: X.es) (hbuf : isHeapBufB ch = false)
    (hf : hintForB X.pf.locs ch rh = true)
    (hr : lhintIn X.cx fired stj (.resolved rh) = some stj') (hm : MInv X.M X.fp stj aj)
    (hcur : ∀ s, aj.cur s = ((X.pops ++ X.popsOf evs).filter (·.1 == s)).length)
    (hbits : ∀ ptr nbits, bitsFired X.cx fired ptr nbits = true → ∀ b,
      X.M (X.fp + ptr) = ofK (g ^ b) → b < maxCells → ∀ j < nbits, aj.W (b + j)) :
    ∃ a', HintAt X.C X.M X.U X.fp aj (execHint rh) a' ∧ MInv X.M X.fp stj' a' ∧
      LeanVM.Compiler.Grows aj a' ∧ a'.next = aj.next ∧
      (∀ s, a'.cur s = ((X.pops ++ X.popsOf evs ++ Hint.pops X.rd X.σ ch).filter (·.1 == s)).length) ∧
      (∀ v ∈ hintUses ch, ∀ c : ℕ, vcell X.pf.locs v = some c → a'.W (X.fp + c)) ∧
      (∀ p off len, Memory.Hint.heapDest ch = some (p, off, len) → ∀ k < len, ∀ b,
        Memory.cellAt X.σ p (off + k) = addressOfIndex b → b < X.U → a'.W b) := by
  have he : Ev.atom (.hint ch) ∈ X.es := hpfx.subset (by simp)
  have hU := hX.U28
  have hfr := hX.frameU
  obtain ⟨post, hpops⟩ := hX.pops_split hpfx
  have hv : WordVal X.C X.M X.U X.fp aj.cur (execHint rh) := by
    refine hX.words X.C X.streams X.M X.U X.fp aj.cur X.rd X.σ X.pf.locs ch rh
      (X.pops ++ X.popsOf evs) post hU hX.cstreams hf hbuf hX.rd_M ?_ ?_ ?_ ?_ ?_ hcur
    · intro v hv n hn
      have := hX.cell v (hint_uses_reads hX he hv) n (by simp [cellP, hn])
      exact ⟨lt_of_lt_of_le (Nat.add_lt_add_left this.1 _) hfr, this.2⟩
    · intro v hv n e hn
      obtain ⟨h1, h2, h3⟩ := hX.shifted v (hint_uses_reads hX he hv) n e hn
      exact ⟨lt_of_lt_of_le (Nat.add_lt_add_left h1 _) hfr, h2, h3⟩
    · intro p off len hh
      exact hX.heapRuns _ (hX.step_mem rfl hpfx) ch rfl p off len hh
    · have := hX.exactI _ he
      simpa [Ev.Exact, Atom.Exact] using this
    · have := hX.streamsOf
      rw [hpops] at this
      simpa [Atom.pops, List.append_assoc] using this
  have hrd := LeanVM.Compiler.lhintIn_reads hr (hintOf_exec rh) hm
  have hin : HintIn X.M X.fp aj (execHint rh) := by
    cases rh with
    | log2Ceil bits dst nbits floor =>
        simp only [execHint] at hrd hv ⊢
        cases bits with
        | stack base =>
            simp only [destOf, HintReads] at hrd
            refine ⟨trivial, fun b hb j hj => ?_⟩
            simp only [destOf, DestV] at hb
            subst hb
            simpa [Nat.add_assoc] using hrd j hj
        | heap ptr =>
            simp only [destOf, HintReads] at hrd
            refine ⟨hrd.1, fun b hb j hj => ?_⟩
            simp only [DestV, PtrV] at hb
            rcases hrd.2 with hs | hfd
            · obtain ⟨b0, hb0, hlt, -⟩ := hv
              simp only [destOf, DestV, PtrV] at hb0
              have h63 : maxCells ≤ 2 ^ 63 := by unfold maxCells; norm_num
              have e : b0 = b := (gpow_inj (lt_of_lt_of_le hb.2 h63) (lt_of_lt_of_le hb0.2 h63)
                (ofK_injective (hb.1.symm.trans hb0.1))).symm
              subst e
              exact hs j hj (b0 + j) (by rw [hb.1]; simp [pow_add])
                (lt_of_lt_of_le (Nat.add_lt_add_left hj _) hlt)
            · exact hbits ptr nbits hfd b hb.1 hb.2 j hj
    | bitDecompose v d n => cases d <;> simp_all [execHint, destOf, HintReads, HintIn, DestIn]
    | bitDecomposeExp v d n => cases d <;> simp_all [execHint, destOf, HintReads, HintIn, DestIn]
    | digitDecomposeExp v d nb nd db st0 sc =>
        cases d <;> simp_all [execHint, destOf, HintReads, HintIn, DestIn]
    | windowsExp v d sk st0 w cnt => cases d <;> simp_all [execHint, destOf, HintReads, HintIn, DestIn]
    | _ => simp_all [execHint, HintReads, HintIn]
  obtain ⟨a', hat, hnx⟩ := hintAt_of_word hin hv
  have hm' := LeanVM.Compiler.lhintIn_sound hr (hintOf_exec rh) hm hat
  refine ⟨a', hat, hm', hintAt_grows hat, hnx, ?_, ?_, ?_⟩
  · intro s
    rw [hintAt_cur hat s, hcur s, pops_inc hf X.rd X.σ s]
    simp only [List.filter_append, List.length_append]
  · intro v hv c hc
    exact hm'.S c (hint_names (cx := X.cx) hf hr v hv c hc)
  · intro p off len hd k hk b hb hbU
    obtain ⟨x, hx, hh⟩ := hint_heap (cx := X.cx) hf hr hd
    have hp : p ∈ X.reads := hint_uses_reads hX he (heapDest_uses hd)
    have e := hX.cellAt_eq' (off := off + k) (n := x.1) (o2 := x.2 + k) hp (by
      rcases slotOf_cases hx with ⟨h1, h2⟩ | ⟨ex, h1, h2⟩
      · exact Or.inl ⟨h1, by omega⟩
      · exact Or.inr ⟨ex, h1, by omega⟩)
    exact hm'.H x.1 (x.2 + k) (hh k hk) b (by rw [← e, hb]) (lt_of_lt_of_le hbU hU)

end IW

end
end LeanVM.Compiler.Complete
