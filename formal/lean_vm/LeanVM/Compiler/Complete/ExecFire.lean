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

theorem pairQ_len {locs : VMap Loc} {sets : NMap (ℕ × ℕ)} : ∀ {bq : List RHint} {cq : List Core.Hint} {q},
    pairQ locs sets bq cq = some q → bq.length + q.2.length = cq.length + q.1.length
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

theorem pairBufs_sets {cx : MCx} {st st' : MSt} (h : pairBufs cx st = some st') : st'.sets = st.sets := by
  unfold pairBufs at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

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
    (hbits : ∀ ptr nbits, bitsFired X.cx fired ptr nbits = true → stj.cq.length ≤ stj.bq.length →
      ∀ b, X.M (X.fp + ptr) = ofK (g ^ b) → b < maxCells → ∀ j < nbits, aj.W (b + j)) :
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
            have hb2 : bitsOk X.cx stj fired ptr nbits = true := by
              simp only [lhintIn, rhintIn] at hr
              obtain ⟨hb3, -⟩ := need_some hr
              simp only [Bool.and_eq_true] at hb3
              exact hb3.2
            rcases bitsOk_fired hb2 with hs | ⟨hcq, hfd⟩
            · obtain ⟨b0, hb0, hlt, -⟩ := hv
              simp only [destOf, DestV, PtrV] at hb0
              have h63 : maxCells ≤ 2 ^ 63 := by unfold maxCells; norm_num
              have e : b0 = b := (gpow_inj (lt_of_lt_of_le hb.2 h63) (lt_of_lt_of_le hb0.2 h63)
                (ofK_injective (hb.1.symm.trans hb0.1))).symm
              subst e
              exact hm.H ptr j (hs j hj) (b0 + j) (by rw [hb.1]; simp [pow_add])
                (lt_of_lt_of_le (Nat.add_lt_add_left hj _) hlt)
            · exact hbits ptr nbits hfd hcq b hb.1 hb.2 j hj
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

/-! ## The hints at an instruction -/

namespace IW

variable {X : IW}

/-- **What the walk knows while the hints at an instruction fire**, from the track `a` before
them: `jc` core hints of the queue `qs` and `jb` `HeapBuf` hints fired. -/
structure FQ (X : IW) (a : Track) (qs : List Core.Hint) (en : List Ev) (nb nxt jc jb : ℕ) (st : MSt)
    (aj : Track) : Prop where
  minv : MInv X.M X.fp st aj
  grows : LeanVM.Compiler.Grows a aj
  next : aj.next = nxt + ((X.bufs.drop nb).take jb).sum
  cur : ∀ s, aj.cur s =
    ((X.pops ++ X.popsOf en ++ (qs.take jc).flatMap (Hint.pops X.rd X.σ)).filter (·.1 == s)).length
  names : ∀ i < jc, ∀ ch, qs[i]? = some ch → ∀ v ∈ hintUses ch, ∀ c : ℕ,
    vcell X.pf.locs v = some c → aj.W (X.fp + c)
  heap : ∀ i < jc, ∀ ch, qs[i]? = some ch → ∀ p off len, Memory.Hint.heapDest ch = some (p, off, len) →
    ∀ k < len, ∀ b, Memory.cellAt X.σ p (off + k) = addressOfIndex b → b < X.U → aj.W b
  bufn : ∀ k < jb, ∀ h, (bufHints X.es)[nb + k]? = some h → ∀ c : ℕ,
    vcell X.pf.locs (bufDst h) = some c → aj.W (X.fp + c)

theorem FQ.mono {a : Track} {qs : List Core.Hint} {en : List Ev} {nb nxt jc jb : ℕ} {st st' : MSt}
    {aj aj' : Track} (h : X.FQ a qs en nb nxt jc jb st aj) (hg : LeanVM.Compiler.Grows aj aj')
    (hm : MInv X.M X.fp st' aj') (hn : aj'.next = aj.next) (hc : ∀ s, aj'.cur s = aj.cur s) :
    X.FQ a qs en nb nxt jc jb st' aj' :=
  ⟨hm, fun c hc' => hg _ (h.grows c hc'), hn.trans h.next, fun s => (hc s).trans (h.cur s),
    fun i hi ch hch v hv c hvc => hg _ (h.names i hi ch hch v hv c hvc),
    fun i hi ch hch p off len hd k hk b hb hbU => hg _ (h.heap i hi ch hch p off len hd k hk b hb hbU),
    fun k hk hh hb c hvc => hg _ (h.bufn k hk hh hb c hvc)⟩

theorem hintsAt_eq (X : IW) {pos : ℕ} (hpos : pos < X.l.code.size) :
    hintsAt X.cx pos = X.l.code[pos].hints := by
  simp [hintsAt, cx, hpos]

/-- The core hint a core placed hint fires with (`firedOk`). -/
theorem firedOk_at {cx : MCx} {hs1 hs2 : List LHint} {rh : RHint} {fired : List Core.Hint}
    (hok : firedOk cx (hs1 ++ .resolved rh :: hs2) fired = true)
    (hc : isCoreHint (.resolved rh) = true) {ch : Core.Hint}
    (hch : fired[hs1.countP isCoreHint]? = some ch) : hintForB cx.locs ch rh = true := by
  unfold firedOk at hok
  rw [List.all_eq_true] at hok
  have hl : ((hs1 ++ .resolved rh :: hs2).filter isCoreHint)[hs1.countP isCoreHint]? =
      some (.resolved rh) := by
    have e : hs1.countP isCoreHint = (hs1.filter isCoreHint).length := List.countP_eq_length_filter
    rw [List.filter_append, e, List.getElem?_append_right (le_refl _), Nat.sub_self]
    simp [hc]
  have hm : (LHint.resolved rh, ch) ∈ ((hs1 ++ .resolved rh :: hs2).filter isCoreHint).zip fired := by
    rw [List.mem_iff_getElem?]
    exact ⟨hs1.countP isCoreHint, List.getElem?_zip_eq_some.mpr ⟨hl, hch⟩⟩
  simpa using hok _ hm

theorem bufHints_mem {es : List Ev} {k : ℕ} {h : Core.Hint} (hk : (bufHints es)[k]? = some h) :
    Ev.atom (.hint h) ∈ es := by
  have hm := List.mem_of_getElem? hk
  unfold bufHints at hm
  obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hm
  split at hfe
  · next g =>
      split at hfe
      · cases hfe; exact he
      · cases hfe
  · cases hfe

theorem bufsOf_cons_buf {lh : LHint} {rh : RHint} (h : bufHint? lh = some rh) (hs : List LHint) :
    IW.bufsOf (lh :: hs) = rh :: IW.bufsOf hs := by
  simp [IW.bufsOf, h]

theorem bufsOf_cons_nobuf {lh : LHint} (h : bufHint? lh = none) (hs : List LHint) :
    IW.bufsOf (lh :: hs) = IW.bufsOf hs := by
  simp [IW.bufsOf, h]

theorem sum_take_succ' (l : List ℕ) (n : ℕ) (hn : n < l.length) :
    (l.take (n + 1)).sum = (l.take n).sum + l[n] := by
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hn]
  simp

end IW

/-! ## The fold over the hints -/

namespace IW

variable {X : IW}

section Fold

variable (hX : X.Ok) {a : Track} {qs : List Core.Hint} {en : List Ev} {as : List Atom} {nb nxt pos : ℕ}
  {H : List LHint} {cq0 : List Core.Hint} {bq0 : List RHint}
  (hpos : pos < X.l.code.size) (hH : ∀ h ∈ H, h ∈ hintsAt X.cx pos)
  (hqs : qs = as.flatMap qOf) (hpfx : en ++ as.map Ev.atom <+: X.es)
  (hok : firedOk X.cx H qs = true)
  (hk : H.countP isCoreHint = qs.length)
  (hpair : ∀ k rh, (IW.bufsOf H)[k]? = some rh →
    ∃ ch, (bufHints X.es)[nb + k]? = some ch ∧ bufForB X.pf.locs (powAt X.M X.fp) ch rh = true)
  (hnx : IW.bufsOf H ≠ [] → nxt = X.I.cur + (X.bufs.take nb).sum)
  (hbits : ∀ ptr nbits, bitsFired X.cx qs ptr nbits = true → cq0.length ≤ bq0.length → ∀ b,
    X.M (X.fp + ptr) = ofK (g ^ b) → b < maxCells → ∀ j < nbits, a.W (b + j))
  (hop : H.all opHint = true) (hca : X.CAOk H)
include hX hpos hH hqs hpfx hok hk hpair hnx hbits hop hca

set_option linter.unusedSectionVars false in
/-- One core hint of the fold. -/
theorem fold_core {hs1 hs2 : List LHint} {rh : RHint} {stj stm : MSt} {aj : Track}
    (he : hs1 ++ .resolved rh :: hs2 = H) (hc : isCoreHint (.resolved rh) = true)
    (e : lhintIn X.cx qs stj (.resolved rh) = some stm) (hsq : stj.cq = cq0 ∧ stj.bq = bq0)
    (hq : X.FQ a qs en nb nxt (hs1.countP isCoreHint) (IW.bufsOf hs1).length stj aj) :
    ∃ am, HintAt X.C X.M X.U X.fp aj (execHint rh) am ∧
      X.FQ a qs en nb nxt (hs1.countP isCoreHint + 1) (IW.bufsOf hs1).length stm am := by
  set jc := hs1.countP isCoreHint
  have hlt : jc < qs.length := by
    rw [← hk, ← he, List.countP_append, List.countP_cons]; simp only [hc, ↓reduceIte, jc]; omega
  obtain ⟨pre, ch, post, ha, hpre, hch, hbuf⟩ := split_q as jc (hqs ▸ hlt)
  rw [← hqs] at hpre hch
  have hf : hintForB X.pf.locs ch rh = true := firedOk_at (cx := X.cx) (he ▸ hok) hc hch
  have hp' : (en ++ pre.map Ev.atom) ++ [Ev.atom (.hint ch)] <+: X.es := by
    refine List.IsPrefix.trans ?_ hpfx
    rw [ha]; exact ⟨post.map Ev.atom, by simp⟩
  have hpops : X.popsOf (en ++ pre.map Ev.atom) = X.popsOf en ++ (qs.take jc).flatMap (Hint.pops X.rd X.σ) := by
    rw [popsOf_atoms, flatMap_pops_qOf, hpre]
  obtain ⟨am, hat, hm, hg, hnx', hcur, hnames, hheap⟩ := hX.core_step hp' hbuf hf e hq.minv
    (fun s => by rw [hq.cur s, hpops, List.append_assoc])
    (fun ptr nbits hfd hcq b hb hbl j hj =>
      hq.grows _ (hbits ptr nbits hfd (by rw [← hsq.1, ← hsq.2]; exact hcq) b hb hbl j hj))
  refine ⟨am, hat, ⟨hm, fun c h => hg _ (hq.grows c h), hnx'.trans hq.next, ?_, ?_, ?_,
    fun k hk' h hh c hvc => hg _ (hq.bufn k hk' h hh c hvc)⟩⟩
  · intro s
    rw [hcur s, hpops, List.take_add_one, hch]
    simp [List.flatMap_append, List.append_assoc]
  · intro i hi ch' hch' v hv c hvc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hg _ (hq.names i hi ch' hch' v hv c hvc)
    · rw [hch] at hch'; cases hch'; exact hnames v hv c hvc
  · intro i hi ch' hch' p off len hd k hk' b hb hbU
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hg _ (hq.heap i hi ch' hch' p off len hd k hk' b hb hbU)
    · rw [hch] at hch'; cases hch'; exact hheap p off len hd k hk' b hb hbU

set_option linter.unusedSectionVars false in
/-- One `HeapBuf` hint of the fold: C's reservation at the bump pointer. -/
theorem fold_buf {hs1 hs2 : List LHint} {rh : RHint} {stj stm : MSt} {aj : Track}
    (he : hs1 ++ .resolved rh :: hs2 = H) (hb : bufHint? (.resolved rh) = some rh)
    (e : lhintIn X.cx qs stj (.resolved rh) = some stm)
    (hq : X.FQ a qs en nb nxt (hs1.countP isCoreHint) (IW.bufsOf hs1).length stj aj) :
    ∃ am, HintAt X.C X.M X.U X.fp aj (execHint rh) am ∧
      X.FQ a qs en nb nxt (hs1.countP isCoreHint) ((IW.bufsOf hs1).length + 1) stm am := by
  set jb := (IW.bufsOf hs1).length
  have hbs : IW.bufsOf H = IW.bufsOf hs1 ++ rh :: IW.bufsOf hs2 := by
    rw [← he]; simp [IW.bufsOf, List.filterMap_append, hb]
  obtain ⟨ch, hch, hf⟩ := hpair jb rh (by rw [hbs]; simp [jb])
  have hes := bufHints_mem hch
  have hlt : nb + jb < X.bufs.length := by
    rw [← hX.nbufs]; exact (List.getElem?_eq_some_iff.mp hch).1
  obtain ⟨sz, hsz⟩ : ∃ sz, X.bufs[nb + jb]? = some sz := ⟨_, List.getElem?_eq_getElem hlt⟩
  have hnext : aj.next = X.I.cur + (X.bufs.take (nb + jb)).sum := by
    rw [hq.next, hnx (by rw [hbs]; simp), sum_take_add, Nat.add_assoc]
  have hres := hX.bufRes (nb + jb) ch rh _ sz hch hf
    (fun v hv c hc => (hX.cell v (hint_uses_reads hX hes hv) c hc).2)
    (fun d s hds => hX.dyn _ ch sz hch hsz d s hds) (bases_get _ _ _ hlt) hsz
  rw [← hnext] at hres
  have hin : HintIn X.M X.fp aj (execHint rh) := by
    have hrd := LeanVM.Compiler.lhintIn_reads e (hintOf_exec rh) hq.minv
    cases rh <;> simp_all [bufHint?, execHint, HintReads, HintIn]
  obtain ⟨am, hat, hn', hc'⟩ := hintAt_of_res (C := X.C) hin hres
  have hm := LeanVM.Compiler.lhintIn_sound e (hintOf_exec rh) hq.minv hat
  have hg := hintAt_grows hat
  refine ⟨am, hat, ⟨hm, fun c h => hg _ (hq.grows c h), ?_, fun s => by rw [hc', hq.cur s],
    fun i hi ch' hch' v hv c hvc => hg _ (hq.names i hi ch' hch' v hv c hvc),
    fun i hi ch' hch' p off len hd k hk' b hb' hbU => hg _ (hq.heap i hi ch' hch' p off len hd k hk' b hb' hbU),
    ?_⟩⟩
  · have h2 : (X.bufs.drop nb)[jb]'(by simp; omega) = sz := by
      simp only [List.getElem_drop]
      exact (List.getElem?_eq_some_iff.mp hsz).2
    rw [hn', hq.next, sum_take_succ' _ _ (by simp; omega), h2, Nat.add_assoc]
  · intro k hk' h hh c hvc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
    · exact hg _ (hq.bufn k hk' h hh c hvc)
    · rw [hch] at hh; cases hh
      exact hm.S c (bufDst_written (cx := X.cx) hf hb e hvc)

set_option linter.unusedSectionVars false in
/-- **The hints at an instruction fire in order** on the track. -/
theorem fold_tracked :
    ∀ (hs2 hs1 : List LHint) (stj stj' : MSt) (aj : Track),
      hs1 ++ hs2 = H → hs2.foldlM (lhintIn X.cx qs) stj = some stj' →
      stj.cq = cq0 ∧ stj.bq = bq0 →
      X.FQ a qs en nb nxt (hs1.countP isCoreHint) (IW.bufsOf hs1).length stj aj →
      ∃ a', LeanVM.Prover.Exec.HintsAt X.C X.M X.U X.fp aj (hs2.map X.xh) a' ∧
        X.FQ a qs en nb nxt (H.countP isCoreHint)
          (IW.bufsOf H).length stj' a'
  | [], hs1, stj, stj', aj, he, hf, _, hq => by
      simp only [List.append_nil] at he
      subst he
      cases hf
      exact ⟨aj, rfl, hq⟩
  | lh :: hs2, hs1, stj, stj', aj, he, hf, hsq, hq => by
      rw [List.foldlM_cons] at hf
      cases e : lhintIn X.cx qs stj lh with
      | none => rw [e] at hf; cases hf
      | some stm =>
        rw [e] at hf
        have hmem : lh ∈ H := by rw [← he]; simp
        obtain ⟨am, hat, hF⟩ : ∃ am, HintAt X.C X.M X.U X.fp aj (X.xh lh) am ∧
            X.FQ a qs en nb nxt ((hs1 ++ [lh]).countP isCoreHint) (IW.bufsOf (hs1 ++ [lh])).length
              stm am := by
          have hcnt : ∀ (jc jb : ℕ) (st : MSt) (am : Track),
              X.FQ a qs en nb nxt jc jb st am →
              jc = (hs1 ++ [lh]).countP isCoreHint → jb = (IW.bufsOf (hs1 ++ [lh])).length →
              X.FQ a qs en nb nxt ((hs1 ++ [lh]).countP isCoreHint)
                (IW.bufsOf (hs1 ++ [lh])).length st am := by
            intro jc jb st am h e1 e2; subst e1 e2; exact h
          cases lh with
          | nextFrameAddress =>
              cases e
              exact ⟨aj, ⟨hX.nextFrame, rfl⟩, hcnt _ _ _ _ hq (by simp [isCoreHint])
                (by simp [IW.bufsOf, bufHint?])⟩
          | allocLoopFrames => exact absurd (List.all_eq_true.mp hop _ hmem) (by simp [opHint])
          | allocFrame => exact absurd (List.all_eq_true.mp hop _ hmem) (by simp [opHint])
          | allocFrameSel => exact absurd (List.all_eq_true.mp hop _ hmem) (by simp [opHint])
          | resolved rh =>
              have he' : hs1 ++ .resolved rh :: hs2 = H := he
              cases rh with
              | cellAddress q c =>
                  obtain ⟨h1, h2, h3⟩ := hca q c hmem
                  have hat : HintAt X.C X.M X.U X.fp aj (execHint (.cellAddress q c))
                      (aj.add (· = X.fp + q)) := ⟨h1, lt_of_lt_of_le h2 hX.U28, h2, h3, rfl⟩
                  have hm := LeanVM.Compiler.lhintIn_sound e (hintOf_exec _) hq.minv hat
                  exact ⟨_, hat, hcnt _ _ _ _ (hq.mono (LeanVM.Compiler.grows_add _ _) hm rfl
                    (fun _ => rfl)) (by simp [isCoreHint]) (by simp [IW.bufsOf, bufHint?])⟩
              | alloc p sz =>
                  obtain ⟨am, hat, hF⟩ :=
                    fold_buf hX hpos hH hqs hpfx hok hk hpair hnx hbits hop hca he' rfl e hq
                  exact ⟨am, hat, hcnt _ _ _ _ hF (by simp [isCoreHint])
                    (by simp [IW.bufsOf, bufHint?, List.filterMap_append])⟩
              | allocDyn p sz =>
                  obtain ⟨am, hat, hF⟩ :=
                    fold_buf hX hpos hH hqs hpfx hok hk hpair hnx hbits hop hca he' rfl e hq
                  exact ⟨am, hat, hcnt _ _ _ _ hF (by simp [isCoreHint])
                    (by simp [IW.bufsOf, bufHint?, List.filterMap_append])⟩
              | _ =>
                  obtain ⟨am, hat, hF⟩ :=
                    fold_core hX hpos hH hqs hpfx hok hk hpair hnx hbits hop hca he' rfl e hsq hq
                  exact ⟨am, hat, hcnt _ _ _ _ hF (by simp [isCoreHint])
                    (by simp [IW.bufsOf, bufHint?, List.filterMap_append])⟩
        have hk' := lhintIn_keeps e
        obtain ⟨a', hats, hF'⟩ := fold_tracked hs2
          (hs1 ++ [lh]) stm stj' am (by simpa using he) hf
          ⟨hk'.2.2.2.trans hsq.1, hk'.2.2.1.trans hsq.2⟩ hF
        exact ⟨a', ⟨am, hat, hats⟩, hF'⟩

end Fold

end IW

end
end LeanVM.Compiler.Complete

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

namespace IW

variable {X : IW}

theorem doneEv_cur {l : List Ev} {st st' : MSt} (h : st'.cur = st.cur) : doneEv l st' = doneEv l st := by
  unfold doneEv; rw [h]

theorem mem_dropLast_append {α : Type} {x : α} {l r : List α} {y : α} (h : x ∈ l) :
    x ∈ (l ++ y :: r).dropLast := by
  rw [List.dropLast_append_of_ne_nil (by simp)]
  exact List.mem_append_left _ h

/-- The step of an atom event of the path, at its index in the run's steps. -/
theorem Ok.step_at (hX : X.Ok) {evs : List Ev} {e : Ev} (he : e.call? = none) (hp : evs ++ [e] <+: X.es) :
    ∃ i, (X.T.steps X.W.core [])[i]? = some ⟨X.id, X.σ, X.tf.core.params, evs, e⟩ ∧
      (X.T.steps X.W.core []).take i = X.pre ++ X.stepsOf evs := by
  obtain ⟨post, hpost⟩ := hX.place
  obtain ⟨rest, hrest⟩ := hp
  have hs : X.stepsOf X.es = X.stepsOf evs ++ (⟨X.id, X.σ, X.tf.core.params, evs, e⟩ : Step) ::
      weave X.id X.σ X.tf.core.params rest (evs ++ [e]) (X.kss.drop (calls evs).length) := by
    rw [← hrest, stepsOf, stepsOf, List.append_assoc, weave_append]
    simp [weave, he]
  have hT : X.T.steps X.W.core [] = (X.pre ++ X.stepsOf evs) ++
      ((⟨X.id, X.σ, X.tf.core.params, evs, e⟩ : Step) ::
        (weave X.id X.σ X.tf.core.params rest (evs ++ [e]) (X.kss.drop (calls evs).length) ++ post)) := by
    rw [hpost, hs]; simp [List.append_assoc]
  refine ⟨(X.pre ++ X.stepsOf evs).length, ?_, ?_⟩
  · rw [hT, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  · rw [hT, List.take_left']; rfl

/-- **The heap bits of the first core hint firing are on the track**, by (a): the steps before it
are all done. -/
theorem Ok.fire_bits (hX : X.Ok) {en : List Ev} {nb nxt : ℕ} {st st1 : MSt} {a : Track}
    (hI : X.WInv en nb nxt st a) {as : List Atom} {fl : Bool} (hp : Pass X.cx st st1 as fl)
    (hpfx : en ++ as.map Ev.atom <+: X.es) :
    ∀ ptr nbits, bitsFired X.cx (as.flatMap qOf) ptr nbits = true → st1.cq.length ≤ st1.bq.length →
      ∀ b, X.M (X.fp + ptr) = ofK (g ^ b) → b < maxCells → ∀ j < nbits, a.W (b + j) := by
  intro ptr nbits hfd hcq b hb hbl j hj
  have hne : 0 < (as.flatMap qOf).length := by
    cases h : as.flatMap qOf with
    | nil => rw [h] at hfd; simp [bitsFired] at hfd
    | cons _ _ => simp
  obtain ⟨pre, ch, post, ha, hpre, hch, hbuf⟩ := split_q as 0 hne
  simp only [List.take_zero] at hpre
  -- the head is the `log2Ceil`
  obtain ⟨p, len, fl', dst, rfl, hcp⟩ : ∃ p len fl' dst, ch = .log2Ceil (.heap p 0 len) nbits fl' dst ∧
      isCell X.cx p ptr = true := by
    cases h : as.flatMap qOf with
    | nil => simp [h] at hne
    | cons c cs =>
        rw [h] at hfd hch
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hch
        subst hch
        cases c with
        | log2Ceil bits nb fl'' dst' =>
            cases bits with
            | heap p off len' =>
                simp only [bitsFired, Bool.and_eq_true, beq_iff_eq] at hfd
                obtain ⟨⟨rfl, rfl⟩, hc⟩ := hfd
                exact ⟨p, len', fl'', dst', rfl, hc⟩
            | stack => simp [bitsFired] at hfd
        | _ => simp [bitsFired] at hfd
  -- the atoms before it pass with no core hint
  set stp : MSt := { st with cur := none, hq := st.hq ++ pre.flatMap qOf, cq := st.cq ++ pre.flatMap cOf }
  have hpass : Pass X.cx st stp pre true := by
    refine ⟨rfl, fun x hx => hp.done x ?_⟩
    simp only [↓reduceIte] at hx
    rw [ha]
    cases fl
    · simp only [Bool.false_eq_true, ↓reduceIte, ← List.append_assoc]
      exact mem_dropLast_append hx
    · simp only [↓reduceIte, ← List.append_assoc]
      exact List.mem_append_left _ hx
  have hpfx' : en ++ pre.map Ev.atom <+: X.es :=
    List.IsPrefix.trans ⟨(Atom.hint (.log2Ceil (.heap p 0 len) nbits fl' dst) :: post).map Ev.atom,
      by simp [ha]⟩ hpfx
  have hW := hX.winv_pass hI hpass hpre hpfx'
  have hp' : (en ++ pre.map Ev.atom) ++ [Ev.atom (.hint (.log2Ceil (.heap p 0 len) nbits fl' dst))] <+: X.es :=
    List.IsPrefix.trans ⟨post.map Ev.atom, by simp [ha]⟩ hpfx
  obtain ⟨i, hi, htake⟩ := hX.step_at rfl hp'
  have hmod0 := (hX.moded i _ hi).bits p 0 len nbits fl' dst rfl j hj
  rw [htake] at hmod0
  have hmod : Written (X.pre ++ X.stepsOf (en ++ pre.map Ev.atom)) (Memory.cellAt X.σ p (0 + j)) := hmod0
  -- every `HeapBuf` before it fired
  have hkeep : (X.stepsOf (en ++ pre.map Ev.atom)).filter (X.keep nb) = X.stepsOf (en ++ pre.map Ev.atom) := by
    apply List.filter_eq_self.mpr
    intro s hs
    by_cases hid : s.id = X.id
    · obtain ⟨-, -, hpre2⟩ := hX.own_step hs hid
      simp only [keep, hid, beq_self_eq_true, Bool.not_true, Bool.false_or]
      split
      · next h e =>
          cases hb2 : isHeapBufB h
          · simp
          · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
            have h1 : (bufHints s.pre).length < (bufHints (en ++ pre.map Ev.atom)).length := by
              obtain ⟨t, ht⟩ := hpre2
              rw [← ht, e]
              simp [bufHints, List.filterMap_append, hb2]
            have h2 := hI.bufs
            have h3 : (bufHints (en ++ pre.map Ev.atom)).length ≤ (bufHints (en ++ as.map Ev.atom)).length := by
              rw [ha]; simp [bufHints, List.filterMap_append]
            rw [hp.cq, hp.bq] at hcq
            have h4 : (bufHints (en ++ as.map Ev.atom)).length = (bufHints en).length + (as.flatMap cOf).length := by
              rw [bufHints, List.filterMap_append, ← bufHints, ← bufHints, bufHints_atoms, List.length_append]
            simp only [List.length_append] at hcq
            omega
      · rfl
    · simp [keep, hid]
  -- the address of bit `j`
  have he : Ev.atom (.hint (.log2Ceil (.heap p 0 len) nbits fl' dst)) ∈ X.es := hp'.subset (by simp)
  have hpr : p ∈ X.reads := hint_uses_reads hX he (by simp [hintUses, destUses])
  have hcell : vcell X.pf.locs p = some ptr := by
    simpa [isCell, cx] using hcp
  have hσ : X.σ p = X.M (X.fp + ptr) := (hX.cell p hpr ptr hcell).2.symm
  obtain ⟨b', hb'0, hb'U⟩ := hX.heapRuns _ (hX.step_mem rfl hp') _ rfl p 0 nbits rfl
  have hb' : X.σ p = ofK (g ^ b') := hb'0
  have h63 : maxCells ≤ 2 ^ 63 := by unfold maxCells; norm_num
  have hU := hX.U28
  have e : b' = b := by
    have : (ofK (g ^ b') : E) = ofK (g ^ b) := by rw [← hb', hσ, hb]
    exact gpow_inj (by unfold maxCells at hU; omega) (lt_of_lt_of_le hbl h63) (ofK_injective this)
  subst e
  have hd : X.dsteps (en ++ pre.map Ev.atom) stp nb = X.stepsOf (en ++ pre.map Ev.atom) := hkeep
  refine hW.written _ (b' + j) (by rw [hd]; exact hmod) ?_ (by omega)
  unfold Memory.cellAt
  rw [hσ, hb]
  simp [pow_add]


theorem leadAtoms_append (as : List Atom) (cs : List Stmt) :
    IW.leadAtoms (as.map Stmt.atom ++ cs) = as ++ IW.leadAtoms cs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [IW.leadAtoms, ih]

/-- **Hints of an instruction fire on the track**, after the check passed the atoms `as`: the
executor's hints `H` (some of those at `pos`) find what they need, and the track after them holds
the walk's invariant at the state after them. -/
theorem Ok.fire_tracked_of (hX : X.Ok) {en : List Ev} {nb nxt : ℕ} {st st1 st2 : MSt} {a : Track}
    (hI : X.WInv en nb nxt st a) {as : List Atom} {fl : Bool} (hp : Pass X.cx st st1 as fl)
    (hpfx : en ++ as.map Ev.atom <+: X.es) {pos : ℕ} (hpos : pos < X.l.code.size) {H : List LHint}
    (hH : ∀ h ∈ H, h ∈ hintsAt X.cx pos)
    (hf : fire X.cx st1 H = some st2) (hq2 : st2.hq = [])
    (hop : H.all opHint = true) (hca : X.CAOk H)
    (hpair : ∀ k rh, (IW.bufsOf H)[k]? = some rh →
      ∃ ch, (bufHints X.es)[nb + k]? = some ch ∧ bufForB X.pf.locs (powAt X.M X.fp) ch rh = true)
    (hnx : IW.bufsOf H ≠ [] → nxt = X.I.cur + (X.bufs.take nb).sum) :
    ∃ a2, LeanVM.Prover.Exec.HintsAt X.C X.M X.U X.fp a (H.map X.xh) a2 ∧
      LeanVM.Compiler.Grows a a2 ∧
      X.WInv (en ++ as.map Ev.atom) (nb + (IW.bufsOf H).length)
        (nxt + ((X.bufs.drop nb).take (IW.bufsOf H).length).sum) st2 a2 := by
  obtain ⟨st1', hfold, hlen, hok, hpb, -⟩ := fire_spec hf
  have hq1 : st1.hq = as.flatMap qOf := by rw [hp.hq, hI.hq]; rfl
  obtain ⟨pS, pH, pO, pq, pc, pl⟩ := pairBufs_eq hpb
  have hkq := foldl_keeps _ hfold
  have hdrop : (as.flatMap qOf).drop (H.countP isCoreHint) = [] := by
    rw [← hq1, ← hq2, pq]; rfl
  have hk : H.countP isCoreHint = (as.flatMap qOf).length := by
    rw [hq1] at hlen
    have h1 := List.drop_eq_nil_iff.mp hdrop
    have h2 : ((as.flatMap qOf).take (H.countP isCoreHint)).length ≤
      (as.flatMap qOf).length := by rw [List.length_take]; exact Nat.min_le_right _ _
    omega
  have hfired : st1.hq.take (H.countP isCoreHint) = as.flatMap qOf := by
    rw [hq1, hk, List.take_length]
  rw [hfired] at hfold hok
  have hFQ0 : X.FQ a (as.flatMap qOf) en nb nxt (([] : List LHint).countP isCoreHint)
      (IW.bufsOf ([] : List LHint)).length st1 a :=
    ⟨hI.minv.congr hp.S hp.H hp.ones hp.sets, fun _ h => h, by rw [hI.next]; simp [IW.bufsOf],
      fun s => by rw [hI.cur s]; simp,
      fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp),
      fun k hk => absurd hk (by simp [IW.bufsOf])⟩
  obtain ⟨a2, hats, hF⟩ := fold_tracked hX hpos hH rfl hpfx hok hk hpair hnx
    (hX.fire_bits hI hp hpfx) hop hca H [] st1 st1' a (by simp) hfold ⟨rfl, rfl⟩ hFQ0
  have hc2 : st2.cur = st1.cur := pc.trans hkq.2.1
  obtain ⟨ys, hd, hys1, hys2⟩ := pass_done hp hI.last
  have hd2 := (doneEv_cur (l := en ++ as.map Ev.atom) hc2).trans hd
  have hgq : ∀ g, Atom.hint g ∈ as → isHeapBufB g = false → ∃ i < H.countP isCoreHint,
      (as.flatMap qOf)[i]? = some g := by
    intro g hg hb
    have hm : g ∈ as.flatMap qOf := List.mem_flatMap.mpr ⟨.hint g, hg, by simp [qOf, hb]⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    exact ⟨i, by rw [hk]; exact (List.getElem?_eq_some_iff.mp hi).1, hi⟩
  refine ⟨a2, hats, hF.grows, hI.extend hX hpfx hd2 hF.grows (hF.minv.congr pS pH pO (by rw [pairBufs_sets hpb]; rfl)) hF.next
    ?_ ?_ hq2 ?_ ?_ ?_ ?_⟩
  · intro s
    rw [hF.cur s, hk, List.take_length, popsOf_atoms, flatMap_pops_qOf, List.append_assoc]
  · have e1 : (firedSt st1 st1' H).bq.length =
        st.bq.length + (IW.bufsOf H).length := by
      simp [firedSt, hkq.2.2.1, hp.bq, IW.bufsOf]
    have e2 : (firedSt st1 st1' H).cq.length = st.cq.length + (as.flatMap cOf).length := by
      simp [firedSt, hkq.2.2.2, hp.cq]
    have e3 : (bufHints (en ++ as.map Ev.atom)).length = (bufHints en).length + (as.flatMap cOf).length := by
      rw [bufHints, List.filterMap_append, ← bufHints, ← bufHints, bufHints_atoms, List.length_append]
    have := hI.bufs
    omega
  · intro c hc
    rw [hc2, hp.eq] at hc
    cases fl
    · exact getLast_cur hI.last hc
    · simp at hc
  · intro y hy hb v hv c hc
    by_cases hh : ∃ g, y = .hint g
    · obtain ⟨g, rfl⟩ := hh
      have hbg : isHeapBufB g = false := by simpa [isBufEv] using hb
      obtain ⟨i, hi, hqi⟩ := hgq g (hys2 _ hy g rfl) hbg
      exact hF.names i hi g hqi v (by
        cases g <;> simp only [isHeapBufB, Bool.true_eq_false] at hbg <;>
          simpa [atomNames, atomUses] using hv) c hc
    · rcases hys1 y hy with hf' | ⟨g, rfl, -⟩
      · exact hF.grows _ (hI.minv.S c (FinOk.names (hp.done y hf') (fun g e => hh ⟨g, e⟩) v hv c hc))
      · exact absurd ⟨g, rfl⟩ hh
  · intro k h1 h2 h hh c hc
    exact hF.bufn (k - nb) (by omega) h (by rw [Nat.add_sub_cancel' h1]; exact hh) c hc
  · intro s hs _ x hw b hxb hb
    obtain ⟨y, hy, hev⟩ := weave_atoms_ev _ _ _ ys _ _ s hs
    have hσ := (weave_mem_atoms _ _ _ ys _ _ s hs).2.1
    have hes : Ev.atom y ∈ X.es := (((doneEv_prefix _ st2).trans hpfx)).subset (by rw [hd2]; simp [hy])
    rcases Step.writes_cases hw with ⟨d, p, off, he, hx⟩ | ⟨g, p, off, len, he, hd', k, hk', hx⟩
    · rw [hev] at he; cases he
      rcases hys1 _ hy with hf' | ⟨g, hg, -⟩
      · exact hF.grows _ (hX.store_track hI.minv hes (hp.done _ hf') (by rw [← hσ, ← hx, hxb]) hb)
      · cases hg
    · rw [hev] at he; cases he
      have hbg : isHeapBufB g = false := by
        cases hb' : isHeapBufB g
        · rfl
        · rw [heapDest_buf hb'] at hd'; cases hd'
      obtain ⟨i, hi, hqi⟩ := hgq g (hys2 _ hy g rfl) hbg
      exact hF.heap i hi g hqi p off len hd' k hk' b (by rw [← hσ, ← hx, hxb]) hb

/-- **The hints at an instruction fire on the track**, after the check passed the atoms `as`:
the executor's hints there find what they need, and the track after them holds the walk's
invariant at the state after them. -/
theorem Ok.fire_tracked (hX : X.Ok) {en : List Ev} {nb nxt : ℕ} {st st1 st2 : MSt} {a : Track}
    (hI : X.WInv en nb nxt st a) {as : List Atom} {fl : Bool} (hp : Pass X.cx st st1 as fl)
    (hpfx : en ++ as.map Ev.atom <+: X.es) {pos : ℕ} (hpos : pos < X.l.code.size)
    (hf : fire X.cx st1 (hintsAt X.cx pos) = some st2) (hq2 : st2.hq = [])
    (hop : (hintsAt X.cx pos).all opHint = true) (hca : X.CAOk (hintsAt X.cx pos))
    (hpair : X.PairsAt pos nb)
    (hnx : IW.bufsOf (hintsAt X.cx pos) ≠ [] → nxt = X.I.cur + (X.bufs.take nb).sum) :
    ∃ a2, LeanVM.Prover.Exec.HintsAt X.C X.M X.U X.fp a ((hintsAt X.cx pos).map X.xh) a2 ∧
      LeanVM.Compiler.Grows a a2 ∧
      X.WInv (en ++ as.map Ev.atom) (nb + (IW.bufsOf (hintsAt X.cx pos)).length)
        (nxt + ((X.bufs.drop nb).take (IW.bufsOf (hintsAt X.cx pos)).length).sum) st2 a2 :=
  hX.fire_tracked_of hI hp hpfx hpos (fun _ h => h) hf hq2 hop hca hpair hnx

/-- **The first hints at an instruction fire on the track**, no atom passed (a call's first
store: the `HeapBuf` hints moved there fire before its frame's reservation). -/
theorem Ok.fire_tracked_pre (hX : X.Ok) {en : List Ev} {nb nxt : ℕ} {st st2 : MSt} {a : Track}
    (hI : X.WInv en nb nxt st a) {pos : ℕ} (hpos : pos < X.l.code.size) {hs rest : List LHint}
    (he : hs ++ rest = hintsAt X.cx pos) (hf : fire X.cx st hs = some st2) (hq2 : st2.hq = [])
    (hop : hs.all opHint = true) (hca : X.CAOk hs) (hpair : X.PairsAt pos nb)
    (hnx : IW.bufsOf hs ≠ [] → nxt = X.I.cur + (X.bufs.take nb).sum) :
    ∃ a2, LeanVM.Prover.Exec.HintsAt X.C X.M X.U X.fp a (hs.map X.xh) a2 ∧
      LeanVM.Compiler.Grows a a2 ∧
      X.WInv en (nb + (IW.bufsOf hs).length)
        (nxt + ((X.bufs.drop nb).take (IW.bufsOf hs).length).sum) st2 a2 := by
  have eb : IW.bufsOf (hintsAt X.cx pos) = IW.bufsOf hs ++ IW.bufsOf rest := by
    rw [← he]; simp [IW.bufsOf, List.filterMap_append]
  have T := hX.fire_tracked_of hI (Pass.nil st) (by simpa using hI.pfx) hpos
    (fun h hm => he ▸ List.mem_append_left _ hm) hf hq2 hop hca
    (fun k rh hk => hpair k rh (by
      rw [eb, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]; exact hk)) hnx
  simpa only [List.map_nil, List.append_nil] using T

/-- **A callee frame's reservation on the track**, from C's reservation at the bump pointer:
its base written to the frame pointer's cell. -/
theorem Ok.res_hintAt (_hX : X.Ok) {a : Track} {c : CallSite} {n sz : ℕ}
    (hres : ResVal X.M X.U X.fp n sz (X.xh (callRes c))) (hn : a.next = n)
    (hin : HintIn X.M X.fp a (X.xh (callRes c))) :
    ∃ a', HintAt X.C X.M X.U X.fp a (X.xh (callRes c)) a' ∧ a'.next = n + sz ∧
      a'.W (X.fp + c.nfp) ∧ LeanVM.Compiler.Grows a a' ∧ a'.cur = a.cur := by
  subst hn
  obtain ⟨a', hat, hn', hc'⟩ := hintAt_of_res (C := X.C) hin hres
  refine ⟨a', hat, hn', ?_, hintAt_grows hat, hc'⟩
  unfold callRes at hat
  rcases hl : c.loop with _ | count
  · simp only [hl, IW.xh, resolveHint, execHint, HintAt] at hat
    obtain ⟨-, rfl⟩ := hat
    exact Or.inr rfl
  · cases count <;> simp only [hl, IW.xh, resolveHint, execHint, HintAt] at hat
    · obtain ⟨-, rfl⟩ := hat
      exact Or.inr rfl
    · obtain ⟨v, m, -, -, -, -, -, rfl⟩ := hat
      exact Or.inr rfl

/-- No `cellAddress` hint among `H` (a control statement's head, `fireH`). -/
theorem caOk_none (X : IW) {H : List LHint} (h : H.all (caOn none) = true) : X.CAOk H :=
  fun q c hm => absurd (List.all_eq_true.mp h _ hm) (by simp [caOn])

/-- A `cellAddress` hint the check lets an instruction carry: the instruction is `selfFp`'s frame
pointer `DEREF` through the hint's pointer cell, the hint's cell the next one. -/
theorem caOn_some {o : LOp} {q c : ℕ} (h : caOn (some o) (.resolved (.cellAddress q c)) = true) :
    o = .deref q 0 0 .fp ∧ c = q + 1 := by
  cases o
  case deref p off d mode =>
    cases mode
    case fp =>
      simp only [caOn, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    all_goals simp [caOn] at h
  all_goals simp [caOn] at h

/-- **The `cellAddress` hints of an instruction find their words** on the honest memory: the check
puts them on the frame pointer's `DEREF` only (`caOn`), whose pointer cell holds the address of
the next cell (`FpSem`) and whose read through it is within the memory (`OpSem`). -/
theorem Ok.caOk_op (hX : X.Ok) {pos : ℕ} {o : LOp} (ho : (blockOps X.pf.fn.body 0)[pos]? = some o)
    {P : Prop} {KJ : E → E → Prop} (hsem : OpSem X.Γ (addressOfIndex X.fp) o pos P KJ)
    (hfp : FpSem X.Γ (addressOfIndex X.fp) o) (h : (hintsAt X.cx pos).all (caOn (some o)) = true) :
    X.CAOk (hintsAt X.cx pos) := by
  intro q c hm
  obtain ⟨rfl, rfl⟩ := caOn_some (List.all_eq_true.mp h _ hm)
  obtain ⟨op, -, hof, hsm⟩ := hX.op ho
  cases hof
  have hq : q < 2 ^ 28 := hsm.1
  simp only [FpSem] at hfp
  obtain ⟨hU, hM⟩ := hX.readF hq hfp
  simp only [OpSem, Site.R, resolveOp, Holds] at hsem
  obtain ⟨⟨p, v3, hp, -, -, hrd⟩, -⟩ := hsem
  have hp' : p = ofK (addressOfIndex X.fp * addressOfIndex (q + 1)) :=
    Option.some.inj (hp.symm.trans hfp)
  subst hp'
  have hidx : addressOfIndex X.fp * addressOfIndex (q + 1) = g ^ (X.fp + (q + 1)) := by
    simp [addressOfIndex, pow_add]
  have hlimb : (ofK (addressOfIndex X.fp * addressOfIndex (q + 1))).limb 0 * addressOfIndex 0 =
      g ^ (X.fp + (q + 1)) := by
    rw [hidx]; simp [addressOfIndex]
  rw [hlimb] at hrd
  have hU28 := hX.U28
  unfold maxCells at hU28
  have hlt := (hX.read (c := X.fp + (q + 1)) (by omega) hrd).1
  refine ⟨by unfold maxCells; omega, hU, ?_⟩
  rw [hM, hidx]

end IW

/-- **A control statement's head**, tracked. -/
theorem head_tracked : HeadTrackedStmt := by
  intro X hX pos hpos cs cs1 st st1 st2 hdr hfH hop en nb nxt a hI hpfx hpair hnx
  obtain ⟨as, rfl, hp⟩ := drain_pass hdr
  simp only [fireH, hop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfH
  by_cases hc0 : (hintsAt X.cx pos).all (caOn none) = true
  swap
  · simp [hc0] at hfH
  simp only [hc0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hfH
  cases hf : fire X.cx st1 (hintsAt X.cx pos) with
  | none => rw [hf] at hfH; cases hfH
  | some st' =>
      rw [hf] at hfH
      obtain ⟨hqe, e⟩ := need_some hfH
      subst e
      have hq2 : st2.hq = [] := List.isEmpty_iff.mp hqe
      have hpfx' : en ++ as.map Ev.atom <+: X.es :=
        List.IsPrefix.trans ⟨(IW.leadAtoms cs1).map Ev.atom, by
          simp [IW.leadAtoms_append, List.append_assoc]⟩ hpfx
      obtain ⟨a2, hats, hg, hW⟩ := hX.fire_tracked hI hp hpfx' hpos hf hq2 hop
        (IW.caOk_none X hc0) hpair hnx
      refine ⟨as, a2, rfl, ?_, hg, hW⟩
      rw [hX.hints pos hpos, Option.getD_some, ← IW.hintsAt_eq X hpos]
      exact hats

namespace IW

variable {X : IW}

/-- **A plain instruction's hints** (`stepOp`'s `fill` then `fire`): the atoms up to its core
hints passed, its hints fire on the track, every queued core hint fired. -/
theorem Ok.fill_fire_tracked (hX : X.Ok) {en : List Ev} {nb nxt : ℕ} {st st1 st2 : MSt} {a : Track}
    (hI : X.WInv en nb nxt st a) {cs cs1 : List Stmt} {pos : ℕ} (hpos : pos < X.l.code.size)
    (hfl : fill X.cx ((hintsAt X.cx pos).countP isCoreHint) st cs = some (st1, cs1))
    (hf : fire X.cx st1 (hintsAt X.cx pos) = some st2)
    (hop : (hintsAt X.cx pos).all opHint = true) (hca : X.CAOk (hintsAt X.cx pos))
    (hpfx : en ++ (IW.leadAtoms cs).map Ev.atom <+: X.es) (hpair : X.PairsAt pos nb)
    (hnx : IW.bufsOf (hintsAt X.cx pos) ≠ [] → nxt = X.I.cur + (X.bufs.take nb).sum) :
    ∃ (as : List Atom) (a2 : Track), cs = as.map Stmt.atom ++ cs1 ∧
      LeanVM.Prover.Exec.HintsAt X.C X.M X.U X.fp a ((X.C.hints[X.pc0 + pos]?).getD []) a2 ∧
      LeanVM.Compiler.Grows a a2 ∧
      X.WInv (en ++ as.map Ev.atom) (nb + (IW.bufsOf (hintsAt X.cx pos)).length)
        (nxt + ((X.bufs.drop nb).take (IW.bufsOf (hintsAt X.cx pos)).length).sum) st2 a2 := by
  obtain ⟨as, rfl, hp, hlen⟩ := fill_pass hfl
  have hl1 := hlen (by rw [hI.hq]; exact Nat.zero_le _)
  obtain ⟨st1', -, -, -, hpb, -⟩ := fire_spec hf
  have hq2 : st2.hq = [] := by
    rw [(pairBufs_eq hpb).2.2.2.1]
    simp only [firedSt]
    exact List.drop_eq_nil_iff.mpr (by omega)
  have hpfx' : en ++ as.map Ev.atom <+: X.es :=
    List.IsPrefix.trans ⟨(IW.leadAtoms cs1).map Ev.atom, by
      simp [IW.leadAtoms_append, List.append_assoc]⟩ hpfx
  obtain ⟨a2, hats, hg, hW⟩ := hX.fire_tracked hI hp hpfx' hpos hf hq2 hop hca hpair hnx
  refine ⟨as, a2, rfl, ?_, hg, hW⟩
  rw [hX.hints pos hpos, Option.getD_some, ← IW.hintsAt_eq X hpos]
  exact hats

end IW

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.head_tracked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.head_tracked

/-- info: 'LeanVM.Compiler.Complete.IW.Ok.caOk_op' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.IW.Ok.caOk_op
