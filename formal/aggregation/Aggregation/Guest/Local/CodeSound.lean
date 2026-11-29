/-
  Aggregation.Guest.Local.CodeSound

  What the local check's code lanes say: each offset's lane is its instruction, its run's block
  and that block's range, from the whole function's check or from ranges covering it.
-/

module

public import Aggregation.Guest.Local.JustSound

/-!
# The code lanes

`LCert.codeOk` (and each range's `LCert.codeRange`) streams the code, the lanes (leaves of the
code's range tree, `codeC` lanes of `codeW` bits each) and the layout's runs together. Along the
stream, `LaneAt` says the current leaf's remaining lanes and the leaves after it are the tree's
from the current offset (`RTree.chunk_leaves`, the tree complete), and `RunI` that the current run
holds the offset and the block and range compared are the run's. So every offset of the stream
satisfies `LaneSpec` (`codeFrom_spec`): its lane decodes to its instruction (`laneIs_insOf`), in a
run whose block and range the lane names. Hence `LCert.LanesSpec` from the whole function's check
(`codeOk_spec`) or from ranges covering the code (`lanesSpec_of_ranges`, the cover `rangesCover`
decided).
-/

namespace LeanVM.Guest.Local

open LeanVM.Guest LeanVM.Guest.Packed

@[expose] public section

/-- The lanes left in the current leaf `x` (`k` of them) and the leaves `ls` after it are the
code tree's from offset `o`. -/
def LaneAt (D : LCert) (o x k : ℕ) (ls : List ℕ) : Prop :=
  (∀ j < k, lane x codeW j = D.lane (o + j)) ∧
    ∀ m < ls.length, ∀ j < codeC, lane (ls.getD m 0) codeW j = D.lane (o + k + codeC * m + j)

/-- Run `r` holds offset `o`, ends at `e`, and `b`, `cs`, `ce` are its block and that block's range. -/
def RunI (D : LCert) (r o b cs ce e : ℕ) : Prop :=
  r < D.lay.nr ∧ (D.lay.run r).x ≤ o ∧ o ≤ e ∧ e = D.lay.rEnd r ∧ b = (D.lay.run r).b ∧
    cs = (D.lay.blk b).cs ∧ ce = (D.lay.blk b).ce

/-- Offset `o`'s lane is instruction `ins`, in a run whose block and range it names. -/
def LaneSpec (D : LCert) (o : ℕ) (ins : OffsetInstruction) : Prop :=
  insOf (D.lane o) = ins ∧ ∃ r, D.lay.InRun r o ∧ laneBid (D.lane o) = (D.lay.run r).b ∧
    laneCs (D.lane o) = (D.lay.blk (D.lay.run r).b).cs ∧ laneCe (D.lane o) = (D.lay.blk (D.lay.run r).b).ce

end

public section

variable {D : LCert}

theorem laneAt_shift {o x k : ℕ} {ls : List ℕ} (h : LaneAt D o x k ls) (hk : 0 < k) :
    LaneAt D (o + 1) (Nat.shiftRight x codeW) (k - 1) ls := by
  refine ⟨fun j hj ↦ ?_, fun m hm j hj ↦ ?_⟩
  · have := h.1 (j + 1) (by omega)
    rw [show o + (j + 1) = o + 1 + j by omega] at this
    exact (lane_shiftRight x codeW j).trans this
  · rw [h.2 m hm j hj]; congr 1; omega

theorem laneAt_next {o x x' : ℕ} {ls : List ℕ} (h : LaneAt D o x 0 (x' :: ls)) :
    LaneAt D o x' codeC ls := by
  refine ⟨fun j hj ↦ ?_, fun m hm j hj ↦ ?_⟩
  · have := h.2 0 (by simp) j hj
    simpa using this
  · have := h.2 (m + 1) (by simpa using hm) j hj
    simp only [List.getD_cons_succ] at this
    rw [this]; congr 1; rw [Nat.mul_succ]; omega

theorem getD_drop' (l : List ℕ) (q m : ℕ) : (l.drop q).getD m 0 = l.getD (q + m) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- **The leaves from a leaf boundary** are the tree's lanes, the tree complete. -/
theorem laneAt_leaves {d : ℕ} (hcomp : RTree.Complete d D.code) (hhc : D.hc = 2 ^ d / 2) {a x : ℕ}
    {ls : List ℕ} (ha : a % codeC = 0) (hd : D.code.leaves.drop (a / codeC) = x :: ls) :
    LaneAt D a x codeC ls := by
  have hlen := RTree.leaves_length d D.code hcomp
  have hdl := congrArg List.length hd
  simp only [List.length_drop, List.length_cons] at hdl
  have hc : codeC = 16 := rfl
  have key : ∀ q j, q < 1 + ls.length → j < codeC →
      D.lane (a + codeC * q + j) = lane ((D.code.leaves).getD (a / codeC + q) 0) codeW j := by
    intro q j hq hj
    show lane (RTree.chunk D.code D.hc (Nat.div (a + codeC * q + j) codeC)) codeW
      (Nat.mod (a + codeC * q + j) codeC) = _
    have h1 : Nat.div (a + codeC * q + j) codeC = a / codeC + q := by
      show (a + codeC * q + j) / codeC = _; rw [hc] at hj ha ⊢; omega
    have h2 : Nat.mod (a + codeC * q + j) codeC = j := by
      show (a + codeC * q + j) % codeC = _; rw [hc] at hj ha ⊢; omega
    rw [h1, h2, hhc, RTree.chunk_leaves d D.code hcomp _ (by omega)]
  have hx0 : D.code.leaves.getD (a / codeC + 0) 0 = x := by rw [← getD_drop', hd]; rfl
  have hxm : ∀ m, D.code.leaves.getD (a / codeC + (m + 1)) 0 = ls.getD m 0 := by
    intro m; rw [← getD_drop', hd]; rfl
  refine ⟨fun j hj ↦ ?_, fun m hm j hj ↦ ?_⟩
  · have := key 0 j (by omega) hj
    rw [hx0] at this
    rw [← this]; congr 1
  · have := key (m + 1) j (by omega) hj
    rw [hxm] at this
    rw [← this]; congr 1; rw [Nat.mul_succ]; omega

/-- One instruction of the stream: its lane, and the stream from the next offset. -/
theorem codeAt_spec (hY : D.lay.ok = true) {ins : OffsetInstruction}
    {rest : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {o x k : ℕ} {ls : List ℕ} {b cs ce e r : ℕ}
    (hk : 0 < k) (hl : LaneAt D o x k ls) (hr : RunI D r o b cs ce e) (hon : o < D.lay.n)
    (h : LCert.codeFrom.codeAt D ins rest o x k ls b cs ce e r = true) :
    LaneSpec D o ins ∧ ∃ b' cs' ce' e' r', RunI D r' (o + 1) b' cs' ce' e' ∧
      rest (o + 1) (Nat.shiftRight x codeW) (k - 1) ls b' cs' ce' e' r' = true := by
  have hy : Nat.mod x (Nat.pow 2 codeW) = D.lane o := by
    have key : ∀ w, Nat.mod x (Nat.pow 2 w) = lane x w 0 := fun w ↦ by rw [lane_zero_right]; rfl
    have := hl.1 0 hk
    rw [Nat.add_zero] at this
    rw [key, this]
  have go : ∀ b cs ce e r, r < D.lay.nr → (D.lay.run r).x ≤ o → o < e → e = D.lay.rEnd r →
      b = (D.lay.run r).b → cs = (D.lay.blk b).cs → ce = (D.lay.blk b).ce →
      ((((laneIs (Nat.mod x (Nat.pow 2 codeW)) ins = true ∧ laneBid (Nat.mod x (Nat.pow 2 codeW)) = b) ∧
        laneCs (Nat.mod x (Nat.pow 2 codeW)) = cs) ∧ laneCe (Nat.mod x (Nat.pow 2 codeW)) = ce) ∧
        rest (o + 1) (Nat.shiftRight x codeW) (k - 1) ls b cs ce e r = true) →
      LaneSpec D o ins ∧ ∃ b' cs' ce' e' r', RunI D r' (o + 1) b' cs' ce' e' ∧
        rest (o + 1) (Nat.shiftRight x codeW) (k - 1) ls b' cs' ce' e' r' = true := by
    intro b cs ce e r hrn hx he he' hb hcs hce hg
    rw [hy] at hg
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hg
    refine ⟨⟨laneIs_insOf h1, r, ⟨hrn, hx, by omega⟩, by rw [h2, hb], by rw [h3, hcs, hb], by rw [h4, hce, hb]⟩,
      b, cs, ce, e, r, ⟨hrn, by omega, by omega, he', hb, hcs, hce⟩, h5⟩
  obtain ⟨hrn, hx, hoe, he, hb, hcs, hce⟩ := hr
  unfold LCert.codeFrom.codeAt at h
  cases hoe' : Nat.beq o e
  · rw [hoe'] at h
    simp only [Bool.and_eq_true, Nat.beq_eq, seqN_eq] at h
    exact go b cs ce e r hrn hx (by have := Nat.ne_of_beq_eq_false hoe'; omega) he hb hcs hce h
  · rw [hoe'] at h
    have hoe2 : o = e := Nat.eq_of_beq_eq_true hoe'
    have hr1 : r + 1 < D.lay.nr := by
      by_contra hc
      rw [Layout.rEnd_last hc] at he
      omega
    have hf := Layout.run_facts hY hr1
    simp only [Bool.and_eq_true, Nat.beq_eq, seqN_eq] at h
    obtain ⟨hx1, h⟩ := h
    exact go _ _ _ _ (r + 1) hr1 (by omega) (by rw [← hx1]; exact hf.2.1) rfl rfl rfl rfl h

/-- **The stream's offsets satisfy `LaneSpec`.** -/
theorem codeFrom_spec (hY : D.lay.ok = true) : ∀ (code : List OffsetInstruction) (o x k : ℕ) (ls : List ℕ)
    (b cs ce e r : ℕ), D.codeFrom code o x k ls b cs ce e r = true → k ≤ codeC → LaneAt D o x k ls →
    RunI D r o b cs ce e → o + code.length ≤ D.lay.n → ∀ i (hi : i < code.length), LaneSpec D (o + i) code[i]
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | ins :: rest, o, x, k, ls, b, cs, ce, e, r, h, hk, hl, hr, hn, i, hi => by
    have h' : Bool.rec (motive := fun _ ↦ Bool)
        (List.rec (motive := fun _ ↦ Bool) false
          (fun x' ls' _ ↦ LCert.codeFrom.codeAt D ins (D.codeFrom rest) o x' codeC ls' b cs ce e r) ls)
        (LCert.codeFrom.codeAt D ins (D.codeFrom rest) o x k ls b cs ce e r) (Nat.blt 0 k) = true := h
    obtain ⟨x1, k1, ls1, hk1, hk1', hl1, h1⟩ : ∃ x1 k1 ls1, 0 < k1 ∧ k1 ≤ codeC ∧ LaneAt D o x1 k1 ls1 ∧
        LCert.codeFrom.codeAt D ins (D.codeFrom rest) o x1 k1 ls1 b cs ce e r = true := by
      cases hb : Nat.blt 0 k
      · rw [hb] at h'
        have hk0 : k = 0 := by
          have : ¬ 0 < k := fun h0 ↦ by rw [Nat.blt_eq.mpr h0] at hb; cases hb
          omega
        subst hk0
        cases ls with
        | nil => exact absurd h' Bool.false_ne_true
        | cons x' ls' => exact ⟨x', codeC, ls', by decide, le_rfl, laneAt_next hl, h'⟩
      · rw [hb] at h'; exact ⟨x, k, ls, Nat.blt_eq.mp hb, hk, hl, h'⟩
    have hn' : o < D.lay.n := by simp only [List.length_cons] at hn; omega
    obtain ⟨hs, b', cs', ce', e', r', hr', hrest⟩ := codeAt_spec hY hk1 hl1 hr hn' h1
    cases i with
    | zero => simpa using hs
    | succ i =>
      have := codeFrom_spec hY rest (o + 1) _ (k1 - 1) ls1 b' cs' ce' e' r' hrest (by omega)
        (laneAt_shift hl1 hk1) hr' (by simp only [List.length_cons] at hn; omega) i
        (by simpa using hi)
      rw [show o + (i + 1) = o + 1 + i by omega]
      simpa using this

theorem LanesSpec.of {code : List OffsetInstruction} (hn : D.lay.n = code.length)
    (h : ∀ o (ho : o < code.length), LaneSpec D o code[o]) : D.LanesSpec code := by
  refine ⟨hn, fun o ins hins ↦ ?_⟩
  obtain ⟨ho, rfl⟩ := List.getElem?_eq_some_iff.mp hins
  have := h o ho
  exact ⟨this.1, this.2⟩

/-- **The whole function's code check gives the lanes' spec.** -/
theorem codeOk_spec (hY : D.lay.ok = true) {d : ℕ} (hcomp : RTree.Complete d D.code) (hhc : D.hc = 2 ^ d / 2)
    {f : CompiledFunction} (h : D.codeOk f = true) : D.LanesSpec f.code := by
  unfold LCert.codeOk at h
  simp only [Bool.and_eq_true, Nat.beq_eq, seqN_eq] at h
  obtain ⟨hn, h⟩ := h
  cases hlv : D.code.leaves with
  | nil => rw [hlv] at h; exact absurd h Bool.false_ne_true
  | cons x ls =>
    rw [hlv] at h
    have hl := laneAt_leaves hcomp hhc (a := 0) rfl (by simpa using hlv)
    have hr0 := Layout.run_facts hY (Layout.nr_pos hY)
    have := codeFrom_spec hY f.code 0 x codeC ls _ _ _ _ 0 h le_rfl hl
      ⟨Layout.nr_pos hY, by rw [hr0.1 rfl], Nat.zero_le _, rfl, rfl, rfl, rfl⟩ (by omega)
    exact LanesSpec.of hn.symm fun o ho ↦ by simpa using this o ho

theorem lenK_eq {α : Type} : ∀ l : List α, LCert.lenK l = l.length
  | [] => rfl
  | _ :: l => by show Nat.succ (LCert.lenK l) = _; rw [lenK_eq l]; rfl

theorem chunksLen_eq : ∀ cs : List (List OffsetInstruction), LCert.chunksLen cs = cs.flatten.length
  | [] => rfl
  | c :: cs => by
    show Nat.add (LCert.lenK c) (LCert.chunksLen cs) = _
    rw [lenK_eq, chunksLen_eq cs, List.flatten_cons, List.length_append]; rfl

/-- **The chunks from `m` are the code from `m · chunkSize`**, every chunk but the last full. -/
theorem drop_chunks : ∀ (cs : List (List OffsetInstruction)) (m : ℕ), LCert.chunksFull cs = true → m < cs.length →
    (cs.drop m).flatten = cs.flatten.drop (m * chunkSize)
  | cs, 0, _, _ => by simp
  | [], _ + 1, _, h => absurd h (by simp)
  | c :: rest, m + 1, hf, h => by
    have hf' : ((List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) rest ||
        Nat.beq (LCert.lenK c) chunkSize) && LCert.chunksFull rest) = true := hf
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hf'
    have hm : m < rest.length := by simp only [List.length_cons] at h; omega
    have hc : c.length = chunkSize := by
      rcases hf'.1 with h1 | h1
      · cases rest with
        | nil => simp at hm
        | cons _ _ => exact absurd h1 Bool.false_ne_true
      · rw [← lenK_eq]; exact Nat.eq_of_beq_eq_true h1
    have e : List.drop (c.length + m * chunkSize) c = [] := List.drop_eq_nil_of_le (by omega)
    rw [List.drop_succ_cons, drop_chunks rest m hf'.2 hm, List.flatten_cons,
      show (m + 1) * chunkSize = c.length + m * chunkSize by rw [hc, Nat.succ_mul, Nat.add_comm],
      List.drop_append, e, List.nil_append, Nat.add_sub_cancel_left]

/-- **A range's code check gives its offsets' lanes**, from a run `r` of the layout. -/
theorem codeRange_spec (hY : D.lay.ok = true) {d : ℕ} (hcomp : RTree.Complete d D.code) (hhc : D.hc = 2 ^ d / 2)
    {f : CompiledFunction} (hn : f.code.length = D.lay.n) (hfull : LCert.chunksFull f.chunks = true) {a k r : ℕ}
    (hr : r < D.lay.nr) (h : D.codeRange f a k r = true) :
    ∀ i (hi : i < ((f.code.drop a).take k).length), LaneSpec D (a + i) ((f.code.drop a).take k)[i] := by
  unfold LCert.codeRange at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, seqN_eq, Core.takeR_eq, Core.dropR_eq, Core.flatR_eq] at h
  obtain ⟨⟨⟨⟨⟨hx, he⟩, ha⟩, hca⟩, hcl⟩, h⟩ := h
  rw [lenK_eq] at hcl
  have hdrop : (f.chunks.drop (Nat.div a chunkSize)).flatten = f.code.drop a := by
    rw [drop_chunks _ _ hfull hcl]
    show f.chunks.flatten.drop (a / chunkSize * chunkSize) = f.chunks.flatten.drop a
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hca)]
  rw [hdrop] at h
  cases hlv : D.code.leaves.drop (Nat.div a codeC) with
  | nil => rw [hlv] at h; exact absurd h Bool.false_ne_true
  | cons x ls =>
    rw [hlv] at h
    have hl := laneAt_leaves hcomp hhc ha hlv
    have hf := Layout.run_facts hY hr
    have hroot := Layout.root hY
    have hce := (Layout.anc_range hY _ 0 (Layout.nb_pos hY) (Layout.anc_root hY hf.2.2.1) hf.2.2.1).2
    exact codeFrom_spec hY _ a x codeC ls _ _ _ _ r h le_rfl hl
      ⟨hr, hx, he.le, rfl, rfl, rfl, rfl⟩ (by simp only [List.length_take, List.length_drop]; omega)

/-- **Ranges covering the code give the lanes' spec**: `rangesCover` from `0` to `n`, and each
range's check from a run of the layout. -/
theorem lanesSpec_of_ranges (hY : D.lay.ok = true) {d : ℕ} (hcomp : RTree.Complete d D.code)
    (hhc : D.hc = 2 ^ d / 2) {f : CompiledFunction} (hn : f.code.length = D.lay.n)
    (hfull : LCert.chunksFull f.chunks = true) {ts : List (ℕ × ℕ × ℕ)}
    (hcov : rangesCover 0 ts D.lay.n = true)
    (hall : ∀ t ∈ ts, t.2.2 < D.lay.nr ∧ D.codeRange f t.1 t.2.1 t.2.2 = true) : D.LanesSpec f.code := by
  have find : ∀ (ts : List (ℕ × ℕ × ℕ)) (a o : ℕ), rangesCover a ts D.lay.n = true → a ≤ o → o < D.lay.n →
      ∃ t ∈ ts, t.1 ≤ o ∧ o < t.1 + t.2.1 := by
    intro ts
    induction ts with
    | nil => intro a o h h1 h2; simp only [rangesCover, Nat.beq_eq] at h; omega
    | cons t ts ih =>
      intro a o h h1 h2
      simp only [rangesCover, Bool.and_eq_true, Nat.beq_eq] at h
      by_cases ho : o < a + t.2.1
      · exact ⟨t, List.mem_cons_self, by omega, by omega⟩
      · obtain ⟨t', ht', h'⟩ := ih _ o h.2 (by omega) h2
        exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩
  refine LanesSpec.of hn.symm fun o ho ↦ ?_
  obtain ⟨t, ht, h1, h2⟩ := find ts 0 o hcov (Nat.zero_le _) (by omega)
  obtain ⟨hr, hc⟩ := hall t ht
  have hi : o - t.1 < ((f.code.drop t.1).take t.2.1).length := by
    simp only [List.length_take, List.length_drop]; omega
  have := codeRange_spec hY hcomp hhc hn hfull hr hc (o - t.1) hi
  rw [show t.1 + (o - t.1) = o by omega] at this
  have hg : ((f.code.drop t.1).take t.2.1)[o - t.1] = f.code[o] := by
    rw [List.getElem_take, List.getElem_drop]; congr 1; omega
  rwa [hg] at this

/-! ## The code tree's length and the paths -/

theorem codeAt_rest {ins : OffsetInstruction} {rest : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    {o x k : ℕ} {ls : List ℕ} {b cs ce e r : ℕ} (h : LCert.codeFrom.codeAt D ins rest o x k ls b cs ce e r = true) :
    ∃ b' cs' ce' e' r', rest (o + 1) (Nat.shiftRight x codeW) (k - 1) ls b' cs' ce' e' r' = true := by
  unfold LCert.codeFrom.codeAt at h
  cases hb : Nat.beq o e
  · rw [hb] at h
    simp only [Bool.and_eq_true, seqN_eq] at h
    exact ⟨_, _, _, _, _, h.2⟩
  · rw [hb] at h
    simp only [Bool.and_eq_true, seqN_eq] at h
    exact ⟨_, _, _, _, _, h.2.2⟩

/-- A stream that passes uses no more lanes than its leaves hold. -/
theorem codeFrom_len : ∀ (code : List OffsetInstruction) (o x k : ℕ) (ls : List ℕ) (b cs ce e r : ℕ),
    D.codeFrom code o x k ls b cs ce e r = true → code.length ≤ k + codeC * ls.length
  | [], _, _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | ins :: rest, o, x, k, ls, b, cs, ce, e, r, h => by
    have h' : Bool.rec (motive := fun _ ↦ Bool)
        (List.rec (motive := fun _ ↦ Bool) false
          (fun x' ls' _ ↦ LCert.codeFrom.codeAt D ins (D.codeFrom rest) o x' codeC ls' b cs ce e r) ls)
        (LCert.codeFrom.codeAt D ins (D.codeFrom rest) o x k ls b cs ce e r) (Nat.blt 0 k) = true := h
    cases hb : Nat.blt 0 k
    · rw [hb] at h'
      have hk0 : k = 0 := by
        have : ¬ 0 < k := fun h0 ↦ by rw [Nat.blt_eq.mpr h0] at hb; cases hb
        omega
      cases ls with
      | nil => exact absurd h' Bool.false_ne_true
      | cons x' ls' =>
        obtain ⟨_, _, _, _, _, hr⟩ := codeAt_rest h'
        have := codeFrom_len rest _ _ _ _ _ _ _ _ _ hr
        simp only [List.length_cons] at this ⊢
        unfold codeC at *; omega
    · rw [hb] at h'
      obtain ⟨_, _, _, _, _, hr⟩ := codeAt_rest h'
      have := codeFrom_len rest _ _ _ _ _ _ _ _ _ hr
      have := Nat.blt_eq.mp hb
      simp only [List.length_cons]; omega

/-- **The code tree has a lane for every offset**, its code checked whole. -/
theorem codeOk_leaves {f : CompiledFunction} (h : D.codeOk f = true) : D.lay.n ≤ codeC * D.code.leaves.length := by
  unfold LCert.codeOk at h
  simp only [Bool.and_eq_true, Nat.beq_eq, seqN_eq] at h
  obtain ⟨hn, h⟩ := h
  cases hlv : D.code.leaves with
  | nil => rw [hlv] at h; exact absurd h Bool.false_ne_true
  | cons x ls =>
    rw [hlv] at h
    have := codeFrom_len _ _ _ _ _ _ _ _ _ _ h
    simp only [List.length_cons]; unfold codeC at *; omega

/-- A range of the code checked from the leaf boundary `a`: its offsets have lanes. -/
theorem codeRange_leaves {f : CompiledFunction} (hn : f.code.length = D.lay.n)
    (hfull : LCert.chunksFull f.chunks = true) {a k r : ℕ}
    (h : D.codeRange f a k r = true) : min (a + k) D.lay.n ≤ codeC * D.code.leaves.length := by
  unfold LCert.codeRange at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, seqN_eq, Core.takeR_eq, Core.dropR_eq, Core.flatR_eq] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, ha⟩, hca⟩, hcl⟩, h⟩ := h
  rw [lenK_eq] at hcl
  have hdrop : (f.chunks.drop (Nat.div a chunkSize)).flatten = f.code.drop a := by
    rw [drop_chunks _ _ hfull hcl]
    show f.chunks.flatten.drop (a / chunkSize * chunkSize) = f.chunks.flatten.drop a
    rw [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hca)]
  rw [hdrop] at h
  cases hlv : D.code.leaves.drop (Nat.div a codeC) with
  | nil => rw [hlv] at h; exact absurd h Bool.false_ne_true
  | cons x ls =>
    rw [hlv] at h
    have h1 := codeFrom_len _ _ _ _ _ _ _ _ _ _ h
    have h2 := congrArg List.length hlv
    simp only [List.length_take, List.length_drop, List.length_cons] at h1 h2
    rw [show Nat.div a codeC = a / codeC from rfl] at h2
    have : a % codeC = 0 := ha
    unfold codeC at *
    omega

/-- A range covering the offsets from `a` holds each of them. -/
theorem rangesCover_find : ∀ (ts : List (ℕ × ℕ × ℕ)) (a o n : ℕ), rangesCover a ts n = true → a ≤ o → o < n →
    ∃ t ∈ ts, t.1 ≤ o ∧ o < t.1 + t.2.1
  | [], a, o, n, h, h1, h2 => by simp only [rangesCover, Nat.beq_eq] at h; omega
  | t :: ts, a, o, n, h, h1, h2 => by
    simp only [rangesCover, Bool.and_eq_true, Nat.beq_eq] at h
    by_cases ho : o < a + t.2.1
    · exact ⟨t, List.mem_cons_self, by omega, by omega⟩
    · obtain ⟨t', ht', h'⟩ := rangesCover_find ts _ o n h.2 (by omega) h2
      exact ⟨t', List.mem_cons_of_mem _ ht', h'⟩

/-- What the paths' check says of offset `o`: one that acts is its own next acting offset; one that
does not is `plainOk`, and the offset after it, also of the code, has its next acting offset. -/
structure LCert.SpineAt (D : LCert) (o : ℕ) : Prop where
  act : laneAct (D.lane o) = 1 → laneNA (D.lane o) = o
  plain : laneAct (D.lane o) ≠ 1 → D.plainOk o (D.lane o) = true ∧ o + 1 < D.lay.n ∧
    laneNA (D.lane o) = laneNA (D.lane (o + 1))

theorem mod_lane (y w : ℕ) : Nat.mod y (Nat.pow 2 w) = lane y w 0 := by rw [lane_zero_right]; rfl

theorem nextLane_eq {o x k : ℕ} {ls : List ℕ} (hl : LaneAt D o x k ls) (hk : 0 < k)
    (hcov : D.lay.n ≤ o + k + codeC * ls.length) (ho : o + 1 < D.lay.n) : LCert.nextLane x k ls = D.lane (o + 1) := by
  unfold LCert.nextLane
  by_cases h1 : 1 < k
  · rw [Layout.blt_t h1]
    show Nat.mod (Nat.shiftRight x codeW) (Nat.pow 2 codeW) = _
    rw [mod_lane]
    exact (lane_shiftRight x codeW 0).trans (hl.1 1 h1)
  · rw [Layout.blt_f h1]
    cases ls with
    | nil => simp only [List.length_nil, Nat.mul_zero] at hcov; omega
    | cons x' ls' =>
      show Nat.mod x' (Nat.pow 2 codeW) = _
      rw [mod_lane]
      have := hl.2 0 (by simp) 0 (by decide)
      rw [show o + k + codeC * 0 + 0 = o + 1 by omega] at this
      exact this

/-- **The paths' check**, at the `m` offsets of a stream from `o` whose lanes reach the code's end. -/
theorem spineFrom_spec : ∀ (m o x k : ℕ) (ls : List ℕ), D.spineFrom m o x k ls = true → k ≤ codeC →
    LaneAt D o x k ls → D.lay.n ≤ o + k + codeC * ls.length → ∀ j < m, D.SpineAt (o + j)
  | 0, _, _, _, _, _, _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, o, x, k, ls, h, hk, hl, hcov, j, hj => by
    have h' : Bool.rec (motive := fun _ ↦ Bool)
        (List.rec (motive := fun _ ↦ Bool) false (fun x' ls' _ ↦ LCert.spineFrom.spineAt D (D.spineFrom m) o x' codeC ls') ls)
        (LCert.spineFrom.spineAt D (D.spineFrom m) o x k ls) (Nat.blt 0 k) = true := h
    obtain ⟨x1, k1, ls1, hk1, hk1', hl1, hcov1, h1⟩ : ∃ x1 k1 ls1, 0 < k1 ∧ k1 ≤ codeC ∧ LaneAt D o x1 k1 ls1 ∧
        D.lay.n ≤ o + k1 + codeC * ls1.length ∧ LCert.spineFrom.spineAt D (D.spineFrom m) o x1 k1 ls1 = true := by
      cases hb : Nat.blt 0 k
      · rw [hb] at h'
        have hk0 : k = 0 := by
          have : ¬ 0 < k := fun h0 ↦ by rw [Nat.blt_eq.mpr h0] at hb; cases hb
          omega
        subst hk0
        cases ls with
        | nil => exact absurd h' Bool.false_ne_true
        | cons x' ls' =>
          refine ⟨x', codeC, ls', by decide, le_rfl, laneAt_next hl, ?_, h'⟩
          simp only [List.length_cons] at hcov; rw [Nat.mul_succ] at hcov; omega
      · rw [hb] at h'; exact ⟨x, k, ls, Nat.blt_eq.mp hb, hk, hl, hcov, h'⟩
    unfold LCert.spineFrom.spineAt at h1
    simp only [seqN_eq, Bool.and_eq_true] at h1
    obtain ⟨hcur, hrest⟩ := h1
    have hy : Nat.mod x1 (Nat.pow 2 codeW) = D.lane o := (mod_lane x1 codeW).trans (by simpa using hl1.1 0 hk1)
    rw [hy] at hcur
    cases j with
    | zero =>
      rw [Nat.add_zero]
      cases hact : Nat.beq (laneAct (D.lane o)) 1
      · rw [hact, Bool.cond_false] at hcur
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hcur
        obtain ⟨⟨hp, hn⟩, -, hna⟩ := hcur
        refine ⟨fun h ↦ absurd (Nat.beq_eq.mpr h) (by rw [hact]; decide), fun _ ↦ ⟨hp, hn, ?_⟩⟩
        rw [hna, nextLane_eq hl1 hk1 hcov1 hn]
      · rw [hact, Bool.cond_true, Nat.beq_eq] at hcur
        exact ⟨fun _ ↦ hcur, fun h ↦ absurd (Nat.beq_eq.mp hact) h⟩
    | succ j =>
      have := spineFrom_spec m (o + 1) _ (k1 - 1) ls1 hrest (by omega) (laneAt_shift hl1 hk1) (by omega) j (by omega)
      rwa [show o + (j + 1) = o + 1 + j by omega]

/-- **A range of the paths' check**, from a leaf boundary, the code tree having a lane for every
offset. -/
theorem spineRange_spec {d : ℕ} (hcomp : RTree.Complete d D.code) (hhc : D.hc = 2 ^ d / 2)
    (hlv : D.lay.n ≤ codeC * D.code.leaves.length) {a m : ℕ} (h : D.spineRange a m = true) :
    ∀ j < m, D.SpineAt (a + j) := by
  unfold LCert.spineRange at h
  simp only [Bool.and_eq_true, Nat.beq_eq, Core.dropR_eq] at h
  obtain ⟨ha, h⟩ := h
  cases hd : D.code.leaves.drop (Nat.div a codeC) with
  | nil => rw [hd] at h; exact absurd h Bool.false_ne_true
  | cons x ls =>
    rw [hd] at h
    have h2 := congrArg List.length hd
    simp only [List.length_drop, List.length_cons] at h2
    refine spineFrom_spec m a x codeC ls h le_rfl (laneAt_leaves hcomp hhc ha hd) ?_
    rw [show Nat.div a codeC = a / codeC from rfl] at h2
    have : a % codeC = 0 := ha
    unfold codeC at *
    rw [Nat.mul_comm] at hlv ⊢
    omega

end

end LeanVM.Guest.Local
