/-
  LeanVM.Guest.CoreMode.Fam.RefCode

  The compiled guest's instructions kinded by its frames' token cells: the kernel's checks of its ranges joined
  (`insOk_code`), the executor's instruction `OpKinded` as its offset form is (`opKinded_opOfOff`), and what the
  tables say of each function (`ckF_eq`, `ckX_le`, `ckT_val`, `ckO_stat`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefCodeA
public import LeanVM.Guest.CoreMode.Fam.RefCodeB
public import LeanVM.Guest.CoreMode.Fam.RefCodeC
public import LeanVM.Guest.CoreMode.Fam.RefCodeD
public import LeanVM.Guest.Mode.Abs
public import LeanVM.Guest.B2C.Cells
import LeanVM.Guest.SoundBase
import LeanVM.Guest.CheckSound

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-! ## The executor's instruction -/

/-- **An instruction's executor form is `OpKinded` as its offset form is.** -/
theorem opKinded_opOfOff (T O : ℕ → Bool) (ins : OffsetInstruction) :
    OpKinded T O (Mode.opOfOff ins) = OpKindedI T O ins := by
  cases ins with
  | keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm fl =>
    have e : ∀ c : Fin 9, (keccakMsgs m0 m1 m2 m3 m4 m5 run b8).toArray.getD c.val 0 =
        keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c.val := fun c => by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD]
      exact keccakMsgs_getD _ _ _ _ _ _ _ _ c.isLt
    simp only [Mode.opOfOff, OpKinded, OpKindedI, e]
  | _ => rfl

/-! ## The tables, by index -/

theorem elem_getD {α : Type} (d : α) : ∀ (l : List α) (n : ℕ), listElementOrDefault l n d = l.getD n d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => elem_getD d l n

/-- `fnsOk` of each function. -/
theorem fnsOk_spec : ∀ (fs : List CompiledFunction) (Ts Os Fs Xs : List ℕ), fnsOk fs Ts Os Fs Xs = true →
    ∀ i (hi : i < fs.length), fnOk (Ts.getD i 0) (Os.getD i 0) (Fs.getD i 0) (Xs.getD i 0) fs[i] = true
  | [], _, _, _, _, _, i, hi => absurd hi (by simp)
  | _ :: _, [], _, _, _, h, _, _ => (Bool.false_ne_true h).elim
  | _ :: _, _ :: _, [], _, _, h, _, _ => (Bool.false_ne_true h).elim
  | _ :: _, _ :: _, _ :: _, [], _, h, _, _ => (Bool.false_ne_true h).elim
  | _ :: _, _ :: _, _ :: _, _ :: _, [], h, _, _ => (Bool.false_ne_true h).elim
  | f :: fs, T :: Ts, O :: Os, F :: Fs, X :: Xs, h, i, hi => by
    have h' : (fnOk T O F X f && fnsOk fs Ts Os Fs Xs) = true := h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero => simpa only [List.getD_cons_zero, List.getElem_cons_zero] using h'.1
    | succ i =>
      simpa only [List.getD_cons_succ, List.getElem_cons_succ] using
        fnsOk_spec fs Ts Os Fs Xs h'.2 i (by simpa using hi)

/-- `fnsOk` of a range: each function of it. -/
theorem fnsOk_at {L : List CompiledFunction} {Ts Os Fs Xs : List ℕ} {a n : ℕ}
    (h : fnsOk ((B2C.dropR L a).take n) (B2C.dropR Ts a) (B2C.dropR Os a) (B2C.dropR Fs a) (B2C.dropR Xs a) = true)
    {j : ℕ} (h1 : a ≤ j) (h2 : j < a + n) (h3 : j < L.length) :
    fnOk (Ts.getD j 0) (Os.getD j 0) (Fs.getD j 0) (Xs.getD j 0) L[j] = true := by
  simp only [B2C.dropR_eq] at h
  have hi : j - a < ((L.drop a).take n).length := by simp only [List.length_take, List.length_drop]; omega
  have := fnsOk_spec _ _ _ _ _ h (j - a) hi
  have e : a + (j - a) = j := by omega
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem_take, List.getElem_drop, e] using this

/-- **Every function's instructions kinded by its tables.** -/
theorem fnOk_fnOf {j : ℕ} (hj : j < nFns) : fnOk (ckTj j) (ckOj j) (ckFj j) (ckXj j) (fnOf j) = true := by
  have hl : j < Data.functions.length := End.functions_length ▸ hj
  have hn : nFns ≤ 1200 := by decide
  unfold ckTj ckOj ckFj ckXj fnOf
  rw [elem_getD, elem_getD, elem_getD, elem_getD, Check.nth_eq hl]
  by_cases a1 : j < 300
  · exact fnsOk_at fnsOk_0 (Nat.zero_le _) a1 hl
  by_cases a2 : j < 600
  · exact fnsOk_at fnsOk_300 (by omega) a2 hl
  by_cases a3 : j < 900
  · exact fnsOk_at fnsOk_600 (by omega) a3 hl
  exact fnsOk_at fnsOk_900 (by omega) (by omega) hl

/-- **Every instruction of a function kinded by its tables.** -/
theorem insOk_code {j : ℕ} (hj : j < nFns) {ins : OffsetInstruction} (h : ins ∈ (fnOf j).code) :
    insOk (ckTj j) (ckOj j) (ckFj j) (ckFj j + ckXj j) ins = true := by
  have hf := fnOk_fnOf hj
  simp only [fnOk, nseq_eq, Nat.add_eq, ListK.allK_eq, List.all_eq_true] at hf
  obtain ⟨c, hc, hi⟩ := List.mem_flatten.mp h
  exact hf c hc ins hi

/-! ## What the tables say -/

theorem uncons_true {α : Type} {l : List α} {k : α → List α → Bool} (h : uncons l k = true) :
    ∃ a l', l = a :: l' ∧ k a l' = true := by
  cases l with
  | nil => exact absurd h Bool.false_ne_true
  | cons a l => exact ⟨a, l, rfl, h⟩

/-- `sndW` of each function. -/
theorem sndW_spec : ∀ (n j : ℕ) (cs : List Check.Cert) (ps : List B2C.Plumb) (zs ts : List ℕ) (fns : List Fn)
    (Ts Os Fs Xs : List ℕ), sndW n j cs ps zs ts fns Ts Os Fs Xs = true → ∀ k < n,
      sndFn (j + k) (cs.getD k default) (ps.getD k {}) (zs.getD k 0) (ts.getD k 0) (fns.getD k default)
        (Ts.getD k 0) (Os.getD k 0) (Fs.getD k 0) (Xs.getD k 0) = true
  | 0, _, _, _, _, _, _, _, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, j, cs, ps, zs, ts, fns, Ts, Os, Fs, Xs, h, k, hk => by
    obtain ⟨c, cs, rfl, h⟩ := uncons_true h
    obtain ⟨p, ps, rfl, h⟩ := uncons_true h
    obtain ⟨z, zs, rfl, h⟩ := uncons_true h
    obtain ⟨t, ts, rfl, h⟩ := uncons_true h
    obtain ⟨fn, fns, rfl, h⟩ := uncons_true h
    obtain ⟨T, Ts, rfl, h⟩ := uncons_true h
    obtain ⟨O, Os, rfl, h⟩ := uncons_true h
    obtain ⟨F, Fs, rfl, h⟩ := uncons_true h
    obtain ⟨X, Xs, rfl, h⟩ := uncons_true h
    have h' : (sndFn j c p z t fn T O F X && nseq (Nat.succ j) fun j =>
        sndW n j cs ps zs ts fns Ts Os Fs Xs) = true := h
    rw [nseq_eq, Bool.and_eq_true] at h'
    cases k with
    | zero => simpa only [Nat.add_zero, List.getD_cons_zero] using h'.1
    | succ k =>
      have := sndW_spec n (j + 1) cs ps zs ts fns Ts Os Fs Xs h'.2 k (by omega)
      rw [show j + 1 + k = j + (k + 1) by omega] at this
      simpa only [List.getD_cons_succ] using this

private theorem dropR_getD {α : Type} (l : List α) (a k : ℕ) (d : α) :
    (B2C.dropR l a).getD k d = l.getD (a + k) d := by
  rw [B2C.dropR_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- `sndOk` of a range: each function of it. -/
theorem sndOk_at {a n : ℕ} (h : sndOk a n = true) (ha : 1 ≤ a) {j : ℕ} (h1 : a ≤ j) (h2 : j < a + n) :
    sndFn j (Data.certs.getD j default) (Data.plumbs.getD j {}) (Data.frameSizes.getD j 0)
      (CoreMode.tokTable.getD j 0) (coreProgram.getD (j - 1) default) (CoreMode.ckT.getD j 0)
      (CoreMode.ckO.getD j 0) (CoreMode.ckF.getD j 0) (CoreMode.ckX.getD j 0) = true := by
  have := sndW_spec n a _ _ _ _ _ _ _ _ _ h (j - a) (by omega)
  simp only [dropR_getD] at this
  rwa [show a + (j - a) = j by omega, show a - 1 + (j - a) = j - 1 by omega] at this

/-- Every function's tables checked. -/
theorem sndFn_all {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    sndFn j (Data.certs.getD j default) (Data.plumbs.getD j {}) (Data.frameSizes.getD j 0)
      (CoreMode.tokTable.getD j 0) (coreProgram.getD (j - 1) default) (CoreMode.ckT.getD j 0)
      (CoreMode.ckO.getD j 0) (CoreMode.ckF.getD j 0) (CoreMode.ckX.getD j 0) = true := by
  have hn : nFns - 900 ≤ 300 := by decide
  by_cases a1 : j < 300
  · exact sndOk_at sndOk_1 le_rfl h1 (by omega)
  by_cases a2 : j < 600
  · exact sndOk_at sndOk_300 (by omega) (by omega) a2
  by_cases a3 : j < 900
  · exact sndOk_at sndOk_600 (by omega) (by omega) a3
  exact sndOk_at sndOk_900 (by omega) (by omega) (by omega)

section

variable {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns)
include h1 h2

private theorem snd_parts : Nat.beq (ckFj j) (B2C.fsN j) = true ∧
    Nat.ble (ckXj j) (if (coreOf j).loop then B2C.tailN j else 0) = true ∧
    cellsOk (tokJ j ||| idxsMask (tmpsR (coreOf j).body)) (ckTj j) (ckFj j) (ckXj j) (certOf j).locs = true ∧
    Nat.beq (ckOj j) (onesOf (B2C.plumbOf j).stat) = true := by
  have h := sndFn_all h1 h2
  have ec : ∀ {α : Type} (l : List α) (n : ℕ) (d : α), l.getD n d = listElementOrDefault l n d :=
    fun l n d => (elem_getD d l n).symm
  simp only [sndFn, Bool.and_eq_true, ec] at h
  obtain ⟨⟨⟨hF, hX⟩, hT⟩, hO⟩ := h
  have hfs : (bif Nat.beq j 1 then B2C.mainFrame else max 2 (listElementOrDefault Data.frameSizes j 0)) =
      B2C.fsN j := by
    unfold B2C.fsN fsAt; rw [ec]
  rw [hfs] at hF
  have hF' := Nat.eq_of_beq_eq_true hF
  refine ⟨hF, ?_, ?_, hO⟩
  · show Nat.ble (ckXj j) _ = true
    unfold ckXj coreOf B2C.tailN B2C.envEnd certOf
    rw [← hF']
    generalize listElementOrDefault Data.certs j default = c at hX ⊢
    obtain ⟨⟨⟩⟩ := c
    exact hX
  · unfold tokJ ckTj ckFj ckXj coreOf certOf
    generalize listElementOrDefault Data.certs j default = c at hT ⊢
    obtain ⟨⟨⟩⟩ := c
    exact hT

/-- **The frame size of the tables is the function's.** -/
theorem ckF_eq : ckFj j = B2C.fsN j := Nat.eq_of_beq_eq_true (snd_parts h1 h2).1

/-- **Only a loop helper names its next frame**, within its tail. -/
theorem ckX_le : ckXj j ≤ if (coreOf j).loop then B2C.tailN j else 0 := Nat.le_of_ble_eq_true (snd_parts h1 h2).2.1

end

theorem testBit_idxsMask {i : ℕ} : ∀ {l : List ℕ}, i ∈ l → Nat.testBit (idxsMask l) i = true
  | k :: l, h => by
    show Nat.testBit (idxsMask l ||| 1 <<< k) i = true
    rw [Nat.testBit_or, Nat.one_shiftLeft, Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr (Nat.testBit_two_pow_self)
    · exact Or.inl (testBit_idxsMask h)

/-- `cellsOk` from index `i0`: each value of the mask from it at its cell. -/
private theorem cellsOk_go {M T F X : ℕ} : ∀ (locs : List ℕ) (i0 : ℕ),
    List.rec (motive := fun _ => ℕ → Bool) (fun i => Nat.beq (M >>> i) 0 || cellOk T F X 0)
      (fun c _ r i => (!bitK M i || cellOk T F X c) && nseq (Nat.succ i) r) locs i0 = true →
    ∀ k, Nat.testBit M (i0 + k) = true → cellOk T F X (locs.getD k 0) = true
  | [], i0, h, k, hk => by
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · have : Nat.testBit (M >>> i0) k = true := by rw [Nat.testBit_shiftRight]; exact hk
      rw [Nat.eq_of_beq_eq_true h, Nat.zero_testBit] at this
      cases this
    · simpa using h
  | c :: locs, i0, h, k, hk => by
    have h' : ((!bitK M i0 || cellOk T F X c) && nseq (Nat.succ i0) (List.rec (motive := fun _ => ℕ → Bool)
        (fun i => Nat.beq (M >>> i) 0 || cellOk T F X 0)
        (fun c _ r i => (!bitK M i || cellOk T F X c) && nseq (Nat.succ i) r) locs)) = true := h
    rw [nseq_eq, Bool.and_eq_true] at h'
    have h := h'
    cases k with
    | zero =>
      simp only [Nat.add_zero] at hk
      simpa [bitK_eq, hk] using h.1
    | succ k =>
      have := cellsOk_go locs (i0 + 1) h.2 k (by rw [show i0 + 1 + k = i0 + (k + 1) by omega]; exact hk)
      simpa using this

theorem cellsOk_spec {M T F X : ℕ} {locs : List ℕ} (h : cellsOk M T F X locs = true) {i : ℕ}
    (hi : Nat.testBit M i = true) : cellOk T F X (locs.getD i 0) = true :=
  cellsOk_go locs 0 h i (by rw [Nat.zero_add]; exact hi)

theorem onesOf_mem {o : ℕ} : ∀ {stat : List (ℕ × B2C.PC)}, Nat.testBit (onesOf stat) o = true →
    (o, B2C.PC.k 1 0) ∈ stat
  | [], h => by simp [onesOf] at h
  | q :: stat, h => by
    change Nat.testBit (onesOf stat ||| match q.2 with
      | .k a b => if Nat.beq a 1 && Nat.beq b 0 then 1 <<< q.1 else 0
      | .fpg _ => 0) o = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (onesOf_mem h)
    · obtain ⟨q1, q2⟩ := q
      cases q2 with
      | k a b =>
        simp only at h
        split_ifs at h with hab
        · simp only [Bool.and_eq_true] at hab
          rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
          obtain rfl := Nat.eq_of_beq_eq_true hab.1
          obtain rfl := Nat.eq_of_beq_eq_true hab.2
          obtain rfl : q1 = o := of_decide_eq_true h
          exact List.mem_cons_self
        · simp at h
      | fpg e => simp at h

section

variable {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns)
include h1 h2

/-- **A token value's or a temporary's cell may hold a token word**, and a loop helper's next frame's. -/
theorem ckT_val {v : V}
    (hv : Nat.testBit (tokJ j) v.idx = true ∨ v ∈ Stmt.tmpsList (coreOf j).body) :
    Nat.testBit (ckTj j) (B2C.cellJ j v) = true ∧
      (ckXj j ≠ 0 → Nat.testBit (ckTj j) (ckFj j + B2C.cellJ j v) = true) := by
  have hM : Nat.testBit (tokJ j ||| idxsMask (tmpsR (coreOf j).body)) v.idx = true := by
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases hv with hv | hv
    · exact Or.inl hv
    · exact Or.inr (testBit_idxsMask (by rw [tmpsR_eq]; exact List.mem_map_of_mem hv))
  have := cellsOk_spec (snd_parts h1 h2).2.2.1 hM
  simp only [cellOk, bitK_eq, Bool.and_eq_true, Bool.or_eq_true] at this
  exact ⟨this.1, fun hx => this.2.resolve_left fun h => hx (Nat.eq_of_beq_eq_true h)⟩

/-- **A cell of the table's ones holds `1`** in the function's fixed cells. -/
theorem ckO_stat {o : ℕ} (h : Nat.testBit (ckOj j) o = true) : (o, B2C.PC.k 1 0) ∈ (B2C.plumbOf j).stat := by
  rw [Nat.eq_of_beq_eq_true (snd_parts h1 h2).2.2.2] at h
  exact onesOf_mem h

end

end

end LeanVM.Guest.EndExec
