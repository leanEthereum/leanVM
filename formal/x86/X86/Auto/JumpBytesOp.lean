module

public import X86.Auto.Jump
public import X86.Auto.BytesOp

/-!
# `isa::bytes::op` by `Jump.lean`: one decision for every case

The cases (`cases`): tags 0 to 5 (the jump table, `jumpTo`), for tags 3 and 5 the enum's index below 3 (the byte table)
or not, a tag past the table (6). The record's case is `caseOf`. One kernel decision (`allOk`) walks every case and
checks each leaf (`leafOk`): a `ret` writing `Some` (`someOk`, the case's model checks `okA` among the leaf's
conditions) or `None` (the tag byte 255, one of `okA` negated), or refuted by the case's conditions (`asm`). The entry
(`BytesOp.entry`) and the result's meaning (`BytesOp.retSome`, `retNone`) are BytesOp's.
-/

namespace X86.Auto.JumpBytesOp

open X86 X86.Sym X86.Cfg X86.Code.F.Bytes_op_53f63224 X86.Pilot.IsaFrom X86.Pilot.FvPModel X86.Auto.BytesOp

@[expose] public section

/-- A case: the tag (6: past the table), for tags 3 and 5 the enum's index when below 3. -/
abbrev Case := Nat × Option Nat

def cases : List Case := [(0, none), (1, none), (2, none), (4, none), (3, some 0), (3, some 1), (3, some 2),
  (3, none), (5, some 0), (5, some 1), (5, some 2), (5, none), (6, none)]

/-- The enum's word: the mode (tag 3), the output cells (tag 5). -/
def vIdx (t : Nat) : Nat := if t = 3 then 4 else 11

def caseTX (t x : Nat) : Case :=
  if 6 ≤ t then (6, none) else if (t = 3 ∨ t = 5) ∧ x < 3 then (t, some x) else (t, none)

/-- The record's case. -/
def caseOf (w : List Nat) : Case := caseTX (w.getD 0 0) (w.getD (vIdx (w.getD 0 0)) 0)

/-- `w[j] > c` as the binary tests it. -/
def gt (w : Width) (j c : Nat) : SBool := gtLit w (.load 1 (4 * j) 4) c

def lt11 : SBool := .cmp .ult .W64 (.load 1 44 4) (.lit 3)

/-- What the case fixes: a tag past the table, an index past the byte table. -/
def asm : Case → List (SBool × Bool)
  | (3, none) => [(gt .W64 4 2, true)]
  | (5, none) => [(lt11, false)]
  | (6, _) => [(gt .W64 0 5, true)]
  | _ => []

/-- The model's checks (`opOk`) in the case, as the binary's compares. -/
def okA : Case → List (SBool × Bool)
  | (3, none) => [(gt .W64 4 2, false)]
  | (5, v) => [(gt .W32 9 1, false), (gt .W32 10 1, false)] ++ (if v.isNone then [(lt11, true)] else [])
  | (6, _) => [(gt .W64 0 5, false)]
  | _ => []

/-- `Some`'s bytes: the tag, the copied fields, the enum's index, the flags. -/
def someOk : Case → SState → Bool
  | (t, v), S => decide (t < 6) && byteIs S 0 t && copyOk2 S.mem 2 4 1 4 (nCp t) &&
      (match v with
        | some x => byteIs S 1 x
        | none => !(t == 3 || t == 5)) &&
      (t != 5 || flagIs S 2 (.cmp .eq .W32 (.load 1 (4 * 9) 4) (.lit 1)) &&
        flagIs S 3 (.cmp .eq .W32 (.load 1 (4 * 10) 4) (.lit 1)))

def retK (i : Case) (lf : Leaf) : Bool :=
  someOk i lf.S && condsSub (okA i) lf.conds || byteIs lf.S 0 255 && condsHit (okA i) lf.conds

def leafOk (i : Case) : Leaf → Bool := retOrNo 32 (cE i.1 i.2) [2] (asm i) (retK i)

def jtOf (i : Case) : List (Nat × Nat) := jumpTo code jumps (indJmpAt code) ((List.range 6).map tgtL) i.1

/-- **Every case's walk and leaves.** -/
theorem allOk : jumpAll code [] cases jtOf (fun i => cE i.1 i.2) leafOk = true := by decide +kernel

theorem caseTX_mem (t x : Nat) : caseTX t x ∈ cases := by
  unfold caseTX
  split
  · decide
  split
  · rename_i h
    obtain ⟨h | h, hx⟩ := h <;> subst h <;>
      rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;> decide
  · rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with h | h | h | h | h | h <;>
      subst h <;> decide

theorem caseTX_facts {t x t' : Nat} {v : Option Nat} (h : caseTX t x = (t', v)) :
    (t' < 6 → t = t') ∧ (t' = 6 → 6 ≤ t) ∧ (∀ y, v = some y → (t' = 3 ∨ t' = 5) ∧ x = y ∧ y < 3) ∧
      (v = none → t' = 3 ∨ t' = 5 → 3 ≤ x) := by
  unfold caseTX at h
  split at h
  · cases h
    exact ⟨fun h => by omega, fun _ => by omega, fun _ h => (nomatch h), fun _ h => by omega⟩
  split at h <;> cases h
  · rename_i h1 h2
    exact ⟨fun _ => rfl, fun _ => by omega, fun y hy => by cases hy; exact ⟨h2.1, rfl, h2.2⟩, fun h => (nomatch h)⟩
  · rename_i h1 h2
    exact ⟨fun _ => rfl, fun _ => by omega, fun _ h => (nomatch h), fun _ h => Nat.le_of_not_lt fun hx => h2 ⟨h, hx⟩⟩

section
variable [XHostV] {k : Nat} {m : MachineData}

theorem gt_eval (hpre : Pre m) {i : Case} {w : Width} (hw : w = .W32 ∨ w = .W64) {j c : Nat} (hj : j < 12)
    (hc : c < 2 ^ 32) : (gt w j c).eval (E k m i.1 i.2) = decide (c < (wl m).getD j 0) := by
  rw [wl_get hj]
  exact gtLit_eval hw (ldW hpre (by omega)) (u32_lt hpre (by omega)) hc

theorem lt11_eval (hpre : Pre m) {i : Case} : lt11.eval (E k m i.1 i.2) = decide ((wl m).getD 11 0 < 3) := by
  rw [wl_get (by decide)]
  exact ultLit_eval (.inr rfl) (ldW hpre (by decide)) (u32_lt hpre (by decide)) (by decide)

/-- **The case's meaning**: its fixed conditions hold, the model's checks are `okA`'s. -/
theorem sem (hpre : Pre m) {i : Case} (hi : caseOf (wl m) = i) :
    CondsOk (E k m i.1 i.2) (asm i) ∧ (opOk (wl m) = true ↔ CondsOk (E k m i.1 i.2) (okA i)) := by
  have hm := caseTX_mem ((wl m).getD 0 0) ((wl m).getD (vIdx ((wl m).getD 0 0)) 0)
  obtain ⟨f1, f2, f3, f4⟩ := caseTX_facts (t' := i.1) (v := i.2) hi
  rw [show caseTX _ _ = i from hi] at hm
  have g9 := gt_eval (k := k) (i := i) hpre (.inl rfl) (j := 9) (c := 1) (by decide) (by decide)
  have g10 := gt_eval (k := k) (i := i) hpre (.inl rfl) (j := 10) (c := 1) (by decide) (by decide)
  have g4 := gt_eval (k := k) (i := i) hpre (.inr rfl) (j := 4) (c := 2) (by decide) (by decide)
  have g0 := gt_eval (k := k) (i := i) hpre (.inr rfl) (j := 0) (c := 5) (by decide) (by decide)
  have u := lt11_eval (k := k) hpre (i := i)
  simp only [cases, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [asm, okA, CondsOk, AllOf, Option.isNone, vIdx, ite_true, List.nil_append,
      List.cons_append, g9, g10, g4, g0, u] at f1 f2 f3 f4 ⊢ <;>
    clear g9 g10 g4 g0 u <;> unfold opOk <;> split <;> simp_all [AllOf] <;> omega

/-- **A `ret` leaf of case `i`**: `Some` with the model's checks among its conditions, or `None`. -/
theorem retLeaf (hpre : Pre m) {i : Case} (hi : caseOf (wl m) = i)
    (hiff : opOk (wl m) = true ↔ CondsOk (E k m i.1 i.2) (okA i)) {lf : Leaf} (hr : retK i lf = true)
    {st' : MachineState} (hm : Match (E k m i.1 i.2) lf.S st'.data) (hc : CondsOk (E k m i.1 i.2) lf.conds)
    (hpc : st'.pc = X86.retOf m) (hsp : rspOf st'.data = rspOf m + 8#64) (h3 : Saved m st'.data)
    (h4 : SameOutside m.dmem st'.data.dmem (fun a => Foot m 32 [] ((cE i.1 i.2).H k (entryG m 32 labs) m) a ∨
      ∃ r ∈ [2], ∃ b n, ((cE i.1 i.2).regions (entryG m 32 labs))[r]? = some (b, n) ∧ InRange b n a)) :
    Ret m st' := by
  obtain ⟨t, v⟩ := i
  obtain ⟨f1, -, f3, -⟩ := caseTX_facts hi
  unfold retK at hr
  rcases Bool.or_eq_true_iff.mp hr with h | h <;> simp only [Bool.and_eq_true] at h
  · obtain ⟨hs, hsub⟩ := h
    simp only [someOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at hs
    obtain ⟨⟨⟨⟨ht6, hb0⟩, hcp⟩, hv⟩, hfl⟩ := hs
    have htag : (wl m).getD 0 0 = t := f1 ht6
    refine retSome hpre hm htag (hiff.mpr (condsSub_ok hsub hc)) hb0 hcp (fun h35 => ?_) (fun h5 => ?_) hpc hsp h3 h4
    · cases v with
      | none => simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv; omega
      | some x =>
        obtain ⟨-, hx, hx3⟩ := f3 x rfl
        rw [htag] at hx
        exact byte1 hm hx hx3 hv
    · subst h5
      cases v with
      | none => simp at hv
      | some x =>
        obtain ⟨a, b⟩ := hfl.resolve_left (fun h => h rfl)
        exact flags hpre hm a b
  · exact retNone hm (Bool.eq_false_iff.mpr fun hok => condsHit_false h.2 (hiff.mp hok) hc) h.1 hpc hsp h3 h4

/-- **The contract**: placed anywhere, `op(w)` is `Some(opOfW w)` when `opOk w`, else `None`. -/
theorem spec (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := fun m hpre => by
  obtain ⟨hasm, hiff⟩ := sem (k := k) hpre (i := caseOf (wl m)) rfl
  obtain ⟨f1, -, f3, -⟩ := caseTX_facts (t' := (caseOf (wl m)).1) (v := (caseOf (wl m)).2) rfl
  have hA := entry (k := k) hpre (t := (caseOf (wl m)).1) (v := (caseOf (wl m)).2)
    (fun h => tag_u32.symm.trans (f1 h)) fun x hx => by
      obtain ⟨h35, hx', -⟩ := f3 x hx
      rw [f1 (by omega)] at hx'
      rw [← hx', wl_get (by unfold vIdx; split <;> omega)]
      rcases h35 with h | h <;> rw [h] <;> rfl
  exact At2H.jumpCase hp allOk (i := caseOf (wl m)) (caseTX_mem _ _) hA fun lf hf st' hl =>
    leafRetOrNo hA hasm hf (fun hr st' hm hc h1 h2 h3 h4 => retLeaf hpre rfl hiff hr hm hc h1 h2 h3 h4) st' hl

/-- `isa::bytes::op` in the program: `X86.Pilot.bytesOp`'s statement. -/
theorem bytesOp (h : Host.prog = X86.Code.prog) :
    Spec (Host.addrOf X86.Code.F.Bytes_op_53f63224.offset) X86.Auto.BytesOp.Pre X86.Auto.BytesOp.Post :=
  spec (X86.Code.F.Bytes_op_53f63224.placed h)

end

end

end X86.Auto.JumpBytesOp
