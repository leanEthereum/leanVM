module

public import Elf.Arm.ByteMachine

/-!
# Matching is sound

`armInstrMatches expected decoded pc lookup` implies that `expected` and `relativize pc decoded` have
the same Kraken semantics at `pc`, under labels that agree with `lookup`
(`armInstrMatches_sound`). `matchArmProgram` accepting a byte slice implies that at each
instruction's address the bytes decode to an instruction that matches the program's
(`matchArmProgram_sound`).
-/

namespace NativeRustcArm.ByteMachine

open NativeRustc.Binary.Arm NativeRustc.Binary.Elf64

/-! ## What `decodeArmWord` returns mentions no label -/

private theorem ite_ok {ε α : Type} {c : Prop} [Decidable c] {a b : Except ε α} {P : α → Prop}
    (ha : ∀ i, a = .ok i → P i) (hb : ∀ i, b = .ok i → P i) :
    ∀ i, (if c then a else b) = .ok i → P i := by
  intro i h
  split at h
  · exact ha i h
  · exact hb i h

private theorem err_ok {ε α : Type} {e : ε} {P : α → Prop} :
    ∀ i, (Except.error e : Except ε α) = .ok i → P i := by
  intro i h
  cases h

private theorem ok_ok {ε α : Type} {x : α} {P : α → Prop} (h : P x) :
    ∀ i, (Except.ok x : Except ε α) = .ok i → P i := by
  intro i h'
  cases h'
  exact h

/-- Every instruction that `decodeArmWord` returns, in the form the byte machine runs, has
semantics that reads no label. -/
public theorem relativize_decodeArmWord_labelIndep (pc : Nat) (w : UInt32) :
    ∀ i, decodeArmWord pc w = .ok i → LabelIndep (relativize pc i) := by
  unfold decodeArmWord
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  repeat' first
    | exact err_ok
    | apply ite_ok
    | (apply ok_ok; intro L1 L2 s p next jmp; rfl)
    | split

/-! ## Constant expressions -/

private theorem ofInt_toInt (x : Int64) : BitVec.ofInt 64 x.toInt = x.toBitVec := by
  rw [← Int64.toInt_toBitVec, BitVec.ofInt_toInt]

private theorem ofNat_toNat (b : BitVec 64) : Int64.ofNat b.toNat = Int64.ofBitVec b := by
  apply Int64.toBitVec_inj.mp
  simp

private theorem and_fff (b : BitVec 64) : (b &&& 4095#64).toNat = b.toNat % 4096 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 12

private theorem evalArmConst_sound {L : Labels} {lookup : Label → Option Nat}
    (hL : LabelsAgree L lookup) (pc : Nat) :
    ∀ (e : ConstExpr) (v : Int64), evalArmConst pc lookup e = some v →
      @ConstExpr.interp L e (instrRange pc) = v := by
  intro e
  induction e with
  | label l =>
    intro v h
    simp only [evalArmConst, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact hL l a ha
  | int64 i => intro v h; simpa [evalArmConst, ConstExpr.interp] using h
  | before_current_instruction =>
    intro v h; simpa [evalArmConst, ConstExpr.interp, instrRange] using h
  | after_current_instruction =>
    intro v h
    simp only [evalArmConst, Option.some.injEq] at h
    subst h
    simp [ConstExpr.interp, instrRange]
  | add a b iha ihb =>
    intro v h
    cases ha : evalArmConst pc lookup a with
    | none => simp [evalArmConst, ha] at h
    | some x =>
      cases hb : evalArmConst pc lookup b with
      | none => simp [evalArmConst, ha, hb] at h
      | some y =>
        simp only [evalArmConst, ha, hb, bind, Option.bind, pure, Option.some.injEq] at h
        simp [ConstExpr.interp, iha x ha, ihb y hb, h]
  | sub a b iha ihb =>
    intro v h
    cases ha : evalArmConst pc lookup a with
    | none => simp [evalArmConst, ha] at h
    | some x =>
      cases hb : evalArmConst pc lookup b with
      | none => simp [evalArmConst, ha, hb] at h
      | some y =>
        simp only [evalArmConst, ha, hb, bind, Option.bind, pure, Option.some.injEq] at h
        simp [ConstExpr.interp, iha x ha, ihb y hb, h]
  | pg_hi21 e ih =>
    intro v h
    cases he : evalArmConst pc lookup e with
    | none => simp [evalArmConst, he] at h
    | some x =>
      simp only [evalArmConst, he, bind, Option.bind, pure, Option.some.injEq] at h
      subst h
      simp only [ConstExpr.interp, ih x he]
      rw [ofInt_toInt, ofNat_toNat]
  | lo12 e ih =>
    intro v h
    cases he : evalArmConst pc lookup e with
    | none => simp [evalArmConst, he] at h
    | some x =>
      simp only [evalArmConst, he, bind, Option.bind, pure, Option.some.injEq] at h
      subst h
      simp only [ConstExpr.interp, ih x he]
      rw [ofInt_toInt, and_fff]

private theorem evalArmConst_isSome {lookup : Label → Option Nat} (pc : Nat) :
    ∀ e : ConstExpr, armConstIsExternal (fun _ => false) e = true →
      (evalArmConst pc lookup e).isSome = true := by
  intro e
  induction e with
  | label l => intro h; simp [armConstIsExternal] at h
  | int64 i => intro _; rfl
  | before_current_instruction => intro _; rfl
  | after_current_instruction => intro _; rfl
  | add a b iha ihb =>
    intro h
    simp only [armConstIsExternal, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (iha h.1)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (ihb h.2)
    simp [evalArmConst, hx, hy]
  | sub a b iha ihb =>
    intro h
    simp only [armConstIsExternal, Bool.and_eq_true] at h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (iha h.1)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (ihb h.2)
    simp [evalArmConst, hx, hy]
  | pg_hi21 e ih =>
    intro h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (ih (by simpa [armConstIsExternal] using h))
    simp [evalArmConst, hx]
  | lo12 e ih =>
    intro h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (ih (by simpa [armConstIsExternal] using h))
    simp [evalArmConst, hx]

/-- The check `armInstrMatches` makes of an expression against a decoded value, with no label
allowed to stay unresolved: the expression evaluates to the value. -/
private theorem checkExpr_sound {L : Labels} {lookup : Label → Option Nat}
    (hL : LabelsAgree L lookup) {pc : Nat} {e : ConstExpr} {v : Int64}
    (h : (match evalArmConst pc lookup e with
      | some v1 => v1 == v
      | none => armConstIsExternal (fun _ => false) e) = true) :
    @ConstExpr.interp L e (instrRange pc) = v := by
  cases he : evalArmConst pc lookup e with
  | some v1 =>
    rw [he] at h
    rw [evalArmConst_sound hL pc e v1 he]
    exact eq_of_beq h
  | none =>
    rw [he] at h
    have := evalArmConst_isSome (lookup := lookup) pc e h
    simp [he] at this

private theorem regOrZr_eq {w : RegWidth} {a b : RegOrZr w} (h : (a == b) = true) : a = b := by
  cases w <;> rcases a with ⟨x⟩ <;> rcases b with ⟨y⟩ <;> rcases x with r | _ <;>
    rcases y with r' | _ <;> (try cases r) <;> (try cases r') <;>
    first | rfl | exact absurd h (by decide)

private theorem regOrSp_eq {w : RegWidth} {a b : RegOrSp w} (h : (a == b) = true) : a = b := by
  cases w <;> rcases a with ⟨x⟩ <;> rcases b with ⟨y⟩ <;> rcases x with r | _ <;>
    rcases y with r' | _ <;> (try cases r) <;> (try cases r') <;>
    first | rfl | exact absurd h (by decide)

private theorem cond_eq {a b : CondCode} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem immShift_eq {a b : ImmShift} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem relTarget_of_symbolic (pc : Nat) {t : ConstExpr}
    (h : (match t with | .int64 _ => false | _ => true) = true) : relTarget pc t = t := by
  cases t <;> first | rfl | cases h

private theorem index_eq {a b : Option Index} (h : (a == b) = true) : a = b := by
  rcases a with _ | a <;> rcases b with _ | b <;> (try cases a) <;> (try cases b) <;>
    first | rfl | exact absurd h (by decide)

/-- An instruction with no literal PC-relative operand is the same in both forms. -/
private theorem relativize_of_symbolic (pc : Nat) {i : Instr}
    (h : symbolicOp i.operation = true) : relativize pc i = i := by
  rcases i with ⟨w, op⟩
  cases op <;> first
    | rfl
    | simp only [relativize, relOp, relTarget_of_symbolic pc h]

private theorem evalBranchTarget_of_symbolic {L : Labels} {t : ConstExpr} (p : Std.Rco Int64)
    (h : (match t with | .int64 _ => false | _ => true) = true) :
    @ConstExpr.evalBranchTarget L t p = @ConstExpr.interp L t p := by
  cases t <;> first | rfl | cases h

private theorem evalBranchTarget_rel {L : Labels} (pc : Nat) (t : Int64) :
    @ConstExpr.evalBranchTarget L (.int64 (t - .ofNat pc)) (instrRange pc) = t := by
  apply Int64.toBitVec_inj.mp
  simp only [ConstExpr.evalBranchTarget, instrRange, Int64.toBitVec_add, Int64.toBitVec_sub]
  bv_omega

private theorem adrVal_rel (pc : Nat) (t : Int64) :
    BitVec.ofInt 64 (Int64.toInt (instrRange pc).lower + Int64.toInt (t - .ofNat pc)) =
      t.toBitVec := by
  rw [BitVec.ofInt_add, ofInt_toInt, ofInt_toInt, Int64.toBitVec_sub]
  simp only [instrRange]
  bv_omega

/-- **Matching one instruction is sound.** If `armInstrMatches` accepts the decoded instruction
`decoded` for the program's instruction `expected` at `pc`, with no label allowed to stay
unresolved, and `expected` has no literal PC-relative operand, then `expected` and `decoded` (in the
form the byte machine runs) have the same Kraken semantics at `pc`, under any labels that agree with
`lookup`. -/
public theorem armInstrMatches_sound {L : Labels} {lookup : Label → Option Nat}
    (hL : LabelsAgree L lookup) {expected decoded : Instr} {pc : Nat}
    (hsym : symbolicOp expected.operation = true)
    (hm : armInstrMatches expected decoded pc lookup (fun _ => false) = true)
    (s : MachineData) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    @Instr.interp L expected s (instrRange pc) next jmp =
      @Instr.interp L (relativize pc decoded) s (instrRange pc) next jmp := by
  unfold armInstrMatches at hm
  simp only at hm
  split at hm
  · rename_i heq
    rw [← eq_of_beq heq, relativize_of_symbolic pc hsym]
  · split at hm
    · -- ADRP
      rename_i d1 e1 d2 page2 _
      simp only [Bool.and_eq_true] at hm
      obtain rfl := regOrZr_eq hm.1
      have hv := checkExpr_sound hL hm.2
      simp only [ConstExpr.interp, ofInt_toInt, ofNat_toNat] at hv
      cases e1 <;> first
        | (simp only [relativize, relOp, relTarget, Instr.interp, Operation.interp, adrVal_rel,
            ofInt_toInt, ← hv, Int64.toBitVec_ofBitVec, BitVec.and_assoc, BitVec.and_self]; done)
        | simp only [symbolicOp, Bool.false_eq_true] at hsym
    · -- ADR
      rename_i d1 e1 d2 v2 _
      simp only [Bool.and_eq_true] at hm
      obtain rfl := regOrZr_eq hm.1
      have hv := checkExpr_sound hL hm.2
      cases e1 <;> first
        | (simp only [relativize, relOp, relTarget, Instr.interp, Operation.interp, adrVal_rel,
            ofInt_toInt, hv]; done)
        | simp only [symbolicOp, Bool.false_eq_true] at hsym
    · -- B
      have hv := checkExpr_sound hL hm
      simp only [relativize, relOp, relTarget, Instr.interp, Operation.interp,
        evalBranchTarget_of_symbolic _ hsym, evalBranchTarget_rel, hv]
    · -- BL
      have hv := checkExpr_sound hL hm
      simp only [relativize, relOp, relTarget, Instr.interp, Operation.interp,
        evalBranchTarget_of_symbolic _ hsym, evalBranchTarget_rel, hv]
    · -- B.cond
      simp only [Bool.and_eq_true] at hm
      obtain rfl := cond_eq hm.1
      have hv := checkExpr_sound hL hm.2
      simp only [relativize, relOp, relTarget, Instr.interp, Operation.interp,
        evalBranchTarget_of_symbolic _ hsym, evalBranchTarget_rel, hv]
    · -- CBZ
      split at hm
      · rename_i hw
        subst hw
        simp only [Bool.and_eq_true] at hm
        obtain rfl := regOrZr_eq hm.1
        have hv := checkExpr_sound hL hm.2
        simp only [relativize, relOp, relTarget, Instr.interp, Operation.interp,
          evalBranchTarget_of_symbolic _ hsym, evalBranchTarget_rel, hv]
      · cases hm
    · -- CBNZ
      split at hm
      · rename_i hw
        subst hw
        simp only [Bool.and_eq_true] at hm
        obtain rfl := regOrZr_eq hm.1
        have hv := checkExpr_sound hL hm.2
        simp only [relativize, relOp, relTarget, Instr.interp, Operation.interp,
          evalBranchTarget_of_symbolic _ hsym, evalBranchTarget_rel, hv]
      · cases hm
    · -- TBZ
      split at hm
      · rename_i hw
        subst hw
        simp only [Bool.and_eq_true] at hm
        obtain rfl := regOrZr_eq hm.1.1
        obtain rfl := eq_of_beq hm.1.2
        have hv := checkExpr_sound hL hm.2
        simp only [relativize, relOp, relTarget, Instr.interp, Operation.interp,
          evalBranchTarget_of_symbolic _ hsym, evalBranchTarget_rel, hv]
      · cases hm
    · -- TBNZ
      split at hm
      · rename_i hw
        subst hw
        simp only [Bool.and_eq_true] at hm
        obtain rfl := regOrZr_eq hm.1.1
        obtain rfl := eq_of_beq hm.1.2
        have hv := checkExpr_sound hL hm.2
        simp only [relativize, relOp, relTarget, Instr.interp, Operation.interp,
          evalBranchTarget_of_symbolic _ hsym, evalBranchTarget_rel, hv]
      · cases hm
    · -- ADD (immediate)
      split at hm
      · rename_i hw
        subst hw
        simp only [Bool.and_eq_true] at hm
        obtain rfl := regOrSp_eq hm.1.1.1
        obtain rfl := regOrSp_eq hm.1.1.2
        obtain rfl := immShift_eq hm.1.2
        have hv := checkExpr_sound hL hm.2
        simp only [relativize, relOp, Instr.interp, Operation.interp, ExtOrImmReg.interp,
          ConstExpr.interp, hv]
      · cases hm
    · -- LDR (immediate offset)
      split at hm
      · rename_i hw
        subst hw
        simp only [Bool.and_eq_true] at hm
        obtain rfl := regOrZr_eq hm.1.1.1
        obtain rfl := regOrSp_eq hm.1.1.2
        obtain rfl := index_eq hm.1.2
        have hv := checkExpr_sound hL hm.2
        simp only [relativize, relOp, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
          AddrExpr.interpLoad, AddrExpr.eval, AddrExpr.checkSPAlignment, ConstExpr.interp, hv]
      · cases hm
    · -- LDRB (immediate offset)
      simp only [Bool.and_eq_true] at hm
      obtain rfl := regOrZr_eq hm.1.1.1
      obtain rfl := regOrSp_eq hm.1.1.2
      obtain rfl := index_eq hm.1.2
      have hv := checkExpr_sound hL hm.2
      simp only [relativize, relOp, Instr.interp, Operation.interp, AddrExpr.interpLoad,
        AddrExpr.eval, AddrExpr.checkSPAlignment, ConstExpr.interp, hv]
    · cases hm

/-! ## The matching loop -/

private def cnt (n : Nat) (d : Directive) : Nat :=
  match d with
  | .instr _ => n + 1
  | _ => n

private theorem count_eq (ds : Program) : countArmInstrs ds = ds.foldl cnt 0 := rfl

private theorem foldl_cnt (ds : Program) (n : Nat) : ds.foldl cnt n = n + ds.foldl cnt 0 := by
  induction ds generalizing n with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (cnt 0 d)]
    cases d <;> simp only [cnt] <;> omega

private theorem count_instr (e : Instr) (ds : Program) :
    countArmInstrs (.instr e :: ds) = countArmInstrs ds + 1 := by
  simp only [count_eq, List.foldl_cons, cnt]
  rw [foldl_cnt]
  omega

private theorem count_label (l : Label) (ds : Program) :
    countArmInstrs (.label l :: ds) = countArmInstrs ds := by
  simp only [count_eq, List.foldl_cons, cnt]

private theorem count_append (a : Program) (d : Directive) :
    countArmInstrs (a ++ [d]) = countArmInstrs a + cnt 0 d := by
  simp only [count_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases d <;> simp only [cnt] <;> omega

/-- An instruction is four bytes of code. -/
public theorem codeOffset_succ_instr {prog : Program} {j : Nat} {e : Instr}
    (h : prog[j]? = some (.instr e)) : codeOffset prog (j + 1) = codeOffset prog j + 4 := by
  obtain ⟨hj, hd⟩ := List.getElem?_eq_some_iff.mp h
  simp only [codeOffset, List.take_succ_eq_append_getElem hj, count_append, hd, cnt]
  omega

/-- A label is no code. -/
public theorem codeOffset_succ_label {prog : Program} {j : Nat} {l : Label}
    (h : prog[j]? = some (.label l)) : codeOffset prog (j + 1) = codeOffset prog j := by
  obtain ⟨hj, hd⟩ := List.getElem?_eq_some_iff.mp h
  simp only [codeOffset, List.take_succ_eq_append_getElem hj, count_append, hd, cnt]
  omega

public theorem codeOffset_zero (prog : Program) : codeOffset prog 0 = 0 := rfl

public theorem codeOffset_cons_label (l : Label) (ds : Program) (j : Nat) :
    codeOffset (.label l :: ds) (j + 1) = codeOffset ds j := by
  simp only [codeOffset, List.take_succ_cons, count_label]

public theorem codeOffset_cons_instr (e : Instr) (ds : Program) (j : Nat) :
    codeOffset (.instr e :: ds) (j + 1) = codeOffset ds j + 4 := by
  simp only [codeOffset, List.take_succ_cons, count_instr]
  omega

/-- The code before a directive is part of the program's code. -/
public theorem codeOffset_le {prog : Program} (j : Nat) :
    codeOffset prog j ≤ countArmInstrs prog * 4 := by
  have h : ∀ (a b : Program), countArmInstrs a ≤ countArmInstrs (a ++ b) := by
    intro a b
    simp only [count_eq, List.foldl_append]
    rw [foldl_cnt b]
    omega
  have := h (prog.take j) (prog.drop j)
  rw [List.take_append_drop] at this
  simp only [codeOffset]
  omega

set_option hygiene false in
/-- Closes `go_instr` once the loop is unfolded at an instruction: the word is read, decoded and
matched, or the loop has failed. -/
local macro "go_instr_fin" : tactic => `(tactic|
  (simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
   cases hw : readU32LE bytes off with
   | none => simp only [hw] at h; cases h
   | some w =>
     cases hd : decodeArmWord (vaddr + off) w with
     | error err => simp only [hw, hd] at h; cases h
     | ok dec =>
       simp only [hw, hd] at h
       by_cases hm : armInstrMatches e dec (vaddr + off) lookup allowExt = true
       · exact ⟨w, dec, rfl, hd, hm, by simpa [hm] using h⟩
       · simp [hm] at h))

/-- One instruction of the loop: its word is read, decoded and matched, and the loop goes on four
bytes further. -/
private theorem go_instr {bytes : ByteArray} {vaddr : Nat} {lookup : Label → Option Nat}
    {allowExt : Label → Bool} {off idx : Nat} {e : Instr} {ds : Program}
    (h : matchArmProgram.go bytes vaddr lookup allowExt false off idx (.instr e :: ds) = .ok ()) :
    ∃ w dec, readU32LE bytes off = some w ∧ decodeArmWord (vaddr + off) w = .ok dec ∧
      armInstrMatches e dec (vaddr + off) lookup allowExt = true ∧
      matchArmProgram.go bytes vaddr lookup allowExt false (off + 4) (idx + 1) ds = .ok () := by
  rcases ds with _ | ⟨d, ds'⟩
  · rw [matchArmProgram.go] at h
    · go_instr_fin
    · intro e2 ds' hc
      cases hc
  · cases d with
    | instr e2 =>
      rw [matchArmProgram.go] at h
      go_instr_fin
    | label l =>
      rw [matchArmProgram.go] at h
      · go_instr_fin
      · intro e2 ds' hc
        cases hc
    | byteArray bs =>
      rw [matchArmProgram.go] at h
      · go_instr_fin
      · intro e2 ds' hc
        cases hc
    | word n c =>
      rw [matchArmProgram.go] at h
      · go_instr_fin
      · intro e2 ds' hc
        cases hc

private theorem go_sound {bytes : ByteArray} {vaddr : Nat} {lookup : Label → Option Nat}
    {allowExt : Label → Bool} :
    ∀ (ds : Program) (off idx : Nat),
      matchArmProgram.go bytes vaddr lookup allowExt false off idx ds = .ok () →
      (∀ d ∈ ds, IsCode d) ∧
      ∀ j e, ds[j]? = some (.instr e) →
        ∃ w dec, readU32LE bytes (off + codeOffset ds j) = some w ∧
          decodeArmWord (vaddr + (off + codeOffset ds j)) w = .ok dec ∧
          armInstrMatches e dec (vaddr + (off + codeOffset ds j)) lookup allowExt = true := by
  intro ds
  induction ds with
  | nil => intro off idx _; exact ⟨fun d hd => (by cases hd), fun j e hj => (by simp at hj)⟩
  | cons d ds ih =>
    intro off idx h
    cases d with
    | label l =>
      rw [matchArmProgram.go] at h
      obtain ⟨hc, hi⟩ := ih off (idx + 1) h
      refine ⟨fun d hd => ?_, fun j e hj => ?_⟩
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact .inl ⟨l, rfl⟩
        · exact hc d hd
      · cases j with
        | zero => simp at hj
        | succ j =>
          have := hi j e (by simpa using hj)
          simpa only [codeOffset, List.take_succ_cons, count_label] using this
    | instr e0 =>
      obtain ⟨w, dec, hw, hd, hm, hrest⟩ := go_instr h
      obtain ⟨hc, hi⟩ := ih (off + 4) (idx + 1) hrest
      refine ⟨fun d hd => ?_, fun j e hj => ?_⟩
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact .inr ⟨e0, rfl⟩
        · exact hc d hd
      · cases j with
        | zero =>
          obtain rfl : e0 = e := by simpa using hj
          exact ⟨w, dec, by simpa [codeOffset, countArmInstrs] using hw,
            by simpa [codeOffset, countArmInstrs] using hd,
            by simpa [codeOffset, countArmInstrs] using hm⟩
        | succ j =>
          have := hi j e (by simpa using hj)
          have hoff : off + codeOffset (.instr e0 :: ds) (j + 1) = off + 4 + codeOffset ds j := by
            simp only [codeOffset, List.take_succ_cons, count_instr]
            omega
          rw [hoff]
          exact this
    | byteArray bs =>
      rw [matchArmProgram.go] at h
      · cases h
      all_goals (intros; contradiction)
    | word n c =>
      rw [matchArmProgram.go] at h
      · cases h
      all_goals (intros; contradiction)

/-- **Matching a program is sound.** If `matchArmProgram` accepts the bytes `bytes` at address
`vaddr` for the program `prog` (with no relaxed `ADRP` pair, and `allowExt` for the labels that may
stay unresolved), then `bytes` is four bytes for each instruction of `prog`, `prog` holds only
labels and instructions, and at each instruction's address the word in `bytes` decodes to an
instruction that `armInstrMatches` accepts for it. -/
public theorem matchArmProgram_sound {bytes : ByteArray} {vaddr : Nat} {prog : Program}
    {lookup : Label → Option Nat} {allowExt : Label → Bool}
    (hok : matchArmProgram bytes vaddr prog lookup allowExt false = .ok ()) :
    bytes.size = countArmInstrs prog * 4 ∧ (∀ d ∈ prog, IsCode d) ∧
    ∀ j e, prog[j]? = some (.instr e) →
      ∃ w dec, readU32LE bytes (codeOffset prog j) = some w ∧
        decodeArmWord (vaddr + codeOffset prog j) w = .ok dec ∧
        armInstrMatches e dec (vaddr + codeOffset prog j) lookup allowExt = true := by
  unfold matchArmProgram at hok
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
  split at hok
  · cases hok
  · rename_i hsz
    obtain ⟨hc, hi⟩ := go_sound prog 0 0 hok
    refine ⟨by simpa using hsz, hc, fun j e hj => ?_⟩
    simpa using hi j e hj

/-- **Stage 1.** If `matchArmProgram` accepts the bytes `bytes` at address `vaddr` for the program
`prog`, with no label left unresolved and no relaxed `ADRP` pair, and no PC-relative instruction of
`prog` has a literal operand, then at each instruction's address the word in `bytes` decodes to an
instruction that the byte machine runs with the semantics the program's instruction has under any
labels `L` that agree with `lookup`. -/
public theorem matchArmProgram_interp {L : Labels} {bytes : ByteArray} {vaddr : Nat}
    {prog : Program} {lookup : Label → Option Nat} (hL : LabelsAgree L lookup)
    (hsym : symbolicTargets prog = true)
    (hok : matchArmProgram bytes vaddr prog lookup (fun _ => false) false = .ok ())
    {j : Nat} {e : Instr} (hj : prog[j]? = some (.instr e)) :
    ∃ w dec, readU32LE bytes (codeOffset prog j) = some w ∧
      decodeArmWord (vaddr + codeOffset prog j) w = .ok dec ∧
      ∀ s next jmp, @Instr.interp L e s (instrRange (vaddr + codeOffset prog j)) next jmp =
        @Instr.interp noLabels (relativize (vaddr + codeOffset prog j) dec) s
          (instrRange (vaddr + codeOffset prog j)) next jmp := by
  obtain ⟨w, dec, hw, hd, hm⟩ := (matchArmProgram_sound hok).2.2 j e hj
  have hse : symbolicOp e.operation = true :=
    List.all_eq_true.mp hsym _ (List.mem_of_getElem? hj)
  refine ⟨w, dec, hw, hd, fun s next jmp => ?_⟩
  rw [armInstrMatches_sound hL hse hm]
  exact relativize_decodeArmWord_labelIndep _ w dec hd L noLabels s _ next jmp

/-! ## A matcher the kernel can run

`matchArmProgram.go` recurses on `.instr expected2 :: ds`, which is not a subterm of its argument,
so Lean compiles it by well-founded recursion and the kernel cannot evaluate it. `matchArmStrict` is
the same check for the case the theorems here cover (no label left unresolved, no relaxed `ADRP`
pair), by structural recursion. `matchArmStrict_iff` proves that it accepts exactly what
`matchArmProgram` accepts in that case. `matchArmProgram` is unchanged. -/

/-- The loop of `matchArmStrict`. -/
@[expose] public def matchArmStrictGo (bytes : ByteArray) (vaddr : Nat)
    (lookup : Label → Option Nat) : Nat → Program → Bool
  | off, [] => off == bytes.size
  | off, .label _ :: ds => matchArmStrictGo bytes vaddr lookup off ds
  | off, .instr e :: ds =>
    match readU32LE bytes off with
    | some w =>
      match decodeArmWord (vaddr + off) w with
      | .ok dec =>
        armInstrMatches e dec (vaddr + off) lookup (fun _ => false) &&
          matchArmStrictGo bytes vaddr lookup (off + 4) ds
      | .error _ => false
    | none => false
  | _, _ :: _ => false

/-- `matchArmProgram` with no label left unresolved and no relaxed `ADRP` pair, as a `Bool` and by
structural recursion. -/
@[expose] public def matchArmStrict (bytes : ByteArray) (vaddr : Nat) (prog : Program)
    (lookup : Label → Option Nat) : Bool :=
  bytes.size == countArmInstrs prog * 4 && matchArmStrictGo bytes vaddr lookup 0 prog

/-- The converse of `go_instr`. -/
private theorem go_instr_mk {bytes : ByteArray} {vaddr : Nat} {lookup : Label → Option Nat}
    {allowExt : Label → Bool} {off idx : Nat} {e : Instr} {ds : Program} {w : UInt32} {dec : Instr}
    (hw : readU32LE bytes off = some w) (hd : decodeArmWord (vaddr + off) w = .ok dec)
    (hm : armInstrMatches e dec (vaddr + off) lookup allowExt = true)
    (hrest : matchArmProgram.go bytes vaddr lookup allowExt false (off + 4) (idx + 1) ds = .ok ()) :
    matchArmProgram.go bytes vaddr lookup allowExt false off idx (.instr e :: ds) = .ok () := by
  rcases ds with _ | ⟨d, ds'⟩
  · rw [matchArmProgram.go]
    · simp [bind, Except.bind, hw, hd, hm, hrest]
    · intro e2 ds' hc
      cases hc
  · cases d with
    | instr e2 =>
      rw [matchArmProgram.go]
      simp [bind, Except.bind, hw, hd, hm, hrest]
    | label l =>
      rw [matchArmProgram.go]
      · simp [bind, Except.bind, hw, hd, hm, hrest]
      · intro e2 ds' hc
        cases hc
    | byteArray bs =>
      rw [matchArmProgram.go]
      · simp [bind, Except.bind, hw, hd, hm, hrest]
      · intro e2 ds' hc
        cases hc
    | word n c =>
      rw [matchArmProgram.go]
      · simp [bind, Except.bind, hw, hd, hm, hrest]
      · intro e2 ds' hc
        cases hc

private theorem strictGo_iff {bytes : ByteArray} {vaddr : Nat} {lookup : Label → Option Nat} :
    ∀ (ds : Program) (off idx : Nat),
      matchArmStrictGo bytes vaddr lookup off ds = true ↔
        matchArmProgram.go bytes vaddr lookup (fun _ => false) false off idx ds = .ok () := by
  intro ds
  induction ds with
  | nil =>
    intro off idx
    rw [matchArmProgram.go]
    simp only [matchArmStrictGo]
    split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  | cons d ds ih =>
    intro off idx
    cases d with
    | label l =>
      rw [matchArmProgram.go]
      exact ih off (idx + 1)
    | instr e =>
      constructor
      · intro h
        simp only [matchArmStrictGo] at h
        cases hw : readU32LE bytes off with
        | none => simp [hw] at h
        | some w =>
          cases hd : decodeArmWord (vaddr + off) w with
          | error err => simp [hw, hd] at h
          | ok dec =>
            simp only [hw, hd, Bool.and_eq_true] at h
            exact go_instr_mk hw hd h.1 ((ih (off + 4) (idx + 1)).mp h.2)
      · intro h
        obtain ⟨w, dec, hw, hd, hm, hrest⟩ := go_instr h
        simp only [matchArmStrictGo, hw, hd, hm, Bool.true_and]
        exact (ih (off + 4) (idx + 1)).mpr hrest
    | byteArray bs =>
      rw [matchArmProgram.go]
      · simp [matchArmStrictGo, throw, throwThe, MonadExceptOf.throw]
      all_goals (intros; contradiction)
    | word n c =>
      rw [matchArmProgram.go]
      · simp [matchArmStrictGo, throw, throwThe, MonadExceptOf.throw]
      all_goals (intros; contradiction)

/-- **`matchArmStrict` is `matchArmProgram`** with no label left unresolved and no relaxed `ADRP`
pair: each accepts exactly what the other accepts. -/
public theorem matchArmStrict_iff {bytes : ByteArray} {vaddr : Nat} {prog : Program}
    {lookup : Label → Option Nat} :
    matchArmStrict bytes vaddr prog lookup = true ↔
      matchArmProgram bytes vaddr prog lookup (fun _ => false) false = .ok () := by
  unfold matchArmStrict matchArmProgram
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Bool.and_eq_true,
    beq_iff_eq]
  split
  · rename_i hsz
    simp only [bne_iff_ne, ne_eq] at hsz
    simp [hsz]
  · rename_i hsz
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hsz
    simp only [hsz, true_and]
    exact strictGo_iff prog 0 0

/-! ## Matching in chunks

The kernel evaluates `matchArmStrict` on a whole function slowly and in much memory. A chunk is a
run of `n` directives of the program, matched at the byte offset its place in the program gives it.
`matchArmStrict_of_chunks` puts the chunks back together. -/

/-- `matchArmStrictGo` without the check that the bytes end where the program ends. -/
@[expose] public def matchArmPrefixGo (bytes : ByteArray) (vaddr : Nat)
    (lookup : Label → Option Nat) : Nat → Program → Bool
  | _, [] => true
  | off, .label _ :: ds => matchArmPrefixGo bytes vaddr lookup off ds
  | off, .instr e :: ds =>
    match readU32LE bytes off with
    | some w =>
      match decodeArmWord (vaddr + off) w with
      | .ok dec =>
        armInstrMatches e dec (vaddr + off) lookup (fun _ => false) &&
          matchArmPrefixGo bytes vaddr lookup (off + 4) ds
      | .error _ => false
    | none => false
  | _, _ :: _ => false

/-- Chunk `k` of `prog` in chunks of `n` directives matches the bytes at its offset. -/
@[expose] public def matchArmChunk (bytes : ByteArray) (vaddr : Nat) (prog : Program)
    (lookup : Label → Option Nat) (n k : Nat) : Bool :=
  matchArmPrefixGo bytes vaddr lookup (4 * countArmInstrs (prog.take (k * n)))
    ((prog.drop (k * n)).take n)

private theorem count_app (a b : Program) :
    countArmInstrs (a ++ b) = countArmInstrs a + countArmInstrs b := by
  simp only [count_eq, List.foldl_append]
  rw [foldl_cnt]

private theorem strictGo_append {bytes : ByteArray} {vaddr : Nat} {lookup : Label → Option Nat} :
    ∀ (xs ys : Program) (off : Nat),
      matchArmPrefixGo bytes vaddr lookup off xs = true →
      matchArmStrictGo bytes vaddr lookup (off + 4 * countArmInstrs xs) ys = true →
      matchArmStrictGo bytes vaddr lookup off (xs ++ ys) = true := by
  intro xs
  induction xs with
  | nil =>
    intro ys off _ h
    simpa [count_eq] using h
  | cons d xs ih =>
    intro ys off hp h
    cases d with
    | label l =>
      rw [count_label] at h
      simp only [matchArmPrefixGo] at hp
      simp only [List.cons_append, matchArmStrictGo]
      exact ih ys off hp h
    | instr e =>
      rw [count_instr] at h
      simp only [matchArmPrefixGo] at hp
      simp only [List.cons_append, matchArmStrictGo]
      cases hw : readU32LE bytes off with
      | none => simp [hw] at hp
      | some w =>
        cases hd : decodeArmWord (vaddr + off) w with
        | error err => simp [hw, hd] at hp
        | ok dec =>
          simp only [hw, hd, Bool.and_eq_true] at hp ⊢
          refine ⟨hp.1, ih ys (off + 4) hp.2 ?_⟩
          rw [show off + 4 + 4 * countArmInstrs xs = off + 4 * (countArmInstrs xs + 1) by omega]
          exact h
    | byteArray bs => simp [matchArmPrefixGo] at hp
    | word n c => simp [matchArmPrefixGo] at hp

private theorem strictGo_chunks {bytes : ByteArray} {vaddr : Nat} {prog : Program}
    {lookup : Label → Option Nat} (n : Nat) (hsz : bytes.size = countArmInstrs prog * 4) :
    ∀ (m j : Nat),
      (∀ k, k < m → matchArmChunk bytes vaddr prog lookup n (j + k) = true) →
      prog.length ≤ (j + m) * n →
      matchArmStrictGo bytes vaddr lookup (4 * countArmInstrs (prog.take (j * n)))
        (prog.drop (j * n)) = true := by
  intro m
  induction m with
  | zero =>
    intro j _ hlen
    rw [List.drop_eq_nil_of_le (by simpa using hlen), List.take_of_length_le (by simpa using hlen)]
    simp only [matchArmStrictGo, beq_iff_eq]
    omega
  | succ m ih =>
    intro j hch hlen
    have h0 := hch 0 (by omega)
    simp only [Nat.add_zero, matchArmChunk] at h0
    have hsplit : prog.drop (j * n) = (prog.drop (j * n)).take n ++ prog.drop ((j + 1) * n) := by
      rw [show (j + 1) * n = j * n + n by rw [Nat.succ_mul], ← List.drop_drop,
        List.take_append_drop]
    have htake : prog.take ((j + 1) * n) = prog.take (j * n) ++ (prog.drop (j * n)).take n := by
      rw [show (j + 1) * n = j * n + n by rw [Nat.succ_mul], List.take_add]
    rw [hsplit]
    refine strictGo_append _ _ _ h0 ?_
    have hrec := ih (j + 1) (fun k hk => by
      have := hch (k + 1) (by omega)
      rwa [show j + (k + 1) = j + 1 + k by omega] at this)
      (by rw [show j + 1 + m = j + (m + 1) by omega]; exact hlen)
    rw [htake, count_app, Nat.mul_add] at hrec
    exact hrec

/-- **Chunks make the whole.** If the bytes have the length of the program's instructions and each
of `m` chunks of `n` directives, which together cover the program, matches, then `matchArmStrict`
accepts. -/
public theorem matchArmStrict_of_chunks {bytes : ByteArray} {vaddr : Nat} {prog : Program}
    {lookup : Label → Option Nat} (n m : Nat) (hsz : bytes.size = countArmInstrs prog * 4)
    (hlen : prog.length ≤ m * n)
    (hch : ∀ k, k < m → matchArmChunk bytes vaddr prog lookup n k = true) :
    matchArmStrict bytes vaddr prog lookup = true := by
  have h := strictGo_chunks n hsz m 0 (fun k hk => by simpa using hch k hk) (by simpa using hlen)
  simp only [Nat.zero_mul, List.take_zero, List.drop_zero] at h
  simp only [matchArmStrict, Bool.and_eq_true, beq_iff_eq]
  exact ⟨hsz, by simpa [count_eq] using h⟩

end NativeRustcArm.ByteMachine
