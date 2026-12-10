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

/-- An instruction whose semantics reads no label. -/
@[expose] public def LabelIndep (i : Instr) : Prop :=
  ∀ (L1 L2 : Labels) s p next jmp,
    @Instr.interp L1 i s p next jmp = @Instr.interp L2 i s p next jmp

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

/-- The labels `L` give each label the address `lookup` gives it. -/
@[expose] public def LabelsAgree (L : Labels) (lookup : Label → Option Nat) : Prop :=
  ∀ l a, lookup l = some a → L.label l = Int64.ofNat a

/-- The address range of the instruction at `pc`, as Kraken's semantics takes it. -/
@[expose] public def instrRange (pc : Nat) : Std.Rco Int64 := ⟨.ofNat pc, .ofNat pc + 4⟩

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

/-- The number of code bytes before directive `j` of a program: four for each instruction. -/
@[expose] public def codeOffset (prog : Program) (j : Nat) : Nat := countArmInstrs (prog.take j) * 4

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

/-- A directive of a code section: a label or an instruction. -/
@[expose] public def IsCode (d : Directive) : Prop := (∃ l, d = .label l) ∨ ∃ i, d = .instr i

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

end NativeRustcArm.ByteMachine
