/-
  LeanVM.Guest.CoreMode.CodeK

  The route's passes over a function's code (the frame walk's tables, the calls' jumps, the jump table's reads) in one
  walk of its chunks, for the kernel.
-/

module

public import LeanVM.Guest.CoreMode.LoopWin
public import LeanVM.Guest.CoreMode.FrameK
public import LeanVM.Guest.CoreMode.GhostK

/-!
# The code's passes, one walk

`tgtOk`, `jumpCallOk` at each instruction and `jtdOk` each walk the flattened code by structural recursion, with a
`match` on the instruction at every offset. `codeK` walks the code once, chunk by chunk: one dispatch on the instruction
(`codeStepK`) to a `JUMP`'s checks (`tgtJ`, `jumpCallOk`, the pending read's `jtdJ`) or a `DEREF`'s read (`pendOf`), the
offset a literal, the `DEREF` whose table jump comes next carried as a pending read. `codeGo` is the same walk over a
flat list (`codeK_eq`), which `codeGo_spec` relates to the three passes; `codeOkK` and `codeOkK_spec` are the checks
the route's generated certificates evaluate.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest.Core
open LeanVM.Semantics (DerefMode)

@[expose] public section

/-- A `DEREF`'s jump table read waiting for its `JUMP`: its cells. -/
abbrev Pend := Option (ℕ × ℕ × ℕ)

/-- `tgtGo`'s check of a `JUMP` at offset `i`. -/
noncomputable def tgtJ (Cf : CFun) (ml : List (ℕ × ℕ)) (i od of : ℕ) : Bool :=
  match Check.getF Cf.frame.tgt i with
  | none => !dspSite Cf.X od of
  | some k => bif dspSite Cf.X od of then dspJ Cf k od of else
      !Nat.beq od 0 && (Cf.X.pcAt od).isNone && (Cf.frame.calls.get k).isNone &&
      match Check.getF Cf.X.arms od, Cf.frame.arms.get k with
      | some a, some ts => armsCover Cf.X Cf.frame.entry ml a ts
      | _, _ => false

/-- `jtdGo`'s check of the `JUMP` after a jump table read `DEREF o1 o2 o3`. -/
noncomputable def jtdJ (Cf : CFun) (E : Mode.Env) (ml : List (ℕ × ℕ)) (dl : List (V × ℕ × List ℕ × List ℕ))
    (o1 o2 o3 oc od of : ℕ) : Bool :=
  Nat.beq od o3 && !Cf.X.zeroAt oc && (Cf.X.pcAt o3).isNone && !Nat.beq o3 0 &&
    match Check.getF Cf.X.arms o3 with
    | some a => ml.all fun p ↦ !Nat.beq p.1 a.1 || slotsIn E a.2 p.2
    | none => match Check.getF Cf.X.sites of with
      | some s => Nat.beq s.tgt o3 && dspRd Cf E dl s o1 o2
      | none => false

/-- A pending read's `JUMP` is the next instruction, and passes `jtdJ`. -/
noncomputable def pendNext (Cf : CFun) (E : Mode.Env) (ml : List (ℕ × ℕ)) (dl : List (V × ℕ × List ℕ × List ℕ)) :
    Pend → List OffsetInstruction → Bool
  | none, _ => true
  | some (o1, o2, o3), .jump oc od of :: _ => jtdJ Cf E ml dl o1 o2 o3 oc od of
  | some _, [] => false
  | some _, .xor .. :: _ | some _, .mul .. :: _ | some _, .set .. :: _ | some _, .deref .. :: _
  | some _, .keccak .. :: _ => false

/-- `jtdGo`'s test of instruction `ins`, `code` after it, `J` its reads' test. -/
noncomputable def jtdAt (Cf : CFun) (E : Mode.Env) (ml : List (ℕ × ℕ)) (dl : List (V × ℕ × List ℕ × List ℕ))
    (J : ℕ → ℕ → ℕ → Bool) (code : List OffsetInstruction) : OffsetInstruction → Bool
  | .deref o1 o2 o3 .cell => !J o1 o2 o3 || pendNext Cf E ml dl (some (o1, o2, o3)) code
  | .deref _ _ _ .pc | .deref _ _ _ .fp | .xor .. | .mul .. | .set .. | .jump .. | .keccak .. => true

/-- `jtdGo` at `J` = `jtd`, and the kernel's walk at `J` = `jtdT`: which `DEREF`s read the jump table. -/
noncomputable def jtdGoJ (Cf : CFun) (E : Mode.Env) (ml : List (ℕ × ℕ)) (dl : List (V × ℕ × List ℕ × List ℕ))
    (J : ℕ → ℕ → ℕ → Bool) : List OffsetInstruction → Bool
  | [] => true
  | ins :: code => jtdAt Cf E ml dl J code ins && jtdGoJ Cf E ml dl J code

theorem jtdGo_eqJ {Cf : CFun} {E : Mode.Env} {ml : List (ℕ × ℕ)} {dl : List (V × ℕ × List ℕ × List ℕ)} :
    ∀ code, jtdGo Cf E ml dl code = jtdGoJ Cf E ml dl (jtd Cf.X) code
  | [] => rfl
  | ins :: code => by
    rw [jtdGoJ, ← jtdGo_eqJ code]
    cases ins with
    | deref o1 o2 o3 m =>
      cases m with
      | cell =>
        cases code with
        | nil => rfl
        | cons c _ => cases c <;> rfl
      | _ => rfl
    | _ => rfl

/-! ## The walk over a flat list -/

/-- What the walk asks of instruction `ins` at offset `i`, the read `p` pending: a `JUMP` its pending read's
`jtdJ`, its `tgtJ` and, with `jc`, `jumpCallOk`; any other instruction no pending read. -/
noncomputable def insOk (Cf : CFun) (E : Mode.Env) (ml : List (ℕ × ℕ)) (dl : List (V × ℕ × List ℕ × List ℕ))
    (jc : Bool) (i : ℕ) (p : Pend) : OffsetInstruction → Bool
  | .jump oc od of => (match p with
      | some (o1, o2, o3) => jtdJ Cf E ml dl o1 o2 o3 oc od of
      | none => true) && tgtJ Cf ml i od of && (!jc || jumpCallOk Cf (.jump oc od of))
  | .xor .. | .mul .. | .set .. | .deref .. | .keccak .. => p.isNone

/-- The read an instruction leaves pending: a `DEREF` of mode `cell` that `J` says reads the jump table. -/
def pendOf (J : ℕ → ℕ → ℕ → Bool) : OffsetInstruction → Pend
  | .deref o1 o2 o3 .cell => bif J o1 o2 o3 then some (o1, o2, o3) else none
  | .deref _ _ _ .pc | .deref _ _ _ .fp | .xor .. | .mul .. | .set .. | .jump .. | .keccak .. => none

/-- **The code's passes in one walk** from offset `i`, the read `p` pending. -/
noncomputable def codeGo (Cf : CFun) (E : Mode.Env) (ml : List (ℕ × ℕ)) (dl : List (V × ℕ × List ℕ × List ℕ))
    (J : ℕ → ℕ → ℕ → Bool) (jc : Bool) : ℕ → Pend → List OffsetInstruction → Bool
  | _, p, [] => p.isNone
  | i, p, ins :: code => insOk Cf E ml dl jc i p ins && codeGo Cf E ml dl J jc (i + 1) (pendOf J ins) code

theorem codeGo_spec' {Cf : CFun} {E : Mode.Env} {ml : List (ℕ × ℕ)} {dl : List (V × ℕ × List ℕ × List ℕ)}
    {J : ℕ → ℕ → ℕ → Bool} {jc : Bool} : ∀ (code : List OffsetInstruction) (i : ℕ) (p : Pend),
    codeGo Cf E ml dl J jc i p code = true → pendNext Cf E ml dl p code = true ∧ tgtGo Cf ml i code = true ∧
      (jc = true → code.all (jumpCallOk Cf) = true) ∧ jtdGoJ Cf E ml dl J code = true
  | [], _, p, h => by
    cases p with
    | none => exact ⟨rfl, rfl, fun _ ↦ rfl, rfl⟩
    | some _ => cases h
  | ins :: code, i, p, h => by
    rw [codeGo, Bool.and_eq_true] at h
    obtain ⟨hi, hr⟩ := h
    obtain ⟨hn, ht, hc, hj⟩ := codeGo_spec' code (i + 1) (pendOf J ins) hr
    have hnone : ∀ (hp : p.isNone = true), pendNext Cf E ml dl p (ins :: code) = true := fun hp ↦ by
      cases p with
      | none => rfl
      | some _ => cases hp
    have hcall : ∀ hjc : jc = true, jumpCallOk Cf ins = true → (ins :: code).all (jumpCallOk Cf) = true :=
      fun hjc h1 ↦ by rw [List.all_cons, h1, hc hjc]; rfl
    cases ins with
    | jump oc od of =>
      simp only [insOk, Bool.and_eq_true] at hi
      obtain ⟨⟨hp, hti⟩, hci⟩ := hi
      refine ⟨?_, ?_, fun hjc ↦ hcall hjc ?_, ?_⟩
      · rcases p with _ | ⟨o1, o2, o3⟩
        · rfl
        · exact hp
      · exact (show (tgtJ Cf ml i od of && tgtGo Cf ml (i + 1) code) = true by rw [hti, ht]; rfl)
      · rw [hjc] at hci
        simpa using hci
      · exact (show (true && jtdGoJ Cf E ml dl J code) = true by rw [hj]; rfl)
    | deref o1 o2 o3 mode =>
      refine ⟨hnone hi, (show (true && tgtGo Cf ml (i + 1) code) = true by rw [ht]; rfl), fun hjc ↦ hcall hjc rfl, ?_⟩
      rw [jtdGoJ, hj, Bool.and_true]
      cases mode with
      | cell =>
        change (!J o1 o2 o3 || pendNext Cf E ml dl (some (o1, o2, o3)) code) = true
        cases hJ : J o1 o2 o3
        · rfl
        · simp only [pendOf, hJ, Bool.cond_true] at hn
          simpa using hn
      | _ => rfl
    | _ =>
      exact ⟨hnone hi, (show (true && tgtGo Cf ml (i + 1) code) = true by rw [ht]; rfl), fun hjc ↦ hcall hjc rfl,
        (show (true && jtdGoJ Cf E ml dl J code) = true by rw [hj]; rfl)⟩

theorem codeGo_spec {Cf : CFun} {E : Mode.Env} {ml : List (ℕ × ℕ)} {dl : List (V × ℕ × List ℕ × List ℕ)}
    {J : ℕ → ℕ → ℕ → Bool} {jc : Bool} {code : List OffsetInstruction} {i : ℕ}
    (h : codeGo Cf E ml dl J jc i none code = true) : tgtGo Cf ml i code = true ∧
      (jc = true → code.all (jumpCallOk Cf) = true) ∧ jtdGoJ Cf E ml dl J code = true :=
  (codeGo_spec' code i none h).2

/-! ## The walk over the chunks, for the kernel -/

/-- No read pending. -/
def pNone (p : Pend) : Bool := Option.casesOn (motive := fun _ ↦ Bool) p true fun _ ↦ false

/-- `pendNext` at a `JUMP`. -/
noncomputable def pendJ (Cf : CFun) (E : Mode.Env) (ml : List (ℕ × ℕ)) (dl : List (V × ℕ × List ℕ × List ℕ))
    (p : Pend) (oc od of : ℕ) : Bool :=
  Option.casesOn (motive := fun _ ↦ Bool) p true fun q ↦ Prod.casesOn (motive := fun _ ↦ Bool) q fun o1 r ↦
    Prod.casesOn (motive := fun _ ↦ Bool) r fun o2 o3 ↦ jtdJ Cf E ml dl o1 o2 o3 oc od of

/-- `insOk` at a `JUMP`, a call's callee checked over the body's index (`jumpCallOkK`). -/
noncomputable def jumpK (Cf : CFun) (E : Mode.Env) (ml : List (ℕ × ℕ)) (dl : List (V × ℕ × List ℕ × List ℕ))
    (jc : Bool) (i : ℕ) (p : Pend) (oc od of : ℕ) : Bool :=
  FK.andK (pendJ Cf E ml dl p oc od of) (FK.andK (tgtJ Cf ml i od of) (FK.orK (!jc) (jumpCallOkK Cf (.jump oc od of))))

/-- `k` at `pendOf`'s read of a `DEREF`, its test `J` evaluated here. -/
def derefK (J : ℕ → ℕ → ℕ → Bool) (o1 o2 o3 : ℕ) (m : DerefMode) (k : Pend → Bool) : Bool :=
  DerefMode.casesOn (motive := fun _ ↦ Bool) m (Bool.rec (k none) (k (some (o1, o2, o3))) (J o1 o2 o3)) (k none) (k none)

/-- **One instruction of the walk**: its checks (`insOk`), then the rest `k` at the next offset, a literal, and the
read it leaves pending. -/
noncomputable def codeStepK (Cf : CFun) (E : Mode.Env) (ml : List (ℕ × ℕ)) (dl : List (V × ℕ × List ℕ × List ℕ))
    (J : ℕ → ℕ → ℕ → Bool) (jc : Bool) (i : ℕ) (p : Pend) (ins : OffsetInstruction) (k : ℕ → Pend → Bool) : Bool :=
  OffsetInstruction.casesOn (motive := fun _ ↦ Bool) ins
    (fun _ _ _ ↦ FK.andK (pNone p) (FK.natF (Nat.succ i) fun j ↦ k j none))
    (fun _ _ _ ↦ FK.andK (pNone p) (FK.natF (Nat.succ i) fun j ↦ k j none))
    (fun _ _ _ ↦ FK.andK (pNone p) (FK.natF (Nat.succ i) fun j ↦ k j none))
    (fun o1 o2 o3 m ↦ FK.andK (pNone p) (FK.natF (Nat.succ i) fun j ↦ derefK J o1 o2 o3 m (k j)))
    (fun oc od of ↦ FK.andK (jumpK Cf E ml dl jc i p oc od of) (FK.natF (Nat.succ i) fun j ↦ k j none))
    (fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ FK.andK (pNone p) (FK.natF (Nat.succ i) fun j ↦ k j none))

/-- The walk over the instructions `l`, then `k`. -/
noncomputable def codeC (Cf : CFun) (E : Mode.Env) (ml : List (ℕ × ℕ)) (dl : List (V × ℕ × List ℕ × List ℕ))
    (J : ℕ → ℕ → ℕ → Bool) (jc : Bool) (l : List OffsetInstruction) : (ℕ → Pend → Bool) → ℕ → Pend → Bool :=
  List.rec (motive := fun _ ↦ (ℕ → Pend → Bool) → ℕ → Pend → Bool) (fun k i p ↦ k i p)
    (fun ins _ ih k i p ↦ codeStepK Cf E ml dl J jc i p ins (ih k)) l

/-- **The walk over the chunks `C`** from offset `i`, the read `p` pending. -/
noncomputable def codeK (Cf : CFun) (E : Mode.Env) (ml : List (ℕ × ℕ)) (dl : List (V × ℕ × List ℕ × List ℕ))
    (J : ℕ → ℕ → ℕ → Bool) (jc : Bool) (C : List (List OffsetInstruction)) : ℕ → Pend → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Pend → Bool) (fun _ p ↦ pNone p)
    (fun ch _ ih i p ↦ codeC Cf E ml dl J jc ch ih i p) C

theorem codeStepK_eq {Cf : CFun} {E : Mode.Env} {ml : List (ℕ × ℕ)} {dl : List (V × ℕ × List ℕ × List ℕ)}
    {J : ℕ → ℕ → ℕ → Bool} {jc : Bool} (i : ℕ) (p : Pend) (ins : OffsetInstruction) (k : ℕ → Pend → Bool) :
    codeStepK Cf E ml dl J jc i p ins k = (insOk Cf E ml dl jc i p ins && k (i + 1) (pendOf J ins)) := by
  have hn : ∀ q : Pend, pNone q = q.isNone := fun q ↦ by cases q <;> rfl
  have ha : ∀ a b, FK.andK a b = (a && b) := fun a b ↦ by cases a <;> rfl
  have hf : ∀ (n : ℕ) (g : ℕ → Bool), FK.natF (Nat.succ n) g = g (n + 1) := fun _ _ ↦ rfl
  cases ins with
  | jump oc od of =>
    simp only [codeStepK, ha, hf, insOk, pendOf, jumpK, pendJ, FK.orK, Bool.and_assoc, jumpCallOkK_eq]
    rcases p with _ | ⟨o1, o2, o3⟩ <;> cases jc <;> rfl
  | deref o1 o2 o3 m =>
    simp only [codeStepK, ha, hf, hn, insOk]
    cases m
    · simp only [derefK, pendOf]
      cases J o1 o2 o3 <;> rfl
    all_goals rfl
  | _ => simp only [codeStepK, ha, hf, hn, insOk, pendOf]

theorem codeC_eq {Cf : CFun} {E : Mode.Env} {ml : List (ℕ × ℕ)} {dl : List (V × ℕ × List ℕ × List ℕ)}
    {J : ℕ → ℕ → ℕ → Bool} {jc : Bool} {rest : List OffsetInstruction} {k : ℕ → Pend → Bool}
    (hk : ∀ i p, k i p = codeGo Cf E ml dl J jc i p rest) :
    ∀ (l : List OffsetInstruction) (i : ℕ) (p : Pend), codeC Cf E ml dl J jc l k i p = codeGo Cf E ml dl J jc i p (l ++ rest)
  | [], i, p => hk i p
  | ins :: l, i, p => by
    change codeStepK Cf E ml dl J jc i p ins (codeC Cf E ml dl J jc l k) = _
    rw [codeStepK_eq, List.cons_append, codeGo, codeC_eq hk l]

theorem codeK_eq {Cf : CFun} {E : Mode.Env} {ml : List (ℕ × ℕ)} {dl : List (V × ℕ × List ℕ × List ℕ)}
    {J : ℕ → ℕ → ℕ → Bool} {jc : Bool} :
    ∀ (C : List (List OffsetInstruction)) (i : ℕ) (p : Pend), codeK Cf E ml dl J jc C i p = codeGo Cf E ml dl J jc i p C.flatten
  | [], _, p => by cases p <;> rfl
  | ch :: C, i, p => by
    change codeC Cf E ml dl J jc ch (codeK Cf E ml dl J jc C) i p = _
    rw [List.flatten_cons, codeC_eq (codeK_eq C) ch i p]

/-! ## The body's `dispatch`es, one dispatch per statement (its `match`es': `matchLenS`, `LoopWin.lean`) -/

/-- `dspLens`'s step, by the recursor on the statement. -/
noncomputable def dspLenS (s : Stmt) (acc : List (V × ℕ × List ℕ × List ℕ)) : List (V × ℕ × List ℕ × List ℕ) :=
  Stmt.rec (motive_1 := fun _ ↦ List (V × ℕ × List ℕ × List ℕ)) (motive_2 := fun _ ↦ Unit)
    (motive_3 := fun _ ↦ Unit) (fun _ ↦ acc) (fun _ _ _ _ _ ↦ acc) (fun _ _ _ ↦ acc) (fun _ _ _ ↦ acc)
    (fun _ _ _ ↦ acc) (fun x fs args rets ↦ (x, fs.length, args.map (·.idx), rets.map (·.idx)) :: acc) (fun _ ↦ acc)
    () (fun _ _ _ _ ↦ ()) () (fun _ _ _ _ ↦ ()) s

theorem dspLens_eqK (body : List Stmt) : stmtsFold dspLenS body [] = dspLens body := by
  unfold dspLens stmtsFM
  congr 1
  funext s acc
  cases s <;> rfl

/-! ## A loop helper's code, one walk of its chunks -/

/-- `callJ` of an instruction the walk has passed, one dispatch on it. -/
noncomputable def callJK (Cf : CFun) (ins : OffsetInstruction) : Bool :=
  OffsetInstruction.casesOn (motive := fun _ ↦ Bool) ins (fun _ _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
    (fun _ _ _ _ ↦ true) (fun a b c ↦ callJ Cf (.jump a b c)) (fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ true)

theorem callJK_eq (Cf : CFun) (ins : OffsetInstruction) : callJK Cf ins = callJ Cf ins := by
  cases ins <;> rfl

/-- The last two instructions the walk passed are the tail call's `JUMP` and the return's (`tailJ2`). -/
noncomputable def finJ (Cf : CFun) : Option OffsetInstruction → Option OffsetInstruction → Bool
  | some (.jump oc od of), some (.jump oc' od' of') => tailJ2 Cf oc od of oc' od' of'
  | _, _ => false

/-- **`loopCodeC`'s walk over `l`, then `k`**: the instructions two behind (`a`, then `b`) checked by `callJK`, the
last two left to `k`. -/
noncomputable def walkJ (Cf : CFun) (l : List OffsetInstruction)
    (k : Option OffsetInstruction → Option OffsetInstruction → Bool) :
    Option OffsetInstruction → Option OffsetInstruction → Bool :=
  List.rec (motive := fun _ ↦ Option OffsetInstruction → Option OffsetInstruction → Bool) k
    (fun x _ r a b ↦ FK.andK (Option.rec (motive := fun _ ↦ Bool) true (callJK Cf) a) (r b (some x))) l

/-- **`loopCodeC` for the kernel** (`loopCodeC_of_K`): one walk of the chunks, no reversal of the code. -/
noncomputable def loopCodeK (Cf : CFun) (C : List (List OffsetInstruction)) : Bool :=
  List.rec (motive := fun _ ↦ Option OffsetInstruction → Option OffsetInstruction → Bool) (finJ Cf)
    (fun ch _ ih ↦ walkJ Cf ch ih) C none none

theorem walkJ_append (Cf : CFun) (k : Option OffsetInstruction → Option OffsetInstruction → Bool) :
    ∀ l m : List OffsetInstruction, walkJ Cf (l ++ m) k = walkJ Cf l (walkJ Cf m k)
  | [], _ => rfl
  | x :: l, m => by
    funext a b
    show FK.andK _ (walkJ Cf (l ++ m) k b (some x)) = FK.andK _ (walkJ Cf l (walkJ Cf m k) b (some x))
    rw [walkJ_append Cf k l m]

theorem walkJ_spec (Cf : CFun) : ∀ (l : List OffsetInstruction) (a b : Option OffsetInstruction),
    (a.isSome → b.isSome) → walkJ Cf l (finJ Cf) a b = true →
      ∃ pre oc od of oc' od' of', a.toList ++ b.toList ++ l = pre ++ [.jump oc od of, .jump oc' od' of'] ∧
        (∀ ins ∈ pre, callJ Cf ins = true) ∧ tailJ2 Cf oc od of oc' od' of' = true
  | [], a, b, _, h => by
    change finJ Cf a b = true at h
    -- `cases`, not a term `match`: the latter's missing-case analysis splits the `KECCAK` flags.
    rcases a with _ | ⟨_ | _ | _ | _ | ⟨oc, od, of⟩ | _⟩ <;> rcases b with _ | ⟨_ | _ | _ | _ | ⟨oc', od', of'⟩ | _⟩ <;>
      first
      | exact ⟨[], oc, od, of, oc', od', of', rfl, fun _ h ↦ absurd h List.not_mem_nil, h⟩
      | exact absurd h Bool.false_ne_true
  | x :: l, a, b, hab, h => by
    change FK.andK (Option.rec (motive := fun _ ↦ Bool) true (callJK Cf) a) (walkJ Cf l (finJ Cf) b (some x)) = true
      at h
    have ha : Option.rec (motive := fun _ ↦ Bool) true (callJK Cf) a = true := by
      revert h; cases Option.rec (motive := fun _ ↦ Bool) true (callJK Cf) a <;> simp [FK.andK]
    have hr : walkJ Cf l (finJ Cf) b (some x) = true := by
      rw [ha] at h; exact h
    obtain ⟨pre, oc, od, of, oc', od', of', he, hp, ht⟩ := walkJ_spec Cf l b (some x) (fun _ ↦ rfl) hr
    refine ⟨a.toList ++ pre, oc, od, of, oc', od', of', ?_, fun ins hi ↦ ?_, ht⟩
    · cases a with
      | none => cases b <;> simpa using he
      | some y =>
        obtain ⟨z, rfl⟩ := Option.isSome_iff_exists.mp (hab rfl)
        simpa using he
    · rcases List.mem_append.mp hi with hi | hi
      · cases a with
        | none => cases hi
        | some y =>
          obtain rfl := List.mem_singleton.mp (by simpa using hi)
          rw [← callJK_eq]; exact ha
      · exact hp ins hi

theorem walkJ_chunks (Cf : CFun) : ∀ C : List (List OffsetInstruction),
    List.rec (motive := fun _ ↦ Option OffsetInstruction → Option OffsetInstruction → Bool) (finJ Cf)
      (fun ch _ ih ↦ walkJ Cf ch ih) C = walkJ Cf C.flatten (finJ Cf)
  | [] => rfl
  | ch :: C => by
    show walkJ Cf ch (List.rec _ _ C) = _
    rw [walkJ_chunks Cf C, List.flatten_cons, walkJ_append]

theorem loopCodeC_of_K {Cf : CFun} {C : List (List OffsetInstruction)} (h : loopCodeK Cf C = true) :
    loopCodeC Cf C.flatten = true := by
  rw [loopCodeK, walkJ_chunks] at h
  obtain ⟨pre, oc, od, of, oc', od', of', he, hp, ht⟩ := walkJ_spec Cf C.flatten none none (fun h ↦ h) h
  simp only [Option.toList_none, List.nil_append] at he
  rw [he]
  exact loopCodeC_of_parts hp ht

/-! ## The checks -/

/-- **The code's passes in one walk of its chunks** (`codeOkK_spec`): the frame walk's tables (`tgtOk`), with `jc` each
call's `JUMP` (`jumpCallOk`), and the jump table's reads (`jtdOk`), the call sites' targets as a trie (`tgtT`). -/
noncomputable def codeOkK (Cf : CFun) (E : Mode.Env) (jc : Bool) (C : List (List OffsetInstruction)) : Bool :=
  Exec.listSeq (stmtsFold matchLenS Cf.fn.body []) fun ml ↦ Exec.listSeq (stmtsFold dspLenS Cf.fn.body []) fun dl ↦
    (tgtT Cf.X.sites).seq fun T ↦ codeK Cf E ml dl (jtdT Cf.X T) jc C 0 none

theorem jtdGoJ_of_T {Cf : CFun} {E : Mode.Env} {ml : List (ℕ × ℕ)} {dl : List (V × ℕ × List ℕ × List ℕ)} :
    ∀ {code : List OffsetInstruction}, jtdGoJ Cf E ml dl (jtdT Cf.X (tgtT Cf.X.sites)) code = true →
      jtdGoJ Cf E ml dl (jtd Cf.X) code = true
  | [], _ => rfl
  | ins :: code, h => by
    rw [jtdGoJ, Bool.and_eq_true] at h ⊢
    refine ⟨?_, jtdGoJ_of_T h.2⟩
    obtain ⟨h1, -⟩ := h
    cases ins with
    | deref o1 o2 o3 mode =>
      cases mode with
      | cell =>
        change (!jtdT Cf.X (tgtT Cf.X.sites) o1 o2 o3 || _) = true at h1
        change (!jtd Cf.X o1 o2 o3 || _) = true
        cases hj : jtd Cf.X o1 o2 o3
        · rfl
        · rw [jtdT_of hj] at h1
          exact h1
      | _ => rfl
    | _ => rfl

theorem codeOkK_spec {Cf : CFun} {E : Mode.Env} {jc : Bool} {C : List (List OffsetInstruction)}
    (h : codeOkK Cf E jc C = true) : tgtOk Cf C.flatten = true ∧ (jc = true → C.flatten.all (jumpCallOk Cf) = true) ∧
      jtdOk Cf E C.flatten = true := by
  rw [codeOkK, Exec.listSeq_eq, Exec.listSeq_eq, Exec.Trie.seq_eq, codeK_eq, matchLens_eqK, dspLens_eqK] at h
  obtain ⟨ht, hc, hj⟩ := codeGo_spec h
  refine ⟨by rw [tgtOk, Exec.listSeq_eq]; exact ht, hc, ?_⟩
  rw [jtdOk, Exec.listSeq_eq, Exec.listSeq_eq, jtdGo_eqJ]
  exact jtdGoJ_of_T hj

end

end LeanVM.Guest.CoreMode
