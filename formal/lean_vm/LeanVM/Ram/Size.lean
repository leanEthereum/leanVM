module

public import LeanVM.Ram.Compile

/-!
# The compiled program's size

`ramSize P`: the size of `compile P` (`Machine.Program.size`, the limbs of the numbers its
instructions are written with), and `ramLength P` its length, computed per node without building
the instruction list (`compile_size`, `compile_length_eq`), so that the kernel evaluates them on
the compiled extractor and decoder.

The code's own constants (registers, pool cells, tag records, a literal's records, labels, code
addresses) are below `2^64` in a supported program (its code is shorter than `2^64` and its static
cells sit below the code's end, `heapBase_lt_compileLength`), so each is one limb. A node's size
then depends on its environment only through the sizes of its operands' fetches (`opSize`: a
slot's `5`, a constant `n`'s `1 + limbs n`), as its length does through which are slots.

* `sizeTerm ks res t`: the size of `t`'s code into `rRes` (`res`) or a slot, `ks` the
  environment's fetch sizes.
* `ramSizeOf bs`: the size of the program of bodies `bs`, the sum of `sizeCore bs` (the prelude
  but its static data, the epilogue, the bodies), `jtSizeOf bs` (the static data's addresses) and
  `dataSizeOf bs` (its cells' limbs, `litLimbs`). The last two are sums over the literals with
  records, which an evaluation over a program holding a large literal reads off lemmas on that
  literal instead of walking it.
* `densify`: the bodies of `MachineProgram.ofList l` in order (`ofList_toList`), the gaps filled
  with `ofList`'s literal `0`, so that evaluations walk a list and not the array `ofList` builds.
* `eval_ofList`, `eval_ofList_table`: a program `ofList l`'s support and size from evaluated
  numbers, the second with a body that is a table of numbers (`natTable`), split off by its index
  (`jtSizeOf_densify_split`, `badLiteral_densify`) and counted by lemmas (`litCells_natTable`,
  `litLimbs_natTable`), so that no evaluation walks it (`Ram/ExtractorSize.lean`,
  `Ram/DecoderSize.lean`).
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineValue MachineProgram Term PrimitiveOperation)
open LeanVM.Machine (Instruction Program State Op limbs)

@[expose] public section

/-! ## Sizes, without code -/

/-- The size of `fetchI` of an operand: a slot's `5`, a constant `n`'s `1 + limbs n`. -/
def opSize : Operand → ℕ
  | .slot _ => 5
  | .imm n => 1 + limbs n

/-- Whether the destination is `rRes`. -/
def Dest.isRes : Dest → Bool
  | .slot _ => false
  | .res => true

/-- The size of `putI`: into `rRes` `4`, into a slot `5`. -/
def putSize : Bool → ℕ
  | true => 4
  | false => 5

/-- The size of a leaf's `fetchI`, `ks` the environment's: a literal number's `1 + limbs n`, any
other constant (a tag record, a literal's records) `2`. -/
def leafSize (ks : List ℕ) : Term → ℕ
  | .position i => ks.getD i 2
  | .literal (.nat n) => 1 + limbs n
  | _ => 2

/-- The size of a child's `fetchI`: a leaf's own, else its slot's `5`. -/
def subSize (ks : List ℕ) (t : Term) : ℕ := if isLeaf t then leafSize ks t else 5

/-- The size of `fetchAllI`. -/
def fetchAllSize : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | [a, b] => a + b
  | a :: b :: c :: _ => a + b + c

/-- The size of `fwdArgs`. -/
def fwdSize : List ℕ → ℕ
  | [] => 0
  | s :: ss => s + 5 + fwdSize ss

/-- The size of a `case`'s dispatch on `n` alternatives. -/
def dispatchSize : ℕ → ℕ
  | 0 | 1 => 0
  | 2 => 4
  | n + 3 => 4 * (n + 3) + 10

/-- The size of a primitive's own code after its operands' fetches, its `putI` excluded. -/
def primBodySize : PrimitiveOperation → ℕ
  | .bitwiseAnd | .bitwiseXor | .shiftLeft | .shiftRight | .add | .truncatedSubtract
  | .multiply | .divide | .carrylessMultiply => 3
  | .arraySize => 2
  | .bitwiseOr | .modulo => 9
  | .lessThan => 8
  | .equal => 11
  | .arrayGet => 25
  | .arrayReplicate => 27
  | .arraySet => 93
  | .arrayPush => 45
  | .arrayOfList => 43
  | .arrayToList => 44
  | .arrayAppend => 69
  | .arrayExtract => 63
  | .dictGet | .dictSet => 10

mutual
/-- The size of a term's code into `rRes` (`res`) or a slot (`size_compileTerm`), `ks` the
environment's fetch sizes. -/
def sizeTerm (ks : List ℕ) (res : Bool) : Term → ℕ
  | .position i => ks.getD i 2 + putSize res
  | .literal v => leafSize ks (.literal v) + putSize res
  | .constructor _ [] => 2 + putSize res
  | .constructor k (t :: ts) =>
    sizeArgs ks (t :: ts) + fwdSize ((t :: ts).map (subSize ks)) + limbs k + putSize res + 6
  | .primitive o ts =>
    sizeArgs ks ts + fetchAllSize (ts.map (subSize ks)) + primBodySize o + putSize res
  | .field _ t =>
    (if isLeaf t then 0 else sizeTerm ks false t) + subSize ks t + 5 + putSize res
  | .case t alts ars =>
    (if isLeaf t then 0 else sizeTerm ks false t) + subSize ks t + 2 +
      dispatchSize alts.length + sizeAlts ks res ars alts
  | .letIn t b =>
    (if isLeaf t then 0 else sizeTerm ks false t) + sizeTerm (subSize ks t :: ks) res b
  | .call _ ts => sizeArgs ks ts + fwdSize (ts.map (subSize ks)) + 16 + putSize res
  | .closure _ ts => sizeArgs ks ts + fwdSize (ts.map (subSize ks)) + 14 + putSize res
  | .applyClosure t ts =>
    (if isLeaf t then 0 else sizeTerm ks false t) + sizeArgs ks ts + subSize ks t +
      fwdSize (ts.map (subSize ks)) + 51 + putSize res

/-- The size of arguments' code. -/
def sizeArgs (ks : List ℕ) : List Term → ℕ
  | [] => 0
  | t :: ts => (if isLeaf t then 0 else sizeTerm ks false t) + sizeArgs ks ts

/-- The size of `case` alternatives' code: fields, body, the jump to the end. -/
def sizeAlts (ks : List ℕ) (res : Bool) : List ℕ → List Term → ℕ
  | _, [] => 0
  | ars, a :: as =>
    10 * ars.headD 0 + sizeTerm (List.replicate (ars.headD 0) 5 ++ ks) res a + 4 +
      sizeAlts ks res ars.tail as
end

/-- The limbs of a value's word inside a literal's records: a number's, a record's address `1`. -/
def wordLimbs : MachineValue → ℕ
  | .nat n => limbs n
  | _ => 1

mutual
/-- The limbs of the cells of a value's records (`litEnc`), its addresses one each. -/
def litLimbs : MachineValue → ℕ
  | .nat _ | .closure _ _ => 0
  | .constructor k fs => limbs k + litLimbsList fs
  | .array ⟨xs⟩ => limbs xs.length + litLimbsList xs

/-- The limbs of values' words and their records' cells. -/
def litLimbsList : List MachineValue → ℕ
  | [] => 0
  | v :: vs => wordLimbs v + litLimbs v + litLimbsList vs
end

/-! ## Programs -/

/-- The static data's length: the literals' cells (`(layoutOf ⟨bs⟩).jtSize`). -/
def jtSizeOf (bs : List Term) : ℕ := ((termsLits bs).map litCells).sum

/-- The limbs of the static data's cells. -/
def dataSizeOf (bs : List Term) : ℕ := ((termsLits bs).map litLimbs).sum

/-- The size of the program of bodies `bs` but its static data: the prelude's `rOne`, pool, tag
records, input loop and call (`2`, `2` per pool cell and tag record, `58`), the epilogue's `29`,
each body's prologue and return (`12`) and term. -/
def sizeCore (bs : List Term) : ℕ :=
  let L := layoutOf ⟨bs⟩
  2 * L.poolSize + 2 * L.tagCount + 89 +
    (bs.map fun b ↦ sizeTerm (List.replicate L.argCap 5) true b + 12).sum

/-- The size of the program of bodies `bs`. -/
def ramSizeOf (bs : List Term) : ℕ := sizeCore bs + jtSizeOf bs + dataSizeOf bs

/-- The length of the program of bodies `bs` but its static data. -/
def lengthCore (bs : List Term) : ℕ :=
  let L := layoutOf ⟨bs⟩
  L.poolSize + L.tagCount + 27 + epilogueLen + (bs.map (bodyLen L.argCap)).sum

/-- The length of the program of bodies `bs`. -/
def ramLengthOf (bs : List Term) : ℕ := lengthCore bs + jtSizeOf bs

/-- **The size of `compile P`**: prelude, epilogue and the bodies, no instruction list built. -/
def ramSize (P : MachineProgram) : ℕ := ramSizeOf P.toList

/-- **The length of `compile P`**, from the code lengths. -/
def ramLength (P : MachineProgram) : ℕ := ramLengthOf P.toList

/-! ## Programs built by `MachineProgram.ofList` -/

/-- `ofList`'s body at an index without one. -/
abbrev fillerBody : Term := .literal (.nat 0)

/-- The bodies of `ofList l` from index `k` on, `l`'s indices increasing from `k`: the gaps
filled with `fillerBody`. -/
def densify : ℕ → List (ℕ × Term) → List Term
  | _, [] => []
  | k, (i, b) :: l => List.replicate (i - k) fillerBody ++ b :: densify (i + 1) l

/-- The indices increase from `k` on. -/
def IncrFrom : ℕ → List (ℕ × Term) → Prop
  | _, [] => True
  | k, (i, _) :: l => k ≤ i ∧ IncrFrom (i + 1) l

/-! ## Sizes of code -/

theorem size_nil : Machine.Program.size [] = 0 := rfl

theorem size_append (a b : List Instruction) :
    Machine.Program.size (a ++ b) = Machine.Program.size a + Machine.Program.size b := by
  simp [Machine.Program.size, List.flatMap_append]

theorem size_cons (i : Instruction) (c : List Instruction) :
    Machine.Program.size (i :: c) = (i.numbers.map limbs).sum + Machine.Program.size c := by
  simp [Machine.Program.size, List.flatMap_cons]

/-- A snippet's size: its numbers' limbs, the registers' and every number `omega` bounds below
`2^64` one each. -/
local macro "size_simp" : tactic => `(tactic| (simp (config := { failIfUnchanged := false })
  (disch := omega) only [size_append, size_cons,
  size_nil, Instruction.numbers, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
  List.cons_append, List.nil_append, rZero, rOne, rHP, rFP, rRes, rT, rA, rB, rC, rP, rV, rS, rD,
  rE, rM, rG, limbs_eq_one, addrI, fetchI, putI, fwdI, jmpI, jnzI, copyI, copyLoopI, callCoreI,
  opSize, putSize, Dest.isRes, A] <;> try omega))

/-- The operands' slots are at most `B`. -/
def SlotsLe (B : ℕ) (ops : List Operand) : Prop := ∀ off, Operand.slot off ∈ ops → off ≤ B

/-- The destination's slot is at most `B`. -/
def DestLe (B : ℕ) : Dest → Prop
  | .slot off => off ≤ B
  | .res => True

section Snippets

variable {L : Layout} {B : ℕ}

theorem size_fetchI {R : ℕ} {o : Operand} (hpool : L.poolBase + B < 2 ^ 64)
    (ho : ∀ off, o = .slot off → off ≤ B) (hR : R < 16) :
    Machine.Program.size (fetchI L R o) = opSize o := by
  cases o with
  | slot off => have := ho off rfl; size_simp
  | imm n => size_simp

theorem size_putI {R : ℕ} {dest : Dest} (hpool : L.poolBase + B < 2 ^ 64) (hd : DestLe B dest)
    (hR : R < 16) : Machine.Program.size (putI L dest R) = putSize dest.isRes := by
  cases dest with
  | slot off => have : off ≤ B := hd; size_simp
  | res => size_simp

theorem size_fwdArgs {X : ℕ} (hpool : L.poolBase + B < 2 ^ 64) (hX : X < 16) :
    ∀ (j : ℕ) (os : List Operand), SlotsLe B os → j + os.length ≤ B →
      Machine.Program.size (fwdArgs L X j os) = fwdSize (os.map opSize)
  | _, [], _, _ => rfl
  | j, o :: os, hs, hj => by
    have h1 := size_fetchI (L := L) (R := rV) (o := o) hpool
      (fun off e ↦ hs off (by rw [← e]; simp))
      (by simp [rV])
    have h2 := size_fwdArgs hpool hX (j + 1) os (fun off h ↦ hs off (by simp [h]))
      (by simp at hj; omega)
    simp only [fwdArgs, size_append, h1, h2, List.map_cons, fwdSize]
    simp at hj
    size_simp

theorem size_fetchAllI (hpool : L.poolBase + B < 2 ^ 64) (os : List Operand) (hs : SlotsLe B os) :
    Machine.Program.size (fetchAllI L os) = fetchAllSize (os.map opSize) := by
  have h : ∀ R o, R < 16 → o ∈ os → Machine.Program.size (fetchI L R o) = opSize o :=
    fun R o hR ho ↦ size_fetchI hpool (fun off e ↦ hs off (e ▸ ho)) hR
  match os, h with
  | [], _ => rfl
  | [a], h => simp [fetchAllI, fetchAllSize, h rA a (by simp [rA])]
  | [a, b], h => simp [fetchAllI, fetchAllSize, size_append, h rA a (by simp [rA]),
      h rB b (by simp [rB])]
  | a :: b :: c :: _, h => simp [fetchAllI, fetchAllSize, size_append, h rA a (by simp [rA]),
      h rB b (by simp [rB]), h rG c (by simp [rG]), Nat.add_assoc]

theorem size_primBodyI (o : PrimitiveOperation) (p : ℕ) (dest : Dest)
    (hpool : L.poolBase + B < 2 ^ 64) (h3 : 3 ≤ B) (htag : L.tagBase < 2 ^ 64)
    (hd : DestLe B dest)
    (hp : p + primBodyLen o < 2 ^ 64) :
    Machine.Program.size (primBodyI L o p dest) = primBodySize o + putSize dest.isRes := by
  cases dest with
  | slot off =>
    have : off ≤ B := hd
    cases o <;> simp only [primBodyLen] at hp <;> simp only [primBodyI, binI, primBodySize] <;>
      size_simp
  | res =>
    cases o <;> simp only [primBodyLen] at hp <;> simp only [primBodyI, binI, primBodySize] <;>
      size_simp

theorem size_leafI {o : Operand} {dest : Dest} (hpool : L.poolBase + B < 2 ^ 64)
    (ho : ∀ off, o = .slot off → off ≤ B) (hd : DestLe B dest) :
    Machine.Program.size (leafI L o dest) = opSize o + putSize dest.isRes := by
  rw [leafI, size_append, size_fetchI (R := rV) hpool ho (by simp [rV]),
    size_putI (R := rV) hpool hd (by simp [rV])]

theorem size_ctorI (k : ℕ) (os : List Operand) (dest : Dest) (hpool : L.poolBase + B < 2 ^ 64)
    (hs : SlotsLe B os) (hd : DestLe B dest) (hw : os.length + 2 ≤ B) :
    Machine.Program.size (ctorI L k os dest) =
      limbs k + fwdSize (os.map opSize) + putSize dest.isRes + 6 := by
  simp only [ctorI, size_append, size_fwdArgs (X := rHP) hpool (by simp [rHP]) 1 os hs (by omega),
    size_putI (R := rHP) hpool hd (by simp [rHP])]
  size_simp

theorem size_closureI (f : ℕ) (os : List Operand) (dest : Dest) (hpool : L.poolBase + B < 2 ^ 64)
    (hs : SlotsLe B os) (hd : DestLe B dest) (hw : os.length + 2 ≤ B) (hE : L.entry f < 2 ^ 64) :
    Machine.Program.size (closureI L f os dest) = fwdSize (os.map opSize) + 14 + putSize dest.isRes
    := by
  simp only [closureI, size_append,
    size_fwdArgs (X := rHP) hpool (by simp [rHP]) 2 os hs (by omega),
    size_putI (R := rHP) hpool hd (by simp [rHP])]
  size_simp

theorem size_fieldI (i : ℕ) (o : Operand) (dest : Dest) (hpool : L.poolBase + B < 2 ^ 64)
    (ho : ∀ off, o = .slot off → off ≤ B) (hd : DestLe B dest) (hi : i + 3 ≤ B) :
    Machine.Program.size (fieldI L i o dest) = opSize o + 5 + putSize dest.isRes := by
  simp only [fieldI, size_append, size_fetchI (R := rP) hpool ho (by simp [rP]),
    size_putI (R := rV) hpool hd (by simp [rV])]
  size_simp

theorem size_callI (f : ℕ) (os : List Operand) (p : ℕ) (dest : Dest)
    (hpool : L.poolBase + B < 2 ^ 64) (hs : SlotsLe B os) (hd : DestLe B dest)
    (hw : os.length + 2 ≤ B) (hE : L.entry f < 2 ^ 64)
    (hp : p + fwdLen (os.map Operand.isSlot) + 9 < 2 ^ 64) :
    Machine.Program.size (callI L f os p dest) = fwdSize (os.map opSize) + 16 + putSize dest.isRes
    := by
  simp only [callI, size_append, size_fwdArgs (X := rHP) hpool (by simp [rHP]) 2 os hs (by omega),
    size_putI (R := rRes) hpool hd (by simp [rRes]), fwdArgs_length]
  size_simp

theorem size_applyI (og : Operand) (os : List Operand) (p : ℕ) (dest : Dest)
    (hpool : L.poolBase + B < 2 ^ 64) (h3 : 3 ≤ B) (hg : ∀ off, og = .slot off → off ≤ B)
    (hs : SlotsLe B os) (hd : DestLe B dest) (hw : os.length ≤ B)
    (hp : p + flOf og.isSlot + fwdLen (os.map Operand.isSlot) + 23 < 2 ^ 64) :
    Machine.Program.size (applyI L og os p dest) =
      opSize og + fwdSize (os.map opSize) + 51 + putSize dest.isRes := by
  simp only [applyI, size_append, size_fwdArgs (X := rD) hpool (by simp [rD]) 0 os hs (by omega),
    size_putI (R := rRes) hpool hd (by simp [rRes]), size_fetchI (R := rG) hpool hg (by simp [rG]),
    fwdArgs_length,
    fetchI_length]
  size_simp

theorem size_fieldsI (s : ℕ) (hpool : L.poolBase + B < 2 ^ 64) :
    ∀ n, s + n ≤ B → n ≤ B → Machine.Program.size (fieldsI L s n) = 10 * n
  | 0, _, _ => rfl
  | n + 1, h1, h2 => by
    simp only [fieldsI, size_append, size_fieldsI s hpool n (by omega) (by omega)]
    size_simp

theorem size_flatMap_jmpI (ls : List ℕ) (h : ∀ l ∈ ls, l < 2 ^ 64) :
    Machine.Program.size (ls.flatMap jmpI) = 4 * ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have := h l (by simp)
    rw [List.flatMap_cons, size_append, ih (fun x hx ↦ h x (by simp [hx])), List.length_cons]
    size_simp

theorem size_dispatchI (p : ℕ) (starts : List ℕ) (hp : p + dispatchLen starts.length < 2 ^ 64)
    (h : ∀ l ∈ starts, l < 2 ^ 64) :
    Machine.Program.size (dispatchI p starts) = dispatchSize starts.length := by
  match starts, h with
  | [], _ | [_], _ => rfl
  | [_, l1], h =>
    have := h l1 (by simp)
    simp only [dispatchI, List.length_cons, List.length_nil, dispatchSize]
    size_simp
  | l0 :: l1 :: l2 :: ls, h =>
    rw [dispatchI, size_append, size_flatMap_jmpI _ h]
    simp only [List.length_cons, dispatchSize, dispatchLen] at hp ⊢
    size_simp

end Snippets

/-! ## Leaves and operands -/

/-- The bounds a node's own code needs: its record offsets, a call's and a closure application's
frame offsets below `B`, its tag record below `2^64`. -/
def NodeOK (L : Layout) (B : ℕ) (u : Term) : Prop :=
  recordWidth u + 2 ≤ B ∧ callWidth u + 2 ≤ B ∧ applyWidth u ≤ B ∧
    L.tagBase + emptyTag u < 2 ^ 64

/-- Every node of `t` satisfies `NodeOK`. -/
def TermOK (L : Layout) (B : ℕ) (t : Term) : Prop := ∀ u, Occurs u t → NodeOK L B u

theorem TermOK.self {L : Layout} {B : ℕ} {t : Term} (h : TermOK L B t) : NodeOK L B t :=
  h t .refl

theorem TermOK.child {L : Layout} {B : ℕ} {t w : Term} (h : TermOK L B t)
    (hw : w ∈ Term.children t) : TermOK L B w :=
  fun u hu ↦ h u (Occurs.trans hu (.child hw .refl))

/-- The bounds the whole code needs: the pool cells, the tag records, the literals' records and the
entries below `2^64`. -/
structure SizeOK (L : Layout) (B : ℕ) : Prop where
  pool : L.poolBase + B < 2 ^ 64
  three : 3 ≤ B
  tag : L.tagBase < 2 ^ 64
  lit : ∀ v, L.litAddr v < 2 ^ 64
  entry : ∀ f, L.entry f < 2 ^ 64

theorem limbs_zero : limbs 0 = 1 := rfl

theorem opSize_leafOp {L : Layout} {B : ℕ} (hL : SizeOK L B) (ops : List Operand) {t : Term}
    (ht : isLeaf t = true) (hn : NodeOK L B t) :
    opSize (leafOp L ops t) = leafSize (ops.map opSize) t := by
  have htag := hn.2.2.2
  match t, ht with
  | .position i, _ =>
    simp only [leafOp, leafSize, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ops[i]? <;> simp [opSize, limbs_zero]
  | .literal (.nat n), _ => rfl
  | .literal (.constructor k []), _ =>
    simp only [emptyTag] at htag
    simp [leafOp, leafSize, litWord, opSize, limbs_eq_one htag]
  | .literal (.constructor k (_ :: _)), _ =>
    simp [leafOp, leafSize, litWord, opSize, limbs_eq_one (hL.lit _)]
  | .literal (.array _), _ => simp [leafOp, leafSize, litWord, opSize, limbs_eq_one (hL.lit _)]
  | .literal (.closure _ _), _ => simp [leafOp, leafSize, litWord, opSize, limbs_eq_one (hL.lit _)]
  | .constructor k [], _ =>
    simp only [emptyTag] at htag
    simp [leafOp, leafSize, opSize, limbs_eq_one htag]

theorem leafOp_slot {L : Layout} {ops : List Operand} {t : Term} {off : ℕ}
    (h : leafOp L ops t = .slot off) : Operand.slot off ∈ ops := by
  match t, h with
  | .position i, h =>
    simp only [leafOp, List.getD_eq_getElem?_getD] at h
    cases e : ops[i]? with
    | none => simp [e] at h
    | some o => simp only [e, Option.getD_some] at h; exact h ▸ List.mem_of_getElem? e
  | .literal _, h => simp [leafOp] at h
  | .constructor _ [], h => simp [leafOp] at h
  | .constructor _ (_ :: _), h => simp [leafOp] at h
  | .primitive _ _, h | .field _ _, h | .case _ _ _, h | .letIn _ _, h | .call _ _, h
  | .closure _ _, h | .applyClosure _ _, h => simp [leafOp] at h

section Operands

variable {L : Layout} {B : ℕ}

/-- A child's operand: its fetch's size, its slot at most `B`. -/
theorem subOf_ops (hL : SizeOK L B) {ops : List Operand} {next : ℕ} {t : Term}
    (r : List Instruction × ℕ) (hops : SlotsLe B ops) (hn : NodeOK L B t)
    (hnext : next + (if isLeaf t then 0 else slotsTerm t + 1) ≤ B) :
    opSize (subOf (operand? L ops t) next r).2.1 = subSize (ops.map opSize) t ∧
      ∀ off, (subOf (operand? L ops t) next r).2.1 = .slot off → off ≤ B := by
  by_cases hlf : isLeaf t = true
  · simp only [operand?_of_leaf hlf, subOf, subSize, hlf, ite_true]
    exact ⟨opSize_leafOp hL ops hlf hn, fun off h ↦ hops off (leafOp_slot h)⟩
  · simp only [Bool.not_eq_true] at hlf
    simp only [operand?_of_not_leaf hlf, subOf, subSize, hlf, Bool.false_eq_true, ite_false,
      opSize, Operand.slot.injEq] at hnext ⊢
    refine ⟨trivial, fun off h ↦ ?_⟩
    omega

/-- Arguments' operands: their fetches' sizes, their slots at most `B`. -/
theorem compileArgs_ops (hL : SizeOK L B) (ops : List Operand) (hops : SlotsLe B ops) :
    ∀ (ts : List Term) (next pc : ℕ), (∀ t ∈ ts, NodeOK L B t) →
      next + slotsArgs ts ≤ B →
      (compileArgs L ops next pc ts).2.1.map opSize = ts.map (subSize (ops.map opSize)) ∧
        SlotsLe B (compileArgs L ops next pc ts).2.1
  | [], _, _, _, _ => ⟨rfl, fun _ h ↦ by simp [compileArgs] at h⟩
  | t :: ts, next, pc, hn, hnext => by
    simp only [slotsArgs] at hnext
    have h1 := subOf_ops (next := next) hL (compileTerm L ops (next + 1) pc (.slot next) t) hops
      (hn t (by simp)) (by omega)
    have hs := subOf_snd (L := L) (ops := ops)
      (compileTerm_snd L ops (next + 1) pc (.slot next) t)
    have h2 := compileArgs_ops hL ops hops ts
      (subOf (operand? L ops t) next (compileTerm L ops (next + 1) pc (.slot next) t)).2.2
      (pc + (subOf (operand? L ops t) next
        (compileTerm L ops (next + 1) pc (.slot next) t)).1.length)
      (fun u hu ↦ hn u (by simp [hu])) (by rw [hs]; omega)
    refine ⟨by simp only [compileArgs, List.map_cons, h1.1, h2.1], ?_⟩
    simp only [compileArgs]
    intro off hm
    rcases List.mem_cons.1 hm with h | h
    · exact h1.2 off h.symm
    · exact h2.2 off h

theorem le_foldr_max {x : ℕ} : ∀ {ars : List ℕ}, x ∈ ars → x ≤ ars.foldr max 0
  | a :: ars, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max h) (le_max_right _ _)

theorem headD_le_foldr_max (ars : List ℕ) : ars.headD 0 ≤ ars.foldr max 0 := by
  cases ars <;> simp

theorem foldr_max_tail_le (ars : List ℕ) : ars.tail.foldr max 0 ≤ ars.foldr max 0 := by
  cases ars <;> simp

/-- The alternatives start within their code. -/
theorem compileAlts_starts_le (ops : List Operand) (endPc : ℕ) (dest : Dest) :
    ∀ (ars : List ℕ) (alts : List Term) (next pc : ℕ),
      ∀ l ∈ (compileAlts L ops next pc endPc dest ars alts).2.1,
        l ≤ pc + lenAlts (ops.map Operand.isSlot) ars alts
  | _, [], _, _ => by simp [compileAlts]
  | ars, a :: as, next, pc => by
    intro l hl
    simp only [compileAlts, List.mem_cons] at hl
    rcases hl with rfl | hl
    · omega
    · have := compileAlts_starts_le ops endPc dest ars.tail as _ _ l hl
      simp only [List.length_append, fieldsI_length, length_compileTerm, List.map_append,
        fieldOps_isSlot, jmpI_length] at this
      simp only [lenAlts]
      omega

theorem fieldOps_opSize (s n : ℕ) : (fieldOps s n).map opSize = List.replicate n 5 :=
  List.eq_replicate_iff.2 ⟨by simp [fieldOps], fun b hb ↦ by
    simp only [fieldOps, List.map_map, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb; rfl⟩

theorem fieldOps_slots {s n B : ℕ} (h : s + n ≤ B + 1) (ops : List Operand)
    (hops : SlotsLe B ops) :
    SlotsLe B (fieldOps s n ++ ops) := by
  intro off hm
  rcases List.mem_append.1 hm with hm | hm
  · simp only [fieldOps, List.mem_map, List.mem_range, Operand.slot.injEq] at hm
    omega
  · exact hops off hm

end Operands

/-! ## A term's size -/

section Induction

variable {L : Layout} {B : ℕ}

mutual
/-- **A term's code's size** is `sizeTerm`, on its environment's fetch sizes, its constants below
`2^64`. -/
theorem size_compileTerm (hL : SizeOK L B) : ∀ (ops : List Operand) (next pc : ℕ) (dest : Dest)
    (t : Term), TermOK L B t → SlotsLe B ops → DestLe B dest → next + slotsTerm t ≤ B →
    pc + lenTerm (ops.map Operand.isSlot) t < 2 ^ 64 →
    Machine.Program.size (compileTerm L ops next pc dest t).1 =
      sizeTerm (ops.map opSize) dest.isRes t
  | ops, _, _, dest, .position i, hok, hops, hdest, _, _ => by
    rw [compileTerm, size_leafI hL.pool (fun _ h ↦ hops _ (leafOp_slot h)) hdest,
      opSize_leafOp hL ops rfl hok.self]
    rfl
  | ops, _, _, dest, .literal v, hok, hops, hdest, _, _ => by
    rw [compileTerm, size_leafI hL.pool (fun _ h ↦ hops _ (leafOp_slot h)) hdest,
      opSize_leafOp hL ops rfl hok.self]
    rfl
  | ops, _, _, dest, .constructor k [], hok, hops, hdest, _, _ => by
    rw [compileTerm, size_leafI hL.pool (fun _ h ↦ hops _ (leafOp_slot h)) hdest,
      opSize_leafOp hL ops rfl hok.self]
    rfl
  | ops, next, pc, dest, .constructor k (t :: ts), hok, hops, hdest, hnext, hpc => by
    have hn := hok.self
    have hargs : ∀ u ∈ t :: ts, TermOK L B u := fun u hu ↦ hok.child hu
    simp only [slotsTerm] at hnext
    simp only [lenTerm] at hpc
    simp only [NodeOK, recordWidth] at hn
    obtain ⟨hmap, hsl⟩ := compileArgs_ops hL ops hops (t :: ts) next pc
      (fun u hu ↦ (hargs u hu).self) hnext
    have hlen := compileArgs_ops_length L ops next pc (t :: ts)
    simp only [compileTerm, size_append,
      size_compileArgs hL ops next pc (t :: ts) hargs hops hnext (by omega),
      size_ctorI k _ dest hL.pool hsl hdest (by rw [hlen]; omega), hmap, sizeTerm]
    omega
  | ops, next, pc, dest, .primitive o ts, hok, hops, hdest, hnext, hpc => by
    have hargs : ∀ u ∈ ts, TermOK L B u := fun u hu ↦ hok.child hu
    simp only [slotsTerm] at hnext
    simp only [lenTerm] at hpc
    obtain ⟨hmap, hsl⟩ := compileArgs_ops hL ops hops ts next pc
      (fun u hu ↦ (hargs u hu).self) hnext
    have hlen := length_compileArgs L ops next pc ts
    have hfa := fetchAllI_length L (compileArgs L ops next pc ts).2.1
    rw [compileArgs_isSlot] at hfa
    simp only [compileTerm, primI, size_append,
      size_compileArgs hL ops next pc ts hargs hops hnext (by omega),
      size_fetchAllI hL.pool _ hsl, hmap, sizeTerm,
      size_primBodyI (L := L) o (pc + (compileArgs L ops next pc ts).1.length +
        (fetchAllI L (compileArgs L ops next pc ts).2.1).length) dest hL.pool hL.three hL.tag hdest
        (by rw [hlen, hfa]; omega)]
    omega
  | ops, next, pc, dest, .field i t, hok, hops, hdest, hnext, hpc => by
    have hn := hok.self
    have hc := hok.child (w := t) (by simp [Term.children])
    simp only [slotsTerm] at hnext
    simp only [lenTerm] at hpc
    simp only [NodeOK, recordWidth] at hn
    have ho := subOf_ops (next := next) hL (compileTerm L ops (next + 1) pc (.slot next) t) hops
      hc.self
      (by omega)
    have hsz : Machine.Program.size (subOf (operand? L ops t) next
        (compileTerm L ops (next + 1) pc (.slot next) t)).1 =
        if isLeaf t then 0 else sizeTerm (ops.map opSize) false t := by
      by_cases hlf : isLeaf t = true
      · simp [operand?_of_leaf hlf, subOf, hlf, size_nil]
      · simp only [Bool.not_eq_true] at hlf
        simp only [hlf, Bool.false_eq_true, ite_false] at hnext hpc ⊢
        simp only [operand?_of_not_leaf hlf, subOf]
        exact size_compileTerm hL ops (next + 1) pc (.slot next) t hc hops
          (show next ≤ B by omega) (by omega) (by omega)
    simp only [compileTerm]
    generalize subOf (operand? L ops t) next (compileTerm L ops (next + 1) pc (.slot next) t) = r
      at ho hsz ⊢
    simp only [size_append, hsz, size_fieldI i r.2.1 dest hL.pool ho.2 hdest (by omega), ho.1,
      sizeTerm]
    omega
  | ops, next, pc, dest, .case t alts ars, hok, hops, hdest, hnext, hpc => by
    have hn := hok.self
    have hc := hok.child (w := t) (by simp [Term.children])
    have halts : ∀ a ∈ alts, TermOK L B a :=
      fun a ha ↦ hok.child (by simp [Term.children, ha])
    simp only [slotsTerm] at hnext
    simp only [lenTerm] at hpc
    simp only [NodeOK, recordWidth] at hn
    have ho := subOf_ops (next := next) hL (compileTerm L ops (next + 1) pc (.slot next) t) hops
      hc.self (by omega)
    have hl := subOf_length (L := L) (next := next)
      (length_compileTerm L ops (next + 1) pc (.slot next) t)
    have hsl := subOf_isSlot L ops t next (compileTerm L ops (next + 1) pc (.slot next) t)
    have hs := subOf_snd (L := L) (ops := ops)
      (compileTerm_snd L ops (next + 1) pc (.slot next) t)
    have hsz : Machine.Program.size (subOf (operand? L ops t) next
        (compileTerm L ops (next + 1) pc (.slot next) t)).1 =
        if isLeaf t then 0 else sizeTerm (ops.map opSize) false t := by
      by_cases hlf : isLeaf t = true
      · simp [operand?_of_leaf hlf, subOf, hlf, size_nil]
      · simp only [Bool.not_eq_true] at hlf
        simp only [hlf, Bool.false_eq_true, ite_false] at hnext hpc ⊢
        simp only [operand?_of_not_leaf hlf, subOf]
        exact size_compileTerm hL ops (next + 1) pc (.slot next) t hc hops
          (show next ≤ B by omega) (by omega) (by omega)
    simp only [compileTerm]
    generalize subOf (operand? L ops t) next (compileTerm L ops (next + 1) pc (.slot next) t) = r
      at ho hl hsl hs hsz ⊢
    have hf := size_fetchI (L := L) (R := rP) hL.pool ho.2 (by simp [rP])
    have hst := compileAlts_starts_le (L := L) ops
      (pc + r.1.length + (fetchI L rP r.2.1 ++ [Instruction.load rG rP]).length +
        dispatchLen alts.length + lenAlts (ops.map Operand.isSlot) ars alts) dest ars alts r.2.2
      (pc + r.1.length + (fetchI L rP r.2.1 ++ [Instruction.load rG rP]).length +
        dispatchLen alts.length)
    have hsa := size_compileAlts hL ops r.2.2
      (pc + r.1.length + (fetchI L rP r.2.1 ++ [Instruction.load rG rP]).length +
        dispatchLen alts.length)
      (pc + r.1.length + (fetchI L rP r.2.1 ++ [Instruction.load rG rP]).length +
        dispatchLen alts.length + lenAlts (ops.map Operand.isSlot) ars alts) dest ars alts halts
      hops hdest (by rw [hs]; omega) (fun x hx ↦ by have := le_foldr_max hx; omega)
      (by simp only [List.length_append, fetchI_length, hl, hsl, List.length_singleton]; omega)
      (by simp only [List.length_append, fetchI_length, hl, hsl, List.length_singleton]; omega)
    have hd := size_dispatchI
      (pc + r.1.length + (fetchI L rP r.2.1 ++ [Instruction.load rG rP]).length)
      (compileAlts L ops r.2.2
        (pc + r.1.length + (fetchI L rP r.2.1 ++ [Instruction.load rG rP]).length +
          dispatchLen alts.length)
        (pc + r.1.length + (fetchI L rP r.2.1 ++ [Instruction.load rG rP]).length +
          dispatchLen alts.length + lenAlts (ops.map Operand.isSlot) ars alts) dest ars alts).2.1
      (by
        simp only [List.length_append, fetchI_length, hl, hsl, List.length_singleton,
          compileAlts_starts_length]
        omega)
      (fun l hl' ↦ by
        have := hst l hl'
        simp only [List.length_append, fetchI_length, hl, hsl, List.length_singleton] at this
        omega)
    rw [compileAlts_starts_length] at hd
    simp only [size_append, hsz, hf, ho.1, sizeTerm, hd, hsa]
    size_simp
  | ops, next, pc, dest, .letIn t b, hok, hops, hdest, hnext, hpc => by
    have hc := hok.child (w := t) (by simp [Term.children])
    have hb := hok.child (w := b) (by simp [Term.children])
    simp only [slotsTerm] at hnext
    simp only [lenTerm] at hpc
    have ho := subOf_ops (next := next) hL (compileTerm L ops (next + 1) pc (.slot next) t) hops
      hc.self (by omega)
    have hl := subOf_length (L := L) (next := next)
      (length_compileTerm L ops (next + 1) pc (.slot next) t)
    have hsl := subOf_isSlot L ops t next (compileTerm L ops (next + 1) pc (.slot next) t)
    have hs := subOf_snd (L := L) (ops := ops)
      (compileTerm_snd L ops (next + 1) pc (.slot next) t)
    have hsz : Machine.Program.size (subOf (operand? L ops t) next
        (compileTerm L ops (next + 1) pc (.slot next) t)).1 =
        if isLeaf t then 0 else sizeTerm (ops.map opSize) false t := by
      by_cases hlf : isLeaf t = true
      · simp [operand?_of_leaf hlf, subOf, hlf, size_nil]
      · simp only [Bool.not_eq_true] at hlf
        simp only [hlf, Bool.false_eq_true, ite_false] at hnext hpc ⊢
        simp only [operand?_of_not_leaf hlf, subOf]
        exact size_compileTerm hL ops (next + 1) pc (.slot next) t hc hops
          (show next ≤ B by omega) (by omega) (by omega)
    simp only [compileTerm]
    generalize subOf (operand? L ops t) next (compileTerm L ops (next + 1) pc (.slot next) t) = r
      at ho hl hsl hs hsz ⊢
    have hops' : SlotsLe B (r.2.1 :: ops) := by
      intro off hm
      rcases List.mem_cons.1 hm with h | h
      · exact ho.2 off h.symm
      · exact hops off h
    have hbody := size_compileTerm hL (r.2.1 :: ops) r.2.2 (pc + r.1.length) dest b hb hops'
      hdest (by rw [hs]; omega) (by rw [hl, List.map_cons, hsl]; omega)
    simp only [List.map_cons, ho.1] at hbody
    simp only [size_append, hsz, hbody, sizeTerm]
  | ops, next, pc, dest, .call f ts, hok, hops, hdest, hnext, hpc => by
    have hn := hok.self
    have hargs : ∀ u ∈ ts, TermOK L B u := fun u hu ↦ hok.child hu
    simp only [slotsTerm] at hnext
    simp only [lenTerm] at hpc
    simp only [NodeOK, callWidth] at hn
    obtain ⟨hmap, hsl⟩ := compileArgs_ops hL ops hops ts next pc
      (fun u hu ↦ (hargs u hu).self) hnext
    have hlen := compileArgs_ops_length L ops next pc ts
    have hl := length_compileArgs L ops next pc ts
    have hi := compileArgs_isSlot L ops next pc ts
    have hsz := size_compileArgs hL ops next pc ts hargs hops hnext (by omega)
    simp only [compileTerm]
    generalize compileArgs L ops next pc ts = r at hmap hsl hlen hl hi hsz ⊢
    simp only [size_append, hsz,
      size_callI f r.2.1 (pc + r.1.length) dest hL.pool hsl hdest (by rw [hlen]; omega)
        (hL.entry f) (by rw [hl, hi]; omega), hmap, sizeTerm]
    omega
  | ops, next, pc, dest, .closure f ts, hok, hops, hdest, hnext, hpc => by
    have hn := hok.self
    have hargs : ∀ u ∈ ts, TermOK L B u := fun u hu ↦ hok.child hu
    simp only [slotsTerm] at hnext
    simp only [lenTerm] at hpc
    simp only [NodeOK, recordWidth] at hn
    obtain ⟨hmap, hsl⟩ := compileArgs_ops hL ops hops ts next pc
      (fun u hu ↦ (hargs u hu).self) hnext
    have hlen := compileArgs_ops_length L ops next pc ts
    have hsz := size_compileArgs hL ops next pc ts hargs hops hnext (by omega)
    simp only [compileTerm]
    generalize compileArgs L ops next pc ts = r at hmap hsl hlen hsz ⊢
    simp only [size_append, hsz,
      size_closureI f r.2.1 dest hL.pool hsl hdest (by rw [hlen]; omega) (hL.entry f), hmap,
      sizeTerm]
    omega
  | ops, next, pc, dest, .applyClosure t ts, hok, hops, hdest, hnext, hpc => by
    have hn := hok.self
    have hc := hok.child (w := t) (by simp [Term.children])
    have hargs : ∀ u ∈ ts, TermOK L B u := fun u hu ↦ hok.child (by simp [Term.children, hu])
    simp only [slotsTerm] at hnext
    simp only [lenTerm] at hpc
    simp only [NodeOK, applyWidth] at hn
    have ho := subOf_ops (next := next) hL (compileTerm L ops (next + 1) pc (.slot next) t) hops
      hc.self (by omega)
    have hl := subOf_length (L := L) (next := next)
      (length_compileTerm L ops (next + 1) pc (.slot next) t)
    have hsl := subOf_isSlot L ops t next (compileTerm L ops (next + 1) pc (.slot next) t)
    have hs := subOf_snd (L := L) (ops := ops)
      (compileTerm_snd L ops (next + 1) pc (.slot next) t)
    have hsz : Machine.Program.size (subOf (operand? L ops t) next
        (compileTerm L ops (next + 1) pc (.slot next) t)).1 =
        if isLeaf t then 0 else sizeTerm (ops.map opSize) false t := by
      by_cases hlf : isLeaf t = true
      · simp [operand?_of_leaf hlf, subOf, hlf, size_nil]
      · simp only [Bool.not_eq_true] at hlf
        simp only [hlf, Bool.false_eq_true, ite_false] at hnext hpc ⊢
        simp only [operand?_of_not_leaf hlf, subOf]
        exact size_compileTerm hL ops (next + 1) pc (.slot next) t hc hops
          (show next ≤ B by omega) (by omega) (by omega)
    simp only [compileTerm]
    generalize subOf (operand? L ops t) next (compileTerm L ops (next + 1) pc (.slot next) t) = r
      at ho hl hsl hs hsz ⊢
    obtain ⟨hmap, hsl'⟩ := compileArgs_ops hL ops hops ts r.2.2 (pc + r.1.length)
      (fun u hu ↦ (hargs u hu).self) (by rw [hs]; omega)
    have hlen := compileArgs_ops_length L ops r.2.2 (pc + r.1.length) ts
    have hla := length_compileArgs L ops r.2.2 (pc + r.1.length) ts
    have hi := compileArgs_isSlot L ops r.2.2 (pc + r.1.length) ts
    have hsa := size_compileArgs hL ops r.2.2 (pc + r.1.length) ts hargs hops (by rw [hs]; omega)
      (by rw [hl]; omega)
    generalize compileArgs L ops r.2.2 (pc + r.1.length) ts = q at hmap hsl' hlen hla hi hsa ⊢
    simp only [size_append, hsz, hsa,
      size_applyI r.2.1 q.2.1 (pc + r.1.length + q.1.length) dest hL.pool hL.three ho.2 hsl' hdest
        (by rw [hlen]; omega) (by rw [hl, hla, hsl, hi]; omega), hmap, ho.1, sizeTerm]
    omega

/-- Arguments' code's size is `sizeArgs`. -/
theorem size_compileArgs (hL : SizeOK L B) :
    ∀ (ops : List Operand) (next pc : ℕ) (ts : List Term),
    (∀ t ∈ ts, TermOK L B t) → SlotsLe B ops → next + slotsArgs ts ≤ B →
    pc + lenArgs (ops.map Operand.isSlot) ts < 2 ^ 64 →
    Machine.Program.size (compileArgs L ops next pc ts).1 = sizeArgs (ops.map opSize) ts
  | _, _, _, [], _, _, _, _ => rfl
  | ops, next, pc, t :: ts, hok, hops, hnext, hpc => by
    have hc := hok t (by simp)
    simp only [slotsArgs] at hnext
    simp only [lenArgs] at hpc
    have hl := subOf_length (L := L) (next := next)
      (length_compileTerm L ops (next + 1) pc (.slot next) t)
    have hs := subOf_snd (L := L) (ops := ops)
      (compileTerm_snd L ops (next + 1) pc (.slot next) t)
    have hsz : Machine.Program.size (subOf (operand? L ops t) next
        (compileTerm L ops (next + 1) pc (.slot next) t)).1 =
        if isLeaf t then 0 else sizeTerm (ops.map opSize) false t := by
      by_cases hlf : isLeaf t = true
      · simp [operand?_of_leaf hlf, subOf, hlf, size_nil]
      · simp only [Bool.not_eq_true] at hlf
        simp only [hlf, Bool.false_eq_true, ite_false] at hnext hpc ⊢
        simp only [operand?_of_not_leaf hlf, subOf]
        exact size_compileTerm hL ops (next + 1) pc (.slot next) t hc hops
          (show next ≤ B by omega) (by omega) (by omega)
    simp only [compileArgs]
    generalize subOf (operand? L ops t) next (compileTerm L ops (next + 1) pc (.slot next) t) = r
      at hl hs hsz ⊢
    simp only [size_append, hsz,
      size_compileArgs hL ops r.2.2 (pc + r.1.length) ts (fun u hu ↦ hok u (by simp [hu])) hops
        (by rw [hs]; omega) (by rw [hl]; omega), sizeArgs]

/-- `case` alternatives' code's size is `sizeAlts`. -/
theorem size_compileAlts (hL : SizeOK L B) : ∀ (ops : List Operand) (next pc endPc : ℕ)
    (dest : Dest) (ars : List ℕ) (alts : List Term),
    (∀ a ∈ alts, TermOK L B a) → SlotsLe B ops → DestLe B dest →
    next + slotsAlts ars alts ≤ B →
    (∀ x ∈ ars, x + 2 ≤ B) → pc + lenAlts (ops.map Operand.isSlot) ars alts < 2 ^ 64 →
    endPc < 2 ^ 64 →
    Machine.Program.size (compileAlts L ops next pc endPc dest ars alts).1 =
      sizeAlts (ops.map opSize) dest.isRes ars alts
  | _, _, _, _, _, _, [], _, _, _, _, _, _, _ => rfl
  | ops, next, pc, endPc, dest, ars, a :: as, hok, hops, hdest, hnext, hars, hpc, hend => by
    have ha := hok a (by simp)
    simp only [slotsAlts] at hnext
    simp only [lenAlts] at hpc
    have hn : ars.headD 0 + 2 ≤ B := by
      cases ars with
      | nil => have := hL.three; simp; omega
      | cons x _ => exact hars x (by simp)
    have hb := size_compileTerm hL (fieldOps next (ars.headD 0) ++ ops) (next + ars.headD 0)
      (pc + 4 * ars.headD 0) dest a ha (fieldOps_slots (by omega) ops hops) hdest (by omega)
      (by rw [List.map_append, fieldOps_isSlot]; omega)
    rw [List.map_append, fieldOps_opSize] at hb
    have hlb := length_compileTerm L (fieldOps next (ars.headD 0) ++ ops) (next + ars.headD 0)
      (pc + 4 * ars.headD 0) dest a
    rw [List.map_append, fieldOps_isSlot] at hlb
    have hsb := compileTerm_snd L (fieldOps next (ars.headD 0) ++ ops) (next + ars.headD 0)
      (pc + 4 * ars.headD 0) dest a
    simp only [compileAlts, size_append,
      size_fieldsI next hL.pool (ars.headD 0) (by omega) (by omega), hb,
      sizeAlts, List.length_append, fieldsI_length, hlb, jmpI_length]
    rw [size_compileAlts hL ops _ (pc + (4 * ars.headD 0 +
      lenTerm (List.replicate (ars.headD 0) true ++ List.map Operand.isSlot ops) a + 2)) endPc dest
      ars.tail as (fun u hu ↦ hok u (by simp [hu])) hops
      hdest (by rw [hsb]; omega) (fun x hx ↦ hars x (List.mem_of_mem_tail hx)) (by omega) hend]
    size_simp
end

end Induction

/-! ## Bodies, prelude, epilogue -/

section Program

variable {L : Layout} {B : ℕ}

theorem argOps_opSize (L : Layout) : (argOps L).map opSize = List.replicate L.argCap 5 :=
  List.eq_replicate_iff.2 ⟨by simp [argOps], fun b hb ↦ by
    simp only [argOps, List.map_map, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb; rfl⟩

/-- A body's size: its prologue's and return's `12`, its term's. -/
theorem size_compileBody (hL : SizeOK L B) (f pc : ℕ) (b : Term) (hok : TermOK L B b)
    (hfs : L.frameSize f ≤ B) (hn : 2 + L.argCap + slotsTerm b ≤ B)
    (hpc : pc + bodyLen L.argCap b < 2 ^ 64) :
    Machine.Program.size (compileBody L f pc b) =
      sizeTerm (List.replicate L.argCap 5) true b + 12 := by
  have hargs : SlotsLe B (argOps L) := by
    intro off hm
    simp only [argOps, List.mem_map, List.mem_range, Operand.slot.injEq] at hm
    omega
  have h := size_compileTerm hL (argOps L) (2 + L.argCap) (pc + 1) .res b hok hargs trivial hn
    (by rw [argOps_isSlot]; simp only [bodyLen] at hpc; omega)
  rw [argOps_opSize] at h
  have h3 := hL.three
  have hp := hL.pool
  simp only [compileBody, prologueI, returnI, size_append, h]
  size_simp

theorem sum_take_add_le {l : List ℕ} :
    ∀ {i x : ℕ}, l[i]? = some x → (l.take i).sum + x ≤ l.sum := by
  induction l with
  | nil => simp
  | cons y l ih =>
    intro i x h
    cases i with
    | zero => simp at h; simp [h]
    | succ i => have := ih (i := i) (by simpa using h); simp; omega

/-- The bodies' sizes, each body's at its entry. -/
theorem size_bodiesCode (hL : SizeOK L B) :
    ∀ (bs : List Term) (f : ℕ), (∀ i b, bs[i]? = some b → TermOK L B b ∧
      L.frameSize (f + i) ≤ B ∧ 2 + L.argCap + slotsTerm b ≤ B ∧
      L.entry (f + i) + bodyLen L.argCap b < 2 ^ 64) →
    Machine.Program.size (bodiesCode L f bs) =
      (bs.map fun b ↦ sizeTerm (List.replicate L.argCap 5) true b + 12).sum
  | [], _, _ => rfl
  | b :: bs, f, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h 0 b rfl
    rw [bodiesCode, size_append, size_compileBody hL f (L.entry f) b h1 h2 h3 h4,
      size_bodiesCode hL bs (f + 1) (fun i b' hb' ↦ by
        have := h (i + 1) b' (by simpa using hb')
        rwa [show f + (i + 1) = f + 1 + i by omega] at this),
      List.map_cons, List.sum_cons]

theorem size_range_const (a : ℕ) : ∀ m, a + m ≤ 2 ^ 64 →
    Machine.Program.size ((List.range m).map fun n ↦ Instruction.const (a + n) n) = 2 * m
  | 0, _ => rfl
  | m + 1, h => by
    rw [List.range_succ, List.map_append, size_append, size_range_const a m (by omega)]
    size_simp

theorem size_dataI : ∀ (base : ℕ) (cs : List ℕ), base + cs.length ≤ 2 ^ 64 →
    Machine.Program.size (dataI base cs) = cs.length + (cs.map limbs).sum
  | _, [], _ => rfl
  | base, c :: cs, h => by
    simp only [List.length_cons] at h
    rw [dataI, size_cons, size_dataI (base + 1) cs (by omega), List.length_cons]
    size_simp

mutual
theorem litEnc_limbs : ∀ (p : ℕ) (v : MachineValue), p + litCells v < 2 ^ 64 →
    ((litEnc p v).2.map limbs).sum = litLimbs v
  | _, .nat _, _ | _, .closure _ _, _ => rfl
  | p, .constructor k fs, h => by
    have := litEncList_limbs (p + 1 + fs.length) fs (by simp only [litCells] at h; omega)
    simp only [litEnc, litLimbs, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    omega
  | p, .array ⟨xs⟩, h => by
    have := litEncList_limbs (p + 1 + xs.length) xs (by simp only [litCells] at h; omega)
    simp only [litEnc, litLimbs, List.map_cons, List.map_append, List.sum_cons, List.sum_append]
    omega

theorem litEncList_limbs : ∀ (q : ℕ) (vs : List MachineValue), q + litCellsList vs < 2 ^ 64 →
    ((litEncList q vs).1.map limbs).sum + ((litEncList q vs).2.map limbs).sum = litLimbsList vs
  | _, [], _ => rfl
  | q, v :: vs, h => by
    simp only [litCellsList] at h
    have h1 := litEnc_limbs q v (by omega)
    have h2 := litEncList_limbs (q + litCells v) vs (by omega)
    have hw : limbs (litEnc q v).1 = wordLimbs v := by
      match v with
      | .nat _ => rfl
      | .closure _ _ => simp only [litEnc, wordLimbs]; exact limbs_zero
      | .constructor _ _ => simp only [litEnc, wordLimbs]; exact limbs_eq_one (by omega)
      | .array ⟨_⟩ => simp only [litEnc, wordLimbs]; exact limbs_eq_one (by omega)
    simp only [litEncList, litLimbsList, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, hw]
    omega
end

theorem litData_limbs : ∀ (base : ℕ) (lits : List MachineValue),
    base + (lits.map litCells).sum < 2 ^ 64 →
    ((litData base lits).map limbs).sum = (lits.map litLimbs).sum
  | _, [], _ => rfl
  | base, v :: vs, h => by
    simp only [List.map_cons, List.sum_cons] at h
    simp only [litData, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      litEnc_limbs base v (by omega), litData_limbs (base + litCells v) vs (by omega)]

end Program

section Compile

variable {P : MachineProgram}

theorem sum_take_le (l : List ℕ) (i : ℕ) : (l.take i).sum ≤ l.sum := by
  induction l generalizing i with
  | nil => simp
  | cons y l ih => cases i <;> simp [ih]

theorem entry_le_compileLength (f : ℕ) : (layoutOf P).entry f ≤ compileLength P := by
  have := sum_take_le (P.toList.map (bodyLen (layoutOf P).argCap)) f
  rw [layoutOf_entry, compileLength]
  omega

/-- The layout's bounds within a supported program, `B` its pool's size. -/
theorem sizeOK_layoutOf (hP : compileLength P < 2 ^ 64) :
    SizeOK (layoutOf P) (layoutOf P).poolSize where
  pool := by
    have := heapBase_lt_compileLength P
    simp only [layoutOf_heapBase, layoutOf_jtBase, layoutOf_tagBase] at this
    omega
  three := by rw [layoutOf_poolSize]; omega
  tag := by
    have := heapBase_lt_compileLength P
    simp only [layoutOf_heapBase, layoutOf_jtBase] at this
    omega
  lit v := lt_of_le_of_lt (litAddr_le_heapBase v) (lt_trans (heapBase_lt_compileLength P) hP)
  entry f := lt_of_le_of_lt (entry_le_compileLength f) hP

theorem termOK_of_mem (hP : compileLength P < 2 ^ 64) {f : ℕ} {b : Term}
    (hb : P.toList[f]? = some b) : TermOK (layoutOf P) (layoutOf P).poolSize b := by
  intro u hu
  have hin : InProgram P u := ⟨f, b, by simpa using hb, hu⟩
  have hr := recordWidth_le_poolSize hin
  have hc := le_termsMax_of_inProgram callWidth hin
  have ha := le_termsMax_of_inProgram applyWidth hin
  have ht := emptyTag_lt_tagCount hin
  have hH := heapBase_lt_compileLength P
  have hA := layoutOf_argCap (P := P)
  have hM := layoutOf_maxFrame (P := P)
  simp only [layoutOf_heapBase, layoutOf_jtBase] at hH
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem size_compile_bodies (hP : compileLength P < 2 ^ 64) :
    Machine.Program.size (bodiesCode (layoutOf P) 0 P.toList) =
      (P.toList.map fun b ↦ sizeTerm (List.replicate (layoutOf P).argCap 5) true b + 12).sum := by
  refine size_bodiesCode (sizeOK_layoutOf hP) P.toList 0 fun i b hb ↦ ?_
  rw [Nat.zero_add]
  have hm := List.mem_of_getElem? hb
  refine ⟨termOK_of_mem hP hb, le_trans (frameSize_le_maxFrame i) ?_, ?_, ?_⟩
  · rw [layoutOf_poolSize]; omega
  · have := slotsTerm_le_slotsMax hm
    have := layoutOf_maxFrame (P := P)
    rw [layoutOf_poolSize]; omega
  · have := sum_take_add_le (l := P.toList.map (bodyLen (layoutOf P).argCap)) (i := i)
      (x := bodyLen (layoutOf P).argCap b) (by simp [hb])
    rw [layoutOf_entry]
    simp only [compileLength] at hP
    omega

theorem size_preludeCode (hP : compileLength P < 2 ^ 64) :
    Machine.Program.size (preludeCode (layoutOf P) P) =
      2 * (layoutOf P).poolSize + 2 * (layoutOf P).tagCount + jtSizeOf P.toList +
        dataSizeOf P.toList + 60 := by
  have hH := heapBase_lt_compileLength P
  have hlen : (layoutOf P).poolSize + (layoutOf P).tagCount + (layoutOf P).jtSize + 41 ≤
      compileLength P := by
    simp only [compileLength, preludeLen, epilogueLen]; omega
  have he : (layoutOf P).entry 0 = (layoutOf P).poolSize + (layoutOf P).tagCount +
      (layoutOf P).jtSize + 41 := by
    simp [layoutOf_entry, preludeLen, epilogueLen]
  have hd := litData_length (layoutOf P).jtBase (termsLits P.toList)
  have hl := litData_limbs (layoutOf P).jtBase (termsLits P.toList) (by
    have := layoutOf_heapBase (P := P)
    rw [layoutOf_jtSize] at this
    omega)
  rw [← layoutOf_jtSize] at hd
  have hj : jtSizeOf P.toList = (layoutOf P).jtSize := rfl
  have hb := layoutOf_heapBase (P := P)
  have hjb := layoutOf_jtBase (P := P)
  have htb := layoutOf_tagBase (P := P)
  have hpb : (layoutOf P).poolBase = 16 := rfl
  simp only [preludeCode, size_append,
    size_range_const (layoutOf P).poolBase (layoutOf P).poolSize (by omega),
    size_range_const (layoutOf P).tagBase (layoutOf P).tagCount (by omega),
    size_dataI (layoutOf P).jtBase (litData (layoutOf P).jtBase (termsLits P.toList)) (by omega),
    hd, hl, he, readInputI, hj, dataSizeOf]
  size_simp

theorem size_epilogueCode (L : Layout) (pc endPc : ℕ) (hpool : L.poolBase + 2 < 2 ^ 64)
    (hpc : pc + 7 < 2 ^ 64) (hend : endPc < 2 ^ 64) :
    Machine.Program.size (epilogueCode L pc endPc) = 29 := by
  simp only [epilogueCode]
  size_simp

end Compile

/-- **The size of `compile P`** is `ramSize P`. -/
theorem compile_size {P : MachineProgram} (hP : RamSupported P = true)
    (_h64 : ramLength P < 2 ^ 64) : (compile P).size = ramSize P := by
  have h := compileLength_lt hP
  have hL := sizeOK_layoutOf h
  have hlen : preludeLen (layoutOf P) + 7 < 2 ^ 64 := by
    simp only [compileLength] at h; simp only [epilogueLen] at h; omega
  rw [compile, size_append, size_append, size_preludeCode h,
    size_epilogueCode _ _ _ (by have := hL.pool; have := hL.three; omega) hlen h,
    size_compile_bodies h]
  have e : (Array.mk P.toList : MachineProgram) = P := rfl
  simp only [ramSize, ramSizeOf, sizeCore, e]
  omega

/-- `ramLength P` is the length the compiler computes. -/
theorem ramLength_eq (P : MachineProgram) : ramLength P = compileLength P := by
  have e : (Array.mk P.toList : MachineProgram) = P := rfl
  simp only [ramLength, ramLengthOf, lengthCore, compileLength, preludeLen, jtSizeOf, e]
  rw [← layoutOf_jtSize]
  omega

/-- **The length of `compile P`** is `ramLength P`. -/
theorem compile_length_eq (P : MachineProgram) : (compile P).length = ramLength P := by
  rw [compile_length, ramLength_eq]

/-! ## `ofList` as a list -/

theorem IncrFrom.le :
    ∀ {k : ℕ} {l : List (ℕ × Term)}, IncrFrom k l → ∀ p ∈ l, k ≤ p.1
  | _, [], _, _, hp => by cases hp
  | k, (i, b) :: l, h, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h.1
    · have := IncrFrom.le h.2 p hp; have := h.1; omega

theorem replicate_set (F b : Term) {m j : ℕ} (h : j < m) :
    (List.replicate m F).set j b = List.replicate j F ++ b :: List.replicate (m - j - 1) F := by
  have e : List.replicate m F = List.replicate j F ++ F :: List.replicate (m - j - 1) F := by
    rw [← List.replicate_succ, ← List.replicate_add]; congr 1; omega
  rw [e, List.set_append_right _ _ (by simp)]
  simp

theorem foldl_set_toList : ∀ (l : List (ℕ × Term)) (k : ℕ) (pre : List Term) (m : ℕ),
    pre.length = k → IncrFrom k l → (∀ p ∈ l, p.1 < k + m) →
    (l.foldl (fun P p ↦ P.setIfInBounds p.1 p.2)
        (Array.mk (pre ++ List.replicate m fillerBody))).toList =
      pre ++ densify k l ++ List.replicate (m - (densify k l).length) fillerBody
  | [], _, _, _, _, _, _ => by simp [densify]
  | (i, b) :: l, k, pre, m, hk, hl, hm => by
    have hi := hm (i, b) (by simp)
    simp only at hi
    have hki := hl.1
    have e : (Array.mk (pre ++ List.replicate m fillerBody)).setIfInBounds i b =
        Array.mk ((pre ++ List.replicate (i - k) fillerBody ++ [b]) ++
          List.replicate (m - (i - k) - 1) fillerBody) := by
      apply Array.toList_inj.1
      rw [Array.toList_setIfInBounds, List.set_append_right _ _ (by omega), hk,
        replicate_set _ _ (by omega)]
      simp
    rw [List.foldl_cons, e, foldl_set_toList l (i + 1) _ (m - (i - k) - 1) (by simp; omega) hl.2
      (fun p hp ↦ by have := hm p (by simp [hp]); omega)]
    simp only [densify, List.length_append, List.length_replicate, List.length_cons,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [show m - (i - k) - 1 - (densify (i + 1) l).length =
      m - (i - k + ((densify (i + 1) l).length + 1)) by omega]

theorem densify_length : ∀ {k : ℕ} {l : List (ℕ × Term)}, IncrFrom k l → l ≠ [] →
    k + (densify k l).length = (l.map (·.1)).foldr max 0 + 1
  | _, [], _, h => absurd rfl h
  | k, [(i, b)], hl, _ => by
    have := hl.1
    simp [densify]; omega
  | k, (i, b) :: c :: l, hl, _ => by
    have ih := densify_length hl.2 (List.cons_ne_nil c l)
    have hc := IncrFrom.le hl.2 c (by simp)
    have hmax := le_foldr_max (x := c.1) (ars := (c :: l).map (·.1)) (by simp)
    simp only [densify, List.length_append, List.length_replicate, List.length_cons] at ih ⊢
    simp only [List.map_cons, List.foldr_cons] at hmax ih ⊢
    have := hl.1
    rw [Nat.max_eq_right (by omega)]
    omega

/-- `IncrFrom`, decided. -/
def incrFromB : ℕ → List (ℕ × Term) → Bool
  | _, [] => true
  | k, (i, _) :: l => Nat.ble k i && incrFromB (i + 1) l

theorem IncrFrom.of_incrFromB :
    ∀ {k : ℕ} {l : List (ℕ × Term)}, incrFromB k l = true → IncrFrom k l
  | _, [], _ => trivial
  | _, (_, _) :: _, h => by
    simp only [incrFromB, Bool.and_eq_true, Nat.ble_eq] at h
    exact ⟨h.1, IncrFrom.of_incrFromB h.2⟩

/-- **`ofList`'s bodies**, its indices increasing from `0`: `densify 0 l`. -/
theorem ofList_toList {l : List (ℕ × Term)} (hl : IncrFrom 0 l) (hne : l ≠ []) :
    (MachineProgram.ofList l).toList = densify 0 l := by
  have e : Array.replicate ((l.map (·.1)).foldr max 0 + 1) fillerBody =
      Array.mk ([] ++ List.replicate ((l.map (·.1)).foldr max 0 + 1) fillerBody) :=
    Array.toList_inj.1 (by simp)
  have h := foldl_set_toList l 0 [] ((l.map (·.1)).foldr max 0 + 1) rfl hl (fun p hp ↦ by
    have := le_foldr_max (x := p.1) (ars := l.map (·.1)) (List.mem_map_of_mem hp); omega)
  have hd := densify_length hl hne
  rw [← e] at h
  simp only [MachineProgram.ofList]
  rw [h, show (l.map (·.1)).foldr max 0 + 1 - (densify 0 l).length = 0 by omega]
  simp

/-- `ramSize` of `ofList l`: `ramSizeOf` of its bodies in order. -/
theorem ramSize_ofList {l : List (ℕ × Term)} (hl : IncrFrom 0 l) (hne : l ≠ []) :
    ramSize (MachineProgram.ofList l) = ramSizeOf (densify 0 l) := by
  rw [ramSize, ofList_toList hl hne]

theorem ramLength_ofList {l : List (ℕ × Term)} (hl : IncrFrom 0 l) (hne : l ≠ []) :
    ramLength (MachineProgram.ofList l) = ramLengthOf (densify 0 l) := by
  rw [ramLength, ofList_toList hl hne]

theorem layoutOf_ofList {l : List (ℕ × Term)} (hl : IncrFrom 0 l) (hne : l ≠ []) :
    layoutOf (MachineProgram.ofList l) = layoutOf ⟨densify 0 l⟩ := by
  rw [← ofList_toList hl hne]

/-- Support, from the bodies: no literal holds a closure, the code is shorter than `2^64`. -/
theorem ramSupported_iff (P : MachineProgram) :
    RamSupported P = true ↔ termsMax badLiteral P.toList = 0 ∧ ramLength P < 2 ^ 64 := by
  simp [RamSupported, ramLength_eq]

/-! ## The static data per body

For an evaluation that must not walk a large literal: the static data's length and limbs, and the
support of literals, are sums (a maximum) over the bodies, which a filter on the index splits. -/

theorem termsLits_append (a b : List Term) : termsLits (a ++ b) = termsLits a ++ termsLits b := by
  induction a with
  | nil => rfl
  | cons t a ih => simp [termsLits, ih]

theorem termsLits_densify : ∀ (k : ℕ) (l : List (ℕ × Term)),
    termsLits (densify k l) = (l.map fun p ↦ termLits p.2).flatten
  | _, [] => rfl
  | k, (i, b) :: l => by
    have h : termsLits (List.replicate (i - k) fillerBody) = [] := by
      induction i - k with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, termsLits, termLits, isDataLit, ih]
    simp [densify, termsLits_append, h, termsLits, termsLits_densify (i + 1) l]

/-- The static data's length, per body. -/
theorem jtSizeOf_densify (k : ℕ) (l : List (ℕ × Term)) :
    jtSizeOf (densify k l) = (l.map fun p ↦ ((termLits p.2).map litCells).sum).sum := by
  rw [jtSizeOf, termsLits_densify]
  induction l with
  | nil => rfl
  | cons p l ih => simp [List.map_flatten, List.sum_flatten] at ih ⊢; exact ih

/-- The static data's limbs, per body. -/
theorem dataSizeOf_densify (k : ℕ) (l : List (ℕ × Term)) :
    dataSizeOf (densify k l) = (l.map fun p ↦ ((termLits p.2).map litLimbs).sum).sum := by
  rw [dataSizeOf, termsLits_densify]
  induction l with
  | nil => rfl
  | cons p l ih => simp [List.map_flatten, List.sum_flatten] at ih ⊢; exact ih

/-- A sum over a list: over the entries `p` keeps and over the others. -/
theorem sum_map_split {α : Type} (f : α → ℕ) (p : α → Bool) (l : List α) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun x ↦ !p x).map f).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h, ih] <;> omega

/-- The static data's length: the bodies at index `i` and the others. -/
theorem jtSizeOf_densify_split (k : ℕ) (l : List (ℕ × Term)) (i : ℕ) :
    jtSizeOf (densify k l) =
      ((l.filter fun p ↦ p.1 == i).map fun p ↦ ((termLits p.2).map litCells).sum).sum +
        ((l.filter fun p ↦ !(p.1 == i)).map fun p ↦ ((termLits p.2).map litCells).sum).sum := by
  rw [jtSizeOf_densify]; exact sum_map_split _ _ _

/-- The static data's limbs: the bodies at index `i` and the others. -/
theorem dataSizeOf_densify_split (k : ℕ) (l : List (ℕ × Term)) (i : ℕ) :
    dataSizeOf (densify k l) =
      ((l.filter fun p ↦ p.1 == i).map fun p ↦ ((termLits p.2).map litLimbs).sum).sum +
        ((l.filter fun p ↦ !(p.1 == i)).map fun p ↦ ((termLits p.2).map litLimbs).sum).sum := by
  rw [dataSizeOf_densify]; exact sum_map_split _ _ _

theorem termsMax_append (g : Term → ℕ) (a b : List Term) :
    termsMax g (a ++ b) = max (termsMax g a) (termsMax g b) := by
  induction a with
  | nil => simp [termsMax]
  | cons t a ih => simp [termsMax, ih, Nat.max_assoc]

/-- No literal of the bodies holds a closure, per body. -/
theorem badLiteral_densify : ∀ (k : ℕ) (l : List (ℕ × Term)),
    termsMax badLiteral (densify k l) = 0 ↔ ∀ p ∈ l, termMax badLiteral p.2 = 0
  | _, [] => by simp [densify, termsMax]
  | k, (i, b) :: l => by
    have h : termsMax badLiteral (List.replicate (i - k) fillerBody) = 0 := by
      induction i - k with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, termsMax, termMax, badLiteral, closureFree, ih]
    simp [densify, termsMax_append, h, termsMax, badLiteral_densify (i + 1) l]

/-! ## A table of numbers as a literal -/

/-- An array of arrays of numbers, as a value. -/
def natTable (rows : List (List ℕ)) : MachineValue :=
  .array (rows.map fun r ↦ MachineValue.array (r.map MachineValue.nat).toArray).toArray

theorem litCellsList_nats (r : List ℕ) : litCellsList (r.map MachineValue.nat) = 0 := by
  induction r with
  | nil => rfl
  | cons x r ih => simp [litCellsList, litCells, ih]

theorem litLimbsList_nats (r : List ℕ) :
    litLimbsList (r.map MachineValue.nat) = (r.map limbs).sum := by
  induction r with
  | nil => rfl
  | cons x r ih => simp [litLimbsList, litLimbs, wordLimbs, ih]

theorem closureFreeList_nats (r : List ℕ) : closureFreeList (r.map MachineValue.nat) = true := by
  induction r with
  | nil => rfl
  | cons x r ih => simp [closureFreeList, closureFree, ih]

/-- A table's cells: its header and row addresses, each row's header and entries. -/
theorem litCells_natTable (rows : List (List ℕ)) :
    litCells (natTable rows) = 1 + rows.length + (rows.map fun r ↦ r.length + 1).sum := by
  have h : ∀ rows : List (List ℕ), litCellsList (rows.map fun r ↦
      MachineValue.array (r.map MachineValue.nat).toArray) =
        (rows.map fun r ↦ r.length + 1).sum := by
    intro rows
    induction rows with
    | nil => rfl
    | cons r rows ih =>
      simp only [List.map_cons, litCellsList, ih, List.sum_cons, litCells, List.length_map,
        litCellsList_nats]
      omega
  simp [natTable, litCells, h]

/-- A table's limbs: one per cell when its numbers and lengths are below `2^64`. -/
theorem litLimbs_natTable (rows : List (List ℕ)) (hx : ∀ r ∈ rows, ∀ x ∈ r, x < 2 ^ 64)
    (hr : ∀ r ∈ rows, r.length < 2 ^ 64) (hn : rows.length < 2 ^ 64) :
    litLimbs (natTable rows) = litCells (natTable rows) := by
  have h : ∀ rows : List (List ℕ), (∀ r ∈ rows, ∀ x ∈ r, x < 2 ^ 64) →
      (∀ r ∈ rows, r.length < 2 ^ 64) → litLimbsList (rows.map fun r ↦
        MachineValue.array (r.map MachineValue.nat).toArray) =
        rows.length + (rows.map fun r ↦ r.length + 1).sum := by
    intro rows hx hr
    induction rows with
    | nil => rfl
    | cons r rows ih =>
      have hs : (r.map limbs).sum = r.length := by
        have : ∀ x ∈ r, limbs x = 1 := fun x h ↦ limbs_eq_one (hx r (by simp) x h)
        rw [List.map_congr_left this]; simp
      simp only [List.map_cons, litLimbsList, wordLimbs, litLimbs, List.length_map,
        litLimbsList_nats, hs, limbs_eq_one (hr r (by simp)), List.sum_cons, List.length_cons,
        ih (fun r' h ↦ hx r' (by simp [h])) (fun r' h ↦ hr r' (by simp [h]))]
      omega
  rw [litCells_natTable]
  simp only [natTable, litLimbs, List.length_map, limbs_eq_one hn]
  rw [h rows hx hr]
  omega

theorem termLits_natTable (rows : List (List ℕ)) :
    termLits (.literal (natTable rows)) = [natTable rows] := by
  simp only [termLits, show isDataLit (natTable rows) = true from rfl, ↓reduceIte]

theorem closureFree_natTable (rows : List (List ℕ)) : closureFree (natTable rows) = true := by
  have h : ∀ rows : List (List ℕ), closureFreeList (rows.map fun r ↦
      MachineValue.array (r.map MachineValue.nat).toArray) = true := by
    intro rows
    induction rows with
    | nil => rfl
    | cons r rows ih => simp [closureFreeList, closureFree, closureFreeList_nats, ih]
  simp [natTable, closureFree, h]

/-! ## Evaluating a program built by `ofList`

Each lemma takes the evaluated numbers as hypotheses, so that an evaluation module states one
`decide +kernel` over the bodies and cites it. -/

/-- The heap's base: the registers, the pool, the tag records, the static data. -/
theorem heapBase_mk (bs : List Term) : (layoutOf ⟨bs⟩).heapBase =
    16 + (layoutOf ⟨bs⟩).poolSize + (layoutOf ⟨bs⟩).tagCount + jtSizeOf bs := by
  rw [layoutOf_heapBase, layoutOf_jtBase, layoutOf_tagBase, layoutOf_jtSize]
  rfl

/-- A program of bodies `l`, evaluated: supported, its compilation's size. -/
theorem eval_ofList {l : List (ℕ × Term)} (hl : incrFromB 0 l = true) (hne : l ≠ [])
    {S N : ℕ}
    (hS : ramSizeOf (densify 0 l) = S) (hN : ramLengthOf (densify 0 l) = N) (h64 : N < 2 ^ 64)
    (hb : termsMax badLiteral (densify 0 l) = 0) :
    RamSupported (MachineProgram.ofList l) = true ∧
      (compile (MachineProgram.ofList l)).size = S := by
  have hi := IncrFrom.of_incrFromB hl
  have hs : RamSupported (MachineProgram.ofList l) = true :=
    (ramSupported_iff _).2 ⟨by rw [ofList_toList hi hne]; exact hb,
      by rw [ramLength_ofList hi hne, hN]; exact h64⟩
  exact ⟨hs, by rw [compile_size hs (by rw [ramLength_ofList hi hne, hN]; exact h64),
    ramSize_ofList hi hne, hS]⟩

/-- A program of bodies `l`, one of them, at index `i`, a table of numbers below `2^64`, the
others evaluated without it: supported, its compilation's size, its static data's length. -/
theorem eval_ofList_table {l : List (ℕ × Term)} (hl : incrFromB 0 l = true) (hne : l ≠ [])
    {i : ℕ} {rows : List (List ℕ)}
    (hf : l.filter (fun p ↦ p.1 == i) = [(i, .literal (natTable rows))])
    (hx : ∀ r ∈ rows, ∀ x ∈ r, x < 2 ^ 64) (hr : ∀ r ∈ rows, r.length < 2 ^ 64)
    (hn : rows.length < 2 ^ 64) {A B J D : ℕ}
    (hA : sizeCore (densify 0 l) = A) (hB : lengthCore (densify 0 l) = B)
    (hJ : ((l.filter fun p ↦ !(p.1 == i)).map
      fun p ↦ ((termLits p.2).map litCells).sum).sum = J)
    (hD : ((l.filter fun p ↦ !(p.1 == i)).map
      fun p ↦ ((termLits p.2).map litLimbs).sum).sum = D)
    (hbad : (l.filter fun p ↦ !(p.1 == i)).all (fun p ↦ termMax badLiteral p.2 == 0) = true)
    (h64 : B + J + litCells (natTable rows) < 2 ^ 64) :
    RamSupported (MachineProgram.ofList l) = true ∧
      (compile (MachineProgram.ofList l)).size = A + J + D + 2 * litCells (natTable rows) ∧
      jtSizeOf (densify 0 l) = J + litCells (natTable rows) := by
  have hj : jtSizeOf (densify 0 l) = J + litCells (natTable rows) := by
    rw [jtSizeOf_densify_split 0 l i, hf, hJ]
    simp [termLits_natTable]
    omega
  have hd : dataSizeOf (densify 0 l) = D + litCells (natTable rows) := by
    rw [dataSizeOf_densify_split 0 l i, hf, hD]
    simp [termLits_natTable, litLimbs_natTable rows hx hr hn]
    omega
  have hb : termsMax badLiteral (densify 0 l) = 0 := by
    rw [badLiteral_densify]
    intro p hp
    by_cases h : (p.1 == i) = true
    · have hm : p ∈ l.filter (fun p ↦ p.1 == i) := List.mem_filter.2 ⟨hp, h⟩
      rw [hf, List.mem_singleton] at hm
      subst hm
      rw [termMax, badLiteral, closureFree_natTable]
      rfl
    · have hm : p ∈ l.filter (fun p ↦ !(p.1 == i)) :=
        List.mem_filter.2 ⟨hp, by simpa using h⟩
      exact beq_iff_eq.1 (List.all_eq_true.1 hbad p hm)
  have e := eval_ofList hl hne (S := A + J + D + 2 * litCells (natTable rows))
    (N := B + J + litCells (natTable rows))
    (by rw [ramSizeOf, hA, hj, hd]; omega) (by rw [ramLengthOf, hB, hj]; omega) h64 hb
  exact ⟨e.1, e.2, hj⟩

end

end LeanVM.Ram
