/-
  LeanVM.Arithmetization.Completeness.Rows

  The row of an instruction executed at a state: the table it belongs to, the raw row, and what
  it sends on the bus as a function of the state, the successor and the read counts.
-/

module

public import LeanVM.Arithmetization.Sends
public import LeanVM.Arithmetization.Completeness.KeccakRow
public import LeanVM.Arithmetization.Completeness.Skeletons
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The row of an executed instruction

The witness of `constraintCompleteness` writes one row per executed state, in the table of the
opcode the program holds there. `rowOf mem sk cnt rbc` is that row for the skeleton `sk` (a
state, the instruction fetched there, and for a `KECCAK` its position, previous state and hinted
value) over the
image `mem`: the typed row of `Arithmetization.Tables` (`xorRowOf` and its siblings, with the `JUMP`
table's honest local witnesses appended), as a raw row. Its memory reads carry the counts
`cnt 0, cnt 1, …` in the order the circuit reads them, and its bytecode read the count `rbc`.

`canonSends` is what any such row sends, up to the order on each channel: the state pull and push,
the bytecode pull and push of `busEntry ins` at `pc`, per read a memory pull of `(addr, count, v)`
and a push of `(addr, g·count, v)` (`sendsOf`), the cancelled pairs of the reads the row does not
make (`skipsOf`: a `KECCAK`'s gated cells its flags leave off, pulled and pushed as one tuple at
count `1`). `readAddrs` lists the cells an instruction reads, and the memory reads of the row
are those cells with the limbs the image holds there. The master lemma `rowOf_sends` says that if
the instruction executes from the skeleton's state to `next` (and a `KECCAK` holds at its position)
then on every channel the row sends a permutation of `canonSends`; the permutation is only for a
`KECCAK`, whose circuit interleaves its gated reads with its cancelled pairs.

## Wrong readings excluded

* The messages carry the limbs the image holds, not the row's own formulas: the third read of an
  `XOR` row carries `v_A + v_B`, and that this is the word at `fp·o_C` is the execution's
  (`xor_refines_iff`), never the row's. A row for an instruction that does not execute sends
  something else, and the bus rejects it.
* The `DEREF` target cell is `p·o_2` for the pointer `p` the image holds at `fp·o_1`, not
  `fp·o_2`: its address is the one read that depends on another.
* A `KECCAK`'s gated cell its flags leave off is no read: its pull and push carry one tuple, at
  count `1`, and cancel; it neither needs the image to hold the cell nor bumps its count.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics
open Air.Flat (Component)

/-! ## The cells an instruction reads -/

/-- Whether a `KECCAK` with the flags `f` makes each of its thirteen reads, in the circuit's order:
the nine message cells (cell `0` but under `dig`, cell `3` but under `start` and `nodeR`, cell `4`
but under `nodeL`), the token under a link, the first output cell under `w0`, the second under
`w1`, the token it writes under `more`. -/
def keccakGates (f : KeccakFlags) : List Bool :=
  [!f.dig, true, true, !(f.start || f.nodeR), !f.nodeL, true, true, true, true, f.linked, f.w0,
    f.w1, f.more]

/-- The addresses of a `KECCAK`'s thirteen reads, in the circuit's order. -/
def keccakAddrs (fp : K) (om : Vector K 6) (orun ob8 otok oout : K) : List K :=
  [fp * om[0], fp * om[1], fp * om[2], fp * om[3], fp * om[4], fp * om[5], fp * (g ^ 0 * orun),
    fp * (g ^ 1 * orun), fp * ob8, fp * otok, fp * oout, fp * (g * oout), fp * (g ^ 2 * oout)]

/-- The cells an instruction reads, in the order its row's reads carry them (the circuits'
order): the operand cells; for `DEREF` the pointer cell `fp·o₁`, the pointer's target `p·o₂`
(`p` the low limb of the word at `fp·o₁`) and the local cell `fp·o₃`; for `KECCAK` the cells its
flags make it read (`keccakGates`). -/
noncomputable def readAddrs {κ : ℕ} (mem : MemoryImage κ) (fp : K) : LeanIsaInstruction → List K
  | .xor oA oB oC => [fp * oA, fp * oB, fp * oC]
  | .mulNative oA oB oC => [fp * oA, fp * oB, fp * oC]
  | .setConstant o _ => [fp * o]
  | .deref o1 o2 o3 _ => [fp * o1, (mem.limbsAt (fp * o1))[0] * o2, fp * o3]
  | .jump oc od of => [fp * oc, fp * od, fp * of]
  | .keccak om orun ob8 otok oout _ f =>
      (((keccakGates f).zip (keccakAddrs fp om orun ob8 otok oout)).filter (·.1)).map (·.2)

/-- The reads of an instruction's row: each cell it reads, with its count (`cnt` at its position)
and the limbs the image holds there. -/
noncomputable def readsOf {κ : ℕ} (mem : MemoryImage κ) (fp : K) (cnt : ℕ → K) (ins :
    LeanIsaInstruction) :
    List (K × K × Vector K 2) :=
  (readAddrs mem fp ins).mapIdx fun j a ↦ (a, cnt j, mem.limbsAt a)

/-! ## The `KECCAK` row's counts and cancelled pairs -/

/-- The counts of gated reads: a read made takes the next count, `cnt n`, one not made `1`. -/
def gatedCnts (cnt : ℕ → K) : ℕ → List Bool → List K
  | _, [] => []
  | n, b :: bs => (if b then cnt n else 1) :: gatedCnts cnt (if b then n + 1 else n) bs

/-- A `KECCAK` row's thirteen read counts in the circuit's order (`gatedCnts`). -/
noncomputable def keccakCnt (f : KeccakFlags) (cnt : ℕ → K) : Vector K 13 :=
  Vector.ofFn fun j ↦ (gatedCnts cnt 0 (keccakGates f)).getD j 1

/-- A `KECCAK` row's thirteen reads in the circuit's order: whether its flags make each, the
address, and the limbs the circuit carries (the row's own formulas, `keccak_sends_gen`). -/
def keccakItems (r : KeccakRow K) (f : KeccakFlags) : List (Bool × K × Vector K 2) :=
  [(!f.dig, r.fp * r.om[0], #v[r.lin[0] + r.inw[0] * r.lin[0] + r.inw[0] * r.fill0 + r.inw[5] * r.prev[0] + r.inw[21] * r.fill0 + r.inw[22] * r.fill0 + r.inw[23] * r.fill0 + r.inw[24] * r.fill0 + r.inw[25] * r.fill0 + r.inw[26] * r.fill0 + r.inw[27] * r.fill0 + r.inw[28] * r.fill0, r.lin[1] + r.inw[0] * r.lin[1] + r.inw[0] * r.lin[0] + r.inw[5] * r.prev[1] + r.inw[6] * r.prev[0]]),
   (true, r.fp * r.om[1], #v[r.lin[2] + r.inw[0] * r.lin[2] + r.inw[0] * r.lin[1] + r.inw[5] * r.prev[2] + r.inw[6] * r.prev[1] + r.inw[20] * r.inw[30], r.lin[3] + r.inw[0] * r.lin[3] + r.inw[0] * r.lin[2] + r.inw[5] * r.prev[3] + r.inw[6] * r.prev[2]]),
   (true, r.fp * r.om[2], #v[r.lin[4] + r.inw[0] * r.lin[4] + r.inw[0] * r.lin[3] + r.inw[5] * r.prev[4] + r.inw[6] * r.prev[3] + r.inw[7] * r.lin[3] + r.inw[7] * r.inw[33], r.lin[5] + r.inw[0] * r.lin[5] + r.inw[0] * r.lin[4] + r.inw[5] * r.prev[5] + r.inw[6] * r.prev[4] + r.imm + r.inw[12] * r.lin[4] + (g ^ 8) * (r.inw[12] * r.inw[34]) + r.inw[13] * r.lin[4] + (g ^ 7) * (r.inw[13] * r.inw[34]) + r.inw[14] * r.lin[4] + (g ^ 6) * (r.inw[14] * r.inw[34]) + r.inw[15] * r.lin[4] + (g ^ 5) * (r.inw[15] * r.inw[34]) + r.inw[16] * r.lin[4] + (g ^ 4) * (r.inw[16] * r.inw[34]) + r.inw[17] * r.lin[4] + (g ^ 3) * (r.inw[17] * r.inw[34]) + r.inw[18] * r.lin[4] + (g ^ 2) * (r.inw[18] * r.inw[34]) + r.inw[19] * r.lin[4] + (g ^ 1) * (r.inw[19] * r.inw[34])]),
   (!(f.start || f.nodeR), r.fp * r.om[3], #v[r.lin[6] + r.inw[0] * r.lin[6] + r.inw[0] * r.lin[5] + r.inw[5] * r.prev[6] + r.inw[6] * r.prev[5] + r.inw[9] * r.prev[0] + r.inw[10] * r.prev[0], r.lin[7] + r.inw[0] * r.lin[7] + r.inw[0] * r.lin[6] + r.inw[5] * r.prev[7] + r.inw[6] * r.prev[6] + r.inw[9] * r.prev[1] + r.inw[10] * r.prev[1]]),
   (!f.nodeL, r.fp * r.om[4], #v[r.lin[8] + r.inw[0] * r.lin[8] + r.inw[0] * r.lin[7] + r.inw[5] * r.prev[8] + r.inw[6] * r.prev[7] + r.inw[8] * r.inw[31] + r.inw[9] * r.prev[25] + r.inw[11] * r.inw[31] + r.inw[11] * r.prev[26] + r.inw[29] * r.inw[38], r.lin[9] + r.inw[0] * r.lin[9] + r.inw[0] * r.lin[8] + r.inw[5] * r.prev[9] + r.inw[6] * r.prev[8] + r.inw[11] * r.prev[27]]),
   (true, r.fp * r.om[5], #v[r.lin[10] + r.inw[0] * r.lin[10] + r.inw[0] * r.lin[9] + r.inw[5] * r.prev[10] + r.inw[6] * r.prev[9] + r.inw[10] * r.inw[32] + r.inw[11] * r.prev[28], r.lin[11] + r.inw[0] * r.lin[11] + r.inw[0] * r.lin[10] + r.inw[5] * r.prev[11] + r.inw[6] * r.prev[10]]),
   (true, r.fp * ((g ^ 0) * r.orun), #v[r.lin[12] + r.inw[0] * r.lin[12] + r.inw[0] * r.lin[11] + r.inw[5] * r.prev[12] + r.inw[6] * r.prev[11], r.lin[13] + r.inw[0] * r.lin[13] + r.inw[0] * r.lin[12] + r.inw[5] * r.prev[13] + r.inw[6] * r.prev[12]]),
   (true, r.fp * ((g ^ 1) * r.orun), #v[r.lin[14] + r.inw[0] * r.lin[14] + r.inw[0] * r.lin[13] + r.inw[5] * r.prev[14] + r.inw[6] * r.prev[13], r.lin[15] + r.inw[0] * r.lin[15] + r.inw[0] * r.lin[14] + r.inw[5] * r.prev[15] + r.inw[6] * r.prev[14]]),
   (true, r.fp * r.ob8, #v[r.lin[16] + r.inw[0] * r.lin[16] + r.inw[0] * r.lin[15] + r.inw[5] * r.prev[16] + r.inw[6] * r.prev[15], r.fill0 + r.inw[0] * r.fill0 + r.inw[0] * r.lin[16] + r.inw[6] * r.prev[16]]),
   (f.linked, r.fp * r.otok, #v[r.inw[5] * r.idx + r.inw[6] * r.idx + r.inw[9] * r.idx + r.inw[10] * r.idx + r.inw[11] * r.idx, 0]),
   (f.w0, r.fp * r.oout, #v[r.out[0] + r.inw[21] * (r.out[0] + r.out[0]) + r.inw[22] * (r.out[28] + r.inw[35] + r.out[0]) + r.inw[23] * (r.out[27] + r.inw[36] + r.out[0]) + r.inw[24] * (r.out[26] + r.inw[37] + r.out[0]) + r.inw[25] * (r.fill0 + r.out[0]) + r.inw[26] * (r.fill0 + r.out[0]) + r.inw[27] * (r.fill0 + r.out[0]) + r.inw[28] * (r.fill0 + r.out[0]), r.out[1] + r.inw[21] * (r.out[1] + r.out[1]) + r.inw[22] * (r.out[31] + r.out[1]) + r.inw[23] * (r.out[30] + r.out[1]) + r.inw[24] * (r.out[29] + r.out[1]) + r.inw[25] * (r.out[0] + r.out[1]) + r.inw[26] * (r.out[28] + r.inw[35] + r.out[1]) + r.inw[27] * (r.out[27] + r.inw[36] + r.out[1]) + r.inw[28] * (r.out[26] + r.inw[37] + r.out[1])]),
   (f.w1, r.fp * (g * r.oout), #v[r.out[2] + r.inw[3] * r.out[2] + r.inw[3] * r.out[25] + r.inw[21] * (r.out[25] + r.fill1 + r.inw[35] + r.out[2]) + r.inw[22] * (r.out[34] + r.fill1 + r.inw[36] + r.out[2]) + r.inw[23] * (r.out[33] + r.fill1 + r.inw[37] + r.out[2]) + r.inw[24] * (r.out[32] + r.out[2]) + r.inw[25] * (r.out[1] + r.out[2]) + r.inw[26] * (r.out[31] + r.out[2]) + r.inw[27] * (r.out[30] + r.out[2]) + r.inw[28] * (r.out[29] + r.out[2]), r.out[3] + r.inw[3] * r.out[3] + r.inw[21] * (r.fill0 + r.out[3]) + r.inw[22] * (r.fill0 + r.out[3]) + r.inw[23] * (r.fill0 + r.out[3]) + r.inw[24] * (r.fill0 + r.out[3]) + r.inw[25] * (r.out[25] + r.fill1 + r.inw[35] + r.out[3]) + r.inw[26] * (r.out[34] + r.fill1 + r.inw[36] + r.out[3]) + r.inw[27] * (r.out[33] + r.fill1 + r.inw[37] + r.out[3]) + r.inw[28] * (r.out[32] + r.out[3])]),
   (f.more, r.fp * ((g ^ 2) * r.oout), #v[g * (r.inw[4] * r.idx), 0])]

/-- Gated reads `(made, addr, v)` with their counts: a read made takes the next count, `cnt n`, one
not made `1`. -/
def withCnts (cnt : ℕ → K) : ℕ → List (Bool × K × Vector K 2) → List (Bool × K × K × Vector K 2)
  | _, [] => []
  | n, (b, a, v) :: L => (b, a, if b then cnt n else 1, v) :: withCnts cnt (if b then n + 1 else n) L

/-- The `KECCAK` row of a skeleton, with the read counts `cnt` and the bytecode count `rbc`. -/
noncomputable def keccakRowOfSk {κ : ℕ} (mem : MemoryImage κ) (sk : Skel) (om : Vector K 6)
    (orun ob8 otok oout imm : K) (f : KeccakFlags) (cnt : ℕ → K) (rbc : K) : KeccakRow K :=
  keccakRowOf mem sk.pc sk.fp om orun ob8 otok oout imm f sk.pos sk.prev sk.hint (keccakCnt f cnt)
    rbc

/-- The cancelled pairs of a skeleton's row with the read counts `cnt`: a `KECCAK`'s reads its flags
leave off, each at its address, at count `1`, with the limbs the circuit carries there; none for
any other instruction. -/
noncomputable def skipsOf {κ : ℕ} (mem : MemoryImage κ) (sk : Skel) (cnt : ℕ → K) :
    List (K × K × Vector K 2) :=
  match sk.ins with
  | .keccak om orun ob8 otok oout imm f =>
      ((keccakItems (keccakRowOfSk mem sk om orun ob8 otok oout imm f cnt 1) f).filter
        (!·.1)).map fun x ↦ (x.2.1, 1, x.2.2)
  | _ => []

/-- **What a row sends, up to the order on each channel**: its state step to `next`, its bytecode
read, its memory reads (`readsOf`) and its cancelled pairs (`skipsOf`). -/
noncomputable def canonSends {κ : ℕ} (mem : MemoryImage κ) (sk : Skel) (next : Registers K)
    (cnt : ℕ → K) (rbc : K) : List (String × Array K) :=
  sendsOf sk.pc sk.fp next rbc (busEntry sk.ins) (readsOf mem sk.fp cnt sk.ins) ++
    skipSends (skipsOf mem sk cnt)

/-- Permuted sends carry permuted messages on every channel. -/
theorem chanOf_perm (n : String) {l l' : List (String × Array K)} (h : l.Perm l') :
    (chanOf n l).Perm (chanOf n l') :=
  (h.filter _).map _

/-! ## `XOR`, `MUL_NATIVE`, `SET_CONSTANT`, `DEREF`, `JUMP` -/

/-- The `XOR` row of an execution sends the `XOR` messages: the third read carries the limbs of
the word at `fp·o_C`, which the execution makes the sum. -/
theorem xor_exec_sends {κ : ℕ} {mem : MemoryImage κ} {pc fp oA oB oC : K} {next : Registers K}
    (hexec : execute mem ⟨pc, fp⟩ (.xor oA oB oC) = some next) (rA rB rC rbc : K)
    (data : ProverData K) :
    rowSends (opcodeComponent xorTable)
        (Environment.fromArray (rawRow (xorRowOf mem pc fp oA oB oC rA rB rC rbc)) data) =
      sendsOf pc fp next rbc (busEntry (.xor oA oB oC))
        [(fp * oA, rA, mem.limbsAt (fp * oA)), (fp * oB, rB, mem.limbsAt (fp * oB)),
          (fp * oC, rC, mem.limbsAt (fp * oC))] := by
  obtain ⟨⟨hA, hB⟩, hC, rfl⟩ := (xor_refines_iff _ _ _).mp (xorRowOf_refines hexec rA rB rC rbc)
  rw [rowSends_mk, xor_sends_gen _ _ _ _ (eval_rowVar _ data)]
  simp only [xorRowOf] at hC ⊢
  rw [add_limbs] at hC
  have hC' := MemImage.limbsAt_eq_of_read hC
  simp only [limb_ofLimbs] at hC'
  rw [hC']
  simp [sendsOf, memMsgOf, bcMsgOf, busEntry, Registers.next]

/-- The `MUL_NATIVE` row of an execution sends the `MUL_NATIVE` messages: the third read carries
the limbs of the word at `fp·o_C`, which the execution makes the product. -/
theorem mul_exec_sends {κ : ℕ} {mem : MemoryImage κ} {pc fp oA oB oC : K} {next : Registers K}
    (hexec : execute mem ⟨pc, fp⟩ (.mulNative oA oB oC) = some next) (rA rB rC rbc : K)
    (data : ProverData K) :
    rowSends (opcodeComponent mulTable)
        (Environment.fromArray (rawRow (mulRowOf mem pc fp oA oB oC rA rB rC rbc)) data) =
      sendsOf pc fp next rbc (busEntry (.mulNative oA oB oC))
        [(fp * oA, rA, mem.limbsAt (fp * oA)), (fp * oB, rB, mem.limbsAt (fp * oB)),
          (fp * oC, rC, mem.limbsAt (fp * oC))] := by
  obtain ⟨⟨hA, hB⟩, hC, rfl⟩ := (mul_refines_iff _ _ _).mp (mulRowOf_refines hexec rA rB rC rbc)
  rw [rowSends_mk, mul_sends_gen _ _ _ _ (eval_rowVar _ data)]
  simp only [mulRowOf] at hC ⊢
  rw [mul_limbs] at hC
  have hC' := MemImage.limbsAt_eq_of_read hC
  simp only [limb_ofLimbs] at hC'
  rw [hC']
  simp [sendsOf, memMsgOf, bcMsgOf, busEntry, Registers.next]

/-- The `SET_CONSTANT` row of an execution sends the `SET_CONSTANT` messages: its one read carries
the limbs of the immediate. -/
theorem set_exec_sends {κ : ℕ} {mem : MemoryImage κ} {pc fp o : K} {k : E} {next : Registers K}
    (hexec : execute mem ⟨pc, fp⟩ (.setConstant o k) = some next) (rc rbc : K)
    (data : ProverData K) :
    rowSends (opcodeComponent setTable) (Environment.fromArray (rawRow (setRowOf pc fp o k rc rbc)) data) =
      sendsOf pc fp next rbc (busEntry (.setConstant o k)) [(fp * o, rc, mem.limbsAt (fp *
          o))] := by
  obtain ⟨hk, rfl⟩ := (set_refines_iff _ _ _).mp (setRowOf_refines hexec rc rbc)
  rw [rowSends_mk, set_sends_gen _ _ _ _ (eval_rowVar _ data)]
  simp only [setRowOf] at hk ⊢
  have hk' := MemImage.limbsAt_eq_of_read hk
  simp only [limb_ofLimbs, Vector.getElem_mk] at hk'
  rw [hk']
  simp [sendsOf, memMsgOf, bcMsgOf, busEntry, Registers.next]

/-- The `DEREF` row of an execution sends the `DEREF` messages: the pointer cell carries
`(p, 0)`, the target `p·o₂` the limbs of the mode's source, and the local cell its word. -/
theorem deref_exec_sends {κ : ℕ} {mem : MemoryImage κ} {pc fp o1 o2 o3 : K} {mode : DerefMode}
    {next : Registers K} (hexec : execute mem ⟨pc, fp⟩ (.deref o1 o2 o3 mode) = some next)
    (r1 r2 r3 rbc : K) (data : ProverData K) :
    rowSends (opcodeComponent derefTable)
        (Environment.fromArray (rawRow (derefRowOf mem pc fp o1 o2 o3 mode r1 r2 r3 rbc)) data) =
      sendsOf pc fp next rbc (busEntry (.deref o1 o2 o3 mode))
        [(fp * o1, r1, mem.limbsAt (fp * o1)),
          ((mem.limbsAt (fp * o1))[0] * o2, r2, mem.limbsAt ((mem.limbsAt (fp * o1))[0] * o2)),
          (fp * o3, r3, mem.limbsAt (fp * o3))] := by
  obtain ⟨mode', ⟨hflags, h1, h3⟩, h2, rfl⟩ :=
    (deref_refines_iff _ _ _).mp (derefRowOf_refines hexec r1 r2 r3 rbc)
  rw [rowSends_mk, deref_sends_gen _ _ _ _ (eval_rowVar _ data)]
  simp only [derefRowOf] at hflags h1 h3 h2 ⊢
  obtain ⟨h4, h5⟩ := Prod.ext_iff.mp hflags
  -- the pointer cell holds `(p, 0)`
  have e1 := MemImage.limbsAt_eq_of_read h1
  simp only [limb0_ofLimbs, limb1_ofLimbs] at e1
  have e1' : (mem.limbsAt (fp * o1))[1] = 0 := by rw [e1]; rfl
  -- the target cell holds the limbs of the mode's source
  have e2 := MemImage.limbsAt_eq_of_read h2
  rw [← storeCoords_eval, h4, h5] at e2
  simp only [limb0_ofLimbs, limb1_ofLimbs] at e2
  simp [sendsOf, memMsgOf, bcMsgOf, busEntry, Registers.next, e1', e2]

/-- The indicator slot of a `JUMP` raw row is its second witness. -/
theorem jumpRaw_get_indicator (r : JumpRow K) (w b : K) (data : ProverData K) :
    (Environment.fromArray (jumpRaw r w b) data).get (size JumpRow + 1) = b := by
  show ((rawRow r ++ #[w, b])[size JumpRow + 1]?).getD 0 = b
  rw [Array.getElem?_append_right (by rw [rawRow_size]; omega), rawRow_size]
  simp

/-- The sends of a `JUMP` raw row, in closed form: the pushed successor reads the indicator `b`. -/
theorem jumpRaw_sends (r : JumpRow K) (w b : K) (data : ProverData K) :
    rowSends (opcodeComponent jumpTable) (Environment.fromArray (jumpRaw r w b) data) =
      [(StatePull.name, #[r.pc, r.fp]),
       (StatePush.name, #[b * r.vpc + b * (g * r.pc) + g * r.pc, b * r.vfp + b * r.fp + r.fp]),
       (BytecodePull.name, #[r.pc, r.rbc, Opcode.jump.busCode, r.oc, r.od, r.of, 0, 0, 0, 0, 0,
           0, 0, 0, 0]),
       (BytecodePush.name, #[r.pc, g * r.rbc, Opcode.jump.busCode, r.oc, r.od, r.of, 0, 0, 0, 0, 0,
           0, 0, 0, 0]),
       (MemPull.name, #[r.fp * r.oc, r.rc, r.vcond, 0]),
       (MemPush.name, #[r.fp * r.oc, g * r.rc, r.vcond, 0]),
       (MemPull.name, #[r.fp * r.od, r.rd, r.vpc, 0]),
       (MemPush.name, #[r.fp * r.od, g * r.rd, r.vpc, 0]),
       (MemPull.name, #[r.fp * r.of, r.rf, r.vfp, 0]),
       (MemPush.name, #[r.fp * r.of, g * r.rf, r.vfp, 0])] :=
  jump_sends_gen (varFromOffset JumpRow 0) (Environment.fromArray (jumpRaw r w b) data)
    (size JumpRow) r (eval_rowVar_append r #[w, b] data) b (jumpRaw_get_indicator r w b data)

/-- The `JUMP` row of an execution, with its honest local witnesses, sends the `JUMP` messages:
the condition, destination and frame cells carry `(v, 0)` for the words in `K` they hold, and
the pushed successor is the destination and frame when the condition is nonzero and the
fall-through otherwise. -/
theorem jump_exec_sends {κ : ℕ} {mem : MemoryImage κ} {pc fp oc od of : K} {next : Registers K}
    (hexec : execute mem ⟨pc, fp⟩ (.jump oc od of) = some next) (rc rd rf rbc : K)
    (data : ProverData K) :
    rowSends (opcodeComponent jumpTable)
        (Environment.fromArray
          (jumpRaw (jumpRowOf mem pc fp oc od of rc rd rf rbc)
            (if (mem.limbsAt (fp * oc))[0] = 0 then 0 else ((mem.limbsAt (fp * oc))[0])⁻¹)
            (if (mem.limbsAt (fp * oc))[0] = 0 then 0 else 1)) data) =
      sendsOf pc fp next rbc (busEntry (.jump oc od of))
        [(fp * oc, rc, mem.limbsAt (fp * oc)), (fp * od, rd, mem.limbsAt (fp * od)),
          (fp * of, rf, mem.limbsAt (fp * of))] := by
  obtain ⟨⟨hc, hd, hf⟩, hnext⟩ := (jump_refines_iff _ _ _).mp (jumpRowOf_refines hexec rc rd rf rbc)
  rw [jumpRaw_sends]
  simp only [jumpRowOf] at hc hd hf hnext ⊢
  have ec := MemImage.limbsAt_eq_of_read hc
  have ed := MemImage.limbsAt_eq_of_read hd
  have ef := MemImage.limbsAt_eq_of_read hf
  simp only [limb0_ofLimbs, limb1_ofLimbs] at ec ed ef
  have ec1 : (mem.limbsAt (fp * oc))[1] = 0 := by rw [ec]; rfl
  have ed1 : (mem.limbsAt (fp * od))[1] = 0 := by rw [ed]; rfl
  have ef1 : (mem.limbsAt (fp * of))[1] = 0 := by rw [ef]; rfl
  subst hnext
  by_cases h0 : (mem.limbsAt (fp * oc))[0] = 0
  · simp [sendsOf, memMsgOf, bcMsgOf, busEntry, Registers.next, h0, ec1, ed1, ef1]
  · simp [sendsOf, memMsgOf, bcMsgOf, busEntry, h0, ec1, ed1, ef1, add_assoc,
      CharTwo.add_self_eq_zero]

/-- A memory message is its address, its count, then its limbs. -/
theorem memMsgOf_eq (a c : K) (v : Vector K 2) : memMsgOf a c v = #[a, c] ++ v.toArray := by
  obtain ⟨⟨l⟩, hl⟩ := v
  match l, hl with
  | [_, _], _ => rfl

/-! ## `KECCAK` -/

/-- Gated reads send, up to order, the reads their flags name and the others as cancelled
pairs. -/
theorem sendsOf_gated_perm (pc fp : K) (next : Registers K) (rbc : K) (e : Vector K 13)
    (reads : List (K × K × Vector K 2)) (G : List (Bool × K × K × Vector K 2)) :
    (sendsOf pc fp next rbc e reads ++ gatedSends (G.map fun x ↦ (bitK x.1, x.2))).Perm
      (sendsOf pc fp next rbc e (reads ++ (G.filter (·.1)).map (·.2)) ++
        skipSends ((G.filter (!·.1)).map (·.2))) := by
  let rd : K × K × Vector K 2 → List (String × Array K) := fun y ↦
    [(MemPull.name, memMsgOf y.1 y.2.1 y.2.2), (MemPush.name, memMsgOf y.1 (g * y.2.1) y.2.2)]
  let sk : K × K × Vector K 2 → List (String × Array K) := fun y ↦
    [(MemPull.name, memMsgOf y.1 y.2.1 y.2.2), (MemPush.name, memMsgOf y.1 y.2.1 y.2.2)]
  let F : Bool × K × K × Vector K 2 → List (String × Array K) := fun x ↦
    if x.1 then rd x.2 else sk x.2
  have hG : gatedSends (G.map fun x ↦ (bitK x.1, x.2)) = G.flatMap F := by
    simp only [gatedSends, List.flatMap_map]
    refine List.flatMap_congr fun x _ ↦ ?_
    obtain ⟨b, y⟩ := x
    cases b <;> simp [F, rd, sk, bitK, gatedCount_one, gatedCount_zero]
  have hon : ((G.filter (·.1)).map (·.2)).flatMap rd = (G.filter (·.1)).flatMap F := by
    rw [List.flatMap_map]
    refine List.flatMap_congr fun x hx ↦ ?_
    simp [F, (List.mem_filter.mp hx).2]
  have hoff : skipSends ((G.filter (!·.1)).map (·.2)) = (G.filter (!·.1)).flatMap F := by
    simp only [skipSends, List.flatMap_map]
    refine List.flatMap_congr fun x hx ↦ ?_
    have : x.1 = false := by simpa using (List.mem_filter.mp hx).2
    simp [F, sk, this]
  simp only [sendsOf, List.flatMap_append, List.append_assoc]
  refine List.Perm.append_left _ (List.Perm.append_left _ ?_)
  rw [hG, hoff, hon, ← List.flatMap_append]
  exact ((List.filter_append_perm (·.1) G).flatMap_right F).symm

/-- The reads made among gated reads are the reads at the next counts, carrying the image's
limbs. -/
theorem withCnts_on (cnt : ℕ → K) (limbs : K → Vector K 2) :
    ∀ (n : ℕ) (L : List (Bool × K × Vector K 2)), (∀ x ∈ L, x.1 = true → x.2.2 = limbs x.2.1) →
      ((withCnts cnt n L).filter (·.1)).map (·.2) =
        ((L.filter (·.1)).map (·.2.1)).mapIdx fun j a ↦ (a, cnt (n + j), limbs a)
  | _, [], _ => rfl
  | n, (b, a, v) :: L, h => by
    cases b with
    | false =>
      have ih := withCnts_on cnt limbs n L fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
      simpa [withCnts] using ih
    | true =>
      have ih := withCnts_on cnt limbs (n + 1) L fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
      have hv : v = limbs a := h _ List.mem_cons_self rfl
      simp only [withCnts, ↓reduceIte, List.filter_cons_of_pos, List.map_cons, List.mapIdx_cons, ih,
        hv, Nat.add_zero]
      congr 1
      congr 1
      funext j x
      rw [Nat.add_assoc, Nat.add_comm 1 j]

/-- The reads not made among gated reads are cancelled pairs at count `1`. -/
theorem withCnts_off (cnt : ℕ → K) : ∀ (n : ℕ) (L : List (Bool × K × Vector K 2)),
    ((withCnts cnt n L).filter (!·.1)).map (·.2) = (L.filter (!·.1)).map fun x ↦ (x.2.1, 1, x.2.2)
  | _, [] => rfl
  | n, (b, a, v) :: L => by cases b <;> simp [withCnts, withCnts_off cnt _ L]

/-- A `KECCAK` row's reads are made as its gates say, at its addresses. -/
theorem keccakItems_gates (r : KeccakRow K) (f : KeccakFlags) :
    (keccakItems r f).map (fun x ↦ (x.1, x.2.1)) =
      (keccakGates f).zip (keccakAddrs r.fp r.om r.orun r.ob8 r.otok r.oout) := rfl

theorem bitK_true : bitK true = 1 := rfl

/-- A bit's complement, in characteristic two. -/
theorem bitK_not (b : Bool) : 1 + bitK b = bitK !b := by
  cases b <;> simp [bitK, CharTwo.add_self_eq_zero]

/-- The sends of a `KECCAK` row whose flag word and counts are the flags `f`'s, and whose gates are
its flags' bits: its state step and bytecode read, then its thirteen reads, each gated by whether
its flags make it. -/
theorem keccak_sends_gated (pc fp fill1 : K) (om : Vector K 6) (orun ob8 otok oout imm fill0 : K)
    (L : Vector K 25) (O : Vector K 35) (P : Vector K 29) (idx : K) (W : Vector K 39) (rbc : K)
    (f : KeccakFlags) (cnt : ℕ → K) (data : ProverData K)
    (g0 : 1 + W[20] = bitK !f.dig) (g3 : 1 + W[8] + W[11] = bitK !(f.start || f.nodeR))
    (g4 : 1 + W[10] = bitK !f.nodeL) (gl : W[5] + W[6] + W[9] + W[10] + W[11] = bitK f.linked)
    (gw0 : W[1] = bitK f.w0) (gw1 : W[2] = bitK f.w1) (gm : W[4] = bitK f.more) :
    rowSends (opcodeComponent keccakTable) (Environment.fromArray (rawRow (⟨pc, fp,
        keccakFlagWord f, fill1, om, orun, ob8, otok, oout, imm, fill0, L, O, P, idx, W,
        keccakCnt f cnt, rbc⟩ : KeccakRow K)) data) =
      sendsOf pc fp (Registers.next ⟨pc, fp⟩) rbc (busEntry (.keccak om orun ob8 otok oout imm f))
          [] ++
        gatedSends ((withCnts cnt 0 (keccakItems ⟨pc, fp, keccakFlagWord f, fill1, om, orun, ob8,
          otok, oout, imm, fill0, L, O, P, idx, W, keccakCnt f cnt, rbc⟩ f)).map
            fun x ↦ (bitK x.1, x.2)) := by
  rw [rowSends_mk, keccak_sends_gen _ _ _ _ (eval_rowVar _ data)]
  simp only [g0, g3, g4, gl]
  simp only [keccakItems, withCnts, sendsOf, gatedSends, List.map_cons, List.map_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    memMsgOf, bcMsgOf, busEntry, Registers.next, keccakCnt, Vector.getElem_ofFn, keccakGates,
    gatedCnts, bitK_true, gatedCount_one, gw0, gw1, gm]
  simp [gatedCount]

/-- **The `KECCAK` row of a step that holds** at its position sends, up to order on every channel,
the reads its flags make and the others as cancelled pairs. -/
theorem keccak_exec_sends {κ : ℕ} {prog : LeanIsaProgram} {mem : MemoryImage κ} {pc fp : K}
    {om : Vector K 6} {orun ob8 otok oout imm : K} {f : KeccakFlags} {p : ℕ}
    {prev out : KeccakState} {v : Vector UInt8 18}
    (hf : prog.fetch pc = some (.keccak om orun ob8 otok oout imm f))
    (hrow : keccakRow? prog mem.read p prev v ⟨pc, fp⟩ = some out) (cnt : ℕ → K) (rbc : K)
    (data : ProverData K) (n : String) :
    (chanOf n (rowSends (opcodeComponent keccakTable) (Environment.fromArray
        (rawRow (keccakRowOfSk mem ⟨pc, fp, .keccak om orun ob8 otok oout imm f, p, prev, v⟩ om orun
          ob8 otok oout imm f cnt rbc)) data))).Perm
      (chanOf n (canonSends mem ⟨pc, fp, .keccak om orun ob8 otok oout imm f, p, prev, v⟩
        (Registers.next ⟨pc, fp⟩) cnt rbc)) := by
  have hb := (keccakRowOf_bound hf hrow (keccakCnt f cnt) rbc).1
  have hv := keccakRowOf_valid mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc
  simp only [keccakRowOfSk, canonSends, skipsOf]
  have he : keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) 1 =
      { keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc with
        rbc := 1 } := rfl
  rw [he]
  have hfields : pc = (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc).pc ∧ fp = (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc).fp ∧ om = (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc).om ∧ orun = (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc).orun ∧ ob8 = (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc).ob8 ∧
      otok = (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc).otok ∧ oout = (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc).oout ∧ imm = (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc).imm ∧ rbc = (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc).rbc ∧ keccakFlagWord f = (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc).fword ∧
      keccakCnt f cnt = (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc).cnt := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v (keccakCnt f cnt) rbc = r
    at hb hv hfields ⊢
  obtain ⟨pc', fp', F, fill1, om', orun', ob8', otok', oout', imm', fill0, L, O, P, idx, W, cn,
    rbc'⟩ := r
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hfields
  have hW : ∀ k (hk : k < 30), W[k] = bitK (keccakFlagBit f.toKeccakFlagBits k) := fun k hk ↦ by
    have := hv.2 ⟨k, by omega⟩
    simp only [Fin.getElem_fin] at this
    rw [this, KeccakRow.lanes]
    exact inputWordK_flag _ f _ hk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, m0, m1, m2, m3, m4, m5, m6, m7, m8, htok, hw0, hw1, hmore⟩ :=
    keccak_holds_of hv hb
  have g0 : 1 + W[20] = bitK !f.dig := by rw [hW 20 (by decide)]; exact bitK_not _
  have g3 : 1 + W[8] + W[11] = bitK !(f.start || f.nodeR) := keccak_gate3 f W hW
  have g4 : 1 + W[10] = bitK !f.nodeL := by rw [hW 10 (by decide)]; exact bitK_not _
  have gl : W[5] + W[6] + W[9] + W[10] + W[11] = bitK f.linked := keccak_link f W hW
  have gw0 : W[1] = bitK f.w0 := hW 1 (by decide)
  have gw1 : W[2] = bitK f.w1 := hW 2 (by decide)
  have gm : W[4] = bitK f.more := hW 4 (by decide)
  have bit1 : ∀ {b : Bool}, b = true → bitK b = 1 := fun h ↦ by simp [h, bitK]
  have lim : ∀ {a v0 v1 : K}, mem.read a = some ⟨v0, v1⟩ → #v[v0, v1] = mem.limbsAt a :=
    fun h ↦ (MemImage.limbsAt_eq_of_read h).symm
  have hvals : ∀ x ∈ keccakItems ⟨pc, fp, keccakFlagWord f, fill1, om, orun, ob8, otok, oout, imm,
      fill0, L, O, P, idx, W, keccakCnt f cnt, rbc⟩ f, x.1 = true → x.2.2 = mem.limbsAt x.2.1 := by
    intro x hx hx1
    simp only [keccakItems, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lim (m0 (g0.trans (bit1 hx1)))
    · exact lim m1
    · exact lim m2
    · exact lim (m3 (g3.trans (bit1 hx1)))
    · exact lim (m4 (g4.trans (bit1 hx1)))
    · exact lim m5
    · exact lim m6
    · exact lim m7
    · exact lim m8
    · exact lim (htok (gl.trans (bit1 hx1)))
    · exact lim (hw0 (gw0.trans (bit1 hx1)))
    · exact lim (hw1 (gw1.trans (bit1 hx1)))
    · exact lim (hmore (gm.trans (bit1 hx1)))
  have hP := sendsOf_gated_perm pc fp (Registers.next ⟨pc, fp⟩) rbc
    (busEntry (.keccak om orun ob8 otok oout imm f)) []
    (withCnts cnt 0 (keccakItems ⟨pc, fp, keccakFlagWord f, fill1, om, orun, ob8, otok, oout, imm,
      fill0, L, O, P, idx, W, keccakCnt f cnt, rbc⟩ f))
  refine (chanOf_perm n ((List.Perm.of_eq (keccak_sends_gated pc fp fill1 om orun ob8 otok oout imm
    fill0 L O P idx W rbc f cnt data g0 g3 g4 gl gw0 gw1 gm)).trans hP)).trans
    (List.Perm.of_eq ?_)
  rw [List.nil_append, withCnts_on cnt mem.limbsAt 0 _ hvals, withCnts_off]
  simp only [readsOf, readAddrs, Nat.zero_add]
  rw [← keccakItems_gates ⟨pc, fp, keccakFlagWord f, fill1, om, orun, ob8, otok, oout, imm, fill0,
    L, O, P, idx, W, keccakCnt f cnt, rbc⟩ f, List.filter_map, List.map_map]
  rfl

/-! ## Every cell an instruction reads is an address -/

/-- Every cell an executing instruction other than `KECCAK` reads is an address of the image: the
execution reads it (`*_refines_iff`, the bindings and the result cell). -/
theorem readAddrs_valid_of_exec {κ : ℕ} {mem : MemoryImage κ} {pc fp : K}
    {ins : LeanIsaInstruction} {next : Registers K} (hk : ins.opcode ≠ .keccak)
    (hexec : execute mem ⟨pc, fp⟩ ins = some next) :
    ∀ a ∈ readAddrs mem fp ins, ∃ w, mem.read a = some w := by
  cases ins with
  | xor oA oB oC =>
    obtain ⟨⟨hA, hB⟩, hC, -⟩ := (xor_refines_iff _ _ _).mp (xorRowOf_refines hexec 1 1 1 1)
    simp only [readAddrs, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl)
    exacts [⟨_, hA⟩, ⟨_, hB⟩, ⟨_, hC⟩]
  | mulNative oA oB oC =>
    obtain ⟨⟨hA, hB⟩, hC, -⟩ := (mul_refines_iff _ _ _).mp (mulRowOf_refines hexec 1 1 1 1)
    simp only [readAddrs, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl)
    exacts [⟨_, hA⟩, ⟨_, hB⟩, ⟨_, hC⟩]
  | setConstant o k =>
    obtain ⟨hk, -⟩ := (set_refines_iff _ _ _).mp (setRowOf_refines hexec 1 1)
    simp only [readAddrs, List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    exact ⟨_, hk⟩
  | deref o1 o2 o3 mode =>
    obtain ⟨mode', ⟨-, h1, h3⟩, h2, -⟩ :=
      (deref_refines_iff _ _ _).mp (derefRowOf_refines hexec 1 1 1 1)
    simp only [readAddrs, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl)
    exacts [⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩]
  | jump oc od of =>
    obtain ⟨⟨hc, hd, hf⟩, -⟩ := (jump_refines_iff _ _ _).mp (jumpRowOf_refines hexec 1 1 1 1)
    simp only [readAddrs, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl)
    exacts [⟨_, hc⟩, ⟨_, hd⟩, ⟨_, hf⟩]
  | keccak => exact absurd rfl hk
/-! ## The row of an instruction -/

/-- The table of each opcode, in the ensemble's order (`leanIsaEnsemble`). -/
def opComponent : Opcode → Component K
  | .xor => opcodeComponent xorTable
  | .mulNative => opcodeComponent mulTable
  | .setConstant => opcodeComponent setTable
  | .deref => opcodeComponent derefTable
  | .jump => opcodeComponent jumpTable
  | .keccak => opcodeComponent keccakTable

/-- The width of a raw row of each opcode's table: the row's columns, and for `JUMP` its two
local witnesses. -/
def opWidth : Opcode → ℕ
  | .xor => size XorRow
  | .mulNative => size MulRow
  | .setConstant => size SetRow
  | .deref => size DerefRow
  | .jump => size JumpRow + 2
  | .keccak => size KeccakRow

/-- The raw row of a skeleton over the image `mem`: the typed row of its instruction's table with
the read counts `cnt` (positionally, in the order the circuit reads; a `KECCAK`'s by `keccakCnt`)
and the bytecode count `rbc`; for `JUMP` the honest inverse and indicator of the condition, for
`KECCAK` its position, previous state and hinted value. -/
noncomputable def rowOf {κ : ℕ} (mem : MemoryImage κ) (sk : Skel) (cnt : ℕ → K) (rbc : K) :
    Array K :=
  match sk.ins with
  | .xor oA oB oC => rawRow (xorRowOf mem sk.pc sk.fp oA oB oC (cnt 0) (cnt 1) (cnt 2) rbc)
  | .mulNative oA oB oC => rawRow (mulRowOf mem sk.pc sk.fp oA oB oC (cnt 0) (cnt 1) (cnt 2) rbc)
  | .setConstant o k => rawRow (setRowOf sk.pc sk.fp o k (cnt 0) rbc)
  | .deref o1 o2 o3 mode =>
      rawRow (derefRowOf mem sk.pc sk.fp o1 o2 o3 mode (cnt 0) (cnt 1) (cnt 2) rbc)
  | .jump oc od of =>
      jumpRaw (jumpRowOf mem sk.pc sk.fp oc od of (cnt 0) (cnt 1) (cnt 2) rbc)
        (if (mem.limbsAt (sk.fp * oc))[0] = 0 then 0 else ((mem.limbsAt (sk.fp * oc))[0])⁻¹)
        (if (mem.limbsAt (sk.fp * oc))[0] = 0 then 0 else 1)
  | .keccak om orun ob8 otok oout imm f =>
      rawRow (keccakRowOfSk mem sk om orun ob8 otok oout imm f cnt rbc)

/-- The raw row of a skeleton has the width of its table. -/
theorem rowOf_size {κ : ℕ} (mem : MemoryImage κ) (sk : Skel) (cnt : ℕ → K) (rbc : K) :
    (rowOf mem sk cnt rbc).size = opWidth sk.ins.opcode := by
  unfold rowOf
  split <;> simp_all [opWidth, LeanIsaInstruction.opcode, rawRow_size, jumpRaw]

/-- A skeleton's `KECCAK` holds at its position after its previous state with its hinted value,
when its instruction is a `KECCAK`. -/
def _root_.LeanVM.Semantics.Skel.KeccakHolds {κ : ℕ} (prog : LeanIsaProgram) (mem : MemoryImage κ) (sk : Skel) : Prop :=
  sk.ins.opcode = .keccak → ∃ out, keccakRow? prog mem.read sk.pos sk.prev sk.hint sk.regs = some out

/-- **The row of an executing instruction sends `canonSends`**, on every channel up to order: if
the program fetches its instruction at its counter, the instruction executes from its state to
`next`, and a `KECCAK` holds at its position, its row, in its table, sends the state step to `next`,
the bytecode read of its entry, the reads of the cells it reads with the counts `cnt` and its
cancelled pairs. -/
theorem rowOf_sends {κ : ℕ} {prog : LeanIsaProgram} {mem : MemoryImage κ} {sk : Skel}
    {next : Registers K} (hf : prog.fetch sk.pc = some sk.ins)
    (hexec : execute mem sk.regs sk.ins = some next) (hk : sk.KeccakHolds prog mem)
    (cnt : ℕ → K) (rbc : K) (data : ProverData K) (n : String) :
    (chanOf n (rowSends (opComponent sk.ins.opcode)
        (Environment.fromArray (rowOf mem sk cnt rbc) data))).Perm
      (chanOf n (canonSends mem sk next cnt rbc)) := by
  obtain ⟨pc, fp, ins, p, prev, v⟩ := sk
  simp only [Skel.regs] at hexec hf
  cases ins with
  | xor oA oB oC =>
    refine List.Perm.of_eq (congrArg _ ?_)
    simp only [LeanIsaInstruction.opcode, opComponent, rowOf]
    rw [xor_exec_sends hexec]
    simp [canonSends, readsOf, readAddrs, skipsOf, skipSends]
  | mulNative oA oB oC =>
    refine List.Perm.of_eq (congrArg _ ?_)
    simp only [LeanIsaInstruction.opcode, opComponent, rowOf]
    rw [mul_exec_sends hexec]
    simp [canonSends, readsOf, readAddrs, skipsOf, skipSends]
  | setConstant o k =>
    refine List.Perm.of_eq (congrArg _ ?_)
    simp only [LeanIsaInstruction.opcode, opComponent, rowOf]
    rw [set_exec_sends hexec]
    simp [canonSends, readsOf, readAddrs, skipsOf, skipSends]
  | deref o1 o2 o3 mode =>
    refine List.Perm.of_eq (congrArg _ ?_)
    simp only [LeanIsaInstruction.opcode, opComponent, rowOf]
    rw [deref_exec_sends hexec]
    simp [canonSends, readsOf, readAddrs, skipsOf, skipSends]
  | jump oc od of =>
    refine List.Perm.of_eq (congrArg _ ?_)
    simp only [LeanIsaInstruction.opcode, opComponent, rowOf]
    rw [jump_exec_sends hexec]
    simp [canonSends, readsOf, readAddrs, skipsOf, skipSends]
  | keccak om orun ob8 otok oout imm f =>
    obtain ⟨out, hrow⟩ := hk rfl
    have hnext : next = Registers.next ⟨pc, fp⟩ := by
      simpa [execute, executeWith, eq_comm] using hexec
    subst hnext
    simp only [LeanIsaInstruction.opcode, opComponent, rowOf]
    exact keccak_exec_sends hf hrow cnt rbc data n

end LeanVM.Arithmetization
