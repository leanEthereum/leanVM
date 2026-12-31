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
opcode the program holds there. `rowOf mem sk cnt rbc` is that row for the skeleton `sk` (a state
and the instruction fetched there) over the image `mem`: the typed row of
`Arithmetization.Tables` (`xorRowOf` and its siblings, with the `JUMP` table's honest local
witnesses appended), as a raw row. Its memory reads carry the counts `cnt 0, cnt 1, …` in the order
the circuit reads them, and its bytecode read the count `rbc`.

`canonSends` is what any such row sends: the state pull and push, the bytecode pull and push of
`busEntry ins` at `pc`, per read a memory pull of `(addr, count, v)` and a push of `(addr, g·count,
v)` (`sendsOf`), then the cancelled pairs of the reads the row does not make (`skipsOf`: a
`KECCAK`'s writes its write mode does not make, pulled and pushed as one tuple at count `1`).
`readAddrs` lists the cells an instruction reads, and the memory reads of the row are those cells
with the limbs the image holds there. The master lemma `rowOf_sends` says that if the instruction
executes from the skeleton's state to `next`, then the row sends `canonSends`, in this order: the
reads a `KECCAK` makes come before those it does not.

## Wrong readings excluded

* The messages carry the limbs the image holds, not the row's own formulas: the third read of an
  `XOR` row carries `v_A + v_B`, and that this is the word at `fp·o_C` is the execution's
  (`xor_refines_iff`), never the row's. A row for an instruction that does not execute sends
  something else, and the bus rejects it.
* The `DEREF` target cell is `p·o_2` for the pointer `p` the image holds at `fp·o_1`, not
  `fp·o_2`: its address is the one read that depends on another.
* A `KECCAK`'s gated write its write mode does not make is no read: its pull and push carry one tuple, at
  count `1`, and cancel; it neither needs the image to hold the cell nor bumps its count.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics
open Air.Flat (Component)

/-! ## The cells an instruction reads -/

/-- The cells an instruction reads, in the order its row's reads carry them (the circuits'
order): the operand cells; for `DEREF` the pointer cell `fp·o₁`, the pointer's target `p·o₂`
(`p` the low limb of the word at `fp·o₁`) and the local cell `fp·o₃`; for `KECCAK` the
thirteen words it reads, then those from `[o_out]` that its write mode writes. -/
noncomputable def readAddrs {κ : ℕ} (mem : MemoryImage κ) (fp : K) : LeanIsaInstruction → List K
  | .xor oA oB oC => [fp * oA, fp * oB, fp * oC]
  | .mulNative oA oB oC => [fp * oA, fp * oB, fp * oC]
  | .setConstant o _ => [fp * o]
  | .deref o1 o2 o3 => [fp * o1, (mem.limbsAt (fp * o1))[0] * o2, fp * o3]
  | .jump oc od of => [fp * oc, fp * od, fp * of]
  | .keccak om ocap oout f =>
      (List.finRange 13).map (fun c ↦ fp * keccakInputCellOffset om ocap c) ++
        (List.range f.write.ranges.length).map fun k ↦ fp * (g ^ k * oout)

/-- The reads of an instruction's row: each cell it reads, with its count (`cnt` at its position)
and the limbs the image holds there. -/
noncomputable def readsOf {κ : ℕ} (mem : MemoryImage κ) (fp : K) (cnt : ℕ → K) (ins :
    LeanIsaInstruction) :
    List (K × K × Vector K 3) :=
  (readAddrs mem fp ins).mapIdx fun j a ↦ (a, cnt j, mem.limbsAt a)

/-! ## The `KECCAK` row's counts and cancelled pairs -/

/-- A `KECCAK` row's twenty-six read counts in the circuit's order: those of the reads made, which
come first, then `1`. -/
noncomputable def keccakCnt (f : KeccakFlags) (cnt : ℕ → K) : Vector K 26 :=
  Vector.ofFn fun j ↦ if j.val < 13 + f.write.ranges.length then cnt j else 1

/-- The `KECCAK` row of a skeleton, with the read counts `cnt` and the bytecode count `rbc`. -/
noncomputable def keccakRowOfSk {κ : ℕ} (mem : MemoryImage κ) (sk : Skel) (om : Fin 9 → K)
    (ocap oout : K) (f : KeccakFlags) (cnt : ℕ → K) (rbc : K) : KeccakRow K :=
  keccakRowOf mem sk.pc sk.fp om ocap oout f (keccakCnt f cnt) rbc

/-- The cancelled pairs of a skeleton's row with the read counts `cnt`: a `KECCAK`'s reads its write
mode does not make, each at its address, at count `1`, with the limbs the circuit carries there;
none for any other instruction. -/
noncomputable def skipsOf {κ : ℕ} (mem : MemoryImage κ) (sk : Skel) (cnt : ℕ → K) :
    List (K × K × Vector K 3) :=
  match sk.ins with
  | .keccak om ocap oout f =>
      let r := keccakRowOfSk mem sk om ocap oout f cnt 1
      ((List.finRange 26).drop (13 + f.write.ranges.length)).map fun j : Fin 26 ↦
        (keccakAddr id r j, 1, #v[keccakLimb id r j 0, keccakLimb id r j 1, keccakLimb id r j 2])
  | _ => []

/-- **What a row sends**: its state step to `next`, its bytecode read, its memory reads (`readsOf`)
and its cancelled pairs (`skipsOf`). -/
noncomputable def canonSends {κ : ℕ} (mem : MemoryImage κ) (sk : Skel) (next : Registers K)
    (cnt : ℕ → K) (rbc : K) : List (String × Array K) :=
  sendsOf sk.pc sk.fp next rbc (busEntry sk.ins) (readsOf mem sk.fp cnt sk.ins) ++
    skipSends (skipsOf mem sk cnt)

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
`(p, 0, 0)`, and the target `p·o₂` and the local cell the local word. -/
theorem deref_exec_sends {κ : ℕ} {mem : MemoryImage κ} {pc fp o1 o2 o3 : K}
    {next : Registers K} (hexec : execute mem ⟨pc, fp⟩ (.deref o1 o2 o3) = some next)
    (r1 r2 r3 rbc : K) (data : ProverData K) :
    rowSends (opcodeComponent derefTable)
        (Environment.fromArray (rawRow (derefRowOf mem pc fp o1 o2 o3 r1 r2 r3 rbc)) data) =
      sendsOf pc fp next rbc (busEntry (.deref o1 o2 o3))
        [(fp * o1, r1, mem.limbsAt (fp * o1)),
          ((mem.limbsAt (fp * o1))[0] * o2, r2, mem.limbsAt ((mem.limbsAt (fp * o1))[0] * o2)),
          (fp * o3, r3, mem.limbsAt (fp * o3))] := by
  obtain ⟨⟨h1, -⟩, h2, rfl⟩ :=
    (deref_refines_iff _ _ _).mp (derefRowOf_refines hexec r1 r2 r3 rbc)
  rw [rowSends_mk, deref_sends_gen _ _ _ _ (eval_rowVar _ data)]
  simp only [derefRowOf] at h1 h2 ⊢
  -- the pointer cell holds `(p, 0, 0)`
  have e1 := MemImage.limbsAt_eq_of_read h1
  simp only [limb0_ofLimbs, limb1_ofLimbs, limb2_ofLimbs] at e1
  have e1' : (mem.limbsAt (fp * o1))[1] = 0 := by rw [e1]; rfl
  have e1'' : (mem.limbsAt (fp * o1))[2] = 0 := by rw [e1]; rfl
  -- the target cell holds the limbs of the local word
  have e2 := MemImage.limbsAt_eq_of_read h2
  simp only [limb0_ofLimbs, limb1_ofLimbs, limb2_ofLimbs] at e2
  simp [sendsOf, memMsgOf, bcMsgOf, busEntry, Registers.next, e1', e1'', e2]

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
       (MemPull.name, #[r.fp * r.oc, r.rc, r.vcond, 0, 0]),
       (MemPush.name, #[r.fp * r.oc, g * r.rc, r.vcond, 0, 0]),
       (MemPull.name, #[r.fp * r.od, r.rd, r.vpc, 0, 0]),
       (MemPush.name, #[r.fp * r.od, g * r.rd, r.vpc, 0, 0]),
       (MemPull.name, #[r.fp * r.of, r.rf, r.vfp, 0, 0]),
       (MemPush.name, #[r.fp * r.of, g * r.rf, r.vfp, 0, 0])] :=
  jump_sends_gen (varFromOffset JumpRow 0) (Environment.fromArray (jumpRaw r w b) data)
    (size JumpRow) r (eval_rowVar_append r #[w, b] data) b (jumpRaw_get_indicator r w b data)

/-- The `JUMP` row of an execution, with its honest local witnesses, sends the `JUMP` messages:
the condition, destination and frame cells carry `(v, 0, 0)` for the words in `K` they hold, and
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
  simp only [limb0_ofLimbs, limb1_ofLimbs, limb2_ofLimbs] at ec ed ef
  have ec1 : (mem.limbsAt (fp * oc))[1] = 0 := by rw [ec]; rfl
  have ed1 : (mem.limbsAt (fp * od))[1] = 0 := by rw [ed]; rfl
  have ef1 : (mem.limbsAt (fp * of))[1] = 0 := by rw [ef]; rfl
  have ec2 : (mem.limbsAt (fp * oc))[2] = 0 := by rw [ec]; rfl
  have ed2 : (mem.limbsAt (fp * od))[2] = 0 := by rw [ed]; rfl
  have ef2 : (mem.limbsAt (fp * of))[2] = 0 := by rw [ef]; rfl
  subst hnext
  by_cases h0 : (mem.limbsAt (fp * oc))[0] = 0
  · simp [sendsOf, memMsgOf, bcMsgOf, busEntry, Registers.next, h0, ec1, ed1, ef1, ec2, ed2, ef2]
  · simp [sendsOf, memMsgOf, bcMsgOf, busEntry, h0, ec1, ed1, ef1, ec2, ed2, ef2, add_assoc,
      CharTwo.add_self_eq_zero]

/-! ## `KECCAK` -/

/-- Gated reads at flag `1` send what as many reads send. -/
theorem gatedSends_one (l : List (K × K × K × Vector K 3)) (h : ∀ x ∈ l, x.1 = 1) :
    gatedSends l = (l.map (·.2)).flatMap fun y ↦
      [(MemPull.name, memMsgOf y.1 y.2.1 y.2.2), (MemPush.name, memMsgOf y.1 (g * y.2.1) y.2.2)] := by
  rw [gatedSends, List.flatMap_map]
  exact List.flatMap_congr fun x hx ↦ by rw [h x hx, gatedCount_one]

/-- Gated reads at flag `0` send cancelled pairs. -/
theorem gatedSends_zero (l : List (K × K × K × Vector K 3)) (h : ∀ x ∈ l, x.1 = 0) :
    gatedSends l = skipSends (l.map (·.2)) := by
  rw [gatedSends, skipSends, List.flatMap_map]
  exact List.flatMap_congr fun x hx ↦ by rw [h x hx, gatedCount_zero]

/-- The cells a `KECCAK` reads are the addresses of its row's reads, as many as it makes. -/
theorem readAddrs_keccak {κ : ℕ} (mem : MemoryImage κ) (r : KeccakRow K) (f : KeccakFlags) :
    readAddrs mem r.fp (.keccak r.om.get r.ocap r.oout f) =
      ((List.finRange 26).take (13 + f.write.ranges.length)).map fun j : Fin 26 ↦ keccakAddr id r j := by
  have hle := keccakWrite_length_le f.write
  refine List.ext_getElem (by simp [readAddrs]; omega) fun j h1 h2 ↦ ?_
  simp only [readAddrs, List.length_append, List.length_map, List.length_finRange,
    List.length_range] at h1
  simp only [readAddrs, List.getElem_map, List.getElem_take, List.getElem_finRange]
  by_cases hj : j < 13
  · rw [List.getElem_append_left (by simpa using hj), List.getElem_map, List.getElem_finRange]
    exact (keccakAddr_read r ⟨j, hj⟩).symm
  · obtain ⟨k, rfl⟩ : ∃ k, j = 13 + k := ⟨j - 13, by omega⟩
    rw [List.getElem_append_right (by simp), List.getElem_map, List.getElem_range]
    simp only [List.length_map, List.length_finRange, Nat.add_sub_cancel_left]
    exact (keccakAddr_write r k).symm

/-- **The reads a bound `KECCAK` row makes hold**: each carries the limbs the image holds at its
address, which is an address of the image. -/
theorem keccakLimbs_read {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K} {f : KeccakFlags}
    (hv : KeccakRowValid r) (hb : KeccakBound mem r) (hF : r.fword = keccakFlagWord f) {j : ℕ}
    (hj : j < 13 + f.write.ranges.length) :
    #v[keccakLimb id r j 0, keccakLimb id r j 1, keccakLimb id r j 2] =
        mem.limbsAt (keccakAddr id r j) ∧ ∃ w, mem.read (keccakAddr id r j) = some w := by
  have h := (keccak_holds_of hv hb).2 j (by
    rw [keccakGate_eq hv hF, bitK_eq_one]; exact decide_eq_true hj)
  refine ⟨?_, _, h⟩
  rw [MemImage.limbsAt_eq_of_read h]
  simp [keccakWord]

/-- **The `KECCAK` row of a step that executes** sends the reads its write mode makes, then the
others as cancelled pairs. -/
theorem keccak_exec_sends {κ : ℕ} {mem : MemoryImage κ} {pc fp : K} {om : Fin 9 → K}
    {ocap oout : K} {f : KeccakFlags} {next : Registers K}
    (hexec : execute mem ⟨pc, fp⟩ (.keccak om ocap oout f) = some next)
    (cnt : ℕ → K) (rbc : K) (data : ProverData K) :
    rowSends (opcodeComponent keccakTable) (Environment.fromArray
        (rawRow (keccakRowOfSk mem ⟨pc, fp, .keccak om ocap oout f⟩ om ocap oout f cnt rbc)) data) =
      canonSends mem ⟨pc, fp, .keccak om ocap oout f⟩ (Registers.next ⟨pc, fp⟩) cnt rbc := by
  have hb := keccakRowOf_bound hexec (keccakCnt f cnt) rbc
  have hv := keccakRowOf_valid mem pc fp om ocap oout f (keccakCnt f cnt) rbc
  have hskip : skipsOf mem ⟨pc, fp, .keccak om ocap oout f⟩ cnt =
      ((List.finRange 26).drop (13 + f.write.ranges.length)).map fun j : Fin 26 ↦
        (keccakAddr id (keccakRowOf mem pc fp om ocap oout f (keccakCnt f cnt) rbc) j, 1,
          #v[keccakLimb id (keccakRowOf mem pc fp om ocap oout f (keccakCnt f cnt) rbc) j 0,
            keccakLimb id (keccakRowOf mem pc fp om ocap oout f (keccakCnt f cnt) rbc) j 1,
            keccakLimb id (keccakRowOf mem pc fp om ocap oout f (keccakCnt f cnt) rbc) j 2]) := rfl
  have hom : (Vector.ofFn om).get = om := funext fun c ↦ by
    show (Vector.ofFn om)[c.val] = om c
    simp
  obtain ⟨hpc, hfp, hrom, hcap, hout, hrbc, hF, hcnt⟩ :
      (keccakRowOf mem pc fp om ocap oout f (keccakCnt f cnt) rbc).pc = pc ∧
      (keccakRowOf mem pc fp om ocap oout f (keccakCnt f cnt) rbc).fp = fp ∧
      (keccakRowOf mem pc fp om ocap oout f (keccakCnt f cnt) rbc).om.get = om ∧
      (keccakRowOf mem pc fp om ocap oout f (keccakCnt f cnt) rbc).ocap = ocap ∧
      (keccakRowOf mem pc fp om ocap oout f (keccakCnt f cnt) rbc).oout = oout ∧
      (keccakRowOf mem pc fp om ocap oout f (keccakCnt f cnt) rbc).rbc = rbc ∧
      (keccakRowOf mem pc fp om ocap oout f (keccakCnt f cnt) rbc).fword = keccakFlagWord f ∧
      (keccakRowOf mem pc fp om ocap oout f (keccakCnt f cnt) rbc).cnt = keccakCnt f cnt :=
    ⟨rfl, rfl, hom, rfl, rfl, rfl, rfl, rfl⟩
  rw [canonSends, hskip, rowSends_mk, keccakRowOfSk]
  dsimp only
  generalize keccakRowOf mem pc fp om ocap oout f (keccakCnt f cnt) rbc = r at *
  subst hpc hfp hrom hcap hout hrbc
  rw [keccak_sends_gen _ _ _ _ (eval_rowVar _ data), KeccakRow.entry_eq hF,
    ← List.take_append_drop (13 + f.write.ranges.length) (List.finRange 26), List.map_append, gatedSends,
    List.flatMap_append, ← gatedSends, ← gatedSends]
  have hmem {j : Fin 26} (hj : j ∈ (List.finRange 26).take (13 + f.write.ranges.length)) :
      j.val < 13 + f.write.ranges.length := by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hj
    simp only [List.length_take, List.length_finRange] at hn
    simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
    omega
  have hmem' {j : Fin 26} (hj : j ∈ (List.finRange 26).drop (13 + f.write.ranges.length)) :
      ¬ j.val < 13 + f.write.ranges.length := by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hj
    simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast]
    omega
  rw [gatedSends_one _ fun x hx ↦ ?_, gatedSends_zero _ fun x hx ↦ ?_, List.take_append_drop,
    ← List.append_assoc]
  · congr 1
    · have hreads : (((List.finRange 26).take (13 + f.write.ranges.length)).map (keccakGatedRead r)).map
          (·.2) = readsOf mem r.fp cnt (.keccak r.om.get r.ocap r.oout f) := by
        rw [readsOf, readAddrs_keccak]
        refine List.ext_getElem (by simp) fun j h1 h2 ↦ ?_
        simp only [List.length_map, List.length_take, List.length_finRange] at h1
        simp only [List.getElem_map, List.getElem_take, List.getElem_finRange, List.getElem_mapIdx,
          keccakGatedRead, hcnt, keccakCnt, Fin.val_cast]
        rw [(keccakLimbs_read hv hb hF (j := j) (by omega)).1]
        simp [show j < 13 + f.write.ranges.length by omega]
      rw [hreads]
      simp [sendsOf, Registers.next]
    · congr 1
      rw [List.map_map]
      refine List.map_congr_left fun j hj ↦ ?_
      simp [keccakGatedRead, hcnt, keccakCnt, hmem' hj]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [keccakGatedRead, keccakGate_eq hv hF, decide_eq_false (hmem' hj)]
    rfl
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    rw [keccakGatedRead, keccakGate_eq hv hF, decide_eq_true (hmem hj)]
    rfl

/-- **Every cell a `KECCAK` that executes reads is an address of the image**. -/
theorem keccak_readAddrs_valid {κ : ℕ} {mem : MemoryImage κ} {pc fp : K} {om : Fin 9 → K}
    {ocap oout : K} {f : KeccakFlags} {next : Registers K}
    (hexec : execute mem ⟨pc, fp⟩ (.keccak om ocap oout f) = some next) :
    ∀ a ∈ readAddrs mem fp (.keccak om ocap oout f), ∃ w, mem.read a = some w := by
  obtain ⟨cells, input, hc, -, -, hw⟩ := keccak_exec_facts hexec
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨_, (readCells_eq_some_iff _ _ _ _).mp hc c⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    exact ⟨_, hw k (List.mem_range.mp hk)⟩

/-! ## Every cell an instruction reads is an address -/

/-- Every cell an executing instruction reads is an address of the image: the execution reads it
(`*_refines_iff`, the bindings and the result cell; for a `KECCAK`, the words it reads or writes,
`keccak_exec_facts`). -/
theorem readAddrs_valid_of_exec {κ : ℕ} {mem : MemoryImage κ} {pc fp : K}
    {ins : LeanIsaInstruction} {next : Registers K}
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
  | deref o1 o2 o3 =>
    obtain ⟨⟨h1, h3⟩, h2, -⟩ := (deref_refines_iff _ _ _).mp (derefRowOf_refines hexec 1 1 1 1)
    simp only [readAddrs, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl)
    exacts [⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩]
  | jump oc od of =>
    obtain ⟨⟨hc, hd, hf⟩, -⟩ := (jump_refines_iff _ _ _).mp (jumpRowOf_refines hexec 1 1 1 1)
    simp only [readAddrs, List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl | rfl)
    exacts [⟨_, hc⟩, ⟨_, hd⟩, ⟨_, hf⟩]
  | keccak => exact keccak_readAddrs_valid hexec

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
and the bytecode count `rbc`; for `JUMP` the honest inverse and indicator of the condition. -/
noncomputable def rowOf {κ : ℕ} (mem : MemoryImage κ) (sk : Skel) (cnt : ℕ → K) (rbc : K) :
    Array K :=
  match sk.ins with
  | .xor oA oB oC => rawRow (xorRowOf mem sk.pc sk.fp oA oB oC (cnt 0) (cnt 1) (cnt 2) rbc)
  | .mulNative oA oB oC => rawRow (mulRowOf mem sk.pc sk.fp oA oB oC (cnt 0) (cnt 1) (cnt 2) rbc)
  | .setConstant o k => rawRow (setRowOf sk.pc sk.fp o k (cnt 0) rbc)
  | .deref o1 o2 o3 => rawRow (derefRowOf mem sk.pc sk.fp o1 o2 o3 (cnt 0) (cnt 1) (cnt 2) rbc)
  | .jump oc od of =>
      jumpRaw (jumpRowOf mem sk.pc sk.fp oc od of (cnt 0) (cnt 1) (cnt 2) rbc)
        (if (mem.limbsAt (sk.fp * oc))[0] = 0 then 0 else ((mem.limbsAt (sk.fp * oc))[0])⁻¹)
        (if (mem.limbsAt (sk.fp * oc))[0] = 0 then 0 else 1)
  | .keccak om ocap oout f => rawRow (keccakRowOfSk mem sk om ocap oout f cnt rbc)

/-- The raw row of a skeleton has the width of its table. -/
theorem rowOf_size {κ : ℕ} (mem : MemoryImage κ) (sk : Skel) (cnt : ℕ → K) (rbc : K) :
    (rowOf mem sk cnt rbc).size = opWidth sk.ins.opcode := by
  unfold rowOf
  split <;> simp_all [opWidth, LeanIsaInstruction.opcode, rawRow_size, jumpRaw]

/-- **The row of an executing instruction sends `canonSends`**: if
the program fetches its instruction at its counter and the instruction executes from its state to
`next`, its row, in its table, sends the state step to `next`, the
bytecode read of its entry, the reads of the cells it reads with the counts `cnt` and its
cancelled pairs. -/
theorem rowOf_sends {κ : ℕ} {mem : MemoryImage κ} {sk : Skel} {next : Registers K}
    (hexec : execute mem sk.regs sk.ins = some next)
    (cnt : ℕ → K) (rbc : K) (data : ProverData K) :
    rowSends (opComponent sk.ins.opcode) (Environment.fromArray (rowOf mem sk cnt rbc) data) =
      canonSends mem sk next cnt rbc := by
  obtain ⟨pc, fp, ins⟩ := sk
  simp only [Skel.regs] at hexec
  cases ins with
  | xor oA oB oC =>
    simp only [LeanIsaInstruction.opcode, opComponent, rowOf]
    rw [xor_exec_sends hexec]
    simp [canonSends, readsOf, readAddrs, skipsOf, skipSends]
  | mulNative oA oB oC =>
    simp only [LeanIsaInstruction.opcode, opComponent, rowOf]
    rw [mul_exec_sends hexec]
    simp [canonSends, readsOf, readAddrs, skipsOf, skipSends]
  | setConstant o k =>
    simp only [LeanIsaInstruction.opcode, opComponent, rowOf]
    rw [set_exec_sends hexec]
    simp [canonSends, readsOf, readAddrs, skipsOf, skipSends]
  | deref o1 o2 o3 =>
    simp only [LeanIsaInstruction.opcode, opComponent, rowOf]
    rw [deref_exec_sends hexec]
    simp [canonSends, readsOf, readAddrs, skipsOf, skipSends]
  | jump oc od of =>
    simp only [LeanIsaInstruction.opcode, opComponent, rowOf]
    rw [jump_exec_sends hexec]
    simp [canonSends, readsOf, readAddrs, skipsOf, skipSends]
  | keccak om ocap oout f =>
    obtain ⟨-, -, -, -, rfl, -⟩ := keccak_exec_facts hexec
    exact keccak_exec_sends hexec cnt rbc data

end LeanVM.Arithmetization
