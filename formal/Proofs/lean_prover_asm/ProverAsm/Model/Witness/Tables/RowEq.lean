module

public import ProverAsm.Model.Witness.Tables.Address
public import ProverAsm.Model.Witness.Tables.Entries
public import ProverAsm.Model.Witness.Tables.Jump

/-!
# Each table's row is the specification's

A trace row records an entry of the run (`RowRel`): its `pc` and `fp` as the indices of the
step's, the instruction at `pc` the step's, its counts the entry's exponents, the cells its fill
reads in memory. Then each table's row is the entry's `rowIn` (`arithRow_eq`, `setRowOf_eq`,
`derefRow_eq`, `jumpRowW_eq`), and `KECCAK`'s but for its input lanes, which `q_keccak` holds
(`keccakRow_getD`), where its fills are the specification's and its input lanes the step's input
(`KeccakRel`).
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction LeanVM.Prover
open LeanVM.Protocol.Verifier

/-- The offsets of the cells a row's fill reads from memory. -/
def Op.readOffsets : Op → List Nat
  | .xor a b _ | .mul a b _ => [a, b]
  | .deref o1 _ o3 _ => [o1, o3]
  | .jump oc od of => [oc, od, of]
  | _ => []

/-- The fill's context agrees with the memory image `img` of `2^κ` cells: `gpow` holds the powers
of `g`, the memory is the image, and the powers `g^i` below `2^κ ≤ 2^32` are distinct. -/
structure CtxAgrees (ctx : FillCtx) {κ : Nat} (img : MemoryImage κ) : Prop where
  gpow : ∀ i (hi : i < ctx.gpow.size), ctx.gpow[i] = g ^ i
  mem : ∀ i (hi : i < 2 ^ κ), ctx.mem i = img ⟨i, hi⟩
  le : κ ≤ 32
  inj : ∀ t j, t < 2 ^ κ → j < 2 ^ κ → g ^ t = g ^ j → t = j

/-- A trace row records entry `e`: its `pc` and `fp` are the indices of the step's, the
instruction at `pc` is the step's, its bytecode count and its counts are the entry's exponents,
and the cells its fill reads lie in memory. -/
structure RowRel (ctx : FillCtx) (κ : Nat) (rpc rfp rbc : Nat) (rcounts : List Nat) (e : Entry) :
    Prop where
  pc : g ^ rpc = e.step.pc
  fp : g ^ rfp = e.step.fp
  ins : (ctx.prog.getD rpc default).toIns = e.step.ins
  bc : rbc = e.bc
  counts : ∀ j (hj : j < rcounts.length), rcounts[j] = e.reads.getD j 0
  inMem : ∀ o ∈ (ctx.prog.getD rpc default).readOffsets, rfp + o < 2 ^ κ

/-- `XOR`'s and `MUL`'s rows. -/
theorem arithRow_eq (ctx : FillCtx) {κ : Nat} (img : MemoryImage κ) (hc : CtxAgrees ctx img)
    (r : Xrow) (e : Entry) (hr : RowRel ctx κ r.pc r.fp r.bytecodeRead [r.ra, r.rb, r.rc] e)
    (hop : e.step.ins.opcode = .xor ∨ e.step.ins.opcode = .mulNative) :
    arithRow ctx r = e.row (powIndex κ) img := by
  have hg := ctx.gAt_eq hc.gpow
  have h0 : r.ra = e.reads.getD 0 0 := hr.counts 0 (by simp)
  have h1 : r.rb = e.reads.getD 1 0 := hr.counts 1 (by simp)
  have h2 : r.rc = e.reads.getD 2 0 := hr.counts 2 (by simp)
  have hm := hr.inMem
  rw [← hr.ins] at hop
  unfold Entry.row arithRow
  rw [← hr.ins, ← hr.pc, ← hr.fp, ← hr.bc]
  cases hp : ctx.prog.getD r.pc default with
  | xor a b c | mul a b c =>
    rw [hp] at hm
    simp only [Op.toIns, rowIn, ternaryOperands, hg, FillCtx.limbs, h0, h1, h2,
      limbsIn_gpow ctx img hc.mem hc.le hc.inj _ _ (hm a (by simp [Op.readOffsets])),
      limbsIn_gpow ctx img hc.mem hc.le hc.inj _ _ (hm b (by simp [Op.readOffsets]))]
    simp
  | _ => rw [hp] at hop; simp [Op.toIns, LeanIsaInstruction.opcode] at hop

/-- `SET`'s rows. -/
theorem setRowOf_eq (ctx : FillCtx) {κ : Nat} (img : MemoryImage κ) (hc : CtxAgrees ctx img)
    (r : Srow) (e : Entry) (hr : RowRel ctx κ r.pc r.fp r.bytecodeRead [r.r] e)
    (hop : e.step.ins.opcode = .setConstant) :
    setRowOf ctx r = e.row (powIndex κ) img := by
  have hg := ctx.gAt_eq hc.gpow
  have h0 : r.r = e.reads.getD 0 0 := hr.counts 0 (by simp)
  rw [← hr.ins] at hop
  unfold Entry.row setRowOf
  rw [← hr.ins, ← hr.pc, ← hr.fp, ← hr.bc]
  cases hp : ctx.prog.getD r.pc default with
  | set o k => simp [Op.toIns, rowIn, hg, h0]
  | _ => rw [hp] at hop; simp [Op.toIns, LeanIsaInstruction.opcode] at hop

/-- `DEREF`'s rows. -/
theorem derefRow_eq (ctx : FillCtx) {κ : Nat} (img : MemoryImage κ) (hc : CtxAgrees ctx img)
    (r : Drow) (e : Entry) (hr : RowRel ctx κ r.pc r.fp r.bytecodeRead [r.r1, r.r2, r.r3] e)
    (hop : e.step.ins.opcode = .deref) :
    derefRow ctx r = e.row (powIndex κ) img := by
  have hg := ctx.gAt_eq hc.gpow
  have h0 : r.r1 = e.reads.getD 0 0 := hr.counts 0 (by simp)
  have h1 : r.r2 = e.reads.getD 1 0 := hr.counts 1 (by simp)
  have h2 : r.r3 = e.reads.getD 2 0 := hr.counts 2 (by simp)
  have hm := hr.inMem
  rw [← hr.ins] at hop
  unfold Entry.row derefRow
  rw [← hr.ins, ← hr.pc, ← hr.fp, ← hr.bc]
  cases hp : ctx.prog.getD r.pc default with
  | deref o1 o2 o3 mode =>
    rw [hp] at hm
    simp only [Op.toIns, rowIn, hg, FillCtx.limbs, h0, h1, h2,
      limbsIn_gpow ctx img hc.mem hc.le hc.inj _ _ (hm o1 (by simp [Op.readOffsets])),
      limbsIn_gpow ctx img hc.mem hc.le hc.inj _ _ (hm o3 (by simp [Op.readOffsets]))]
    cases mode <;> simp [derefFlags, bitK] <;> constructor <;> rfl
  | _ => rw [hp] at hop; simp [Op.toIns, LeanIsaInstruction.opcode] at hop

/-- `JUMP`'s rows, with their inverse hints. -/
theorem jumpRowW_eq (ctx : FillCtx) {κ : Nat} (img : MemoryImage κ) (hc : CtxAgrees ctx img)
    (r : Jrow) (e : Entry) (hr : RowRel ctx κ r.pc r.fp r.bytecodeRead [r.rc, r.rd, r.rf] e)
    (hop : e.step.ins.opcode = .jump) :
    jumpRowW ctx r = e.row (powIndex κ) img := by
  have hg := ctx.gAt_eq hc.gpow
  have h0 : r.rc = e.reads.getD 0 0 := hr.counts 0 (by simp)
  have h1 : r.rd = e.reads.getD 1 0 := hr.counts 1 (by simp)
  have h2 : r.rf = e.reads.getD 2 0 := hr.counts 2 (by simp)
  have hm := hr.inMem
  rw [← hr.ins] at hop
  unfold Entry.row jumpRowW jumpCond jumpRow
  rw [← hr.ins, ← hr.pc, ← hr.fp, ← hr.bc]
  cases hp : ctx.prog.getD r.pc default with
  | jump oc od of =>
    rw [hp] at hm
    simp only [Op.toIns, rowIn, hg, h0, h1, h2,
      limbsIn_gpow ctx img hc.mem hc.le hc.inj _ _ (hm oc (by simp [Op.readOffsets])),
      limbsIn_gpow ctx img hc.mem hc.le hc.inj _ _ (hm od (by simp [Op.readOffsets])),
      limbsIn_gpow ctx img hc.mem hc.le hc.inj _ _ (hm of (by simp [Op.readOffsets]))]
    by_cases hz : (ctx.mem (addU32 r.fp oc)).limb 0 = 0 <;> simp [hz, invOrZero, bitK, jumpVCond] <;> rfl
  | _ => rw [hp] at hop; simp [Op.toIns, LeanIsaInstruction.opcode] at hop

/-! ## `KECCAK` -/

/-- `rowIn`'s parts of a `KECCAK` step from `fp`: its input state and its fills
`(fill, fill_b, part_b, part_a, fill_a)`. -/
def keccakParts (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (fp : K) :
    LeanIsaInstruction → KeccakState × (K × K × K × K × K)
  | .keccak om otail ob8 ocap oout ox f =>
    let cells :=
      (readCells (readIn memIdx img) fp (keccakInputCellOffset om otail ob8 ocap ox)).getD fun _ ↦ 0
    let input := (keccakInput f cells).getD (Vector.replicate 25 0)
    let outs := (List.range f.written).map fun k ↦ (readIn memIdx img (fp * (g ^ k * oout))).getD 0
    (input, keccakFills f cells outs)
  | _ => (Vector.replicate 25 0, 0, 0, 0, 0, 0)

theorem rowIn_keccak (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (pc fp : K) (c : Nat → K) (rbc : K) (om : Fin 4 → K) (otail ob8 ocap oout : K)
    (ox : Fin 2 → K) (f : KeccakFlags) :
    rowIn memIdx img pc fp c rbc (.keccak om otail ob8 ocap oout ox f) =
      let P := keccakParts memIdx img fp (.keccak om otail ob8 ocap oout ox f)
      #[pc, fp, keccakFlagWord f, P.2.2.2.1, P.2.2.2.2.1, om 0, om 1, om 2, om 3, otail, ob8,
          ocap, oout, ox 0, ox 1, P.2.1, P.2.2.1, P.2.2.2.2.2] ++
        Array.ofFn (fun l : Fin 25 ↦ laneK P.1 l) ++ outputWordsK (keccakF1600 P.1) ++
        ((inputWords P.1 (keccakFlagWord f).lane P.2.2.2.1.lane P.2.2.2.2.1.lane).map
          K.ofLane).toArray ++
        Array.ofFn (fun j : Fin keccakCounts ↦ c j) ++ #[rbc] := by
  simp only [rowIn, keccakParts]

/-- A `KECCAK` trace row records entry `e`: as `RowRel`, its counts one per read cell, its fills
the step's. -/
structure KeccakRel (ctx : FillCtx) (κ : Nat) (img : MemoryImage κ) (r : Krow) (e : Entry) :
    Prop extends RowRel ctx κ r.pc r.fp r.bytecodeRead r.r.toList e where
  size : r.r.size = keccakCounts
  fill : r.fill = (keccakParts (powIndex κ) img e.step.fp e.step.ins).2.1.lane
  placed : r.placed =
    let P := keccakParts (powIndex κ) img e.step.fp e.step.ins
    #[P.2.2.1.lane, P.2.2.2.1.lane, P.2.2.2.2.1.lane, P.2.2.2.2.2.lane]

/-- Two arrays alike but for `Z` and `L` of one size after `A`, read outside them. -/
theorem getD_append_mid (A Z L T : Array K) (hz : Z.size = L.size) (c : Nat)
    (hc : ¬ (A.size ≤ c ∧ c < A.size + Z.size)) :
    (A ++ (Z ++ T)).getD c 0 = (A ++ (L ++ T)).getD c 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_append]
  split
  · rfl
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), hz]

/-- **`KECCAK`'s rows**, but for the input lanes, where its input lanes are the step's. -/
theorem keccakRow_getD (ctx : FillCtx) {κ : Nat} (img : MemoryImage κ) (hc : CtxAgrees ctx img)
    (r : Krow) (e : Entry) (hr : KeccakRel ctx κ img r e) (hop : e.step.ins.opcode = .keccak)
    (input : KeccakState) (hin : input = (keccakParts (powIndex κ) img e.step.fp e.step.ins).1)
    (c : Nat) (hcol : ¬ (keccakIn ≤ c ∧ c < keccakOut)) :
    (keccakRow ctx r input (keccakF1600 input)).getD c 0 = (e.row (powIndex κ) img).getD c 0 := by
  have hg := ctx.gAt_eq hc.gpow
  have hcnt := hr.counts
  have hfill := hr.fill
  have hplaced := hr.placed
  have hsize := hr.size
  rw [← hr.ins] at hop hfill hplaced hin
  rw [← hr.fp] at hfill hplaced hin
  unfold Entry.row
  rw [← hr.ins, ← hr.pc, ← hr.fp, ← hr.bc]
  unfold keccakRow
  cases hp : ctx.prog.getD r.pc default with
  | keccak m tail b8 cap out x flags =>
    rw [hp] at hfill hplaced hin
    simp only [Op.toIns] at hfill hplaced hin ⊢
    rw [rowIn_keccak]
    generalize keccakParts (powIndex κ) img (g ^ r.fp) _ = P at hfill hplaced hin ⊢
    subst hin
    have hcs : r.r.map ctx.gAt = Array.ofFn (fun j : Fin keccakCounts ↦ g ^ e.reads.getD j 0) := by
      apply Array.ext
      · simp [hsize]
      · intro j h₁ h₂
        simp only [Array.getElem_map, Array.getElem_ofFn, hg]
        rw [← hcnt j (by simpa using h₁)]
        simp
    simp only [keccakOp, hfill, hplaced, hcs, hg, List.map_cons, List.map_nil, Array.append_assoc]
    have e0 : #[P.2.2.1.lane, P.2.2.2.1.lane, P.2.2.2.2.1.lane, P.2.2.2.2.2.lane].getD 0 0 =
      P.2.2.1.lane := rfl
    have e1 : #[P.2.2.1.lane, P.2.2.2.1.lane, P.2.2.2.2.1.lane, P.2.2.2.2.2.lane].getD 1 0 =
      P.2.2.2.1.lane := rfl
    have e2 : #[P.2.2.1.lane, P.2.2.2.1.lane, P.2.2.2.2.1.lane, P.2.2.2.2.2.lane].getD 2 0 =
      P.2.2.2.2.1.lane := rfl
    have e3 : #[P.2.2.1.lane, P.2.2.2.1.lane, P.2.2.2.2.1.lane, P.2.2.2.2.2.lane].getD 3 0 =
      P.2.2.2.2.2.lane := rfl
    have hK : ∀ a : K, K.ofLane a.lane = a := fun _ ↦ rfl
    simp only [e0, e1, e2, e3, hK, outputWordsK, List.map_toArray]
    rw [← Array.append_assoc, ← Array.append_assoc]
    exact getD_append_mid _ _ _ _ (by simp) c (by simpa [keccakOut, keccakIn, keccakHead] using hcol)
  | _ => rw [hp] at hop; simp [Op.toIns, LeanIsaInstruction.opcode] at hop

end ProverAsm.Model.Witness.Tables

end
