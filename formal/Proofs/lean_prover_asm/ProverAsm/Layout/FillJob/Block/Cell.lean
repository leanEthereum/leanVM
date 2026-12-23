module

public import ProverAsm.Layout.FillJob.Block.Cut
public import ProverAsm.Layout.FillJob.Block.Op
public import ProverAsm.Layout.FillJob.Lookups

/-!
# The fills' block closures: a memory cell

`Memory::cell(fp + o)` as the closures inline it: the address `fp + o` on 32 bits (`cellIx_eval`), its page
`addr / 2^16` (`page_eval`), checked against the pages' count; the page's address from the pages' buffer, the cell
at `32 (addr mod 2^16)` in it (`cellOff_eval`), or `Cell::UNWRITTEN` when the page is past the pages.

`CellIn c a`: the cell's word at `a` at the start, its 24 bytes read (the memory's or `Cell::UNWRITTEN`'s),
not wrapping; `cellIn_page`, `cellIn_unwritten` give it; `cellIn_limb` loads a limb at a cut.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel unwrittenCellTables)
open ProverAsm.Model.Witness.Tables (addU32)
open ProverAsm.Model.Witness.Columns (Memory Cell)
open LeanVM.Parameters (K E)

@[expose] public section

/-! ## The address arithmetic -/

/-- **`fp + o` on 32 bits** (`leal`), of two `u32`s. -/
theorem cellIx_eval (x y : Nat) :
    UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) =
      BitVec.ofNat 64 (addU32 x y) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat, addU32]
  omega

/-- **The page of a 32-bit address** (`shrl $16`). -/
theorem page_eval {c : Nat} (hc : c < 2 ^ 32) :
    BinOp.apply .shr .W32 (BitVec.ofNat 64 c) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (c / 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, shiftCount, shiftMask, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_setWidth]
  omega

/-- **The cell's offset in its page** (`movzwl`, `shll $5`): `32 (c mod 2^16)`. -/
theorem cellOff_eval (c : Nat) :
    BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 c)) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (32 * (c % 2 ^ 16)) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, UnOp.apply, low, ext, shiftCount, shiftMask, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_setWidth]
  omega

/-- A `test`-and-`cmove` of a word with itself: the word is `0`. -/
theorem andSelf_eq0 [Kraken.Labels] (env : Env) (e : Sym) :
    (SBool.cmp .eq .W64 (.bin .and .W64 e e) (.lit 0)).eval env = decide (e.eval env = 0) := by
  simp [SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low, ext]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]

/-! ## The cell -/

section
variable [Kraken.Labels] (sh : Shape) (B : Blk)

/-- **Cell `c`'s word at `a`** at the start: its 24 bytes, not wrapping, read (the memory's or the read-only
data's). -/
def CellIn (c : Nat) (a : BitVec 64) : Prop :=
  BytesAt B.m0.dmem a (B.a.mem.cell c).word.toBytes ∧ NoWrap a 24 ∧
    ∀ i < 24, InRegions (fillEnvRegions sh.kind B.y ++ fillRodata) (a + BitVec.ofNat 64 i) ∨
      B.a.reads (a + BitVec.ofNat 64 i)

end

/-- An `E`'s limb `i`'s 8 bytes, of its 24. -/
theorem limb_bytes {d : DataMem} {a : BitVec 64} {x : E} (h : BytesAt d a x.toBytes) (i : Fin 3) :
    BytesAt d (a + BitVec.ofNat 64 (8 * i.val)) (x.limb i).toBytes := by
  intro u hu
  rw [length_toBytes] at hu
  have hi := i.isLt
  have hl : 8 * i.val + u < ([x.limb 0, x.limb 1, x.limb 2].flatMap K.toBytes).length := by
    rw [length_flatMap_toBytes]; simp; omega
  have := h (8 * i.val + u) (by rw [e_toBytes]; exact hl)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, this, toBytes_getElem]
  congr 1
  simp only [e_toBytes]
  rw [flatMap_toBytes_getElem _ (by simp only [List.length_cons, List.length_nil]; omega) hu hl]
  match i with
  | 0 | 1 | 2 => rfl

section
variable [Kraken.Labels] {sh : Shape} {B : Blk}

/-- **A cell of a page**: in the page, at `32 (c mod 2^16)`. -/
theorem cellIn_page {ma : BitVec 64}
    (h : CellsAt (restrictTo B.m0.dmem B.a.reads) ma B.a.mem B.a.pages B.a.pagesBuf) {c : Nat}
    (hc : c / 2 ^ 16 < B.a.mem.pages.size) :
    CellIn sh B c (B.a.pages (c / 2 ^ 16) + BitVec.ofNat 64 (32 * (c % 2 ^ 16))) := by
  obtain ⟨-, -, -, -, hp⟩ := h
  obtain ⟨-, -, -, hnw, hcells⟩ := hp _ hc
  have hm := Nat.mod_lt c (show 0 < 2 ^ 16 by decide)
  obtain ⟨hb, -⟩ := hcells (c % 2 ^ 16) hm
  have hcell : B.a.mem.cell c = B.a.mem.pages[c / 2 ^ 16].getD (c % 2 ^ 16) Cell.unwritten := by
    have hc' : c / 65536 < B.a.mem.pages.size := hc
    have hand : c &&& 65535 = c % 65536 := Nat.and_two_pow_sub_one_eq_mod c 16
    simp only [Memory.cell, Memory.page, ProverAsm.Model.Witness.Columns.cellIn, Nat.shiftRight_eq_div_pow,
      ProverAsm.Model.Witness.Columns.pageLog, Array.getElem?_eq_getElem hc', Array.getD, Nat.reducePow,
      Nat.reduceSub, hand]
  rw [← hcell] at hb
  obtain ⟨hb', hR⟩ := BytesAt.of_restrictTo hb
  have hlen : (B.a.mem.cell c).word.toBytes.length = 24 := by
    simp [LeanVM.Parameters.E.toBytes, length_toBytes]
  refine ⟨hb', ?_, fun i hi => .inr (hR i (by rw [hlen]; exact hi))⟩
  unfold NoWrap at hnw ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **A cell past the pages** is `Cell::UNWRITTEN`, 24 zero bytes at its label. -/
theorem cellIn_unwritten (hpre : B.Pre sh) {c : Nat} (hc : B.a.mem.pages.size ≤ c / 2 ^ 16) :
    CellIn sh B c (addrOf unwrittenCellLabel) := by
  have hinv := hpre.2.1
  have hmem : (unwrittenCellLabel, List.replicate 32 (0 : UInt8)) ∈
      ProverAsm.Statement.Build.X64.tableFillTables ++ unwrittenCellTables ++
        ProverAsm.Statement.Keccak.keccakFTables :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hreg : (addrOf unwrittenCellLabel, 32) ∈ fillEnvRegions sh.kind B.y ++ fillRodata :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hmem, rfl⟩))
  have hnw : NoWrap (addrOf unwrittenCellLabel) 32 := hinv.2.2.2.2.2.2.2.2.2.1 _ hreg
  have htab := (tablesAt_of_pre hpre (ts := unwrittenCellTables) (fun t ht => by
    simp only [unwrittenCellTables, List.mem_singleton] at ht; subst ht; exact hmem) (by
    intro t ht; simp only [unwrittenCellTables, List.mem_singleton] at ht; subst ht; simp)) _
    (List.mem_singleton_self _)
  have hz : (B.a.mem.cell c).word.toBytes = List.replicate 24 0 := by
    rw [Memory.cell_of_le hc]; rfl
  refine ⟨fun i hi => ?_, by unfold NoWrap at hnw ⊢; omega, fun i hi => .inl ⟨_, hreg, inRange_off _ (by omega)⟩⟩
  have hi' : i < 24 := by rw [hz, List.length_replicate] at hi; exact hi
  have := htab.1.1 i (by simp; omega)
  simp only [List.getElem_replicate] at this
  exact this.trans (by simp only [hz, List.getElem_replicate])

end

section
variable [Host] {sh : Shape} {k : Nat} {B : Blk} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A cell's limb, loaded at a cut** whose region `r` is the cell. -/
theorem cellIn_limb (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {x : Nat} {a : BitVec 64} (h : CellIn sh B x a) {r : Nat} (hb : (c.envAt k g st.data).base r = a)
    (i : Fin 3) :
    (c.envAt k g st.data).load r (8 * i.val) 8 = kWord ((B.a.mem.cell x).word.limb i) := by
  obtain ⟨hb0, -, hR⟩ := h
  have hlen : (B.a.mem.cell x).word.toBytes.length = 24 := by
    simp [LeanVM.Parameters.E.toBytes, length_toBytes]
  have hst : BytesAt st.data.dmem a (B.a.mem.cell x).word.toBytes := fun u hu => by
    have hF : FillReads sh.kind B.y B.a (a + BitVec.ofNat 64 u) :=
      (hR u (by rw [hlen] at hu; exact hu)).elim .inl fun h => .inr (.inl h)
    have hT : ¬ T56 (a + BitVec.ofNat 64 u) := hpre.2.1.2.2.2.2.2.2.2.2.2.2.2.1 _
      ((hR u (by rw [hlen] at hu; exact hu)).elim .inl .inr)
    rw [reads_same hpre hS8 hc hA hF hT]
    exact hb0 u hu
  apply load_word
  show BytesAt st.data.dmem _ _
  rw [hb]
  exact limb_bytes hst i

end

end

end ProverAsm.Layout.FillJob.Block
