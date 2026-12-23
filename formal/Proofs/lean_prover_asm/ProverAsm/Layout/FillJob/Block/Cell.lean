module

public import ProverAsm.Layout.FillJob.Block.Cut
public import ProverAsm.Layout.FillJob.Block.Op
public import ProverAsm.Layout.FillJob.Lookups
public import ProverAsm.Bus.X64.Coarsen.Exit

/-!
# The fills' block closures: a memory cell

`Memory::cell(fp + o)` as the closures inline it: the address `fp + o` on 32 bits (`cellIx_eval`), its page
`addr / 2^16` (`page_eval`), checked against the pages' count; the page's address from the pages' buffer, the cell
at `32 (addr mod 2^16)` in it (`cellOff_eval`), or `Cell::UNWRITTEN` when the page is past the pages.

`CellIn c a`: the cell's word at `a` at the start, its 24 bytes read (the memory's or `Cell::UNWRITTEN`'s),
not wrapping; `cellIn_page`, `cellIn_unwritten`, `cellIn_pageOr` give it; `cellIn_limb` loads a limb at a cut.
`MaAt`: the memory's address in `ctx`; `pageOr`: a page's address, `0` past the pages; `pageS_eval`,
`pageLt_eval`, `cellAddr_eval`: the walks' page, page test and cell address.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (unwrittenCellLabel unwrittenCellTables)
open ProverAsm.Model.Witness.Tables (addU32)
open ProverAsm.Model.Witness.Columns (Memory Cell)
open LeanVM.Parameters (K E)
open ProverAsm.Bus.X64.Coarsen (add64 ult64)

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

/-! ## The memory and its pages -/

/-- The memory's address `x`: `ctx`'s word at `32`, in the bytes the claims read. -/
def MaAt (B : Blk) (x : BitVec 64) : Prop := UsizeAt (restrictTo B.m0.dmem B.a.reads) (off B.y.ctx 32) x.toNat

/-- The page `p`'s address, or `0` past the pages (the code's `xorl` before the cell's `cmove`). -/
def pageOr (B : Blk) (p : Nat) : BitVec 64 := if p < B.a.mem.pages.size then B.a.pages p else 0

/-- A cell's address is a `u32`. -/
theorem addU32_lt (x y : Nat) : ProverAsm.Model.Witness.Tables.addU32 x y < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-- **A cell's page** as the walks compute it from `fp` and the offset. -/
theorem pageS_eval {x y : Nat} :
    BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)))
      (BitVec.ofNat 64 16) = BitVec.ofNat 64 (ProverAsm.Model.Witness.Tables.addU32 x y / 2 ^ 16) := by
  rw [cellIx_eval, page_eval (addU32_lt x y)]

/-- **A page below the pages' count**, as the walks test it (`cmpq`, `jae`). -/
theorem pageLt_eval {p n : Nat} (hp : p < 2 ^ 64) (hn : n < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 n) = decide (p < n) := by
  rw [ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hn]

/-- **A cell's page below the pages' count**, as the walks test it (`cmpq`, `jae`), from `fp`, the offset and the
count. -/
theorem pageCond_eval [Kraken.Labels] {env : Env} {a b c : Sym} {x y n : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hc : c.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (SBool.not (.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.bin .add .W64 a b)) (.lit 16)) c)).eval env =
      !decide (ProverAsm.Model.Witness.Tables.addU32 x y / 2 ^ 16 < n) := by
  show (!CmpOp.apply .ult .W64 (BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64
    (a.eval env) (b.eval env))) (BitVec.ofNat 64 16)) (c.eval env)) = _
  rw [ha, hb, hc, pageS_eval, pageLt_eval (by have := addU32_lt x y; omega) hn]

/-- A page below the pages' count: `pageOr` is its address. -/
theorem pageOr_lt {B : Blk} {p : Nat} (h : p < B.a.mem.pages.size) : pageOr B p = B.a.pages p := by
  unfold pageOr
  split
  · rfl
  · exact absurd h ‹_›

/-- A page past the pages: `pageOr` is `0`. -/
theorem pageOr_ge {B : Blk} {p : Nat} (h : ¬ p < B.a.mem.pages.size) : pageOr B p = 0 := by
  unfold pageOr
  split
  · exact absurd ‹_› h
  · rfl

/-- **A cell's address in its page**, as the walks compute it (`testq`, `cmove` of `Cell::UNWRITTEN`), from the
page's address. -/
theorem cellAddr_eval [Kraken.Labels] (env : Env) {pg : Sym} {c : Nat}
    (ix : Sym) (hix : ix.eval env = BitVec.ofNat 64 c) :
    (Sym.ite (.cmp .eq .W64 (.bin .and .W64 pg pg) (.lit 0)) (.label unwrittenCellLabel)
      (.bin .add .W64 pg (.bin .shl .W32 (.un (.zext .W16) .W32 ix) (.lit 5)))).eval env =
      if pg.eval env = 0 then addrOf unwrittenCellLabel else pg.eval env + BitVec.ofNat 64 (32 * (c % 2 ^ 16)) := by
  show (if (SBool.cmp .eq .W64 (.bin .and .W64 pg pg) (.lit 0)).eval env then _ else _) = _
  rw [andSelf_eq0]
  by_cases h : pg.eval env = 0
  · simp only [h, decide_true, ite_true]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    show BinOp.apply .add .W64 (pg.eval env)
      (BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 (ix.eval env)) (BitVec.ofNat 64 5)) = _
    rw [hix, cellOff_eval, add64]

/-- **The cell at its page's address or `Cell::UNWRITTEN`**, from the page's address or `0` (`pageOr`). -/
theorem cellIn_pageOr [Kraken.Labels] {sh : Shape} {B : Blk} (hpre : B.Pre sh) {ma : BitVec 64}
    (hcells : CellsAt (restrictTo B.m0.dmem B.a.reads) ma B.a.mem B.a.pages B.a.pagesBuf) (c : Nat) :
    CellIn sh B c (if pageOr B (c / 2 ^ 16) = 0 then addrOf unwrittenCellLabel
      else pageOr B (c / 2 ^ 16) + BitVec.ofNat 64 (32 * (c % 2 ^ 16))) := by
  unfold pageOr
  by_cases hp : c / 2 ^ 16 < B.a.mem.pages.size
  · have hnz : B.a.pages (c / 2 ^ 16) ≠ 0 := fun h => by
      obtain ⟨-, -, -, -, hpg⟩ := hcells
      exact (hpg _ hp).2.2.1 (by rw [h]; rfl)
    simp only [hp, ite_true, hnz, ite_false]
    exact cellIn_page hcells hp
  · simp only [hp, ite_false, ite_true]
    exact cellIn_unwritten hpre (by omega)


/-- A page's 8-byte word in the pages' buffer does not wrap. -/
theorem pageWord_noWrap {buf : BitVec 64} {n p : Nat} (h : NoWrap buf (8 * n)) (hp : p < n) :
    NoWrap (off buf (8 * p)) 8 := by
  unfold NoWrap at h ⊢
  rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

section
variable [Host] {sh : Shape} {k : Nat} {B : Blk} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A 4-byte word of the restricted memory, loaded at a cut** whose region `r` is at `a`. -/
theorem load4_cut (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {r o v : Nat} {a : BitVec 64} (hb : (c.envAt k g st.data).base r = a)
    (h : ProverAsm.Contract.Layout.U32At (restrictTo B.m0.dmem B.a.reads) (off a o) v) :
    (c.envAt k g st.data).load r o 4 = BitVec.ofNat 64 v :=
  ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by rw [hb]; exact wordAt_cut hpre hS8 hc hA h)

/-- **A `usize` of the restricted memory, loaded at a cut** whose region `r` is at `a`. -/
theorem load8_cut (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) (hc : sh.IsCut c = true)
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) c P g st)
    {r n o : Nat} {a x : BitVec 64} (hr : (c.envAt k g st.data).regions[r]? = some (a, n))
    (h : UsizeAt (restrictTo B.m0.dmem B.a.reads) (off a o) x.toNat) :
    (c.envAt k g st.data).load r o 8 = x := by
  rw [ProverAsm.Bus.X64.Coarsen.load_usize hr (usize_cut hpre hS8 hc hA h), BitVec.ofNat_toNat, BitVec.setWidth_eq]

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
