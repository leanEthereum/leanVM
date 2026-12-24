module

public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.NoNew
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.At2
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public meta import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit
public meta import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit

/-!
# The entry and the prologue of `hash_many_from_state_uninit`: the realigned frame

The entry cut (`entryC`, `Cut2.entry`) has the six pushes and the return address (region 0), the
state at RCX (region 1, 200 bytes), the tables of `hashManyTables` (regions 2 to 7, label regions
at their labels) and `memcpy`'s GOT slot (region 8); all but region 0 read-only. Its words are the
tables' words (`tableWords`, the little-endian words of their bytes) and the slot's.

The function pushes RBP and five callee-saved registers, keeps RSP in RBP, then aligns RSP down to
32 bytes (`andq $-32, %rsp`) and takes its 3136-byte frame below (`subq $3136, %rsp`). The aligned
frame's base depends on the entry's RSP modulo 32, so it is no fixed offset of the entry's frame:
the cut after the prologue (`frameC`, directive 10) has it as a region of its own (region 9), new at
the edge, its base ghost 40 the value the walk computed (`alignedBase`), with RSP pointing at it
(`Cfg.tsub` reads a pointer to the base of a region new at the edge as its base ghost's value).

- `Out`: the outer memory, the callees' stack below the aligned frame (`hashManyStack`);
- `prologue_spec` (`Head`): from the entry, with `HashManyPre`, the machine reaches `frameC`
  (`At2.entry2`, the walk `wEntry`, `At2.next`).
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open LeanVM.Parameters LeanVM.Protocol.KeccakHash

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The little-endian word `j` of `bs`. -/
def leWord (bs : List UInt8) (j : Nat) : Nat :=
  (List.range 8).foldr (fun i acc => (bs.getD (8 * j + i) 0).toNat + 256 * acc) 0

/-- The words of a table at region `r`, its bytes `bs`. -/
def wordsOf (r : Nat) (bs : List UInt8) : List Write :=
  (List.range (bs.length / 8)).map fun j => ⟨r, 8 * j, 8, .lit (leWord bs j)⟩

/-- The label regions of the entry: the tables, then `memcpy`'s GOT slot. -/
def labsE : List (Label × Nat) :=
  [(rcLabel, 192), (".LCPI203_0", 32), (".LCPI203_1", 32), (".LCPI203_2", 8), (".LCPI203_3", 8),
    (".LCPI203_4", 8), (gotLabel "memcpy", 8)]

/-- The tables' words (regions 2 to 7) and the GOT slot's (region 8). -/
def lwE : List Write :=
  wordsOf 2 rcBytes ++ wordsOf 3 rot8Shuffle ++ wordsOf 4 rot56Shuffle ++
    wordsOf 5 (wordsBytes [0x8000000000000000]) ++ wordsOf 6 (wordsBytes [keccakRC.getD 22 0]) ++
    wordsOf 7 (wordsBytes [keccakRC.getD 23 0]) ++ [⟨8, 0, 8, .label "memcpy"⟩]

/-- The entry's read-only regions: the state, the tables, the GOT slot. -/
def roE : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]

/-- The entry: the 48 bytes of the six pushes below the return address (region 0), the state at
RCX (region 1), the tables and `memcpy`'s GOT slot (regions 2 to 8). -/
def entryC : Cut2 := Cut2.entry 48 [(2, 200)] labsE lwE 0 roE

/-- After the prologue (directive 10): RSP the aligned frame's base (region 9, ghost 40), RBP the
pushed RBP's slot, the pushed registers and the return address in region 0, the entry's regions,
the masks 32-aligned. -/
def frameC : Cut2 where
  i := 10
  rs := entryC.rs ++ [(40, 3136)]
  regs := allRegs.map fun r => (r, if r == .rsp then .ptr 9 0 else if r == .rbp then .ptr 0 40
    else if r == .rcx then .ptr 1 0 else .var r.idx)
  words := entryC.words ++ [⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]
  bounds := [alignFact 9 32, alignFact 3 32, alignFact 4 32]
  dirty := [(0, 0, 48)]
  labels := entryC.labels
  ro := roE

/-- The aligned frame's base: 48 bytes below the entry's RSP, aligned down to 32, less 3136. -/
def alignedBase (m0 : MachineData) : BitVec 64 :=
  ((rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 3136

/-- The outer memory: the callees' stack, the `8 + max keccakFStack S` bytes below the aligned
frame (a callee's return address and its stack). -/
def Out (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (alignedBase m0 - BitVec.ofNat 64 (8 + max keccakFStack S)) (8 + max keccakFStack S) a

/-- No heap part of the frame. -/
def noH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- After the prologue: the direction flag clear, ghost 40 the aligned frame's base. -/
def Pf (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ g 40 = alignedBase m0

-- The walk from the entry to the cut after the prologue.
set_option maxHeartbeats 0 in
sym_walk wEntry := run code (jumpTable code) [10] entryC.i entryC.S

/-- The edge's ghosts: the aligned frame's base, as the walk computed it. -/
def σf : List (Nat × Sym) :=
  [(40, .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 3136))]

/-- The edge from the prologue's leaf to the cut after it (checked here, by the walk's module). -/
theorem frame_ok : edgeOk2 σf entryC frameC 9 wEntry.S0 [(0, 0, 48)] = true := by decide +kernel

theorem hashManyStack_eq (S : Nat) :
    hashManyStack S = 48 + 32 + 3136 + 8 + max keccakFStack S := rfl

theorem and31 (x : BitVec 64) : (x &&& BitVec.ofNat 64 31).toNat = x.toNat % 32 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- Aligning down to 32: at most 31 less, a multiple of 32. -/
theorem mask_bounds (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 18446744073709551584).toNat ≤ x.toNat ∧
    x.toNat ≤ (x &&& BitVec.ofNat 64 18446744073709551584).toNat + 31 ∧
    (x &&& BitVec.ofNat 64 18446744073709551584).toNat % 32 = 0 := by
  have hsplit : x = (x &&& BitVec.ofNat 64 18446744073709551584) ||| (x &&& BitVec.ofNat 64 31) := by
    rw [← BitVec.and_or_distrib_left,
      show BitVec.ofNat 64 18446744073709551584 ||| BitVec.ofNat 64 31 = BitVec.allOnes 64 by decide,
      BitVec.and_allOnes]
  have hz : (x &&& BitVec.ofNat 64 18446744073709551584) &&& BitVec.ofNat 64 31 = 0#64 := by
    rw [BitVec.and_assoc,
      show BitVec.ofNat 64 18446744073709551584 &&& BitVec.ofNat 64 31 = 0#64 by decide,
      BitVec.and_zero]
  have h1 := and31 (x &&& BitVec.ofNat 64 18446744073709551584)
  rw [hz] at h1
  refine ⟨?_, ?_, by simpa using h1.symm⟩
  · rw [BitVec.toNat_and]; exact Nat.and_le_left
  · have := congrArg BitVec.toNat hsplit
    rw [BitVec.toNat_or] at this
    have h2 : (x &&& BitVec.ofNat 64 18446744073709551584).toNat |||
        (x &&& BitVec.ofNat 64 31).toNat ≤ _ := Nat.or_le_add
    have h3 := and31 x
    omega

/-- **Where the aligned frame is**: above the callees' stack, below the pushes, 32-aligned. -/
theorem aligned_bounds {m0 : MachineData} {n M : Nat} (hn : n = 48 + 32 + 3136 + 8 + M)
    (hR : n ≤ (rspOf m0).toNat) :
    (rspOf m0 - BitVec.ofNat 64 n).toNat + 9 + M ≤ (alignedBase m0).toNat ∧
      (alignedBase m0).toNat + 3136 ≤ (rspOf m0).toNat - 48 ∧ (alignedBase m0).toNat % 32 = 0 := by
  unfold alignedBase
  obtain ⟨h1, h2, h3⟩ := mask_bounds (rspOf m0 - BitVec.ofNat 64 48)
  generalize (rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551584 = z at *
  have : (rspOf m0 - BitVec.ofNat 64 48).toNat = (rspOf m0).toNat - 48 := by bv_omega
  refine ⟨by bv_omega, by bv_omega, ?_⟩
  have : (z - BitVec.ofNat 64 3136).toNat = z.toNat - 3136 := by bv_omega
  omega

/-- **The outer memory**, as a range of addresses: just below the aligned frame. -/
theorem out_iff {S : Nat} {m0 : MachineData} (hR : hashManyStack S ≤ (rspOf m0).toNat)
    {a : BitVec 64} : Out S m0 a ↔ (alignedBase m0).toNat - (8 + max keccakFStack S) ≤ a.toNat ∧
      a.toNat < (alignedBase m0).toNat := by
  obtain ⟨h1, -, -⟩ := aligned_bounds (m0 := m0) (hashManyStack_eq S) hR
  have hs : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by bv_omega
  have e : (alignedBase m0 - BitVec.ofNat 64 (8 + max keccakFStack S)).toNat =
      (alignedBase m0).toNat - (8 + max keccakFStack S) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  unfold Out InRange
  rw [BitVec.toNat_sub, e]
  have := a.isLt
  omega

/-! ## The regions -/

/-- The entry's regions: base ghost and size. -/
def rsE : List (Nat × Nat) :=
  [(17, 56), (2, 200), (18, 192), (19, 32), (20, 32), (21, 8), (22, 8), (23, 8), (24, 8)]

theorem entryC_rs : entryC.rs = rsE := by decide +kernel

theorem frameC_rs : frameC.rs = rsE ++ [(40, 3136)] := by decide +kernel

/-- A region of a cut with the entry's regions (and more after them). -/
theorem region_of {c : Cut} {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {sz : Nat}
    (h : (c.regions g)[r]? = some (b, sz)) : ∃ q, c.rs[r]? = some q ∧ b = g q.1 ∧ sz = q.2 := by
  rw [Cut.regions_get] at h
  cases hq : c.rs[r]? with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨q, rfl, h.1.symm, h.2.symm⟩

theorem labsE_length : labsE.length = 7 := rfl

/-- The entry's ghost of label region `i`: its label's address. -/
theorem entryG_lab [Kraken.Labels] {m0 : MachineData} {i : Nat} (hi : i < labsE.length) :
    entryG m0 48 labsE (18 + i) = (Kraken.Labels.label! labsE[i].1).toBitVec := by
  unfold entryG
  rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩)]
  simp only [Nat.add_sub_cancel_left]

/-! ## The tables' words -/

/-- The little-endian words of a table are its bytes. -/
def WordsOk (bs : List UInt8) : Prop :=
  ∀ j < bs.length / 8, ∀ i < 8, bs[8 * j + i]? = some (byteOf (BitVec.ofNat 64 (leWord bs j)) i)

instance (bs : List UInt8) : Decidable (WordsOk bs) := by unfold WordsOk; infer_instance

theorem words_rc : WordsOk rcBytes := by decide +kernel
theorem words_rot8 : WordsOk rot8Shuffle := by decide +kernel
theorem words_rot56 : WordsOk rot56Shuffle := by decide +kernel
theorem words_end : WordsOk (wordsBytes [0x8000000000000000]) := by decide +kernel
theorem words_rc22 : WordsOk (wordsBytes [keccakRC.getD 22 0]) := by decide +kernel
theorem words_rc23 : WordsOk (wordsBytes [keccakRC.getD 23 0]) := by decide +kernel

theorem len_rc : rcBytes.length = 192 := by decide +kernel
theorem len_rot8 : rot8Shuffle.length = 32 := by decide +kernel
theorem len_rot56 : rot56Shuffle.length = 32 := by decide +kernel
theorem len_w1 (w : UInt64) : (wordsBytes [w]).length = 8 := by simp [wordsBytes, wordBytes]

/-- A table's words in a cut, from its bytes at its label. -/
theorem table_words [Kraken.Labels] {d : DataMem} {l : Label} {bs : List UInt8}
    (hb : BytesAt d (Kraken.Labels.label! l).toBitVec bs) (hok : WordsOk bs) {r : Nat} {E : Env}
    (hbase : E.base r = (Kraken.Labels.label! l).toBitVec) :
    ∀ w ∈ wordsOf r bs, ∀ i < w.n,
      d.get? (E.base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval E) i) := by
  intro w hw i hi
  simp only [wordsOf, List.mem_map, List.mem_range] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  simp only at hi ⊢
  rw [hbase]
  have h8 : 8 * j + i < bs.length := by have := Nat.div_mul_le_self bs.length 8; omega
  rw [hb (8 * j + i) h8, ← List.getElem?_eq_getElem h8, hok j hj i hi]
  rfl

/-! ## The regions of the entry -/

section
variable [Kraken.Labels] {S : Nat} {m0 : MachineData}

theorem tableAt_mem {t : Label × List UInt8} (ht : t ∈ hashManyTables)
    (h : TablesAt m0 (hashManyStack S) hashManyTables) : TableAt m0 (hashManyStack S) t := h t ht

omit [Kraken.Labels] in
/-- A `BufAt` is mapped, does not wrap and is apart from the stack window. -/
theorem bufAt_apart {n : Nat} {b : BitVec 64} {len : Nat} (h : BufAt m0 n b len)
    {a : BitVec 64} {sz : Nat} (hn : n ≤ (rspOf m0).toNat) (ha : (rspOf m0).toNat - n ≤ a.toNat)
    (hs : a.toNat + sz ≤ (rspOf m0).toNat + 8) : Apart a sz b len := by
  obtain ⟨-, -, hap⟩ := h
  unfold Apart stackOf at *
  have : (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n := by bv_omega
  omega

end

/-! ## The entry and the prologue -/

section
variable [Host] {k : Nat} {S : Nat} {m0 : MachineData}

/-- The entry's regions but the frame: each a `BufAt`, from `HashManyPre`. -/
theorem entry_buf (htab : TablesAt m0 (hashManyStack S) hashManyTables)
    (hbs : BufAt m0 (hashManyStack S) (m0.regs.get64 .rcx) 200)
    (hgot : GotAt m0 (hashManyStack S) [(m0.regs.get64 .r8, (m0.regs.get64 .r9).toNat)] ["memcpy"])
    {r : Nat} {b : BitVec 64} {sz : Nat} (hr : r ≠ 0)
    (h : (entryC.regions (entryG m0 48 labsE))[r]? = some (b, sz)) :
    BufAt m0 (hashManyStack S) b sz := by
  obtain ⟨q, hq, rfl, rfl⟩ := region_of h
  rw [entryC_rs] at hq
  have tab : ∀ (l : Label) (bs : List UInt8), (l, bs) ∈ hashManyTables →
      BufAt m0 (hashManyStack S) (Kraken.Labels.label! l).toBitVec bs.length :=
    fun l bs hm => (htab _ hm).2
  match r, hq with
  | 1, hq =>
    cases hq
    show BufAt m0 _ (entryG m0 48 labsE 2) 200
    rw [entryG_low (by decide)]
    exact hbs
  | 2, hq =>
    cases hq
    rw [show (18 : Nat) = 18 + 0 from rfl, entryG_lab (by decide)]
    have := tab rcLabel rcBytes (by simp [hashManyTables])
    rwa [len_rc] at this
  | 3, hq =>
    cases hq
    rw [show (19 : Nat) = 18 + 1 from rfl, entryG_lab (by decide)]
    have := tab ".LCPI203_0" rot8Shuffle (by simp [hashManyTables])
    rwa [len_rot8] at this
  | 4, hq =>
    cases hq
    rw [show (20 : Nat) = 18 + 2 from rfl, entryG_lab (by decide)]
    have := tab ".LCPI203_1" rot56Shuffle (by simp [hashManyTables])
    rwa [len_rot56] at this
  | 5, hq =>
    cases hq
    rw [show (21 : Nat) = 18 + 3 from rfl, entryG_lab (by decide)]
    have := tab ".LCPI203_2" (wordsBytes [0x8000000000000000]) (by simp [hashManyTables])
    rwa [len_w1] at this
  | 6, hq =>
    cases hq
    rw [show (22 : Nat) = 18 + 4 from rfl, entryG_lab (by decide)]
    have := tab ".LCPI203_3" (wordsBytes [keccakRC.getD 22 0]) (by simp [hashManyTables])
    rwa [len_w1] at this
  | 7, hq =>
    cases hq
    rw [show (23 : Nat) = 18 + 5 from rfl, entryG_lab (by decide)]
    have := tab ".LCPI203_4" (wordsBytes [keccakRC.getD 23 0]) (by simp [hashManyTables])
    rwa [len_w1] at this
  | 8, hq =>
    cases hq
    rw [show (24 : Nat) = 18 + 6 from rfl, entryG_lab (by decide)]
    obtain ⟨hb, hnw, hap, -⟩ := hgot.1 "memcpy" (by simp)
    refine ⟨fun i hi => ?_, hnw, hap⟩
    have := hb i (by simpa [Int.toBytes_length] using hi)
    show (m0.dmem.get? (gotAddr "memcpy" + _)).isSome = true
    rw [this]
    rfl
  | r + 9, hq => simp [rsE] at hq

/-- The entry's frame: 56 bytes from 48 below the entry's RSP. -/
theorem entry_frame {r : Nat} {b : BitVec 64} {sz : Nat}
    (h : (entryC.regions (entryG m0 48 labsE))[r]? = some (b, sz)) (hr : r = 0) :
    b = rspOf m0 - BitVec.ofNat 64 48 ∧ sz = 56 := by
  subst hr
  obtain ⟨q, hq, rfl, rfl⟩ := region_of h
  rw [entryC_rs] at hq
  cases hq
  exact ⟨by rw [entryG_low (by decide)]; rfl, rfl⟩

/-- A region's base aligned to 32 meets its `alignFact`. -/
theorem align_of {E : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hreg : E.regions[r]? = some (b, n))
    (h : b.toNat % 32 = 0) : ((alignFact r 32).1.eval E).toNat < (alignFact r 32).2 := by
  show ((BinOp.apply .and .W64 (E.base r + BitVec.ofInt 64 0) (BitVec.ofNat 64 31))).toNat < 1
  rw [Env.base_eq hreg]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, and31]
  omega
