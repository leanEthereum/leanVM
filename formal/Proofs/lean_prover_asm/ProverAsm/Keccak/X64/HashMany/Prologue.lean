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
- `prologue_spec`: from the entry, with `HashManyPre`, the machine reaches `frameC`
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
    fun l bs hm => (htab _ hm).2.1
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

/-- **The prologue**: from the entry, with `HashManyPre`, the machine reaches the cut after the
prologue, the aligned frame's base its ghost 40. -/
theorem prologue_spec (hp : Placed code k) (hpre : HashManyPre S m0) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out S m0) noH frameC (Pf m0) g st ∧
      NoNew m0 st.data) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hdf0, hst, htab, -, -, -, -, hbs, -, -, -, -, hgot⟩ := hpre
  have hst' := hst
  obtain ⟨hnR, hR8, hmap⟩ := hst'
  have hn := hashManyStack_eq S
  have hK : 280 ≤ max keccakFStack S := Nat.le_max_left _ _
  have hR48 : (rspOf m0 - BitVec.ofNat 64 48).toNat = (rspOf m0).toNat - 48 := by bv_omega
  have hRn : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by bv_omega
  have hRn' : (rspOf m0).toNat - hashManyStack S + hashManyStack S = (rspOf m0).toNat := by omega
  have hbuf : ∀ (r : Nat) (b : BitVec 64) (sz : Nat), r ≠ 0 →
      (entryC.regions (entryG m0 48 labsE))[r]? = some (b, sz) → BufAt m0 (hashManyStack S) b sz :=
    fun r b sz hr h => entry_buf htab hbs hgot hr h
  -- The frame's bytes are the top of the stack `StackOk` maps.
  have hfmap : ∀ i < 56, (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i)).isSome := by
    intro i hi
    have := hmap (hashManyStack S - 48 + i) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 (hashManyStack S) +
      BitVec.ofNat 64 (hashManyStack S - 48 + i) = rspOf m0 - BitVec.ofNat 64 48 +
      BitVec.ofNat 64 i by bv_omega] at this
  have hwf : (entryC.envAt k (entryG m0 48 labsE) m0).WFRo := by
    refine ⟨fun r b sz h => ?_, fun r b sz h i hi => ?_, fun r r' b b' sz sz' hro hne h h' => ?_⟩
    · by_cases hr : r = 0
      · obtain ⟨rfl, rfl⟩ := entry_frame h hr
        omega
      · exact (hbuf _ _ _ hr h).2.1
    · by_cases hr : r = 0
      · obtain ⟨rfl, rfl⟩ := entry_frame h hr
        exact hfmap i hi
      · exact (hbuf _ _ _ hr h).1 i hi
    · have hr0 : r = 0 := by
        refine Classical.byContradiction fun hr0 => ?_
        obtain ⟨q, hq, -, -⟩ := region_of h
        rw [entryC_rs] at hq
        apply hro
        show r ∈ roE
        match r, hq with
        | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => decide
        | 0, _ => exact absurd rfl hr0
        | r + 9, hq => simp [rsE] at hq
      obtain ⟨rfl, rfl⟩ := entry_frame h hr0
      have := bufAt_apart (hbuf _ _ _ (hr0 ▸ hne.symm) h') hnR (a := rspOf m0 - BitVec.ofNat 64 48)
        (sz := 56) (by omega) (by omega)
      exact this
  have hout : ∀ (r : Nat) (b : BitVec 64) (sz : Nat),
      (entryC.regions (entryG m0 48 labsE))[r]? = some (b, sz) →
      ∀ i < sz, ¬Out S m0 (b + BitVec.ofNat 64 i) := by
    intro r b sz h i hi hout
    rw [out_iff hnR] at hout
    obtain ⟨hb1, hb2, -⟩ := aligned_bounds (m0 := m0) (hashManyStack_eq S) hnR
    have hs : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
        (rspOf m0).toNat - hashManyStack S := by bv_omega
    by_cases hr : r = 0
    · obtain ⟨rfl, rfl⟩ := entry_frame h hr
      have : (rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 48 + i := by
        bv_omega
      omega
    · obtain ⟨-, hnw, hap⟩ := hbuf _ _ _ hr h
      unfold Apart stackOf NoWrap at *
      have : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hs] at hap
      omega
  have hkw : ∀ w ∈ lwE, ∀ i < w.n,
      m0.dmem.get? ((entryC.envAt k (entryG m0 48 labsE) m0).base w.r +
        BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (entryC.envAt k (entryG m0 48 labsE) m0)) i) := by
    have hb : ∀ (j : Nat) (hj : j < labsE.length),
        (entryC.envAt k (entryG m0 48 labsE) m0).base (2 + j) =
          (Kraken.Labels.label! labsE[j].1).toBitVec := fun j hj =>
      entry_label_base (rest := [(2, 200)]) (lw := lwE) (ret := 0) (ro := roE) hj
    have tb : ∀ (l : Label) (bs : List UInt8), (l, bs) ∈ hashManyTables →
        BytesAt m0.dmem (Kraken.Labels.label! l).toBitVec bs := fun l bs hm => (htab _ hm).1
    intro w hw
    simp only [lwE, List.mem_append, List.mem_singleton] at hw
    rcases hw with (((((h | h) | h) | h) | h) | h) | rfl
    · exact table_words (tb rcLabel rcBytes (by simp [hashManyTables])) words_rc
        (hb 0 (by decide)) w h
    · exact table_words (tb ".LCPI203_0" rot8Shuffle (by simp [hashManyTables])) words_rot8
        (hb 1 (by decide)) w h
    · exact table_words (tb ".LCPI203_1" rot56Shuffle (by simp [hashManyTables])) words_rot56
        (hb 2 (by decide)) w h
    · exact table_words (tb ".LCPI203_2" (wordsBytes [0x8000000000000000])
        (by simp [hashManyTables])) words_end (hb 3 (by decide)) w h
    · exact table_words (tb ".LCPI203_3" (wordsBytes [keccakRC.getD 22 0])
        (by simp [hashManyTables])) words_rc22 (hb 4 (by decide)) w h
    · exact table_words (tb ".LCPI203_4" (wordsBytes [keccakRC.getD 23 0])
        (by simp [hashManyTables])) words_rc23 (hb 5 (by decide)) w h
    · intro i hi
      show m0.dmem.get? ((entryC.envAt k (entryG m0 48 labsE) m0).base (2 + 6) +
        BitVec.ofNat 64 (0 + i)) = _
      rw [hb 6 (by decide), Nat.zero_add]
      exact GotAt.byte hgot (by simp) hi
  have hA := At2.entry2 (k := k) (Out := Out S m0) (H := noH) (P := fun _ _ => True)
    (rest := [(2, 200)]) (labs := labsE) (lw := lwE) (ret := 0) (ro := roE) hwf hkw hout trivial
  refine At2.walk hp hA (cuts := [10]) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st' ⟨hm, hc, hpc⟩
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hg17 : entryG m0 48 labsE 17 = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [entryG_low (by decide)]
    rfl
  have hval : gOf σf (entryC.envAt k (entryG m0 48 labsE) m0) 40 = alignedBase m0 := by
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (entryG m0 48 labsE 17 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 3136) = _
    rw [hg17]
    simp [BinOp.apply, ext, low, alignedBase]
  obtain ⟨hb1, hb2, hb3⟩ := aligned_bounds (m0 := m0) hn hnR
  -- The ghosts after the edge: the entry's, and the aligned frame's base.
  have hgv : ∀ j, j ≠ 40 → gOf σf (entryC.envAt k (entryG m0 48 labsE) m0) j = entryG m0 48 labsE j := by
    intro j hj
    have hl : σf.lookup j = none := by
      simp only [σf, List.lookup_cons, List.lookup_nil]
      split
      · rename_i h; exact absurd (beq_iff_eq.mp h) hj
      · rfl
    simp only [gOf, sv, hl, Option.getD_none]
    rfl
  -- The regions of `frameC` after the edge: the entry's, and the aligned frame.
  have hfr9 : ∀ (r : Nat) (b : BitVec 64) (sz : Nat),
      (frameC.regions (gOf σf (entryC.envAt k (entryG m0 48 labsE) m0)))[r]? = some (b, sz) →
      (r = 9 ∧ b = alignedBase m0 ∧ sz = 3136) ∨
        (r < 9 ∧ (entryC.regions (entryG m0 48 labsE))[r]? = some (b, sz)) := by
    intro r b sz h
    obtain ⟨q, hq, rfl, rfl⟩ := region_of h
    rw [frameC_rs] at hq
    rcases Nat.lt_or_ge r 9 with hr | hr
    · rw [List.getElem?_append_left (by simp [rsE]; omega)] at hq
      refine .inr ⟨hr, ?_⟩
      rw [Cut.regions_get, entryC_rs, hq]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      have hq1 : q.1 ≠ 40 := by
        match r, hq with
        | 0, hq | 1, hq | 2, hq | 3, hq | 4, hq | 5, hq | 6, hq | 7, hq | 8, hq =>
          simp [rsE] at hq; rw [← hq]; decide
      exact (hgv q.1 hq1).symm
    · rw [List.getElem?_append_right (by simp [rsE]; omega)] at hq
      have : r = 9 := by
        rcases Nat.lt_or_ge r 10 with h' | h'
        · omega
        · have hn' : ([(40, 3136)] : List (Nat × Nat))[r - rsE.length]? = none :=
            List.getElem?_eq_none (by simp [rsE]; omega)
          rw [hn'] at hq
          cases hq
      subst this
      simp [rsE] at hq
      subst hq
      exact .inl ⟨rfl, hval, rfl⟩
  refine .done _ ⟨_, hA.next (B := frameC) hm hpc (σ := σf) (p := 9) (lim := [(0, 0, 48)])
    (by decide +kernel) ?_ (fun q hq => by cases hq) ?_ ?_ ⟨hm.df.trans hdf0, hval⟩,
    (NoNew.refl m0).of_match hA.wf rfl hm⟩
  · intro r hr b sz h
    rcases hfr9 r b sz h with ⟨rfl, rfl, rfl⟩ | ⟨hr', -⟩
    · refine ⟨fun i hi => ?_, by unfold NoWrap; omega, fun r2 b2 n2 hne h2 _ => ?_,
        fun _ i hi hout => ?_, fun hb => by simp [frameC] at hb⟩
      · have := hmap ((alignedBase m0).toNat -
          (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat + i) (by omega)
        refine hk _ ?_
        rwa [show rspOf m0 - BitVec.ofNat 64 (hashManyStack S) +
          BitVec.ofNat 64 ((alignedBase m0).toNat -
            (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat + i) =
          alignedBase m0 + BitVec.ofNat 64 i by bv_omega] at this
      · rcases hfr9 r2 b2 n2 h2 with ⟨rfl, -, -⟩ | ⟨-, h2e⟩
        · exact absurd rfl hne
        · by_cases hr0 : r2 = 0
          · obtain ⟨rfl, rfl⟩ := entry_frame h2e hr0
            unfold Apart
            omega
          · have := bufAt_apart (hbuf _ _ _ hr0 h2e) hnR (a := alignedBase m0) (sz := 3136)
              (by omega) (by omega)
            exact this
      · rw [out_iff hnR] at hout
        have : (alignedBase m0 + BitVec.ofNat 64 i).toNat = (alignedBase m0).toNat + i := by
          bv_omega
        omega
    · omega
  · intro q hq
    simp only [frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · show ((BinOp.apply .and .W64 ((frameC.envAt k (gOf σf (entryC.envAt k (entryG m0 48 labsE) m0))
        st'.data).base 9 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31))).toNat < 1
      rw [Env.base_eq (env := frameC.envAt k (gOf σf (entryC.envAt k (entryG m0 48 labsE) m0)) st'.data)
        (b := gOf σf (entryC.envAt k (entryG m0 48 labsE) m0) 40) (n := 3136) (by
          show (frameC.regions _)[9]? = _; rw [Cut.regions_get, frameC_rs]; rfl), hval]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, and31]
      omega
    · refine align_of (b := gOf σf (entryC.envAt k (entryG m0 48 labsE) m0) 19) (n := 32)
        (by show (frameC.regions _)[3]? = _; rw [Cut.regions_get, frameC_rs]; rfl) ?_
      rw [hgv 19 (by decide), show (19 : Nat) = 18 + 1 from rfl, entryG_lab (by decide)]
      have := (htab (".LCPI203_0", rot8Shuffle) (by simp [hashManyTables])).2.2
      rwa [show tableAlign ".LCPI203_0" = 32 by decide] at this
    · refine align_of (b := gOf σf (entryC.envAt k (entryG m0 48 labsE) m0) 20) (n := 32)
        (by show (frameC.regions _)[4]? = _; rw [Cut.regions_get, frameC_rs]; rfl) ?_
      rw [hgv 20 (by decide), show (20 : Nat) = 18 + 2 from rfl, entryG_lab (by decide)]
      have := (htab (".LCPI203_1", rot56Shuffle) (by simp [hashManyTables])).2.2
      rwa [show tableAlign ".LCPI203_1" = 32 by decide] at this
  · rintro a (⟨q, hq, b, sz, hb, h1, h2⟩ | h)
    · have hq' : q = (0, 0, 48) := by simpa [entryC, Cut2.entry, Cut.entry] using hq
      subst hq'
      obtain ⟨rfl, rfl⟩ := entry_frame hb rfl
      refine .inl ⟨(0, 0, 48), by simp [frameC], rspOf m0 - BitVec.ofNat 64 48, 56, ?_, h1, h2⟩
      show (frameC.regions _)[0]? = _
      rw [Cut.regions_get, frameC_rs]
      simp only [rsE, List.cons_append, List.getElem?_cons_zero, Option.map_some]
      have h17' : gOf σf ((Cut2.entry 48 [(2, 200)] labsE lwE 0 roE).envAt k (entryG m0 48 labsE) m0)
          17 = rspOf m0 - BitVec.ofNat 64 48 :=
        (hgv 17 (by decide)).trans (by rw [entryG_low (by decide)]; rfl)
      rw [h17']
    · exact h.elim
