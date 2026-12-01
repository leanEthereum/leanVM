module

public import X86.Pilot.EmbedRunWalks
public import X86.Pilot.Memcpy
public import X86.Sym.ByteChain
public import X86.Spec.Bytes

/-!
# `kernels::embed_run`'s contract and frame

`embed_run(block, j, out)` (`crates/stable_prover/keccak_gkr/src/kernels.rs`): the eight positions from `j`, words
`block[8 j..8 j + 64]`, transposed (`transpose_words`), and `out[4 q + f]` lane `i` the image of field `f` of word `i`
of the transposed row `q` (`map_fields(&EMBEDDING, words[q])[f]`). LTO passes the block's address in RDI and `j` in
RSI with the block's length fixed at `BLOCK_LEN = 12800` words: the binary traps unless `8 j + 64 <= 12800`, which its
callers ensure, a precondition the Rust does not state (`Pre.jB`). The output is in RDX. The frame is aligned down to
32 bytes after the pushes.
-/

namespace X86.Pilot.EmbedRun

open X86.Sym X86.Code.F.Kernels_embed_run_82bfd8a1 X86.Pilot.VecBytes X86.Pilot.EmbedRunModel X86.Pilot.EmbedRunWalks

@[expose] public section

section
variable [XHostV]

/-- The block's address, `j`, the output. -/
def P (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def jOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def outA (m : MachineData) : BitVec 64 := m.regs.get64 .rdx
/-- The eight positions, `block[8 j..8 j + 64]`. -/
def slice (m : MachineData) : BitVec 64 := P m + BitVec.ofNat 64 (64 * jOf m)
/-- The pushes and the return address; the aligned RSP; the frame, from 64 below it; the stack the function uses. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 40
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 1664
def Fb (m : MachineData) : BitVec 64 := G m - BitVec.ofNat 64 64
def T (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 1800

/-- The tables: `.LCPI135_0`, then the loop's. -/
def t0A : BitVec 64 := (Labels.label ".LCPI.Kernels_embed_run_82bfd8a1.0").toBitVec
def tabA (i : Nat) : BitVec 64 := (Labels.label (tabL.getD i "")).toBitVec
def tabR : List (BitVec 64 × Nat) := (List.range 16).map fun i => (tabA i, (tabB.getD i []).length)
def allTabs : List (BitVec 64 × Nat) := (t0A, 32) :: tabR

/-- Word `k` of position `i`, `block[8 j + 8 i + k]`. -/
def posW (m : MachineData) (i k : Nat) : BitVec 64 := word m.dmem (slice m + BitVec.ofNat 64 (64 * i + 8 * k))

/-- The precondition: `8 j + 64 <= 12800` (the block's length, fixed by LTO); the positions, the output and the stack
from 1800 below RSP to the return address data memory, apart, not wrapping; the tables' bytes at their labels, apart
from those and each other, the transpose's pairs and the gathers 32-byte aligned; DF clear. -/
structure Pre (m : MachineData) : Prop where
  jB : 64 * jOf m + 512 ≤ 102400
  bMap : Mapped m.dmem (slice m) 512
  bNw : NoWrap (slice m) 512
  oMap : Mapped m.dmem (outA m) 2048
  oNw : NoWrap (outA m) 2048
  kLo : 1800 ≤ (rspOf m).toNat
  kMap : Mapped m.dmem (T m) 1808
  kNw : NoWrap (T m) 1808
  bo : Apart (slice m) 512 (outA m) 2048
  bk : Apart (slice m) 512 (T m) 1808
  ok : Apart (outA m) 2048 (T m) 1808
  tAt : BytesAt m.dmem t0A t0B
  tabAt : ∀ i < 16, BytesAt m.dmem (tabA i) (tabB.getD i [])
  tNw : ∀ e ∈ allTabs, NoWrap e.1 e.2
  tAp : allTabs.Pairwise fun e e' => Apart e.1 e.2 e'.1 e'.2
  tOut : ∀ e ∈ allTabs, Apart e.1 e.2 (slice m) 512 ∧ Apart e.1 e.2 (outA m) 2048 ∧ Apart e.1 e.2 (T m) 1808
  al0 : t0A.toNat % 32 = 0
  al15 : (tabA 14).toNat % 32 = 0
  al16 : (tabA 15).toNat % 32 = 0
  df : m.df = false

/-- What the function writes: the output and the stack below the return address. -/
def Wr (m : MachineData) (a : BitVec 64) : Prop := InRange (outA m) 2048 a ∨ InRange (T m) 1800 a

/-- The postcondition: `out[4 q + f]` lane `i` is `map_fields(&EMBEDDING, words[q])[f]` lane `i`, `words[q]` lane `i`
being position `i`'s word `q`; nothing written but the output and the stack below the return address; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ q < 8, ∀ f < 4, ∀ i < 8, word m'.dmem (outA m + BitVec.ofNat 64 (64 * (4 * q + f) + 8 * i)) =
    mapField (posW m i q) f) ∧ SameOutside m.dmem m'.dmem (Wr m) ∧ Saved m m'

/-- The return. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The words the function keeps: its pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, m.regs.get64 .rbx), (8, m.regs.get64 .r12), (16, m.regs.get64 .r14), (24, m.regs.get64 .r15),
    (32, m.regs.get64 .rbp), (40, word m.dmem (rspOf m))]

end

/-! ## Places -/

/-- The places, as numbers. -/
theorem geo [XHostV] {m : MachineData} (hpre : Pre m) :
    (SA m).toNat = (rspOf m).toNat - 40 ∧ (T m).toNat = (rspOf m).toNat - 1800 ∧
      (G m).toNat = 32 * (((rspOf m).toNat - 40) / 32) - 1664 ∧
      (Fb m).toNat = 32 * (((rspOf m).toNat - 40) / 32) - 1728 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hl := hpre.kLo
  have hk := hpre.kNw
  unfold NoWrap at hk
  have hsa : (SA m).toNat = (rspOf m).toNat - 40 := toNat_below (by omega)
  have ht : (T m).toNat = (rspOf m).toNat - 1800 := toNat_below hl
  have ha := X86.and_m32 (SA m)
  rw [hsa] at ha
  have hg : (G m).toNat = 32 * (((rspOf m).toNat - 40) / 32) - 1664 := by
    unfold G
    rw [toNat_below (by rw [ha]; omega), ha]
  refine ⟨hsa, ht, hg, ?_, by rw [ht] at hk; omega⟩
  unfold Fb
  rw [toNat_below (by rw [hg]; omega), hg]
  omega

/-- A byte at `b + o` as a number, `b + o` below `2 ^ 64`. -/
theorem nat_add {b : BitVec 64} {o : Nat} (h : b.toNat + o < 2 ^ 64) : (b + BitVec.ofNat 64 o).toNat = b.toNat + o :=
  toNat_add_ofNat _ _ h

section
variable [XHostV]

theorem wr_T {m : MachineData} (hpre : Pre m) {a : BitVec 64} (h1 : (T m).toNat ≤ a.toNat)
    (h2 : a.toNat < (T m).toNat + 1800) : Wr m a := by
  have hk := hpre.kNw
  unfold NoWrap at hk
  exact .inr ((inRange_iff (by omega)).mpr ⟨h1, h2⟩)

theorem wr_O {m : MachineData} (hpre : Pre m) {a : BitVec 64} (h1 : (outA m).toNat ≤ a.toNat)
    (h2 : a.toNat < (outA m).toNat + 2048) : Wr m a := .inl ((inRange_iff hpre.oNw).mpr ⟨h1, h2⟩)

/-- A part of the stack: mapped (through `Kept`), not wrapping. -/
theorem stk {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat}
    (h1 : (T m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (T m).toNat + 1808) : Mapped d b n ∧ NoWrap b n := by
  have hk' := hpre.kNw
  unfold NoWrap at hk'
  exact ⟨(X86.mapped_sub hpre.kMap hpre.kNw h1 h2).of_kept hk, by unfold NoWrap; omega⟩

/-- Bytes outside what the function writes are the caller's. -/
theorem not_wr {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hb : NoWrap a n)
    (ho : Apart a n (outA m) 2048) (ht : Apart a n (T m) 1808) {i : Nat} (hi : i < n) :
    ¬Wr m (a + BitVec.ofNat 64 i) := by
  have hk := hpre.kNw
  have ho' := hpre.oNw
  unfold NoWrap at hk ho' hb
  unfold Apart at ho ht
  rintro (h | h)
  · rw [inRange_iff (by omega), nat_add (by omega)] at h
    omega
  · rw [inRange_iff (by omega), nat_add (by omega)] at h
    omega

/-- The tables are the caller's bytes throughout. -/
theorem tabs_kept {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Wr m)) :
    BytesAt d t0A t0B ∧ ∀ i < 16, BytesAt d (tabA i) (tabB.getD i []) := by
  have h0 : (t0A, 32) ∈ allTabs := List.mem_cons_self
  refine ⟨hpre.tAt.of_sameOutside hf fun i hi => not_wr hpre (hpre.tNw _ h0) (hpre.tOut _ h0).2.1 (hpre.tOut _ h0).2.2
    (by simpa [t0B, bytesOfNat] using hi), fun j hj => ?_⟩
  have hm : (tabA j, (tabB.getD j []).length) ∈ allTabs :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  exact (hpre.tabAt j hj).of_sameOutside hf fun i hi =>
    not_wr hpre (hpre.tNw _ hm) (hpre.tOut _ hm).2.1 (hpre.tOut _ hm).2.2 hi

end

/-! ## Lists of facts -/

theorem allOf_iff {α : Type} {P : α → Prop} : ∀ l : List α, AllOf P l ↔ ∀ x ∈ l, P x
  | [] => by simp [AllOf]
  | a :: l => by simp [AllOf, allOf_iff l]

theorem regionsOk_of : ∀ (ss : List Nat) (es : List (BitVec 64 × Nat)), ss = es.map Prod.snd → RegionsOk ss es
  | [], [], _ => trivial
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | s :: ss, e :: es, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨h.1, regionsOk_of ss es h.2⟩

section
variable [Labels] {env : Env} {S : SState} {m : MachineData}

/-- **Tables' entries**, several at once. -/
theorem Match.withKnownTables (hm : Match env S m) : ∀ (L : List (Nat × List UInt8 × List Write)),
    (∀ p ∈ L, BytesAt env.mem0 (env.base p.1) p.2.1 ∧ knownOk p.1 p.2.1 p.2.2 = true) →
    Match env (S.withKnownList (L.flatMap fun p => p.2.2)) m
  | [], _ => by
    have e : S.withKnownList [] = S := by cases S; rfl
    simpa using e ▸ hm
  | p :: L, h => by
    have h1 := (Match.withKnownTables hm L fun q hq => h q (List.mem_cons_of_mem _ hq)).withKnownTable
      (h p List.mem_cons_self).1 (h p List.mem_cons_self).2
    have e : (S.withKnownList (L.flatMap fun p => p.2.2)).withKnownList p.2.2 =
        S.withKnownList ((p :: L).flatMap fun p => p.2.2) := by
      simp [SState.withKnownList, List.append_assoc]
    exact e ▸ h1

/-- **Vector registers' values**, several at once. -/
theorem Match.withVRegs : ∀ (L : List (RegMm × VSym)) {S : SState}, Match env S m →
    (∀ p ∈ L, m.zmms.get512 p.1 = p.2.eval env) → Match env (L.foldl (fun S p => S.setVReg p.1 (some p.2)) S) m
  | [], _, hm, _ => hm
  | p :: L, _, hm, h => Match.withVRegs L (hm.withVReg p.1 (h p List.mem_cons_self))
      fun q hq => h q (List.mem_cons_of_mem _ hq)

end

/-- The kept vector registers' values do not depend on the environment. -/
theorem vT_lit [Labels] : ∀ p ∈ vT, ∀ E E' : Env, p.2.eval E = p.2.eval E' := by
  intro p hp E E'
  simp only [vT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## Words from bits -/

/-- A mapped word's bit: its byte's. -/
theorem word_bit {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) {p : Nat} (hp : p < 64) :
    (word d a).getLsbD p = (VecBytes.memByte d (a + BitVec.ofNat 64 (p / 8))).getLsbD (p % 8) := by
  rw [word_eq h, BitVec.getLsbD_ofNat, testBit_ofBytes, getLsbD_memByte, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_range (by omega)]
  simp [hp]

/-- Byte `b` of a mapped word, as a number. -/
theorem memByte_word {d : DataMem} {a v : BitVec 64} (hm : Mapped d a 8) (h : word d a = v) {b : Nat} (hb : b < 8) :
    (VecBytes.memByte d (a + BitVec.ofNat 64 b)).toNat = v.toNat / 2 ^ (8 * b) % 256 := by
  unfold VecBytes.memByte
  rw [byteOf_word hm h hb, UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.pow_mul]

/-- A lookup's value: the table entry at the nibble. -/
theorem lut_eval [Labels] (E : Env) {o n : Nat} (ho : o < 3) (hn : n < 4) (r a p : Nat) {t : Nat} (ht : t < 8) :
    (Atom.lut (nibT o n) r a p t).eval E = (nibbles rmfeEmbed o n
      ((VecBytes.memByte E.mem0 (E.base r + BitVec.ofNat 64 a)).toNat / 2 ^ p % 16)).testBit t := by
  simp only [Atom.eval, Nat.shiftRight_eq_div_pow]
  rw [nibL_eq o ho n hn _ (Nat.mod_lt _ (by decide)), BitVec.getLsbD_ofNat]
  simp [ht]

/-- **The model's bit**: `mNF`'s value is the image's bit, from the field's bytes at the walk's start. -/
theorem mNF_eval [Labels] (E : Env) {c x t : Nat} (ht : t < 8) :
    (mNF c x t).eval E = (if x % 8 < 4 then imgByte (x % 8)
      (VecBytes.memByte E.mem0 (E.base 0 + BitVec.ofNat 64 (1184 + 64 * c + 8 * (x % 64 / 8) + 2 * (x / 64)))).toNat
      (VecBytes.memByte E.mem0 (E.base 0 + BitVec.ofNat 64 (1184 + 64 * c + 8 * (x % 64 / 8) + 2 * (x / 64) + 1))).toNat
      else 0).testBit t := by
  unfold mNF
  by_cases h3 : x % 8 < 3
  · simp only [h3, ↓reduceIte, show x % 8 < 4 by omega, NF.eval, xorAll, Bool.false_xor, Bool.xor_false]
    rw [lut_eval E h3 (by decide) _ _ _ ht, lut_eval E h3 (by decide) _ _ _ ht, lut_eval E h3 (by decide) _ _ _ ht,
      lut_eval E h3 (by decide) _ _ _ ht]
    simp only [imgByte, Nat.testBit_xor, Nat.pow_zero, Nat.div_one, show 2 ^ 4 = 16 from rfl]
    generalize Nat.testBit _ t = A
    generalize Nat.testBit _ t = B
    generalize Nat.testBit _ t = C
    generalize Nat.testBit _ t = D
    cases A <;> cases B <;> cases C <;> cases D <;> rfl
  · simp only [h3, ↓reduceIte, NF.eval_zero]
    by_cases h4 : x % 8 < 4
    · simp [show x % 8 = 3 by omega, imgByte3]
    · simp [h4]

end

end X86.Pilot.EmbedRun
