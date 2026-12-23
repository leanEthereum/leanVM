module

public import ProverAsm.Keccak.X64.HashMany.Head
public meta import ProverAsm.Keccak.X64.HashMany.Head
public import ProverAsm.Keccak.X64.HashMany.Bridge
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# The whole blocks of a group of `hash_many_from_state_uninit`

The loop over a group's whole blocks (`.LBB203_21`): the inner loop (`.LBB203_22`, 17 words, the
walk unrolls it) XORs block `b` of the four inputs into the states' array (`1472(%rsp)`, lane `i`
of state `j` at `1472 + 32 i + 8 j`), the 4-way Keccak-f (`.LBB203_32`, `full_edge`) permutes it,
and the code stores the lanes back.

- `blockC`: the loop's head, block `b` (ghost 50) of the inputs (regions 10 to 13, 136 bytes each,
  bases ghosts 60 to 63), the states' lanes (ghosts 200 to 299);
- `fullC`: the 4-way Keccak-f's head;
- `backC`: after the 4-way Keccak-f.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The regions of a group's block: the frame's, then block `b` of each input. -/
def blockRs : List (Nat × Nat) := frameC.rs ++ [(60, 136), (61, 136), (62, 136), (63, 136)]

/-- The states' lanes: lane `i` of state `j` at `1472 + 32 i + 8 j`, ghost `200 + 4 i + j`. -/
def stWords : List Write :=
  (List.range 100).map fun q => ⟨9, 1472 + 8 * q, 8, .var (200 + q)⟩

/-- The group's words the code stores at its head: the group, R11, R14 and the group's offset in
the inputs, `4 len G`. -/
def groupWords : List Write :=
  [⟨9, 1168, 8, .var 30⟩, ⟨9, 704, 8, .var 31⟩, ⟨9, 1176, 8, .var 32⟩,
    ⟨9, 664, 8, .bin .shl .W64 (.bin .mul .W64 (.var 30) (.var 3)) (.lit 2)⟩]

/-- **The whole-block loop's head** (`.LBB203_21`), block `b`. -/
def blockC : Cut2 where
  i := 378
  rs := blockRs
  regs := [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rax, .ptr 13 0), (.rbx, .bin .mul .W64 (.var 3) (.lit 4)),
    (.rcx, .var 57), (.rdx, .var 50), (.rsi, .var 51), (.r9, .ptr 11 0), (.r10, .var 53),
    (.r11, .var 54), (.r12, .ptr 12 0), (.r13, .var 52), (.r14, .var 55), (.r15, .var 56)]
  words := frameC.words ++ slotWords ++ splatWords ++ groupWords ++
    [⟨9, 760, 8, .ptr 10 0⟩, ⟨9, 1248, 8, .var 58⟩] ++ stWords
  bounds := frameC.bounds
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := frameC.ro ++ [10, 11, 12, 13]

/-- The loop's words the code spills at the loop's head: the next block, the bytes left. -/
def spillWords : List Write :=
  [⟨9, 1192, 8, .bin .add .W64 (.var 50) (.lit 1)⟩, ⟨9, 1200, 8, .var 57⟩, ⟨9, 1208, 8, .var 56⟩,
    ⟨9, 1216, 8, .var 55⟩, ⟨9, 1224, 8, .var 54⟩]

/-- The words of the loop outside the states' lanes. -/
def loopWords : List Write :=
  frameC.words ++ slotWords ++ splatWords ++ groupWords ++
    [⟨9, 760, 8, .ptr 10 0⟩, ⟨9, 1248, 8, .var 58⟩] ++ spillWords

/-- The registers of the 4-way Keccak-f's head and end, its counter RDI `r`, the round constants'
address RCX `rc`. -/
def fullRegs (r : Nat) (rc : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rdi, .lit r), (.rcx, rc), (.rax, .ptr 13 0),
    (.rbx, .bin .mul .W64 (.var 3) (.lit 4)), (.rsi, .var 51), (.r9, .ptr 11 0), (.r10, .var 53),
    (.r12, .ptr 12 0), (.r13, .var 52)]

/-- **The 4-way Keccak-f's head** (`.LBB203_32`). -/
def fullC : Cut2 where
  i := 490
  rs := blockRs
  regs := fullRegs 8 (.label rcLabel)
  words := loopWords
  bounds := frameC.bounds
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := blockC.ro

/-- **After the 4-way Keccak-f**, the lanes in the registers of `Full.inLoc` atoms. -/
def backC : Cut2 where
  i := 929
  rs := blockRs
  regs := fullRegs 200 (.ptr 2 0)
  vregs := [.mm13, .mm14, .mm10, .mm6, .mm12, .mm7, .mm15, .mm8].map fun r => (r, mkLanes 8 (.vreg r))
  words := loopWords
  bounds := frameC.bounds
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := blockC.ro

/-- **The tail's head** (`.LBB203_34`): the frame's words, the group's, the states' lanes. -/
def tailC : Cut2 where
  i := 232
  rs := frameC.rs
  regs := [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rbx, .bin .mul .W64 (.var 3) (.lit 4))]
  words := frameC.words ++ slotWords ++ splatWords ++ groupWords ++ stWords
  bounds := frameC.bounds
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := frameC.ro

/-- The lanes at the tail's head from a group's head: the state's, splatted. -/
def σgt : List (Nat × Sym) := (List.range 100).map fun q => (200 + q, .var (100 + q / 4))

end

/-- The first block's ghosts, from a group's head. -/
@[expose] public def σgb : List (Nat × Sym) :=
  [(50, .lit 0), (51, .var 3), (52, .bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2))),
    (53, .bin .add .W64 (.var 3) (.var 3)), (54, .bin .mul .W64 (.var 3) (.lit 4)),
    (55, .bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2))),
    (56, .bin .add .W64 (.var 3) (.var 3)), (57, .var 3), (58, .lit 0),
    (60, .var 34), (61, .var 35), (62, .var 36), (63, .var 37)] ++
  (List.range 100).map fun q => (200 + q, .var (100 + q / 4))

set_option maxHeartbeats 0 in
sym_walk wGroup := run code (jumpTable code) [232, 378] groupC.i groupC.S

theorem group_block_ok : edgeOk2 σgb groupC blockC 10 wGroup.S2 [(9, 0, 3136)] = true :=
  edgeOk2_of_edgeOkF (k0 := 50) (by decide +kernel)

theorem group_block_writes : writesWithin wGroup.S2 [(9, 0, 3136)] = true := by decide +kernel

public theorem group_tail_ok : edgeOk2 σgt groupC tailC 10 wGroup.S3 [(9, 0, 3136)] = true :=
  edgeOk2_of_edgeOkF (k0 := 200) (by decide +kernel)

public theorem group_tail_writes : writesWithin wGroup.S3 [(9, 0, 3136)] = true := by decide +kernel

theorem sv_gb_low : ∀ j < 50, sv σgb j = .var j := by decide +kernel

theorem sv_gb_state : ∀ i < 25, sv σgb (100 + i) = .var (100 + i) := by decide +kernel

theorem sv_gb_lane : ∀ q < 100, sv σgb (200 + q) = .var (100 + q / 4) := by decide +kernel

/-! ## The facts of the loop -/

@[expose] public section

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem groupsOut_length (m0 : MachineData) (G : Nat) : (groupsOut m0 G).length = 128 * G := by
  simp [groupsOut, ProverAsm.Model.Keccak.Sponge.hashGroup, ProverAsm.Model.Keccak.Sponge.digests,
    LeanVM.Protocol.KeccakHash.wordBytes]
  rw [show (List.map (fun _ => 32) (List.finRange 4)).sum = 128 from rfl]
  induction G with
  | zero => rfl
  | succ G ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp; omega

/-- Lane `i` of a state as a word (`0` past the state). -/
def laneAt (s : LeanVM.Semantics.KeccakState) (i : Nat) : BitVec 64 := (s[i]?.getD 0).toBitVec

/-- The state at RCX, its lanes as the machine reads them. -/
def stW (m0 : MachineData) : LeanVM.Semantics.KeccakState :=
  Vector.ofFn fun i : Fin 25 => UInt64.ofBitVec (ldOff m0.dmem (reg m0 .rcx) (8 * i.val) 8)

/-- Input `j` of group `G`. -/
def inputJ (m0 : MachineData) (G j : Nat) : List UInt8 :=
  ProverAsm.Model.Keccak.Sponge.input (dataB m0) (lenN m0) (4 * G + j)

/-- Block `b` of group `G`: its index, the loop's counters and the inputs' blocks. -/
def BlockAt (m0 : MachineData) (g : Nat → BitVec 64) (G b : Nat) : Prop :=
  let L := lenN m0
  g 50 = BitVec.ofNat 64 b ∧ g 51 = BitVec.ofNat 64 (L + 136 * b) ∧
    g 52 = BitVec.ofNat 64 (3 * L + 136 * b) ∧ g 53 = BitVec.ofNat 64 (2 * L + 136 * b) ∧
    g 54 = BitVec.ofNat 64 (4 * L - 136 * b) ∧ g 55 = BitVec.ofNat 64 (3 * L - 136 * b) ∧
    g 56 = BitVec.ofNat 64 (2 * L - 136 * b) ∧ g 57 = BitVec.ofNat 64 (L - 136 * b) ∧
    g 58 = BitVec.ofNat 64 (136 * b) ∧
    ∀ i < 4, g (60 + i) = reg m0 .rdi + BitVec.ofNat 64 (4 * L * G + i * L + 136 * b)

/-- **At the whole-block loop's head**: group `G`'s facts, block `b` of it, the states' lanes the
first `b` blocks absorbed. -/
def BlockP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧
    (∀ i < 25, g (100 + i) = ldOff m0.dmem (reg m0 .rcx) (8 * i) 8) ∧
    ∃ G b, G < outLenN m0 / 128 ∧ GroupAt m0 g G ∧ BytesAt d.dmem (reg m0 .r8) (groupsOut m0 G) ∧
      136 * (b + 1) ≤ lenN m0 ∧ BlockAt m0 g G b ∧
      ∀ i < 25, ∀ j < 4, g (200 + 4 * i + j) = laneAt (ProverAsm.Model.Keccak.Sponge.absorbBlocks
        ProverAsm.Model.Keccak.Sponge.keccakF (inputJ m0 G j) b (stW m0)) i

/-- **At the tail's head**: group `G`'s facts, the states' lanes every whole block absorbed. -/
def TailP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧
    (∀ i < 25, g (100 + i) = ldOff m0.dmem (reg m0 .rcx) (8 * i) 8) ∧
    ∃ G, G < outLenN m0 / 128 ∧ GroupAt m0 g G ∧ BytesAt d.dmem (reg m0 .r8) (groupsOut m0 G) ∧
      ∀ i < 25, ∀ j < 4, g (200 + 4 * i + j) = laneAt (ProverAsm.Model.Keccak.Sponge.absorbBlocks
        ProverAsm.Model.Keccak.Sponge.keccakF (inputJ m0 G j) (lenN m0 / 136) (stW m0)) i

end

/-! ## Memory the loop keeps -/

theorem bytes_kept {d d' : DataMem} {R : BitVec 64 → Prop} (h : SameOutside d d' R) {a : BitVec 64}
    {bs : List UInt8} (hb : BytesAt d a bs) (hR : ∀ i < bs.length, ¬R (a + BitVec.ofNat 64 i)) :
    BytesAt d' a bs :=
  fun i hi => (h _ (hR i hi)).trans (hb i hi)

section
variable [Kraken.Labels] {S : Nat} {m0 : MachineData}

/-- The aligned frame is apart from `out`. -/
theorem frame_not_out (hpre : HashManyPre S m0) {E : Env}
    (h9 : E.regions[9]? = some (alignedBase m0, 3136)) {i : Nat} (hi : i < outLenN m0) :
    ¬InLim E [(9, 0, 3136)] (reg m0 .r8 + BitVec.ofNat 64 i) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  simp only [List.mem_singleton] at hq
  subst hq
  rw [h9] at hb
  cases hb
  obtain ⟨-, hst, -, -, -, -, -, -, ⟨-, hnw, hap⟩, -⟩ := hpre
  obtain ⟨hnR, -, -⟩ := hst
  obtain ⟨hb1, hb2, -⟩ := aligned_bounds (m0 := m0) (hashManyStack_eq S) hnR
  unfold NoWrap at hnw
  unfold Apart stackOf at hap
  have hRn : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by bv_omega
  have : (reg m0 .r8 + BitVec.ofNat 64 i).toNat = (reg m0 .r8).toNat + i := by
    unfold outLenN at hi; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp only at h1 h2
  unfold outLenN at hi
  omega

end

/-! ## From a group's head to its first block -/

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- The facts of `HashManyPre` the loop's arithmetic uses: `dataLen = n * len`, the groups' bound. -/
theorem pre_arith (hpre : HashManyPre S m0) {G : Nat} (hG : G < outLenN m0 / 128) :
    4 * lenN m0 * G + 4 * lenN m0 ≤ (reg m0 .rsi).toNat := by
  obtain ⟨-, -, -, h32, -, hdl, -⟩ := hpre
  have h4 : 4 * (G + 1) ≤ (reg m0 .r9).toNat / 32 := by unfold outLenN at hG; omega
  have := Nat.mul_le_mul_left (lenN m0) h4
  have e1 : 4 * lenN m0 * G + 4 * lenN m0 = lenN m0 * (4 * (G + 1)) := by
    simp only [Nat.mul_add, Nat.mul_one]; rw [Nat.mul_comm 4 (lenN m0)]; ac_rfl
  have e2 : (reg m0 .rsi).toNat = lenN m0 * ((reg m0 .r9).toNat / 32) := by
    rw [hdl, Nat.mul_comm]; rfl
  omega

/-- A block of an input: data memory, not wrapping, apart from the stack. -/
theorem block_buf (hpre : HashManyPre S m0) {G : Nat} (hG : G < outLenN m0 / 128) {o : Nat}
    (ho : o + 136 ≤ 4 * lenN m0 * G + 4 * lenN m0) :
    BufAt m0 (hashManyStack S) (reg m0 .rdi + BitVec.ofNat 64 o) 136 := by
  have ha := pre_arith hpre hG
  obtain ⟨-, -, -, -, -, -, ⟨hmap, hnw, hap⟩, -⟩ := hpre
  unfold NoWrap at hnw
  have hto : (reg m0 .rdi + BitVec.ofNat 64 o).toNat = (reg m0 .rdi).toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, by unfold Apart at hap ⊢; omega⟩
  have := hmap (o + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- **A cut of a block's four slices** (`blockRs`, read-only regions 10 to 13): its regions within
`hash_many`'s accesses. -/
theorem block_in {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 Out H c P g st) (hrs : c.rs = blockRs) (hlab : c.labels = frameC.labels)
    (hro : c.ro = blockC.ro) (h40 : g 40 = alignedBase m0) {G b : Nat} (hG : G < outLenN m0 / 128)
    (hBA : BlockAt m0 g G b) (hb : 136 * (b + 1) ≤ lenN m0) :
    c.In (hashManyRd S m0) (hashManyWr S m0) g := by
  have ha := pre_arith hpre hG
  obtain ⟨-, -, -, -, -, -, -, -, -, h60⟩ := hBA
  refine in_data hpre hA (X := [(60, 136), (61, 136), (62, 136), (63, 136)]) hrs hlab
    (by rw [hro]; decide) h40 fun j p hp => ?_
  match j, hp with
  | 0, hp => cases hp; exact ⟨by rw [hro]; decide, _, h60 0 (by decide), by omega⟩
  | 1, hp => cases hp; exact ⟨by rw [hro]; decide, _, h60 1 (by decide), by omega⟩
  | 2, hp => cases hp; exact ⟨by rw [hro]; decide, _, h60 2 (by decide), by omega⟩
  | 3, hp => cases hp; exact ⟨by rw [hro]; decide, _, h60 3 (by decide), by omega⟩
  | _ + 4, hp => simp at hp

/-! ## The first block's counters, as the head computes them -/

omit [Host] in
theorem first_cnt1 (L : Nat) : BitVec.ofNat 64 L + BitVec.ofNat 64 L * BitVec.ofNat 64 2 = BitVec.ofNat 64 (3 * L + 136 * 0) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
omit [Host] in
theorem first_cnt2 (L : Nat) : BitVec.ofNat 64 L + BitVec.ofNat 64 L = BitVec.ofNat 64 (2 * L + 136 * 0) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
omit [Host] in
theorem first_cnt3 (L : Nat) : BitVec.ofNat 64 L * BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * L - 136 * 0) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
omit [Host] in
theorem first_cnt4 (L : Nat) : BitVec.ofNat 64 L + BitVec.ofNat 64 L * BitVec.ofNat 64 2 = BitVec.ofNat 64 (3 * L - 136 * 0) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
omit [Host] in
theorem first_cnt5 (L : Nat) : BitVec.ofNat 64 L + BitVec.ofNat 64 L = BitVec.ofNat 64 (2 * L - 136 * 0) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

omit [Host] in
/-- Bytes inside a window are apart from what is apart from the window. -/
theorem apart_sub {a w b : BitVec 64} {n W m : Nat} (h : Apart a n w W) (h1 : w.toNat ≤ b.toNat)
    (h2 : b.toNat + m ≤ w.toNat + W) : Apart a n b m := by
  unfold Apart at *; omega

/-- **From a group's head to its first block**, `len ≥ 136`. -/
theorem group_block (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) groupC (GroupP m0) g st)
    (hm : Match (groupC.envAt k g st.data) wGroup.S2 st'.data)
    (hpc : st'.pc = Host.addrOf (k + blockC.i)) (hlen : 136 ≤ lenN m0) :
    At2 k m0 48 (Out S m0) (outH m0) blockC (BlockP m0) (gOf σgb (groupC.envAt k g st.data)) st' := by
  obtain ⟨hdf, h40, hst, G, hG, hGA, hout⟩ := hA.p
  have hv : ∀ r : Reg64, g r.idx = m0.regs.get64 r := hA.fixed.regs
  have h17 : g 17 + BitVec.ofNat 64 48 = rspOf m0 := hA.fixed.base
  have hlow : ∀ j < 50, gOf σgb (groupC.envAt k g st.data) j = g j := fun j hj => by
    simp only [gOf, sv_gb_low j hj]; rfl
  have hreg9 : (groupC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    show (groupC.regions g)[9]? = _
    rw [Cut.regions_get, show groupC.rs = rsE ++ [(40, 3136)] from frameC_rs]
    simp [rsE, h40]
  have hso := hm.sameOutside_within hA.wf group_block_writes
  have ha := pre_arith hpre hG
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hpre' := hpre
  obtain ⟨-, ⟨hnR, hR8, -⟩, -, h32, h63, hdl, ⟨-, hdnw, hdap⟩, -⟩ := hpre'
  obtain ⟨hb1, hb2, -⟩ := aligned_bounds (m0 := m0) (hashManyStack_eq S) hnR
  have hn := hashManyStack_eq S
  have hK : 280 ≤ max keccakFStack S := Nat.le_max_left _ _
  have h3 : g 3 = reg m0 .rdx := hv .rdx
  have hL : g 3 = BitVec.ofNat 64 (lenN m0) := by rw [h3]; unfold lenN; simp
  have hL4 : 4 * lenN m0 < 2 ^ 64 := by
    have := (reg m0 .rsi).isLt; unfold NoWrap at hdnw; omega
  obtain ⟨h30, h33, h34, h35, h36, h37, h38, h39, h41, h31, h32'⟩ := hGA
  -- The inputs' first blocks.
  have hp : ∀ i < 4, g (34 + i) = reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + i * lenN m0) := by
    intro i hi
    have e : ∀ x y : Nat, reg m0 .rdi + BitVec.ofNat 64 x + BitVec.ofNat 64 y =
        reg m0 .rdi + BitVec.ofNat 64 (x + y) := fun x y => by rw [BitVec.add_assoc, BitVec.ofNat_add]
    match i, hi with
    | 0, _ => simpa using h34
    | 1, _ => rw [h35, e]; simp
    | 2, _ => rw [h36, e]
    | 3, _ => rw [h37, e]
  have hbase : ∀ i < 4, gOf σgb (groupC.envAt k g st.data) (60 + i) = g (34 + i) := by
    intro i hi
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  have hbuf : ∀ i < 4, BufAt m0 (hashManyStack S)
      (gOf σgb (groupC.envAt k g st.data) (60 + i)) 136 := by
    intro i hi
    rw [hbase i hi, hp i hi]
    exact block_buf hpre hG (by
      have : i * lenN m0 ≤ 3 * lenN m0 := Nat.mul_le_mul_right _ (by omega)
      omega)
  -- The frame's two writable regions, in the stack.
  have hwin : ∀ r2 b2 n2, r2 ∉ blockC.ro →
      (blockC.regions (gOf σgb (groupC.envAt k g st.data)))[r2]? = some (b2, n2) →
      (stackOf m0 (hashManyStack S)).toNat ≤ b2.toNat ∧
        b2.toNat + n2 ≤ (stackOf m0 (hashManyStack S)).toNat + (hashManyStack S + 8) := by
    intro r2 b2 n2 hro h2
    obtain ⟨q, hq, rfl, rfl⟩ := region_of h2
    have hs : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
        (rspOf m0).toNat - hashManyStack S := by bv_omega
    unfold stackOf
    match r2, hq with
    | 0, hq =>
      simp only [blockC, blockRs, frameC_rs, rsE] at hq
      cases hq
      rw [hlow 17 (by decide)]
      have : (g 17).toNat = (rspOf m0).toNat - 48 := by bv_omega
      omega
    | 9, hq =>
      simp only [blockC, blockRs, frameC_rs, rsE] at hq
      cases hq
      rw [hlow 40 (by decide), h40]
      omega
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 13, _ =>
      exact absurd (by decide) hro
    | r + 14, hq => simp [blockC, blockRs, frameC_rs, rsE] at hq
  refine hA.next (B := blockC) hm hpc group_block_ok ?_ (fun q hq => by cases hq) ?_ ?_ ?_
  · intro r hr b n hb
    obtain ⟨q, hq, rfl, rfl⟩ := region_of hb
    have key : ∀ i < 4, q = (60 + i, 136) →
        Mapped st'.data.dmem (gOf σgb (groupC.envAt k g st.data) q.1) q.2 ∧
        NoWrap (gOf σgb (groupC.envAt k g st.data) q.1) q.2 ∧
        (∀ r2 b2 n2, r2 ≠ r → (blockC.regions (gOf σgb (groupC.envAt k g st.data)))[r2]? =
          some (b2, n2) → (r ∉ blockC.ro ∨ r2 ∉ blockC.ro) →
          Apart (gOf σgb (groupC.envAt k g st.data) q.1) q.2 b2 n2) ∧
        (r ∉ blockC.born → ∀ i < q.2, ¬Out S m0 (gOf σgb (groupC.envAt k g st.data) q.1 +
          BitVec.ofNat 64 i)) ∧
        (r ∈ blockC.born → ∀ i < q.2, Out S m0 (gOf σgb (groupC.envAt k g st.data) q.1 +
          BitVec.ofNat 64 i) ∨ m0.dmem.get? (gOf σgb (groupC.envAt k g st.data) q.1 +
          BitVec.ofNat 64 i) = none) := by
      intro i hi hqi
      subst hqi
      obtain ⟨hmap, hnw, hap⟩ := hbuf i hi
      have hro : r ∈ blockC.ro := by
        match r, hq with
        | 10, _ | 11, _ | 12, _ | 13, _ => decide
        | 0, hq | 1, hq | 2, hq | 3, hq | 4, hq | 5, hq | 6, hq | 7, hq | 8, hq | 9, hq => omega
        | r + 14, hq => simp [blockC, blockRs, frameC_rs, rsE] at hq
      refine ⟨fun t ht => hk _ (hmap t ht), hnw, fun r2 b2 n2 _ h2 hor => ?_, fun _ t ht hO => ?_,
        fun hb => by simp [blockC] at hb⟩
      · have hr2 : r2 ∉ blockC.ro := hor.resolve_left fun h => h hro
        obtain ⟨w1, w2⟩ := hwin r2 b2 n2 hr2 h2
        exact apart_sub hap w1 w2
      · rw [out_iff hnR] at hO
        unfold NoWrap Apart stackOf at *
        have : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
            (rspOf m0).toNat - hashManyStack S := by bv_omega
        bv_omega
    match r, hq with
    | 10, hq => exact key 0 (by decide) (by simpa [blockC, blockRs, frameC_rs, rsE] using hq.symm)
    | 11, hq => exact key 1 (by decide) (by simpa [blockC, blockRs, frameC_rs, rsE] using hq.symm)
    | 12, hq => exact key 2 (by decide) (by simpa [blockC, blockRs, frameC_rs, rsE] using hq.symm)
    | 13, hq => exact key 3 (by decide) (by simpa [blockC, blockRs, frameC_rs, rsE] using hq.symm)
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => omega
    | r + 14, hq => simp [blockC, blockRs, frameC_rs, rsE] at hq
  · intro q hq
    have hb : ∀ r < 10, (blockC.envAt k (gOf σgb (groupC.envAt k g st.data)) st'.data).base r =
        (groupC.envAt k g st.data).base r := by
      intro r hr
      show ((blockC.regions _)[r]?.map (·.1)).getD 0 = ((groupC.regions g)[r]?.map (·.1)).getD 0
      rw [Cut.regions_get, Cut.regions_get, show groupC.rs = rsE ++ [(40, 3136)] from frameC_rs,
        show blockC.rs = (rsE ++ [(40, 3136)]) ++ [(60, 136), (61, 136), (62, 136), (63, 136)]
          from by rw [← frameC_rs]; rfl]
      rw [List.getElem?_append_left (by simp [rsE]; omega)]
      match r, hr with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
        simp only [rsE, List.cons_append, List.nil_append, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.map_some, Option.getD_some]
        exact hlow _ (by decide)
    simp only [blockC, frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    have key : ∀ r < 10, alignFact r 32 ∈ groupC.S.bounds →
        ((alignFact r 32).1.eval (blockC.envAt k (gOf σgb (groupC.envAt k g st.data)) st'.data)).toNat <
          (alignFact r 32).2 := by
      intro r hr hmem
      have h0 := hA.m.bounds _ _ hmem
      simp only [alignFact, Sym.eval] at h0 ⊢
      rw [hb r hr]
      exact h0
    rcases hq with rfl | rfl | rfl <;> exact key _ (by decide) (by simp [groupC, frameC, Cut2.S, init])
  · have hr : ∀ r ∈ [0, 9], (blockC.envAt k (gOf σgb (groupC.envAt k g st.data)) st'.data).regions[r]? =
        (groupC.envAt k g st.data).regions[r]? := by
      intro r hr
      show (blockC.regions _)[r]? = (groupC.regions g)[r]?
      rw [Cut.regions_get, Cut.regions_get, show groupC.rs = rsE ++ [(40, 3136)] from frameC_rs,
        show blockC.rs = (rsE ++ [(40, 3136)]) ++ [(60, 136), (61, 136), (62, 136), (63, 136)]
          from by rw [← frameC_rs]; rfl]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · simp [rsE, hlow 17 (by decide)]
      · simp [rsE, hlow 40 (by decide)]
    rintro a (⟨q, hq, b, sz, hb, h1, h2⟩ | h)
    · simp only [groupC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with (rfl | rfl) | rfl
      · exact .inl ⟨(0, 0, 48), by simp [blockC], b, sz, by rw [hr 0 (by simp)]; exact hb, h1, h2⟩
      · exact .inl ⟨(9, 0, 3136), by simp [blockC], b, sz, by rw [hr 9 (by simp)]; exact hb, h1, h2⟩
      · exact .inl ⟨(9, 0, 3136), by simp [blockC], b, sz, by rw [hr 9 (by simp)]; exact hb, h1, h2⟩
    · exact .inr h
  · have hGA' : GroupAt m0 (gOf σgb (groupC.envAt k g st.data)) G := by
      unfold GroupAt
      exact ⟨by rw [hlow 30 (by decide)]; exact h30, by rw [hlow 33 (by decide)]; exact h33,
        by rw [hlow 34 (by decide)]; exact h34, by rw [hlow 35 (by decide)]; exact h35,
        by rw [hlow 36 (by decide)]; exact h36, by rw [hlow 37 (by decide)]; exact h37,
        by rw [hlow 38 (by decide)]; exact h38, by rw [hlow 39 (by decide)]; exact h39,
        by rw [hlow 41 (by decide)]; exact h41, by rw [hlow 31 (by decide)]; exact h31,
        by rw [hlow 32 (by decide)]; exact h32'⟩
    have hBA : BlockAt m0 (gOf σgb (groupC.envAt k g st.data)) G 0 := by
      unfold BlockAt
      refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, fun i hi => ?_⟩
      · show g 3 = _; rw [hL]; simp
      · show BinOp.apply .add .W64 (g 3) (BinOp.apply .mul .W64 (g 3) (BitVec.ofNat 64 2)) = _
        simp only [BinOp.apply, low_W64, ext_W64, hL]; exact first_cnt1 _
      · show BinOp.apply .add .W64 (g 3) (g 3) = _
        simp only [BinOp.apply, low_W64, ext_W64, hL]; exact first_cnt2 _
      · show BinOp.apply .mul .W64 (g 3) (BitVec.ofNat 64 4) = _
        simp only [BinOp.apply, low_W64, ext_W64, hL]; exact first_cnt3 _
      · show BinOp.apply .add .W64 (g 3) (BinOp.apply .mul .W64 (g 3) (BitVec.ofNat 64 2)) = _
        simp only [BinOp.apply, low_W64, ext_W64, hL]; exact first_cnt4 _
      · show BinOp.apply .add .W64 (g 3) (g 3) = _
        simp only [BinOp.apply, low_W64, ext_W64, hL]; exact first_cnt5 _
      · show g 3 = _; rw [hL]; simp
      · rw [hbase i hi, hp i hi]; simp
    refine ⟨hm.df.trans hdf, by rw [hlow 40 (by decide)]; exact h40, fun i hi => ?_, G, 0, hG, hGA',
      bytes_kept hso hout fun i hi => frame_not_out hpre hreg9 (by
        rw [groupsOut_length] at hi; unfold outLenN at hG ⊢; omega), by omega, hBA,
      fun i hi j hj => ?_⟩
    · simp only [gOf, sv_gb_state i hi]
      exact hst i hi
    · rw [show 200 + 4 * i + j = 200 + (4 * i + j) by omega]
      simp only [gOf, sv_gb_lane (4 * i + j) (by omega), show (4 * i + j) / 4 = i by omega]
      show g (100 + i) = _
      rw [hst i hi]
      simp [laneAt, stW, ProverAsm.Model.Keccak.Sponge.absorbBlocks, hi]

end

end

end ProverAsm.Keccak.X64.HashMany
