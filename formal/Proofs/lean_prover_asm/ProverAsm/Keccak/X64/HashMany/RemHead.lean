module

public import ProverAsm.Keccak.X64.HashMany.RemExit
public meta import ProverAsm.Keccak.X64.HashMany.RemExit

/-!
# An input of the remainder: its head

From the remainder's head (`iC`, input `i`) the code checks the slices `out[32 i..][..32]` and
`data[i len..][..len]` (the panics, refuted), stores `i` and `32 i` in the frame (words `64` and
`32`), copies the state into the frame's lanes (`1472 + 8 q`), and enters the loop over the input's
whole blocks (`.LBB203_15`, `bC`) or, when `len < 136`, the tail (`.LBB203_16`, `tC`).

- `remSt`: the input's state after `b` whole blocks, the scalar sponge's;
- `bC`, `BP`: the whole-block loop's head, block `b` (R12 `136 b`, ghost 72) of input `i` as the
  read-only region 10 (base ghost 73), the lanes ghosts 100 to 124;
- `tC`, `TP`: the tail's head, every whole block absorbed;
- `fresh_input`: `n` bytes of the inputs as a new read-only region 10;
- `in_spec`: from `iC`, `bC` at block 0 or `tC`.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak ProverAsm.Model.Keccak.Sponge

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The state's lanes in the frame, lane `q` at `1472 + 8 q`, ghost `100 + q`. -/
def remLanes : List Write := (List.range 25).map fun q => ⟨9, 1472 + 8 * q, 8, .var (100 + q)⟩

/-- The input's words the head stores: `i`, `32 i`. -/
def inWords : List Write := [⟨9, 64, 8, .var 70⟩, ⟨9, 32, 8, .bin .shl .W64 (.var 70) (.lit 5)⟩]

/-- The registers of the input's loops: R13 the input plus 128, R14 `i len`. -/
def remRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rbx, blkS), (.r13, .var 71),
    (.r14, .bin .mul .W64 (.var 70) (.var 3)), (.r15, .ptr 9 1472)]

/-- **The whole-block loop's head** (`.LBB203_15`), block `b` at R13 + R12 less 128. -/
def bC : Cut2 where
  i := 1964
  rs := frameC.rs ++ [(73, 136)]
  regs := remRegs ++ [(.r12, .var 72)]
  words := iC.words ++ inWords ++ remLanes
  bounds := frameC.bounds
  aliases := [(mkAdd64 (.var 71) (.var 72), 10, 128)]
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := frameC.ro ++ [10]

/-- **The tail's head** (`.LBB203_16`). -/
def tC : Cut2 where
  i := 1880
  rs := frameC.rs
  regs := remRegs
  words := iC.words ++ inWords ++ remLanes
  bounds := frameC.bounds
  dirty := [(0, 0, 48), (9, 0, 3136)]
  labels := frameC.labels
  ro := frameC.ro

/-- The lanes from the state (region 1). -/
def σst : List (Nat × Sym) := (List.range 25).map fun q => (100 + q, .load 1 (8 * q) 8)

/-- The first block's ghosts. -/
def σb0 : List (Nat × Sym) := [(72, .lit 0), (73, .bin .sub .W64 (.var 71) (.lit 128))] ++ σst

/-- The input's state after its first `b` whole blocks. -/
def remSt (m0 : MachineData) (i b : Nat) : LeanVM.Semantics.KeccakState :=
  absorbBlocks keccakF (input (dataB m0) (lenN m0) i) b (stW m0)

section
variable [Kraken.Labels]

/-- **At the whole-block loop's head**: input `i`, block `b`, the lanes the first `b` blocks
absorbed. -/
def BP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧ ∃ i b, InAt m0 g i ∧
    BytesAt d.dmem (reg m0 .r8) (remOut m0 i) ∧ 136 * (b + 1) ≤ lenN m0 ∧
    g 72 = BitVec.ofNat 64 (136 * b) ∧ g 73 = reg m0 .rdi + BitVec.ofNat 64 (i * lenN m0 + 136 * b) ∧
    ∀ q < 25, g (100 + q) = laneAt (remSt m0 i b) q

/-- **At the tail's head**: input `i`, the lanes every whole block absorbed. -/
def TP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧ ∃ i, InAt m0 g i ∧
    BytesAt d.dmem (reg m0 .r8) (remOut m0 i) ∧
    ∀ q < 25, g (100 + q) = laneAt (remSt m0 i (lenN m0 / 136)) q

end

/-- `out`'s bytes before input `i`: `32 i`. -/
theorem remOut_length (m0 : MachineData) {i : Nat} (hi0 : outLenN m0 / 128 * 4 ≤ i) :
    (remOut m0 i).length = 32 * i := by
  simp only [remOut, List.length_append, groupsOut_length, List.length_flatMap, hashFromState,
    length_digestOf, List.map_const', List.length_range', List.sum_replicate, smul_eq_mul]
  omega

/-! ## The new region -/

section
variable [Host] {k S : Nat} {m0 : MachineData}

/-- `n` bytes of the inputs: data memory, not wrapping, apart from the stack. -/
theorem data_buf (hpre : HashManyPre S m0) {o n : Nat} (hn : 0 < n)
    (ho : o + n ≤ (reg m0 .rsi).toNat) :
    BufAt m0 (hashManyStack S) (reg m0 .rdi + BitVec.ofNat 64 o) n := by
  obtain ⟨-, -, -, -, -, -, ⟨hmap, hnw, hap⟩, -⟩ := hpre
  unfold NoWrap at hnw
  have hto : (reg m0 .rdi + BitVec.ofNat 64 o).toNat = (reg m0 .rdi).toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨fun i hi => ?_, by unfold NoWrap; rw [hto]; omega, by unfold Apart at hap ⊢; rw [hto]; omega⟩
  have := hmap (o + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- Input `i`'s bytes are bytes of the inputs. -/
theorem input_le (hpre : HashManyPre S m0) {i : Nat} (hi : i < outLenN m0 / 32) :
    i * lenN m0 + lenN m0 ≤ (reg m0 .rsi).toNat := by
  obtain ⟨-, -, -, -, -, hdl, -⟩ := hpre
  rw [hdl, show i * lenN m0 + lenN m0 = (i + 1) * lenN m0 by rw [Nat.succ_mul]]
  exact Nat.mul_le_mul_right _ (by unfold outLenN at hi; omega)

/-- **`n` bytes from offset `o` of the inputs** as the new read-only region 10 (base ghost 73) of a
cut over the frame's regions. -/
theorem fresh_input (hpre : HashManyPre S m0) {d : MachineData} (hk : Kept m0.dmem d.dmem)
    {B : Cut2} {n : Nat} (hn0 : 0 < n) (hrs : B.rs = frameC.rs ++ [(73, n)])
    (hro : B.ro = frameC.ro ++ [10]) (hborn : B.born = [])
    {g' : Nat → BitVec 64} (h17 : g' 17 + BitVec.ofNat 64 48 = rspOf m0)
    (h40 : g' 40 = alignedBase m0) {o : Nat} (ho : o + n ≤ (reg m0 .rsi).toNat)
    (hbase : g' 73 = reg m0 .rdi + BitVec.ofNat 64 o) :
    Fresh2 m0 d (Out S m0) B g' 10 := by
  have hpre' := hpre
  obtain ⟨-, ⟨hnR, -, -⟩, -⟩ := hpre'
  obtain ⟨hb1, hb2, -⟩ := aligned_bounds (m0 := m0) (hashManyStack_eq S) hnR
  have hn := hashManyStack_eq S
  have hK : 280 ≤ max ProverAsm.Statement.Keccak.keccakFStack S := Nat.le_max_left _ _
  have hrsE : B.rs = rsE ++ [(40, 3136), (73, n)] := by
    rw [hrs, frameC_rs]; simp
  have hroE : ∀ r, r ∈ B.ro ↔ r ∈ [1, 2, 3, 4, 5, 6, 7, 8, 10] := by
    intro r; rw [hro]; simp [frameC, roE]
  have hwin : ∀ r2 b2 n2, r2 ∉ B.ro → (B.regions g')[r2]? = some (b2, n2) →
      (stackOf m0 (hashManyStack S)).toNat ≤ b2.toNat ∧
        b2.toNat + n2 ≤ (stackOf m0 (hashManyStack S)).toNat + (hashManyStack S + 8) := by
    intro r2 b2 n2 hr2 h2
    obtain ⟨q, hq, rfl, rfl⟩ := region_of h2
    have hs : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
        (rspOf m0).toNat - hashManyStack S := by bv_omega
    rw [hrsE] at hq
    unfold stackOf
    match r2, hq with
    | 0, hq =>
      simp only [rsE, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      dsimp only
      have : (g' 17).toNat = (rspOf m0).toNat - 48 := by bv_omega
      omega
    | 9, hq =>
      simp [rsE] at hq
      subst hq
      dsimp only
      rw [h40]
      omega
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 10, _ =>
      exact absurd ((hroE _).mpr (by decide)) hr2
    | r + 11, hq => simp [rsE] at hq
  intro r hr b' sz hb'
  obtain ⟨q, hq, rfl, rfl⟩ := region_of hb'
  rw [hrsE] at hq
  have hr10 : r = 10 := by
    match r, hq with
    | 10, _ => rfl
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => omega
    | r + 11, hq => simp [rsE] at hq
  subst hr10
  have hq' : q = (73, n) := by simpa [rsE] using hq.symm
  subst hq'
  dsimp only
  obtain ⟨hmap, hnw, hap⟩ := data_buf hpre hn0 ho
  rw [← hbase] at hmap hnw hap
  refine ⟨fun t ht => hk _ (hmap t ht), hnw, fun r2 b2 n2 _ h2 hor => ?_, fun _ t ht hO => ?_,
    fun hb => by rw [hborn] at hb; cases hb⟩
  · have hr2 : r2 ∉ B.ro := hor.resolve_left fun h => h ((hroE _).mpr (by decide))
    obtain ⟨w1, w2⟩ := hwin r2 b2 n2 hr2 h2
    exact apart_sub hap w1 w2
  · rw [out_iff hnR] at hO
    unfold NoWrap Apart stackOf at *
    have : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
        (rspOf m0).toNat - hashManyStack S := by bv_omega
    bv_omega

end

/-! ## The arithmetic of the checks -/

theorem shl5_toNat {i : Nat} (hi : 32 * i < 2 ^ 64) :
    (BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 5)).toNat = 32 * i := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mul_comm, show (2 : Nat) ^ 5 = 32 from rfl]
  exact Nat.mod_eq_of_lt hi

theorem mul_toNat {x y : BitVec 64} (h : x.toNat * y.toNat < 2 ^ 64) :
    (BinOp.apply .mul .W64 x y).toNat = x.toNat * y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt h]

theorem sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (BinOp.apply .sub .W64 x y).toNat = x.toNat - y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact toNat_sub_of_le _ _ h

theorem ult_iff (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = true ↔ x.toNat < y.toNat := by
  simp [CmpOp.apply, low_W64, BitVec.ult]

theorem eq_iff (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = true ↔ x.toNat = y.toNat := by
  simp only [CmpOp.apply, low_W64, beq_iff_eq]
  exact ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩

/-! ## From the remainder's head -/

set_option maxHeartbeats 0 in
sym_walk wIn := run code (jumpTable code) [1880, 1964] iC.i iC.S

theorem in_tail_ok : edgeOk2 σst iC tC 10 wIn.S4 [(9, 0, 3136)] = true := by decide +kernel

theorem in_block_ok : edgeOk2 σb0 iC bC 10 wIn.S5 [(9, 0, 3136)] = true := by decide +kernel

theorem sv_st_low : ∀ j < 50, sv σst j = .var j := by decide +kernel

theorem sv_b0_low : ∀ j < 50, sv σb0 j = .var j := by decide +kernel

theorem sv_st_lane : ∀ q < 25, sv σst (100 + q) = .load 1 (8 * q) 8 := by decide +kernel

theorem sv_b0_lane : ∀ q < 25, sv σb0 (100 + q) = .load 1 (8 * q) 8 := by decide +kernel

theorem sv_st_in : sv σst 70 = .var 70 ∧ sv σst 71 = .var 71 := by decide +kernel

theorem sv_b0_in : sv σb0 70 = .var 70 ∧ sv σb0 71 = .var 71 ∧ sv σb0 72 = .lit 0 ∧
    sv σb0 73 = .bin .sub .W64 (.var 71) (.lit 128) := by decide +kernel

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- The state's bytes are apart from `out`. -/
theorem st_not_out (hpre : HashManyPre S m0) {j : Nat} (hj : j < 200) :
    ¬outH m0 g (reg m0 .rcx + BitVec.ofNat 64 j) := by
  obtain ⟨-, -, -, -, -, -, -, ⟨-, hnws, -⟩, ⟨-, hnwo, -⟩, -, hos, -⟩ := hpre
  unfold NoWrap at hnws hnwo
  unfold Apart at hos
  unfold outH InRange
  have : (reg m0 .rcx + BitVec.ofNat 64 j).toNat = (reg m0 .rcx).toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_sub, this]
  unfold outLenN
  omega

/-- The state's lane `q` as a load of region 1, at a cut of the frame. -/
theorem state_lane (hpre : HashManyPre S m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) (hrs : ∀ r < 10, A.rs[r]? = frameC.rs[r]?)
    (hdr : ∀ q ∈ A.dirty, q.1 ≠ 1 ∧ q.1 ∉ A.ro ∧ q.2.2 ≤ sizeAt A.toCut q.1) (hb : 1 ∉ A.born)
    {q : Nat} (hq : q < 25) :
    (Sym.load 1 (8 * q) 8).eval (A.envAt k g st.data) = laneAt (remSt m0 0 0) q := by
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, hbs, -⟩ := hpre'
  have h2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have hb1 : (A.regions g)[1]? = some (g 2, 200) := by
    rw [Cut.regions_get, hrs 1 (by decide), frameC_rs]; rfl
  show (A.envAt k g st.data).load 1 (8 * q) 8 = _
  have hl : laneAt (remSt m0 0 0) q = ldOff m0.dmem (reg m0 .rcx) (8 * q) 8 := by
    simp [laneAt, remSt, stW, absorbBlocks, hq]
  rw [hl]
  unfold Env.load ldOff
  rw [show (A.envAt k g st.data).base 1 = reg m0 .rcx from
    (Env.base_eq (env := A.envAt k g st.data) hb1).trans h2]
  congr 2
  refine List.map_congr_left fun j hj => ?_
  rw [List.mem_range] at hj
  have := At2.get_eq hA hb1 hb hdr (i := 8 * q + j) (by omega)
    (by rw [h2]; exact st_not_out hpre (by omega)) (by rw [h2]; exact hbs.1 _ (by omega))
  rw [← h2, ← this]
  rfl

omit [Host] in
/-- `remSt` does not depend on the input before any block. -/
theorem remSt_zero (m0 : MachineData) (i : Nat) : remSt m0 i 0 = remSt m0 0 0 := by
  simp [remSt, absorbBlocks]

/-- **A cut of a block of input `i`** (`bC`'s regions, block `b`): within `hash_many`'s accesses. -/
theorem bC_in {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 Out H bC P g st) (h40 : g 40 = alignedBase m0)
    {i b : Nat} (hi : i < outLenN m0 / 32) (hb : 136 * (b + 1) ≤ lenN m0)
    (h73 : g 73 = reg m0 .rdi + BitVec.ofNat 64 (i * lenN m0 + 136 * b)) :
    bC.In (hashManyRd S m0) (hashManyWr S m0) g := by
  have := input_le hpre hi
  refine in_data hpre hA (X := [(73, 136)]) rfl rfl (by decide) h40 fun j p hp => ?_
  match j, hp with
  | 0, hp => cases hp; exact ⟨by decide, _, h73, by omega⟩
  | _ + 1, hp => simp at hp

/-- **From the remainder's head**: the input's slices checked, its first whole block's head, or
its tail's when `len < 136`. -/
theorem in_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) iC (IP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      (∃ g', At2 k m0 48 (Out S m0) (outH m0) bC (BP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 70 = g 70) ∨
        ∃ g', At2 k m0 48 (Out S m0) (outH m0) tC (TP m0) g' st' ∧ NoNew m0 st'.data ∧
          g' 70 = g 70) st := by
  obtain ⟨hdf, h40, i, ⟨hi0, hi, h70, h71⟩, hout⟩ := hA.p
  have hpre' := hpre
  obtain ⟨-, -, -, h32, h63, hdl, -⟩ := hpre'
  have hv : ∀ r : Reg64, g r.idx = m0.regs.get64 r := hA.fixed.regs
  have h9 : (g 9).toNat = outLenN m0 := by rw [show g 9 = m0.regs.get64 .r9 from hv .r9]; rfl
  have h3 : (g 3).toNat = lenN m0 := by rw [show g 3 = m0.regs.get64 .rdx from hv .rdx]; rfl
  have h4 : (g 4).toNat = (reg m0 .rsi).toNat := by
    rw [show g 4 = m0.regs.get64 .rsi from hv .rsi]
  have hn63 : outLenN m0 < 2 ^ 63 := h63
  have hil : i * lenN m0 + lenN m0 ≤ (reg m0 .rsi).toNat := by
    rw [hdl, show i * lenN m0 + lenN m0 = (i + 1) * lenN m0 by rw [Nat.succ_mul]]
    exact Nat.mul_le_mul_right _ (by unfold outLenN at hi; omega)
  have hrsi := (reg m0 .rsi).isLt
  have hsh : (BinOp.apply .shl .W64 (g 70) (BitVec.ofNat 64 5)).toNat = 32 * i := by
    rw [h70]; exact shl5_toNat (by unfold outLenN at hi; omega)
  have hmul : (BinOp.apply .mul .W64 (g 70) (g 3)).toNat = i * lenN m0 := by
    have hi70 : (g 70).toNat = i := by
      rw [h70, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold outLenN at hi; omega)
    rw [mul_toNat (by rw [hi70, h3]; omega), hi70, h3]
  have hrest : (BinOp.apply .sub .W64 (g 9) (BinOp.apply .shl .W64 (g 70) (BitVec.ofNat 64 5))).toNat =
      outLenN m0 - 32 * i := by
    rw [sub_toNat (by rw [hsh, h9]; unfold outLenN at hi ⊢; omega), hsh, h9]
  have hdrest : (BinOp.apply .sub .W64 (g 4) (BinOp.apply .mul .W64 (g 70) (g 3))).toNat =
      (reg m0 .rsi).toNat - i * lenN m0 := by
    rw [sub_toNat (by rw [hmul, h4]; omega), hmul, h4]
  have hEv : (iC.envAt k g st.data).vars = g := rfl
  have hblk : (blkS.eval (iC.envAt k g st.data)).toNat = 136 * (lenN m0 / 136) := by
    rw [blk_eval, hEv, h3, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := (g 3).isLt; rw [h3] at this; omega)
  have htl : (BinOp.apply .sub .W64 (g 3) (blkS.eval (iC.envAt k g st.data))).toNat =
      lenN m0 - 136 * (lenN m0 / 136) := by
    rw [sub_toNat (by rw [hblk, h3]; omega), hblk, h3]
  have hbd : ∀ q ∈ frameC.bounds, q ∈ iC.S.bounds := fun q hq => by
    simpa [iC, frameC, Cut2.S, init] using hq
  refine At2.walkR hR.lift hp hA (cut_in0 hpre hA rfl rfl (by decide) h40)
    wIn (allOf_retOk (by decide +kernel))
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, hc, -⟩
    have h1 : CmpOp.apply .ult .W64 (g 9) (BinOp.apply .shl .W64 (g 70) (BitVec.ofNat 64 5)) = true :=
      hc.1
    rw [ult_iff, hsh, h9] at h1
    unfold outLenN at hi h1
    omega
  · rintro st' ⟨-, hc, -⟩
    have h1 : (CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (g 9)
        (BinOp.apply .shl .W64 (g 70) (BitVec.ofNat 64 5))) (BitVec.ofNat 64 31) ||
      CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 9)
        (BinOp.apply .shl .W64 (g 70) (BitVec.ofNat 64 5))) (BitVec.ofNat 64 31)) = true := hc.1
    rw [Bool.or_eq_true, ult_iff, eq_iff, hrest] at h1
    have : outLenN m0 - 32 * i ≥ 32 := by unfold outLenN at hi ⊢; omega
    rcases h1 with h1 | h1 <;> rw [show (BitVec.ofNat 64 31).toNat = 31 from rfl] at h1 <;> omega
  · rintro st' ⟨-, hc, -⟩
    have h1 : CmpOp.apply .ult .W64 (g 4) (BinOp.apply .mul .W64 (g 70) (g 3)) = true := hc.1
    rw [ult_iff, hmul, h4] at h1
    omega
  · rintro st' ⟨-, hc, -⟩
    have h1 : (!(CmpOp.apply .ult .W64 (g 3) (BinOp.apply .sub .W64 (g 4)
        (BinOp.apply .mul .W64 (g 70) (g 3)))) &&
      !(CmpOp.apply .eq .W64 (g 3) (BinOp.apply .sub .W64 (g 4)
        (BinOp.apply .mul .W64 (g 70) (g 3))))) = true := hc.1
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    have e1 : CmpOp.apply .ult .W64 (g 3) (BinOp.apply .sub .W64 (g 4)
        (BinOp.apply .mul .W64 (g 70) (g 3))) = true ∨
      CmpOp.apply .eq .W64 (g 3) (BinOp.apply .sub .W64 (g 4)
        (BinOp.apply .mul .W64 (g 70) (g 3))) = true := by
      rw [ult_iff, eq_iff, hdrest, h3]; omega
    rcases e1 with e1 | e1
    · rw [e1] at h1; cases h1.1
    · rw [e1] at h1; cases h1.2
  · -- `len < 136`: the tail's head.
    rintro st' ⟨hm, hc, hpc⟩
    have h1 : CmpOp.apply .eq .W64 (g 3)
        (BinOp.apply .sub .W64 (g 3) (blkS.eval (iC.envAt k g st.data))) = true := hc.1
    rw [eq_iff, htl, h3] at h1
    have hlen : lenN m0 / 136 = 0 := by omega
    have hso := hm.sameOutside_within hA.wf (show writesWithin wIn.S4 [(9, 0, 3136)] = true by
      have h := in_tail_ok
      simp only [edgeOk2, Bool.and_eq_true] at h
      exact h.1.1.2)
    have hreg9 : (iC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
      show (iC.regions g)[9]? = _
      rw [Cut.regions_get, show iC.rs = rsE ++ [(40, 3136)] from frameC_rs]
      simp [rsE, h40]
    have hlow : ∀ j < 50, gOf σst (iC.envAt k g st.data) j = g j := fun j hj => by
      simp only [gOf, sv_st_low j hj]; rfl
    refine .done _ (.inr ⟨_, next_frame (A := iC) (B := tC) (σ := σst) (P := IP m0) (P' := TP m0)
      hA hm hpc in_tail_ok (fun _ _ => rfl) rfl hbd sv_st_low (fun _ _ => rfl) rfl rfl
      (fresh2_none (by decide)) (fun q hq => by cases hq) ?_, hn.of_match hA.wf rfl hm,
      gOf_var sv_st_in.1⟩)
    refine ⟨hm.df.trans hdf, by rw [hlow 40 (by decide)]; exact h40, i,
      ⟨hi0, hi, by simp only [gOf, sv_st_in.1]; exact h70, by simp only [gOf, sv_st_in.2]; exact h71⟩,
      bytes_kept hso hout fun j hj => frame_not_out hpre hreg9 (by
        rw [remOut_length m0 hi0] at hj; unfold outLenN at hi ⊢; omega), fun q hq => ?_⟩
    simp only [gOf, sv_st_lane q hq]
    rw [state_lane hpre hA (fun _ _ => rfl) (by decide +kernel) (by decide) hq, hlen,
      remSt_zero m0 i]
  · -- `len ≥ 136`: the first whole block.
    rintro st' ⟨hm, hc, hpc⟩
    have h1 : CmpOp.apply .eq .W64 (g 3)
        (BinOp.apply .sub .W64 (g 3) (blkS.eval (iC.envAt k g st.data))) = false := hc.1
    have hlen : 136 ≤ lenN m0 := by
      by_contra hl
      have : CmpOp.apply .eq .W64 (g 3)
          (BinOp.apply .sub .W64 (g 3) (blkS.eval (iC.envAt k g st.data))) = true := by
        rw [eq_iff, htl, h3]; omega
      rw [this] at h1; cases h1
    have hso := hm.sameOutside_within hA.wf (show writesWithin wIn.S5 [(9, 0, 3136)] = true by
      have h := in_block_ok
      simp only [edgeOk2, Bool.and_eq_true] at h
      exact h.1.1.2)
    have hreg9 : (iC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
      show (iC.regions g)[9]? = _
      rw [Cut.regions_get, show iC.rs = rsE ++ [(40, 3136)] from frameC_rs]
      simp [rsE, h40]
    let E := iC.envAt k g st.data
    have hlow : ∀ j < 50, gOf σb0 E j = g j := fun j hj => by
      simp only [gOf, sv_b0_low j hj]; rfl
    obtain ⟨s70, s71, s72, s73⟩ := sv_b0_in
    have g71 : gOf σb0 E 71 = g 71 := by simp only [gOf, s71]; rfl
    have g72 : gOf σb0 E 72 = 0#64 := by simp only [gOf, s72]; rfl
    have g73 : gOf σb0 E 73 = reg m0 .rdi + BitVec.ofNat 64 (i * lenN m0 + 136 * 0) := by
      simp only [gOf, s73]
      show BinOp.apply .sub .W64 (g 71) (BitVec.ofNat 64 128) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [h71, BitVec.ofNat_add, Nat.mul_zero, Nat.add_zero, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    refine .done _ (.inl ⟨_, next_frame (A := iC) (B := bC) (σ := σb0) (P := IP m0) (P' := BP m0)
      hA hm hpc in_block_ok (fun _ _ => rfl) rfl hbd sv_b0_low (fun r hr => ?_) rfl rfl
      (fresh_input hpre (hA.kept.trans (hm.kept_ro hA.wf)) (by decide) rfl rfl rfl
        (by rw [hlow 17 (by decide)]; exact hA.fixed.base) (by rw [hlow 40 (by decide)]; exact h40)
        (o := i * lenN m0 + 136 * 0) (by omega) g73) ?_ ?_, hn.of_match hA.wf rfl hm,
      gOf_var s70⟩)
    · show (frameC.rs ++ [(73, 136)])[r]? = _
      rw [List.getElem?_append_left (by simp [frameC_rs, rsE]; omega)]
    · intro q hq
      simp only [bC, List.mem_singleton] at hq
      subst hq
      show (mkAdd64 (.var 71) (.var 72)).eval _ = Env.base _ 10 + BitVec.ofInt 64 128
      rw [eval_mkAdd64]
      show gOf σb0 E 71 + gOf σb0 E 72 = _
      rw [show Env.base (bC.envAt k (gOf σb0 E) st'.data) 10 = gOf σb0 E 73 from rfl, g71, g72, g73,
        h71, BitVec.add_zero, show BitVec.ofInt 64 128 = BitVec.ofNat 64 128 from rfl,
        BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    · refine ⟨hm.df.trans hdf, by rw [hlow 40 (by decide)]; exact h40, i, 0,
        ⟨hi0, hi, by simp only [gOf, s70]; exact h70, g71.trans h71⟩,
        bytes_kept hso hout fun j hj => frame_not_out hpre hreg9 (by
          rw [remOut_length m0 hi0] at hj; unfold outLenN at hi ⊢; omega), by omega, g72, g73,
        fun q hq => ?_⟩
      simp only [gOf, sv_b0_lane q hq]
      rw [state_lane hpre hA (fun _ _ => rfl) (by decide +kernel) (by decide) hq, remSt_zero m0 i]

end

end

end ProverAsm.Keccak.X64.HashMany
