module

public import ProverAsm.Keccak.X64.HashMany.Blocks
public meta import ProverAsm.Keccak.X64.HashMany.Blocks
public import ProverAsm.Keccak.X64.HashMany.Lin
public import ProverAsm.Keccak.X64.HashMany.Lanes

/-!
# From a whole block's head to the 4-way Keccak-f

The walk `wBlock` from `blockC` (block `b` of group `G`) unrolls the inner loop: 136 leaves panic
on a bounds check (`refutes`: each check holds for `136 (b + 1) ≤ len`), the last reaches the 4-way
Keccak-f's head (`fullC`). There lane `i` of state `j` is at `Full.inLoc`, block `b` of input `j`
XORed into the state (`preState`), and the registers `Full.parReg` hold the column parities.

- `block_word`: an input's word, as the machine reads it, is the model's (`blockOf`);
- `block_full`: the last leaf is at `fullC` with `FullP`;
- `block_spec`: from `blockC` the machine reaches `fullC`.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge
open LeanVM.Protocol.KeccakHash (rate)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- Lane `i` of state `j` at the 4-way Keccak-f's head, in the walk's atoms: word `i` of input `j`'s
block (region `10 + j`) XORed into the lane (ghost `200 + 4 i + j`), the lanes past the rate kept. -/
def expS (i j : Nat) : Sym :=
  if i < 17 then .bin .xor .W64 (.load (10 + j) (8 * i) 8) (.var (200 + 4 * i + j))
  else .var (200 + 4 * i + j)

section
variable [Kraken.Labels]

/-- State `j` before the 4-way Keccak-f of block `b` of group `G`: the block XORed into the state
the first `b` blocks absorbed. -/
@[irreducible] def preState (m0 : MachineData) (G b j : Nat) : LeanVM.Semantics.KeccakState :=
  xorRate (absorbBlocks keccakF (inputJ m0 G j) b (stW m0)) (blockOf (inputJ m0 G j) (b * rate))

/-- **At the 4-way Keccak-f's head**: block `b` of group `G`, its states' lanes (`preState`) at
`Full.inLoc` (the frame at ghost 40), their column parities in `Full.parReg`. -/
def FullP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧
    (∀ i < 25, g (100 + i) = ldOff m0.dmem (reg m0 .rcx) (8 * i) 8) ∧
    ∃ G b, G < outLenN m0 / 128 ∧ GroupAt m0 g G ∧ BytesAt d.dmem (reg m0 .r8) (groupsOut m0 G) ∧
      136 * (b + 1) ≤ lenN m0 ∧ BlockAt m0 g G b ∧
      (∀ (i : Fin 25), ∀ j < 4, laneIn d (g 40) j Full.inLoc[i] = laneAt (preState m0 G b j) i) ∧
      ∀ (x : Fin 5), ∀ j < 4, lane64 (d.zmms.get512 Full.parReg[x]) j =
        laneAt (preState m0 G b j) x ^^^ laneAt (preState m0 G b j) (x + 5) ^^^
          laneAt (preState m0 G b j) (x + 10) ^^^ laneAt (preState m0 G b j) (x + 15) ^^^
          laneAt (preState m0 G b j) (x + 20)

end

end

set_option maxHeartbeats 0 in
sym_walk wBlock := run code (jumpTable code) [490] blockC.i blockC.S

theorem block_full_ok : edgeOk2 [] blockC fullC 14 wBlock.S136 [(9, 0, 3136)] = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

theorem block_writes : writesWithin wBlock.S136 [(9, 0, 3136)] = true := by decide +kernel

theorem block_lanes : lanesChk wBlock.S136 expS Full.inLoc = true := by decide +kernel

theorem block_par : parChk wBlock.S136 expS Full.parReg = true := by decide +kernel

theorem block_dirty : ∀ j < 4, ∀ q ∈ blockC.dirty, q.1 ≠ 10 + j ∧ q.1 ∉ blockC.ro ∧
    q.2.2 ≤ sizeAt blockC.toCut q.1 := by decide +kernel

theorem block_born : ∀ j < 4, 10 + j ∉ blockC.born := by decide +kernel

/-! ## An input's word -/

public section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
theorem block_region {j : Nat} (hj : j < 4) :
    (blockC.regions g)[10 + j]? = some (g (60 + j), 136) := by
  rw [Cut.regions_get]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [blockC, blockRs, frameC_rs, rsE]

omit [Host] in
theorem block_region9 : (blockC.regions g)[9]? = some (g 40, 3136) := by
  rw [Cut.regions_get]
  simp [blockC, blockRs, frameC_rs, rsE]

/-- **Input `l`'s word**, as the machine reads it at a cut: the eight bytes from `off` of a region
`r` at offset `o` of the input, the region read-only and not born, are the model's word at
`o + off`. -/
theorem inputL_word {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hpre : HashManyPre S m0) (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) {l : Nat}
    (hl : l < outLenN m0 / 32) {r n o off : Nat} {b0 : BitVec 64}
    (hr : (A.regions g)[r]? = some (b0, n)) (hborn : r ∉ A.born)
    (hdr : ∀ q ∈ A.dirty, q.1 ≠ r ∧ q.1 ∉ A.ro ∧ q.2.2 ≤ sizeAt A.toCut q.1)
    (hbase : b0 = reg m0 .rdi + BitVec.ofNat 64 (l * lenN m0 + o))
    (hn : off + 8 ≤ n) (hlen : o + off + 8 ≤ lenN m0) :
    (A.envAt k g st.data).load r off 8 =
      (fromLeBytes (input (dataB m0) (lenN m0) l) (o + off)).toBitVec := by
  obtain ⟨-, -, -, -, -, hdl, ⟨hmap, hnw, -⟩, -, ⟨-, hnwo, -⟩, hap, -⟩ := hpre
  have hL : l * lenN m0 + lenN m0 ≤ (reg m0 .rsi).toNat := by
    rw [hdl, show l * lenN m0 + lenN m0 = (l + 1) * lenN m0 by rw [Nat.succ_mul]]
    exact Nat.mul_le_mul_right _ (by unfold outLenN at hl; omega)
  have key : UInt64.ofBitVec ((A.envAt k g st.data).load r off 8) =
      fromLeBytes (input (dataB m0) (lenN m0) l) (o + off) := by
    unfold Env.load
    rw [laneOf_load, Env.base_eq (env := A.envAt k g st.data) hr]
    simp only [fromLeBytes]
    refine laneOf_congr fun t ht => ?_
    have hidx : l * lenN m0 + (o + off + t) < (reg m0 .rsi).toNat := by omega
    have haddr : b0 + BitVec.ofNat 64 (off + t) =
        reg m0 .rdi + BitVec.ofNat 64 (l * lenN m0 + (o + off + t)) := by
      rw [hbase, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, Nat.add_assoc]
    have hto : (reg m0 .rdi + BitVec.ofNat 64 (l * lenN m0 + (o + off + t))).toNat =
        (reg m0 .rdi).toNat + (l * lenN m0 + (o + off + t)) := by
      unfold NoWrap at hnw
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hH : ¬outH m0 g (b0 + BitVec.ofNat 64 (off + t)) := by
      rw [haddr]
      unfold outH InRange
      unfold Apart at hap
      unfold NoWrap at hnw hnwo
      rw [BitVec.toNat_sub, hto]
      have := (reg m0 .r8).isLt
      unfold outLenN
      omega
    show ((st.data.dmem.get? (b0 + BitVec.ofNat 64 (off + t))).getD 0) = _
    rw [At2.get_eq hA hr hborn hdr (i := off + t) (by omega) hH
      (by rw [haddr]; exact hmap _ hidx), haddr]
    unfold input dataB
    rw [getD_take, getD_drop]
    simp [NativeRustcX64.bytesOf, List.getD_eq_getElem?_getD, hidx,
      show o + off + t < lenN m0 by omega]
  rw [← key]

/-- **An input's word**, as the machine reads it at a cut: the eight bytes from `off` of a region
`r` at offset `o` of input `j` of group `G`, the region read-only and not born, are the model's
word at `o + off`. -/
theorem input_word {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hpre : HashManyPre S m0) (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) {G : Nat}
    (hG : G < outLenN m0 / 128) {r n j o off : Nat} {b0 : BitVec 64}
    (hr : (A.regions g)[r]? = some (b0, n)) (hborn : r ∉ A.born)
    (hdr : ∀ q ∈ A.dirty, q.1 ≠ r ∧ q.1 ∉ A.ro ∧ q.2.2 ≤ sizeAt A.toCut q.1) (hj : j < 4)
    (hbase : b0 = reg m0 .rdi + BitVec.ofNat 64 (4 * lenN m0 * G + j * lenN m0 + o))
    (hn : off + 8 ≤ n) (hlen : o + off + 8 ≤ lenN m0) :
    (A.envAt k g st.data).load r off 8 = (fromLeBytes (inputJ m0 G j) (o + off)).toBitVec := by
  refine inputL_word hpre hA (l := 4 * G + j) (by unfold outLenN at hG ⊢; omega) hr hborn hdr ?_ hn hlen
  rw [hbase, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (lenN m0) G, Nat.mul_assoc]

/-- **An input's word**, as the machine reads it at a block's head, is the model's. -/
theorem block_word (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) blockC (BlockP m0) g st) {G b : Nat}
    (hG : G < outLenN m0 / 128) (hBA : BlockAt m0 g G b) (hb : 136 * (b + 1) ≤ lenN m0) {i j : Nat}
    (hi : i < 17) (hj : j < 4) :
    (blockC.envAt k g st.data).load (10 + j) (8 * i) 8 =
      ((blockOf (inputJ m0 G j) (b * rate))[i]'hi).toBitVec := by
  rw [input_word hpre hA hG (block_region hj) (block_born j hj) (block_dirty j hj) hj
    (hBA.2.2.2.2.2.2.2.2.2 j hj) (by omega) (by omega)]
  simp [blockOf, rate, Nat.mul_comm b 136]

/-- Lane `i` of state `j` in the walk's atoms is the lane of `preState`. -/
theorem block_exp (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) blockC (BlockP m0) g st) {G b : Nat}
    (hG : G < outLenN m0 / 128) (hBA : BlockAt m0 g G b) (hb : 136 * (b + 1) ≤ lenN m0)
    (hl : ∀ i < 25, ∀ j < 4, g (200 + 4 * i + j) = laneAt (ProverAsm.Model.Keccak.Sponge.absorbBlocks
      ProverAsm.Model.Keccak.Sponge.keccakF (inputJ m0 G j) b (stW m0)) i)
    {i j : Nat} (hi : i < 25) (hj : j < 4) :
    (expS i j).eval (blockC.envAt k g st.data) = laneAt (preState m0 G b j) i := by
  unfold expS preState
  have hl' := hl i hi j hj
  simp only [laneAt, xorRate, Vector.getElem?_ofFn, hi] at hl' ⊢
  split
  · rename_i h17
    show (blockC.envAt k g st.data).load (10 + j) (8 * i) 8 ^^^ g (200 + 4 * i + j) = _
    rw [block_word hpre hA hG hBA hb h17 hj, hl']
    simp [hi, UInt64.toBitVec_xor, BitVec.xor_comm]
  · rename_i h17
    show g (200 + 4 * i + j) = _
    rw [hl']
    simp [hi]

/-- **The last leaf of `wBlock`** is at the 4-way Keccak-f's head. -/
theorem block_full (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) blockC (BlockP m0) g st)
    (hm : Match (blockC.envAt k g st.data) wBlock.S136 st'.data)
    (hpc : st'.pc = Host.addrOf (k + fullC.i)) :
    At2 k m0 48 (Out S m0) (outH m0) fullC (FullP m0) g st' := by
  obtain ⟨hdf, h40, hst, G, b, hG, hGA, hout, hb, hBA, hl⟩ := hA.p
  have hreg9 : (blockC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    rw [← h40]; exact block_region9
  have hso := hm.sameOutside_within hA.wf block_writes
  have hexp := fun i hi j hj => block_exp (i := i) (j := j) hpre hA hG hBA hb hl hi hj
  have hreg : (fullC.envAt k (gOf [] (blockC.envAt k g st.data)) st'.data).regions =
      (blockC.envAt k g st.data).regions := rfl
  refine hA.next (B := fullC) (σ := []) hm hpc block_full_ok (fresh2_none (by decide))
    (fun q hq => by cases hq) ?_ ?_ ?_
  · intro q hq
    simp only [fullC, frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      exact At2.bounds_align hA (by simp [blockC, frameC]) hreg
  · rintro a (⟨q, hq, h⟩ | h)
    · refine .inl ⟨q, ?_, h⟩
      simp only [blockC, fullC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with (h | h) | h <;> simp [h]
    · exact .inr h
  · refine ⟨hm.df.trans hdf, h40, hst, G, b, hG, hGA,
      bytes_kept hso hout fun i hi => frame_not_out hpre hreg9 (by
      rw [groupsOut_length] at hi; unfold outLenN at hG ⊢; omega), hb, hBA, fun i j hj => ?_,
      fun x j hj => ?_⟩
    · show laneIn st'.data (g 40) j _ = _
      rw [lanesChk_spec hm hA.wf (block_region9 (g := g)) block_lanes i hj, hexp i i.isLt j hj]
    · rw [parChk_spec hm block_par x hj, hexp _ (by omega) j hj, hexp _ (by omega) j hj,
        hexp _ (by omega) j hj, hexp _ (by omega) j hj, hexp _ (by omega) j hj]

/-- The forms of the loop's counters hold at block `b`, `X = 136 b`. -/
theorem block_atoms (hA : At2 k m0 48 (Out S m0) (outH m0) blockC (BlockP m0) g st) {G b : Nat}
    (hBA : BlockAt m0 g G b) (hb : 136 * (b + 1) ≤ lenN m0) (h4 : 4 * lenN m0 < 2 ^ 64) :
    AtomOk blockAtom (blockC.envAt k g st.data) (lenN m0) (136 * b) := by
  obtain ⟨-, h51, h52, h53, h54, h55, h56, h57, h58, -⟩ := hBA
  have h3 : (g 3).toNat = lenN m0 := by rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  intro s f h
  unfold blockAtom at h
  split at h <;> cases h <;> simp only [Lin.val] <;> show ((g _).toNat : Int) = _
  · rw [h3]; omega
  all_goals first
    | (rw [h51, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    | (rw [h52, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    | (rw [h53, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    | (rw [h54, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    | (rw [h55, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    | (rw [h56, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    | (rw [h57, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    | (rw [h58, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)

/-- **From a whole block's head to the 4-way Keccak-f's head.** -/
theorem block_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) blockC (BlockP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      At2 k m0 48 (Out S m0) (outH m0) fullC (FullP m0) g st' ∧ NoNew m0 st'.data) st := by
  obtain ⟨-, -, -, G, b, hG, -, -, hb, hBA, -⟩ := hA.p
  have h4 : 4 * lenN m0 < 2 ^ 64 := by
    have := pre_arith hpre hG
    have := (reg m0 .rsi).isLt
    omega
  exact At2.walkR hR.lift hp hA (block_in hpre hA rfl rfl rfl hA.p.2.1 hG hBA hb)
    wBlock (allOf_retOk (by decide +kernel))
    (allOf_refute (block_atoms hA hBA hb h4) (by omega) h4 (m := 136) (S := wBlock.S136)
      (stop := .at 490) rfl
      (by decide +kernel) fun st' hm hpc =>
        .done _ ⟨block_full hpre hA hm hpc, hn.of_match hA.wf rfl hm⟩)

end

end ProverAsm.Keccak.X64.HashMany
