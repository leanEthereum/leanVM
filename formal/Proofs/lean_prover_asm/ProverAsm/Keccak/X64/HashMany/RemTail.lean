module

public import ProverAsm.Keccak.X64.HashMany.RemBlock
public meta import ProverAsm.Keccak.X64.HashMany.RemBlock

/-!
# The remainder's tail: its bytes and their padding

From the tail's head (`tC`, input `i`, every whole block absorbed) the code zeroes the frame's 136
bytes at `1280`, stores `out`'s place for the input's digest (frame word `32`), and copies the
input's tail into them with `memcpy` (directive 1899). Then it XORs `PAD_FIRST` into the byte after
the tail (`[rsp + r14 + 1280]`, a symbolic index below 136) and `PAD_LAST` into the last (1902).

- `tailB`: the input's bytes after its whole blocks;
- `tM`, `TMP`: before the call; `mC`, `MCP`: after it, the frame's bytes the tail's, zero past it;
  `pC`, `PCP`: after the padding, the frame's bytes `padBlock` of the tail;
- `pad_byte`: a byte the padding's walk writes is `padBlock`'s;
- `tm_spec`: from `tC` to `tM`; `cp_spec`: the call, to `mC`; `mp_spec`: from `mC` to `pC`.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak ProverAsm.Model.Keccak.Sponge
open LeanVM.Protocol.KeccakHash (rate padBlock)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- `out`'s place for input `i`'s digest: `out + 32 i`. -/
def outS : Sym := .bin .add .W64 (.var 8) (.bin .shl .W64 (.var 70) (.lit 5))

/-- The tail's words: the frame's, input `i`, its digest's place, the lanes. -/
def tlW : List Write := iC.words ++ [⟨9, 64, 8, .var 70⟩, ⟨9, 32, 8, outS⟩] ++ remLanes

/-- The frame's 136 bytes at `1280`, zeroed. -/
def zeroW : List Write := (List.range 17).map fun q => ⟨9, 1280 + 8 * q, 8, .lit 0⟩

/-- The tail's registers: the next input's index (R12), the tail's bytes (R14). -/
def tRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rbx, blkS), (.r12, .bin .add .W64 (.var 70) (.lit 1)),
    (.r13, .var 71), (.r14, tailS), (.r15, .ptr 9 1472)]

/-- The tail's source: input `i` past its whole blocks. -/
def tsrcS : Sym := .bin .add .W64 blkS (.bin .add .W64 (.var 5) (.bin .mul .W64 (.var 70) (.var 3)))

/-- **Before the call of `memcpy`** (1899). -/
def tM : Cut2 :=
  pwCut 1899 1900 (tRegs ++ [(.rdi, .ptr 9 1280), (.rsi, tsrcS), (.rdx, tailS)]) (tlW ++ zeroW)

/-- **After the call of `memcpy`** (1900), the tail's bytes below 136 (the padding's index). -/
def mC : Cut2 := { pwCut 1900 0 tRegs tlW with bounds := frameC.bounds ++ [(tailS, 136)] }

/-- **After the padding** (1902). -/
def pC : Cut2 := pwCut 1902 0 tRegs tlW

/-- The edge to the call: the return address's slot. -/
def σtm : List (Nat × Sym) := [(64, .bin .sub .W64 (.var 40) (.lit 8))]

/-- The padding's byte `o` of the frame's bytes at `1280`: `PAD_FIRST` XORed in at the tail's end. -/
def padB (o : Nat) : Sym :=
  .ite (.cmp .eq .W64 tailS (.lit o)) (.bin .xor .W8 (.loadx 9 1280 tailS 1) (.lit 1)) (.load 9 (1280 + o) 1)

/-- The padding's last byte: `PAD_LAST` XORed in too. -/
def padLastB : Sym := .bin .xor .W8 (.un (.bytes 0 1) .W64 (padB 135)) (.lit 18446744073709551488)

/-- The input's bytes after its whole blocks. -/
def tailB (m0 : MachineData) (i : Nat) : List UInt8 := (input (dataB m0) (lenN m0) i).drop (blkN m0)

section
variable [Kraken.Labels]

/-- The facts across the input's tail: the aligned frame and the return address's slot, input `i`,
`out` the digests before it. -/
def TFr (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (i : Nat) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧ g 64 = alignedBase m0 - BitVec.ofNat 64 8 ∧ InAt m0 g i ∧
    BytesAt d.dmem (reg m0 .r8) (remOut m0 i)

/-- **Before the call**: the lanes every whole block absorbed. -/
def TMP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i, TFr m0 g d i ∧ ∀ q < 25, g (100 + q) = laneAt (remSt m0 i (lenN m0 / 136)) q

/-- **After the call**: the frame's bytes at `1280` the tail's, zero past it. -/
def MCP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i, TFr m0 g d i ∧ (∀ q < 25, g (100 + q) = laneAt (remSt m0 i (lenN m0 / 136)) q) ∧ ∀ o < 136,
    d.dmem.get? (alignedBase m0 + BitVec.ofNat 64 (1280 + o)) = some ((tailB m0 i).getD o 0)

/-- **After the padding**: the frame's bytes at `1280` the padded block's. -/
def PCP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i, TFr m0 g d i ∧ (∀ q < 25, g (100 + q) = laneAt (remSt m0 i (lenN m0 / 136)) q) ∧ ∀ o < 136,
    d.dmem.get? (alignedBase m0 + BitVec.ofNat 64 (1280 + o)) = some ((padBlock (tailB m0 i)).getD o 0)

end

/-! ## The walks and their checks -/

set_option maxHeartbeats 0 in
sym_walk wTM := run code (jumpTable code) [1899] tC.i tC.S

set_option maxHeartbeats 0 in
sym_walk wCP := run code (jumpTable code) [] tM.i tM.S

set_option maxHeartbeats 0 in
sym_walk wMP := run code (jumpTable code) [1902] mC.i mC.S

theorem tm_ok : edgeOk2 σtm tC tM 10 wTM.S0 [(9, 0, 3136)] = true := by decide +kernel

theorem cp_ok : callOk2 [] [] [] tM mC 11 wCP.S0 [(10, 0, 8)] [(9, 1280, 1416)] [] = true := by
  decide +kernel

theorem mp_ok : edgeOk2 [] mC pC 11 wMP.S0 pwLim = true := by decide +kernel

theorem cp_regs : wCP.S0.reg .rdi = some (.ptr 9 1280) ∧ wCP.S0.reg .rsp = some (.ptr 9 (-8)) ∧
    wCP.S0.reg .rsi = some tsrcS ∧ wCP.S0.reg .rdx = some tailS := by decide +kernel

theorem sv_tm_ne : ∀ j < 125, j ≠ 64 → sv σtm j = .var j := by decide +kernel

theorem sv_tm_64 : sv σtm 64 = .bin .sub .W64 (.var 40) (.lit 8) := by decide +kernel

theorem pad_find : (∀ o < 135, findWrite 9 (1280 + o) wMP.S0.mem = some (padB o, 0)) ∧
    findWrite 9 1415 wMP.S0.mem = some (padLastB, 0) := by decide +kernel

theorem zeroW_mem {q : Nat} (hq : q < 17) : (⟨9, 1280 + 8 * q, 8, .lit 0⟩ : Write) ∈ tM.words :=
  List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)

/-! ## The model -/

section
variable [Kraken.Labels] {S : Nat} {m0 : MachineData}

theorem inputL_length (hpre : HashManyPre S m0) {l : Nat} (hl : l < outLenN m0 / 32) :
    (input (dataB m0) (lenN m0) l).length = lenN m0 := by
  obtain ⟨-, -, -, -, -, hdl, -⟩ := hpre
  have hL : l * lenN m0 + lenN m0 ≤ (reg m0 .rsi).toNat := by
    rw [hdl, show l * lenN m0 + lenN m0 = (l + 1) * lenN m0 by rw [Nat.succ_mul]]
    exact Nat.mul_le_mul_right _ (by unfold outLenN at hl; omega)
  unfold input dataB
  simp only [List.length_take, List.length_drop, NativeRustcX64.bytesOf, List.length_map,
    List.length_range]
  omega

theorem tailB_length (hpre : HashManyPre S m0) {l : Nat} (hl : l < outLenN m0 / 32) :
    (tailB m0 l).length = lenN m0 % 136 := by
  rw [tailB, List.length_drop, inputL_length hpre hl]
  unfold blkN
  omega

end

/-! ## The padding's bytes -/

theorem byteOf_lit_80 : byteOf (BitVec.ofNat 64 18446744073709551488) 0 = 0x80 := by decide

theorem byteOf_lit_1 : byteOf (BitVec.ofNat 64 1) 0 = 1 := by decide

theorem byteOf_bytes01 (x : BitVec 64) : byteOf (UnOp.apply (.bytes 0 1) .W64 x) 0 = byteOf x 0 := by
  apply UInt8.toNat_inj.mp
  simp only [UnOp.apply, Sym.bytesOf, byteOf, UInt8.toNat_ofNat', Nat.mul_zero, Nat.pow_zero,
    Nat.div_one, BitVec.toNat_ofNat]
  omega

section
variable [Kraken.Labels]

/-- **A byte of the padding**: over the frame's bytes at `1280` the tail `tl` (zero past it), byte
`o` of the padding's walk is `padBlock tl`'s. -/
theorem pad_byte {E : Env} {tl : List UInt8} (hlen : tl.length < 136)
    (htl : (tailS.eval E).toNat = tl.length)
    (hbuf : ∀ o < 136, E.mem0.get? (E.base 9 + BitVec.ofNat 64 (1280 + o)) = some (tl.getD o 0))
    {o : Nat} (ho : o < 136) :
    byteOf ((if o = 135 then padLastB else padB o).eval E) 0 = (padBlock tl).getD o 0 := by
  have hload : ∀ o' < 136, byteOf (E.load 9 (1280 + o') 1) 0 = tl.getD o' 0 := fun o' ho' => by
    rw [byteOf_load (by decide) (by decide), Nat.add_zero, hbuf o' ho']
    rfl
  have hB : ∀ o' < 136, byteOf ((padB o').eval E) 0 =
      tl.getD o' 0 ^^^ (if o' = tl.length then 1 else 0) := fun o' ho' => by
    simp only [padB, Sym.eval, SBool.eval]
    by_cases h : o' = tl.length
    · subst h
      have hc : CmpOp.apply .eq .W64 (tailS.eval E) (BitVec.ofNat 64 tl.length) = true := by
        rw [eq_iff, htl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [hc, ↓reduceIte]
      rw [NativeRustcX64.Hasher.Finalize.byteOf_xorW8, byteOf_lit_1, htl, hload _ hlen]
    · have hc : CmpOp.apply .eq .W64 (tailS.eval E) (BitVec.ofNat 64 o') = false := by
        rw [Bool.eq_false_iff, ne_eq, eq_iff, htl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      simp only [hc, Bool.false_eq_true, ↓reduceIte, h, UInt8.xor_zero]
      exact hload o' ho'
  rw [getD_padBlock tl hlen ho]
  by_cases h : o = 135
  · subst h
    simp only [↓reduceIte, padLastB, Sym.eval]
    rw [NativeRustcX64.Hasher.Finalize.byteOf_xorW8, byteOf_bytes01, hB 135 (by decide), byteOf_lit_80]
  · simp only [h, ↓reduceIte, UInt8.xor_zero]
    exact hB o ho

end

/-! ## The steps -/

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A byte of the inputs** at a leaf from a cut of the frame and the return address's slot, the
walk writing there: the entry's. -/
theorem data_kept (hpre : HashManyPre S m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) (hArs : A.rs = pwRs)
    (hAd : A.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)]) (h40 : g 40 = alignedBase m0)
    (h64 : g 64 = alignedBase m0 - BitVec.ofNat 64 8) {S' : SState}
    (hm : Match (A.envAt k g st.data) S' st'.data) (hww : writesWithin S' pwLim = true) {x : Nat}
    (hx : x < (reg m0 .rsi).toNat) :
    st'.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 x) = m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 x) := by
  obtain ⟨hnR, -, hb1, hb2⟩ := stack_nums hpre
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, ⟨hmap, hdnw, hdap⟩, -, ⟨-, honw, -⟩, hod, -⟩ := hpre'
  unfold NoWrap at hdnw honw
  unfold Apart at hod
  unfold Apart stackOf at hdap
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hdap
  have ea : (reg m0 .rdi + BitVec.ofNat 64 x).toNat = (reg m0 .rdi).toNat + x :=
    toNat_add_ofNat _ _ (by omega)
  have hwin := pw_window hpre hA (fun _ _ => by rw [hArs]) hAd h40 h64
  have hout : ¬ outH m0 g (reg m0 .rdi + BitVec.ofNat 64 x) := not_outH hpre (by
    rw [ea]; unfold outLenN; omega)
  rw [(hm.sameOutside_within hA.wf hww) _ fun h => by
      have := hwin _ (by
        obtain ⟨q, hq, rest⟩ := h
        refine ⟨q, ?_, rest⟩
        rw [hAd]
        simp only [pwLim, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with rfl | rfl <;> simp)
      rw [ea] at this
      omega,
    show (A.envAt k g st.data).mem0 = st.data.dmem from rfl,
    At2.get_outside hpre hA hwin (by rw [ea]; omega) hout (hmap _ hx)]

/-- **From the tail's head to the call**: the frame's bytes at `1280` zeroed. -/
theorem tm_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) tC (TP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) tM (TMP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 70 = g 70) st := by
  obtain ⟨hdf, h40, i, hIn, hout, hl⟩ := hA.p
  refine At2.walkR hR.lift hp hA (cut_in0 hpre hA rfl rfl (by decide) h40)
    wTM (allOf_retOk (by decide +kernel)) ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hg : ∀ j < 125, j ≠ 64 → gOf σtm (tC.envAt k g st.data) j = g j := fun j hj h => by
    simp only [gOf, sv_tm_ne j hj h]; rfl
  have hso := hm.sameOutside_within hA.wf (writes_of_edge tm_ok)
  have hreg9 : (tC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    show (tC.regions g)[9]? = _
    rw [Cut.regions_get, show tC.rs = rsE ++ [(40, 3136)] from frameC_rs]
    simp [rsE, h40]
  have g64 : gOf σtm (tC.envAt k g st.data) 64 = alignedBase m0 - BitVec.ofNat 64 8 := by
    simp only [gOf, sv_tm_64]
    show BinOp.apply .sub .W64 (g 40) (BitVec.ofNat 64 8) = _
    simp only [BinOp.apply, low_W64, ext_W64, h40]
  refine .done _ ⟨_, to_pw (B := tM) hpre hA h40 hm hpc tm_ok (fun _ _ => rfl) rfl rfl
    (fun q hq => by simpa [tC, frameC, Cut2.S, init] using hq) rfl rfl rfl rfl rfl
    (fun j hj => sv_tm_ne j (by omega) (by omega)) sv_tm_64 ?_, hn.of_match hA.wf rfl hm,
    hg 70 (by decide) (by decide)⟩
  obtain ⟨hi0, hi, h70, h71⟩ := hIn
  exact ⟨i, ⟨hm.df.trans hdf, (hg 40 (by decide) (by decide)).trans h40, g64,
    ⟨hi0, hi, (hg 70 (by decide) (by decide)).trans h70, (hg 71 (by decide) (by decide)).trans h71⟩,
    bytes_kept hso hout fun j hj => frame_not_out hpre hreg9 (by
      rw [remOut_length m0 hi0] at hj; unfold outLenN at hi ⊢; omega)⟩,
    fun q hq => (hg (100 + q) (by omega) (by omega)).trans (hl q hq)⟩

/-- **The call of `memcpy`**: the input's tail into the frame's bytes at `1280`. -/
theorem cp_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) tM (TMP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) mC (MCP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 70 = g 70) st := by
  obtain ⟨i, ⟨hdf, h40, h64, ⟨hi0, hi, h70, h71⟩, hout⟩, hl⟩ := hA.p
  obtain ⟨hnR, hR8, hb1, hb2⟩ := stack_nums hpre
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, hdl, -, -, ⟨-, honw, hoap⟩, -⟩ := hpre'
  unfold NoWrap at honw
  have hKS : S ≤ max Keccak.keccakFStack S := Nat.le_max_right _ _
  have h3 : (g 3).toNat = lenN m0 := by
    rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  have hl64 := (g 3).isLt
  rw [h3] at hl64
  have hil : i * lenN m0 + lenN m0 ≤ (reg m0 .rsi).toNat := by
    rw [hdl, show i * lenN m0 + lenN m0 = (i + 1) * lenN m0 by rw [Nat.succ_mul]]
    exact Nat.mul_le_mul_right _ (by unfold outLenN at hi; omega)
  have hrsi := (reg m0 .rsi).isLt
  have hblk : (blkS.eval (tM.envAt k g st.data)).toNat = blkN m0 := by
    rw [blk_eval, show (tM.envAt k g st.data).vars = g from rfl, h3, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have htl : (tailS.eval (tM.envAt k g st.data)).toNat = lenN m0 % 136 := by
    show (BinOp.apply .sub .W64 (g 3) (blkS.eval _)).toNat = _
    rw [sub_toNat (by rw [hblk, h3]; unfold blkN; omega), hblk, h3]
    unfold blkN; omega
  have hlen := tailB_length hpre hi
  refine At2.walkR hR.lift hp hA (in_slot hpre hA (X := []) rfl rfl (by decide) h40 h64
    fun _ _ h => by simp at h) wCP (allOf_retIs (c := tM) (by decide +kernel)) ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  obtain ⟨-, r9, r10, -⟩ := pw_regions (c := tM.toCut) rfl g
  have r9' : (tM.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    rw [← h40]; exact r9
  have r10' : (tM.envAt k g st.data).regions[10]? = some (alignedBase m0 - BitVec.ofNat 64 8, 8) := by
    rw [← h64]; exact r10
  have b9 : (tM.envAt k g st.data).base 9 = alignedBase m0 := Env.base_eq r9'
  obtain ⟨hrdi, hrsp, hrsi, hrdx⟩ := cp_regs
  have erdi : reg st'.data .rdi = alignedBase m0 + BitVec.ofNat 64 1280 := by
    show st'.data.regs.get64 .rdi = _
    rw [hm.regs _ _ hrdi]
    show (tM.envAt k g st.data).base 9 + BitVec.ofInt 64 1280 = _
    rw [b9]; rfl
  have ersp : rspOf st'.data = alignedBase m0 - BitVec.ofNat 64 8 := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs _ _ hrsp]
    show (tM.envAt k g st.data).base 9 + BitVec.ofInt 64 (-8) = _
    rw [b9, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg]
  have erdx : (reg st'.data .rdx).toNat = lenN m0 % 136 := by
    show (st'.data.regs.get64 .rdx).toNat = _
    rw [hm.regs _ _ hrdx, htl]
  have ersi : reg st'.data .rsi = reg m0 .rdi + BitVec.ofNat 64 (i * lenN m0 + blkN m0) := by
    show st'.data.regs.get64 .rsi = _
    rw [hm.regs _ _ hrsi]
    show BinOp.apply .add .W64 (blkS.eval _) (BinOp.apply .add .W64 (g 5)
      (BinOp.apply .mul .W64 (g 70) (g 3))) = _
    have hi70 : (g 70).toNat = i := by
      rw [h70, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by unfold outLenN at hi; omega)
    have hmul : BinOp.apply .mul .W64 (g 70) (g 3) = BitVec.ofNat 64 (i * lenN m0) :=
      toNat_eq_ofNat (by rw [mul_toNat (by rw [hi70, h3]; omega), hi70, h3])
    rw [hmul, show blkS.eval (tM.envAt k g st.data) = BitVec.ofNat 64 (blkN m0) from
      toNat_eq_ofNat hblk, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hk1 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hPc := cpy_pre hpre (o := i * lenN m0 + blkN m0) (by omega) (by unfold blkN; omega) hk1 erdi
    ersp erdx ersi (hm.df.trans hdf)
  have hww := writes_of_call cp_ok
  have hso01 := hm.sameOutside_within hA.wf hww
  have h10 : ∀ a, InLim (tM.envAt k g st.data) [(10, 0, 8)] a →
      (alignedBase m0).toNat - 8 ≤ a.toNat ∧ a.toNat < (alignedBase m0).toNat := by
    have e8 : (alignedBase m0 - BitVec.ofNat 64 8).toNat = (alignedBase m0).toNat - 8 := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    rintro a ⟨q, hq, b, sz, hb, ha1, ha2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    rw [r10'] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    dsimp only at ha1 ha2
    rw [e8] at ha1 ha2
    omega
  have eD : (alignedBase m0 + BitVec.ofNat 64 1280).toNat = (alignedBase m0).toNat + 1280 :=
    toNat_add_ofNat _ _ (by omega)
  have hdst : ∀ a, InRange (alignedBase m0 + BitVec.ofNat 64 1280) (lenN m0 % 136) a →
      (alignedBase m0).toNat + 1280 ≤ a.toNat ∧ a.toNat < (alignedBase m0).toNat + 1280 + lenN m0 % 136 := by
    intro a h
    have := inRange_toNat h (by rw [eD]; omega)
    rw [eD] at this
    exact this
  refine Eventually.monoR (At2.callR (l := "memcpy") (σ := []) (res := []) (resM := []) (p := 11)
    (lim := [(10, 0, 8)]) (clim := [(9, 1280, 1416)]) (cp := [])
    (Rc := ProverAsm.Runtime.scratch st'.data S) (P' := fun g' d => MCP m0 g' d ∧ NoNew m0 d ∧ g' 70 = g 70)
    hA hm hpc hR.mc hPc rfl cp_ok fun st2 hq => ?_) fun st2 h => ⟨_, h.of_and.1, h.of_and.2⟩
  obtain ⟨⟨⟨d, ⟨-, hbytes, hsod, hsvd⟩, hsc⟩, hkd⟩, hdf2⟩ := hq
  simp only [erdi, ersi, erdx] at hbytes hsod
  have hsoS : SameOutside st'.data.dmem st2.data.dmem (fun a =>
      InRange (alignedBase m0 + BitVec.ofNat 64 1280) (lenN m0 % 136) a ∨
        ProverAsm.Runtime.scratch st'.data S a) :=
    fun a ha => (hsc a fun h => ha (.inr h)).trans (hsod a fun h => ha (.inl h))
  have hnn2 : NoNew m0 st2.data := (hn.of_match hA.wf rfl hm).of_sameOutside hsoS fun a h => by
    have hb : (rspOf m0).toNat - hashManyStack S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
      rcases h with h | h
      · have := hdst a h; omega
      · have := scratch_bounds hpre ersp h; omega
    exact hk1 a (stack_byte hpre hb.1 hb.2)
  have hgk : gC [] [] [] (tM.envAt k g st.data) st2.data = g := rfl
  have hbase : ∀ r, (mC.envAt k (gC [] [] [] (tM.envAt k g st.data) st2.data) st2.data).base r =
      (tM.envAt k g st.data).base r := fun r => rfl
  -- `out` kept.
  have hout2 : BytesAt st2.data.dmem (reg m0 .r8) (remOut m0 i) := by
    have hout1 := bytes_kept hso01 hout fun j hj h => by
      have := h10 _ h
      rw [remOut_length m0 hi0] at hj
      have := out_apart hpre (j := j) (by unfold outLenN at hi ⊢; omega)
      omega
    refine bytes_kept hsoS hout1 fun j hj h => ?_
    rw [remOut_length m0 hi0] at hj
    have := out_apart hpre (j := j) (by unfold outLenN at hi ⊢; omega)
    rcases h with h | h
    · have := hdst _ h; omega
    · have := scratch_bounds hpre ersp h; omega
  refine ⟨⟨fun a ha => hsoS a fun h => ha (h.elim (fun h => .inl ?_) fun h => .inr (.inl h)),
    fun a h => .inl ?_,
    scratch_apart hpre hA rfl rfl h40 h64 (fun a h => ⟨by have := scratch_bounds hpre ersp h; omega,
      (scratch_bounds hpre ersp h).2⟩), hkd, fun q hq => hsvd.1 q hq⟩,
    fun c (hc : c ∈ ([] : List (Nat × Nat × Nat))) => absurd hc List.not_mem_nil,
    fresh2_none (B := mC) (p := 11) (by decide), ?_, ?_, ?_, ?_, hnn2, rfl⟩
  · obtain ⟨x1, x2⟩ := hdst a h
    exact ⟨(9, 1280, 1416), List.mem_singleton_self _, alignedBase m0, 3136, r9', by dsimp only; omega,
      by dsimp only; omega⟩
  · obtain ⟨x1, x2⟩ := scratch_bounds hpre ersp h
    rw [out_iff hnR]
    omega
  · intro q hq
    simp only [mC, pwCut, List.mem_singleton] at hq
    subst hq
    show Env.base _ 9 + BitVec.ofInt 64 (-8) = Env.base _ 10 + BitVec.ofInt 64 0
    rw [hbase 9, hbase 10, Env.base_eq r9', Env.base_eq r10',
      show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · intro q hq
    simp only [mC, frameC, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact hA.m.bounds _ _ (show alignFact 9 32 ∈ tM.S.bounds by simp [tM, pwCut, frameC, Cut2.S, init])
    · exact hA.m.bounds _ _ (show alignFact 3 32 ∈ tM.S.bounds by simp [tM, pwCut, frameC, Cut2.S, init])
    · exact hA.m.bounds _ _ (show alignFact 4 32 ∈ tM.S.bounds by simp [tM, pwCut, frameC, Cut2.S, init])
    · show (tailS.eval (tM.envAt k g st.data)).toNat < 136
      rw [htl]; omega
  · rintro a (⟨q, hq, b, sz, hbq, ha1, ha2⟩ | h)
    · simp only [tM, pwCut, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      have hd : ∀ q' ∈ mC.dirty, q'.1 = q.1 → q'.2.1 ≤ q.2.1 → q.2.2 ≤ q'.2.2 →
          InLim (mC.envAt k (gC [] [] [] (tM.envAt k g st.data) st2.data) st2.data) mC.dirty a :=
        fun q' hq' e1 e2 e3 => ⟨q', hq', b, sz, by rw [e1]; exact hbq, by omega, by omega⟩
      refine .inl ?_
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact hd (0, 0, 48) (by simp [mC, pwCut]) rfl (Nat.le_refl _) (Nat.le_refl _)
      · exact hd (9, 0, 3136) (by simp [mC, pwCut]) rfl (Nat.le_refl _) (Nat.le_refl _)
      · exact hd (10, 0, 8) (by simp [mC, pwCut]) rfl (Nat.le_refl _) (Nat.le_refl _)
      · exact hd (10, 0, 8) (by simp [mC, pwCut]) rfl (Nat.le_refl _) (Nat.le_refl _)
      · exact hd (9, 0, 3136) (by simp [mC, pwCut]) rfl (by decide) (by decide)
    · exact .inr (.inl h)
  · refine ⟨i, ⟨hdf2, h40, h64, ⟨hi0, hi, h70, h71⟩, hout2⟩, hl, fun o ho => ?_⟩
    have eo : (alignedBase m0 + BitVec.ofNat 64 (1280 + o)).toNat = (alignedBase m0).toNat + 1280 + o :=
      by rw [toNat_add_ofNat _ _ (by omega)]; omega
    rw [hsc _ fun h => by have := scratch_bounds hpre ersp h; omega]
    by_cases hot : o < lenN m0 % 136
    · rw [show alignedBase m0 + BitVec.ofNat 64 (1280 + o) =
          alignedBase m0 + BitVec.ofNat 64 1280 + BitVec.ofNat 64 o by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        hbytes o (by simp [NativeRustcX64.bytesOf, hot])]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        data_kept hpre hA rfl rfl h40 h64 hm (show writesWithin wCP.S0 pwLim = true by decide +kernel)
          (x := i * lenN m0 + blkN m0 + o) (by unfold blkN at *; omega),
        show i * lenN m0 + blkN m0 + o = i * lenN m0 + (blkN m0 + o) by omega,
        inputL_byte hpre hi (by unfold blkN; omega), Option.getD_some, tailB, getD_drop]
    · have hnd : ¬InRange (alignedBase m0 + BitVec.ofNat 64 1280) (lenN m0 % 136)
          (alignedBase m0 + BitVec.ofNat 64 (1280 + o)) := fun h => by
        have h2 := (hdst _ h).2
        rw [eo] at h2
        omega
      rw [hsod _ hnd,
        hso01 _ fun h => by have := h10 _ h; rw [eo] at this; omega,
        getD_of_length_le _ (by rw [hlen]; omega)]
      have hz := hA.m.known _ (zeroW_mem (q := o / 8) (by omega)) (o % 8) (Nat.mod_lt _ (by decide))
      rw [b9, show 1280 + 8 * (o / 8) + o % 8 = 1280 + o by omega] at hz
      exact hz.trans (by simp [Sym.eval, byteOf])

/-- **The padding**: from `mC` to `pC`, the frame's bytes at `1280` the padded block's. -/
theorem mp_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) mC (MCP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) pC (PCP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 70 = g 70) st := by
  obtain ⟨i, ⟨hdf, h40, h64, ⟨hi0, hi, h70, h71⟩, hout⟩, hl, hbuf⟩ := hA.p
  have h3 : (g 3).toNat = lenN m0 := by
    rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  have hl64 := (g 3).isLt
  rw [h3] at hl64
  have hlen := tailB_length hpre hi
  have hblk : (blkS.eval (mC.envAt k g st.data)).toNat = blkN m0 := by
    rw [blk_eval, show (mC.envAt k g st.data).vars = g from rfl, h3, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have htl : (tailS.eval (mC.envAt k g st.data)).toNat = (tailB m0 i).length := by
    show (BinOp.apply .sub .W64 (g 3) (blkS.eval _)).toNat = _
    rw [sub_toNat (by rw [hblk, h3]; unfold blkN; omega), hblk, h3, hlen]
    unfold blkN; omega
  obtain ⟨-, r9, -, -⟩ := pw_regions (c := mC.toCut) rfl g
  have r9' : (mC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    rw [← h40]; exact r9
  have b9 : (mC.envAt k g st.data).base 9 = alignedBase m0 := Env.base_eq r9'
  refine At2.walkR hR.lift hp hA (in_slot hpre hA (X := []) rfl rfl (by decide) h40 h64
    fun _ _ h => by simp at h) wMP (allOf_retOk (by decide +kernel)) ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hso := hm.sameOutside_within hA.wf (writes_of_edge mp_ok)
  refine .done _ ⟨_, next_pw (B := pC) (σ := []) hA hm hpc mp_ok rfl rfl
    (fun q hq => by simp [mC, pwCut, Cut2.S, init, hq]) rfl rfl rfl rfl (fun _ _ => rfl) rfl
    (by rw [h40, h64]) ?_, hn.of_match hA.wf rfl hm, rfl⟩
  refine ⟨i, ⟨hm.df.trans hdf, h40, h64, ⟨hi0, hi, h70, h71⟩, ?_⟩, hl, fun o ho => ?_⟩
  · exact bytes_kept hso hout fun j hj => out_not_pw hpre r9' (.inr (by
      rw [← h64]; exact (pw_regions (c := mC.toCut) rfl g).2.2.1)) (by
      rw [remOut_length m0 hi0] at hj; unfold outLenN at hi ⊢; omega)
  · rw [hm.mem 9 _ 3136 r9' (1280 + o) (by omega)]
    unfold memByte
    have hf : findWrite 9 (1280 + o) wMP.S0.mem =
        some (if o = 135 then padLastB else padB o, 0) := by
      by_cases h : o = 135
      · subst h; exact pad_find.2
      · simp only [h, ↓reduceIte]; exact pad_find.1 o (by omega)
    rw [hf]
    exact congrArg some (pad_byte (by rw [hlen]; omega) htl
      (fun o' ho' => by rw [b9]; exact hbuf o' ho') ho)

end

end

end ProverAsm.Keccak.X64.HashMany
