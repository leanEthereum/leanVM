module

public import ProverAsm.Keccak.X64.HashMany.RemHead
public meta import ProverAsm.Keccak.X64.HashMany.RemHead

/-!
# The remainder's whole-block loop

From the loop's head (`bC`, block `b` of input `i`) the code XORs the block's 17 words into the
frame's lanes and calls `keccak_f` on them (directive 1981). After it (1982) it goes to block
`b + 1` (`bC`) while one is left, else to the input's tail (`tC`).

- `kP`, `KPP`: before the call, the lanes `preSt`, the block XORed into the rate; RSP's return
  address's slot is region 10;
- `kC`, `KCP`: after the call, the lanes `remSt` of `b + 1` blocks;
- `rem_word`: an input's word as a cut reads it is the model's;
- `bk_spec`: from `bC` to `kP`; `kcall_spec`: the call, to `kC`; `kc_spec`: from `kC` to `bC` or
  `tC`.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak ProverAsm.Model.Keccak.Sponge
open LeanVM.Protocol.KeccakHash (rate)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The registers the loop keeps across its call: the input's loops' and R12 the block's offset. -/
def kRegs : List (Reg64 × Sym) := remRegs ++ [(.r12, .var 72)]

/-- **Before the loop's call** (`keccak_f` at 1981): RDI the lanes, the block XORed into them. -/
def kP : Cut2 := pwCut 1981 1982 (kRegs ++ [(.rdi, .ptr 9 1472)]) bC.words

/-- **After the loop's call** (1982): the lanes permuted. -/
def kC : Cut2 := pwCut 1982 0 kRegs bC.words

/-- The edge to the call: the return address's slot, the rate's lanes XORed with the block's
words. -/
def σbk : List (Nat × Sym) := (64, .bin .sub .W64 (.var 40) (.lit 8)) ::
  (List.range 17).map fun q => (100 + q, .bin .xor .W64 (.var (100 + q)) (.load 10 (8 * q) 8))

/-- The call's results: the 25 lanes. -/
def resL : List (Nat × Nat × Nat) := (List.range 25).map fun q => (9, 1472 + 8 * q, 100 + q)

/-- The next block's ghosts: its offset and its base. -/
def σkb : List (Nat × Sym) :=
  [(72, .bin .add .W64 (.lit 136) (.var 72)), (73, .bin .add .W64 (.lit 136) (.var 73))]

/-- The lanes before block `b`'s permutation: the block XORed into the rate. -/
def preSt (m0 : MachineData) (i b : Nat) : LeanVM.Semantics.KeccakState :=
  xorRate (remSt m0 i b) (blockOf (input (dataB m0) (lenN m0) i) (b * rate))

section
variable [Kraken.Labels]

/-- The loop's facts across its call: the aligned frame and the return address's slot below it,
input `i`, `out` the digests before it, block `b` and its base (ghost 73). -/
def KBase (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (i b : Nat) : Prop :=
  d.df = false ∧ g 40 = alignedBase m0 ∧ g 64 = alignedBase m0 - BitVec.ofNat 64 8 ∧ InAt m0 g i ∧
    BytesAt d.dmem (reg m0 .r8) (remOut m0 i) ∧ 136 * (b + 1) ≤ lenN m0 ∧
    g 72 = BitVec.ofNat 64 (136 * b) ∧ g 73 = reg m0 .rdi + BitVec.ofNat 64 (i * lenN m0 + 136 * b)

/-- **Before the call**: the lanes `preSt`. -/
def KPP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i b, KBase m0 g d i b ∧ ∀ q < 25, g (100 + q) = laneAt (preSt m0 i b) q

/-- **After the call**: the lanes after `b + 1` blocks. -/
def KCP (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i b, KBase m0 g d i b ∧ ∀ q < 25, g (100 + q) = laneAt (remSt m0 i (b + 1)) q

end

/-- **A block absorbed**: `keccak_f` of the lanes before its permutation. -/
theorem remSt_succ (m0 : MachineData) (i b : Nat) :
    remSt m0 i (b + 1) = LeanVM.Semantics.keccakF1600 (preSt m0 i b) := by
  simp only [remSt, preSt, absorbBlocks, List.range_succ, List.foldl_append, List.foldl_cons,
    List.foldl_nil, absorb, keccakF_eq]

/-! ## The walks and their checks -/

set_option maxHeartbeats 0 in
sym_walk wBK := run code (jumpTable code) [1981] bC.i bC.S

set_option maxHeartbeats 0 in
sym_walk wKC := run code (jumpTable code) [] kP.i kP.S

set_option maxHeartbeats 0 in
sym_walk wKB := run code (jumpTable code) [1964, 1880] kC.i kC.S

theorem bk_ok : edgeOk2 σbk bC kP 10 wBK.S0 [(9, 0, 3136)] = true := by decide +kernel

theorem kc_ok : callOk2 [] [] resL kP kC 11 wKC.S0 [(10, 0, 8)] [(9, 1472, 1672)] [] = true := by
  decide +kernel

theorem kb_ok : edgeOk2 σkb kC bC 10 wKB.S0 [] = true := by decide +kernel

theorem kt_ok : edgeOk2 [] kC tC 10 wKB.S0 [] = true := by decide +kernel

theorem sv_bk_ne : ∀ j < 125, (j < 64 ∨ (64 < j ∧ j < 100) ∨ 117 ≤ j) → sv σbk j = .var j := by
  decide +kernel

theorem sv_bk_64 : sv σbk 64 = .bin .sub .W64 (.var 40) (.lit 8) := by decide +kernel

theorem sv_bk_lane : ∀ q < 17,
    sv σbk (100 + q) = .bin .xor .W64 (.var (100 + q)) (.load 10 (8 * q) 8) := by decide +kernel

theorem sv_kb_ne : ∀ j < 125, j ≠ 72 → j ≠ 73 → sv σkb j = .var j := by decide +kernel

theorem sv_kb : sv σkb 72 = .bin .add .W64 (.lit 136) (.var 72) ∧
    sv σkb 73 = .bin .add .W64 (.lit 136) (.var 73) := by decide +kernel

theorem find_resL_lane : ∀ q < 25,
    resL.find? (fun p => p.2.2 == 100 + q) = some (9, 1472 + 8 * q, 100 + q) := by decide +kernel


theorem kc_regs : wKC.S0.reg .rdi = some (.ptr 9 1472) ∧ wKC.S0.reg .rsp = some (.ptr 9 (-8)) := by
  decide +kernel

theorem bC_dirty : ∀ q ∈ bC.dirty, q.1 ≠ 10 ∧ q.1 ∉ bC.ro ∧ q.2.2 ≤ sizeAt bC.toCut q.1 := by
  decide +kernel

/-! ## The model and the lanes' bytes -/

theorem find_resL_none {j : Nat} (hj : j < 100 ∨ 125 ≤ j) :
    resL.find? (fun p => p.2.2 == j) = none := by
  rw [List.find?_eq_none]
  intro x hx
  simp only [resL, List.mem_map, List.mem_range] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  simp only [beq_iff_eq]
  omega

theorem gC_lane [Kraken.Labels] {E : Env} {d : MachineData} {q : Nat} (hq : q < 25) :
    gC [] [] resL E d (100 + q) = word d.dmem (E.base 9 + BitVec.ofNat 64 (1472 + 8 * q)) := by
  simp only [gC, List.find?_nil, find_resL_lane q hq]

theorem gC_other [Kraken.Labels] {E : Env} {d : MachineData} {j : Nat} (hj : j < 100 ∨ 125 ≤ j) :
    gC [] [] resL E d j = E.vars j := by
  simp only [gC, List.find?_nil, find_resL_none hj]
  rfl

/-- Lane `q` of a block XORed into the rate. -/
theorem laneAt_xorRate (s : LeanVM.Semantics.KeccakState) (blk : Vector UInt64 17) {q : Nat}
    (hq : q < 25) :
    laneAt (xorRate s blk) q = if h : q < 17 then laneAt s q ^^^ (blk[q]'h).toBitVec else laneAt s q := by
  simp only [laneAt, xorRate, Vector.getElem?_ofFn, hq, ↓reduceDIte, Option.getD_some]
  split
  · simp [UInt64.toBitVec_xor, hq]
  · simp [hq]

/-- Lane `q` before block `b`'s permutation: the block's word XORed into the rate. -/
theorem laneAt_preSt (m0 : MachineData) (i b : Nat) {q : Nat} (hq : q < 25) :
    laneAt (preSt m0 i b) q = if q < 17 then laneAt (remSt m0 i b) q ^^^
      (fromLeBytes (input (dataB m0) (lenN m0) i) (136 * b + 8 * q)).toBitVec
    else laneAt (remSt m0 i b) q := by
  unfold preSt
  rw [laneAt_xorRate _ _ hq]
  split
  · simp [blockOf, Nat.mul_comm b, rate]
  · simp

/-- **The lanes read from 200 bytes** that hold `s`'s lanes' bytes are `s`. -/
theorem lanesOf_of_bytes {d : DataMem} {a : BitVec 64} {s : LeanVM.Semantics.KeccakState}
    (h : ∀ q < 25, ∀ t < 8,
      d.get? (a + BitVec.ofNat 64 (8 * q + t)) = some (byteOf (laneAt s q) t)) :
    lanesOf (NativeRustcX64.bytesOf d a 200) = s := by
  refine Vector.ext fun q hq => ?_
  simp only [lanesOf, Vector.getElem_ofFn]
  rw [littleEndianLane_eq, show (laneOf fun k => (NativeRustcX64.bytesOf d a 200).getD (8 * q + k) 0) =
      laneOf fun k => byteOf (laneAt s q) k from laneOf_congr fun k hk => by
    rw [List.getD_eq_getElem?_getD]
    simp only [NativeRustcX64.bytesOf, List.getElem?_map, List.getElem?_range (show 8 * q + k < 200 by omega),
      Option.map_some, Option.getD_some]
    rw [h q hq k hk]
    rfl, ← laneOf_load]
  have hb := ofBytes_byteOf (laneAt s q) 0 8
  simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at hb
  rw [hb, BitVec.ofInt_natCast, Nat.mod_eq_of_lt (laneAt s q).isLt, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]
  simp [laneAt, hq]

theorem length_lanesBytes (s : LeanVM.Semantics.KeccakState) :
    (ProverAsm.Statement.Transcript.lanesBytes s).length = 200 := by
  simp [ProverAsm.Statement.Transcript.lanesBytes, LeanVM.Protocol.KeccakHash.wordBytes]

/-- **A lane of 200 bytes** holding `s`'s lanes' bytes. -/
theorem word_lanes {d : DataMem} {a : BitVec 64} {s : LeanVM.Semantics.KeccakState}
    (h : BytesAt d a (ProverAsm.Statement.Transcript.lanesBytes s)) {q : Nat} (hq : q < 25) :
    word d (a + BitVec.ofNat 64 (8 * q)) = laneAt s q := by
  have hget : ∀ t < 8, d.get? (a + BitVec.ofNat 64 (8 * q) + BitVec.ofNat 64 t) =
      some ((ProverAsm.Statement.Transcript.lanesBytes s).getD (8 * q + t) 0) := fun t ht => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (8 * q + t) (by rw [length_lanesBytes]; omega),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_lanesBytes]; omega)]
    rfl
  unfold word
  rw [loadInt_of_get? d _ 8 _ hget, Option.getD_some]
  have hl := laneOf_load fun t => (ProverAsm.Statement.Transcript.lanesBytes s).getD (8 * q + t) 0
  have hw : LeanVM.Protocol.KeccakHash.littleEndianLane (ProverAsm.Statement.Transcript.lanesBytes s) q = s.toList.getD q 0 :=
    Native.Keccak.Proof.littleEndianLane_wordsBytes s.toList q
  rw [← littleEndianLane_eq, hw] at hl
  have := congrArg UInt64.toBitVec hl
  simp only at this
  rw [this]
  simp [laneAt, hq]


/-! ## The frame's windows -/

section
variable [Host] {k S : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}

/-- A byte apart from `out`. -/
theorem not_outH (hpre : HashManyPre S m0) {a : BitVec 64}
    (h : a.toNat < (reg m0 .r8).toNat ∨ (reg m0 .r8).toNat + outLenN m0 ≤ a.toNat) : ¬outH m0 g a := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨-, honw, -⟩, -⟩ := hpre
  unfold NoWrap at honw
  unfold outH InRange
  rw [BitVec.toNat_sub]
  have := a.isLt
  unfold outLenN at h ⊢
  omega

/-- **A byte outside the entry's stack**, apart from `out` and data memory at the entry, is the
entry's, at a cut whose dirty ranges lie in the entry's stack. -/
theorem At2.get_outside (hpre : HashManyPre S m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st)
    (hd : ∀ a, InLim (A.envAt k g st.data) A.dirty a →
      (rspOf m0).toNat - hashManyStack S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat)
    {a : BitVec 64} (ha : a.toNat < (rspOf m0).toNat - hashManyStack S ∨ (rspOf m0).toNat + 8 ≤ a.toNat)
    (hH : ¬outH m0 g a) (h0 : (m0.dmem.get? a).isSome) : st.data.dmem.get? a = m0.dmem.get? a := by
  obtain ⟨hnR, -, hb1, hb2⟩ := stack_nums hpre
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · have := hd a h; omega
  · exact hH h
  · rw [out_iff hnR] at h; omega
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at h0
    cases h0

/-- The dirty ranges of a cut of the frame and the return address's slot lie in the entry's
stack. -/
theorem pw_window (hpre : HashManyPre S m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) (hArs : ∀ r < 11, A.rs[r]? = pwRs[r]?)
    (hAd : A.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)]) (h40 : g 40 = alignedBase m0)
    (h64 : g 64 = alignedBase m0 - BitVec.ofNat 64 8) (a : BitVec 64)
    (h : InLim (A.envAt k g st.data) A.dirty a) :
    (rspOf m0).toNat - hashManyStack S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  obtain ⟨hnR, -, hb1, hb2⟩ := stack_nums hpre
  have e8 : (alignedBase m0 - BitVec.ofNat 64 8).toNat = (alignedBase m0).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have r0 : (A.regions g)[0]? = some (g 17, 56) := by
    rw [Cut.regions_get, hArs 0 (by decide), pwRs_eq]; rfl
  have r9 : (A.regions g)[9]? = some (g 40, 3136) := by
    rw [Cut.regions_get, hArs 9 (by decide), pwRs_eq]; rfl
  have r10 : (A.regions g)[10]? = some (g 64, 8) := by
    rw [Cut.regions_get, hArs 10 (by decide), pwRs_eq]; rfl
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [hAd] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [show (A.envAt k g st.data).regions[0]? = some (g 17, 56) from r0] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have h17 := congrArg BitVec.toNat hA.fixed.base
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h17
    have := (g 17).isLt
    dsimp only at h1 h2
    omega
  · rw [show (A.envAt k g st.data).regions[9]? = some (g 40, 3136) from r9, h40] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    dsimp only at h1 h2
    omega
  · rw [show (A.envAt k g st.data).regions[10]? = some (g 64, 8) from r10, h64] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    dsimp only at h1 h2
    rw [e8] at h1 h2
    omega

/-! ## A call of `keccak_f` on the frame's lanes -/

/-- **A call of `keccak_f`** on the frame's lanes (offset `1472`), at a cut of the frame and the
return address's slot: after it, at `B`, the lanes' ghosts (`100` to `124`) those of
`keccakF1600 s`, the memory outside the frame and the callee's stack as before. -/
theorem kf_call {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hpre : HashManyPre S m0) {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {r : Nat}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) (hArs : A.rs = pwRs)
    (hAd : A.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)]) (hlab : A.labels = frameC.labels)
    (hbd : ∀ q ∈ frameC.bounds, q ∈ A.S.bounds) (hdf : st.data.df = false)
    (h40 : g 40 = alignedBase m0) (h64 : g 64 = alignedBase m0 - BitVec.ofNat 64 8)
    (hBrs : B.rs = pwRs) (hBd : B.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)])
    (hBb : B.bounds = frameC.bounds) (hBal : B.aliases = [(.ptr 9 (-8), 10, 0)]) (hBi : B.i = r)
    {S' : SState} (hm : Match (A.envAt k g st.data) S' st'.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st' (.call Keccak.keccakFSym r))
    (hrdi : S'.reg .rdi = some (.ptr 9 1472)) (hrsp : S'.reg .rsp = some (.ptr 9 (-8)))
    (hok : callOk2 [] [] resL A B 11 S' [(10, 0, 8)] [(9, 1472, 1672)] [] = true)
    {s : LeanVM.Semantics.KeccakState}
    (hst : ∀ q < 25, ∀ t < 8, st.data.dmem.get? (alignedBase m0 + BitVec.ofNat 64 (1472 + 8 * q + t)) =
      some (byteOf (laneAt s q) t))
    (hP' : ∀ d2 : MachineData, d2.df = false →
      (∀ q < 25, gC [] [] resL (A.envAt k g st.data) d2 (100 + q) =
        laneAt (LeanVM.Semantics.keccakF1600 s) q) →
      SameOutside st.data.dmem d2.dmem (fun a => (alignedBase m0).toNat - 288 ≤ a.toNat ∧
        a.toNat < (alignedBase m0).toNat + 3136) →
      P' (gC [] [] resL (A.envAt k g st.data) d2) d2)
    (hnn : NoNew m0 st.data) :
    Eventually tr (fun st2 =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) B P' g' st2 ∧ NoNew m0 st2.data) st' := by
  obtain ⟨hnR, hR8, hb1, hb2⟩ := stack_nums hpre
  have hn := hashManyStack_eq S
  have hK : Keccak.keccakFStack ≤ max Keccak.keccakFStack S := Nat.le_max_left _ _
  have hK280 : Keccak.keccakFStack = 280 := rfl
  have e8 : (alignedBase m0 - BitVec.ofNat 64 8).toNat = (alignedBase m0).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have eL : (alignedBase m0 + BitVec.ofNat 64 1472).toNat = (alignedBase m0).toNat + 1472 :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨-, r9, r10, -⟩ := pw_regions (c := A.toCut) hArs g
  have r9' : (A.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    rw [← h40]; exact r9
  have r10' : (A.envAt k g st.data).regions[10]? = some (alignedBase m0 - BitVec.ofNat 64 8, 8) := by
    rw [← h64]; exact r10
  have b9 : (A.envAt k g st.data).base 9 = alignedBase m0 := Env.base_eq r9'
  have hww := writes_of_call hok
  have hso01 := hm.sameOutside_within hA.wf hww
  have hk1 : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have h10 : ∀ a, InLim (A.envAt k g st.data) [(10, 0, 8)] a →
      (alignedBase m0).toNat - 8 ≤ a.toNat ∧ a.toNat < (alignedBase m0).toNat := by
    rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [List.mem_singleton] at hq
    subst hq
    rw [r10'] at hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    dsimp only at h1 h2
    rw [e8] at h1 h2
    omega
  have erdi : reg st'.data .rdi = alignedBase m0 + BitVec.ofNat 64 1472 := by
    show st'.data.regs.get64 .rdi = _
    rw [hm.regs _ _ hrdi]
    show (A.envAt k g st.data).base 9 + BitVec.ofInt 64 1472 = _
    rw [b9]; rfl
  have ersp : rspOf st'.data = alignedBase m0 - BitVec.ofNat 64 8 := by
    show st'.data.regs.get64 .rsp = _
    rw [hm.regs _ _ hrsp]
    show (A.envAt k g st.data).base 9 + BitVec.ofInt 64 (-8) = _
    rw [b9, show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg]
  have eS : (rspOf st'.data - BitVec.ofNat 64 Keccak.keccakFStack).toNat = (alignedBase m0).toNat - 288 := by
    rw [ersp, BitVec.toNat_sub, e8, BitVec.toNat_ofNat, hK280]; omega
  -- The lanes, as the call finds them.
  have hlane : ∀ q < 25, ∀ t < 8, st'.data.dmem.get? (alignedBase m0 + BitVec.ofNat 64 1472 +
      BitVec.ofNat 64 (8 * q + t)) = some (byteOf (laneAt s q) t) := by
    intro q hq t ht
    have ea : (alignedBase m0 + BitVec.ofNat 64 (1472 + 8 * q + t)).toNat =
        (alignedBase m0).toNat + (1472 + 8 * q + t) := toNat_add_ofNat _ _ (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc,
      hso01 _ fun h => by have := h10 _ h; rw [ea] at this; omega,
      show (A.envAt k g st.data).mem0 = st.data.dmem from rfl]
    exact hst q hq t ht
  have hs : lanesOf (NativeRustcX64.bytesOf st'.data.dmem (reg st'.data .rdi) 200) = s := by
    rw [erdi]; exact lanesOf_of_bytes hlane
  -- The round constants.
  have hpre' := hpre
  obtain ⟨-, -, htab, -, -, -, -, -, ⟨-, honw, -⟩, -, -, hot, -⟩ := hpre'
  obtain ⟨⟨hby, halT⟩, -, hnwT, hapT⟩ :=
    htab (Keccak.rcLabel, Keccak.rcBytes) (by simp [Keccak.hashManyTables])
  have hotT := hot (Keccak.rcLabel, Keccak.rcBytes) (by simp [Keccak.hashManyTables])
  dsimp only at hby hnwT hapT hotT halT
  have hlrc := len_rc
  have hT1 : (Kraken.label! Keccak.rcLabel).toBitVec.toNat + 192 ≤ (rspOf m0).toNat - hashManyStack S ∨
      (rspOf m0).toNat + 8 ≤ (Kraken.label! Keccak.rcLabel).toBitVec.toNat := by
    unfold Apart stackOf at hapT
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hlrc] at hapT
    omega
  have hT2 : (Kraken.label! Keccak.rcLabel).toBitVec.toNat + 192 ≤ 2 ^ 64 := by
    unfold NoWrap at hnwT; rw [hlrc] at hnwT; exact hnwT
  have hT3 : (reg m0 .r8).toNat + outLenN m0 ≤ (Kraken.label! Keccak.rcLabel).toBitVec.toNat ∨
      (Kraken.label! Keccak.rcLabel).toBitVec.toNat + 192 ≤ (reg m0 .r8).toNat := by
    unfold Apart at hotT; rw [hlrc] at hotT; exact hotT
  unfold NoWrap at honw
  have hwin := pw_window hpre hA (fun _ _ => by rw [hArs]) hAd h40 h64
  have htabS : ∀ i (hi : i < Keccak.rcBytes.length), st'.data.dmem.get?
      ((Kraken.label! Keccak.rcLabel).toBitVec + BitVec.ofNat 64 i) = some (Keccak.rcBytes[i]'hi) := by
    intro i hi
    have ea : ((Kraken.label! Keccak.rcLabel).toBitVec + BitVec.ofNat 64 i).toNat =
        (Kraken.label! Keccak.rcLabel).toBitVec.toNat + i := toNat_add_ofNat _ _ (by omega)
    rw [hso01 _ fun h => by have := h10 _ h; omega, show (A.envAt k g st.data).mem0 = st.data.dmem from rfl,
      At2.get_outside hpre hA hwin (by rw [ea]; omega)
      (not_outH hpre (by rw [ea]; omega)) (by rw [hby i hi]; rfl), hby i hi]
  -- `keccak_f`'s precondition.
  have hPc : Keccak.KeccakFPre st'.data := by
    refine ⟨hm.df.trans hdf, stack_ok hpre hk1 ersp hK, fun t ht => ?_, ?_, fun t ht => ?_⟩
    · simp only [Keccak.keccakFTables, List.mem_singleton] at ht
      subst ht
      refine ⟨⟨fun i hi => htabS i hi, halT⟩, fun i hi => by rw [htabS i hi]; rfl, hnwT, ?_⟩
      show _ ∨ _
      dsimp only
      unfold stackOf
      rw [eS, hlrc]
      omega
    · rw [erdi]
      refine ⟨fun i hi => hk1 _ (stack_byte hpre ?_ ?_), by unfold NoWrap; rw [eL]; omega, ?_⟩
      · rw [toNat_add_ofNat _ _ (by omega), eL]; omega
      · rw [toNat_add_ofNat _ _ (by omega), eL]; omega
      · unfold Apart stackOf
        rw [eL, eS]
        omega
    · simp only [Keccak.keccakFTables, List.mem_singleton] at ht
      subst ht
      show _ ∨ _
      dsimp only
      rw [erdi, eL, hlrc]
      omega
  have hPc' : Keccak.KeccakFPre st'.data ∧ (∀ q, Scalar.keccakFRd st'.data q → hashManyRd S m0 q) ∧
      ∀ q, Scalar.keccakFWr st'.data q → hashManyWr S m0 q := by
    have hst : ∀ q, InRange (stackOf st'.data Keccak.keccakFStack) (Keccak.keccakFStack + 8) q →
        hashManyWr S m0 q := fun q hq => callee_wr hpre ersp hK (Nat.le_refl _) hq
    have hl : ∀ q, InRange (reg st'.data .rdi) 200 q → hashManyWr S m0 q := fun q hq =>
      frame_wr hpre (o := 1472) (n := 200) (by decide) (by rw [erdi] at hq; exact hq)
    exact ⟨hPc, fun q hq => hq.elim (fun h => rd_of_wr (hst q h)) fun h => h.elim
      (fun h => rd_of_wr (hl q h)) rc_rd, fun q hq => hq.elim (hst q) (hl q)⟩
  have hW : ∀ x, InRange (reg st'.data .rdi) 200 x →
      InLim (A.envAt k g st.data) [(9, 1472, 1672)] x ∧
        (alignedBase m0).toNat + 1472 ≤ x.toNat ∧ x.toNat < (alignedBase m0).toNat + 1672 := by
    intro x hx
    rw [erdi] at hx
    have := inRange_toNat hx (by rw [eL]; omega)
    rw [eL] at this
    exact ⟨⟨(9, 1472, 1672), List.mem_singleton_self _, alignedBase m0, 3136, r9', by dsimp only; omega,
      by dsimp only; omega⟩, by omega, by omega⟩
  have hRc : ∀ x, InRange (stackOf st'.data Keccak.keccakFStack) Keccak.keccakFStack x →
      (alignedBase m0).toNat - 288 ≤ x.toNat ∧ x.toNat < (alignedBase m0).toNat - 8 := by
    intro x hx
    have := inRange_toNat hx (by unfold stackOf; rw [eS, hK280]; omega)
    unfold stackOf at this
    rw [eS, hK280] at this
    omega
  refine Eventually.monoR (At2.callR (l := Keccak.keccakFSym) (σ := []) (res := []) (resM := resL) (p := 11)
    (lim := [(10, 0, 8)]) (clim := [(9, 1472, 1672)]) (cp := [])
    (Rc := InRange (stackOf st'.data Keccak.keccakFStack) Keccak.keccakFStack)
    (P' := fun g d => P' g d ∧ NoNew m0 d) hA hm hpc hR.kf hPc' hBi hok fun st2 hq => ?_)
    fun st2 h => ⟨_, h.of_and⟩
  obtain ⟨hby2, ⟨hso, hsv⟩, hdf2⟩ := hq
  have hnn2 : NoNew m0 st2.data := (hnn.of_match hA.wf rfl hm).of_sameOutside hso fun a h => by
    have hb : (rspOf m0).toNat - hashManyStack S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
      rcases h with h | h
      · have := (hW a h).2; omega
      · have := hRc a h; omega
    exact hk1 a (stack_byte hpre hb.1 hb.2)
  -- The ghosts after the call.
  have hgk : ∀ j < 100, gC [] [] resL (A.envAt k g st.data) st2.data j = g j :=
    fun j hj => gC_other (.inl hj)
  have hreg : ∀ r < 11, (B.envAt k (gC [] [] resL (A.envAt k g st.data) st2.data)
      st2.data).regions[r]? = (A.envAt k g st.data).regions[r]? := by
    intro r hr
    show (B.regions _)[r]? = (A.regions g)[r]?
    rw [Cut.regions_get, Cut.regions_get, hArs, hBrs, pwRs_eq]
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ =>
      simp only [rsE, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some]
      rw [hgk _ (by omega)]
  have hbase : ∀ r < 11, (B.envAt k (gC [] [] resL (A.envAt k g st.data) st2.data)
      st2.data).base r = (A.envAt k g st.data).base r := fun r hr => by unfold Env.base; rw [hreg r hr]
  refine ⟨⟨fun a ha => hso a fun h => ha (h.elim (fun h => .inl (hW a h).1) fun h => .inr (.inl h)),
    fun a h => .inl ((out_iff hnR).mpr (by have := hRc a h; omega)),
    scratch_apart hpre hA hArs hlab h40 h64 (fun a h => ⟨by have := hRc a h; omega, (hRc a h).2⟩),
    hsv.2, fun q hq => hsv.1 q hq⟩,
    fun c (hc : c ∈ ([] : List (Nat × Nat × Nat))) => absurd hc List.not_mem_nil,
    fresh2_none (B := B) (p := 11) (by rw [hBrs, pwRs_eq]; decide), ?_, ?_, ?_, ?_, hnn2⟩
  · intro q hq
    rw [hBal, List.mem_singleton] at hq
    subst hq
    show Env.base _ 9 + BitVec.ofInt 64 (-8) = Env.base _ 10 + BitVec.ofInt 64 0
    rw [hbase 9 (by decide), hbase 10 (by decide), Env.base_eq r9', Env.base_eq r10',
      show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · intro q hq
    rw [hBb] at hq
    have h0 := hA.m.bounds _ _ (hbd q hq)
    simp only [frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [alignFact, Sym.eval] at h0 ⊢
    · rw [hbase 9 (by decide)]; exact h0
    · rw [hbase 3 (by decide)]; exact h0
    · rw [hbase 4 (by decide)]; exact h0
  · rintro a (⟨q, hq, b, sz, hbq, h1, h2⟩ | h)
    · simp only [hAd, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      have hq1 : q.1 < 11 := by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide
      have hd : ∀ q' ∈ B.dirty, q'.1 = q.1 → q'.2.1 ≤ q.2.1 → q.2.2 ≤ q'.2.2 →
          InLim (B.envAt k (gC [] [] resL (A.envAt k g st.data) st2.data) st2.data) B.dirty a :=
        fun q' hq' e1 e2 e3 => ⟨q', hq', b, sz, by rw [e1, hreg q.1 hq1]; exact hbq, by omega, by omega⟩
      refine .inl ?_
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact hd _ (by rw [hBd]; simp) rfl (Nat.le_refl _) (Nat.le_refl _)
      · exact hd (9, 0, 3136) (by rw [hBd]; simp) rfl (Nat.le_refl _) (Nat.le_refl _)
      · exact hd (10, 0, 8) (by rw [hBd]; simp) rfl (Nat.le_refl _) (Nat.le_refl _)
      · exact hd (10, 0, 8) (by rw [hBd]; simp) rfl (Nat.le_refl _) (Nat.le_refl _)
      · exact hd (9, 0, 3136) (by rw [hBd]; simp) rfl (by decide) (by decide)
    · exact .inr (.inl h)
  · refine hP' st2.data hdf2 (fun q hq => ?_) fun a ha =>
      (hso a fun h => ha (h.elim (fun h => by have := (hW a h).2; omega)
        fun h => by have := hRc a h; omega)).trans
      (hso01 a fun h => ha (by have := h10 a h; omega))
    rw [hs, erdi] at hby2
    rw [gC_lane hq, b9, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact word_lanes hby2 hq


/-- `out` is apart from the entry's stack. -/
theorem out_apart (hpre : HashManyPre S m0) {j : Nat} (hj : j < outLenN m0) :
    (reg m0 .r8 + BitVec.ofNat 64 j).toNat < (rspOf m0).toNat - hashManyStack S ∨
      (rspOf m0).toNat + 8 ≤ (reg m0 .r8 + BitVec.ofNat 64 j).toNat := by
  obtain ⟨-, ⟨hnR, -, -⟩, -, -, -, -, -, -, ⟨-, honw, hoap⟩, -⟩ := hpre
  unfold NoWrap at honw
  unfold Apart stackOf at hoap
  unfold outLenN at hj
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat] at hoap
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The lanes' bytes at a cut that knows the lanes' words. -/
theorem lanes_bytes {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) (hw : ∀ w ∈ remLanes, w ∈ A.words)
    (h9 : (A.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136))
    {s : LeanVM.Semantics.KeccakState} (hl : ∀ q < 25, g (100 + q) = laneAt s q) :
    ∀ q < 25, ∀ t < 8, st.data.dmem.get? (alignedBase m0 + BitVec.ofNat 64 (1472 + 8 * q + t)) =
      some (byteOf (laneAt s q) t) := by
  intro q hq t ht
  have := hA.m.known ⟨9, 1472 + 8 * q, 8, .var (100 + q)⟩
    (hw _ (List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩)) t ht
  rw [Env.base_eq h9] at this
  rw [← hl q hq]
  exact this

/-- **A leaf at a cut of the frame**, from a cut of the frame and the return address's slot, which
is outer memory. -/
theorem pw_frame (hpre : HashManyPre S m0) {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {S' : SState} (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st)
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B 10 S' lim = true)
    (hlim : ∀ a, InLim (A.envAt k g st.data) lim a → outH m0 g a)
    (hArs : ∀ r < 11, A.rs[r]? = pwRs[r]?)
    (hAd : A.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)])
    (h64 : g 64 = alignedBase m0 - BitVec.ofNat 64 8)
    (hbd : ∀ q ∈ frameC.bounds, q ∈ A.S.bounds) (hlow : ∀ j < 50, sv σ j = .var j)
    (hBrs : ∀ r < 10, B.rs[r]? = frameC.rs[r]?) (hBd : B.dirty = [(0, 0, 48), (9, 0, 3136)])
    (hBb : B.bounds = frameC.bounds)
    (hfr : Fresh2 m0 st'.data (Out S m0) B (gOf σ (A.envAt k g st.data)) 10)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out S m0) (outH m0) B P' (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hnR, -, hb1, hb2⟩ := stack_nums hpre
  have e8 : (alignedBase m0 - BitVec.ofNat 64 8).toNat = (alignedBase m0).toNat - 8 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hg : ∀ j < 50, gOf σ (A.envAt k g st.data) j = g j := fun j hj => by
    simp only [gOf, hlow j hj]; rfl
  have r10 : (A.regions g)[10]? = some (g 64, 8) := by
    rw [Cut.regions_get, hArs 10 (by decide), pwRs_eq]; rfl
  have hreg : ∀ r < 10, (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[r]? =
      (A.envAt k g st.data).regions[r]? := by
    intro r hr
    show (B.regions _)[r]? = (A.regions g)[r]?
    rw [Cut.regions_get, Cut.regions_get, hArs r (by omega), hBrs r hr, pwRs_eq, frameC_rs]
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
      simp only [rsE, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some]
      rw [hg _ (by decide)]
  refine hA.next_out (B := B) hm hpc hok hfr hal ?_ ?_ hP
  · intro q hq
    rw [hBb] at hq
    have h0 := hA.m.bounds _ _ (hbd q hq)
    simp only [frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [alignFact, Sym.eval] at h0 ⊢
    · rw [show (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 9 =
        (A.envAt k g st.data).base 9 by unfold Env.base; rw [hreg 9 (by decide)]]; exact h0
    · rw [show (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 3 =
        (A.envAt k g st.data).base 3 by unfold Env.base; rw [hreg 3 (by decide)]]; exact h0
    · rw [show (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base 4 =
        (A.envAt k g st.data).base 4 by unfold Env.base; rw [hreg 4 (by decide)]]; exact h0
  · rintro a (h | h)
    · rcases inLim_append.mp h with ⟨q, hq, b', sz, hb', h1, h2⟩ | h
      swap
      · exact .inr (.inl (hlim a h))
      rw [hAd] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact .inl ⟨(0, 0, 48), by simp [hBd], b', sz, by rw [hreg 0 (by decide)]; exact hb', h1, h2⟩
      · exact .inl ⟨(9, 0, 3136), by simp [hBd], b', sz, by rw [hreg 9 (by decide)]; exact hb', h1,
          h2⟩
      · rw [show (A.envAt k g st.data).regions[10]? = some (g 64, 8) from r10, h64] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        dsimp only at h1 h2
        rw [e8] at h1 h2
        exact .inr (.inr ((out_iff hnR).mpr ⟨by omega, by omega⟩))
    · exact .inr (.inl h)

/-- **A leaf at a cut of the frame and the return address's slot**, from a cut of the frame: the
slot, below the aligned frame (ghost 64), is the new region 10. -/
theorem to_pw (hpre : HashManyPre S m0) {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {S' : SState} (hA : At2 k m0 48 (Out S m0) (outH m0) A P g st) (h40 : g 40 = alignedBase m0)
    (hm : Match (A.envAt k g st.data) S' st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A B 10 S' [(9, 0, 3136)] = true)
    (hArs : ∀ r < 10, A.rs[r]? = frameC.rs[r]?) (hAd : A.dirty = [(0, 0, 48), (9, 0, 3136)])
    (hlab : A.labels = frameC.labels) (hbd : ∀ q ∈ frameC.bounds, q ∈ A.S.bounds)
    (hBrs : B.rs = pwRs) (hBd : B.dirty = [(0, 0, 48), (9, 0, 3136), (10, 0, 8)])
    (hBb : B.bounds = frameC.bounds) (hBal : B.aliases = [(.ptr 9 (-8), 10, 0)])
    (hBborn : B.born = [10]) (hlow : ∀ j < 50, sv σ j = .var j)
    (h64 : sv σ 64 = .bin .sub .W64 (.var 40) (.lit 8))
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out S m0) (outH m0) B P' (gOf σ (A.envAt k g st.data)) st' := by
  have hfg := frame_ghosts hA (fun r hr => (hArs r (by omega)).trans (by
    rw [frameC_rs, List.getElem?_append_left (by simp [rsE]; omega)])) hlab
  have hg : ∀ j < 50, gOf σ (A.envAt k g st.data) j = g j := fun j hj => by
    simp only [gOf, hlow j hj]; rfl
  have g64 : gOf σ (A.envAt k g st.data) 64 = alignedBase m0 - BitVec.ofNat 64 8 := by
    simp only [gOf, h64]
    show BinOp.apply .sub .W64 (g 40) (BitVec.ofNat 64 8) = _
    simp only [BinOp.apply, low_W64, ext_W64, h40]
  have h40' := (hg 40 (by decide)).trans h40
  have hk1 := hm.kept_ro hA.wf
  obtain ⟨-, b9, b10, -⟩ := pw_regions (c := B.toCut) hBrs (gOf σ (A.envAt k g st.data))
  have hsameR : ∀ r < 10, (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).regions[r]? =
      (A.envAt k g st.data).regions[r]? := by
    intro r hr
    show (B.regions _)[r]? = (A.regions g)[r]?
    rw [Cut.regions_get, Cut.regions_get, hArs r hr, hBrs, pwRs_eq, frameC_rs]
    match r, hr with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
      simp only [rsE, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some]
      rw [hg _ (by decide)]
  refine hA.next (B := B) hm hpc hok ?_ ?_ ?_ ?_ hP
  · refine fresh_ret hpre (hA.kept.trans hk1) hBrs hBborn
      (by rw [hg 17 (by decide)]; exact hA.fixed.base) h40' g64
      fun r hr0 hr9 b sz h => frame_buf hpre (pw_rsE hBrs) (fun j hj => ?_) hr0 hr9 h
    rw [hg j (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega)]
    exact hfg j hj
  · intro q hq
    rw [hBal, List.mem_singleton] at hq
    subst hq
    show Env.base _ 9 + BitVec.ofInt 64 (-8) = Env.base _ 10 + BitVec.ofInt 64 0
    rw [Env.base_eq b9, Env.base_eq b10, h40', g64,
      show BitVec.ofInt 64 (-8) = -BitVec.ofNat 64 8 by decide, ← BitVec.sub_eq_add_neg,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · intro q hq
    rw [hBb] at hq
    have h0 := hA.m.bounds _ _ (hbd q hq)
    have hsame : ∀ r < 10, (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base r =
        (A.envAt k g st.data).base r := fun r hr => by
      unfold Env.base; rw [hsameR r hr]
    simp only [frameC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp only [alignFact, Sym.eval] at h0 ⊢
    · rw [hsame 9 (by decide)]; exact h0
    · rw [hsame 3 (by decide)]; exact h0
    · rw [hsame 4 (by decide)]; exact h0
  · rintro a (h | h)
    · refine .inl (inLim_mono (fun q hq _ => ?_) h)
      rw [hAd, hBd] at *
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨by decide, hsameR 0 (by decide)⟩
      · exact ⟨by decide, hsameR 9 (by decide)⟩
      · exact ⟨by decide, hsameR 9 (by decide)⟩
    · exact .inr h

/-! ## The loop's steps -/

/-- **From the loop's head to its call**: block `b`'s words XORed into the lanes. -/
theorem bk_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) bC (BP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) kP (KPP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 70 = g 70 ∧ g' 72 = g 72) st := by
  obtain ⟨hdf, h40, i, b, hIn, hout, hb, h72, h73, hl⟩ := hA.p
  refine At2.walkR hR.lift hp hA (bC_in hpre hA h40 hIn.2.1 hb h73)
    wBK (allOf_retOk (by decide +kernel)) ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hg : ∀ j < 125, (j < 64 ∨ (64 < j ∧ j < 100) ∨ 117 ≤ j) →
      gOf σbk (bC.envAt k g st.data) j = g j := fun j hj h => by
    simp only [gOf, sv_bk_ne j hj h]; rfl
  have hso := hm.sameOutside_within hA.wf (writes_of_edge bk_ok)
  have hreg9 : (bC.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    show (bC.regions g)[9]? = _
    rw [Cut.regions_get]; simp [bC, frameC_rs, rsE, h40]
  have hr10 : (bC.regions g)[10]? = some (g 73, 136) := by
    rw [Cut.regions_get]; simp [bC, frameC_rs, rsE]
  have g64 : gOf σbk (bC.envAt k g st.data) 64 = alignedBase m0 - BitVec.ofNat 64 8 := by
    simp only [gOf, sv_bk_64]
    show BinOp.apply .sub .W64 (g 40) (BitVec.ofNat 64 8) = _
    simp only [BinOp.apply, low_W64, ext_W64, h40]
  refine .done _ ⟨_, to_pw (B := kP) hpre hA h40 hm hpc bk_ok
    (fun r hr => List.getElem?_append_left (by simp [frameC_rs, rsE]; omega)) rfl rfl
    (fun q hq => by simpa [bC, frameC, Cut2.S, init] using hq) rfl rfl rfl rfl rfl
    (fun j hj => sv_bk_ne j (by omega) (.inl (by omega))) sv_bk_64 ?_, hn.of_match hA.wf rfl hm,
    hg 70 (by decide) (.inr (.inl (by decide))), hg 72 (by decide) (.inr (.inl (by decide)))⟩
  obtain ⟨hi0, hi, h70, h71⟩ := hIn
  refine ⟨i, b, ⟨hm.df.trans hdf, (hg 40 (by decide) (.inl (by decide))).trans h40, g64,
    ⟨hi0, hi, (hg 70 (by decide) (.inr (.inl (by decide)))).trans h70,
      (hg 71 (by decide) (.inr (.inl (by decide)))).trans h71⟩,
    bytes_kept hso hout fun j hj => frame_not_out hpre hreg9 (by
      rw [remOut_length m0 hi0] at hj; unfold outLenN at hi ⊢; omega), hb,
    (hg 72 (by decide) (.inr (.inl (by decide)))).trans h72,
    (hg 73 (by decide) (.inr (.inl (by decide)))).trans h73⟩, fun q hq => ?_⟩
  rw [laneAt_preSt m0 i b hq]
  split
  · rename_i h17
    simp only [gOf, sv_bk_lane q h17]
    show BinOp.apply .xor .W64 (g (100 + q)) ((bC.envAt k g st.data).load 10 (8 * q) 8) = _
    rw [inputL_word hpre hA hi hr10 (by simp [bC]) bC_dirty h73 (by omega) (by omega), hl q hq]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rename_i h17
    rw [hg (100 + q) (by omega) (.inr (.inr (by omega)))]
    exact hl q hq

/-- **The loop's call**: `keccak_f` on the lanes, to after it. -/
theorem kp_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) kP (KPP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      ∃ g', At2 k m0 48 (Out S m0) (outH m0) kC (KCP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 70 = g 70 ∧ g' 72 = g 72) st := by
  obtain ⟨i, b, ⟨hdf, h40, h64, hIn, hout, hb, h72, h73⟩, hl⟩ := hA.p
  obtain ⟨-, r9, -, -⟩ := pw_regions (c := kP.toCut) rfl g
  have r9' : (kP.envAt k g st.data).regions[9]? = some (alignedBase m0, 3136) := by
    rw [← h40]; exact r9
  obtain ⟨hnR, -, hb1, hb2⟩ := stack_nums hpre
  refine At2.walkR hR.lift hp hA (in_slot hpre hA (X := []) rfl rfl (by decide) h40 h64
    fun _ _ h => by simp at h) wKC (allOf_retIs (c := kP) (by decide +kernel))
    ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  refine (kf_call (B := kC) (P' := fun g' d => KCP m0 g' d ∧ (g' 70 = g 70 ∧ g' 72 = g 72)) hR hpre
    hA rfl rfl rfl (fun q hq => hq) hdf h40 h64 rfl rfl rfl rfl rfl hm hpc kc_regs.1 kc_regs.2 kc_ok
    (lanes_bytes hA (fun w hw => List.mem_append_right _ hw) r9' hl)
    (fun d2 hdf2 hlanes hsame => ?_) hn).monoR fun _ ⟨g', h, hn'⟩ => ⟨g', h.of_and.1, hn', h.of_and.2⟩
  have hgk : ∀ j < 100, gC [] [] resL (kP.envAt k g st.data) d2 j = g j :=
    fun j hj => gC_other (.inl hj)
  obtain ⟨hi0, hi, h70, h71⟩ := hIn
  refine ⟨⟨i, b, ⟨hdf2, (hgk 40 (by decide)).trans h40, (hgk 64 (by decide)).trans h64,
    ⟨hi0, hi, (hgk 70 (by decide)).trans h70, (hgk 71 (by decide)).trans h71⟩,
    bytes_kept hsame hout fun j hj h => ?_, hb, (hgk 72 (by decide)).trans h72,
    (hgk 73 (by decide)).trans h73⟩, fun q hq => by rw [hlanes q hq, remSt_succ]⟩,
    hgk 70 (by decide), hgk 72 (by decide)⟩
  rw [remOut_length m0 hi0] at hj
  have := out_apart hpre (j := j) (by unfold outLenN at hi ⊢; omega)
  have hK : Keccak.keccakFStack ≤ max Keccak.keccakFStack S := Nat.le_max_left _ _
  have hK280 : Keccak.keccakFStack = 280 := rfl
  omega

/-- **After the loop's call**: to the next block's head while one is left, else to the tail's. -/
theorem kc_spec {tr : MachineState → (MachineState → Prop) → Prop} (hR : Run S m0 tr)
    (hp : Placed code k) (hpre : HashManyPre S m0)
    (hA : At2 k m0 48 (Out S m0) (outH m0) kC (KCP m0) g st) (hn : NoNew m0 st.data) :
    Eventually tr (fun st' =>
      (∃ g', At2 k m0 48 (Out S m0) (outH m0) bC (BP m0) g' st' ∧ NoNew m0 st'.data ∧
        g' 70 = g 70 ∧ g' 72 = BitVec.ofNat 64 136 + g 72) ∨
        ∃ g', At2 k m0 48 (Out S m0) (outH m0) tC (TP m0) g' st' ∧ NoNew m0 st'.data ∧
          g' 70 = g 70) st := by
  obtain ⟨i, b, ⟨hdf, h40, h64, hIn, hout, hb, h72, h73⟩, hl⟩ := hA.p
  obtain ⟨hi0, hi, h70, h71⟩ := hIn
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, hdl, -⟩ := hpre'
  have h3 : (g 3).toNat = lenN m0 := by
    rw [show g 3 = m0.regs.get64 .rdx from hA.fixed.regs .rdx]; rfl
  have hl64 := (g 3).isLt
  rw [h3] at hl64
  have hil : i * lenN m0 + lenN m0 ≤ (reg m0 .rsi).toNat := by
    rw [hdl, show i * lenN m0 + lenN m0 = (i + 1) * lenN m0 by rw [Nat.succ_mul]]
    exact Nat.mul_le_mul_right _ (by unfold outLenN at hi; omega)
  have hblk : (blkS.eval (kC.envAt k g st.data)).toNat = 136 * (lenN m0 / 136) := by
    rw [blk_eval, show (kC.envAt k g st.data).vars = g from rfl, h3, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have h72n : (BinOp.apply .add .W64 (BitVec.ofNat 64 136) (g 72)).toNat = 136 * (b + 1) := by
    rw [h72]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine At2.walkR hR.lift hp hA (in_slot hpre hA (X := []) rfl rfl (by decide) h40 h64
    fun _ _ h => by simp at h) wKB (allOf_retOk (by decide +kernel)) ⟨?_, ?_, trivial⟩
  · -- Another whole block.
    rintro st' ⟨hm, hc, hpc⟩
    have h1 : (!(CmpOp.apply .eq .W64 (blkS.eval (kC.envAt k g st.data))
        (BinOp.apply .add .W64 (BitVec.ofNat 64 136) (g 72)))) = true := hc.1
    have hlt : 136 * (b + 2) ≤ lenN m0 := by
      by_contra hcon
      have : CmpOp.apply .eq .W64 (blkS.eval (kC.envAt k g st.data))
          (BinOp.apply .add .W64 (BitVec.ofNat 64 136) (g 72)) = true := by
        rw [eq_iff, hblk, h72n]; omega
      rw [this] at h1; cases h1
    have hso := hm.sameOutside_within hA.wf (writes_of_edge kb_ok)
    have hg : ∀ j < 125, j ≠ 72 → j ≠ 73 → gOf σkb (kC.envAt k g st.data) j = g j :=
      fun j hj e1 e2 => by simp only [gOf, sv_kb_ne j hj e1 e2]; rfl
    have g72 : gOf σkb (kC.envAt k g st.data) 72 = BitVec.ofNat 64 (136 * (b + 1)) := by
      simp only [gOf, sv_kb.1]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 136) (g 72) = _
      rw [h72]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, show 136 + 136 * b = 136 * (b + 1) by omega]
    have g73 : gOf σkb (kC.envAt k g st.data) 73 =
        reg m0 .rdi + BitVec.ofNat 64 (i * lenN m0 + 136 * (b + 1)) := by
      simp only [gOf, sv_kb.2]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 136) (g 73) = _
      rw [h73]
      exact ofNat_add_ofNat (by omega)
    refine .done _ (.inl ⟨_, pw_frame (B := bC) (σ := σkb) (P' := BP m0) hpre hA hm hpc kb_ok
      (fun a h => by obtain ⟨q, hq, -⟩ := h; cases hq) (fun _ _ => rfl) rfl
      h64 (fun q hq => hq) (fun j hj => sv_kb_ne j (by omega) (by omega) (by omega)) (fun r hr => ?_)
      rfl rfl ?_ ?_ ?_, hn.of_match hA.wf rfl hm, hg 70 (by decide) (by decide) (by decide), by
        simp only [gOf, sv_kb.1]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 136) (g 72) = _
        simp only [BinOp.apply, low_W64, ext_W64]⟩)
    · show (frameC.rs ++ [(73, 136)])[r]? = _
      rw [List.getElem?_append_left (by simp [frameC_rs, rsE]; omega)]
    · exact fresh_input hpre (hA.kept.trans (hm.kept_ro hA.wf)) (by decide) rfl rfl rfl
        (by rw [hg 17 (by decide) (by decide) (by decide)]; exact hA.fixed.base)
        (by rw [hg 40 (by decide) (by decide) (by decide)]; exact h40)
        (o := i * lenN m0 + 136 * (b + 1)) (by omega) g73
    · intro q hq
      simp only [bC, List.mem_singleton] at hq
      subst hq
      show (mkAdd64 (.var 71) (.var 72)).eval _ = Env.base _ 10 + BitVec.ofInt 64 128
      rw [eval_mkAdd64]
      show gOf σkb (kC.envAt k g st.data) 71 + gOf σkb (kC.envAt k g st.data) 72 = _
      rw [show Env.base (bC.envAt k (gOf σkb (kC.envAt k g st.data)) st'.data) 10 =
          gOf σkb (kC.envAt k g st.data) 73 from rfl, hg 71 (by decide) (by decide) (by decide), g72,
        g73, h71, show BitVec.ofInt 64 128 = BitVec.ofNat 64 128 from rfl, BitVec.add_assoc,
        BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show i * lenN m0 + 128 + 136 * (b + 1) = i * lenN m0 + 136 * (b + 1) + 128 by omega]
    · refine ⟨hm.df.trans hdf, (hg 40 (by decide) (by decide) (by decide)).trans h40, i, b + 1,
        ⟨hi0, hi, (hg 70 (by decide) (by decide) (by decide)).trans h70,
          (hg 71 (by decide) (by decide) (by decide)).trans h71⟩,
        bytes_kept hso hout (fun j hj h => by obtain ⟨q, hq, -⟩ := h; cases hq), by omega, g72, g73,
        fun q hq => ?_⟩
      rw [hg (100 + q) (by omega) (by omega) (by omega)]
      exact hl q hq
  · -- Every whole block absorbed: the tail.
    rintro st' ⟨hm, hc, hpc⟩
    have h1 : (!(CmpOp.apply .eq .W64 (blkS.eval (kC.envAt k g st.data))
        (BinOp.apply .add .W64 (BitVec.ofNat 64 136) (g 72)))) = false := hc.1
    simp only [Bool.not_eq_false'] at h1
    rw [eq_iff, hblk, h72n] at h1
    have hlen : lenN m0 / 136 = b + 1 := by omega
    have hso := hm.sameOutside_within hA.wf (writes_of_edge kt_ok)
    refine .done _ (.inr ⟨_, pw_frame (B := tC) (σ := []) (P' := TP m0) hpre hA hm hpc kt_ok
      (fun a h => by obtain ⟨q, hq, -⟩ := h; cases hq) (fun _ _ => rfl) rfl
      h64 (fun q hq => hq) (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fresh2_none (by decide))
      (fun q hq => by cases hq) ⟨hm.df.trans hdf, h40, i, ⟨hi0, hi, h70, h71⟩,
        bytes_kept hso hout (fun j hj h => by obtain ⟨q, hq, -⟩ := h; cases hq),
        fun q hq => by rw [hlen]; exact hl q hq⟩, hn.of_match hA.wf rfl hm, rfl⟩)

end

end

end ProverAsm.Keccak.X64.HashMany
