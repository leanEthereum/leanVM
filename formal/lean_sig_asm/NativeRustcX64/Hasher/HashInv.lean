module

public import NativeRustcX64.Code.Common.Hash.Names

public import NativeRustcX64.Hasher.Bytes
public import NativeRustcX64.Hasher.HashExec
public import NativeRustcX64.Hasher.FinalizeInv
public import Elf.X64.Got

/-!
# `keccak256::hash` (x86-64): where things are, what its states keep

From the entry state `m0` (output at `oAt m0`, input at `dAt m0`, `nOf m0` bytes long, RSP
`spAt m0`; the frame of 376 bytes at `frAt m0`, 368 below RSP): `HashPre`'s addresses as numbers
(`Geo`, `geo_of`, `GeoRc`); what the prologue leaves (`Pro`); what every state after it keeps
(`Fr`: the callee-saved registers as after the prologue, memory as after it but in the frame's
first 344 bytes and `keccak_f`'s stack below them (`ChgF`), every mapped byte). The input and the
round constants stay as at the entry (`input_same`, `rc_same`), and so do the loader's slots
(`got_same`). The byte of the state after `b2b` (`b2b_byte`). The blocks' places and labels
(`hb<k>`, `lbl_entry`).
-/

namespace NativeRustcX64.Hasher.Hash

open NativeRustc NativeRustc.Keccak NativeRustcX64.Sym NativeRustcX64.Common.Hash

@[expose] public section

/-- The output's address at the entry. -/
def oAt (m : MachineData) : BitVec 64 := reg m .rdi
/-- The input's address at the entry. -/
def dAt (m : MachineData) : BitVec 64 := reg m .rsi
/-- The input's length at the entry. -/
def nOf (m : MachineData) : Nat := (reg m .rdx).toNat
/-- RSP at the entry. -/
def spAt (m : MachineData) : BitVec 64 := rspOf m
/-- The frame's address. -/
def frAt (m : MachineData) : BitVec 64 := spAt m - 368#64

/-- The input's bytes at the entry. -/
def input (m0 : MachineData) : List UInt8 := bytesOf m0.dmem (dAt m0) (nOf m0)

/-- The frame and the ordinary-memory slot the current block calls through. -/
def gotRegions [Labels] (m0 : MachineData) (l : Label) : List (BitVec 64 × Nat) :=
  [(frAt m0, 376), (gotAddr l, 8)]

/-- The frame's byte `i` in `m`. -/
def frByte (m0 m : MachineData) (i : Nat) : UInt8 :=
  (m.dmem.get? (frAt m0 + BitVec.ofNat 64 i)).getD 0

/-- What the states after the prologue change: the frame's first 344 bytes and the 288 bytes of
`keccak_f`'s stack below it. -/
def ChgF (m0 : MachineData) (p : BitVec 64) : Prop := InRange (frAt m0 - 288#64) 632 p

/-- The callee-saved registers. -/
def savedRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- What the prologue `b0` leaves (`m1`): memory as at the entry but in the frame below the return
address, the callee-saved registers in their slots, the output's address in RBX, the input's in
R15, its length in R14. -/
structure Pro (m0 m1 : MachineData) : Prop where
  same : SameOutside m0.dmem m1.dmem (InRange (frAt m0) 368)
  slots : ∀ p ∈ slots, BytesAt m1.dmem (frAt m0 + BitVec.ofNat 64 p.1)
    ((List.range 8).map (byteOf (reg m0 p.2)))
  rbx : reg m1 .rbx = oAt m0
  r14 : reg m1 .r14 = reg m0 .rdx
  r15 : reg m1 .r15 = dAt m0
  saved : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg m1 r = reg m0 r

/-- What every state between blocks after the prologue `m1` keeps. -/
structure Fr (m0 m1 m : MachineData) : Prop where
  regs : ∀ r ∈ savedRegs, reg m r = reg m1 r
  same : SameOutside m1.dmem m.dmem (ChgF m0)
  kept : Kept m0.dmem m.dmem

/-- `HashPre`'s addresses as numbers. -/
structure Geo (m0 : MachineData) : Prop where
  o : (oAt m0).toNat + 32 ≤ 2 ^ 64
  d : (dAt m0).toNat + nOf m0 ≤ 2 ^ 64
  n : nOf m0 < 136
  s : 656 ≤ (spAt m0).toNat
  s8 : (spAt m0).toNat + 8 ≤ 2 ^ 64
  ds : (dAt m0).toNat + nOf m0 ≤ (spAt m0).toNat - 656 ∨ (spAt m0).toNat + 8 ≤ (dAt m0).toNat
  os : (oAt m0).toNat + 32 ≤ (spAt m0).toNat - 656 ∨ (spAt m0).toNat + 8 ≤ (oAt m0).toNat

/-- The round constants' place as numbers. -/
structure GeoRc [Labels] (m0 : MachineData) : Prop where
  nw : rcAddr.toNat + 192 ≤ 2 ^ 64
  rs : rcAddr.toNat + 192 ≤ (spAt m0).toNat - 656 ∨ (spAt m0).toNat + 8 ≤ rcAddr.toNat
  ro : (oAt m0).toNat + 32 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (oAt m0).toNat

end

public section

open NativeRustcX64.Hasher.Finalize (stackBelow_toNat toNat_sub_ofNat')

theorem hashStack_eq : hashStack = 656 := rfl

theorem geo_of {m0 : MachineData} [Labels] (hpre : HashPre m0) : Geo m0 := by
  obtain ⟨⟨hs, hs8, -⟩, -, hn, -, hd, -, ho, -, hds, hos, -, -⟩ := hpre
  have hb : (stackBelow m0 hashStack).toNat = (rspOf m0).toNat - 656 := stackBelow_toNat hs
  unfold Apart at hds hos
  rw [hb, hashStack_eq] at hds hos
  rw [hashStack_eq] at hs
  refine ⟨ho, hd, hn, hs, hs8, ?_, ?_⟩
  · exact hds.imp id fun h => by unfold dAt spAt; omega
  · exact hos.imp id fun h => by unfold oAt spAt; omega

theorem geoRc_of {m0 : MachineData} [Labels] (hpre : HashPre m0) : GeoRc m0 := by
  obtain ⟨⟨hs, -, -⟩, ⟨-, hnw, hrs⟩, -, -, -, -, -, -, -, -, hor, -⟩ := hpre
  have hb : (stackBelow m0 hashStack).toNat = (rspOf m0).toNat - 656 := stackBelow_toNat hs
  unfold Apart at hrs hor
  rw [hb, hashStack_eq] at hrs
  rw [hashStack_eq] at hs
  refine ⟨hnw, ?_, hor⟩
  exact hrs.imp id fun h => by unfold spAt; omega

/-- The loader assumptions at the entry. -/
theorem got_of {m0 : MachineData} [Labels] (hpre : HashPre m0) :
    GotAt m0 hashStack [(oAt m0, 32)] ["memcpy", "memset"] :=
  hpre.2.2.2.2.2.2.2.2.2.2.2

theorem frAt_toNat {m0 : MachineData} (g : Geo m0) : (frAt m0).toNat = (spAt m0).toNat - 368 :=
  toNat_sub_ofNat' (by have := g.s; omega)

theorem chg_base {m0 : MachineData} (g : Geo m0) :
    (frAt m0 - 288#64).toNat = (spAt m0).toNat - 656 := by
  rw [toNat_sub_ofNat' (by rw [frAt_toNat g]; have := g.s; omega), frAt_toNat g]
  omega

/-- What the states change, as numbers. -/
theorem chgF_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    ChgF m0 p ↔ (spAt m0).toNat - 656 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat - 24 := by
  unfold ChgF
  rw [inRange_iff (by rw [chg_base g]; have := g.s8; omega), chg_base g]
  have := g.s
  omega

/-- The frame's first 344 bytes are in `ChgF`. -/
theorem chg_of_frame {m0 : MachineData} (g : Geo m0) {o n : Nat} (hn : o + n ≤ 344)
    {p : BitVec 64} (hp : (frAt m0).toNat + o ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + o + n) :
    ChgF m0 p := by
  rw [chgF_iff g]
  rw [frAt_toNat g] at hp
  have := g.s
  omega

/-- The frame below the return address, as numbers. -/
theorem frame_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    InRange (frAt m0) 368 p ↔ (spAt m0).toNat - 368 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat := by
  rw [inRange_iff (by rw [frAt_toNat g]; have := g.s8; omega), frAt_toNat g]
  have := g.s
  omega

theorem frame_top {s : BitVec 64} {i : Nat} :
    s - 368#64 + BitVec.ofNat 64 (368 + i) = s + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := s.isLt
  omega

theorem stack_frame {s : BitVec 64} {i : Nat} :
    s - BitVec.ofNat 64 656 + BitVec.ofNat 64 (288 + i) = s - 368#64 + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := s.isLt
  omega

/-- The frame is data memory at the entry. -/
theorem mapped_frame [Labels] {m0 : MachineData} (hpre : HashPre m0) :
    Mapped m0.dmem (frAt m0) 376 := fun i hi => by
  have := hpre.1.2.2 (288 + i) (by show 288 + i < 656 + 8; omega)
  rwa [show rspOf m0 - BitVec.ofNat 64 hashStack + BitVec.ofNat 64 (288 + i) =
    frAt m0 + BitVec.ofNat 64 i from stack_frame] at this

/-- A memory-call block's frame and loader slot. -/
theorem wf_got [Labels] {m0 m : MachineData} (hpre : HashPre m0)
    (hk : Kept m0.dmem m.dmem) {l : Label} (hl : l ∈ ["memcpy", "memset"])
    {vs : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine m (gotRegions m0 l) vs ret).WF := by
  have g := geo_of hpre
  have hs0 := g.s
  have hs8 := g.s8
  have hf := frAt_toNat g
  obtain ⟨_, hn, hs, _⟩ := (got_of hpre).1 l hl
  have hb := stackBelow_toNat g.s
  change Apart (gotAddr l) 8 (stackBelow m0 hashStack) (hashStack + 8) at hs
  change (stackBelow m0 hashStack).toNat = (spAt m0).toNat - 656 at hb
  unfold Apart at hs
  rw [hb] at hs
  change _ ≤ _ ∨ (spAt m0).toNat - 656 + (656 + 8) ≤ _ at hs
  have hfg : Apart (frAt m0) 376 (gotAddr l) 8 := by
    unfold Apart
    rw [hf]
    omega
  refine Env.wf_of ⟨⟨fun i hi => hk _ (mapped_frame hpre i hi), ?_⟩,
    ⟨fun i hi => hk _ ((got_of hpre).mapped hl i hi), hn⟩, trivial⟩
    (List.pairwise_pair.mpr hfg)
  change (frAt m0).toNat + 376 ≤ 2 ^ 64
  rw [hf]
  omega

/-- **The input is as at the entry** in any state after the prologue. -/
theorem input_same {m0 m1 m : MachineData} (g : Geo m0) (hfr : Fr m0 m1 m) (hpro : Pro m0 m1)
    {i : Nat} (hi : i < nOf m0) :
    m.dmem.get? (dAt m0 + BitVec.ofNat 64 i) = m0.dmem.get? (dAt m0 + BitVec.ofNat 64 i) := by
  have ht := toNat_add_ofNat' (a := dAt m0) (i := i) (by have := g.d; omega)
  rw [hfr.same _ (by rw [chgF_iff g, ht]; have := g.ds; omega),
    hpro.same _ (by rw [frame_iff g, ht]; have := g.ds; omega)]

/-- **The round constants are as at the entry** in any state after the prologue. -/
theorem rc_same {m0 m1 m : MachineData} [Labels] (g : Geo m0) (gr : GeoRc m0)
    (hfr : Fr m0 m1 m) (hpro : Pro m0 m1) {i : Nat} (hi : i < 192) :
    m.dmem.get? (rcAddr + BitVec.ofNat 64 i) = m0.dmem.get? (rcAddr + BitVec.ofNat 64 i) := by
  have ht := toNat_add_ofNat' (a := rcAddr) (i := i) (by have := gr.nw; omega)
  rw [hfr.same _ (by rw [chgF_iff g, ht]; have := gr.rs; omega),
    hpro.same _ (by rw [frame_iff g, ht]; have := gr.rs; omega)]

/-- **The loader's slots are as at the entry** in any state after the prologue. -/
theorem got_same {m0 m1 m : MachineData} [Labels] (hpre : HashPre m0) (hfr : Fr m0 m1 m)
    (hpro : Pro m0 m1) {l : Label} (hl : l ∈ ["memcpy", "memset"]) {i : Nat} (hi : i < 8) :
    m.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
  have g := geo_of hpre
  obtain ⟨_, hn, hs, _⟩ := (got_of hpre).1 l hl
  have hb := stackBelow_toNat g.s
  change Apart (gotAddr l) 8 (stackBelow m0 hashStack) (hashStack + 8) at hs
  change (stackBelow m0 hashStack).toNat = (spAt m0).toNat - 656 at hb
  unfold Apart at hs
  rw [hb] at hs
  change _ ≤ _ ∨ (spAt m0).toNat - 656 + (656 + 8) ≤ _ at hs
  have ht := toNat_add_ofNat' (a := gotAddr l) (i := i) (by
    change (gotAddr l).toNat + 8 ≤ 2 ^ 64 at hn
    omega)
  have hs0 := g.s
  rw [hfr.same _ (by rw [chgF_iff g, ht]; omega), hpro.same _ (by rw [frame_iff g, ht]; omega)]

/-- `Fr` right after the prologue. -/
theorem Fr.init {m0 m1 : MachineData} (hk : Kept m0.dmem m1.dmem) : Fr m0 m1 m1 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, hk⟩

/-- **`Fr` after a callee's return**: the callee keeps the callee-saved registers and writes in
`ChgF`. -/
theorem Fr.call {m0 m1 m m' : MachineData} (hf : Fr m0 m1 m) (hsaved : Saved m m')
    {R : BitVec 64 → Prop} (hsame : SameOutside m.dmem m'.dmem R) (hR : ∀ p, R p → ChgF m0 p) :
    Fr m0 m1 m' where
  regs r hr := by
    have hc : calleeSaved r = true := by
      simp only [savedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    show m'.regs.get64 r = _
    rw [hsaved.1 r hc]
    exact hf.regs r hr
  same p hp := by rw [hsame p fun h => hp (hR p h)]; exact hf.same p hp
  kept p hp := hsaved.2 p (hf.kept p hp)

/-- **`Fr` after a block** that keeps the callee-saved registers and writes in `ChgF`. -/
theorem Fr.block [Labels] {m0 m1 m m' : MachineData}
    {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hf : Fr m0 m1 m) (hm : Match (Env.ofMachine m rs vs ret) S m')
    (hwf : (Env.ofMachine m rs vs ret).WF) (hregs : ∀ r ∈ savedRegs, S.reg r = some (.reg r))
    (hwr : ∀ p, Written (Env.ofMachine m rs vs ret) S p → ChgF m0 p) : Fr m0 m1 m' where
  regs r hr := (Match.reg_atom hm (hregs r hr)).trans (hf.regs r hr)
  same p hp := by rw [hm.get?_mem0 hwf fun h => hp (hwr p h)]; exact hf.same p hp
  kept p hp := hm.kept hwf p (hf.kept p hp)

/-! ## The state after `b2b` -/

/-- The writes `[padW]` give byte `j` of the frame. -/
theorem findWrite_padW (j : Nat) : findWrite 0 j [padW] =
    if j = 143 then some (padW.v, 0) else none := by
  by_cases h : j = 143
  · subst h; rfl
  · simp only [findWrite, padW, h, ↓reduceIte]
    rw [ite_neg' (by omega)]

section
variable [Labels]

/-- **A byte of the state after `b2b`**, from the frame's bytes before it: the block's, with
`PAD_LAST`, in the rate; as before in the capacity. -/
theorem b2b_byte {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {fr : BitVec 64} (hr : env.regions[0]? = some (fr, 376)) (hS : S.mem = hashMem) {j : Nat}
    (hj : j < 200) :
    (m.dmem.get? (fr + BitVec.ofNat 64 (144 + j))).getD 0 =
      if j < 136 then
        (env.mem0.get? (fr + BitVec.ofNat 64 (8 + j))).getD 0 ^^^ (if j = 135 then 0x80 else 0)
      else (env.mem0.get? (fr + BitVec.ofNat 64 (144 + j))).getD 0 := by
  have hb : env.base 0 = fr := Env.base_eq hr
  rw [hm.mem 0 fr 376 hr (144 + j) (by omega), hS]
  unfold memByte
  rw [findWrite_hashMem j hj]
  by_cases h1 : j < 128
  · rw [ite_pos' h1, ite_pos' (by omega)]
    simp only [Option.getD_some, laneW, Sym.eval]
    rw [byteOf_load (by omega) (by omega), hb, show 8 + 8 * (j / 8) + j % 8 = 8 + j by omega,
      ite_neg' (by omega), UInt8.xor_zero]
  · rw [ite_neg' h1]
    by_cases h2 : j < 136
    · rw [ite_pos' h2, ite_pos' h2]
      simp only [Option.getD_some, lane16]
      rw [eval_assemble hb, Finalize.byteOf_ofNat_ofBytes _ (by simp)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
        (show j - 128 < 8 by omega), Option.map_some, Option.getD_some]
      have hmb := memByte_eq (ws := [padW]) hwf hr (j := 136 + (j - 128)) (by omega)
      unfold memByte at hmb
      rw [findWrite_padW] at hmb
      by_cases h3 : j = 135
      · subst h3
        rw [ite_pos' rfl] at hmb
        simp only [Option.some.injEq] at hmb
        rw [← hmb, ite_pos' rfl]
        simp only [padW, Sym.eval]
        rw [Finalize.byteOf_xorW8, byteOf_load (by omega) (by omega), hb]
        rfl
      · rw [ite_neg' (by omega)] at hmb
        rw [ite_neg' h3, UInt8.xor_zero, show 136 + (j - 128) = 8 + j by omega] at *
        have : (env.mem0.get? (fr + BitVec.ofNat 64 (8 + j))).isSome :=
          hwf.mapped 0 fr 376 hr (8 + j) (by omega)
        revert hmb this
        cases env.mem0.get? (fr + BitVec.ofNat 64 (8 + j)) <;> simp
        exact fun h => h.symm
    · rw [ite_neg' h2, ite_neg' h2]

end

/-! ## Places -/

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (by simp [b0])
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (by simp [b1])
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (by simp [b2])
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (by simp [b3])
theorem hb2ab (hp : Placed code k) : (b2a ++ b2b).IsInfixAt Host.prog (k + b2Offset) := by
  rw [b2a, b2b, List.take_append_drop]
  exact hb2 hp
theorem hb2a (hp : Placed code k) : b2a.IsInfixAt Host.prog (k + b2Offset) :=
  (List.IsInfixAt.append (hb2ab hp)).1
theorem hb2b (hp : Placed code k) : b2b.IsInfixAt Host.prog (k + (b2Offset + b2a.length)) :=
  (List.IsInfixAt.append (hb2ab hp)).2

theorem lbl_entry (hp : Placed code k) : Labels.label entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label entry_at

end

end NativeRustcX64.Hasher.Hash
