module

public import Bridge.NativeRustcX64.Code.Common.Hash.Names
public import Bridge.NativeRustcX64.Code.Common.KeccakF.Names

public import NativeRustcX64.Hasher.Bytes
public import NativeRustcX64.Hasher.HashExec
public import NativeRustcX64.Hasher.FinalizeInv
public import NativeRustc.Keccak.Buffer
public import Elf.X64.Got

/-!
# `keccak256::hash` (x86-64): where things are, what its states keep

From the entry state `m0` (output at `oAt m0`, input `input m0` of `nOf m0` bytes at `dAt m0`, RSP
`spAt m0`; the frame of 376 bytes at `frAt m0`, 368 below RSP): `HashPre`'s addresses as numbers
(`Geo`, `geo_of`); what the prologue leaves (`Pro`: the pushed registers in the frame, the state's
last 8 lanes zero); what every later state keeps between blocks (`Fr`: RSP at the frame's offset 8,
the output pointer in RBX, the length in R14, memory as after the prologue but in `ChgF` (the frame
below the pushed registers and `keccak_f`'s stack below it), every mapped byte); the input, the
round constants and the loader's slots stay as at the entry (`input_same`, `rc_same`,
`got_same`); `keccak_f` on the frame's state (`kf_pre`, `kf_chg`, `stateIn_kf`). The blocks'
places and labels (`hb<k>`, `lbl_entry`).
-/

namespace NativeRustcX64.Hasher.Hash

open NativeRustc NativeRustc.Keccak NativeRustcX64.Sym NativeRustcX64.Common.Hash
open NativeRustcX64.Hasher.Finalize (toNat_sub_ofNat' stackBelow_toNat)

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

/-- The input. -/
def input (m0 : MachineData) : List UInt8 := bytesOf m0.dmem (dAt m0) (nOf m0)

/-- The frame's byte `i` in `m`. -/
def frByte (m0 m : MachineData) (i : Nat) : UInt8 :=
  (m.dmem.get? (frAt m0 + BitVec.ofNat 64 i)).getD 0

/-- The state's bytes in `m`. -/
def stateIn (m0 m : MachineData) : List UInt8 := bytesOf m.dmem (frAt m0 + BitVec.ofNat 64 144) 200

/-- What the states after the prologue change: the frame below the pushed registers and
`keccak_f`'s stack below it. -/
def ChgF (m0 : MachineData) (p : BitVec 64) : Prop := InRange (frAt m0 - 288#64) 632 p

/-- What the prologue leaves: memory as at the entry but in the frame below the return address,
the callee-saved registers in their slots, the state's last 8 lanes zero. -/
structure Pro (m0 m1 : MachineData) : Prop where
  same : SameOutside m0.dmem m1.dmem (InRange (frAt m0) 368)
  slots : ∀ p ∈ slots, BytesAt m1.dmem (frAt m0 + BitVec.ofNat 64 p.1)
    ((List.range 8).map (byteOf (reg m0 p.2)))
  zero : ∀ j < 64, frByte m0 m1 (280 + j) = 0

/-- What every state between blocks after the prologue's `memset` keeps. -/
structure Fr (m0 m1 m : MachineData) : Prop where
  rsp : reg m .rsp = frAt m0 + 8#64
  rbx : reg m .rbx = oAt m0
  r14 : reg m .r14 = reg m0 .rdx
  saved : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg m r = reg m0 r
  same : SameOutside m1.dmem m.dmem (ChgF m0)
  kept : Kept m0.dmem m.dmem

/-- `HashPre`'s addresses as numbers. -/
structure Geo (m0 : MachineData) : Prop where
  n : nOf m0 < 136
  o : (oAt m0).toNat + 32 ≤ 2 ^ 64
  d : (dAt m0).toNat + nOf m0 ≤ 2 ^ 64
  s : 656 ≤ (spAt m0).toNat
  s8 : (spAt m0).toNat + 8 ≤ 2 ^ 64
  ds : (dAt m0).toNat + nOf m0 ≤ (spAt m0).toNat - 656 ∨ (spAt m0).toNat + 8 ≤ (dAt m0).toNat
  os : (oAt m0).toNat + 32 ≤ (spAt m0).toNat - 656 ∨ (spAt m0).toNat + 8 ≤ (oAt m0).toNat

/-- The round constants' place as numbers. -/
structure GeoRc [Kraken.Labels] (m0 : MachineData) : Prop where
  nw : rcAddr.toNat + 192 ≤ 2 ^ 64
  rs : rcAddr.toNat + 192 ≤ (spAt m0).toNat - 656 ∨ (spAt m0).toNat + 8 ≤ rcAddr.toNat

end

public section

theorem geo_of {m0 : MachineData} [Kraken.Labels] (hpre : HashPre m0) : Geo m0 := by
  obtain ⟨hn, ⟨hs, hs8, -⟩, -, -, hd, -, ho, hds, hos, -⟩ := hpre
  have hb : (stackBelow m0 hashStack).toNat = (rspOf m0).toNat - 656 := stackBelow_toNat hs
  have hu : hashStack = 656 := rfl
  unfold Apart at hds hos
  rw [hb, hu] at hds hos
  refine ⟨hn, ho, hd, hu ▸ hs, hs8, ?_, ?_⟩
  · exact hds.imp id fun h => by unfold dAt spAt; have := hu ▸ hs; omega
  · exact hos.imp id fun h => by unfold oAt spAt; have := hu ▸ hs; omega

theorem geoRc_of {m0 : MachineData} [Kraken.Labels] (hpre : HashPre m0) : GeoRc m0 := by
  obtain ⟨-, ⟨hs, -, -⟩, ⟨-, hnw, hrs⟩, -⟩ := hpre
  have hb : (stackBelow m0 hashStack).toNat = (rspOf m0).toNat - 656 := stackBelow_toNat hs
  have hu : hashStack = 656 := rfl
  unfold Apart at hrs
  rw [hb, hu] at hrs
  exact ⟨hnw, hrs.imp id fun h => by unfold spAt; have := hu ▸ hs; omega⟩

/-- The loader's slots at the entry. -/
theorem got_of {m0 : MachineData} [Kraken.Labels] (hpre : HashPre m0) :
    GotAt m0 hashStack [] ["memcpy", "memset"] :=
  hpre.2.2.2.2.2.2.2.2.2

theorem frAt_toNat {m0 : MachineData} (g : Geo m0) : (frAt m0).toNat = (spAt m0).toNat - 368 :=
  toNat_sub_ofNat' (by have := g.s; omega)

theorem frAt_add {m0 : MachineData} (g : Geo m0) {o : Nat} (ho : o < 376) :
    (frAt m0 + BitVec.ofNat 64 o).toNat = (frAt m0).toNat + o :=
  toNat_add_ofNat' (by rw [frAt_toNat g]; have := g.s8; omega)

theorem chgF_base {m0 : MachineData} (g : Geo m0) :
    (frAt m0 - 288#64).toNat = (spAt m0).toNat - 656 := by
  rw [toNat_sub_ofNat' (by rw [frAt_toNat g]; have := g.s; omega), frAt_toNat g]; omega

/-- What the states change, as numbers. -/
theorem chgF_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    ChgF m0 p ↔ (spAt m0).toNat - 656 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat - 24 := by
  unfold ChgF
  rw [inRange_iff (by rw [chgF_base g]; have := g.s8; omega), chgF_base g]
  have := g.s
  omega

/-- The frame's bytes below the pushed registers are in `ChgF`. -/
theorem chg_lo {m0 : MachineData} (g : Geo m0) {o n : Nat} (hn : o + n ≤ 344)
    {p : BitVec 64} (hp : (frAt m0).toNat + o ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + o + n) :
    ChgF m0 p := by
  rw [chgF_iff g]
  rw [frAt_toNat g] at hp
  have := g.s
  omega

/-- The frame, as numbers. -/
theorem frame_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    InRange (frAt m0) 368 p ↔ (spAt m0).toNat - 368 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat := by
  rw [inRange_iff (by rw [frAt_toNat g]; have := g.s8; omega), frAt_toNat g]
  have := g.s
  omega

/-- The frame is data memory at the entry. -/
theorem mapped_frame [Kraken.Labels] {m0 : MachineData} (hpre : HashPre m0) :
    Mapped m0.dmem (frAt m0) 376 := fun i hi => by
  have := hpre.2.1.2.2 (288 + i) (by show 288 + i < 656 + 8; omega)
  rwa [show rspOf m0 - BitVec.ofNat 64 hashStack + BitVec.ofNat 64 (288 + i) =
    frAt m0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, frAt, spAt]
      have := (rspOf m0).isLt
      show ((2 ^ 64 - 656 % 2 ^ 64 + (rspOf m0).toNat) % 2 ^ 64 + (288 + i) % 2 ^ 64) % 2 ^ 64 = _
      omega] at this

/-- **The input is as at the entry** in any state after the prologue. -/
theorem input_same {m0 m1 m : MachineData} (g : Geo m0) (hfr : SameOutside m1.dmem m.dmem (ChgF m0))
    (hpro : Pro m0 m1) {i : Nat} (hi : i < nOf m0) :
    m.dmem.get? (dAt m0 + BitVec.ofNat 64 i) = m0.dmem.get? (dAt m0 + BitVec.ofNat 64 i) := by
  have ht := toNat_add_ofNat' (a := dAt m0) (i := i) (by have := g.d; omega)
  rw [hfr _ (by rw [chgF_iff g, ht]; have := g.ds; omega),
    hpro.same _ (by rw [frame_iff g, ht]; have := g.ds; omega)]

/-- **The round constants** in any state that changed only `ChgF` after the prologue. -/
theorem rc_at {m0 m1 m : MachineData} [Kraken.Labels] (hpre : HashPre m0) (hpro : Pro m0 m1)
    (hs : SameOutside m1.dmem m.dmem (ChgF m0)) : BytesAt m.dmem rcAddr rcBytes := fun i hi => by
  have g := geo_of hpre
  have gr := geoRc_of hpre
  have hl : rcBytes.length = 192 := by
    rw [show rcBytes = Native.Keccak.wordsBytes LeanVM.Parameters.keccakRC from rfl,
      Native.Keccak.Proof.length_wordsBytes]
    rfl
  rw [hl] at hi
  have ht := toNat_add_ofNat' (a := rcAddr) (i := i) (by have := gr.nw; omega)
  rw [hs _ (by rw [chgF_iff g, ht]; have := gr.rs; omega),
    hpro.same _ (by rw [frame_iff g, ht]; have := gr.rs; omega)]
  exact hpre.2.2.1.1 i (by rw [hl]; exact hi)

/-- **The loader's slots are as at the entry** in any state after the prologue. -/
theorem got_same {m0 m1 m : MachineData} [Kraken.Labels] (hpre : HashPre m0)
    (hfr : SameOutside m1.dmem m.dmem (ChgF m0)) (hpro : Pro m0 m1)
    {l : Label} (hl : l ∈ ["memcpy", "memset"]) {i : Nat} (hi : i < 8) :
    m.dmem.get? (gotAddr l + BitVec.ofNat 64 i) = m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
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
  rw [hfr _ (by rw [chgF_iff g, ht]; omega), hpro.same _ (by rw [frame_iff g, ht]; omega)]

/-- The environment of the frame and a loader's slot is well formed. -/
theorem wf_got [Kraken.Labels] {m0 m : MachineData} (hpre : HashPre m0)
    (hk : Kept m0.dmem m.dmem) {l : Label} (hl : l ∈ ["memcpy", "memset"])
    {vs : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine m [(frAt m0, 376), (gotAddr l, 8)] vs ret).WF := by
  have g := geo_of hpre
  have hf := frAt_toNat g
  obtain ⟨_, hn, hs, _⟩ := (got_of hpre).1 l hl
  have hb := stackBelow_toNat g.s
  change Apart (gotAddr l) 8 (stackBelow m0 hashStack) (hashStack + 8) at hs
  change (stackBelow m0 hashStack).toNat = (spAt m0).toNat - 656 at hb
  unfold Apart at hs
  rw [hb] at hs
  change _ ≤ _ ∨ (spAt m0).toNat - 656 + (656 + 8) ≤ _ at hs
  have hs8 := g.s8
  refine Env.wf_of ⟨⟨fun i hi => hk _ (mapped_frame hpre i hi), ?_⟩,
    ⟨fun i hi => hk _ ((got_of hpre).mapped hl i hi), hn⟩, trivial⟩
    (List.pairwise_pair.mpr ?_)
  · change (frAt m0).toNat + 376 ≤ 2 ^ 64
    omega
  · change (frAt m0).toNat + 376 ≤ (gotAddr l).toNat ∨ (gotAddr l).toNat + 8 ≤ (frAt m0).toNat
    omega

/-- `Fr` after a block that keeps RSP, RBX, R14, RBP, R12 and R13 and writes in `ChgF`. -/
theorem Fr.after_block [Kraken.Labels] {m0 m1 m m' : MachineData}
    {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} {S S' : SState}
    (hf : Fr m0 m1 m) (hm₀ : Match (Env.ofMachine m rs vs ret) S m)
    (hm : Match (Env.ofMachine m rs vs ret) S' m') (hwf : (Env.ofMachine m rs vs ret).WF)
    (hregs : ∀ r ∈ [Reg64.rsp, .rbx, .r14, .rbp, .r12, .r13], ∃ v, S.reg r = some v ∧
      S'.reg r = some v)
    (hwr : ∀ p, Written (Env.ofMachine m rs vs ret) S' p → ChgF m0 p) : Fr m0 m1 m' := by
  have hr : ∀ r ∈ [Reg64.rsp, .rbx, .r14, .rbp, .r12, .r13], reg m' r = reg m r := fun r hr => by
    obtain ⟨v, h0, h1⟩ := hregs r hr
    exact Match.reg_eq hm₀ hm h0 h1
  exact ⟨by rw [hr .rsp (by simp)]; exact hf.rsp, by rw [hr .rbx (by simp)]; exact hf.rbx,
    by rw [hr .r14 (by simp)]; exact hf.r14,
    fun r h => by
      rw [hr r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with rfl | rfl | rfl <;> simp)]
      exact hf.saved r h,
    fun p hp => by rw [hm.get?_mem0 hwf fun h => hp (hwr p h)]; exact hf.same p hp,
    fun p hp => hm.kept hwf p (hf.kept p hp)⟩

/-- **`Fr` after a block ending in a call and the callee's return**: the block keeps RBX, R14,
RBP, R12 and R13 and leaves RSP at the frame's start, its writes and the callee's are in `ChgF`, and the callee
returns 8 above with the callee-saved registers kept. -/
theorem Fr.after_call [Kraken.Labels] {m0 m1 m : MachineData} {st st' : MachineState}
    {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hf : Fr m0 m1 m) (hm : Match (Env.ofMachine m rs vs ret) S st.data)
    (hwf : (Env.ofMachine m rs vs ret).WF) (hb : (Env.ofMachine m rs vs ret).base 0 = frAt m0)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hregs : ∀ r ∈ [Reg64.rbx, .r14, .rbp, .r12, .r13], S.reg r = some (.reg r))
    (hwr : ∀ p, Written (Env.ofMachine m rs vs ret) S p → ChgF m0 p)
    (hcall : rspOf st'.data = rspOf st.data + 8#64) (hsaved : Saved st.data st'.data)
    {R : BitVec 64 → Prop} (hsame : SameOutside st.data.dmem st'.data.dmem R)
    (hR : ∀ p, R p → ChgF m0 p) : Fr m0 m1 st'.data where
  rsp := by
    show rspOf st'.data = _
    rw [hcall]
    show st.data.regs.get64 .rsp + 8#64 = _
    rw [hm.regs .rsp _ hrsp]
    simp [Sym.eval, hb]
  rbx := by
    show st'.data.regs.get64 .rbx = _
    rw [hsaved.1 .rbx rfl, hm.regs .rbx _ (hregs .rbx (by simp))]
    exact hf.rbx
  r14 := by
    show st'.data.regs.get64 .r14 = _
    rw [hsaved.1 .r14 rfl, hm.regs .r14 _ (hregs .r14 (by simp))]
    exact hf.r14
  saved r h := by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> rfl
    show st'.data.regs.get64 r = _
    rw [hsaved.1 r hc, hm.regs r _ (hregs r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl <;> simp))]
    exact hf.saved r h
  same p hp := by
    rw [hsame p fun h => hp (hR p h), hm.get?_mem0 hwf fun h => hp (hwr p h)]
    exact hf.same p hp
  kept p hp := hsaved.2 p (hm.kept hwf p (hf.kept p hp))

/-- The bytes of `stateIn` are the frame's. -/
theorem getD_stateIn (m0 m : MachineData) {j : Nat} (hj : j < 200) :
    (stateIn m0 m).getD j 0 = frByte m0 m (144 + j) := by
  rw [stateIn, getD_bytesOf _ _ hj, add_ofNat_add]
  rfl

/-- `stateIn` from the frame's bytes. -/
theorem stateIn_eq {m0 m : MachineData} {A : List UInt8} (hA : A.length = 200)
    (h : ∀ j < 200, frByte m0 m (144 + j) = A.getD j 0) : stateIn m0 m = A :=
  ext_getD (by rw [stateIn, length_bytesOf, hA]) fun j hj => by
    rw [stateIn, length_bytesOf] at hj
    rw [getD_stateIn _ _ hj, h j hj]

/-- The stack below the frame is `hash`'s. -/
theorem frAt_sub (m0 : MachineData) (g : Geo m0) :
    frAt m0 - BitVec.ofNat 64 288 = rspOf m0 - BitVec.ofNat 64 hashStack := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_sub_ofNat' (by rw [frAt_toNat g]; have := g.s; omega), frAt_toNat g,
    toNat_sub_ofNat' (by have := g.s; exact this)]
  show (spAt m0).toNat - 368 - 288 = (spAt m0).toNat - 656
  omega

/-- **`keccak_f`'s precondition** on the frame's state, RSP at the frame's start. -/
theorem kf_pre [Kraken.Labels] {m0 st : MachineData} (hpre : HashPre m0) (hrsp : rspOf st = frAt m0)
    (hrdi : reg st .rdi = frAt m0 + BitVec.ofNat 64 144) (hk : Kept m0.dmem st.dmem)
    (hrc : BytesAt st.dmem rcAddr rcBytes) : KeccakFPre st := by
  have g := geo_of hpre
  have gr := geoRc_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hs8 := g.s8
  have hsb : stackBelow st 288 = rspOf m0 - BitVec.ofNat 64 hashStack := by
    rw [stackBelow, hrsp, frAt_sub m0 g]
  have hsbN : (rspOf m0 - BitVec.ofNat 64 hashStack).toNat = (spAt m0).toNat - 656 :=
    toNat_sub_ofNat' hs
  have hF := frAt_add g (o := 144) (by omega)
  simp only [KeccakFPre, keccakFStack]
  refine ⟨⟨?_, ?_, fun i hi => ?_⟩, ⟨hrc, gr.nw, ?_⟩, fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [hrsp, hf]; omega
  · rw [hrsp, hf]; omega
  · show (st.dmem.get? (stackBelow st 288 + _)).isSome
    rw [hsb]
    exact hk _ (hpre.2.1.2.2 i (by show i < 656 + 8; omega))
  · show _ + 192 ≤ (stackBelow st 288).toNat ∨ (stackBelow st 288).toNat + 296 ≤ _
    rw [hsb, hsbN]; have := gr.rs; omega
  · show (st.dmem.get? (reg st .rdi + _)).isSome
    rw [hrdi, add_ofNat_add]
    exact hk _ (mapped_frame hpre _ (by omega))
  · show (reg st .rdi).toNat + 200 ≤ _
    rw [hrdi, hF]; omega
  · show (reg st .rdi).toNat + 200 ≤ (stackBelow st 288).toNat ∨
      (stackBelow st 288).toNat + (288 + 8) ≤ (reg st .rdi).toNat
    rw [hrdi, hsb, hsbN, hF, hf]; omega
  · show (reg st .rdi).toNat + 200 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (reg st .rdi).toNat
    rw [hrdi, hF, hf]; have := gr.rs; omega

/-- What `keccak_f` changes on the frame's state is in `ChgF`. -/
theorem kf_chg {m0 st : MachineData} (g : Geo m0) (hrsp : rspOf st = frAt m0)
    (hrdi : reg st .rdi = frAt m0 + BitVec.ofNat 64 144) (p : BitVec 64)
    (h : InRange (reg st .rdi) 200 p ∨ InRange (stackBelow st keccakFStack) keccakFStack p) :
    ChgF m0 p := by
  have hs := g.s
  have hs8 := g.s8
  have hF := frAt_add g (o := 144) (by omega)
  rw [hrdi, show keccakFStack = 288 from rfl] at h
  rw [show stackBelow st 288 = rspOf m0 - BitVec.ofNat 64 hashStack by
    rw [stackBelow, hrsp, ← frAt_sub m0 g]] at h
  have hsbN : (rspOf m0 - BitVec.ofNat 64 hashStack).toNat = (spAt m0).toNat - 656 :=
    toNat_sub_ofNat' hs
  rcases h with h | h
  · rw [inRange_iff (by rw [hF, frAt_toNat g]; omega), hF] at h
    exact chg_lo g (o := 144) (n := 200) (by decide) h
  · rw [inRange_iff (by rw [hsbN]; omega), hsbN] at h
    rw [chgF_iff g]
    omega

/-- `stateIn` after `keccak_f` on it. -/
theorem stateIn_kf {m0 st st' : MachineData} (hrdi : reg st .rdi = frAt m0 + BitVec.ofNat 64 144)
    (h : BytesAt st'.dmem (reg st .rdi) (keccakF (bytesOf st.dmem (reg st .rdi) 200))) :
    stateIn m0 st' = keccakF (stateIn m0 st) := by
  rw [hrdi] at h
  have := bytesOf_of_bytesAt h
  rwa [keccakF, length_stateBytes, ← keccakF] at this

/-! ## Places -/

theorem b2_len : b2Offset + b2a.length + b2b.length = b3Offset := by
  rw [Nat.add_assoc, ← List.length_append, b2a, b2b, List.take_append_drop, b2_next]

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (by simp [b2])
theorem hb2ab (hp : Placed code k) : (b2a ++ b2b).IsInfixAt Host.prog (k + b2Offset) := by
  rw [b2a, b2b, List.take_append_drop]
  exact hb2 hp
theorem hb2a (hp : Placed code k) : b2a.IsInfixAt Host.prog (k + b2Offset) :=
  (List.IsInfixAt.append (hb2ab hp)).1
theorem hb2b (hp : Placed code k) : b2b.IsInfixAt Host.prog (k + (b2Offset + b2a.length)) :=
  (List.IsInfixAt.append (hb2ab hp)).2
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (List.cons_ne_nil _ _)

theorem lbl_entry (hp : Placed code k) : Kraken.Labels.label! entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label entry_at

end

end NativeRustcX64.Hasher.Hash
