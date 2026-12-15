module

public import NativeRustcProverX64.Transcript.Proof.NewExec
public import NativeRustcProverX64.Transcript.Proof.Frame
public import NativeRustcX64.Hasher.Bytes
public import NativeRustcX64.Hasher.FinalizeInv
public import Elf.X64.Got

/-!
# `transcript_new` (x86-64): its contract, where things are, what its states keep

The contract (`NewPre`, `NewPost`): the state at RDI is written, the digests at RSI and RDX are
read, and the 240 bytes at RDI become a state of the sponge seeded with them.

From the entry state `m0` (the state at `fsAt m0`, the IV at `ivAt m0`, the public input at
`piAt m0`, RSP `spAt m0`; the frame of 344 bytes at `frAt m0`, 336 below RSP): `NewPre`'s
addresses as numbers (`Geo`, `geo_of`, `got_geo`); what the prologue leaves (`Pro`: the pushed
registers, the digests' copies and the zero tag in the frame); what every later state keeps
between blocks (`Fr`: RSP at the frame's offset 8, the state's pointer in RBX, memory as after the
prologue but in `ChgF` (the frame below the pushed registers but the tag, `keccak_f`'s stack below
it, the state at `fsAt m0`), every mapped byte); bytes outside the stack and the state stay as at
the entry (`same_entry`); `keccak_f` on the frame's lanes (`kf_pre`, `kf_chg`, `lanesIn_kf`). The
blocks' places and labels (`hb<k>`, `lbl_entry`).
-/

namespace NativeRustcProverX64.Transcript

open NativeRustc NativeRustcX64 ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.X64
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- `transcript_new`'s precondition: the state writable, the digests readable, the read-only
`memset` and `memcpy` GOT slots apart from the stack and the state. -/
def NewPre [Labels] (m : MachineData) : Prop :=
  let fs := reg m .rdi; let iv := reg m .rsi; let pi := reg m .rdx
  StackOk m newStackSize ∧ RcAt m newStackSize ∧ Mapped m.dmem fs 240 ∧ NoWrap fs 240 ∧
    Mapped m.dmem iv 32 ∧ NoWrap iv 32 ∧ Mapped m.dmem pi 32 ∧ NoWrap pi 32 ∧
    Apart fs 240 (stackBelow m newStackSize) (newStackSize + 8) ∧
    Apart iv 32 (stackBelow m newStackSize) (newStackSize + 8) ∧
    Apart pi 32 (stackBelow m newStackSize) (newStackSize + 8) ∧ Apart fs 240 rcAddr 192 ∧
    GotAt m newStackSize [(fs, 240)] ["memset", "memcpy"]

/-- `transcript_new`'s postcondition. -/
def NewPost (m m' : MachineData) : Prop :=
  let fs := reg m .rdi; let iv := reg m .rsi; let pi := reg m .rdx
  (∀ ivWords inputWords : Digest256, bytesOf m.dmem iv 32 = digestBytes ivWords →
      bytesOf m.dmem pi 32 = digestBytes inputWords →
      StateBytes (bytesOf m'.dmem fs 240) (seeded ivWords inputWords)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange fs 240 p ∨ InRange (stackBelow m newStackSize)
      newStackSize p) ∧ Saved m m'

end

namespace New

open NativeRustc.Keccak NativeRustcX64.Sym NativeRustcX64.Hasher
open NativeRustcX64.Hasher.Finalize (toNat_sub_ofNat' stackBelow_toNat)

@[expose] public section

/-- The state's address at the entry. -/
def fsAt (m : MachineData) : BitVec 64 := reg m .rdi
/-- The IV's address at the entry. -/
def ivAt (m : MachineData) : BitVec 64 := reg m .rsi
/-- The public input's address at the entry. -/
def piAt (m : MachineData) : BitVec 64 := reg m .rdx
/-- RSP at the entry. -/
def spAt (m : MachineData) : BitVec 64 := rspOf m
/-- The frame's address. -/
def frAt (m : MachineData) : BitVec 64 := spAt m - 336#64

/-- The frame's byte `i` in `m`. -/
def frByte (m0 m : MachineData) (i : Nat) : UInt8 :=
  (m.dmem.get? (frAt m0 + BitVec.ofNat 64 i)).getD 0

/-- The lanes' bytes in `m`. -/
def lanesIn (m0 m : MachineData) : List UInt8 := bytesOf m.dmem (frAt m0 + BitVec.ofNat 64 112) 200

/-- What the states after the prologue change: `keccak_f`'s stack and the frame below the pushed
registers, but the tag of `ground`, and the state. -/
def ChgF (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (frAt m0 - 288#64) 368 p ∨ InRange (frAt m0 + 88#64) 232 p ∨ InRange (fsAt m0) 240 p

/-- What the prologue leaves: memory as at the entry but in the frame below the return address,
the callee-saved registers in their slots, the digests' copies, the tag of `ground` zero. -/
structure Pro (m0 m1 : MachineData) : Prop where
  same : SameOutside m0.dmem m1.dmem (InRange (frAt m0) 336)
  slots : ∀ p ∈ slots, BytesAt m1.dmem (frAt m0 + BitVec.ofNat 64 p.1)
    ((List.range 8).map (byteOf (reg m0 p.2)))
  iv : ∀ j < 32, frByte m0 m1 (16 + j) = (m0.dmem.get? (ivAt m0 + BitVec.ofNat 64 j)).getD 0
  input : ∀ j < 32, frByte m0 m1 (48 + j) = (m0.dmem.get? (piAt m0 + BitVec.ofNat 64 j)).getD 0
  tag : ∀ j < 8, frByte m0 m1 (80 + j) = 0

/-- What every state between blocks after the prologue's `memset` keeps. -/
structure Fr (m0 m1 m : MachineData) : Prop where
  rsp : reg m .rsp = frAt m0 + 8#64
  rbx : reg m .rbx = fsAt m0
  saved : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r15], reg m r = reg m0 r
  same : SameOutside m1.dmem m.dmem (ChgF m0)
  kept : Kept m0.dmem m.dmem

/-- `NewPre`'s addresses as numbers. -/
structure Geo (m0 : MachineData) : Prop where
  s : 624 ≤ (spAt m0).toNat
  s8 : (spAt m0).toNat + 8 ≤ 2 ^ 64
  f : (fsAt m0).toNat + 240 ≤ 2 ^ 64
  i : (ivAt m0).toNat + 32 ≤ 2 ^ 64
  p : (piAt m0).toNat + 32 ≤ 2 ^ 64
  fs : (fsAt m0).toNat + 240 ≤ (spAt m0).toNat - 624 ∨ (spAt m0).toNat + 8 ≤ (fsAt m0).toNat
  is : (ivAt m0).toNat + 32 ≤ (spAt m0).toNat - 624 ∨ (spAt m0).toNat + 8 ≤ (ivAt m0).toNat
  ps : (piAt m0).toNat + 32 ≤ (spAt m0).toNat - 624 ∨ (spAt m0).toNat + 8 ≤ (piAt m0).toNat

/-- The round constants' place as numbers. -/
structure GeoRc [Labels] (m0 : MachineData) : Prop where
  nw : rcAddr.toNat + 192 ≤ 2 ^ 64
  rs : rcAddr.toNat + 192 ≤ (spAt m0).toNat - 624 ∨ (spAt m0).toNat + 8 ≤ rcAddr.toNat
  rf : (fsAt m0).toNat + 240 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (fsAt m0).toNat

end

public section

/-! ## Bytes -/

/-- The bytes from `a` are those up to `n`, then those from `a + n`. -/
theorem bytesOf_append (d : DataMem) (a : BitVec 64) (n k : Nat) :
    bytesOf d a (n + k) = bytesOf d a n ++ bytesOf d (a + BitVec.ofNat 64 n) k := by
  simp only [NativeRustcX64.bytesOf, List.range_add, List.map_append, List.map_map, add_ofNat_add]
  rfl

/-- The bytes at `a'` in `d'` are those at `a` in `d` when each is. -/
theorem bytesOf_eq {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : ∀ i < n, (d'.get? (a' + BitVec.ofNat 64 i)).getD 0 =
      (d.get? (a + BitVec.ofNat 64 i)).getD 0) : bytesOf d' a' n = bytesOf d a n :=
  List.map_congr_left fun i hi ↦ h i (List.mem_range.mp hi)

/-- Zero bytes. -/
theorem bytesOf_zero {d : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).getD 0 = 0) :
    bytesOf d a n = List.replicate n 0 :=
  List.eq_replicate_iff.mpr ⟨length_bytesOf .., fun b hb ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    exact h i (List.mem_range.mp hi)⟩

/-- The frame's lanes: the two digests' copies, then 17 lanes. -/
theorem bytesOf_lanes (d : DataMem) (a : BitVec 64) :
    bytesOf d (a + BitVec.ofNat 64 112) 200 =
      bytesOf d (a + BitVec.ofNat 64 112) 32 ++ bytesOf d (a + BitVec.ofNat 64 144) 32 ++
        bytesOf d (a + BitVec.ofNat 64 176) 136 := by
  rw [show (200 : Nat) = 32 + 32 + 136 from rfl, bytesOf_append, bytesOf_append, add_ofNat_add,
    add_ofNat_add]

/-- The frame's state: the tag of `ground`, its limbs, the rate, the capacity, `n_pending`. -/
theorem bytesOf_state (d : DataMem) (a : BitVec 64) :
    bytesOf d (a + BitVec.ofNat 64 80) 240 =
      bytesOf d (a + BitVec.ofNat 64 80) 8 ++ bytesOf d (a + BitVec.ofNat 64 88) 24 ++
        (bytesOf d (a + BitVec.ofNat 64 112) 128 ++ bytesOf d (a + BitVec.ofNat 64 240) 72) ++
        bytesOf d (a + BitVec.ofNat 64 312) 8 := by
  rw [show (240 : Nat) = 8 + 24 + 200 + 8 from rfl, bytesOf_append, bytesOf_append, bytesOf_append,
    show (200 : Nat) = 128 + 72 from rfl, bytesOf_append]
  simp only [add_ofNat_add]

/-- The capacity's bytes are the lanes' past the rate. -/
theorem drop_lanes (d : DataMem) (a : BitVec 64) :
    (bytesOf d (a + BitVec.ofNat 64 112) 200).drop 128 = bytesOf d (a + BitVec.ofNat 64 240) 72 := by
  rw [show (200 : Nat) = 128 + 72 from rfl, bytesOf_append, List.drop_left' (length_bytesOf ..),
    add_ofNat_add]

/-- Four regions, the last three read-only, the first apart from each, form a well-formed
environment. -/
theorem wfRo4 {m : MachineData} {A B C D : BitVec 64} {a b c d : Nat} {vs : Nat → BitVec 64}
    {ret : BitVec 64} (hA : Mapped m.dmem A a ∧ NoWrap A a) (hB : Mapped m.dmem B b ∧ NoWrap B b)
    (hC : Mapped m.dmem C c ∧ NoWrap C c) (hD : Mapped m.dmem D d ∧ NoWrap D d)
    (hAB : Apart A a B b) (hAC : Apart A a C c) (hAD : Apart A a D d) :
    ({ Env.ofMachine m [(A, a), (B, b), (C, c), (D, d)] vs ret with roRegions := [1, 2, 3] } :
      Env).WFRo := by
  refine Env.wf_of_ro ⟨hA, hB, hC, hD, trivial⟩ ?_
  intro r r' b₁ b₂ n₁ n₂ hr hne h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  match r, r' with
  | 0, 0 => exact absurd rfl hne
  | 0, 1 => simp at h1 h2; obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2; exact hAB
  | 0, 2 => simp at h1 h2; obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2; exact hAC
  | 0, 3 => simp at h1 h2; obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2; exact hAD
  | 1, _ => exact absurd rfl hr.1
  | 2, _ => exact absurd rfl hr.2.1
  | 3, _ => exact absurd rfl hr.2.2
  | r + 4, _ => simp at h1
  | 0, r' + 4 => simp at h2

/-! ## Places as numbers -/

theorem geo_of {m0 : MachineData} [Labels] (hpre : NewPre m0) : Geo m0 := by
  obtain ⟨⟨hs, hs8, -⟩, -, -, hf, -, hi, -, hp, hfs, his, hps, -⟩ := hpre
  have hb : (stackBelow m0 newStackSize).toNat = (rspOf m0).toNat - 624 := stackBelow_toNat hs
  have hu : newStackSize = 624 := rfl
  unfold Apart at hfs his hps
  rw [hb, hu] at hfs his hps
  refine ⟨hu ▸ hs, hs8, hf, hi, hp, ?_, ?_, ?_⟩
  · exact hfs.imp id fun h ↦ by unfold fsAt spAt; have := hu ▸ hs; omega
  · exact his.imp id fun h ↦ by unfold ivAt spAt; have := hu ▸ hs; omega
  · exact hps.imp id fun h ↦ by unfold piAt spAt; have := hu ▸ hs; omega

theorem geoRc_of {m0 : MachineData} [Labels] (hpre : NewPre m0) : GeoRc m0 := by
  obtain ⟨⟨hs, -, -⟩, ⟨-, hnw, hrs⟩, -, -, -, -, -, -, -, -, -, hrf, -⟩ := hpre
  have hb : (stackBelow m0 newStackSize).toNat = (rspOf m0).toNat - 624 := stackBelow_toNat hs
  have hu : newStackSize = 624 := rfl
  unfold Apart at hrs
  rw [hb, hu] at hrs
  exact ⟨hnw, hrs.imp id fun h ↦ by unfold spAt; have := hu ▸ hs; omega, hrf⟩

/-- The loader's slots at the entry. -/
theorem got_of {m0 : MachineData} [Labels] (hpre : NewPre m0) :
    GotAt m0 newStackSize [(fsAt m0, 240)] ["memset", "memcpy"] :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2

/-- A loader's slot as numbers: it does not wrap, and is apart from the stack and the state. -/
theorem got_geo {m0 : MachineData} [Labels] (hpre : NewPre m0) {l : Label}
    (hl : l ∈ ["memset", "memcpy"]) :
    (gotAddr l).toNat + 8 ≤ 2 ^ 64 ∧
      ((gotAddr l).toNat + 8 ≤ (spAt m0).toNat - 624 ∨ (spAt m0).toNat + 8 ≤ (gotAddr l).toNat) ∧
      ((gotAddr l).toNat + 8 ≤ (fsAt m0).toNat ∨ (fsAt m0).toNat + 240 ≤ (gotAddr l).toNat) := by
  have g := geo_of hpre
  obtain ⟨-, hn, hs, ha⟩ := (got_of hpre).1 l hl
  have hb := stackBelow_toNat g.s
  change Apart (gotAddr l) 8 (stackBelow m0 newStackSize) (newStackSize + 8) at hs
  change (stackBelow m0 newStackSize).toNat = (spAt m0).toNat - 624 at hb
  unfold Apart at hs
  rw [hb] at hs
  change _ ≤ _ ∨ (spAt m0).toNat - 624 + (624 + 8) ≤ _ at hs
  have hs0 := g.s
  exact ⟨hn, by omega, ha (fsAt m0, 240) (by simp)⟩

theorem frAt_toNat {m0 : MachineData} (g : Geo m0) : (frAt m0).toNat = (spAt m0).toNat - 336 :=
  toNat_sub_ofNat' (by have := g.s; omega)

theorem frAt_add {m0 : MachineData} (g : Geo m0) {o : Nat} (ho : o < 344) :
    (frAt m0 + BitVec.ofNat 64 o).toNat = (frAt m0).toNat + o :=
  toNat_add_ofNat' (by rw [frAt_toNat g]; have := g.s8; omega)

/-- What the states change, as numbers. -/
theorem chgF_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    ChgF m0 p ↔ (spAt m0).toNat - 624 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat - 256 ∨
      (spAt m0).toNat - 248 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat - 16 ∨
      (fsAt m0).toNat ≤ p.toNat ∧ p.toNat < (fsAt m0).toNat + 240 := by
  have hs := g.s
  have hs8 := g.s8
  have hf := frAt_toNat g
  have h1 : (frAt m0 - 288#64).toNat = (spAt m0).toNat - 624 := by
    rw [toNat_sub_ofNat' (by omega), hf]; omega
  have h2 : (frAt m0 + 88#64).toNat = (spAt m0).toNat - 248 := by
    rw [show (88#64 : BitVec 64) = BitVec.ofNat 64 88 from rfl, frAt_add g (by omega), hf]; omega
  unfold ChgF
  rw [inRange_iff (by omega), inRange_iff (by omega), inRange_iff g.f, h1, h2]
  omega

/-- The frame's bytes below the pushed registers, but the tag, are in `ChgF`. -/
theorem chg_lo {m0 : MachineData} (g : Geo m0) {o n : Nat} (hn : o + n ≤ 80 ∨ 88 ≤ o ∧ o + n ≤ 320)
    {p : BitVec 64} (hp : (frAt m0).toNat + o ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + o + n) :
    ChgF m0 p := by
  rw [chgF_iff g]
  rw [frAt_toNat g] at hp
  have := g.s
  omega

/-- The frame, as numbers. -/
theorem frame_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    InRange (frAt m0) 336 p ↔ (spAt m0).toNat - 336 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat := by
  rw [inRange_iff (by rw [frAt_toNat g]; have := g.s8; omega), frAt_toNat g]
  have := g.s
  omega

/-- The frame is data memory at the entry. -/
theorem mapped_frame [Labels] {m0 : MachineData} (hpre : NewPre m0) :
    Mapped m0.dmem (frAt m0) 344 := fun i hi ↦ by
  have := hpre.1.2.2 (288 + i) (by show 288 + i < 624 + 8; omega)
  rwa [show rspOf m0 - BitVec.ofNat 64 newStackSize + BitVec.ofNat 64 (288 + i) =
    frAt m0 + BitVec.ofNat 64 i by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, frAt, spAt]
      have := (rspOf m0).isLt
      show ((2 ^ 64 - 624 % 2 ^ 64 + (rspOf m0).toNat) % 2 ^ 64 + (288 + i) % 2 ^ 64) % 2 ^ 64 = _
      omega] at this

/-- A write to the frame covers bytes of the frame at its offsets. -/
theorem written_frame [Labels] {m0 : MachineData} {env : Env} {S : SState} {p : BitVec 64}
    (h0 : env.regions[0]? = some (frAt m0, 344)) (hS : ∀ w ∈ S.mem, w.r = 0)
    (hw : Written env S p) :
    ∃ w ∈ S.mem, (frAt m0).toNat + w.off ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + w.off + w.n := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
  rw [hS w hw, h0] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨w, hw, h1, h2⟩

/-- **A byte outside the stack and the state is as at the entry** in any state after the
prologue. -/
theorem same_entry {m0 m1 m : MachineData} (g : Geo m0) (hpro : Pro m0 m1)
    (hfr : SameOutside m1.dmem m.dmem (ChgF m0)) {p : BitVec 64}
    (hs : p.toNat < (spAt m0).toNat - 624 ∨ (spAt m0).toNat ≤ p.toNat)
    (hf : p.toNat < (fsAt m0).toNat ∨ (fsAt m0).toNat + 240 ≤ p.toNat) :
    m.dmem.get? p = m0.dmem.get? p := by
  have := g.s
  rw [hfr _ (by rw [chgF_iff g]; omega), hpro.same _ (by rw [frame_iff g]; omega)]

/-- **A byte of the frame that no later state changes**: the tag and the pushed registers. -/
theorem Fr.frame {m0 m1 m : MachineData} (g : Geo m0) (hfr : Fr m0 m1 m) {i : Nat} (hi : i < 344)
    (h : 80 ≤ i ∧ i < 88 ∨ 320 ≤ i) :
    m.dmem.get? (frAt m0 + BitVec.ofNat 64 i) = m1.dmem.get? (frAt m0 + BitVec.ofNat 64 i) := by
  have := g.s
  have := g.s8
  have := g.fs
  exact hfr.same _ (by rw [chgF_iff g, frAt_add g hi, frAt_toNat g]; omega)

/-- **The round constants** in any state after the prologue. -/
theorem rc_at {m0 m1 m : MachineData} [Labels] (hpre : NewPre m0) (hpro : Pro m0 m1)
    (hs : SameOutside m1.dmem m.dmem (ChgF m0)) : BytesAt m.dmem rcAddr rcBytes := fun i hi ↦ by
  have g := geo_of hpre
  have gr := geoRc_of hpre
  have hl : rcBytes.length = 192 := by
    rw [show rcBytes = Native.Keccak.wordsBytes LeanVM.Parameters.keccakRC from rfl,
      Native.Keccak.Proof.length_wordsBytes]
    rfl
  rw [hl] at hi
  have ht := toNat_add_ofNat' (a := rcAddr) (i := i) (by have := gr.nw; omega)
  rw [same_entry g hpro hs (by rw [ht]; have := gr.rs; have := g.s; omega)
    (by rw [ht]; have := gr.rf; omega)]
  exact hpre.2.1.1 i (by rw [hl]; exact hi)

/-- **The loader's slots are as at the entry** in any state after the prologue. -/
theorem got_same {m0 m1 m : MachineData} [Labels] (hpre : NewPre m0) (hpro : Pro m0 m1)
    (hfr : SameOutside m1.dmem m.dmem (ChgF m0)) {l : Label} (hl : l ∈ ["memset", "memcpy"])
    {i : Nat} (hi : i < 8) :
    m.dmem.get? (gotAddr l + BitVec.ofNat 64 i) = m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
  have g := geo_of hpre
  obtain ⟨hn, hs, ha⟩ := got_geo hpre hl
  have ht := toNat_add_ofNat' (a := gotAddr l) (i := i) (by omega)
  have := g.s
  exact same_entry g hpro hfr (by rw [ht]; omega) (by rw [ht]; omega)

/-- The environment of the frame and a loader's slot is well formed. -/
theorem wf_got [Labels] {m0 m : MachineData} (hpre : NewPre m0)
    (hk : Kept m0.dmem m.dmem) {l : Label} (hl : l ∈ ["memset", "memcpy"])
    {vs : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine m [(frAt m0, 344), (gotAddr l, 8)] vs ret).WF := by
  have g := geo_of hpre
  have hf := frAt_toNat g
  obtain ⟨hn, hs, -⟩ := got_geo hpre hl
  have hs0 := g.s
  have hs8 := g.s8
  refine Env.wf_of ⟨⟨fun i hi ↦ hk _ (mapped_frame hpre i hi), ?_⟩,
    ⟨fun i hi ↦ hk _ ((got_of hpre).mapped hl i hi), hn⟩, trivial⟩
    (List.pairwise_pair.mpr ?_)
  · change (frAt m0).toNat + 344 ≤ 2 ^ 64
    omega
  · change (frAt m0).toNat + 344 ≤ (gotAddr l).toNat ∨ (gotAddr l).toNat + 8 ≤ (frAt m0).toNat
    omega

/-- The environment of the frame is well formed. -/
theorem wf_frame [Labels] {m0 m : MachineData} (hpre : NewPre m0) (hk : Kept m0.dmem m.dmem)
    {vs : Nat → BitVec 64} {ret : BitVec 64} : (Env.ofMachine m [(frAt m0, 344)] vs ret).WF := by
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs0 := g.s
  have hs8 := g.s8
  exact Env.wf_of ⟨⟨fun i hi ↦ hk _ (mapped_frame hpre i hi),
    by change (frAt m0).toNat + 344 ≤ 2 ^ 64; omega⟩, trivial⟩ (List.pairwise_singleton _ _)

/-- **`Fr` after a block ending in a call and the callee's return**: the block keeps RBX, RBP,
R12, R13 and R15 and leaves RSP at the frame's start, its writes and the callee's are in `ChgF`,
and the callee returns 8 above with the callee-saved registers kept. -/
theorem Fr.after_call [Labels] {m0 m1 m : MachineData} {st st' : MachineState}
    {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hf : Fr m0 m1 m) (hm : Match (Env.ofMachine m rs vs ret) S st.data)
    (hwf : (Env.ofMachine m rs vs ret).WF) (hb : (Env.ofMachine m rs vs ret).base 0 = frAt m0)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hregs : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], S.reg r = some (.reg r))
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
  saved r h := by
    have hc : calleeSaved r = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> rfl
    show st'.data.regs.get64 r = _
    rw [hsaved.1 r hc, hm.regs r _ (hregs r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      rcases h with rfl | rfl | rfl | rfl <;> simp))]
    exact hf.saved r h
  same p hp := by
    rw [hsame p fun h ↦ hp (hR p h), hm.get?_mem0 hwf fun h ↦ hp (hwr p h)]
    exact hf.same p hp
  kept p hp := hsaved.2 p (hm.kept hwf p (hf.kept p hp))

/-- The stack below the frame is `transcript_new`'s. -/
theorem frAt_sub (m0 : MachineData) (g : Geo m0) :
    frAt m0 - BitVec.ofNat 64 288 = rspOf m0 - BitVec.ofNat 64 newStackSize := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_sub_ofNat' (by rw [frAt_toNat g]; have := g.s; omega), frAt_toNat g,
    toNat_sub_ofNat' (by have := g.s; exact this)]
  show (spAt m0).toNat - 336 - 288 = (spAt m0).toNat - 624
  omega

/-- **`keccak_f`'s precondition** on the frame's lanes, RSP at the frame's start. -/
theorem kf_pre [Labels] {m0 st : MachineData} (hpre : NewPre m0) (hrsp : rspOf st = frAt m0)
    (hrdi : reg st .rdi = frAt m0 + BitVec.ofNat 64 112) (hk : Kept m0.dmem st.dmem)
    (hrc : BytesAt st.dmem rcAddr rcBytes) : KeccakFPre st := by
  have g := geo_of hpre
  have gr := geoRc_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hs8 := g.s8
  have hsb : stackBelow st 288 = rspOf m0 - BitVec.ofNat 64 newStackSize := by
    rw [stackBelow, hrsp, frAt_sub m0 g]
  have hsbN : (rspOf m0 - BitVec.ofNat 64 newStackSize).toNat = (spAt m0).toNat - 624 :=
    toNat_sub_ofNat' hs
  have hF := frAt_add g (o := 112) (by omega)
  simp only [KeccakFPre, keccakFStack]
  refine ⟨⟨?_, ?_, fun i hi ↦ ?_⟩, ⟨hrc, gr.nw, ?_⟩, fun i hi ↦ ?_, ?_, ?_, ?_⟩
  · rw [hrsp, hf]; omega
  · rw [hrsp, hf]; omega
  · show (st.dmem.get? (stackBelow st 288 + _)).isSome
    rw [hsb]
    exact hk _ (hpre.1.2.2 i (by show i < 624 + 8; omega))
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

/-- What `keccak_f` changes on the frame's lanes is in `ChgF`. -/
theorem kf_chg {m0 st : MachineData} (g : Geo m0) (hrsp : rspOf st = frAt m0)
    (hrdi : reg st .rdi = frAt m0 + BitVec.ofNat 64 112) (p : BitVec 64)
    (h : InRange (reg st .rdi) 200 p ∨ InRange (stackBelow st keccakFStack) keccakFStack p) :
    ChgF m0 p := by
  have hs := g.s
  have hs8 := g.s8
  have hF := frAt_add g (o := 112) (by omega)
  rw [hrdi, show keccakFStack = 288 from rfl] at h
  rw [show stackBelow st 288 = rspOf m0 - BitVec.ofNat 64 newStackSize by
    rw [stackBelow, hrsp, ← frAt_sub m0 g]] at h
  have hsbN : (rspOf m0 - BitVec.ofNat 64 newStackSize).toNat = (spAt m0).toNat - 624 :=
    toNat_sub_ofNat' hs
  rcases h with h | h
  · rw [inRange_iff (by rw [hF, frAt_toNat g]; omega), hF] at h
    exact chg_lo g (o := 112) (n := 200) (by decide) h
  · rw [inRange_iff (by rw [hsbN]; omega), hsbN] at h
    rw [chgF_iff g]
    omega

/-- `lanesIn` after `keccak_f` on it. -/
theorem lanesIn_kf {m0 st st' : MachineData} (hrdi : reg st .rdi = frAt m0 + BitVec.ofNat 64 112)
    (h : BytesAt st'.dmem (reg st .rdi) (keccakF (bytesOf st.dmem (reg st .rdi) 200))) :
    lanesIn m0 st' = keccakF (lanesIn m0 st) := by
  rw [hrdi] at h
  have := bytesOf_of_bytesAt h
  rwa [keccakF, length_stateBytes, ← keccakF] at this

/-! ## Places -/

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (List.cons_ne_nil _ _)

theorem lbl_entry (hp : Placed code k) : Labels.label entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label entry_at

end

end New

end NativeRustcProverX64.Transcript
