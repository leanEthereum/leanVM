module

public import ProverAsm.Statement.Transcript.X64
public import NativeProver.Transcript.Bytes
public import NativeRustcX64.Hasher.UpdateInv
public import NativeRustcProverX64.Transcript.Proof.ObserveExec

/-!
# `transcript_observe`: its contract and its states (x86-64)

`ObservePre`, `ObservePost`: the contract of `transcript_observe(fs, x)` (RDI, RSI), in the form
of `NativeRustcX64.KeccakFPre`: the 240 bytes at `fs`, a state of a sponge with no grind's
challenge waiting, become a state of the sponge that has absorbed the scalar whose bytes are at
`x`.

`absorbBytes`: `absorb` of `state.rs` on the state's 240 bytes, which `stateBytes_absorb` reads as
the verifier's `absorb`; `take_tag` and `drop_count` are the tag and the count the code tests.

From the entry state `m0` (the state at `fsAt m0`, the scalar at `xAt m0`, RSP `spAt m0`, the
frame at `frm m0`): `ObservePre`'s addresses as numbers (`Geo`, `geo_of`, `geoRc_of`), the entry's
environment (`entryEnv`, `wf_entry`, `match_entry`), what a run ends in (`Done`), the state's bytes
after the scalar is stored (`stored_bytes`) and the blocks' places and labels (`hb<k>`, `lbl_*`).
-/

namespace NativeRustcProverX64.Transcript

open NativeRustc NativeRustcX64 ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- `transcript_observe`'s precondition. -/
def ObservePre [Labels] (m : MachineData) : Prop :=
  let fs := reg m .rdi; let x := reg m .rsi
  StackOk m observeStackSize ∧ RcAt m observeStackSize ∧
    (∃ sponge : Sponge, sponge.ground = none ∧ StateBytes (bytesOf m.dmem fs stateSize) sponge) ∧
    Mapped m.dmem fs stateSize ∧ NoWrap fs stateSize ∧ Mapped m.dmem x scalarSize ∧
    NoWrap x scalarSize ∧ Apart fs stateSize x scalarSize ∧
    Apart fs stateSize (stackBelow m observeStackSize) (observeStackSize + 8) ∧
    Apart x scalarSize (stackBelow m observeStackSize) (observeStackSize + 8) ∧
    Apart fs stateSize rcAddr 192

/-- `transcript_observe`'s postcondition. -/
def ObservePost (m m' : MachineData) : Prop :=
  let fs := reg m .rdi; let x := reg m .rsi
  (∀ (sponge : Sponge) (y : E), StateBytes (bytesOf m.dmem fs stateSize) sponge →
      y.toBytes = bytesOf m.dmem x scalarSize →
      StateBytes (bytesOf m'.dmem fs stateSize) (observed sponge y)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange fs stateSize p ∨
      InRange (stackBelow m observeStackSize) observeStackSize p) ∧ Saved m m'

end

namespace Observe

open NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF NativeProver.Transcript
open NativeRustcX64.Hasher.Update (toNat_sub_ofNat stackBelow_toNat)

/-! ## `absorb` on the state's bytes -/

@[expose] public section

/-- `absorb` of `state.rs` on the state's 240 bytes, `c` scalars waiting: four waiting scalars are
permuted first and the rate zeroed, then `src`, the scalar's limbs and its tag, is written past the
waiting ones, and the count. -/
def absorbBytes (bytes src : List UInt8) (c : Nat) : List UInt8 :=
  let permuted := if c = 4 then
    writeAt (writeAt bytes 32 (Keccak.keccakF ((bytes.drop 32).take 200))) 32 (List.replicate 128 0)
    else bytes
  let i := if c = 4 then 0 else c
  writeAt (writeAt permuted (32 + 32 * i) src) 232 (wordBytes (i + 1).toUInt64)

end

public section

/-- `absorb` on the bytes with room: the scalar is written past the `c` waiting ones. -/
theorem absorbBytes_room (bytes src : List UInt8) {c : Nat} (hc : c ≠ 4) :
    absorbBytes bytes src c =
      writeAt (writeAt bytes (32 + 32 * c) src) 232 (wordBytes (c + 1).toUInt64) := by
  simp only [absorbBytes, hc, ↓reduceIte]

/-- `absorb` on the bytes with four scalars waiting: the permutation, the zeroed rate, then the
scalar at lane 0. -/
theorem absorbBytes_full (bytes src : List UInt8) :
    absorbBytes bytes src 4 =
      writeAt (writeAt (writeAt (writeAt bytes 32 (Keccak.keccakF ((bytes.drop 32).take 200))) 32
        (List.replicate 128 0)) (32 + 32 * 0) src) 232 (wordBytes (0 + 1).toUInt64) := by
  simp only [absorbBytes, ↓reduceIte]

/-- Writing inside the middle of three lists. -/
theorem writeAt_mid (p q r src : List UInt8) {off o : Nat} (hoff : off = p.length + o)
    (ho : o + src.length ≤ q.length) :
    writeAt (p ++ q ++ r) off src = p ++ writeAt q o src ++ r := by
  subst hoff
  have h1 : p.length + o + src.length - p.length = o + src.length := by omega
  have h2 : p.length ≤ p.length + o + src.length := by omega
  simp [writeAt, List.take_append, List.drop_append, h1, h2,
    show o + src.length - q.length = 0 by omega, show o - q.length = 0 by omega,
    List.take_of_length_le (Nat.le_add_right p.length o)]

variable {bytes : List UInt8} {sponge : Sponge}

/-- The tag of a state with no challenge waiting is zero. -/
theorem take_tag (h : StateBytes bytes sponge) (hg : sponge.ground = none) :
    bytes.take 8 = wordBytes 0 := by
  obtain ⟨_, spare, _, rfl⟩ := h
  rw [hg, groundBytes_none, List.append_assoc, List.append_assoc,
    List.take_left' (length_wordBytes 0)]

/-- The count of a state is the number of waiting scalars. -/
theorem drop_count (h : StateBytes bytes sponge) :
    bytes.drop 232 = wordBytes sponge.pending.length.toUInt64 := by
  obtain ⟨_, spare, hspare, rfl⟩ := h
  exact List.drop_left' (by
    rw [List.length_append, length_groundBytes _ hspare, length_lanesBytes]; rfl)

/-- **`absorb` on the state's bytes is the verifier's `absorb`.** -/
theorem stateBytes_absorb (h : StateBytes bytes sponge) (x : E) (tag : Nat) :
    StateBytes (absorbBytes bytes (x.toBytes ++ wordBytes tag.toUInt64) sponge.pending.length)
      (Id.run (absorb (m := Id) keccakF1600 sponge x tag)) := by
  obtain ⟨spare, hspare, hh, rfl⟩ := holds_of_stateBytes h
  have hG : (groundBytes sponge.ground spare).length = 32 := length_groundBytes sponge.ground hspare
  have hL : ∀ a, (lanesBytes a).length = 200 := length_lanesBytes
  have hsrc : (x.toBytes ++ wordBytes tag.toUInt64).length = 32 := by
    rw [List.length_append, length_toBytes, length_wordBytes]
  have hS := stateBytes_of_holds (holds_absorb hh x tag) hspare
  have hc : sponge.pending.length.toUInt64 = 4 ↔ sponge.pending.length = 4 :=
    holds_count_eq_four hh
  -- The scalar written at lanes `4 i`, and the count.
  have tail : ∀ (L : KeccakState) (i : Nat) (w w' : UInt64), i < 4 →
      writeAt (writeAt (groundBytes sponge.ground spare ++ lanesBytes L ++ wordBytes w)
        (32 + 32 * i) (x.toBytes ++ wordBytes tag.toUInt64)) 232 (wordBytes w') =
      groundBytes sponge.ground spare ++ lanesBytes (writeScalar L i x tag.toUInt64) ++
        wordBytes w' := by
    intro L i w w' hi
    rw [writeAt_mid _ _ _ _ (by rw [hG]) (by rw [hsrc, hL]; omega),
      ← lanesBytes_writeScalar L hi,
      writeAt_append _ _ _ (by rw [List.length_append, hG, hL]),
      List.drop_eq_nil_of_le (by rw [length_wordBytes, length_wordBytes]), List.append_nil]
  by_cases h4 : sponge.pending.length = 4
  · simp only [absorbLanes, absorbCount, hc.mpr h4, ↓reduceIte] at hS
    rw [h4, absorbBytes_full]
    have hK : ((groundBytes sponge.ground spare ++ lanesBytes (duplexInput sponge) ++
        wordBytes (4 : Nat).toUInt64).drop 32).take 200 = lanesBytes (duplexInput sponge) := by
      rw [List.append_assoc, List.drop_left' hG, List.take_left' (hL _)]
    rw [hK, keccakF_lanesBytes,
      writeAt_append_append _ _ _ _ hG.symm (by rw [hL, hL]),
      writeAt_mid _ _ _ _ (o := 0) hG.symm (by rw [hL]; simp),
      show writeAt (lanesBytes (keccakF1600 (duplexInput sponge))) 0 (List.replicate 128 0) =
        lanesBytes (duplexLanes (duplexInput sponge)) by
          rw [duplexLanes, lanesBytes_zeroRate]; simp [writeAt],
      tail _ 0 _ _ (by decide)]
    exact hS
  · have hlt : sponge.pending.length < 4 := Nat.lt_of_le_of_ne h.1 h4
    simp only [absorbLanes, absorbCount, mt hc.mp h4, ↓reduceIte] at hS
    rw [absorbBytes_room _ _ h4, tail _ _ _ _ hlt,
      show (sponge.pending.length + 1).toUInt64 = sponge.pending.length.toUInt64 + 1 from
        UInt64.ofNat_add _ _]
    rw [show sponge.pending.length.toUInt64.toNat = sponge.pending.length from hh.nPending] at hS
    exact hS

/-- Two counts of at most four with the same bytes are the same. -/
theorem count_unique {c c' : Nat} (hc : c ≤ 4) (hc' : c' ≤ 4)
    (h : wordBytes c.toUInt64 = wordBytes c'.toUInt64) : c = c' := by
  have h' := congrArg (fun b ↦ (littleEndianLane b 0).toNat) h
  simp only [littleEndianLane_wordBytes, Nat.toUInt64_eq, UInt64.toNat_ofNat'] at h'
  omega

end

/-! ## The entry state -/

@[expose] public section

/-- The state's address at the entry. -/
def fsAt (m : MachineData) : BitVec 64 := reg m .rdi
/-- The scalar's address at the entry. -/
def xAt (m : MachineData) : BitVec 64 := reg m .rsi
/-- RSP at the entry. -/
def spAt (m : MachineData) : BitVec 64 := rspOf m
/-- The frame: 48 bytes below the entry's RSP. -/
def frm (m : MachineData) : BitVec 64 := spAt m - 48#64

/-- The state's bytes in `m`. -/
def state (m0 m : MachineData) : List UInt8 := bytesOf m.dmem (fsAt m0) 240

/-- The scalar's bytes. -/
def scalar (m0 : MachineData) : List UInt8 := bytesOf m0.dmem (xAt m0) 24

/-- What `transcript_observe` changes: the state and the stack below RSP. -/
def Chg (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (fsAt m0) 240 p ∨ InRange (stackBelow m0 observeStackSize) observeStackSize p

/-- The entry's regions: the frame, the state, the scalar. -/
def regions (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(frm m0, 56), (fsAt m0, 240), (xAt m0, 24)]

/-- The entry's environment; its return address is the one `keccak_f`'s call pushes. -/
def entryEnv [Host] (k : Nat) (m0 : MachineData) : Env :=
  Env.ofMachine m0 (regions m0) (fun _ => 0) (Host.addrOf (k + b3Offset)).toBitVec

/-- **A run's end**: returned to the caller, RSP 8 above, the state having absorbed the scalar
after `c` waiting ones, no byte changed outside the state and the stack, the registers and memory
kept. -/
def Done (m0 : MachineData) (c : Nat) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    state m0 st.data = absorbBytes (state m0 m0) (scalar m0 ++ wordBytes 1) c ∧
    SameOutside m0.dmem st.data.dmem (Chg m0) ∧ Saved m0 st.data

/-- `ObservePre`'s addresses as numbers. -/
structure Geo (m0 : MachineData) : Prop where
  h : (fsAt m0).toNat + 240 ≤ 2 ^ 64
  x : (xAt m0).toNat + 24 ≤ 2 ^ 64
  s : 336 ≤ (spAt m0).toNat
  s8 : (spAt m0).toNat + 8 ≤ 2 ^ 64
  hx : (fsAt m0).toNat + 240 ≤ (xAt m0).toNat ∨ (xAt m0).toNat + 24 ≤ (fsAt m0).toNat
  hs : (fsAt m0).toNat + 240 ≤ (spAt m0).toNat - 336 ∨ (spAt m0).toNat + 8 ≤ (fsAt m0).toNat
  xs : (xAt m0).toNat + 24 ≤ (spAt m0).toNat - 336 ∨ (spAt m0).toNat + 8 ≤ (xAt m0).toNat

/-- The round constants' place, as numbers. -/
structure GeoRc [Labels] (m0 : MachineData) : Prop where
  nw : rcAddr.toNat + 192 ≤ 2 ^ 64
  rs : rcAddr.toNat + 192 ≤ (spAt m0).toNat - 336 ∨ (spAt m0).toNat + 8 ≤ rcAddr.toNat
  hr : (fsAt m0).toNat + 240 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (fsAt m0).toNat

end

public section

theorem geo_of {m0 : MachineData} [Labels] (hpre : ObservePre m0) : Geo m0 := by
  obtain ⟨⟨hs, hs8, -⟩, -, -, -, hh, -, hx, hhx, hhs, hxs, -⟩ := hpre
  have hb : (stackBelow m0 336).toNat = (rspOf m0).toNat - 336 := stackBelow_toNat hs
  change Apart _ 240 (stackBelow m0 336) (336 + 8) at hhs
  change Apart _ 24 (stackBelow m0 336) (336 + 8) at hxs
  unfold Apart at hhs hxs
  rw [hb] at hhs hxs
  refine ⟨hh, hx, hs, hs8, hhx, ?_, ?_⟩
  · exact hhs.imp id fun h => by unfold fsAt spAt; omega
  · exact hxs.imp id fun h => by unfold xAt spAt; omega

theorem geoRc_of {m0 : MachineData} [Labels] (hpre : ObservePre m0) : GeoRc m0 := by
  obtain ⟨⟨hs, -, -⟩, ⟨-, hnw, hrs⟩, -, -, -, -, -, -, -, -, hhr⟩ := hpre
  have hb : (stackBelow m0 336).toNat = (rspOf m0).toNat - 336 := stackBelow_toNat hs
  change Apart _ 192 (stackBelow m0 336) (336 + 8) at hrs
  unfold Apart at hrs
  rw [hb] at hrs
  exact ⟨hnw, hrs.imp id fun h => by unfold spAt; omega, hhr⟩

theorem frm_toNat {m0 : MachineData} (g : Geo m0) : (frm m0).toNat = (spAt m0).toNat - 48 :=
  toNat_sub_ofNat (by have := g.s; omega)

/-- What `transcript_observe` changes, as numbers. -/
theorem chg_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    Chg m0 p ↔ ((fsAt m0).toNat ≤ p.toNat ∧ p.toNat < (fsAt m0).toNat + 240) ∨
      ((spAt m0).toNat - 336 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat) := by
  have hb : (stackBelow m0 336).toNat = (spAt m0).toNat - 336 := stackBelow_toNat g.s
  change InRange _ 240 p ∨ InRange (stackBelow m0 336) 336 p ↔ _
  rw [inRange_iff g.h, inRange_iff (by rw [hb]; have := g.s8; have := g.s; omega), hb]
  have := g.s
  omega

/-- The stack's bytes from the frame. -/
theorem stack_frm {m0 : MachineData} (g : Geo m0) {i : Nat} (hi : i < 56) :
    rspOf m0 - BitVec.ofNat 64 observeStackSize + BitVec.ofNat 64 (288 + i) =
      frm m0 + BitVec.ofNat 64 i := by
  have hs := g.s
  have hs8 := g.s8
  have hsb : (rspOf m0 - BitVec.ofNat 64 observeStackSize).toNat = (spAt m0).toNat - 336 :=
    stackBelow_toNat hs
  have e1 : (rspOf m0 - BitVec.ofNat 64 observeStackSize + BitVec.ofNat 64 (288 + i)).toNat =
      (spAt m0).toNat - 48 + i := by
    rw [toNat_add_ofNat' (by rw [hsb]; omega), hsb]
    omega
  have e2 : (frm m0 + BitVec.ofNat 64 i).toNat = (spAt m0).toNat - 48 + i := by
    rw [toNat_add_ofNat' (by rw [frm_toNat g]; omega), frm_toNat g]
  exact BitVec.eq_of_toNat_eq (e1.trans e2.symm)

/-- The frame's mapped bytes: the stack's at the entry. -/
theorem frm_mapped {m0 : MachineData} [Labels] (hpre : ObservePre m0) :
    Mapped m0.dmem (frm m0) 56 := fun i hi => by
  have := hpre.1.2.2 (288 + i) (by show 288 + i < 336 + 8; omega)
  rwa [stack_frm (geo_of hpre) hi] at this

/-- The frame is apart from the state. -/
theorem frm_apart_state {m0 : MachineData} (g : Geo m0) : Apart (frm m0) 56 (fsAt m0) 240 := by
  unfold Apart
  rw [frm_toNat g]
  have := g.hs
  have := g.s
  omega

/-- The entry's environment contains the frame, the state and the scalar. -/
theorem wf_entry [Host] {k : Nat} {m0 : MachineData} (hpre : ObservePre m0) :
    (entryEnv k m0).WF := by
  have g := geo_of hpre
  have hfx : Apart (frm m0) 56 (xAt m0) 24 := by
    unfold Apart
    rw [frm_toNat g]
    have := g.xs
    have := g.s
    omega
  refine Env.wf_of ⟨⟨frm_mapped hpre, ?_⟩, ⟨hpre.2.2.2.1, g.h⟩, ⟨hpre.2.2.2.2.2.1, g.x⟩, trivial⟩ ?_
  · show (frm m0).toNat + 56 ≤ _
    rw [frm_toNat g]
    have := g.s8
    have := g.s
    omega
  · apply List.pairwise_cons.mpr
    refine ⟨?_, List.pairwise_pair.mpr g.hx⟩
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact frm_apart_state g
    · exact hfx

/-- `entryS` describes the entry state. -/
theorem match_entry [Host] {k : Nat} (m0 : MachineData) : Match (entryEnv k m0) entryS m0 :=
  match_ofMachine (m := m0) (regions := regions m0)
    (sregions := [56, 240, 24])
    (known := [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)])
    (labels := []) (bounds := []) (aliases := [])
    ⟨rfl, rfl, rfl, trivial⟩
    ⟨show rspOf m0 = (spAt m0 - 48#64) + BitVec.ofInt 64 48 by
        rw [show BitVec.ofInt 64 48 = 48#64 from rfl]
        exact (BitVec.sub_add_cancel _ _).symm,
      (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial

/-- The return address: the frame's bytes 48 to 55, the entry's 8 bytes at RSP, where memory there
is the entry's. -/
theorem load_ret {env : Env} {m0 : MachineData} (hm0 : Mapped m0.dmem (frm m0) 56)
    (hsame : ∀ j < 8, env.mem0.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)) (hb : env.base 0 = frm m0) :
    env.load 0 48 8 = BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0) := by
  have haddr : ∀ j, frm m0 + BitVec.ofNat 64 (48 + j) = rspOf m0 + BitVec.ofNat 64 j :=
    fun j => by
      rw [← add_ofNat_add]
      congr 1
      rw [frm]
      exact BitVec.sub_add_cancel _ _
  have hget : ∀ j < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj => by
    have := hm0 (48 + j) (by omega)
    rw [haddr] at this
    revert this
    cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) <;> simp
  rw [loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
  unfold Env.load
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [hb, haddr, hsame j hj]

/-- RSP after the return address is popped. -/
theorem frm_add_56 (m0 : MachineData) : frm m0 + BitVec.ofInt 64 56 = rspOf m0 + 8#64 := by
  rw [frm, spAt]
  bv_omega

/-- **A word of the environment's memory** is what the environment loads there. -/
theorem load_of_wordBytes {env : Env} {r off : Nat} {w : UInt64}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) (wordBytes w)) :
    env.load r off 8 = w.toBitVec := by
  refine load_of_wordAt ?_
  rw [WordAt, ← wordBytes_ofBitVec]
  exact h

/-- Byte `t` of a word. -/
theorem getD_wordBytes (w : UInt64) {t : Nat} (ht : t < 8) :
    (wordBytes w).getD t 0 = byteOf w.toBitVec t := by
  rw [show wordBytes w = wordBytes (UInt64.ofBitVec w.toBitVec) from rfl, wordBytes_ofBitVec]
  simp [List.getD_eq_getElem?_getD, ht]

/-- The byte the writes give, over the environment's. -/
theorem getD_memByte [Labels] {env : Env} (ws : List Write) (r : Nat) (b : BitVec 64) (j : Nat) :
    (memByte env ws r b j).getD 0 =
      ((findWrite r j ws).map fun vt => byteOf (vt.1.eval env) vt.2).getD
        ((env.mem0.get? (b + BitVec.ofNat 64 j)).getD 0) := by
  unfold memByte
  cases findWrite r j ws with
  | none => rfl
  | some vt => rfl

/-- The bytes under `stored`'s writes may be any that agree outside them. -/
theorem getD_stored {α : Type} (f : Sym × Nat → α) {a b : α} {count x0 x1 x2 : Sym} {i j : Nat}
    (h : j < 32 + 32 * i ∨ 64 + 32 * i ≤ j → ¬232 ≤ j → a = b) :
    ((stored count x0 x1 x2 i j).map f).getD a = ((stored count x0 x1 x2 i j).map f).getD b := by
  unfold stored
  by_cases h232 : 232 ≤ j
  · rw [ite_pos' h232]
    rfl
  · rw [ite_neg' h232]
    by_cases hout : j < 32 + 32 * i ∨ 64 + 32 * i ≤ j
    · rw [ite_pos' hout]
      exact h hout h232
    · rw [ite_neg' hout]
      split_ifs <;> rfl

/-- A byte of a limb the entry's environment loads from the scalar. -/
theorem byteOf_scalar [Host] {k : Nat} {m0 : MachineData} {o t : Nat} (ht : t < 8)
    (ho : o + 8 ≤ 24) :
    byteOf ((entryEnv k m0).load 2 o 8) t = (scalar m0).getD (o + t) 0 := by
  rw [byteOf_load ht (by omega), scalar, getD_bytesOf _ _ (by omega)]
  rfl

/-- **The state's bytes after the scalar is stored**: where the newest writes over `P` are the
count `w`, the limbs at `X` and the tag at lanes `4 i` (`stored`), the 240 bytes are `P` with the
scalar and its tag written at byte `32 + 32 i`, and the count. -/
theorem stored_bytes [Labels] {env : Env} {d : DataMem} {a : BitVec 64} {P X : List UInt8}
    {i : Nat} {count x0 x1 x2 : Sym} {w : UInt64} (hP : P.length = 240) (hX : X.length = 24)
    (hi : i < 4)
    (hmem : ∀ j < 240, (d.get? (a + BitVec.ofNat 64 j)).getD 0 =
      ((stored count x0 x1 x2 i j).map fun vt => byteOf (vt.1.eval env) vt.2).getD (P.getD j 0))
    (hc : count.eval env = w.toBitVec)
    (h0 : ∀ t < 8, byteOf (x0.eval env) t = X.getD t 0)
    (h1 : ∀ t < 8, byteOf (x1.eval env) t = X.getD (8 + t) 0)
    (h2 : ∀ t < 8, byteOf (x2.eval env) t = X.getD (16 + t) 0) :
    bytesOf d a 240 = writeAt (writeAt P (32 + 32 * i) (X ++ wordBytes 1)) 232 (wordBytes w) := by
  have hsrc : (X ++ wordBytes 1).length = 32 := by rw [List.length_append, hX, length_wordBytes]
  have hlen : (writeAt P (32 + 32 * i) (X ++ wordBytes 1)).length = 240 := by
    rw [length_writeAt (by rw [hsrc, hP]; omega), hP]
  refine ext_getD (by rw [length_bytesOf, length_writeAt (by rw [length_wordBytes, hlen]), hlen])
    fun j hj => ?_
  rw [length_bytesOf] at hj
  rw [getD_bytesOf _ _ hj, hmem j hj, getD_writeAt _ _ _ _ (by rw [length_wordBytes, hlen]),
    length_wordBytes, getD_writeAt _ _ _ _ (by rw [hsrc, hP]; omega), hsrc, stored]
  by_cases h232 : 232 ≤ j
  · rw [ite_pos' h232, ite_pos' (show 232 ≤ j ∧ j < 232 + 8 from ⟨h232, by omega⟩), getD_wordBytes _ (by omega)]
    simp only [Option.map_some, Option.getD_some, hc]
  · rw [ite_neg' h232, ite_neg' (show ¬(232 ≤ j ∧ j < 232 + 8) by omega)]
    by_cases hout : j < 32 + 32 * i ∨ 64 + 32 * i ≤ j
    · rw [ite_pos' hout, ite_neg' (show ¬(32 + 32 * i ≤ j ∧ j < 32 + 32 * i + 32) by omega)]
      rfl
    · rw [ite_neg' hout, ite_pos' (show 32 + 32 * i ≤ j ∧ j < 32 + 32 * i + 32 by omega)]
      simp only [List.getD_eq_getElem?_getD] at h0 h1 h2 ⊢
      by_cases h40 : j < 40 + 32 * i
      · rw [ite_pos' h40, List.getElem?_append_left (by omega)]
        simpa using h0 (j - (32 + 32 * i)) (by omega)
      · rw [ite_neg' h40]
        by_cases h48 : j < 48 + 32 * i
        · rw [ite_pos' h48, List.getElem?_append_left (by omega)]
          simpa [show j - (32 + 32 * i) = 8 + (j - (40 + 32 * i)) by omega] using
            h1 (j - (40 + 32 * i)) (by omega)
        · rw [ite_neg' h48]
          by_cases h56 : j < 56 + 32 * i
          · rw [ite_pos' h56, List.getElem?_append_left (by omega)]
            simpa [show j - (32 + 32 * i) = 16 + (j - (48 + 32 * i)) by omega] using
              h2 (j - (48 + 32 * i)) (by omega)
          · rw [ite_neg' h56, List.getElem?_append_right (by omega), hX,
              show j - (32 + 32 * i) - 24 = j - (56 + 32 * i) by omega]
            have := getD_wordBytes 1 (t := j - (56 + 32 * i)) (by omega)
            simp only [List.getD_eq_getElem?_getD] at this
            simpa [Sym.eval] using this.symm

/-! ## Places -/

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt (Host.prog) (k + b0Offset) :=
  b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb1 (hp : Placed code k) : b1.IsInfixAt (Host.prog) (k + b1Offset) :=
  b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb2 (hp : Placed code k) : b2.IsInfixAt (Host.prog) (k + b2Offset) :=
  b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb3 (hp : Placed code k) : b3.IsInfixAt (Host.prog) (k + b3Offset) :=
  b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb4 (hp : Placed code k) : b4.IsInfixAt (Host.prog) (k + b4Offset) :=
  b4_in_code.trans hp.1 (List.cons_ne_nil _ _)
theorem hb5 (hp : Placed code k) : b5.IsInfixAt (Host.prog) (k + b5Offset) :=
  b5_in_code.trans hp.1 (List.cons_ne_nil _ _)

theorem lbl_entry (hp : Placed code k) :
    Labels.label entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label entry_at
theorem lbl_3 (hp : Placed code k) : Labels.label label_3 = Host.addrOf (k + b4Offset) :=
  hp.label label_3_at
theorem lbl_4 (hp : Placed code k) : Labels.label label_4 = Host.addrOf (k + b5Offset) :=
  hp.label label_4_at

end

end Observe

end NativeRustcProverX64.Transcript
