module

public import NativeProver.Transcript.Bytes
public import NativeRustcArm.Hasher.Bytes
public import NativeRustcArm.Hasher.UpdateGeom
public import NativeRustcProverArm.Transcript.Proof.Rodata
public import NativeRustcProverArm.Transcript.Proof.ObserveExec

/-!
# `transcript_observe`: its contract and its states

The contract (`ObservePre`, `ObservePost`): a state of a sponge with no grind's challenge waiting
at X0 and a scalar at X1, and on return the state of the sponge that absorbed it.

`FiatShamirState::observe` on the state's 240 bytes (`observeBytes`): `duplexBytes` when four
scalars wait (`countOf`), then the scalar's limbs, its tag and the count (`tailBytes`). On a state
of a sponge it gives a state of `observed` (`stateBytes_observeBytes`), and the bytes the code
branches on are the tag `0` and a count of at most four (`ready_of_stateBytes`).

The addresses `ObservePre` places, as numbers (`Geo`, `geo_of`), and the state at `.LObserve_4`
with `c` scalars waiting (`Tail`): the limbs in X20 to X22, the entry's registers in the frame.
The blocks' places and labels in the program (`hb<k>`, `lbl_*`).
-/

namespace NativeRustcProverArm.Transcript

open NativeRustc NativeRustcArm ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.Arm
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- `transcript_observe`'s precondition. -/
def ObservePre [Labels] (m : MachineData) : Prop :=
  let fs := m.regs.X0.toBitVec; let x := m.regs.X1.toBitVec
  StackOk m observeStackSize ∧ RcAt m observeStackSize ∧
    (∃ sponge, StateBytes (bytesOf m.dmem fs 240) sponge ∧ sponge.ground = none) ∧
    Mapped m.dmem fs 240 ∧ NoWrap fs 240 ∧ Mapped m.dmem x 24 ∧ NoWrap x 24 ∧ Apart fs 240 x 24 ∧
    Apart fs 240 (stackBelow m observeStackSize) observeStackSize ∧
    Apart x 24 (stackBelow m observeStackSize) observeStackSize ∧ Apart fs 240 rcAddr 192

/-- `transcript_observe`'s postcondition. -/
def ObservePost (m m' : MachineData) : Prop :=
  let fs := m.regs.X0.toBitVec; let x := m.regs.X1.toBitVec
  (∀ sponge (s : E), StateBytes (bytesOf m.dmem fs 240) sponge → sponge.ground = none →
      bytesOf m.dmem x 24 = s.toBytes → StateBytes (bytesOf m'.dmem fs 240) (observed sponge s)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange fs 240 p ∨ InRange (stackBelow m observeStackSize)
      observeStackSize p) ∧ Saved m m'

end

namespace Observe

open NativeProver.Transcript NativeRustcArm.Hasher NativeRustcArm.Sym

@[expose] public section

/-! ## `observe` on the state's bytes -/

/-- The count of waiting scalars a state's bytes hold. -/
def countOf (H : List UInt8) : Nat := (littleEndianLane (H.drop 232) 0).toNat

/-- `duplex` on a state's bytes: the lanes permuted, then the rate and the count zeroed. -/
def duplexBytes (H : List UInt8) : List UInt8 :=
  writeAt (writeAt (writeAt H 32 (Keccak.keccakF ((H.drop 32).take 200))) 32
    (List.replicate 128 0)) 232 (wordBytes 0)

/-- `absorb`'s writes on a state's bytes with `c` scalars waiting: the scalar's bytes `X` and the
tag of a sent scalar at lane `4 c`, then the count. -/
def tailBytes (H X : List UInt8) (c : Nat) : List UInt8 :=
  writeAt (writeAt H (32 * c + 32) (X ++ wordBytes 1)) 232 (wordBytes (c + 1).toUInt64)

/-- `FiatShamirState::observe` on a state's bytes `H` and a scalar's bytes `X`. -/
def observeBytes (H X : List UInt8) : List UInt8 :=
  if countOf H = 4 then tailBytes (duplexBytes H) X 0 else tailBytes H X (countOf H)

end

public section

/-- A write inside the middle of three lists is a write on the middle one. -/
private theorem writeAt_mid {G A W src : List UInt8} {g o : Nat} (hG : G.length = g)
    (h : o + src.length ≤ A.length) :
    writeAt (G ++ A ++ W) (g + o) src = G ++ writeAt A o src ++ W := by
  subst hG
  simp only [writeAt, List.append_assoc, List.take_append, List.drop_append]
  rw [List.take_of_length_le (by omega), List.drop_of_length_le (by omega), List.nil_append,
    show G.length + o - G.length = o by omega, show o - A.length = 0 by omega,
    show G.length + o + src.length - G.length = o + src.length by omega,
    show o + src.length - A.length = 0 by omega, List.take_zero, List.drop_zero, List.nil_append]

/-- A write over a whole list is what it writes. -/
private theorem writeAt_all {A src : List UInt8} (h : src.length = A.length) : writeAt A 0 src = src := by
  simp [writeAt, h]

/-- A write over the last of two lists replaces it. -/
private theorem writeAt_last {P W W' : List UInt8} {p : Nat} (hP : P.length = p)
    (h : W'.length = W.length) : writeAt (P ++ W) p W' = P ++ W' := by
  subst hP
  simp [writeAt, h]

/-- `absorb`'s writes on the ground, the lanes and the count: the scalar and its tag in the
lanes, and the count. -/
theorem tailBytes_append {G A W X : List UInt8} {c : Nat} (hG : G.length = 32)
    (hA : A.length = 200) (hW : W.length = 8) (hX : X.length = 24) (hc : c < 4) :
    tailBytes (G ++ A ++ W) X c =
      G ++ writeAt A (32 * c) (X ++ wordBytes 1) ++ wordBytes (c + 1).toUInt64 := by
  have hsrc : (X ++ wordBytes 1).length = 32 := by rw [List.length_append, hX, length_wordBytes]
  have hA' : (writeAt A (32 * c) (X ++ wordBytes 1)).length = 200 := by
    rw [length_writeAt (by omega), hA]
  rw [tailBytes, Nat.add_comm (32 * c) 32, writeAt_mid hG (by omega),
    writeAt_last (by rw [List.length_append, hG, hA']) (by rw [length_wordBytes, hW])]

/-- `duplex` on the ground, the lanes and the count: `duplexLanes` of the lanes, no scalar
waiting. -/
theorem duplexBytes_append {G W : List UInt8} (L : KeccakState) (hG : G.length = 32)
    (hW : W.length = 8) :
    duplexBytes (G ++ lanesBytes L ++ W) = G ++ lanesBytes (duplexLanes L) ++ wordBytes 0 := by
  have hA := length_lanesBytes L
  have hK := length_lanesBytes (keccakF1600 L)
  have hsub : ((G ++ lanesBytes L ++ W).drop 32).take 200 = lanesBytes L := by
    rw [List.append_assoc, List.drop_left' hG, List.take_left' hA]
  have hzero : writeAt (lanesBytes (keccakF1600 L)) 0 (List.replicate 128 0) =
      lanesBytes (duplexLanes L) := by
    rw [duplexLanes, lanesBytes_zeroRate]
    simp [writeAt]
  rw [duplexBytes, hsub, keccakF_lanesBytes, show 32 = 32 + 0 from rfl,
    writeAt_mid hG (by rw [hK, hA]; exact Nat.le_refl _), writeAt_all (by rw [hK, hA]),
    writeAt_mid hG (by rw [hK, List.length_replicate]; decide), hzero,
    writeAt_last (by rw [List.length_append, hG, length_lanesBytes]; rfl)
      (by rw [length_wordBytes, hW])]

/-- **A byte after `duplex`**: zero in the rate and the count, the permutation's in the capacity,
else the state's. -/
theorem getD_duplexBytes {H : List UInt8} (hH : H.length = 240) {j : Nat} (hj : j < 240) :
    (duplexBytes H).getD j 0 =
      if (32 ≤ j ∧ j < 160) ∨ 232 ≤ j then 0
      else if 32 ≤ j then (Keccak.keccakF ((H.drop 32).take 200)).getD (j - 32) 0
      else H.getD j 0 := by
  have hK : (Keccak.keccakF ((H.drop 32).take 200)).length = 200 := by
    rw [Keccak.keccakF, Keccak.length_stateBytes]
  have h1 : (writeAt H 32 (Keccak.keccakF ((H.drop 32).take 200))).length = 240 := by
    rw [length_writeAt (by rw [hK, hH]; decide), hH]
  have h2 : (writeAt (writeAt H 32 (Keccak.keccakF ((H.drop 32).take 200))) 32
      (List.replicate 128 0)).length = 240 := by
    rw [length_writeAt (by rw [List.length_replicate, h1]; decide), h1]
  have hzero : ∀ (n i : Nat), (List.replicate n (0 : UInt8)).getD i 0 = 0 := fun n i => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  rw [duplexBytes, getD_writeAt _ _ _ _ (by rw [h2, length_wordBytes]), length_wordBytes,
    getD_writeAt _ _ _ _ (by rw [List.length_replicate, h1]; decide), List.length_replicate,
    getD_writeAt _ _ _ _ (by rw [hK, hH]; decide), hK,
    show wordBytes (0 : UInt64) = List.replicate 8 0 from rfl, hzero, hzero]
  by_cases ha : 232 ≤ j
  · rw [ite_pos' (c := 232 ≤ j ∧ j < 232 + 8) (by omega), ite_pos' (Or.inr ha)]
  · rw [ite_neg' (c := 232 ≤ j ∧ j < 232 + 8) (by omega)]
    by_cases hb : 32 ≤ j ∧ j < 160
    · rw [ite_pos' (c := 32 ≤ j ∧ j < 32 + 128) (by omega), ite_pos' (Or.inl hb)]
    · rw [ite_neg' (c := 32 ≤ j ∧ j < 32 + 128) (by omega),
        ite_neg' (c := (32 ≤ j ∧ j < 160) ∨ 232 ≤ j) (by omega)]
      by_cases hc : 32 ≤ j
      · rw [ite_pos' (c := 32 ≤ j ∧ j < 32 + 200) (by omega), ite_pos' hc]
      · rw [ite_neg' (c := 32 ≤ j ∧ j < 32 + 200) (by omega), ite_neg' hc]

theorem length_duplexBytes {H : List UInt8} (hH : H.length = 240) :
    (duplexBytes H).length = 240 := by
  have hK : (Keccak.keccakF ((H.drop 32).take 200)).length = 200 := by
    rw [Keccak.keccakF, Keccak.length_stateBytes]
  have h1 : (writeAt H 32 (Keccak.keccakF ((H.drop 32).take 200))).length = 240 := by
    rw [length_writeAt (by rw [hK, hH]; decide), hH]
  have h2 : (writeAt (writeAt H 32 (Keccak.keccakF ((H.drop 32).take 200))) 32
      (List.replicate 128 0)).length = 240 := by
    rw [length_writeAt (by rw [List.length_replicate, h1]; decide), h1]
  rw [duplexBytes, length_writeAt (by rw [h2, length_wordBytes]), h2]

/-- No scalar waits after `duplex`. -/
theorem drop_duplexBytes {H : List UInt8} (hH : H.length = 240) :
    (duplexBytes H).drop 232 = wordBytes 0 :=
  ext_getD (by rw [List.length_drop, length_duplexBytes hH, length_wordBytes]) fun j hj => by
    rw [List.length_drop, length_duplexBytes hH] at hj
    rw [Native.Keccak.Proof.getD_drop, getD_duplexBytes hH (by omega),
      ite_pos' (Or.inr (by omega)), show wordBytes (0 : UInt64) = List.replicate 8 0 from rfl,
      List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl

/-- The count a state of a sponge holds is the number of its waiting scalars. -/
theorem countOf_append {G A : List UInt8} (hGA : (G ++ A).length = 232) (w : UInt64) :
    countOf (G ++ A ++ wordBytes w) = w.toNat := by
  rw [countOf, List.drop_left' hGA, littleEndianLane_wordBytes]

/-- **What the code branches on**, in a state of a sponge with no grind's challenge waiting: the
tag `0`, and a count of at most four. -/
theorem ready_of_stateBytes {H : List UInt8} {sponge : Sponge} (h : StateBytes H sponge)
    (hg : sponge.ground = none) :
    H.length = 240 ∧ H.take 8 = wordBytes 0 ∧ countOf H ≤ 4 ∧
      H.drop 232 = wordBytes (countOf H).toUInt64 := by
  have hlen := length_stateBytes h
  obtain ⟨spare, hspare, hholds, rfl⟩ := holds_of_stateBytes h
  have hGA : (groundBytes sponge.ground spare ++ lanesBytes (duplexInput sponge)).length = 232 := by
    rw [List.length_append, length_groundBytes _ hspare, length_lanesBytes]
    rfl
  have hc := countOf_append hGA sponge.pending.length.toUInt64
  rw [hholds.nPending] at hc
  refine ⟨hlen, ?_, by rw [hc]; exact hholds.bound, ?_⟩
  · rw [hg, groundBytes_none, List.append_assoc, List.append_assoc,
      List.take_left' (length_wordBytes 0)]
  · rw [hc, List.drop_left' hGA]

/-- **`observe` on the bytes of a state of a sponge** gives a state of the sponge that absorbed
the scalar. -/
theorem stateBytes_observeBytes {H : List UInt8} {sponge : Sponge} (h : StateBytes H sponge)
    (x : E) : StateBytes (observeBytes H x.toBytes) (observed sponge x) := by
  obtain ⟨spare, hspare, hholds, rfl⟩ := holds_of_stateBytes h
  have hG := length_groundBytes sponge.ground hspare
  have hGA : (groundBytes sponge.ground spare ++ lanesBytes (duplexInput sponge)).length = 232 := by
    rw [List.length_append, hG, length_lanesBytes]
    rfl
  have hc := countOf_append hGA sponge.pending.length.toUInt64
  rw [hholds.nPending] at hc
  have hres := stateBytes_of_holds (holds_observed hholds x) hspare
  have htag : dsObserve.toUInt64 = 1 := rfl
  rw [htag] at hres
  rw [observeBytes, hc]
  by_cases hn : sponge.pending.length = 4
  · have hn4 : sponge.pending.length.toUInt64 = 4 := (holds_count_eq_four hholds).mpr hn
    rw [absorbLanes, absorbCount, ite_pos' hn4, ite_pos' hn4,
      lanesBytes_writeScalar _ (by decide)] at hres
    rw [ite_pos' hn, duplexBytes_append _ hG (length_wordBytes _),
      tailBytes_append hG (length_lanesBytes _) (length_wordBytes _) (length_toBytes x)
        (by decide)]
    exact hres
  · have hn4 : ¬ sponge.pending.length.toUInt64 = 4 := mt (holds_count_eq_four hholds).mp hn
    have hlt : sponge.pending.length < 4 := Nat.lt_of_le_of_ne hholds.bound hn
    have hsucc : sponge.pending.length.toUInt64 + 1 = (sponge.pending.length + 1).toUInt64 := by
      simp [Nat.toUInt64_eq]
    rw [absorbLanes, absorbCount, ite_neg' hn4, ite_neg' hn4, hholds.nPending,
      lanesBytes_writeScalar _ hlt, hsucc] at hres
    rw [ite_neg' hn, tailBytes_append hG (length_lanesBytes _) (length_wordBytes _)
      (length_toBytes x) hlt]
    exact hres

end

@[expose] public section

/-! ## Where things are -/

/-- The state's address at the entry. -/
def fsAt (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
/-- The scalar's address at the entry. -/
def xAt (m : MachineData) : BitVec 64 := m.regs.X1.toBitVec
/-- SP at the entry. -/
def spAt (m : MachineData) : BitVec 64 := m.regs.SP.toBitVec

/-- The state's bytes in `m`. -/
def stateOf (m0 m : MachineData) : List UInt8 := bytesOf m.dmem (fsAt m0) 240

/-- The scalar's bytes at the entry. -/
def scalarOf (m0 : MachineData) : List UInt8 := bytesOf m0.dmem (xAt m0) 24

/-- What the call changes: the state and the 240 bytes of stack below SP. -/
def Chg (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (fsAt m0) 240 p ∨ InRange (spAt m0 - 240#64) 240 p

/-- `ObservePre`'s addresses as numbers. -/
structure Geo [Labels] (m0 : MachineData) : Prop where
  f : (fsAt m0).toNat + 240 ≤ 2 ^ 64
  x : (xAt m0).toNat + 24 ≤ 2 ^ 64
  s : 240 ≤ (spAt m0).toNat
  al : (spAt m0).toNat % 16 = 0
  fx : (fsAt m0).toNat + 240 ≤ (xAt m0).toNat ∨ (xAt m0).toNat + 24 ≤ (fsAt m0).toNat
  fs : (fsAt m0).toNat + 240 ≤ (spAt m0).toNat - 240 ∨ (spAt m0).toNat ≤ (fsAt m0).toNat
  xs : (xAt m0).toNat + 24 ≤ (spAt m0).toNat - 240 ∨ (spAt m0).toNat ≤ (xAt m0).toNat
  r : rcAddr.toNat + 192 ≤ 2 ^ 64
  rs : rcAddr.toNat + 192 ≤ (spAt m0).toNat - 240 ∨ (spAt m0).toNat ≤ rcAddr.toNat
  fr : (fsAt m0).toNat + 240 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (fsAt m0).toNat

/-- **`.LObserve_4`**, `c` scalars waiting in the state's bytes `H`: the lane of the write in X0,
the state in X19, the scalar's limbs in X21, X22 and X20, the entry's registers in the frame. -/
structure Tail (m0 : MachineData) (c : Nat) (H : List UInt8) (m : MachineData) : Prop where
  lt : c < 4
  x0 : (m.regs.getXReg .X0).toBitVec = BitVec.ofNat 64 (4 * c)
  x19 : (m.regs.getXReg .X19).toBitVec = fsAt m0
  sp : m.regs.SP.toBitVec = spAt m0 - 48#64
  limbs : ∀ p ∈ limbRegs, ∀ i < 8,
    byteOf (m.regs.getXReg p.2).toBitVec i = (scalarOf m0).getD (p.1 + i) 0
  saved : ∀ r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28], m.regs.getXReg r = m0.regs.getXReg r
  frame : ∀ p ∈ slots, BytesAt m.dmem (spAt m0 - 48#64 + BitVec.ofNat 64 p.1)
    ((List.range 8).map (byteOf (m0.regs.getXReg p.2).toBitVec))
  same : SameOutside m0.dmem m.dmem (Chg m0)
  kept : Kept m0.dmem m.dmem
  bytes : stateOf m0 m = H
  count : H.drop 232 = wordBytes c.toUInt64

/-- The environment of the entry state: the frame, the state and the scalar. -/
abbrev entryEnv (m0 : MachineData) : Env :=
  Env.ofMachine m0 [(spAt m0 - 48#64, 48), (fsAt m0, 240), (xAt m0, 24)]

/-- **After the prologue**, before any write in the state: the state in X19, the scalar's limbs in
X21, X22 and X20, the entry's registers in the frame, and memory outside the frame as at the
entry. -/
structure Framed (m0 m : MachineData) : Prop where
  x19 : (m.regs.getXReg .X19).toBitVec = fsAt m0
  sp : m.regs.SP.toBitVec = spAt m0 - 48#64
  limbs : ∀ p ∈ limbRegs, ∀ i < 8,
    byteOf (m.regs.getXReg p.2).toBitVec i = (scalarOf m0).getD (p.1 + i) 0
  saved : ∀ r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28], m.regs.getXReg r = m0.regs.getXReg r
  frame : ∀ p ∈ slots, BytesAt m.dmem (spAt m0 - 48#64 + BitVec.ofNat 64 p.1)
    ((List.range 8).map (byteOf (m0.regs.getXReg p.2).toBitVec))
  same : SameOutside m0.dmem m.dmem (InRange (spAt m0 - 48#64) 48)
  kept : Kept m0.dmem m.dmem

end

public section

section
variable [Labels]

theorem geo_of {m0 : MachineData} (hpre : ObservePre m0) : Geo m0 := by
  obtain ⟨⟨hal, hs, -⟩, ⟨-, hr, hrs⟩, -, -, hf, -, hx, hfx, hfs, hxs, hfr⟩ := hpre
  have hs' : 240 ≤ m0.regs.SP.toNat := hs
  have hb : (stackBelow m0 observeStackSize).toNat = m0.regs.SP.toNat - 240 :=
    Hasher.Update.stackBelow_toNat hs'
  unfold Apart at hfs hxs hrs
  rw [hb] at hfs hxs hrs
  have e1 : (spAt m0).toNat = m0.regs.SP.toNat := rfl
  have hu : observeStackSize = 240 := rfl
  refine ⟨hf, hx, hs', hal, hfx, ?_, ?_, hr, ?_, hfr⟩
  · rw [e1]
    exact hfs.imp id fun h => by unfold fsAt; omega
  · rw [e1]
    exact hxs.imp id fun h => by unfold xAt; omega
  · rw [e1]
    exact hrs.imp id fun h => by omega

theorem toNat_sp_sub {m0 : MachineData} (g : Geo m0) {j : Nat} (hj : j ≤ 240) :
    (spAt m0 - BitVec.ofNat 64 j).toNat = (spAt m0).toNat - j :=
  Hasher.Update.toNat_sub_ofNat (by have := g.s; omega)

/-- What the call changes, as numbers. -/
theorem chg_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    Chg m0 p ↔ ((fsAt m0).toNat ≤ p.toNat ∧ p.toNat < (fsAt m0).toNat + 240) ∨
      ((spAt m0).toNat - 240 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat) := by
  have h240 := toNat_sp_sub g (Nat.le_refl 240)
  unfold Chg
  rw [inRange_iff g.f, inRange_iff (by rw [h240]; have := (spAt m0).isLt; omega), h240]
  have := g.s
  omega

/-- The frame's bytes are data memory. -/
theorem mapped_frame {m0 : MachineData} (hpre : ObservePre m0) :
    Mapped m0.dmem (spAt m0 - 48#64) 48 := fun i hi => by
  have := hpre.1.2.2 (192 + i) (by show 192 + i < 240; omega)
  rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 observeStackSize + BitVec.ofNat 64 (192 + i) =
    spAt m0 - 48#64 + BitVec.ofNat 64 i from by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, spAt, observeStackSize,
        keccakFCallSize]
      have := m0.regs.SP.toBitVec.isLt
      omega] at this

/-- The frame, as numbers. -/
theorem frame_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    InRange (spAt m0 - 48#64) 48 p ↔
      (spAt m0).toNat - 48 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat := by
  have h48 := toNat_sp_sub g (j := 48) (by decide)
  rw [inRange_iff (by rw [h48]; have := (spAt m0).isLt; omega), h48]
  have := g.s
  omega

/-- The environment of the entry state is well formed. -/
theorem wf_entry {m0 : MachineData} (hpre : ObservePre m0) : (entryEnv m0).WF := by
  have g := geo_of hpre
  have h48 := toNat_sp_sub g (j := 48) (by decide)
  have hs := g.s
  refine Env.wf_of ⟨⟨mapped_frame hpre, by show _ + 48 ≤ _; rw [h48]; have := (spAt m0).isLt; omega⟩,
    ⟨hpre.2.2.2.1, g.f⟩, ⟨hpre.2.2.2.2.2.1, g.x⟩, trivial⟩
    (List.pairwise_cons.mpr ⟨fun e he => ?_, List.pairwise_pair.mpr g.fx⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · show (spAt m0 - 48#64).toNat + 48 ≤ (fsAt m0).toNat ∨
      (fsAt m0).toNat + 240 ≤ (spAt m0 - 48#64).toNat
    rw [h48]; have := g.fs; omega
  · show (spAt m0 - 48#64).toNat + 48 ≤ (xAt m0).toNat ∨
      (xAt m0).toNat + 24 ≤ (spAt m0 - 48#64).toNat
    rw [h48]; have := g.xs; omega

/-- `entryS` describes the entry state. -/
theorem match_entryS {m0 : MachineData} (g : Geo m0) : Match (entryEnv m0) entryS m0 := by
  have h48 := toNat_sp_sub g (j := 48) (by decide)
  have hbF : (entryEnv m0).base 0 = spAt m0 - 48#64 := Env.base_ofMachine m0 _ _ rfl
  have hbS : (entryEnv m0).base 1 = fsAt m0 := Env.base_ofMachine m0 _ _ rfl
  have hbX : (entryEnv m0).base 2 = xAt m0 := Env.base_ofMachine m0 _ _ rfl
  exact match_ofMachine
    ⟨rfl, fun _ => by rw [h48]; have := g.al; have := g.s; omega, rfl, by simp, rfl, by simp,
      trivial⟩
    (by
      simp only [Sym.eval, hbF]
      show spAt m0 = spAt m0 - 48#64 + 48#64
      exact (BitVec.sub_add_cancel _ _).symm)
    ⟨by simp only [Sym.eval, hbS]; simp [fsAt]; rfl, by simp only [Sym.eval, hbX]; simp [xAt]; rfl,
      trivial⟩ trivial trivial trivial

/-- **A state the entry's environment describes, with the prologue's writes alone**, is
`Framed`. -/
theorem framed_of_match {m0 m : MachineData} (hpre : ObservePre m0) {S : SState}
    (hm : Match (entryEnv m0) S m) (hmem : S.mem = frameMem)
    (h19 : S.reg .X19 = some (.ptr 1 0)) (h20 : S.reg .X20 = some (.load 2 16 8))
    (h21 : S.reg .X21 = some (.load 2 0 8)) (h22 : S.reg .X22 = some (.load 2 8 8))
    (hsp : S.sp = .ptr 0 0)
    (hat : ∀ r ∈ [XReg.X23, .X24, .X25, .X26, .X27, .X28], S.reg r = some (.reg r)) :
    Framed m0 m := by
  have g := geo_of hpre
  have hwf := wf_entry hpre
  have hbF : (entryEnv m0).base 0 = spAt m0 - 48#64 := Env.base_ofMachine m0 _ _ rfl
  have hbS : (entryEnv m0).base 1 = fsAt m0 := Env.base_ofMachine m0 _ _ rfl
  have hbX : (entryEnv m0).base 2 = xAt m0 := Env.base_ofMachine m0 _ _ rfl
  have hlimb : ∀ o i, i < 8 → o + 8 ≤ 24 →
      byteOf ((entryEnv m0).load 2 o 8) i = (scalarOf m0).getD (o + i) 0 := fun o i hi ho => by
    rw [byteOf_load hi (Nat.le_refl 8), hbX, scalarOf, getD_bytesOf _ _ (by omega)]
    rfl
  refine ⟨?_, ?_, fun p hp i hi => ?_, fun r hr => Match.reg_atom hm (hat r hr), fun p hp => ?_,
    fun p hp => hm.get?_mem0 hwf fun hw => hp ((frame_iff g p).mpr ?_), hm.kept hwf⟩
  · rw [hm.regs .X19 _ h19]
    simp only [Sym.eval, hbS]
    simp
  · rw [hm.sp, hsp]
    simp only [Sym.eval, hbF]
    simp
  · simp only [limbRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hm.regs .X21 _ h21]; exact hlimb 0 i hi (by decide)
    · rw [hm.regs .X22 _ h22]; exact hlimb 8 i hi (by decide)
    · rw [hm.regs .X20 _ h20]; exact hlimb 16 i hi (by decide)
  · have hle : p.1 + 8 ≤ 48 := by
      simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with h | h | h | h | h | h <;> rw [h] <;> decide
    exact hm.bytesAt_write (r := 0) (o := p.1) (n := 8) (sz := 48) rfl hle
      (by rw [hmem]; exact findWrite_frame p hp)
  · have h48 := toNat_sp_sub g (j := 48) (by decide)
    have := written_in (r := 0) (h := spAt m0 - 48#64) (sz := 48) rfl
      (by rw [hmem]; exact frameMem_in) hw
    have := g.s
    omega

/-- Memory outside the state and the stack is as at the entry. -/
theorem Framed.chg {m0 m : MachineData} (g : Geo m0) (h : Framed m0 m) :
    SameOutside m0.dmem m.dmem (Chg m0) := fun p hp =>
  h.same p fun hf => hp (by
    rw [chg_iff g]
    rw [frame_iff g] at hf
    omega)

/-- The state's bytes are as at the entry. -/
theorem Framed.state {m0 m : MachineData} (g : Geo m0) (h : Framed m0 m) :
    stateOf m0 m = stateOf m0 m0 :=
  bytesOf_congr fun i hi => h.same _ (by
    rw [frame_iff g, toNat_add_ofNat' (by have := g.f; omega)]
    have := g.fs
    have := g.s
    omega)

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
theorem hb4 (hp : Placed code k) : b4.IsInfixAt Host.prog (k + b4Offset) :=
  b4_in_code.trans hp.1 (by simp [b4])
theorem hb5 (hp : Placed code k) : b5.IsInfixAt Host.prog (k + b5Offset) :=
  b5_in_code.trans hp.1 (by simp [b5])

theorem lbl_entry (hp : Placed code k) : Labels.label entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label entry_at
theorem lbl_3 (hp : Placed code k) : Labels.label label_3 = Host.addrOf (k + b4Offset) :=
  hp.label label_3_at
theorem lbl_4 (hp : Placed code k) : Labels.label label_4 = Host.addrOf (k + b5Offset) :=
  hp.label label_4_at

end

end Observe

end NativeRustcProverArm.Transcript
