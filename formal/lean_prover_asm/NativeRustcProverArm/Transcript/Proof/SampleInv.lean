module

public import ProverAsm.Statement.Transcript.Arm
public import NativeProver.Transcript.Bytes
public import NativeRustcArm.Hasher.Bytes
public import NativeRustcProverArm.Transcript.Proof.SampleExec

/-!
# `transcript_sample`: its contract, where things are, what a run leaves

The contract (`SamplePre`, `SamplePost`): a state of a sponge at X0 and three writable words at
X1 become the sponge `sampled` leaves and its challenge.

From the entry state `m0` (state at `fsAt m0`, output at `oAt m0`, SP `spAt m0`; the frame of 32
bytes at `frAt m0`): `SamplePre`'s addresses as numbers (`Geo`, `geo_of`), the environment of the
symbolic states (`regions`, `wf_regions`, `outside_regions`), the blocks' places and labels
(`hb<k>`, `lbl_*`).

The state's 240 bytes are four fields (`bytesOf_state`, `fields_of_eq`): the tag of `ground`, its
three words, the lanes and the count. A run leaves one of two states, by the tag:
- `Taken`: a challenge waited. The tag is zeroed and the challenge's words are copied out
  (`stateBytes_taken`).
- `Drawn`: none waited. The lanes are permuted and their rate zeroed, the count is zeroed and the
  permutation's challenge is written out (`stateBytes_drawn`).
-/

namespace NativeRustcProverArm.Transcript

open NativeRustc NativeRustcArm NativeRustcArm.Sym NativeRustcArm.Hasher
open ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.Arm NativeProver.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

section
variable [Labels]

/-- `transcript_sample`'s precondition. -/
def SamplePre (m : MachineData) : Prop :=
  let fs := m.regs.X0.toBitVec; let o := m.regs.X1.toBitVec
  StackOk m sampleStackSize ∧ RcAt m sampleStackSize ∧
    (∃ sponge, StateBytes (bytesOf m.dmem fs 240) sponge) ∧ Mapped m.dmem fs 240 ∧ NoWrap fs 240 ∧
    Mapped m.dmem o 24 ∧ NoWrap o 24 ∧ Apart fs 240 o 24 ∧
    Apart fs 240 (stackBelow m sampleStackSize) sampleStackSize ∧
    Apart o 24 (stackBelow m sampleStackSize) sampleStackSize ∧ Apart fs 240 rcAddr 192 ∧
    Apart o 24 rcAddr 192

/-- `transcript_sample`'s postcondition. -/
def SamplePost (m m' : MachineData) : Prop :=
  let fs := m.regs.X0.toBitVec; let o := m.regs.X1.toBitVec
  (∀ sponge, StateBytes (bytesOf m.dmem fs 240) sponge →
      BytesAt m'.dmem o (sampled sponge).1.toBytes ∧
        StateBytes (bytesOf m'.dmem fs 240) (sampled sponge).2) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange fs 240 p ∨ InRange o 24 p ∨
      InRange (stackBelow m sampleStackSize) sampleStackSize p) ∧ Saved m m'

end

end

namespace Sample

@[expose] public section

/-- The state's address at the entry. -/
def fsAt (m : MachineData) : BitVec 64 := m.regs.X0.toBitVec
/-- The output's address at the entry. -/
def oAt (m : MachineData) : BitVec 64 := m.regs.X1.toBitVec
/-- SP at the entry. -/
def spAt (m : MachineData) : BitVec 64 := m.regs.SP.toBitVec
/-- The frame's address. -/
def frAt (m : MachineData) : BitVec 64 := spAt m - 32#64

/-- The regions of the symbolic states: the frame, the state and the output. -/
def regions (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(frAt m0, 32), (fsAt m0, 240), (oAt m0, 24)]

/-- The addresses a run may write: the state, the output and the stack below the entry SP. -/
def Chg (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (fsAt m0) 240 p ∨ InRange (oAt m0) 24 p ∨
    InRange (stackBelow m0 sampleStackSize) sampleStackSize p

/-- `SamplePre`'s addresses as numbers. -/
structure Geo [Labels] (m0 : MachineData) : Prop where
  fs : (fsAt m0).toNat + 240 ≤ 2 ^ 64
  o : (oAt m0).toNat + 24 ≤ 2 ^ 64
  s : 224 ≤ (spAt m0).toNat
  al : (spAt m0).toNat % 16 = 0
  fo : (fsAt m0).toNat + 240 ≤ (oAt m0).toNat ∨ (oAt m0).toNat + 24 ≤ (fsAt m0).toNat
  fss : (fsAt m0).toNat + 240 ≤ (spAt m0).toNat - 224 ∨ (spAt m0).toNat ≤ (fsAt m0).toNat
  os : (oAt m0).toNat + 24 ≤ (spAt m0).toNat - 224 ∨ (spAt m0).toNat ≤ (oAt m0).toNat
  rnw : rcAddr.toNat + 192 ≤ 2 ^ 64
  rs : rcAddr.toNat + 192 ≤ (spAt m0).toNat - 224 ∨ (spAt m0).toNat ≤ rcAddr.toNat
  fr : (fsAt m0).toNat + 240 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (fsAt m0).toNat
  or : (oAt m0).toNat + 24 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (oAt m0).toNat

/-- What the run leaves of the state and the output when a challenge waited: the tag zeroed, the
rest of the state kept, the three words after the tag at the output. -/
structure Taken (m0 m : MachineData) : Prop where
  tag : bytesOf m.dmem (fsAt m0) 8 = wordBytes 0
  rest : ∀ i, 8 ≤ i → i < 240 →
    m.dmem.get? (fsAt m0 + BitVec.ofNat 64 i) = m0.dmem.get? (fsAt m0 + BitVec.ofNat 64 i)
  out : BytesAt m.dmem (oAt m0) (bytesOf m0.dmem (fsAt m0 + 8#64) 24)

/-- What the run leaves of the state and the output when no challenge waited: the tag zero, the
three words after it kept, the lanes permuted and their rate zeroed, the count zeroed, the
permutation's challenge at the output. -/
structure Drawn (m0 m : MachineData) : Prop where
  tag : bytesOf m.dmem (fsAt m0) 8 = wordBytes 0
  spare : ∀ i, 8 ≤ i → i < 32 →
    m.dmem.get? (fsAt m0 + BitVec.ofNat 64 i) = m0.dmem.get? (fsAt m0 + BitVec.ofNat 64 i)
  lanes : ∀ lanes, bytesOf m0.dmem (fsAt m0 + 32#64) 200 = lanesBytes lanes →
    bytesOf m.dmem (fsAt m0 + 32#64) 200 = lanesBytes (duplexLanes lanes) ∧
      BytesAt m.dmem (oAt m0) (challengeOf (keccakF1600 lanes)).toBytes
  count : bytesOf m.dmem (fsAt m0 + 232#64) 8 = wordBytes 0

end

public section

/-! ## Addresses -/

theorem toNat_sub_ofNat' {a : BitVec 64} {j : Nat} (h : j ≤ a.toNat) :
    (a - BitVec.ofNat 64 j).toNat = a.toNat - j := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  omega

theorem geo_of {m0 : MachineData} [Labels] (hpre : SamplePre m0) : Geo m0 := by
  obtain ⟨⟨hal, hs, -⟩, ⟨-, hrnw, hrs⟩, -, -, hf, -, ho, hfo, hfs, hos, hfr, hor⟩ := hpre
  have hs' : 224 ≤ m0.regs.SP.toNat := hs
  have hb : (stackBelow m0 sampleStackSize).toNat = m0.regs.SP.toNat - 224 := toNat_sub_ofNat' hs'
  have e1 : (spAt m0).toNat = m0.regs.SP.toNat := rfl
  have hu : sampleStackSize = 224 := rfl
  unfold Apart at hfo hfs hos hrs hfr hor
  rw [hb] at hfs hos hrs
  refine ⟨hf, ho, hs', hal, hfo, ?_, ?_, hrnw, ?_, hfr, hor⟩
  · rw [e1]
    exact hfs.imp id fun h => by unfold fsAt; omega
  · rw [e1]
    exact hos.imp id fun h => by unfold oAt; omega
  · rw [e1]
    exact hrs.imp id fun h => by omega

/-- A byte of the frame is one of the stack below the entry SP. -/
theorem stack_frame {s : BitVec 64} {i : Nat} :
    s - BitVec.ofNat 64 224 + BitVec.ofNat 64 (192 + i) = s - 32#64 + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := s.isLt
  omega

section
variable [Labels] {m0 : MachineData}

theorem frAt_toNat (g : Geo m0) : (frAt m0).toNat = (spAt m0).toNat - 32 :=
  toNat_sub_ofNat' (by have := g.s; omega)

/-- The stack below the entry SP, as numbers. -/
theorem stack_iff (g : Geo m0) (p : BitVec 64) :
    InRange (stackBelow m0 sampleStackSize) sampleStackSize p ↔
      (spAt m0).toNat - 224 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat := by
  have hb : (stackBelow m0 sampleStackSize).toNat = (spAt m0).toNat - 224 := toNat_sub_ofNat' g.s
  have hu : sampleStackSize = 224 := rfl
  rw [inRange_iff (by rw [hb, hu]; have := (spAt m0).isLt; omega), hb, hu]
  have := g.s
  omega

/-- **The regions are an environment** of every state that keeps the entry state's bytes. -/
theorem wf_regions (hpre : SamplePre m0) {m : MachineData} (hk : Kept m0.dmem m.dmem) :
    (Env.ofMachine m (regions m0)).WF := by
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hsp := (spAt m0).isLt
  refine Env.wf_of ⟨⟨fun i hi => hk _ ?_, by show (frAt m0).toNat + 32 ≤ 2 ^ 64; omega⟩,
    ⟨fun i hi => hk _ (hpre.2.2.2.1 i hi), g.fs⟩,
    ⟨fun i hi => hk _ (hpre.2.2.2.2.2.1 i hi), g.o⟩, trivial⟩ ?_
  · have := hpre.1.2.2 (192 + i) (by show 192 + i < 224; omega)
    rwa [show m0.regs.SP.toBitVec - BitVec.ofNat 64 sampleStackSize + BitVec.ofNat 64 (192 + i) =
      frAt m0 + BitVec.ofNat 64 i from stack_frame] at this
  · refine List.pairwise_cons.mpr ⟨fun e he => ?_, List.pairwise_pair.mpr ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · show (frAt m0).toNat + 32 ≤ (fsAt m0).toNat ∨ (fsAt m0).toNat + 240 ≤ (frAt m0).toNat
        have := g.fss
        omega
      · show (frAt m0).toNat + 32 ≤ (oAt m0).toNat ∨ (oAt m0).toNat + 24 ≤ (frAt m0).toNat
        have := g.os
        omega
    · exact g.fo

omit [Labels] in
/-- An address in none of the regions, as numbers. -/
theorem outside_regions (m : MachineData) {p : BitVec 64}
    (hfr : ¬((frAt m0).toNat ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + 32))
    (hfs : ¬((fsAt m0).toNat ≤ p.toNat ∧ p.toNat < (fsAt m0).toNat + 240))
    (ho : ¬((oAt m0).toNat ≤ p.toNat ∧ p.toNat < (oAt m0).toNat + 24)) :
    (Env.ofMachine m (regions m0)).Outside p := by
  intro r b n hb
  match r with
  | 0 => cases hb; exact hfr
  | 1 => cases hb; exact hfs
  | 2 => cases hb; exact ho
  | r + 3 => cases hb

/-- What a run may write, as numbers. -/
theorem chg_iff (g : Geo m0) (p : BitVec 64) :
    Chg m0 p ↔ ((fsAt m0).toNat ≤ p.toNat ∧ p.toNat < (fsAt m0).toNat + 240) ∨
      ((oAt m0).toNat ≤ p.toNat ∧ p.toNat < (oAt m0).toNat + 24) ∨
      ((spAt m0).toNat - 224 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat) := by
  rw [Chg, inRange_iff g.fs, inRange_iff g.o, stack_iff g]

/-- **An address the run may not write** is in none of the regions. -/
theorem outside_of (g : Geo m0) (m : MachineData) {p : BitVec 64} (hp : ¬Chg m0 p) :
    (Env.ofMachine m (regions m0)).Outside p := by
  rw [chg_iff g] at hp
  have hf := frAt_toNat g
  have := g.s
  exact outside_regions m (by omega) (by omega) (by omega)

omit [Labels] in
/-- `keccak_f`'s stack, below the frame, is the rest of the stack below the entry SP. -/
theorem frAt_sub : frAt m0 - 192#64 = stackBelow m0 sampleStackSize := by
  unfold frAt spAt stackBelow
  rw [sub_sub]
  rfl

omit [Labels] in
theorem base_fr (m : MachineData) : (Env.ofMachine m (regions m0)).base 0 = frAt m0 :=
  Env.base_ofMachine m _ _ rfl

omit [Labels] in
theorem base_fs (m : MachineData) : (Env.ofMachine m (regions m0)).base 1 = fsAt m0 :=
  Env.base_ofMachine m _ _ rfl

omit [Labels] in
theorem base_o (m : MachineData) : (Env.ofMachine m (regions m0)).base 2 = oAt m0 :=
  Env.base_ofMachine m _ _ rfl

/-- A byte of a zero literal. -/
theorem byteOf_lit_zero (env : Env) (t : Nat) : byteOf ((Sym.lit 0).eval env) t = 0 := by
  simp [Sym.eval, byteOf]

/-- **The state's bytes after a block that zeroes the tag** and writes nothing else in the state. -/
theorem tag_zeroed {m m' : MachineData} {S : SState}
    (hm : Match (Env.ofMachine m (regions m0)) S m')
    (hS : ∀ j < 240, findWrite 1 j S.mem = if j < 8 then some (.lit 0, j) else none) {j : Nat}
    (hj : j < 240) :
    m'.dmem.get? (fsAt m0 + BitVec.ofNat 64 j) =
      if j < 8 then some 0 else m.dmem.get? (fsAt m0 + BitVec.ofNat 64 j) := by
  rw [hm.mem 1 (fsAt m0) 240 rfl j hj]
  unfold memByte
  rw [hS j hj]
  by_cases h : j < 8
  · rw [ite_pos' h, ite_pos' h]
    simp only [byteOf_lit_zero]
  · rw [ite_neg' h, ite_neg' h]
    rfl

end

/-! ## Bytes -/

theorem bytesOf_append (d : DataMem) (a : BitVec 64) (n k : Nat) :
    bytesOf d a (n + k) = bytesOf d a n ++ bytesOf d (a + BitVec.ofNat 64 n) k := by
  unfold NativeRustcArm.bytesOf
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [add_ofNat_add]

/-- **The four fields of the state's bytes**: the tag of `ground`, its three words, the lanes and
the count. -/
theorem bytesOf_state (d : DataMem) (a : BitVec 64) :
    bytesOf d a 240 = bytesOf d a 8 ++ bytesOf d (a + 8#64) 24 ++ bytesOf d (a + 32#64) 200 ++
      bytesOf d (a + 232#64) 8 := by
  rw [show 240 = 8 + 24 + 200 + 8 from rfl, bytesOf_append, bytesOf_append, bytesOf_append]

/-- The fields of a state whose bytes are four lists of the fields' lengths. -/
theorem fields_of_eq {d : DataMem} {a : BitVec 64} {w x l c : List UInt8}
    (h : bytesOf d a 240 = w ++ x ++ l ++ c) (hw : w.length = 8) (hx : x.length = 24)
    (hl : l.length = 200) :
    bytesOf d a 8 = w ∧ bytesOf d (a + 8#64) 24 = x ∧ bytesOf d (a + 32#64) 200 = l ∧
      bytesOf d (a + 232#64) 8 = c := by
  rw [bytesOf_state] at h
  obtain ⟨h123, h4⟩ := List.append_inj h (by simp [length_bytesOf, hw, hx, hl])
  obtain ⟨h12, h3⟩ := List.append_inj h123 (by simp [length_bytesOf, hw, hx])
  obtain ⟨h1, h2⟩ := List.append_inj h12 (by simp [length_bytesOf, hw])
  exact ⟨h1, h2, h3, h4⟩

/-- The `n` bytes from `a + c` of two memories that agree on them. -/
theorem bytesOf_same {d d' : DataMem} {a : BitVec 64} {c n : Nat}
    (h : ∀ i, c ≤ i → i < c + n →
      d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    bytesOf d' (a + BitVec.ofNat 64 c) n = bytesOf d (a + BitVec.ofNat 64 c) n :=
  bytesOf_congr fun i hi => by
    rw [add_ofNat_add]
    exact h _ (by omega) (by omega)

/-- Bytes that are all zero. -/
theorem bytesOf_zeros {d : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some 0) : bytesOf d a n = List.replicate n 0 :=
  ext_getD (by simp [length_bytesOf]) fun i hi => by
    rw [length_bytesOf] at hi
    rw [getD_bytesOf _ _ hi, h i hi]
    simp [List.getD_eq_getElem?_getD, hi]

/-- The concatenation of bytes in memory. -/
theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (h₁ : BytesAt d a xs)
    (h₂ : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := by
  intro i hi
  simp only [List.length_append] at hi
  by_cases hx : i < xs.length
  · rw [List.getElem_append_left hx]
    exact h₁ i hx
  · rw [List.getElem_append_right (by omega)]
    have := h₂ (i - xs.length) (by omega)
    rwa [add_ofNat_add, show xs.length + (i - xs.length) = i by omega] at this

/-- The value Kraken loads from a word's bytes is the word. -/
theorem ofBytes_wordBytes (w : UInt64) :
    BitVec.ofInt 64 (Int.ofBytes (wordBytes w)) = w.toBitVec := by
  have := lane_ofBytes (length_wordBytes w)
  rw [littleEndianLane_wordBytes] at this
  exact (congrArg UInt64.toBitVec this).symm

theorem wordBytes_injective {v w : UInt64} (h : wordBytes v = wordBytes w) : v = w := by
  rw [← littleEndianLane_wordBytes v, h, littleEndianLane_wordBytes]

/-- A word's `byteOf`s are its bytes. -/
theorem map_byteOf_toBitVec (w : UInt64) : (List.range 8).map (byteOf w.toBitVec) = wordBytes w :=
  (wordBytes_ofBitVec w.toBitVec).symm

/-- The round constants are 192 bytes. -/
theorem length_rcBytes : rcBytes.length = 192 := by
  rw [show rcBytes.length = (Native.Keccak.wordsBytes keccakRC).length from rfl,
    Native.Keccak.Proof.length_wordsBytes]
  rfl

/-- Word `i` of the lanes' bytes. -/
theorem slice_lanesBytes (a : KeccakState) {i : Nat} (hi : i < 25) :
    ((lanesBytes a).drop (8 * i)).take 8 = wordBytes (Keccak.lane a i) := by
  rw [lanesBytes_eq_stateBytes, Keccak.stateBytes, show 8 = 8 * 1 from rfl, slice_wordsBytes,
    List.take_one_drop_eq_of_lt_length (by simpa using hi)]
  simp [Native.Keccak.wordsBytes, Keccak.lane, hi]

/-- **A byte of lanes whose rate is zeroed.** -/
theorem getD_zeroRate (a : KeccakState) {j : Nat} (hj : j < 200) :
    (lanesBytes (zeroRate a)).getD j 0 = if j < 128 then 0 else (lanesBytes a).getD j 0 := by
  rw [lanesBytes_zeroRate]
  by_cases h : j < 128
  · rw [ite_pos' h, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h),
      List.getElem?_replicate]
    simp [h]
  · rw [ite_neg' h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      List.length_replicate, ← List.getD_eq_getElem?_getD, Native.Keccak.Proof.getD_drop,
      show 128 + (j - 128) = j by omega]

/-- **A lane the environment holds**: the word at `off + 8 i` in a region whose bytes from `off`
are lanes' is lane `i`. -/
theorem load_lane {env : Env} {r off : Nat} {a : KeccakState}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) (lanesBytes a)) {i : Nat}
    (hi : i < 25) : env.load r (off + 8 * i) 8 = (Keccak.lane a i).toBitVec := by
  rw [← ofBytes_wordBytes]
  refine Env.load_of_bytesAt (length_wordBytes _) ?_
  intro t ht
  rw [length_wordBytes] at ht
  have hlen := length_lanesBytes a
  have := h (8 * i + t) (by rw [hlen]; show 8 * i + t < 200; omega)
  rw [add_ofNat_add] at this
  rw [add_ofNat_add, Nat.add_assoc, this]
  congr 1
  have hs := congrArg (·[t]?) (slice_lanesBytes a hi)
  simp only [List.getElem?_take, List.getElem?_drop, ht, ↓reduceIte] at hs
  rw [List.getElem?_eq_getElem (by rw [hlen]; show 8 * i + t < 200; omega),
    List.getElem?_eq_getElem (by rw [length_wordBytes]; exact ht)] at hs
  exact Option.some.inj hs

/-! ## What a run leaves, on the sponge -/

section
variable {d d' : DataMem} {a o : BitVec 64} {sponge : Sponge}

/-- The tag of a state of a sponge is 1 or 0. -/
theorem tag_of_stateBytes (hs : StateBytes (bytesOf d a 240) sponge) :
    bytesOf d a 8 = wordBytes 1 ∨ bytesOf d a 8 = wordBytes 0 := by
  obtain ⟨spare, hspare, -, hB⟩ := holds_of_stateBytes hs
  cases hg : sponge.ground with
  | some c =>
    rw [hg, groundBytes_some] at hB
    exact .inl (fields_of_eq hB (length_wordBytes 1) (length_toBytes c) (length_lanesBytes _)).1
  | none =>
    rw [hg, groundBytes_none] at hB
    exact .inr (fields_of_eq hB (length_wordBytes 0) hspare (length_lanesBytes _)).1

/-- **A waiting challenge taken**: where the tag is 1, zeroing it and copying out the three words
after it is `sampled`. -/
theorem stateBytes_taken (hs : StateBytes (bytesOf d a 240) sponge)
    (htag : bytesOf d a 8 = wordBytes 1) (h0 : bytesOf d' a 8 = wordBytes 0)
    (hrest : ∀ i, 8 ≤ i → i < 240 →
      d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hout : BytesAt d' o (bytesOf d (a + 8#64) 24)) :
    BytesAt d' o (sampled sponge).1.toBytes ∧ StateBytes (bytesOf d' a 240) (sampled sponge).2 := by
  obtain ⟨spare, hspare, hH, hB⟩ := holds_of_stateBytes hs
  obtain ⟨hch, hH'⟩ := holds_sampled hH
  cases hg : sponge.ground with
  | none =>
    rw [hg, groundBytes_none] at hB
    have h1 := (fields_of_eq hB (length_wordBytes 0) hspare (length_lanesBytes _)).1
    exact absurd (wordBytes_injective (htag.symm.trans h1)) (by decide)
  | some c =>
    rw [hg, groundBytes_some] at hB
    obtain ⟨-, h2, h3, h4⟩ :=
      fields_of_eq hB (length_wordBytes 1) (length_toBytes c) (length_lanesBytes _)
    rw [hg] at hch hH'
    simp only [sampleChallenge, sampleLanes, sampleCount, Option.getD_some, Option.isSome_some,
      ↓reduceIte] at hch hH'
    refine ⟨by rw [← hch, ← h2]; exact hout, ?_⟩
    have hS := stateBytes_of_holds hH' (length_toBytes c)
    rwa [bytesOf_state, h0, bytesOf_same (c := 8) fun i h1 h2 => hrest i h1 (by omega), h2,
      bytesOf_same (c := 32) fun i h1 h2 => hrest i (by omega) (by omega), h3,
      bytesOf_same (c := 232) fun i h1 h2 => hrest i (by omega) (by omega), h4]

/-- **A challenge drawn**: where the tag is 0, permuting the lanes, zeroing their rate and the
count, and writing out the permutation's challenge is `sampled`. -/
theorem stateBytes_drawn (hs : StateBytes (bytesOf d a 240) sponge)
    (htag : bytesOf d a 8 = wordBytes 0) (h0 : bytesOf d' a 8 = wordBytes 0)
    (hspare : ∀ i, 8 ≤ i → i < 32 →
      d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hlanes : ∀ lanes, bytesOf d (a + 32#64) 200 = lanesBytes lanes →
      bytesOf d' (a + 32#64) 200 = lanesBytes (duplexLanes lanes) ∧
        BytesAt d' o (challengeOf (keccakF1600 lanes)).toBytes)
    (hcount : bytesOf d' (a + 232#64) 8 = wordBytes 0) :
    BytesAt d' o (sampled sponge).1.toBytes ∧ StateBytes (bytesOf d' a 240) (sampled sponge).2 := by
  obtain ⟨spare, hspare', hH, hB⟩ := holds_of_stateBytes hs
  obtain ⟨hch, hH'⟩ := holds_sampled hH
  cases hg : sponge.ground with
  | some c =>
    rw [hg, groundBytes_some] at hB
    have h1 := (fields_of_eq hB (length_wordBytes 1) (length_toBytes c) (length_lanesBytes _)).1
    exact absurd (wordBytes_injective (htag.symm.trans h1)) (by decide)
  | none =>
    rw [hg, groundBytes_none] at hB
    obtain ⟨-, h2, h3, -⟩ := fields_of_eq hB (length_wordBytes 0) hspare' (length_lanesBytes _)
    obtain ⟨hl, ho⟩ := hlanes _ h3
    rw [hg] at hch hH'
    simp only [sampleChallenge, sampleLanes, sampleCount, Option.getD_none, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte] at hch hH'
    refine ⟨by rw [← hch]; exact ho, ?_⟩
    have hS := stateBytes_of_holds hH' hspare'
    rwa [bytesOf_state, h0, bytesOf_same (c := 8) fun i h1 h2 => hspare i h1 (by omega), h2, hl,
      hcount]

end

/-! ## Places -/

section
variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (by simp [b0])
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (by simp [b1])
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (by simp [b2])
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (by simp [b3])

theorem lbl_entry (hp : Placed code k) : Labels.label entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label entry_at

theorem lbl_2 (hp : Placed code k) : Labels.label label_2 = Host.addrOf (k + b2Offset) :=
  hp.label label_2_at

end

end

end Sample

end NativeRustcProverArm.Transcript
