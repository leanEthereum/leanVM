module

public import NativeProver.Transcript.Bytes
public import NativeRustcProverX64.Transcript.Proof.Frame
public import NativeRustcProverX64.Transcript.Proof.Rodata
public import NativeRustcProverX64.Transcript.Proof.SampleExec
public import NativeRustcX64.Hasher.FinalizeInv
public import NativeRustcX64.TreeFold.Bytes

/-!
# `transcript_sample` (x86-64): its contract, the state's bytes, where things are

`SamplePre`, `SamplePost`: the contract of `transcript_sample(fs, out)` (RDI, RSI), over the 240
bytes at `fs`: for every sponge they are a state of (`StateBytes`), the 24 bytes at `out` become
the challenge `sampled` draws and the bytes at `fs` a state of the sponge it leaves.

What `sampled` is on the bytes: with a challenge waiting the tag is 1 and the function zeroes it
and copies the challenge out (`stateBytes_ground`); with none it is 0 and the function permutes
the lanes, reads the challenge from them and zeroes the rate and the count (`stateBytes_fresh`).

From the entry state `m0`: `SamplePre`'s addresses as numbers (`Geo`, `geo_of`); the frame of 40
bytes at `frAt m0`, 32 below RSP, and the three regions every block runs over (`regions`,
`wf_regions`); the environment of the blocks before `keccak_f` (`envAt`, `match_entry`); the
addresses a block's writes cover (`written_regions`), the bytes a block zeroes
(`get?_zeroed`), the loads of a return address (`load_retOf`), of a pushed register
(`load_slot`) and of a lane (`load_lane`). The blocks' places and labels (`hb<k>`, `lbl_*`).
-/

namespace NativeRustcProverX64.Transcript

open NativeRustc NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher
open ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash NativeProver.Transcript

@[expose] public section

section
variable [Labels]

/-- `transcript_sample`'s precondition. -/
def SamplePre (m : MachineData) : Prop :=
  let fs := reg m .rdi; let o := reg m .rsi
  StackOk m sampleStackSize ∧ RcAt m sampleStackSize ∧ Mapped m.dmem fs 240 ∧ NoWrap fs 240 ∧
    Mapped m.dmem o 24 ∧ NoWrap o 24 ∧ Apart fs 240 o 24 ∧
    Apart fs 240 (stackBelow m sampleStackSize) (sampleStackSize + 8) ∧
    Apart o 24 (stackBelow m sampleStackSize) (sampleStackSize + 8) ∧ Apart fs 240 rcAddr 192

end

/-- `transcript_sample`'s postcondition. -/
def SamplePost (m m' : MachineData) : Prop :=
  let fs := reg m .rdi; let o := reg m .rsi
  (∀ sponge, StateBytes (bytesOf m.dmem fs 240) sponge →
      BytesAt m'.dmem o (sampled sponge).1.toBytes ∧
        StateBytes (bytesOf m'.dmem fs 240) (sampled sponge).2) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ (InRange fs 240 p ∨ InRange o 24 p) ∨
      InRange (stackBelow m sampleStackSize) sampleStackSize p) ∧ Saved m m'

end

namespace Sample

@[expose] public section

/-- The frame's address. -/
def frAt (m : MachineData) : BitVec 64 := rspOf m - 32#64

/-- The frame, the state, the output. -/
def regions (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(frAt m0, 40), (reg m0 .rdi, 240), (reg m0 .rsi, 24)]

/-- The environment of the blocks before `keccak_f`: the entry state, the return address of the
call the address after `b2`. -/
def envAt [Host] (k : Nat) (m0 : MachineData) : Env :=
  Env.ofMachine m0 (regions m0) (fun _ => 0) (Host.addrOf (k + b2Offset + b2.length)).toBitVec

/-- `SamplePre`'s addresses as numbers. -/
structure Geo [Labels] (m0 : MachineData) : Prop where
  s : 320 ≤ (rspOf m0).toNat
  s8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  f : (reg m0 .rdi).toNat + 240 ≤ 2 ^ 64
  o : (reg m0 .rsi).toNat + 24 ≤ 2 ^ 64
  fo : (reg m0 .rdi).toNat + 240 ≤ (reg m0 .rsi).toNat ∨
    (reg m0 .rsi).toNat + 24 ≤ (reg m0 .rdi).toNat
  fs : (reg m0 .rdi).toNat + 240 ≤ (rspOf m0).toNat - 320 ∨
    (rspOf m0).toNat + 8 ≤ (reg m0 .rdi).toNat
  os : (reg m0 .rsi).toNat + 24 ≤ (rspOf m0).toNat - 320 ∨
    (rspOf m0).toNat + 8 ≤ (reg m0 .rsi).toNat
  rc : rcAddr.toNat + 192 ≤ 2 ^ 64
  rcs : rcAddr.toNat + 192 ≤ (rspOf m0).toNat - 320 ∨ (rspOf m0).toNat + 8 ≤ rcAddr.toNat
  frc : (reg m0 .rdi).toNat + 240 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (reg m0 .rdi).toNat

end

public section

/-! ## The state's bytes -/

/-- **A waiting challenge**: the tag is 1, the challenge is the 24 bytes after it, and the bytes
with the tag zeroed are a state of the sponge `sample` leaves. -/
theorem stateBytes_ground {bytes : List UInt8} {sponge : Sponge} {c : E}
    (h : StateBytes bytes sponge) (hg : sponge.ground = some c) :
    bytes.take 8 = wordBytes 1 ∧ (bytes.drop 8).take 24 = (sampled sponge).1.toBytes ∧
      StateBytes (wordBytes 0 ++ bytes.drop 8) (sampled sponge).2 := by
  obtain ⟨spare, hspare, hh, rfl⟩ := holds_of_stateBytes h
  rw [hg] at hh ⊢
  have hs := holds_sampled hh
  rw [groundBytes_some, List.append_assoc, List.append_assoc,
    List.take_left' (length_wordBytes 1), List.drop_left' (length_wordBytes 1),
    List.take_left' (length_toBytes c)]
  refine ⟨rfl, congrArg E.toBytes hs.1, ?_⟩
  have := stateBytes_of_holds hs.2 (length_toBytes c)
  rwa [groundBytes_none, List.append_assoc, List.append_assoc] at this

/-- **No challenge waiting**: the tag is 0, `keccak_f` of the lanes gives the lanes `a` whose
first words are the challenge, and the bytes with the rate and the count zeroed are a state of
the sponge `sample` leaves, whatever the 24 bytes after the tag. -/
theorem stateBytes_fresh {bytes : List UInt8} {sponge : Sponge}
    (h : StateBytes bytes sponge) (hg : sponge.ground = none) :
    bytes.take 8 = wordBytes 0 ∧ ∃ a : KeccakState,
      Keccak.keccakF ((bytes.drop 32).take 200) = lanesBytes a ∧
      (sampled sponge).1.toBytes = wordBytes (Keccak.lane a 0 ^^^ Keccak.lane a 3) ++
        wordBytes (Keccak.lane a 1 ^^^ Keccak.lane a 3) ++ wordBytes (Keccak.lane a 2) ∧
      ∀ spare : List UInt8, spare.length = 24 →
        StateBytes (wordBytes 0 ++ spare ++ (List.replicate 128 0 ++ (lanesBytes a).drop 128) ++
          wordBytes 0) (sampled sponge).2 := by
  obtain ⟨spare, hspare, hh, rfl⟩ := holds_of_stateBytes h
  rw [hg] at hh ⊢
  have hs := holds_sampled hh
  refine ⟨?_, keccakF1600 (duplexInput sponge), ?_, ?_, fun spare' hspare' => ?_⟩
  · rw [groundBytes_none, List.append_assoc, List.append_assoc,
      List.take_left' (length_wordBytes 0)]
  · rw [List.append_assoc, List.drop_left' (length_groundBytes none hspare),
      List.take_left' (length_lanesBytes _), keccakF_lanesBytes]
  · rw [← hs.1]
    exact toBytes_challengeOf _
  · have := stateBytes_of_holds hs.2 hspare'
    simp only [sampleLanes, sampleCount, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at this
    rwa [groundBytes_none, duplexLanes, lanesBytes_zeroRate] at this


/-! ## Places -/

theorem geo_of [Labels] {m0 : MachineData} (hpre : SamplePre m0) : Geo m0 := by
  obtain ⟨⟨hs, hs8, -⟩, ⟨-, hrc, hrcs⟩, -, hf, -, ho, hfo, hfs, hos, hfrc⟩ := hpre
  have hb : (stackBelow m0 sampleStackSize).toNat = (rspOf m0).toNat - 320 :=
    Finalize.stackBelow_toNat hs
  have hs : 320 ≤ (rspOf m0).toNat := hs
  unfold Apart at hfs hos hrcs
  rw [hb, show sampleStackSize + 8 = 328 from rfl] at hfs hos hrcs
  exact ⟨hs, hs8, hf, ho, hfo, hfs.imp id fun h => by omega, hos.imp id fun h => by omega, hrc,
    hrcs.imp id fun h => by omega, hfrc⟩

theorem frAt_toNat [Labels] {m0 : MachineData} (g : Geo m0) :
    (frAt m0).toNat = (rspOf m0).toNat - 32 :=
  Finalize.toNat_sub_ofNat' (by have := g.s; omega)

/-- The frame is the top of the stack `SamplePre` maps. -/
theorem stack_add (m0 : MachineData) (i : Nat) :
    stackBelow m0 sampleStackSize + BitVec.ofNat 64 (288 + i) = frAt m0 + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [stackBelow, frAt, show sampleStackSize = 320 from rfl, BitVec.toNat_add,
    BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m0).isLt
  omega

/-- The return address is the frame's last word. -/
theorem frAt_add (m0 : MachineData) (i : Nat) :
    frAt m0 + BitVec.ofNat 64 (32 + i) = rspOf m0 + BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  simp only [frAt, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m0).isLt
  omega

theorem mapped_frame [Labels] {m0 : MachineData} (hpre : SamplePre m0) :
    Mapped m0.dmem (frAt m0) 40 := fun i hi => by
  rw [← stack_add]
  exact hpre.1.2.2 (288 + i) (by show 288 + i < 320 + 8; omega)

theorem mapped_ret [Labels] {m0 : MachineData} (hpre : SamplePre m0) :
    Mapped m0.dmem (rspOf m0) 8 := fun i hi => by
  rw [← frAt_add, ← stack_add]
  exact hpre.1.2.2 (288 + (32 + i)) (by show 288 + (32 + i) < 320 + 8; omega)

/-- **The regions of a state that keeps the entry's bytes mapped** are well formed. -/
theorem wf_regions [Labels] {m0 m : MachineData} (hpre : SamplePre m0)
    (hk : Kept m0.dmem m.dmem) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    (Env.ofMachine m (regions m0) vars ret).WF := by
  have g := geo_of hpre
  have hf := frAt_toNat g
  have hs := g.s
  have hs8 := g.s8
  refine Env.wf_of
    ⟨⟨fun i hi => hk _ (mapped_frame hpre i hi), by show (frAt m0).toNat + 40 ≤ 2 ^ 64; omega⟩,
      ⟨fun i hi => hk _ (hpre.2.2.1 i hi), g.f⟩, ⟨fun i hi => hk _ (hpre.2.2.2.2.1 i hi), g.o⟩,
      trivial⟩ ?_
  refine List.Pairwise.cons (fun e he => ?_)
    (List.Pairwise.cons (fun e he => ?_) (List.pairwise_singleton _ _))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · show (frAt m0).toNat + 40 ≤ (reg m0 .rdi).toNat ∨ (reg m0 .rdi).toNat + 240 ≤ (frAt m0).toNat
      have := g.fs
      omega
    · show (frAt m0).toNat + 40 ≤ (reg m0 .rsi).toNat ∨ (reg m0 .rsi).toNat + 24 ≤ (frAt m0).toNat
      have := g.os
      omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact g.fo

/-- The entry state is `entryS`'s. -/
theorem match_entry [Host] {k : Nat} {m0 : MachineData} (g : Geo m0) :
    Match (envAt k m0) entryS m0 :=
  match_ofMachine (sregions := [40, 240, 24])
    (known := [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)]) (labels := [])
    (bounds := []) (aliases := []) ⟨rfl, rfl, rfl, trivial⟩
    ⟨by
        show rspOf m0 = frAt m0 + BitVec.ofInt 64 32
        apply BitVec.eq_of_toNat_eq
        rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl,
          toNat_add_ofNat' (by rw [frAt_toNat g]; have := g.s8; omega), frAt_toNat g]
        have := g.s
        omega,
      (BitVec.add_zero _).symm, (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial

/-! ## Memory after a block -/

/-- **The addresses a block's writes cover**: each region's first bytes, as many as `writesIn`
bounds. -/
theorem written_regions [Labels] {m m0 : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {lims : List Nat} (hS : writesIn S.mem lims = true) {p : BitVec 64}
    (hw : Written (Env.ofMachine m (regions m0) vars ret) S p) :
    ((frAt m0).toNat ≤ p.toNat ∧ p.toNat < (frAt m0).toNat + lims.getD 0 0) ∨
      ((reg m0 .rdi).toNat ≤ p.toNat ∧ p.toNat < (reg m0 .rdi).toNat + lims.getD 1 0) ∨
      ((reg m0 .rsi).toNat ≤ p.toNat ∧ p.toNat < (reg m0 .rsi).toNat + lims.getD 2 0) := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
  have hle : w.off + w.n ≤ lims.getD w.r 0 := by
    simpa only [decide_eq_true_eq] using List.all_eq_true.mp hS w hw
  match hr : w.r, hb with
  | 0, hb =>
    cases hb
    rw [hr] at hle
    exact .inl ⟨by omega, by omega⟩
  | 1, hb =>
    cases hb
    rw [hr] at hle
    exact .inr (.inl ⟨by omega, by omega⟩)
  | 2, hb =>
    cases hb
    rw [hr] at hle
    exact .inr (.inr ⟨by omega, by omega⟩)
  | _ + 3, hb => cases hb

/-- **The bytes a block zeroes**: where the writes into a region are zeros at the offsets `P`,
its bytes are zero there and the environment's elsewhere. -/
theorem get?_zeroed [Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) {P : Nat → Prop} [DecidablePred P] {f : Nat → Nat}
    (hw : ∀ j < sz, findWrite r j S.mem = if P j then some (.lit 0, f j) else none) {j : Nat}
    (hj : j < sz) :
    m.dmem.get? (b + BitVec.ofNat 64 j) =
      if P j then some 0 else env.mem0.get? (b + BitVec.ofNat 64 j) := by
  rw [hm.mem r b sz hb j hj]
  unfold memByte
  rw [hw j hj]
  by_cases h : P j <;> simp [h, Sym.eval, byteOf]

/-- The `n` bytes from `a` that are all zero. -/
theorem bytesOf_zero {d : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    bytesOf d a n = List.replicate n 0 :=
  ext_getD (by simp [length_bytesOf]) fun i hi => by
    rw [length_bytesOf] at hi
    rw [getD_bytesOf _ _ hi, h i hi]
    simp [List.getD_eq_getElem?_getD, hi]

/-- The state's bytes by field: the tag, the challenge, the rate, the capacity, the count. -/
theorem bytesOf_state (d : DataMem) (a : BitVec 64) :
    bytesOf d a 240 = bytesOf d a 8 ++ bytesOf d (a + BitVec.ofNat 64 8) 24 ++
      (bytesOf d (a + BitVec.ofNat 64 32) 128 ++ bytesOf d (a + BitVec.ofNat 64 160) 72) ++
      bytesOf d (a + BitVec.ofNat 64 232) 8 := by
  show bytesOf d a (8 + 24 + (128 + 72) + 8) = _
  rw [TreeFold.bytesOf_append, TreeFold.bytesOf_append, TreeFold.bytesOf_append,
    TreeFold.bytesOf_append, add_ofNat_add]

/-! ## Loads -/

/-- **The return address**: the environment's word at RSP's entry value is where `ret` goes from
the entry state, when its bytes are the entry's. -/
theorem load_retOf {env : Env} {m0 : MachineData} {r off : Nat}
    (hb : ∀ i, env.base r + BitVec.ofNat 64 (off + i) = rspOf m0 + BitVec.ofNat 64 i)
    (hsame : ∀ i < 8, env.mem0.get? (rspOf m0 + BitVec.ofNat 64 i) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i))
    (hmap : Mapped m0.dmem (rspOf m0) 8) : Int64.ofBitVec (env.load r off 8) = retOf m0 := by
  rw [retOf, loadInt_of_get? _ _ 8
    (fun i => (m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i)).getD 0) (fun i hi => by
      have := hmap i hi
      revert this
      cases h : m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) with
      | none => simp
      | some v => intro _; rfl)]
  unfold Env.load
  simp only [Option.getD_some]
  congr 3
  apply List.map_congr_left
  intro i hi
  rw [hb, hsame i (List.mem_range.mp hi)]

/-- **A pushed register**: the environment's word whose bytes are `x`'s. -/
theorem load_slot {env : Env} {r off : Nat} {x : BitVec 64}
    (h : ∀ i < 8, env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i)) = some (byteOf x i)) :
    env.load r off 8 = x := by
  rw [Env.load_of_bytesAt (bs := (List.range 8).map (byteOf x)) (by simp) ?_, ofInt_ofBytes_byteOf]
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  rw [add_ofNat_add, h i hi]
  simp

/-- **A word in memory**: the environment's load of a word's bytes is the word. -/
theorem load_word {env : Env} {r off : Nat} {w : UInt64}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) (wordBytes w)) :
    env.load r off 8 = w.toBitVec := by
  rw [Env.load_of_bytesAt (length_wordBytes w) h]
  exact congrArg UInt64.toBitVec
    ((lane_ofBytes (length_wordBytes w)).symm.trans (littleEndianLane_wordBytes w))

/-- **The tag**: the environment's load of the state's first word, when its bytes are `w`'s. -/
theorem load_tag [Host] {k : Nat} {m0 : MachineData} (hpre : SamplePre m0) {w : UInt64}
    (h : (bytesOf m0.dmem (reg m0 .rdi) 240).take 8 = wordBytes w) :
    (envAt k m0).load 1 0 8 = w.toBitVec := by
  refine load_word fun t ht => ?_
  have := bytesAt_bytesOf hpre.2.2.1 t (by rw [length_bytesOf]; rw [length_wordBytes] at ht; omega)
  rw [BitVec.add_zero]
  simp only [← h, List.getElem_take]
  exact this

/-- **A lane in memory**: lane `i` of the lanes' bytes at `off` in a region. -/
theorem load_lane {env : Env} {r off : Nat} {a : KeccakState}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 off) (lanesBytes a)) {i : Nat}
    (hi : i < 25) : env.load r (off + 8 * i) 8 = (Keccak.lane a i).toBitVec := by
  refine load_word fun t ht => ?_
  rw [length_wordBytes] at ht
  have := h (8 * i + t) (by rw [length_lanesBytes]; show 8 * i + t < 200; omega)
  rw [add_ofNat_add] at this ⊢
  rw [Nat.add_assoc, this]
  congr 1
  rw [getElem_eq_getD, getElem_eq_getD, lanesBytes_eq_stateBytes, getD_stateBytes,
    show (8 * i + t) / 8 = i by omega, show (8 * i + t) % 8 = t by omega]
  simp [wordBytes, List.getD_eq_getElem?_getD, ht]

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

theorem lbl_entry (hp : Placed code k) : Labels.label entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label entry_at

theorem lbl_2 (hp : Placed code k) : Labels.label label_2 = Host.addrOf (k + b2Offset) :=
  hp.label label_2_at

theorem lbl_3 (hp : Placed code k) : Labels.label label_3 = Host.addrOf (k + b4Offset) :=
  hp.label label_3_at

end

end Sample

end NativeRustcProverX64.Transcript
