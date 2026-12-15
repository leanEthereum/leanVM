module

public import NativeRustcX64.Code.Common.KeccakF.Names
public import NativeRustcX64.Hasher.UpdateAbsorb
public import NativeRustcX64.KeccakF.Inv
public import NativeProver.Transcript.Bytes
public import NativeRustcProverX64.Transcript.Proof.AbsorbNonceExec
public import ProverAsm.Statement.Transcript.X64

/-!
# `transcript_absorb_nonce`: its contract and its states (x86-64)

The contract (`AbsorbNoncePre`, `AbsorbNoncePost`): the state at RDI (240 bytes), a state of a
sponge with no grind's challenge waiting, becomes a state of the sponge that has bound the nonce
in RSI (`nonceBound`).

From the entry state `m0` (state at `fsAt m0`, nonce `nonceOf m0`, RSP `spAt m0`, the frame at
`frm m0`): what every state after the prologue keeps (`Frame`: the state pointer and the nonce in
RBX and R14, RSP, the pushed registers in the frame, memory as `m0`'s but in the state and the
stack below RSP (`Chg`), every mapped byte); the state's fields as the code reads them (`Held`);
the states after the count is loaded (`Entered`), at `.LAbsorbNonce_4` (`Mid`) and after a
permutation (`Permuted`). `AbsorbNoncePre`'s addresses as numbers (`Geo`, `geo_of`). The blocks'
places and labels (`hb<k>`, `lbl_*`).
-/

namespace NativeRustcProverX64.Transcript

open NativeRustc NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.KeccakF NativeRustcX64.Hasher
open ProverAsm.Statement.Transcript ProverAsm.Statement.Transcript.X64 NativeProver.Transcript
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

@[expose] public section

section
variable [Labels]

/-- `transcript_absorb_nonce`'s precondition. -/
def AbsorbNoncePre (m : MachineData) : Prop :=
  let fs := reg m .rdi
  StackOk m absorbNonceStackSize ∧ RcAt m absorbNonceStackSize ∧
    (∃ sponge, StateBytes (bytesOf m.dmem fs 240) sponge ∧ sponge.ground = none) ∧
    Mapped m.dmem fs 240 ∧ NoWrap fs 240 ∧
    Apart fs 240 (stackBelow m absorbNonceStackSize) (absorbNonceStackSize + 8) ∧
    Apart fs 240 rcAddr 192

/-- `transcript_absorb_nonce`'s postcondition. -/
def AbsorbNoncePost (m m' : MachineData) : Prop :=
  let fs := reg m .rdi
  (∀ sponge, StateBytes (bytesOf m.dmem fs 240) sponge → sponge.ground = none →
      StateBytes (bytesOf m'.dmem fs 240) (nonceBound sponge (UInt64.ofBitVec (reg m .rsi)))) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange fs 240 p ∨
      InRange (stackBelow m absorbNonceStackSize) absorbNonceStackSize p) ∧ Saved m m'

end

namespace AbsorbNonce

/-- The state's address at the entry. -/
def fsAt (m : MachineData) : BitVec 64 := reg m .rdi
/-- The nonce at the entry. -/
def nonceOf (m : MachineData) : UInt64 := UInt64.ofBitVec (reg m .rsi)
/-- RSP at the entry. -/
def spAt (m : MachineData) : BitVec 64 := rspOf m
/-- The frame: 32 bytes below the entry's RSP. -/
def frm (m : MachineData) : BitVec 64 := spAt m - 32#64

/-- What `absorb_nonce` changes: the state and the stack below RSP. -/
def Chg (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (fsAt m0) 240 p ∨ InRange (stackBelow m0 absorbNonceStackSize) absorbNonceStackSize p

/-- What the code after the prologue changes: the state and the stack below the pushed
registers. -/
def ChgL (m0 : MachineData) (p : BitVec 64) : Prop :=
  InRange (fsAt m0) 240 p ∨ InRange (stackBelow m0 absorbNonceStackSize) 296 p

/-- The frame's slots of the pushed registers it restores. -/
def pushSlots : List (Nat × Reg64) := [(16, .rbx), (24, .r14)]

/-- The callee-saved registers the code does not write. -/
def keptRegs : List Reg64 := [.rbp, .r12, .r13, .r15]

/-- What every state after the prologue keeps. -/
structure Frame (m0 m : MachineData) : Prop where
  rbx : reg m .rbx = fsAt m0
  r14 : reg m .r14 = reg m0 .rsi
  rsp : rspOf m = frm m0 + 8#64
  saved : AllOf (fun p : Nat × Reg64 =>
    WordAt m.dmem (frm m0 + BitVec.ofNat 64 p.1) (reg m0 p.2)) pushSlots
  regs : AllOf (fun r => reg m r = reg m0 r) keptRegs
  same : SameOutside m0.dmem m.dmem (Chg m0)
  kept : Kept m0.dmem m.dmem

/-- **The state's fields** at `a`, as the code reads them: no challenge waiting, the lanes `L`
and the count `n` of waiting scalars. -/
structure Held (d : DataMem) (a : BitVec 64) (L : KeccakState) (n : UInt64) : Prop where
  tag : WordAt d (a + BitVec.ofNat 64 0) 0#64
  lanes : BytesAt d (a + BitVec.ofNat 64 32) (Keccak.stateBytes L)
  count : WordAt d (a + BitVec.ofNat 64 232) n.toBitVec
  le : n.toNat ≤ 4

/-- **After the count is loaded** into RDI: the state as at the entry. -/
structure Entered (m0 : MachineData) (L : KeccakState) (n : UInt64) (m : MachineData) : Prop where
  frame : Frame m0 m
  held : Held m.dmem (fsAt m0) L n
  rdi : reg m .rdi = n.toBitVec

/-- **`.LAbsorbNonce_4`**: lanes `L` in the state, the nonce to be stored as scalar `c`. -/
structure Mid (m0 : MachineData) (L : KeccakState) (c : Nat) (m : MachineData) : Prop where
  frame : Frame m0 m
  lt : c < 4
  rdi : reg m .rdi = BitVec.ofNat 64 (4 * c)
  lanes : ∀ j < 25, WordAt m.dmem (fsAt m0 + BitVec.ofNat 64 (32 + 8 * j))
    (Keccak.lane L j).toBitVec

/-- **After a permutation**: the state's lanes are `A`. -/
structure Permuted (m0 : MachineData) (A : KeccakState) (m : MachineData) : Prop where
  frame : Frame m0 m
  lanes : BytesAt m.dmem (fsAt m0 + BitVec.ofNat 64 32) (Keccak.stateBytes A)

/-- `AbsorbNoncePre`'s addresses as numbers. -/
structure Geo [Labels] (m0 : MachineData) : Prop where
  f : (fsAt m0).toNat + 240 ≤ 2 ^ 64
  s : 320 ≤ (spAt m0).toNat
  s8 : (spAt m0).toNat + 8 ≤ 2 ^ 64
  fs : (fsAt m0).toNat + 240 ≤ (spAt m0).toNat - 320 ∨ (spAt m0).toNat + 8 ≤ (fsAt m0).toNat
  nw : rcAddr.toNat + 192 ≤ 2 ^ 64
  rs : rcAddr.toNat + 192 ≤ (spAt m0).toNat - 320 ∨ (spAt m0).toNat + 8 ≤ rcAddr.toNat
  fr : (fsAt m0).toNat + 240 ≤ rcAddr.toNat ∨ rcAddr.toNat + 192 ≤ (fsAt m0).toNat

end AbsorbNonce

end

namespace AbsorbNonce

public section

/-! ## Bytes and words -/

/-- A word's bytes are its bit vector's `byteOf`s. -/
theorem wordBytes_toBitVec (w : UInt64) : wordBytes w = (List.range 8).map (byteOf w.toBitVec) :=
  wordBytes_ofBitVec w.toBitVec

/-- The first piece of bytes in memory. -/
private theorem bytesAt_left {d : DataMem} {a : BitVec 64} {xs ys : List UInt8}
    (h : BytesAt d a (xs ++ ys)) : BytesAt d a xs := fun i hi => by
  rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]

/-- The second piece of bytes in memory, the first `n` bytes long. -/
private theorem bytesAt_right {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} {n : Nat}
    (h : BytesAt d a (xs ++ ys)) (hn : xs.length = n) : BytesAt d (a + BitVec.ofNat 64 n) ys :=
  fun i hi => by
    subst hn
    rw [addr_add, h (xs.length + i) (by rw [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    simp

/-- Bytes in memory at an offset from two pieces, the first `n` bytes long. -/
theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} {o n : Nat}
    (hx : BytesAt d (a + BitVec.ofNat 64 o) xs) (hn : xs.length = n)
    (hy : BytesAt d (a + BitVec.ofNat 64 (o + n)) ys) :
    BytesAt d (a + BitVec.ofNat 64 o) (xs ++ ys) := fun i hi => by
  subst hn
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx i h
  · rw [List.getElem_append_right (by omega)]
    rw [addr_add, show o + i = o + xs.length + (i - xs.length) by omega, ← addr_add]
    exact hy (i - xs.length) (by rw [List.length_append] at hi; omega)

/-- **Lane `j` of a state in memory** is the word at `8 j`. -/
theorem wordAt_of_stateBytes {d : DataMem} {a : BitVec 64} {A : KeccakState}
    (h : BytesAt d a (Keccak.stateBytes A)) {j : Nat} (hj : j < 25) :
    WordAt d (a + BitVec.ofNat 64 (8 * j)) (Keccak.lane A j).toBitVec := by
  intro i hi
  have hi8 : i < 8 := by simpa using hi
  rw [addr_add, h (8 * j + i) (by rw [Keccak.length_stateBytes]; omega), List.getElem_map,
    List.getElem_range, byteOf_toBitVec _ hi8, getElem_eq_getD' (Keccak.stateBytes A),
    Keccak.stateBytes, Native.Keccak.Proof.getD_wordsBytes, getD_toList,
    show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]

/-- The fields the code reads, in a memory with the same 240 bytes. -/
theorem Held.congr {d d' : DataMem} {a : BitVec 64} {L : KeccakState} {n : UInt64}
    (h : Held d a L n)
    (he : ∀ i < 240, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    Held d' a L n where
  tag i hi := by
    have hi8 : i < 8 := by simpa using hi
    rw [addr_add, he _ (by omega), ← addr_add]
    exact h.tag i hi
  lanes i hi := by
    have hi200 : i < 200 := by simpa [Keccak.length_stateBytes] using hi
    rw [addr_add, he _ (by omega), ← addr_add]
    exact h.lanes i hi
  count i hi := by
    have hi8 : i < 8 := by simpa using hi
    rw [addr_add, he _ (by omega), ← addr_add]
    exact h.count i hi
  le := h.le

/-- Lane `j` of the state after a permutation. -/
theorem Permuted.lane {m0 m : MachineData} {A : KeccakState} (h : Permuted m0 A m) {j : Nat}
    (hj : j < 25) :
    WordAt m.dmem (fsAt m0 + BitVec.ofNat 64 (32 + 8 * j)) (Keccak.lane A j).toBitVec := by
  rw [← add_ofNat_add]
  exact wordAt_of_stateBytes h.lanes hj

/-! ## The model on lanes -/

theorem lane_writeScalar (L : KeccakState) (c : Nat) (x : E) (tag : UInt64) {j : Nat}
    (hj : j < 25) :
    Keccak.lane (writeScalar L c x tag) j =
      if j = 4 * c then (x.limb 0).lane else if j = 4 * c + 1 then (x.limb 1).lane
      else if j = 4 * c + 2 then (x.limb 2).lane else if j = 4 * c + 3 then tag
      else Keccak.lane L j := by
  rw [writeScalar, lane_ofFn _ hj]

private theorem lane_zeroRate (A : KeccakState) {j : Nat} (hj : j < 25) :
    Keccak.lane (zeroRate A) j = if j < 16 then 0 else Keccak.lane A j := by
  rw [zeroRate, lane_ofFn _ hj]

/-- **A state of a sponge with no challenge waiting**, as the code reads it. -/
theorem held_of_stateBytes {d : DataMem} {a : BitVec 64} {sponge : Sponge}
    (hS : StateBytes (bytesOf d a 240) sponge) (hg : sponge.ground = none)
    (hmap : Mapped d a 240) :
    Held d a (duplexInput sponge) sponge.pending.length.toUInt64 := by
  obtain ⟨hle, spare, hspare, hB⟩ := hS
  have hspare : spare.length = 24 := hspare
  have hat := bytesAt_bytesOf hmap
  rw [hB, hg, groundBytes_none] at hat
  have hlen : (wordBytes 0 ++ spare ++ lanesBytes (duplexInput sponge)).length = 232 := by
    rw [List.length_append, List.length_append, length_wordBytes, hspare, length_lanesBytes]
    rfl
  have hlen0 : (wordBytes 0 ++ spare).length = 32 := by
    rw [List.length_append, length_wordBytes, hspare]
  refine ⟨?_, bytesAt_right (bytesAt_left hat) hlen0, ?_, ?_⟩
  · have h := bytesAt_left (bytesAt_left (bytesAt_left hat))
    rw [wordBytes_toBitVec] at h
    rw [BitVec.add_zero]
    exact h
  · have h := bytesAt_right hat hlen
    rw [wordBytes_toBitVec] at h
    exact h
  · have : sponge.pending.length ≤ 4 := hle
    simp only [Nat.toUInt64, UInt64.toNat_ofNat']
    omega

/-- The lanes and the count the code reads are the state's. -/
theorem Held.unique {d : DataMem} {a : BitVec 64} {L L' : KeccakState} {n n' : UInt64}
    (h : Held d a L n) (h' : Held d a L' n') : L = L' ∧ n = n' := by
  constructor
  · have e := bytesOf_of_bytesAt h.lanes
    rw [Keccak.length_stateBytes, ← Keccak.length_stateBytes L', bytesOf_of_bytesAt h'.lanes] at e
    rw [← Keccak.stateOf_stateBytes L, ← e, Keccak.stateOf_stateBytes]
  · have e := bytesOf_of_bytesAt h.count
    have e' := bytesOf_of_bytesAt h'.count
    simp only [List.length_map, List.length_range] at e e'
    have := congrArg (fun bs => BitVec.ofInt 64 (Int.ofBytes bs)) (e.symm.trans e')
    simp only [ofInt_ofBytes_byteOf] at this
    exact UInt64.toBitVec_inj.mp this

/-- **The bytes `absorb_nonce` leaves** are a state of the sponge that has bound the nonce. -/
theorem stateBytes_nonceBound {bytes : List UInt8} {sponge : Sponge}
    (hS : StateBytes bytes sponge) (nonce : UInt64) :
    StateBytes (wordBytes 1 ++
        (nonceGround (duplexInput sponge) sponge.pending.length.toUInt64 nonce).toBytes ++
        lanesBytes (nonceLanes (duplexInput sponge) sponge.pending.length.toUInt64 nonce) ++
        wordBytes 0) (nonceBound sponge nonce) := by
  obtain ⟨_, -, hh, -⟩ := holds_of_stateBytes hS
  exact stateBytes_of_holds (holds_nonceBound hh nonce) (spare := List.replicate 24 0) rfl

/-! ## Addresses -/

section
variable [Labels]

theorem geo_of {m0 : MachineData} (hpre : AbsorbNoncePre m0) : Geo m0 := by
  obtain ⟨⟨hs, hs8, -⟩, ⟨-, hnw, hrs⟩, -, -, hf, hfs, hfr⟩ := hpre
  have hu : absorbNonceStackSize = 320 := rfl
  have hb : (stackBelow m0 absorbNonceStackSize).toNat = (rspOf m0).toNat - 320 :=
    Update.stackBelow_toNat hs
  unfold Apart at hfs hrs
  rw [hb, hu] at hfs hrs
  refine ⟨hf, hs, hs8, ?_, hnw, ?_, hfr⟩
  · exact hfs.imp id fun h => by unfold fsAt spAt; omega
  · exact hrs.imp id fun h => by unfold spAt; omega

theorem frm_toNat {m0 : MachineData} (g : Geo m0) : (frm m0).toNat = (spAt m0).toNat - 32 :=
  Update.toNat_sub_ofNat (by have := g.s; omega)

/-- What `absorb_nonce` changes, as numbers. -/
theorem chg_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    Chg m0 p ↔ ((fsAt m0).toNat ≤ p.toNat ∧ p.toNat < (fsAt m0).toNat + 240) ∨
      ((spAt m0).toNat - 320 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat) := by
  have hb : (stackBelow m0 absorbNonceStackSize).toNat = (spAt m0).toNat - 320 :=
    Update.stackBelow_toNat g.s
  have hu : absorbNonceStackSize = 320 := rfl
  unfold Chg
  rw [hu] at hb ⊢
  rw [inRange_iff g.f, inRange_iff (by rw [hb]; have := g.s8; have := g.s; omega), hb]
  have := g.s
  omega

/-- What the code after the prologue changes, as numbers. -/
theorem chgL_iff {m0 : MachineData} (g : Geo m0) (p : BitVec 64) :
    ChgL m0 p ↔ ((fsAt m0).toNat ≤ p.toNat ∧ p.toNat < (fsAt m0).toNat + 240) ∨
      ((spAt m0).toNat - 320 ≤ p.toNat ∧ p.toNat < (spAt m0).toNat - 24) := by
  have hb : (stackBelow m0 absorbNonceStackSize).toNat = (spAt m0).toNat - 320 :=
    Update.stackBelow_toNat g.s
  unfold ChgL
  rw [inRange_iff g.f, inRange_iff (by rw [hb]; have := g.s8; have := g.s; omega), hb]
  have := g.s
  omega

theorem chg_of_chgL {m0 : MachineData} (g : Geo m0) {p : BitVec 64} (h : ChgL m0 p) :
    Chg m0 p := by
  rw [chgL_iff g] at h
  rw [chg_iff g]
  omega

/-- The stack's bytes from the frame. -/
theorem stack_frm {m0 : MachineData} (g : Geo m0) {i : Nat} (hi : i < 40) :
    rspOf m0 - BitVec.ofNat 64 absorbNonceStackSize + BitVec.ofNat 64 (288 + i) =
      frm m0 + BitVec.ofNat 64 i := by
  have hs := g.s
  have hs8 := g.s8
  have hsb : (rspOf m0 - BitVec.ofNat 64 absorbNonceStackSize).toNat = (spAt m0).toNat - 320 :=
    Update.stackBelow_toNat hs
  have e1 : (rspOf m0 - BitVec.ofNat 64 absorbNonceStackSize + BitVec.ofNat 64 (288 + i)).toNat =
      (spAt m0).toNat - 32 + i := by
    rw [toNat_add_ofNat' (by rw [hsb]; omega), hsb]
    omega
  have e2 : (frm m0 + BitVec.ofNat 64 i).toNat = (spAt m0).toNat - 32 + i := by
    rw [toNat_add_ofNat' (by rw [frm_toNat g]; omega), frm_toNat g]
  exact BitVec.eq_of_toNat_eq (e1.trans e2.symm)

/-- The frame's mapped bytes: the stack's at the entry. -/
theorem frm_mapped {m0 : MachineData} (hpre : AbsorbNoncePre m0) :
    Mapped m0.dmem (frm m0) 40 := fun i hi => by
  have := hpre.1.2.2 (288 + i) (by show 288 + i < 320 + 8; omega)
  rwa [stack_frm (geo_of hpre) hi] at this

/-- A pushed register's slot is outside what the code after the prologue changes. -/
theorem push_not_chgL {m0 : MachineData} (g : Geo m0) {o i : Nat} (ho : 8 ≤ o)
    (hoi : o + i < 32) : ¬ChgL m0 (frm m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [chgL_iff g, add_ofNat_add, toNat_add_ofNat' (by rw [frm_toNat g]; have := g.s8; omega),
    frm_toNat g]
  have := g.fs
  have := g.s
  omega

/-- `Frame` after a step that keeps the callee-saved registers and RSP, changes memory only
where the code after the prologue does, and unmaps nothing. -/
theorem Frame.update {m0 m m' : MachineData} (g : Geo m0) (hf : Frame m0 m) (hs : Saved m m')
    (hsp : rspOf m' = rspOf m) (hd : ∀ p, ¬ChgL m0 p → m'.dmem.get? p = m.dmem.get? p) :
    Frame m0 m' where
  rbx := (hs.1 .rbx rfl).trans hf.rbx
  r14 := (hs.1 .r14 rfl).trans hf.r14
  rsp := hsp.trans hf.rsp
  saved := by
    have hsv := hf.saved
    simp only [AllOf, pushSlots] at hsv ⊢
    obtain ⟨s0, s1, -⟩ := hsv
    have key : ∀ {o : Nat} {w : BitVec 64}, 8 ≤ o → o + 8 ≤ 32 →
        WordAt m.dmem (frm m0 + BitVec.ofNat 64 o) w →
        WordAt m'.dmem (frm m0 + BitVec.ofNat 64 o) w := fun ho ho8 hw i hi => by
      simp only [List.length_map, List.length_range] at hi
      rw [hd _ (push_not_chgL g ho (by omega))]
      exact hw i (by simp [hi])
    exact ⟨key (by decide) (by decide) s0, key (by decide) (by decide) s1, trivial⟩
  regs := by
    have hr := hf.regs
    simp only [AllOf, keptRegs] at hr ⊢
    obtain ⟨r0, r1, r2, r3, -⟩ := hr
    exact ⟨(hs.1 .rbp rfl).trans r0, (hs.1 .r12 rfl).trans r1, (hs.1 .r13 rfl).trans r2,
      (hs.1 .r15 rfl).trans r3, trivial⟩
  same p hp := by
    rw [hd p fun h => hp (chg_of_chgL g h)]
    exact hf.same p hp
  kept p hp := hs.2 p (hf.kept p hp)

/-- The state stays mapped after the prologue. -/
theorem fs_mapped {m0 m : MachineData} (hpre : AbsorbNoncePre m0) (hfr : Frame m0 m) :
    Mapped m.dmem (fsAt m0) 240 := fun i hi => hfr.kept _ (hpre.2.2.2.1 i hi)

/-- The environment after the prologue: the state and the frame. -/
theorem wf_head {m0 m : MachineData} (hpre : AbsorbNoncePre m0) (hfr : Frame m0 m)
    {vs : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine m [(fsAt m0, 240), (frm m0, 40)] vs ret).WF := by
  have g := geo_of hpre
  refine Env.wf_of ⟨⟨fs_mapped hpre hfr, g.f⟩,
    ⟨fun i hi => hfr.kept _ (frm_mapped hpre i hi), ?_⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
  · show (frm m0).toNat + 40 ≤ _
    rw [frm_toNat g]
    have := g.s8
    have := g.s
    omega
  · show (fsAt m0).toNat + 240 ≤ (frm m0).toNat ∨ (frm m0).toNat + 40 ≤ (fsAt m0).toNat
    rw [frm_toNat g]
    have := g.fs
    have := g.s
    omega

/-- `headS` describes a state after the prologue. -/
theorem match_headS {m0 m : MachineData} (hfr : Frame m0 m) {vs : Nat → BitVec 64}
    {ret : BitVec 64} :
    Match (Env.ofMachine m [(fsAt m0, 240), (frm m0, 40)] vs ret) headS m :=
  match_ofMachine (sregions := [240, 40]) (known := [(.rbx, .ptr 0 0), (.rsp, .ptr 1 8)])
    (labels := []) (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩
    ⟨hfr.rbx.trans (BitVec.add_zero _).symm, hfr.rsp.trans rfl, trivial⟩ trivial trivial trivial

/-- `midS c` describes a state after the prologue whose RDI is `4 c`. -/
theorem match_midS {m0 m : MachineData} (hfr : Frame m0 m) {c : Nat}
    (hrdi : reg m .rdi = BitVec.ofNat 64 (4 * c)) {vs : Nat → BitVec 64} {ret : BitVec 64} :
    Match (Env.ofMachine m [(fsAt m0, 240), (frm m0, 40)] vs ret) (midS c) m :=
  match_ofMachine (sregions := [240, 40])
    (known := [(.rbx, .ptr 0 0), (.rsp, .ptr 1 8), (.rdi, .lit (4 * c))])
    (labels := []) (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩
    ⟨hfr.rbx.trans (BitVec.add_zero _).symm, hfr.rsp.trans rfl, hrdi, trivial⟩
    trivial trivial trivial

/-- The addresses a block's writes cover, where each is in the state or in the frame's first 8
bytes, are among those the code after the prologue changes. -/
theorem chgL_of_written {m0 m : MachineData} (g : Geo m0) {vs : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {p : BitVec 64}
    (hS : ∀ w ∈ S.mem, (w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 240) ∨ (w.r = 1 ∧ w.off + w.n ≤ 8))
    (hw : Written (Env.ofMachine m [(fsAt m0, 240), (frm m0, 40)] vs ret) S p) : ChgL m0 p := by
  obtain ⟨w, hw, b, sz, hb, h1, h2⟩ := hw
  change ([(fsAt m0, 240), (frm m0, 40)] : List (BitVec 64 × Nat))[w.r]? = some (b, sz) at hb
  rw [chgL_iff g]
  rcases hS w hw with ⟨hr, -, hle⟩ | ⟨hr, hle⟩
  · rw [hr] at hb
    obtain ⟨rfl, rfl⟩ : fsAt m0 = b ∧ 240 = sz := by simpa using hb
    omega
  · rw [hr] at hb
    obtain ⟨rfl, rfl⟩ : frm m0 = b ∧ 40 = sz := by simpa using hb
    rw [frm_toNat g] at h1 h2
    have := g.s
    omega

/-- **The rate zeroed**: where a block's newest write over each lane of the rate is a zero word
and no write covers the capacity, lanes `A` become `zeroRate A`. -/
theorem lanes_zeroRate {m0 m m' : MachineData} {vs : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {A : KeccakState}
    (hm : Match (Env.ofMachine m [(fsAt m0, 240), (frm m0, 40)] vs ret) S m')
    (hS : ∀ j < 25, firstOverlap 0 (32 + 8 * j) 8 S.mem =
      if j < 16 then some ⟨0, 32 + 8 * j, 8, .lit 0⟩ else none)
    (hA : ∀ j < 25, WordAt m.dmem (fsAt m0 + BitVec.ofNat 64 (32 + 8 * j))
      (Keccak.lane A j).toBitVec) {j : Nat} (hj : j < 25) :
    WordAt m'.dmem (fsAt m0 + BitVec.ofNat 64 (32 + 8 * j))
      (Keccak.lane (zeroRate A) j).toBitVec := by
  have h := hS j hj
  rw [lane_zeroRate _ hj]
  by_cases h16 : j < 16
  · rw [ite_pos' h16] at h ⊢
    exact wordAt_write (sz := 240) hm rfl (by omega) h
  · rw [ite_neg' h16] at h ⊢
    exact wordAt_keep (sz := 240) hm rfl (by omega) h (hA j hj)

/-- The return address: the frame's bytes 32 to 39, the entry's 8 bytes at RSP. -/
theorem load_ret {env : Env} {m0 m : MachineData} (g : Geo m0)
    (hm0 : Mapped m0.dmem (frm m0) 40) (hsame : SameOutside m0.dmem m.dmem (Chg m0))
    (hb : env.base 1 = frm m0) (hd : env.mem0 = m.dmem) :
    env.load 1 32 8 = BitVec.ofInt 64 ((Mem.loadInt m0.dmem (rspOf m0) 8).getD 0) := by
  have haddr : ∀ j, frm m0 + BitVec.ofNat 64 (32 + j) = rspOf m0 + BitVec.ofNat 64 j :=
    fun j => by
      rw [← add_ofNat_add]
      congr 1
      rw [frm]
      exact BitVec.sub_add_cancel _ _
  have hget : ∀ j < 8, m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      some ((m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj => by
    have := hm0 (32 + j) (by omega)
    rw [haddr] at this
    revert this
    cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) <;> simp
  rw [loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
  unfold Env.load
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [hb, hd, haddr, hsame]
  rw [chg_iff g, toNat_add_ofNat' (by have := g.s8; show (spAt m0).toNat + j < _; omega)]
  have := g.fs
  have := g.s8
  have e : (spAt m0).toNat = (rspOf m0).toNat := rfl
  omega

end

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
theorem hb6 (hp : Placed code k) : b6.IsInfixAt (Host.prog) (k + b6Offset) :=
  b6_in_code.trans hp.1 (List.cons_ne_nil _ _)

theorem lbl_entry (hp : Placed code k) :
    Labels.label entryLabel = Host.addrOf (k + b0Offset) :=
  hp.label entry_at
theorem lbl_3 (hp : Placed code k) : Labels.label label_3 = Host.addrOf (k + b4Offset) :=
  hp.label label_3_at
theorem lbl_4 (hp : Placed code k) : Labels.label label_4 = Host.addrOf (k + b5Offset) :=
  hp.label label_4_at

end

end AbsorbNonce

end NativeRustcProverX64.Transcript
