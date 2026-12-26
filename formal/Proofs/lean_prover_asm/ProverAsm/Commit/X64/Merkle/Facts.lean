module

public import ProverAsm.Commit.X64.Merkle.Entry
public import Native.Keccak.Lanes

/-!
# `MerkleBuilder::new`'s facts at its cuts

What the run knows at each cut beyond the cut's template (`fact`), over the entry state `m0` with the
runtime at `σ0` and the arguments `nl rw dw lw`: the runtime at some `σ` (`RtF`), the direction flag clear,
the ghosts' values as numbers, the blocks the run allocated (`Blk`), the zero prefix's state (`KF`), the
leaf hasher in the frame (`LH`), the counters' boxes written so far (`Slots`). The cuts by index (`node`)
and the measure the run decreases (`μ`).

The generic lemmas: a call's runtime precondition (`rtPre_call`); the stack below the frame (`stack_m0`);
the regions `0`-`5` of every cut are `Ent` (`ent_rs0`); the zero prefix's bytes (`lanesOf_lanesBytes`).
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverAsm.Model.Merkle LeanVM.Protocol.KeccakHash LeanVM.Semantics
open ProverAsm.Statement.Transcript (lanesBytes)
open ProverAsm.Statement.Keccak (lanesOf)

@[expose] public section

/-- `log2` of the leaves: the top level. -/
def kOf (nl : Nat) : Nat := Nat.log2 nl

/-- The units of level `j`: `ceil((nl >> j) / 1024)`. -/
def unitsOf (nl j : Nat) : Nat := (nl >>> j + 1023) / 1024

/-- The zero blocks. -/
def zbOf (dw lw : Nat) : Nat := (8 * lw - 8 * dw) / 136

/-- The leaf hasher. -/
def hasher (rw dw lw : Nat) : LeafHasher := LeafHasher.new (8 * rw) (8 * dw) (8 * lw)

/-- The leaves are a power of two `2^kk`, `kk ≤ 62`. -/
def Pow (nl : Nat) : Prop := ∃ kk, nl = 2 ^ kk ∧ kk ≤ 62

/-- The asserts on the word counts. -/
def Args (rw dw lw : Nat) : Prop := 1 ≤ dw ∧ dw ≤ rw ∧ rw ≤ lw

/-- The GOT slots' ghosts. -/
def GotG [Kraken.Labels] (g : Nat → BitVec 64) : Prop :=
  g 18 = gotAddr "malloc" ∧ g 19 = gotAddr "calloc" ∧ g 20 = gotAddr "realloc" ∧ g 21 = gotAddr "free"

section
variable [Kraken.Labels] (rt : Runtime) (Srt : Nat) (σ0 : RtState) (m0 : MachineData) (nl rw dw lw : Nat)

/-- What every cut after the entry knows. -/
structure Cm (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  rtf : RtF rt σ0 m0 σ d.dmem
  df : d.df = false
  pow : Pow nl
  cut : (g 22).toNat = cutOf nl
  len : (g 23).toNat = lenOf nl

/-- The nodes' buffer (ghost `25`): a block the run allocated, 16-aligned. -/
structure Nodes (σ : RtState) (g : Nat → BitVec 64) : Prop where
  ne : g 25 ≠ 0
  al : (g 25).toNat % 16 = 0
  blk : Blk σ0 m0 σ (g 25) (32 * lenOf nl)

/-- The zero prefix's loop: the zero blocks (`27`), the row's and the leaf's bytes (`28`, `29`), the calls
left (`26`), the state at frame offset `136` after `zb - left + 1` permutations. -/
structure KF (g : Nat → BitVec 64) (d : MachineData) : Prop where
  args : Args rw dw lw
  zb : (g 27).toNat = zbOf dw lw
  row : (g 28).toNat = 8 * rw
  leaf : (g 29).toNat = 8 * lw
  left1 : 1 ≤ (g 26).toNat
  left2 : (g 26).toNat ≤ zbOf dw lw
  state : BytesAt d.dmem (g 17 + BitVec.ofNat 64 136)
    (lanesBytes (zeroPrefix keccakF1600 (zbOf dw lw - (g 26).toNat + 1)))

/-- The leaf hasher at frame offset `336`. -/
def LH (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  LeafHasherAt d.dmem (g 17 + BitVec.ofNat 64 336) (hasher rw dw lw)

/-- The levels' ghosts: `lzcnt N` (`31`), the levels (`32`), their bytes in the outer box (`33`). -/
def MF (g : Nat → BitVec 64) : Prop :=
  (g 31).toNat = 63 - kOf nl ∧ (g 32).toNat = kOf nl + 1 ∧ (g 33).toNat = 16 * (kOf nl + 1)

/-- The outer box (ghost `30`): a block the run allocated, apart from the nodes' buffer (ghost `25`). -/
structure Box (σ : RtState) (g : Nat → BitVec 64) : Prop where
  ne : g 30 ≠ 0
  blk : Blk σ0 m0 σ (g 30) (16 * (kOf nl + 1))
  nodes : Apart (g 30) (16 * (kOf nl + 1)) (g 25) (32 * lenOf nl)

/-- Level `i`'s 16 bytes of the box at `box`: the counters' block `u` and the units; the block zero,
apart from the box and from the nodes' buffer at `np`. -/
structure SlotOk (σ : RtState) (d : MachineData) (box np : BitVec 64) (i : Nat) (u : BitVec 64) : Prop where
  ptr : UsizeAt d.dmem (box + BitVec.ofNat 64 (16 * i)) u.toNat
  units : UsizeAt d.dmem (box + BitVec.ofNat 64 (16 * i + 8)) (unitsOf nl i)
  blk : Blk σ0 m0 σ u (8 * unitsOf nl i)
  zero : BytesAt d.dmem u (List.replicate (8 * unitsOf nl i) 0)
  apart : Apart u (8 * unitsOf nl i) box (16 * (kOf nl + 1))
  nodes : Apart u (8 * unitsOf nl i) np (32 * lenOf nl)

/-- The levels below `j` written in the box, their counters' blocks pairwise apart. -/
def Slots (σ : RtState) (d : MachineData) (box np : BitVec 64) (j : Nat) : Prop :=
  ∃ u : Nat → BitVec 64, (∀ i < j, SlotOk σ0 m0 nl σ d box np i (u i)) ∧
    ∀ i < j, ∀ i' < i, Apart (u i) (8 * unitsOf nl i) (u i') (8 * unitsOf nl i')

/-- `calloc`'s block of level `j` (ghost `43`): zero, or a zero block the run allocated, apart from the
box, the nodes' buffer and the counters' blocks of the levels below `j` (the words of the box). -/
def Cal (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) (j : Nat) : Prop :=
  g 43 = 0 ∨ (Blk σ0 m0 σ (g 43) (8 * unitsOf nl j) ∧
    BytesAt d.dmem (g 43) (List.replicate (8 * unitsOf nl j) 0) ∧
    Apart (g 43) (8 * unitsOf nl j) (g 30) (16 * (kOf nl + 1)) ∧
    Apart (g 43) (8 * unitsOf nl j) (g 25) (32 * lenOf nl) ∧
    ∀ i < j, Apart (g 43) (8 * unitsOf nl j) (NativeRustcX64.word d.dmem (g 30 + BitVec.ofNat 64 (16 * i)))
      (8 * unitsOf nl i))

/-- The units of level `j` (`44`) and their bytes (`45`). -/
def Un (g : Nat → BitVec 64) (j : Nat) : Prop :=
  (g 44).toNat = unitsOf nl j ∧ (g 45).toNat = 8 * unitsOf nl j

/-- The level's slot (`42`) in the box. -/
def SlotG (g : Nat → BitVec 64) : Prop := g 42 = g 30 + BitVec.ofNat 64 (16 * (g 40).toNat)

/-- What the cuts from `cM` on know. -/
structure Base (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  cm : Cm rt σ0 m0 nl σ g d
  nodes : Nodes σ0 m0 nl σ g
  args : Args rw dw lw
  lh : LH rw dw lw g d

/-- The facts at each cut. -/
def fact : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => fun _ d => RtF rt σ0 m0 σ0 d.dmem ∧ d.df = false
  | 1 => fun g d => ∃ σ, Cm rt σ0 m0 nl σ g d ∧ (g 25 = 0 ∨ Nodes σ0 m0 nl σ g)
  | 2 => fun g d => ∃ σ, Cm rt σ0 m0 nl σ g d ∧ Nodes σ0 m0 nl σ g ∧ KF rw dw lw g d
  | 3 => fun g d => ∃ σ, Base rt σ0 m0 nl rw dw lw σ g d ∧ MF nl g
  | 4 => fun g d => ∃ σ, Base rt σ0 m0 nl rw dw lw σ g d ∧ MF nl g ∧ (g 30 = 0 ∨ Box σ0 m0 nl σ g)
  | 5 => fun g d => ∃ σ, Base rt σ0 m0 nl rw dw lw σ g d ∧ Box σ0 m0 nl σ g ∧ (g 41).toNat = kOf nl ∧
      (g 40).toNat < kOf nl ∧ SlotG g ∧ Slots σ0 m0 nl σ d (g 30) (g 25) (g 40).toNat ∧ MF nl g
  | 6 => fun g d => ∃ σ, Base rt σ0 m0 nl rw dw lw σ g d ∧ Box σ0 m0 nl σ g ∧ (g 41).toNat = kOf nl ∧
      (g 40).toNat < kOf nl ∧ SlotG g ∧ Slots σ0 m0 nl σ d (g 30) (g 25) (g 40).toNat ∧ Un nl g (g 40).toNat ∧
      Cal σ0 m0 nl σ g d (g 40).toNat ∧ MF nl g
  | _ => fun g d => ∃ σ, Base rt σ0 m0 nl rw dw lw σ g d ∧ Box σ0 m0 nl σ g ∧ (g 40).toNat = kOf nl ∧
      SlotG g ∧ Slots σ0 m0 nl σ d (g 30) (g 25) (kOf nl) ∧ Un nl g (kOf nl) ∧ Cal σ0 m0 nl σ g d (kOf nl) ∧ MF nl g

end

/-- The cuts by index. -/
def node : Nat → Cut2
  | 0 => entry
  | 1 => cA
  | 2 => cK
  | 3 => cM
  | 4 => cB
  | 5 => cL
  | 6 => cC2
  | _ => cC1

/-- The phases' weight, above twice `2 ^ 64`. Irreducible: a unification that unfolds its product would
count in unary; proofs use `W_big`. -/
@[irreducible] def W : Nat := 2 ^ 66

/-- The phases' weights, by cut. -/
def phase (j : Nat) : Nat := [7, 6, 5, 4, 3, 1, 1].getD j 0

/-- The measure: the phase, then the calls left of the zero prefix's loop, then the levels left (no match
on `j`: the kernel unfolds it). -/
def μ (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  phase j * W + (if j = 2 then (g 26).toNat else 0) +
    (if j = 5 then 2 * (2 ^ 64 - (g 40).toNat) + 1 else if j = 6 then 2 * (2 ^ 64 - (g 40).toNat) else 0)

end

public section

theorem W_big : 2 ^ 66 ≤ W := by unfold W; exact Nat.le_refl _

open Native.Keccak.Proof in
/-- **A state's bytes read back** as its lanes. -/
theorem lanesOf_lanesBytes (s : KeccakState) : lanesOf (lanesBytes s) = s := by
  apply Vector.ext
  intro i hi
  simp only [lanesOf, Vector.getElem_ofFn]
  refine (littleEndianLane_wordsBytes s.toList i).trans ?_
  rw [List.getD_eq_getElem?_getD, Vector.getElem?_toList, Vector.getElem?_eq_getElem hi]
  rfl

theorem permuteTimes_succ' (π : KeccakState → KeccakState) :
    ∀ (n : Nat) (s : KeccakState), permuteTimes π (n + 1) s = π (permuteTimes π n s)
  | 0, _ => rfl
  | n + 1, s => by
    show permuteTimes π (n + 1) (π s) = π (permuteTimes π n (π s))
    exact permuteTimes_succ' π n (π s)

variable [Host] {rt : Runtime} {S Srt : Nat} {σ0 : RtState} {m0 : MachineData} {nl rw dw lw : Nat}

/-- **`new`'s stack and return address** were data memory at the entry and none of the runtime's. -/
theorem ret_m0 (hpre : NewPre rt S σ0 nl rw dw lw m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  have hscr := NewPre.scr hpre
  obtain ⟨⟨⟨hS1, hS2, hSm⟩, -⟩, -⟩ := hpre
  have hy : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  refine ⟨?_, hscr a h⟩
  unfold scratchRet at h
  rw [inRange_iff (by omega), hy] at h
  have := hSm (a.toNat + S - (rspOf m0).toNat) (by omega)
  rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (a.toNat + S - (rspOf m0).toNat) = a from
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), hy]; omega)] at this

/-- The callees' stack is in `new`'s. -/
theorem callee_scr (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)) (Sc Srt) a) : scratchRet m0 S a := by
  obtain ⟨⟨⟨hS1, hS2, -⟩, -⟩, -⟩ := hpre
  have hx : (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)).toNat = (rspOf m0).toNat - (608 + Sc Srt) := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  have hy : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  rw [inRange_iff (by omega), hx] at h
  unfold scratchRet
  rw [inRange_iff (by omega), hy]
  omega

/-- **The callees' stack** was data memory at the entry and none of the runtime's. -/
theorem stack_m0 (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)) (Sc Srt) a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a :=
  ret_m0 hpre (callee_scr hpre hS h)

/-- The callee's scratch stack at a call from the frame (RSP at its base) lies in the callees' stack. -/
theorem scratch_sub (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {d1 : MachineData}
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 608) {n : Nat} (hn : n ≤ Sc Srt) {a : BitVec 64}
    (h : InRange (rspOf d1 - BitVec.ofNat 64 n) n a) :
    InRange (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)) (Sc Srt) a := by
  obtain ⟨⟨⟨hS1, hS2, -⟩, -⟩, -⟩ := hpre
  have hb := toNat_base (m := m0) (by omega)
  have hx : (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)).toNat = (rspOf m0).toNat - (608 + Sc Srt) := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  have hy : (rspOf d1 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - 608 - n := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega), hrsp, hb]; omega), toNat_ofNat_lt (by omega),
      hrsp, hb]
  rw [inRange_iff (by omega), hy] at h
  rw [inRange_iff (by omega), hx]
  omega

/-- A call's stack and return address from the frame (RSP at its base) lie in `new`'s. -/
theorem scratchRet_sub (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {d1 : MachineData}
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 608) {a : BitVec 64} (h : scratchRet d1 Srt a) :
    scratchRet m0 S a := by
  obtain ⟨⟨⟨hS1, hS2, -⟩, -⟩, -⟩ := hpre
  have hSc : Srt ≤ Sc Srt := Nat.le_max_left _ _
  have hb := toNat_base (m := m0) (by omega)
  have hx : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  have hy : (rspOf d1 - BitVec.ofNat 64 Srt).toNat = (rspOf m0).toNat - 608 - Srt := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega), hrsp, hb]; omega), toNat_ofNat_lt (by omega),
      hrsp, hb]
  unfold scratchRet at h ⊢
  rw [inRange_iff (by omega), hy] at h
  rw [inRange_iff (by omega), hx]
  omega

/-- **A call's runtime precondition** from the frame (RSP at its base). -/
theorem rtPre_call (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {σ : RtState}
    {d1 : MachineData} (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 608) (hk : KeptOff σ0.own m0.dmem d1.dmem)
    (hf : RtF rt σ0 m0 σ d1.dmem) : RtPre rt Srt σ d1 := by
  have hpre' := hpre
  have hgo := hpre.1.2.2.2.2.2
  obtain ⟨⟨⟨hS1, hS2, hSm⟩, -⟩, -⟩ := hpre
  have hb := toNat_base (m := m0) (by omega)
  have hSc : Srt ≤ Sc Srt := Nat.le_max_left _ _
  have hy : (rspOf d1 - BitVec.ofNat 64 Srt).toNat = (rspOf m0).toNat - 608 - Srt := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega), hrsp, hb]; omega), toNat_ofNat_lt (by omega),
      hrsp, hb]
  refine ⟨⟨by rw [hrsp, hb]; omega, by rw [hrsp, hb]; omega, fun i hi => ?_⟩, hf.inv, hf.apart,
    fun p hp ho => ?_, hf.got, fun l hl i hi h => hgo l hl i hi (scratchRet_sub hpre' hS hrsp h)⟩
  · by_cases h8 : i < Srt
    · have hs := stack_m0 hpre' hS (a := rspOf d1 - BitVec.ofNat 64 Srt + BitVec.ofNat 64 i)
        (scratch_sub hpre' hS hrsp hSc ?_)
      · exact hk _ hs.2 hs.1
      rw [inRange_iff (by omega), hy, toNat_add_ofNat _ _ (by omega), hy]
      omega
    · have := And.intro (frame_ent hpre' hS (i := i - Srt) (by omega)).2.1
        (frame_ent hpre' hS (i := i - Srt) (by omega)).1
      refine (fun h : _ ∧ _ => hk _ h.1 h.2) ?_
      rwa [show rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 (i - Srt) =
        rspOf d1 - BitVec.ofNat 64 Srt + BitVec.ofNat 64 i from BitVec.eq_of_toNat_eq (by
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hy, hb]; omega)] at this
  · have hm := ret_m0 hpre' (scratchRet_sub hpre' hS hrsp hp)
    rcases hf.own p ho with h1 | h1
    · exact hm.2 h1
    · unfold Unm at h1
      have := hm.1
      rw [Option.isNone_iff_eq_none.mp h1] at this
      cases this

/-- The regions `0`-`5` of every cut: the frame, the result, the GOT slots. -/
theorem ent_rs0 (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {g : Nat → BitVec 64}
    (hfix : Fixed m0 608 g) (hgot : GotG g) {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : (rs0.map fun p => (g p.1, p.2))[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    Ent Srt σ0 m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨g1, g2, g3, g4⟩ := hgot
  rcases r with _ | _ | _ | _ | _ | _ | r <;> simp [rs0] at hr <;> obtain ⟨rfl, rfl⟩ := hr
  · rw [hfix.base_eq]; exact frame_ent hpre hS hi
  · rw [show g 5 = reg m0 .rdi from hfix.regs .rdi]; exact result_ent hpre hS hi
  · rw [g1]; exact got_ent hpre hS (by simp [newGot]) hi
  · rw [g2]; exact got_ent hpre hS (by simp [newGot]) hi
  · rw [g3]; exact got_ent hpre hS (by simp [newGot]) hi
  · rw [g4]; exact got_ent hpre hS (by simp [newGot]) hi

end

end ProverAsm.Commit.X64.Merkle
