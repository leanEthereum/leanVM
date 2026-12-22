module

public import ProverAsm.Commit.X64.Keep.Cuts
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.Fragment
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# The fragment's start: `CommitPre` is at the cut `c0`

At the fragment's start `m` (`proveCommitLoc`, directive 3267), the machine is at `c0` (`start_at`), as a
function entered from `m` with `fsz = 8`: ghost 17, region 0's base, is RSP − 8, so that frame slot
`o(%rsp)` is offset `o + 8` of region 0 (`Keep.Cuts`). The ghosts (`startG`): below 18 the fixed ones
(`fixedG`); 18 to 21 the label regions' bases, `TOPOLOGY` and the GOT slots of `malloc`, `free`, `memcpy`;
22 to 28 the live-in frame words `136`, `1832`, `1840`, `1992`, `2000`, `920`, `1696`.

The regions (`keepRegions`) are what `CommitPre` states of them: the frame (`FragmentFrame`, its return slot
from the stack, `StackOk` with at least 8 bytes), `TOPOLOGY` (`TopologyAt`, `FragmentFrame`), the GOT slots
(`GotSlots`). The outer memory `Out` is a parameter, apart from them.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 LeanVM.Parameters

@[expose] public section

section
variable [Kraken.Labels]

/-- The ghosts at the start `m`: the fixed ones, the label regions' bases, the live-in frame words. -/
def startG (m : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m 8 j else
  match j with
  | 18 => addrOf topologyLabel
  | 19 => gotAddr "malloc"
  | 20 => gotAddr "free"
  | 21 => gotAddr "memcpy"
  | 22 => word m.dmem (frameAt m 136)
  | 23 => word m.dmem (frameAt m 1832)
  | 24 => word m.dmem (frameAt m 1840)
  | 25 => word m.dmem (frameAt m 1992)
  | 26 => word m.dmem (frameAt m 2000)
  | 27 => word m.dmem (frameAt m 920)
  | 28 => word m.dmem (frameAt m 1696)
  | _ => 0

/-- The regions of every cut at the start `m`: the frame from RSP − 8, `TOPOLOGY`, the GOT slots. -/
def keepRegions (m : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m - BitVec.ofNat 64 8, 2896), (addrOf topologyLabel, 20), (gotAddr "malloc", 8), (gotAddr "free", 8),
    (gotAddr "memcpy", 8)]

theorem c0_regions (m : MachineData) : c0.regions (startG m) = keepRegions m := rfl

end

/-! ## Addresses -/

/-- Byte `j ≥ o` from `a` is byte `j - o` from `a + o`. -/
theorem add_split (a : BitVec 64) {o j : Nat} (h : o ≤ j) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 (j - o) = a + BitVec.ofNat 64 j := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h]

/-- An address `i < n` bytes from `b` is in the `n` bytes from `b`. -/
theorem inRange_add (b : BitVec 64) {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) :
    InRange b n (b + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm b, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- A byte as `byteOf` and as the digit `WordAt.byte` gives. -/
theorem byteOf_digit (v : BitVec 64) (i : Nat) : byteOf v i = UInt8.ofNat (v.toNat / 256 ^ i) := by
  rw [byteOf, Nat.pow_mul]

/-- **A mapped word as `WordAt`**: the executor's `word` read little-endian. -/
theorem word_wordAt {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) : WordAt d a 8 (word d a).toNat :=
  wordAt_of_digits (word d a).isLt fun _ hi => by rw [get?_of_word h hi, byteOf_digit]

/-- A live-in frame word's ghost value: the frame word at `o` (`frameWord`). -/
theorem word_frameAt {m : MachineData} (hmap : Mapped m.dmem (rspOf m) 2888) {o : Nat} (ho : o + 8 ≤ 2888) :
    (word m.dmem (frameAt m o)).toNat = frameWord m o :=
  (word_wordAt (hmap.shift (o := o) (n' := 8) ho)).2.symm

/-- `TOPOLOGY`'s 20 bytes are data memory. -/
theorem TopologyAt.mapped [Kraken.Labels] {T : Nat} {d : DataMem} (h : TopologyAt T d) :
    Mapped d (addrOf topologyLabel) 20 := fun j hj => by
  obtain ⟨perf, eff, hw0, hw8, hw16, -⟩ := h
  by_cases h0 : j < 8
  · exact hw0.1 j h0
  by_cases h1 : j < 16
  · rw [← add_split _ (show 8 ≤ j by omega)]; exact hw8.1 (j - 8) (by omega)
  · rw [← add_split _ (show 16 ≤ j by omega)]; exact hw16.1 (j - 16) (by omega)

/-! ## The start -/

section
variable [Host]

theorem c0_env_regions (m d : MachineData) (k : Nat) :
    (c0.envAt k (startG m) d).regions = keepRegions m := rfl

/-- **The fragment's start is at `c0`**: from `CommitPre` (with at least 8 bytes of stack, the return slot
below RSP), at directive 3267 of code placed at `k`, as a function entered from `m` with `fsz = 8`, the
ghosts `startG m`, an outer memory `Out` apart from the cut's regions, any heap part `H` and facts `P` that
hold at the start. -/
theorem start_at {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {msg : List K} {m : MachineData} {k : Nat}
    (h : CommitPre rt S σ T pool wp cell sc proveCommitLoc msg m) (hS : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hOut : ∀ p, Out p → ¬ InRegions (keepRegions m) p) (hP : P (startG m) m) :
    At2 k m 8 Out H c0 P (startG m) ⟨m, Host.addrOf (k + c0.i)⟩ := by
  obtain ⟨-, -, hF, hRt, hPool, -⟩ := h
  obtain ⟨hstk, -, -, -, ⟨hgot, -, -⟩, -⟩ := hRt
  -- the regions' bytes are data memory
  have hfm : Mapped m.dmem (rspOf m - BitVec.ofNat 64 8) 2896 := hF.mapped hstk hS
  obtain ⟨h8, hnw, hmap, -, hsa, hapG, -⟩ := hF
  have htnw : NoWrap (addrOf topologyLabel) 20 := hsa.2.1
  have htm : Mapped m.dmem (addrOf topologyLabel) 20 := TopologyAt.mapped hPool.1
  obtain ⟨⟨perf, eff, hw0, hw8, hw16, -⟩, -⟩ := hPool
  have hmap : Mapped m.dmem (rspOf m) 2888 := hmap
  have hnw : NoWrap (rspOf m) 2888 := hnw
  have hfn : (rspOf m - BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 8 := Fragment.fragBase_toNat h8
  have hg : ∀ l ∈ (["malloc", "free", "memcpy"] : List Label),
      WordAt m.dmem (gotAddr l) 8 (Kraken.Labels.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8 ∧
        Apart (rspOf m - BitVec.ofNat 64 8) 2896 (gotAddr l) 8 := fun l hl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    have hr : l ∈ runtimeSyms := by rcases hl with rfl | rfl | rfl <;> simp [runtimeSyms]
    obtain ⟨hw, hnwl, -⟩ := hgot l hr
    refine ⟨hw, hnwl, Fragment.apart_of_disjoint (by decide) (by decide) (by unfold NoWrap at hnw ⊢; omega) hnwl
      fun p h1 h2 => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnwl h2
    exact hapG l hr i hi h1
  -- `TOPOLOGY`'s bytes are a dispatch's statics, which `SharedApart` puts apart from the frame
  have hapT : Apart (rspOf m - BitVec.ofNat 64 8) 2896 (addrOf topologyLabel) 20 :=
    Fragment.apart_of_disjoint (by decide) (by decide) (by unfold NoWrap at hnw ⊢; omega) htnw fun p h1 h2 =>
      (hsa.2.2.2 p (.inr (.inl h2))).2.2.2
        ⟨(rspOf m - BitVec.ofNat 64 8, 2888 + 8), List.mem_append_right _ List.mem_cons_self, h1⟩
  -- the regions: the frame, `TOPOLOGY`, the slots
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (keepRegions m)[r]? = some (b, n) →
      (r = 0 ∧ b = rspOf m - BitVec.ofNat 64 8 ∧ n = 2896) ∨ (r = 1 ∧ b = addrOf topologyLabel ∧ n = 20) ∨
        (2 ≤ r ∧ ∃ l ∈ (["malloc", "free", "memcpy"] : List Label), b = gotAddr l ∧ n = 8) := by
    intro r b n hr
    match r, hr with
    | 0, hr => cases hr; exact .inl ⟨rfl, rfl, rfl⟩
    | 1, hr => cases hr; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    | 2, hr => cases hr; exact .inr (.inr ⟨Nat.le_refl _, "malloc", by simp, rfl, rfl⟩)
    | 3, hr => cases hr; exact .inr (.inr ⟨by omega, "free", by simp, rfl, rfl⟩)
    | 4, hr => cases hr; exact .inr (.inr ⟨by omega, "memcpy", by simp, rfl, rfl⟩)
    | _ + 5, hr => cases hr
  have hwf : (c0.envAt k (startG m) m).WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' hro hne hr hr' => ?_⟩
    · rw [c0_env_regions] at hr
      rcases hreg r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, l, hl, rfl, rfl⟩
      · unfold NoWrap at hnw; omega
      · exact htnw
      · exact (hg l hl).2.1
    · rw [c0_env_regions] at hr
      rcases hreg r b n hr with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, l, hl, rfl, rfl⟩
      · exact hfm i hi
      · exact htm i hi
      · exact (hg l hl).1.1 i hi
    · rw [c0_env_regions] at hr hr'
      have hro : r ∉ [1, 2, 3, 4] := hro
      rcases hreg r b n hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨h2, -⟩
      · rcases hreg r' b' n' hr' with ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, l, hl, rfl, rfl⟩
        · exact absurd rfl hne
        · exact hapT
        · exact (hg l hl).2.2
      · exact absurd (by simp) hro
      · have : r < 5 := Classical.byContradiction fun h => by
          rw [List.getElem?_eq_none (by simp [keepRegions]; omega)] at hr; cases hr
        exact absurd (by simp; omega) hro
  have hb0 : (c0.envAt k (startG m) m).base 0 = rspOf m - BitVec.ofNat 64 8 := rfl
  -- a live-in frame word's bytes
  have hin : ∀ o, o + 8 ≤ 2888 → ∀ i < 8, m.dmem.get? ((c0.envAt k (startG m) m).base 0 +
      BitVec.ofNat 64 (o + 8 + i)) = some (byteOf (word m.dmem (frameAt m o)) i) := fun o ho i hi => by
    rw [hb0, Fragment.fragBase_add m (by omega), show o + 8 + i - 8 = o + i by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    exact get?_of_word (hmap.shift (o := o) (n' := 8) ho) hi
  -- a GOT slot's bytes
  have hslot : ∀ l ∈ (["malloc", "free", "memcpy"] : List Label), ∀ i < 8,
      m.dmem.get? (gotAddr l + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (Kraken.Labels.label! l).toBitVec i) := fun l hl i hi => by
    rw [Nat.zero_add, (hg l hl).1.byte hi, byteOf_digit]
  have hfix : Fixed m 8 (startG m) :=
    ⟨fun r => by
      show (if r.idx < 18 then fixedG m 8 r.idx else _) = _
      simp only [show r.idx < 18 by cases r <;> decide, ↓reduceIte]
      exact fixedG_reg m 8 r, rfl, BitVec.sub_add_cancel _ _⟩
  refine ⟨rfl, hfix, hwf, Cut2.match_of (fun q hq => ?_) (fun w hw i hi => ?_) (fun q hq => ?_)
    (fun q hq => by simp [c0] at hq) (fun q hq => by simp [c0] at hq) (fun q hq => by simp [c0] at hq),
    Kept.refl _, SameOutside.refl _ _, fun r b n hr _ i hi hO => ?_, fun r hr => by simp [c0] at hr, hP⟩
  · simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show rspOf m = (c0.envAt k (startG m) m).base 0 + BitVec.ofInt 64 8
      rw [hb0]
      exact (BitVec.sub_add_cancel _ _).symm
    · show m.regs.get64 .rbp = startG m Reg64.rbp.idx
      exact (hfix.regs .rbp).symm
  · simp only [c0, fixedW, inW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · show m.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (16 + i)) = some (byteOf 0#64 i)
      rw [← add_split _ (Nat.le_add_right 16 i), Nat.add_sub_cancel_left, show BitVec.ofNat 64 16 = 16#64 from rfl,
        hw16.byte hi, byteOf_digit]
      rfl
    · exact hslot "malloc" (by simp) i hi
    · exact hslot "free" (by simp) i hi
    · exact hslot "memcpy" (by simp) i hi
    · exact hin 136 (by omega) i hi
    · exact hin 920 (by omega) i hi
    · exact hin 1696 (by omega) i hi
    · exact hin 1832 (by omega) i hi
    · exact hin 1840 (by omega) i hi
    · exact hin 1992 (by omega) i hi
    · exact hin 2000 (by omega) i hi
  · simp only [c0, labsF, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> rfl
  · rw [c0_regions] at hr
    have hn : n ≤ 2896 := by
      rcases hreg r b n hr with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ <;> omega
    exact hOut _ hO ⟨(b, n), List.mem_of_getElem? hr, inRange_add b hi (by omega)⟩

end

end

end ProverAsm.Commit.X64.Keep
