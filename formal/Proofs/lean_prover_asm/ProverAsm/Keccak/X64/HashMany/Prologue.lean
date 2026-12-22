module

public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.At2
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverAsm.Statement.Keccak.Contracts
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit
public meta import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit

/-!
# The prologue of `hash_many_from_state_uninit`: the realigned frame

The function pushes RBP and five callee-saved registers, keeps RSP in RBP, then aligns RSP down to
32 bytes (`andq $-32, %rsp`) and takes its 3136-byte frame below (`subq $3136, %rsp`). The aligned
frame's base depends on the entry's RSP modulo 32, so it is no fixed offset of the entry's frame:
the cut after the prologue (`frameC`, directive 10) has it as a region of its own (region 1), new at
the edge, its base ghost 40 the value the walk computed (`alignedBase`), with RSP pointing at it
(`Cfg.tsub` reads a pointer to the base of a region new at the edge as its base ghost's value).

- `entryC`: the entry (`Cut2.entry`): the six pushed words and the return address (region 0);
- `frameC`: after the prologue: region 0 with the pushed registers, region 1 the aligned frame,
  32-aligned (`alignFact`);
- `Out`: the outer memory, the callees' stack below the aligned frame (`hashManyStack`);
- `prologue_spec`: from the entry, with the stack `HashManyPre` asks for, the machine reaches
  `frameC` (`At2.entry2`, the walk `wEntry`, `At2.next`).
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

/-- The entry: the 48 bytes of the six pushes below the return address (region 0). -/
def entryC : Cut2 := Cut2.entry 48 [] [] []

/-- After the prologue (directive 10): RSP the aligned frame's base (region 1, ghost 40), RBP the
pushed RBP's slot, the pushed registers and the return address in region 0. -/
def frameC : Cut2 where
  i := 10
  rs := [(17, 56), (40, 3136)]
  regs := allRegs.map fun r => (r, if r == .rsp then .ptr 1 0 else if r == .rbp then .ptr 0 40
    else .var r.idx)
  words := [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 7⟩, ⟨0, 32, 8, .var 15⟩, ⟨0, 24, 8, .var 14⟩,
    ⟨0, 16, 8, .var 13⟩, ⟨0, 8, 8, .var 12⟩, ⟨0, 0, 8, .var 1⟩]
  bounds := [alignFact 1 32]
  dirty := [(0, 0, 48)]

/-- The aligned frame's base: 48 bytes below the entry's RSP, aligned down to 32, less 3136. -/
def alignedBase (m0 : MachineData) : BitVec 64 :=
  ((rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 3136

/-- The outer memory: the callees' stack, the lowest `8 + max keccakFStack S` bytes of
`hashManyStack S` below the entry's RSP. -/
def Out (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (stackOf m0 (hashManyStack S)) (8 + max keccakFStack S) a

/-- No heap part of the frame. -/
def noH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ => False

/-- After the prologue: ghost 40 is the aligned frame's base. -/
def Pf (m0 : MachineData) : (Nat → BitVec 64) → MachineData → Prop := fun g _ => g 40 = alignedBase m0

-- The walk from the entry to the cut after the prologue.
sym_walk wEntry := run code (jumpTable code) [10] entryC.i entryC.S

/-- The edge's ghosts: the aligned frame's base, as the walk computed it. -/
def σf : List (Nat × Sym) :=
  [(40, .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 3136))]

theorem hashManyStack_eq (S : Nat) :
    hashManyStack S = 48 + 32 + 3136 + 8 + max keccakFStack S := rfl

theorem and31 (x : BitVec 64) : (x &&& BitVec.ofNat 64 31).toNat = x.toNat % 32 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- Aligning down to 32: at most 31 less, a multiple of 32. -/
theorem mask_bounds (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 18446744073709551584).toNat ≤ x.toNat ∧
    x.toNat ≤ (x &&& BitVec.ofNat 64 18446744073709551584).toNat + 31 ∧
    (x &&& BitVec.ofNat 64 18446744073709551584).toNat % 32 = 0 := by
  have hsplit : x = (x &&& BitVec.ofNat 64 18446744073709551584) ||| (x &&& BitVec.ofNat 64 31) := by
    rw [← BitVec.and_or_distrib_left,
      show BitVec.ofNat 64 18446744073709551584 ||| BitVec.ofNat 64 31 = BitVec.allOnes 64 by decide,
      BitVec.and_allOnes]
  have hz : (x &&& BitVec.ofNat 64 18446744073709551584) &&& BitVec.ofNat 64 31 = 0#64 := by
    rw [BitVec.and_assoc,
      show BitVec.ofNat 64 18446744073709551584 &&& BitVec.ofNat 64 31 = 0#64 by decide,
      BitVec.and_zero]
  have h1 := and31 (x &&& BitVec.ofNat 64 18446744073709551584)
  rw [hz] at h1
  refine ⟨?_, ?_, by simpa using h1.symm⟩
  · rw [BitVec.toNat_and]; exact Nat.and_le_left
  · have := congrArg BitVec.toNat hsplit
    rw [BitVec.toNat_or] at this
    have h2 : (x &&& BitVec.ofNat 64 18446744073709551584).toNat |||
        (x &&& BitVec.ofNat 64 31).toNat ≤ _ := Nat.or_le_add
    have h3 := and31 x
    omega

/-- **Where the aligned frame is**: above the callees' stack, below the pushes, 32-aligned. -/
theorem aligned_bounds {m0 : MachineData} {n M : Nat} (hn : n = 48 + 32 + 3136 + 8 + M)
    (hR : n ≤ (rspOf m0).toNat) :
    (rspOf m0 - BitVec.ofNat 64 n).toNat + 9 + M ≤ (alignedBase m0).toNat ∧
      (alignedBase m0).toNat + 3136 ≤ (rspOf m0).toNat - 48 ∧ (alignedBase m0).toNat % 32 = 0 := by
  unfold alignedBase
  obtain ⟨h1, h2, h3⟩ := mask_bounds (rspOf m0 - BitVec.ofNat 64 48)
  generalize (rspOf m0 - BitVec.ofNat 64 48) &&& BitVec.ofNat 64 18446744073709551584 = z at *
  have : (rspOf m0 - BitVec.ofNat 64 48).toNat = (rspOf m0).toNat - 48 := by bv_omega
  refine ⟨by bv_omega, by bv_omega, ?_⟩
  have : (z - BitVec.ofNat 64 3136).toNat = z.toNat - 3136 := by bv_omega
  omega

theorem entryC_regions {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {sz : Nat}
    (h : (entryC.regions g)[r]? = some (b, sz)) : r = 0 ∧ b = g 17 ∧ sz = 56 := by
  rw [Cut.regions_get] at h
  rcases r with _ | r
  · simp only [entryC, Cut2.entry, Cut.entry] at h
    simp at h
    exact ⟨rfl, h.1.symm, h.2.symm⟩
  · simp [entryC, Cut2.entry, Cut.entry] at h

theorem frameC_regions {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {sz : Nat}
    (h : (frameC.regions g)[r]? = some (b, sz)) :
    (r = 0 ∧ b = g 17 ∧ sz = 56) ∨ (r = 1 ∧ b = g 40 ∧ sz = 3136) := by
  rw [Cut.regions_get] at h
  rcases r with _ | _ | r
  · simp [frameC] at h
    exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  · simp [frameC] at h
    exact .inr ⟨rfl, h.1.symm, h.2.symm⟩
  · simp [frameC] at h

section
variable [Host] {k : Nat} {S : Nat} {m0 : MachineData}

/-- **The prologue**: from the entry, with the stack `HashManyPre` asks for, the machine reaches the
cut after the prologue, the aligned frame's base its ghost 40. -/
theorem prologue_spec (hp : Placed code k) (hst : StackOk m0 (hashManyStack S)) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out S m0) noH frameC (Pf m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hnR, hR8, hmap⟩ := hst
  have hn := hashManyStack_eq S
  have hK : 280 ≤ max keccakFStack S := Nat.le_max_left _ _
  have hg17 : entryG m0 48 [] 17 = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [entryG_low (by decide)]
    rfl
  have hR48 : (rspOf m0 - BitVec.ofNat 64 48).toNat = (rspOf m0).toNat - 48 := by bv_omega
  have hRn : (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat =
      (rspOf m0).toNat - hashManyStack S := by bv_omega
  have hwf : (entryC.envAt k (entryG m0 48 []) m0).WF := by
    refine ⟨fun r b sz h => ?_, fun r b sz h i hi => ?_, fun r r' b b' sz sz' hne h h' => ?_⟩
    · obtain ⟨-, rfl, rfl⟩ := entryC_regions h
      rw [hg17]
      omega
    · obtain ⟨-, rfl, rfl⟩ := entryC_regions h
      rw [hg17]
      have := hmap (hashManyStack S - 48 + i) (by omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 (hashManyStack S) +
        BitVec.ofNat 64 (hashManyStack S - 48 + i) = rspOf m0 - BitVec.ofNat 64 48 +
        BitVec.ofNat 64 i by bv_omega] at this
    · obtain ⟨rfl, -, -⟩ := entryC_regions h
      obtain ⟨rfl, -, -⟩ := entryC_regions h'
      exact absurd rfl hne
  have hA := At2.entry2 (k := k) (Out := Out S m0) (H := noH) (P := fun _ _ => True) (rest := [])
    (labs := []) (lw := []) (ret := 0) hwf.toWFRo (fun w hw => by cases hw) (fun r b sz h i hi hout => by
      obtain ⟨-, rfl, rfl⟩ := entryC_regions h
      rw [hg17] at hout
      unfold Out InRange stackOf at hout
      bv_omega) trivial
  refine At2.walk hp hA (cuts := [10]) (jt := jumpTable code) wEntry ⟨trivial, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st' ⟨hm, hc, hpc⟩
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hval : gOf σf (entryC.envAt k (entryG m0 48 []) m0) 40 = alignedBase m0 := by
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (entryG m0 48 [] 17 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 3136) = _
    rw [hg17]
    simp [BinOp.apply, ext, low, alignedBase]
  have h17 : gOf σf (entryC.envAt k (entryG m0 48 []) m0) 17 = rspOf m0 - BitVec.ofNat 64 48 := hg17
  obtain ⟨hb1, hb2, hb3⟩ := aligned_bounds (m0 := m0) hn hnR
  refine .done _ ⟨_, hA.next (B := frameC) hm hpc (σ := σf) (p := 1) (lim := [(0, 0, 48)])
    (by decide +kernel) ?_ (fun q hq => by cases hq) ?_ ?_ hval⟩
  · intro r hr b sz h
    rcases frameC_regions h with ⟨rfl, -, -⟩ | ⟨rfl, hb, rfl⟩
    · omega
    have hbv : b = alignedBase m0 := hb.trans hval
    subst hbv
    refine ⟨fun i hi => ?_, by unfold NoWrap; omega, fun r2 b2 n2 hne h2 _ => ?_,
      fun _ i hi hout => ?_, fun hb => by simp [frameC] at hb⟩
    · have := hmap ((alignedBase m0).toNat - (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat + i)
        (by omega)
      refine hk _ ?_
      rwa [show rspOf m0 - BitVec.ofNat 64 (hashManyStack S) +
        BitVec.ofNat 64 ((alignedBase m0).toNat -
          (rspOf m0 - BitVec.ofNat 64 (hashManyStack S)).toNat + i) =
        alignedBase m0 + BitVec.ofNat 64 i by bv_omega] at this
    · rcases frameC_regions h2 with ⟨rfl, hb2, rfl⟩ | ⟨rfl, -, -⟩
      · have hb2v : b2 = rspOf m0 - BitVec.ofNat 64 48 := hb2.trans h17
        subst hb2v
        unfold Apart
        omega
      · exact absurd rfl hne
    · unfold Out InRange stackOf at hout
      bv_omega
  · intro q hq
    simp only [frameC, List.mem_singleton] at hq
    subst hq
    show ((BinOp.apply .and .W64 ((frameC.envAt k (gOf σf (entryC.envAt k (entryG m0 48 []) m0))
      st'.data).base 1 + BitVec.ofInt 64 0) (BitVec.ofNat 64 31))).toNat < 1
    rw [Env.base_eq (env := frameC.envAt k (gOf σf (entryC.envAt k (entryG m0 48 []) m0)) st'.data)
      (b := gOf σf (entryC.envAt k (entryG m0 48 []) m0) 40) (n := 3136) rfl, hval]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, and31]
    omega
  · rintro a (⟨q, hq, b, sz, hb, h1, h2⟩ | h)
    · simp only [Cut2.entry, Cut.entry, List.nil_append, List.mem_singleton] at hq
      subst hq
      obtain ⟨-, rfl, rfl⟩ := entryC_regions hb
      exact .inl ⟨(0, 0, 48), by simp [frameC], _, 56, rfl, h1, h2⟩
    · exact h.elim

end

end

end ProverAsm.Keccak.X64.HashMany
