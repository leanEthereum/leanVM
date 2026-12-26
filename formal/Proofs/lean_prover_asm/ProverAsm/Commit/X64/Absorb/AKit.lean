module

public import ProverAsm.Commit.X64.Finish.Kit
public import ProverAsm.Commit.X64.Absorb.Cuts
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# A dirty range in the builder: `DirtyB`, `mineB_kept`

From the claim on, `absorb`'s cuts have a second dirty range: bytes `288` to `312` of the builder (region 1,
at RDI), its `OnceLock`, which `OnceLock::initialize` writes the first time (`dirtyO`). The finish kit's
`DirtyF` and `mineF_kept` take dirty ranges in the frame only; `DirtyB` also allows ranges inside the
builder's `[lo, hi)`, and `mineB_kept` keeps a byte the function only reads outside them.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Commit.X64.Finish


set_option Elab.async false

@[expose] public section

/-- A cut's dirty ranges lie in its frame, region 0 of `fsz + 8` bytes, or in bytes `[lo, hi)` of region 1,
`n` bytes at RDI (ghost 5). -/
def DirtyB (fsz n lo hi : Nat) (c : Cut2) : Bool :=
  c.rs[0]? == some (17, fsz + 8) && c.rs[1]? == some (5, n) && c.dirty.all fun q =>
    (q.1 == 0 && decide (q.2.2 ≤ fsz + 8)) || (q.1 == 1 && decide (lo ≤ q.2.1) && decide (q.2.2 ≤ hi))

section
variable [Host] {k : Nat} {rt : Runtime} {S fsz : Nat} {σ0 : RtState} {m0 : MachineData}
  {X : BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A dirty byte** is a frame byte or a byte of the builder's `[lo, hi)`. -/
theorem dirtyB_cases (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) (hA : AtF k m0 fsz σ0 S X c P g st (rtRel σ0.own))
    {n lo hi : Nat} (hc : DirtyB fsz n lo hi c = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) c.dirty a) :
    ((rspOf m0).toNat - fsz ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8) ∨
      ((reg m0 .rdi).toNat + lo ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + hi) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  simp only [DirtyB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hc
  obtain ⟨⟨hrs0, hrs1⟩, hd⟩ := hc
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  rcases hd q hq with ⟨h0, hsz⟩ | ⟨⟨h0, hlo⟩, hhi⟩
  · rw [h0, Cut.regions_get, hrs0] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
    exact .inl ⟨by omega, by omega⟩
  · rw [h0, Cut.regions_get, hrs1] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi] at h1 h2
    exact .inr ⟨Nat.le_trans (Nat.add_le_add_left hlo _) h1, Nat.lt_of_lt_of_le h2 (Nat.add_le_add_left hhi _)⟩

/-- **A byte the function only reads, outside the builder's `[lo, hi)`, is as at the entry.** -/
theorem mineB_kept (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) (hA : AtF k m0 fsz σ0 S X c P g st (rtRel σ0.own))
    {n lo hi : Nat} (hc : DirtyB fsz n lo hi c = true) {a : BitVec 64} (ha : MineF σ0 S m0 X a)
    (hout : ¬((reg m0 .rdi).toNat + lo ≤ a.toNat ∧ a.toNat < (reg m0 .rdi).toNat + hi)) :
    st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · rcases dirtyB_cases hrt hS hA hc h with ⟨h1, h2⟩ | hb
    · exact ha.2.2.1 (frame_stack hrt hS h1 h2)
    · exact hout hb
  · exact h
  · exact ha.not_out hrt h
  · exact ha.not_unm h

omit [Host] in
/-- A builder byte at offset `i`, below `n` bytes that do not wrap, is outside `[lo, hi)` when `i` is. -/
theorem builder_out {n lo hi i : Nat} (hnw : (reg m0 .rdi).toNat + n ≤ 2 ^ 64) (hi' : i < n)
    (h : i < lo ∨ hi ≤ i) :
    ¬((reg m0 .rdi).toNat + lo ≤ (reg m0 .rdi + BitVec.ofNat 64 i).toNat ∧
      (reg m0 .rdi + BitVec.ofNat 64 i).toNat < (reg m0 .rdi).toNat + hi) := by
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- A load of a `usize` of the builder outside `[lo, hi)`, bytes the function only reads. -/
theorem load_mineB (hrt : RtPre rt S σ0 m0) (hS : fsz ≤ S) (hA : AtF k m0 fsz σ0 S X c P g st (rtRel σ0.own))
    {nb lo hi : Nat} (hc : DirtyB fsz nb lo hi c = true) {r : Nat} {sz o v : Nat}
    (hb : (c.envAt k g st.data).regions[r]? = some (reg m0 .rdi, sz))
    (hnw : (reg m0 .rdi).toNat + nb ≤ 2 ^ 64) (ho : o + 8 ≤ nb) (hout : o + 8 ≤ lo ∨ hi ≤ o)
    (hu : UsizeAt m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) v)
    (hm : ∀ i < 8, MineF σ0 S m0 X (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) :
    (c.envAt k g st.data).load r o 8 = BitVec.ofNat 64 v :=
  ProverAsm.Bus.X64.Coarsen.load_usize hb
    (ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => mineB_kept hrt hS hA hc (hm i hi) (by
      rw [addr_add]; exact builder_out hnw (by omega) (by omega)))

end

/-- The cuts from the claim on keep the frame and the builder's `OnceLock` dirty. -/
theorem dirtyB_cuts : [cO, c13, cX, cS, cU, c28, cH, cL, cI, cK, cM, cC].all (DirtyB fsz 328 288 312) = true := by
  decide

/-- The cuts before the claim keep the frame dirty. -/
theorem dirtyB_pre : [c4, c8].all (DirtyB fsz 328 288 312) = true := by decide

end

end ProverAsm.Commit.X64.Absorb
