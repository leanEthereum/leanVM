module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Cuts
public import ProverAsm.Runtime.Hole
public import ProverAsm.Bus.X64.LayoutOf.DropForms.Keys
public import ProverAsm.Bus.X64.LayoutTables.Frame
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# `drop_glue::<[Form]>`: memory

The function's frame is 80 bytes (`Frame` with `F = 80`), its callee-only regions the trees' blocks
(`treeBlocks`): its outer memory `Out 80 (treeBlocks ns)` the runtime's memory at the entry, the
stack below the frame and the trees' blocks, which `free` takes back. `free`'s GOT slot and the
slice are the function's to read (`Mine`).

Along the function the trees' blocks are the live ones `L` and the freed ones `F`, together the
trees' (`Mem`): the runtime at some `σ` owns what it owned at the entry, what was not data memory
then and the freed blocks (`RtF`); its live blocks are `L` and the others it had at the entry
(`σr`); the live blocks are as at the entry (`Keep`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Bus.X64.LayoutOf.DyingNext (apart_symm inRange_off inRange_nat nodup_of_apart)
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- The trees' blocks. -/
abbrev treeBlocks (ns : List (Option Node)) : List (BitVec 64 × Nat) := ns.flatMap formBlocks

/-- What the function's calls may release: the runtime's memory at the entry (`free` may unmap it) and
the trees' blocks, which it frees (`At2`'s last argument). -/
abbrev dRel (σ0 : RtState) (ns : List (Option Node)) : Option (BitVec 64 → Prop) :=
  rtRel fun p => σ0.own p ∨ InRegions (treeBlocks ns) p

/-- A cut's first regions are `rs0`, its label region `free`'s GOT slot, and its dirty ranges are on
the frame or born regions. -/
def Std0 (c : Cut2) : Bool :=
  c.rs.take 2 == rs0 && c.labels == [(gotLabel "free", 1)] && DirtyOk 80 c

/-! ## Memory along the function -/

/-- **The runtime at `σ` in `d`**, the blocks `F` freed: its state, and its memory what it owned at
the entry, what was not data memory then, or a freed block; the threads those of the entry. -/
def RtF [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (F : List (BitVec 64 × Nat))
    (σ : RtState) (d : MachineData) : Prop :=
  RtAt rt σ d.dmem ∧ (∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions F a) ∧ SameThreads σ0 σ

/-- **The memory at a cut**: the trees' blocks the live `L` and the freed `F`; the runtime at some
`σ` after `F`, its live blocks `L` and the others of the entry's; the direction flag clear; the
live blocks as at the entry; the hole as at the entry (`HoleKept`). -/
def Mem [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (ns : List (Option Node))
    (L F : List (BitVec 64 × Nat)) (d : MachineData) : Prop :=
  d.df = false ∧ (L ++ F).Perm (treeBlocks ns) ∧
    (∃ σ σr, RtF rt σ0 m0 F σ d ∧ σ0.live.Perm (treeBlocks ns ++ σr) ∧ σ.live.Perm (L ++ σr)) ∧
    DyingNext.Keep m0 L [] d ∧ HoleKept m0 d

/-! ## The entry state -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs} {ns : List (Option Node)}
  {m0 : MachineData}

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : DropFormsPre rt S σ0 fs ns m0) :
    RtPre rt S σ0 m0 ∧ m0.df = false ∧ (reg m0 .rsi).toNat = fs.length ∧ ns.length = fs.length ∧
      (∀ i (h : i < fs.length) (h' : i < ns.length),
        FormAt m0.dmem (off (reg m0 .rdi) (24 * i)) fs[i] ns[i]) ∧
      BlocksLive σ0 m0.dmem (treeBlocks ns) ∧ NotOwned σ0 [(reg m0 .rdi, 24 * fs.length)] ∧
      Statement.TranscriptTier.Disjoint
        ([(reg m0 .rdi, 24 * fs.length)] ++ stackRegion m0 S :: treeBlocks ns) := hpre

theorem pre_rt (hpre : DropFormsPre rt S σ0 fs ns m0) : RtPre rt S σ0 m0 := hpre.1

/-- The slice and the trees' blocks: each not wrapping, the slice apart from the stack and each
block, each block apart from the stack, the blocks pairwise apart. -/
theorem pre_apart (hpre : DropFormsPre rt S σ0 fs ns m0) :
    NoWrap (reg m0 .rdi) (24 * fs.length) ∧
      Apart (reg m0 .rdi) (24 * fs.length) (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ b ∈ treeBlocks ns, Apart (reg m0 .rdi) (24 * fs.length) b.1 b.2) ∧
      (∀ b ∈ treeBlocks ns, Apart b.1 b.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) ∧
      (treeBlocks ns).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
  obtain ⟨-, -, -, -, -, -, -, ⟨hnw, hpw⟩⟩ := pre_parts hpre
  simp only [List.singleton_append, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw
  exact ⟨hnw _ List.mem_cons_self, hpw.1.1, hpw.1.2, fun b hb => apart_symm (hpw.2.1 b hb), hpw.2.2⟩

/-- **The frame's context**: the trees' blocks are data memory, none the runtime's, off the stack. -/
theorem ctx (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) : Ctx rt 80 S (treeBlocks ns) σ0 m0 := by
  obtain ⟨hrt, -, -, -, -, hbl, -⟩ := pre_parts hpre
  obtain ⟨-, -, -, hbs, -⟩ := pre_apart hpre
  refine ⟨hrt, hS, fun a ha => ?_⟩
  obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases ha
  obtain ⟨hlive, hmap, hnw⟩ := hbl b hb
  exact ⟨hmap i hi, hrt.2.2.1.1 b hlive i hi, not_scratchRet_of_apart hnw (hbs b hb) hrt.1.1 hrt.1.2.1 hi⟩

/-- **`free`'s GOT slot is the function's to read.** -/
theorem got_mine (hpre : DropFormsPre rt S σ0 fs ns m0) {i : Nat} (hi : i < 8) :
    Mine (treeBlocks ns) σ0 S m0 (gotAddr "free" + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, -, -, -, -, hbl, -⟩ := pre_parts hpre
  have hm : ("free" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
  refine ⟨by rw [GotSlots.byte hrt.2.2.2.2.1 hm hi]; rfl, (hrt.2.2.2.2.1.1 _ hm).2.2 i hi,
    hrt.2.2.2.2.2 _ hm i hi, fun ⟨b, hb, hin⟩ => ?_⟩
  exact hrt.2.2.2.2.1.2.1 b (hbl b hb).1 _ hm i hi hin

/-- **A byte of the slice** that is data memory at the entry is the function's to read. -/
theorem slice_mine (hpre : DropFormsPre rt S σ0 fs ns m0) {j : Nat} (hj : j < 24 * fs.length)
    (hmap : (m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 j)).isSome) :
    Mine (treeBlocks ns) σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 j) := by
  obtain ⟨hrt, -, -, -, -, -, hno, -⟩ := pre_parts hpre
  obtain ⟨hnw, hst, hblk, -, -⟩ := pre_apart hpre
  have hin : InRange (reg m0 .rdi) (24 * fs.length) (reg m0 .rdi + BitVec.ofNat 64 j) := by
    unfold NoWrap at hnw
    exact inRange_off hj (by omega)
  refine ⟨hmap, hno _ ⟨_, List.mem_singleton_self _, hin⟩,
    not_scratchRet_of_apart hnw hst hrt.1.1 hrt.1.2.1 hj, fun ⟨b, hb, hinb⟩ => ?_⟩
  have hap := hblk b hb
  obtain ⟨-, -, hnwb⟩ := (pre_parts hpre).2.2.2.2.2.1 b hb
  have h1 := inRange_nat hnw hin
  have h2 := inRange_nat hnwb hinb
  unfold Apart at hap
  omega

end

/-! ## The regions every cut has -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem rs_get (hc : Std0 c = true) {i : Nat} (hi : i < 2) : c.rs[i]? = rs0[i]? := by
  simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1.1, List.getElem?_take, if_pos hi]

theorem region_get (hc : Std0 c = true) {d : MachineData} {i : Nat} (hi : i < 2) :
    (c.envAt k g d).regions[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  show (c.regions g)[i]? = _
  rw [Cut.regions_get, rs_get hc hi]

omit [Host] in
theorem std0_dirty (hc : Std0 c = true) : DirtyOk 80 c = true := by
  simp only [Std0, Bool.and_eq_true] at hc
  exact hc.2

/-- **The bases of the regions every cut has**: the frame, `free`'s GOT slot. -/
theorem base0 (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) c P g st (dRel σ0 ns))
    (hc : Std0 c = true) : g 17 = rspOf m0 - BitVec.ofNat 64 80 ∧ g 18 = gotAddr "free" := by
  have hl : c.labels = [(gotLabel "free", 1)] := by
    simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.2
  have h1 := hA.m.labels (gotLabel "free") 1 (by
    show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; rfl)
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 1) (by decide))] at h1
  exact ⟨base17 hA, h1⟩

/-- **A `Std0` cut is standard**: the frame, `free`'s GOT slot (`N = 2`). -/
theorem std_cut (hpre : DropFormsPre rt S σ0 fs ns m0)
    (hA : At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) c P g st (dRel σ0 ns)) (hc : Std0 c = true) :
    StdCut 80 2 [] (treeBlocks ns) σ0 S m0 c g := by
  obtain ⟨h17, h18⟩ := base0 hA hc
  obtain ⟨hrt, -⟩ := pre_parts hpre
  have hreg : ∀ i, i < 2 → (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) :=
    fun i hi => region_get (k := k) (d := st.data) hc hi
  refine ⟨by rw [hreg 0 (by decide), ← h17]; rfl, fun i b sz hi0 hi hb => ?_, (fun i hi => by cases hi),
    (fun i hi => by cases hi)⟩
  match i, hi0, hi with
  | 1, _, _ =>
    rw [hreg 1 (by decide)] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [h18]
    exact ⟨by decide, (hrt.2.2.2.2.1.1 _ (by simp [runtimeSyms])).2.1, fun j hj => got_mine hpre hj⟩

end

/-! ## The memory at the entry -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs} {ns : List (Option Node)}
  {m0 : MachineData}

/-- The trees' blocks are among the live ones at the entry, each once: the others `σr`. -/
theorem live_split (hpre : DropFormsPre rt S σ0 fs ns m0) :
    ∃ σr, σ0.live.Perm (treeBlocks ns ++ σr) := by
  obtain ⟨-, -, -, -, -, hbl, -⟩ := pre_parts hpre
  obtain ⟨-, -, -, -, hpw⟩ := pre_apart hpre
  have hpos : ∀ b ∈ treeBlocks ns, 0 < b.2 := fun b hb => by
    obtain ⟨t, -, ht⟩ := List.mem_flatMap.mp hb
    exact formBlocks_pos t b ht
  have hnd := nodup_of_apart hpw hpos
  have hsub : (treeBlocks ns).Subperm σ0.live := List.subperm_ext_iff.mpr fun b hb => by
    rw [List.count_eq_one_of_mem hnd hb]
    exact List.count_pos_iff.mpr (hbl b hb).1
  obtain ⟨l, hl, hs⟩ := hsub
  obtain ⟨σr, hp⟩ := hs.exists_perm_append
  exact ⟨σr, hp.trans (hl.append_right σr)⟩

/-- **The memory at the entry**: every tree block live, none freed. -/
theorem mem_entry (hpre : DropFormsPre rt S σ0 fs ns m0) : Mem rt σ0 m0 ns (treeBlocks ns) [] m0 := by
  obtain ⟨hrt, hdf, -⟩ := pre_parts hpre
  obtain ⟨σr, hσr⟩ := live_split hpre
  refine ⟨hdf, by simp, ⟨σ0, σr, ⟨⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩, fun a h => .inl h, rfl, rfl⟩, hσr, hσr⟩,
    fun _ _ _ _ _ => rfl, HoleKept.refl m0⟩

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
