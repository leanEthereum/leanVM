module

public import ProverAsm.Bus.X64.LayoutTables.Limb.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Limb.Off
public import ProverAsm.Bus.X64.LayoutTables.ContractBuild

/-!
# `limb`: the precondition and the regions every cut has

`KeccakLimbPre` unpacked: the closure's words, the captures and `high` (`capRegs`, `CapsOk`), the frame's context
(`ctx`, `F = 640`); the label regions and the captures the function's to read (`lab_ok`, `cap_ok`); the regions every
cut has (`Std`, `std_cut`), their bases the ghosts `GC` names.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs

set_option Elab.async false

@[expose] public section

/-- The captures' addresses. -/
structure Caps where
  pc : BitVec 64
  pv : BitVec 64
  pi : BitVec 64
  pf : BitVec 64

section
variable [Kraken.Labels]

/-- The closure's 32 bytes past its first word, the captures and `high`, as `KeccakLimbPre` lists them. -/
def capRegs (m0 : MachineData) (cp : Caps) : List (BitVec 64 × Nat) :=
  [(off (reg m0 .rsi) 8, 32), (cp.pc, 8), (cp.pv, 8), (cp.pi, 8), (cp.pf, 8), (off (rspOf m0) 8, 1)]

/-- The label regions, as addresses and sizes. -/
def labRegs : List (BitVec 64 × Nat) := labs.map fun q => ((Kraken.Labels.label! q.1).toBitVec, q.2)

/-- The captures as `KeccakLimbPre` has them. -/
def CapsOk (S : Nat) (σ0 : RtState) (cell val inOdd fill : Nat) (high : Bool) (m0 : MachineData) (cp : Caps) :
    Prop :=
  let c := reg m0 .rsi
  UsizeAt m0.dmem (off c 8) cp.pc.toNat ∧ UsizeAt m0.dmem (off c 16) cp.pv.toNat ∧
    UsizeAt m0.dmem (off c 24) cp.pi.toNat ∧ UsizeAt m0.dmem (off c 32) cp.pf.toNat ∧
    UsizeAt m0.dmem cp.pc cell ∧ UsizeAt m0.dmem cp.pv val ∧ UsizeAt m0.dmem cp.pi inOdd ∧
    UsizeAt m0.dmem cp.pf fill ∧ WordAt m0.dmem (off (rspOf m0) 8) 1 high.toNat ∧
    ∀ q ∈ capRegs m0 cp, OffStack m0 S q.1 q.2 ∧ Apart q.1 q.2 (reg m0 .rdi) 24 ∧ ∀ i < q.2, ¬σ0.own (off q.1 i)

/-- The captures' bases at a cut: the closure's 8 (ghost 37), the captures (32 to 35), `high` (36). -/
def GC (m0 : MachineData) (cp : Caps) (g : Nat → BitVec 64) : Prop :=
  g 37 = off (reg m0 .rsi) 8 ∧ g 32 = cp.pc ∧ g 33 = cp.pv ∧ g 34 = cp.pi ∧ g 35 = cp.pf ∧
    g 36 = off (rspOf m0) 8

/-- A range the function only reads: data memory at the entry, off the stack, none of it the runtime's. -/
def LabOk (σ0 : RtState) (S : Nat) (m0 : MachineData) (r : BitVec 64 × Nat) : Prop :=
  Mapped m0.dmem r.1 r.2 ∧ OffStack m0 S r.1 r.2 ∧ ∀ i < r.2, ¬σ0.own (off r.1 i)

end

/-- A cut whose first regions are `rs0` and whose label regions are `labsAt`. -/
def Std (c : Cut2) : Bool := c.rs.take 21 == rs0 && c.labels == labsAt

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {cell val inOdd fill : Nat}
  {e o : Option Nat} {high : Bool} {m0 : MachineData}

/-- **The captures** of `KeccakLimbPre`. -/
theorem pre_caps (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) :
    ∃ cp, CapsOk S σ0 cell val inOdd fill high m0 cp := by
  obtain ⟨-, -, ⟨pc, pv, pi, pf, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -, -, -, -, hh, -⟩ := h
  exact ⟨⟨pc, pv, pi, pf⟩, h1, h2, h3, h4, h5, h6, h7, h8, hh, h9⟩

theorem pre_rt (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) : RtPre rt S σ0 m0 := h.1.1

/-- **The frame's context.** -/
theorem ctx (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hS : 640 ≤ S) : Ctx 640 S [] σ0 m0 :=
  Ctx.of_pre (pre_rt h) hS fun _ ha => absurd ha not_inRegions_nil

omit [Host] in
/-- A `usize`'s bytes are data memory. -/
theorem usizeM {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : Mapped d a 8 :=
  fun i hi => by rw [bytes_of_usizeAt h i hi]; rfl

omit [Host] in
/-- The bytes of the closure's 32 bytes past its first word: its four words'. -/
theorem clos_mapped {d : DataMem} {c : BitVec 64} {a b x y : Nat} (h1 : UsizeAt d (off c 8) a)
    (h2 : UsizeAt d (off c 16) b) (h3 : UsizeAt d (off c 24) x) (h4 : UsizeAt d (off c 32) y) :
    Mapped d (off c 8) 32 := fun i hi => by
  have hw : ∀ (j : Nat) {v : Nat}, UsizeAt d (off c (8 + 8 * j)) v → ∀ t < 8,
      (d.get? (off c 8 + BitVec.ofNat 64 (8 * j + t))).isSome := fun j v hv t ht => by
    have := usizeM hv t ht
    have e : off c (8 + 8 * j) + BitVec.ofNat 64 t = off c 8 + BitVec.ofNat 64 (8 * j + t) := by
      rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 8 + 8 * j + t = 8 + (8 * j + t) by omega]
    rwa [e] at this
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i) with hi' | hi' | hi' | hi'
  · simpa using hw 0 h1 i hi'
  · simpa [show 8 * 1 + (i - 8) = i by omega] using hw 1 h2 (i - 8) (by omega)
  · simpa [show 8 * 2 + (i - 16) = i by omega] using hw 2 h3 (i - 16) (by omega)
  · simpa [show 8 * 3 + (i - 24) = i by omega] using hw 3 h4 (i - 24) (by omega)

omit [Host] in
/-- **The captures are the function's to read.** -/
theorem cap_ok {cp : Caps} (hc : CapsOk S σ0 cell val inOdd fill high m0 cp) :
    ∀ r ∈ capRegs m0 cp, LabOk σ0 S m0 r := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hh, hq⟩ := hc
  intro r hr
  refine ⟨?_, (hq r hr).1, (hq r hr).2.2⟩
  simp only [capRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact clos_mapped h1 h2 h3 h4
  · exact usizeM h5
  · exact usizeM h6
  · exact usizeM h7
  · exact usizeM h8
  · exact hh.1

omit [Host] in
theorem lcpi_mem : ∀ q ∈ lcpi, (q.1, wordsLE q.2) ∈ flushesRodata := by decide

/-- **The label regions are the function's to read.** -/
theorem lab_ok (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) :
    ∀ r ∈ labRegs, LabOk σ0 S m0 r := by
  have hgs := (pre_rt h).2.2.2.2.1
  have hgo := (pre_rt h).2.2.2.2.2
  have hS0 := (pre_rt h).1.1
  have hS1 := (pre_rt h).1.2.1
  have hcon := h.2.2.2.2.2.2.2.2.2.2.1
  have hgot : ∀ l ∈ runtimeSyms, LabOk σ0 S m0 (gotAddr l, 8) := fun l hl => by
    obtain ⟨hw, hnw, hown⟩ := hgs.1 l hl
    refine ⟨fun i hi => by rw [GotSlots.byte hgs hl hi]; rfl, ⟨hnw, ?_⟩, fun i hi ho => hown i hi ho⟩
    exact apart_of_pt (n := 8) (by decide) (by omega) fun i hi j hj he => hgo _ hl i hi (by
      rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)
  intro r hr
  simp only [labRegs, labs, gotLabs, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.map_map] at hr
  rcases hr with rfl | rfl | hr
  · exact hgot "malloc" (by simp [runtimeSyms])
  · obtain ⟨hes, hoff, -, hown⟩ := hcon.1 (oneLabel, eNew 1 0 0) (by simp)
    exact ⟨esAt_mapped hes, hoff, hown⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hT, -, hown⟩ := hcon.2 flushesRodata (by simp)
    have hm := lcpi_mem q hq
    obtain ⟨⟨hb, -⟩, hmap, hnw, hap⟩ := hT _ hm
    have hlen : (wordsLE q.2).length = 32 := by
      simp only [lcpi, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hlen] at hmap hnw hap
    exact ⟨hmap, ⟨hnw, hap⟩, fun i hi => by have := hown _ hm i (by rw [hlen]; exact hi); exact this⟩

/-- A byte of a range the function only reads is the function's to read. -/
theorem labOk_mine (hC : Ctx 640 S [] σ0 m0) {r : BitVec 64 × Nat} (hr : LabOk σ0 S m0 r) {i : Nat}
    (hi : i < r.2) : Mine [] σ0 S m0 (r.1 + BitVec.ofNat 64 i) :=
  mine_of_region hC hr.1 hr.2.1 hr.2.2 (fun _ _ => not_inRegions_nil) hi

/-! ## The regions of a cut -/

/-- At a cut of `limb`. -/
abbrev AtL (k S : Nat) (σ0 : RtState) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 640 (Out 640 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)

omit [Host] in
set_option linter.deprecated false in
theorem rs_get {c : Cut2} (hc : Std c = true) {i : Nat} (hi : i < 21) : c.rs[i]? = rs0[i]? := by
  simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, List.getElem?_take, if_pos hi]

omit [Host] in
theorem region_get {c : Cut2} (hc : Std c = true) {g : Nat → BitVec 64} {i : Nat} (hi : i < 21) :
    (c.regions g)[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  rw [Cut.regions_get, rs_get hc hi]

omit [Host] in
theorem rs0_lab : ∀ j < 14, ∃ hj : j < labs.length, rs0[7 + j]? = some (18 + j, labs[j].2) ∧
    labsAt.lookup labs[j].1 = some (7 + j) := by
  decide +kernel

omit [Host] in
theorem labs_len : labs.length = 14 := rfl

/-- **The bases of the label regions** at a cut: their labels' addresses. -/
theorem base_lab {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL k S σ0 m0 c P g st) (hc : Std c = true) {j : Nat} (hj : j < 14) :
    g (18 + j) = (Kraken.Labels.label! (labs[j]'(by rw [labs_len]; exact hj)).1).toBitVec := by
  have hl : c.labels = labsAt := by simp only [Std, Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
  obtain ⟨hj', hr, hlk⟩ := rs0_lab j hj
  have h1 := hA.m.labels _ (7 + j) (by show c.S.labels.lookup _ = _; simp only [Cut2.S, init]; rw [hl]; exact hlk)
  rw [Env.base_eq (env := c.envAt k g st.data) (b := g (18 + j)) (n := (labs[j]'(by rw [labs_len]; exact hj)).2)
    (by show (c.regions g)[7 + j]? = _
        rw [region_get hc (by omega), hr]
        rfl)] at h1
  exact h1

/-- **A `Std` cut's regions below 21**: the frame, then the captures and the label regions, the function's to
read. -/
theorem std_cut (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) {cp : Caps}
    (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp) (hC : Ctx 640 S [] σ0 m0) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL k S σ0 m0 c P g st) (hc : Std c = true) (hg : GC m0 cp g) : RegsOk 640 21 σ0 S m0 c g := by
  refine ⟨by rw [region_get hc (by decide), ← base17 hA]; rfl, fun i b n hi0 hi _ hb j hj => ?_⟩
  rw [region_get hc hi] at hb
  obtain ⟨g37, g32, g33, g34, g35, g36⟩ := hg
  have hcap : ∀ q ∈ capRegs m0 cp, ∀ j < q.2, Mine [] σ0 S m0 (q.1 + BitVec.ofNat 64 j) := fun q hq j hj =>
    labOk_mine hC (cap_ok hcp q hq) hj
  have hlab : ∀ q ∈ labRegs, ∀ j < q.2, Mine [] σ0 S m0 (q.1 + BitVec.ofNat 64 j) := fun q hq j hj =>
    labOk_mine hC (lab_ok h q hq) hj
  have hcr : ∀ (ix gh n' : Nat) (q : BitVec 64 × Nat), rs0[ix]? = some (gh, n') → g gh = q.1 → n' = q.2 →
      q ∈ capRegs m0 cp → (rs0[ix]?).map (fun p => (g p.1, p.2)) = some (b, n) → Mine [] σ0 S m0
          (b + BitVec.ofNat 64 j) :=
    fun ix gh n' q hr hgq hn hq hb' => by
      rw [hr] at hb'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [hgq]
      exact hcap q hq j (by rw [← hn]; exact hj)
  match i, hi0, hi with
  | 1, _, _ => exact hcr 1 37 32 (off (reg m0 .rsi) 8, 32) rfl g37 rfl (by simp [capRegs]) hb
  | 2, _, _ => exact hcr 2 32 8 (cp.pc, 8) rfl g32 rfl (by simp [capRegs]) hb
  | 3, _, _ => exact hcr 3 33 8 (cp.pv, 8) rfl g33 rfl (by simp [capRegs]) hb
  | 4, _, _ => exact hcr 4 34 8 (cp.pi, 8) rfl g34 rfl (by simp [capRegs]) hb
  | 5, _, _ => exact hcr 5 35 8 (cp.pf, 8) rfl g35 rfl (by simp [capRegs]) hb
  | 6, _, _ => exact hcr 6 36 1 (off (rspOf m0) 8, 1) rfl g36 rfl (by simp [capRegs]) hb
  | t + 7, _, _ =>
    have ht : t < 14 := by omega
    obtain ⟨hj', hr, -⟩ := rs0_lab t ht
    rw [show t + 7 = 7 + t by omega, hr] at hb
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [base_lab hA hc ht]
    exact hlab _ (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩) j hj

end

end

end ProverAsm.Bus.X64.LayoutTables.Limb
