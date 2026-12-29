module

public import ProverAsm.Bus.X64.LayoutTables.Tables.Cuts

/-!
# `tables`: memory and the regions every cut has

The function's outer memory `Out` is the runtime's memory at the entry and the stack below the frame; its heap
part `Hp` the runtime's memory at the entry and what was not data memory then, where every block it allocates
lies. A byte of the caller's that the function reads or writes in place (`Mine`: the frame, the result, the
runtime's GOT slots) is data memory at the entry and not outer memory, so neither the runtime's nor in a block
the function allocated (`NewBlk.not_mine`).

Every cut's first six regions are `rs0`: the frame (2072 bytes from 2064 below the entry's RSP), the result's 24
bytes at the entry's RDI, the GOT slots of `malloc`, `free`, `memcpy` and `memset` (`Std0`); each byte of theirs
is `Mine` (`reg_mine`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The function's outer memory: the runtime's at the entry and the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 2064) a

/-- The heap part of the frame: the runtime's memory at the entry and what was not data memory then. -/
def Hp (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => σ0.own a ∨ Unm m0 a

/-- A byte of the caller's: data memory at the entry, not outer memory. -/
def Mine (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out σ0 S m0 a

/-- At a cut of `tables`: the frame of 2064 bytes, the outer memory `Out`, the heap part `Hp`. -/
abbrev AtT [Host] (k S : Nat) (σ0 : RtState) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 2064 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)

/-- The regions every cut has: the frame, the result, the four GOT slots. -/
def rs0 : List (Nat × Nat) := [(17, 2072), (5, 24), (18, 8), (19, 8), (20, 8), (21, 8)]

/-- A cut whose first regions are `rs0` and whose first label regions are `labsH`. -/
def Std0 (c : Cut2) : Bool := c.rs.take 6 == rs0 && c.labels.take 4 == labsH

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-! ## The entry -/

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : TablesPreI rt S σ0 m0) :
    RtPre rt S σ0 m0 ∧ (rspOf m0).toNat % 16 = 8 ∧ Mapped m0.dmem (reg m0 .rdi) 24 ∧
      Regions σ0 m0 S [(reg m0 .rdi, 24)] ∧ m0.df = false :=
  ⟨hpre.1, hpre.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1, hpre.2.2.2.2.2.1⟩

theorem pre_rt (hpre : TablesPreI rt S σ0 m0) : RtPre rt S σ0 m0 := hpre.1

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : TablesPreI rt S σ0 m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1.1, hpre.1.1.2.1⟩

/-- The frame's byte `j`. -/
theorem frame_toNat (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {j : Nat} (hj : j < 2072) :
    (rspOf m0 - BitVec.ofNat 64 2064 + BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - 2064 + j := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]

/-- **A frame byte is the caller's.** -/
theorem frame_mine (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {j : Nat} (hj : j < 2072) :
    Mine σ0 S m0 (rspOf m0 - BitVec.ofNat 64 2064 + BitVec.ofNat 64 j) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have ht := frame_toNat hpre hS hj
  have hs : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 2064 + BitVec.ofNat 64 j) := by
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ht]
    omega
  obtain ⟨hm, hn⟩ := rtPre_stack_ok (pre_rt hpre) hs
  refine ⟨hm, fun ho => ho.elim hn fun h => ?_⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ht] at h
  omega

/-- **A frame byte below the return address**: the caller's, on the scratch stack, apart from the GOT slots. -/
theorem frame_byte (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 2064 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat) :
    Mine σ0 S m0 a ∧ scratch m0 S a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hb := rsp_sub (x := rspOf m0) (n := 2064) (by omega)
  obtain ⟨j, hj, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 2064) (a := a) (n := 2064)
    (by omega) (by omega)
  have ht := frame_toNat hpre hS (j := j) (by omega)
  refine ⟨frame_mine hpre hS (by omega), ?_, fun l hl t htt he => ?_⟩
  · unfold scratch
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ht]
    omega
  · refine (pre_rt hpre).2.2.2.2.2 l hl t htt ?_
    rw [← he]
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ht]
    omega

/-- A range of data memory at the entry, off the stack, none of it the runtime's, is the caller's. -/
theorem mine_of_region (hpre : TablesPreI rt S σ0 m0) {b : BitVec 64} {n : Nat}
    (hmap : Mapped m0.dmem b n) (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i))
    {i : Nat} (hi : i < n) : Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnw, hap⟩ := hoff
  refine ⟨hmap i hi, fun ho => ho.elim (hown i hi) fun hs => ?_⟩
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega)] at hs
  rw [rsp_sub hS0] at hap
  omega

/-- **The result is the caller's.** -/
theorem res_mine (hpre : TablesPreI rt S σ0 m0) {i : Nat} (hi : i < 24) :
    Mine σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, hmap, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := hall (reg m0 .rdi, 24) (by simp)
  exact mine_of_region hpre hmap hoff hown hi

/-- **A GOT slot is the caller's.** -/
theorem got_mine (hpre : TablesPreI rt S σ0 m0) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    Mine σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hgs := (pre_rt hpre).2.2.2.2.1
  have hgo := (pre_rt hpre).2.2.2.2.2
  refine ⟨by rw [GotSlots.byte hgs hl hi]; rfl, fun ho => ho.elim ((hgs.1 l hl).2.2 i hi) fun hs => ?_⟩
  refine hgo l hl i hi ?_
  have hnw := (hgs.1 l hl).2.1
  unfold NoWrap at hnw
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs ⊢
  omega

omit [Host] in
theorem Mine.not_unm {a : BitVec 64} (h : Mine σ0 S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

omit [Host] in
theorem Mine.not_own0 {a : BitVec 64} (h : Mine σ0 S m0 a) : ¬σ0.own a := fun ho => h.2 (.inl ho)

omit [Host] in
theorem Mine.not_hp {a : BitVec 64} (h : Mine σ0 S m0 a) {g : Nat → BitVec 64} : ¬Hp σ0 m0 g a :=
  fun hh => hh.elim h.not_own0 h.not_unm

/-- The runtime owns no byte of the caller's. -/
theorem Mine.not_own {σ : RtState} {d : MachineData} (hrt : RtOk rt σ0 m0 σ d) {a : BitVec 64}
    (h : Mine σ0 S m0 a) : ¬σ.own a := fun ho => (hrt.2 a ho).elim h.not_own0 h.not_unm

omit [Host] in
/-- **A block the function allocated holds no byte of the caller's.** -/
theorem NewBlk.not_mine {σ : RtState} {d : MachineData} {b : BitVec 64} {n : Nat} (h : NewBlk σ0 m0 σ d b n)
    {i : Nat} (hi : i < n) : ¬Mine σ0 S m0 (b + BitVec.ofNat 64 i) := fun hm =>
  (h.2.2 i hi).1.elim hm.not_own0 hm.not_unm

/-! ## The regions every cut has -/

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

set_option linter.deprecated false in
omit [Host] in
theorem rs_get (hc : Std0 c = true) {i : Nat} (hi : i < 6) : c.rs[i]? = rs0[i]? := by
  simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1, List.getElem?_take, if_pos hi]

theorem region_get (hc : Std0 c = true) {d : MachineData} {i : Nat} (hi : i < 6) :
    (c.envAt k g d).regions[i]? = (rs0[i]?).map fun p => (g p.1, p.2) := by
  show (c.regions g)[i]? = _
  rw [Cut.regions_get, rs_get hc hi]

/-- **The bases of the regions every cut has.** -/
theorem base0 (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) :
    g 17 = rspOf m0 - BitVec.ofNat 64 2064 ∧ g 5 = reg m0 .rdi ∧ g 18 = gotAddr "malloc" ∧
      g 19 = gotAddr "free" ∧ g 20 = gotAddr "memcpy" ∧ g 21 = gotAddr "memset" := by
  have hl : c.labels = labsH ++ c.labels.drop 4 := by
    simp only [Std0, Bool.and_eq_true, beq_iff_eq] at hc
    rw [← hc.2, List.take_append_drop]
  have hlab : ∀ l j, (labsH ++ c.labels.drop 4).lookup l = some j →
      (c.envAt k g st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j h => hA.m.labels l j (by
      show c.S.labels.lookup l = _; simp only [Cut2.S, init]; rw [hl]; exact h)
  have h2 := hlab (gotLabel "malloc") 2 rfl
  have h3 := hlab (gotLabel "free") 3 rfl
  have h4 := hlab (gotLabel "memcpy") 4 rfl
  have h5 := hlab (gotLabel "memset") 5 rfl
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 2) (by decide))] at h2
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 3) (by decide))] at h3
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 4) (by decide))] at h4
  rw [Env.base_eq (region_get (k := k) (g := g) (d := st.data) hc (i := 5) (by decide))] at h5
  exact ⟨by rw [← hA.fixed.base, BitVec.add_sub_cancel], hA.fixed.regs .rdi, h2, h3, h4, h5⟩

/-- The frame's region at a `Std0` cut. -/
theorem frame_region (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 2064, 2072) := by
  rw [region_get hc (by decide), ← (base0 hA hc).1]
  rfl

/-- **The regions every cut has are the caller's**, of positive size, not wrapping. -/
theorem reg_mine (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) (hA : AtT k S σ0 m0 c P g st)
    (hc : Std0 c = true) {d : MachineData} {i : Nat} (hi : i < 6) {b : BitVec 64} {n : Nat}
    (h : (c.envAt k g d).regions[i]? = some (b, n)) : ∀ j < n, Mine σ0 S m0 (b + BitVec.ofNat 64 j) := by
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  rw [region_get hc hi] at h
  match i, hi with
  | 0, _ =>
    simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h17]
    exact fun j hj => frame_mine hpre hS hj
  | 1, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h5]
    exact fun j hj => res_mine hpre hj
  | 2, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h18]
    exact fun j hj => got_mine hpre (by simp [runtimeSyms]) hj
  | 3, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h19]
    exact fun j hj => got_mine hpre (by simp [runtimeSyms]) hj
  | 4, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h20]
    exact fun j hj => got_mine hpre (by simp [runtimeSyms]) hj
  | 5, _ =>
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [h21]
    exact fun j hj => got_mine hpre (by simp [runtimeSyms]) hj

/-- A callee entered with RSP at the frame's base: its scratch stack is outer memory below the frame. -/
theorem callee_out (hpre : TablesPreI rt S σ0 m0) {Sr : Nat} (hSr : Sr + 2064 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 2064) {a : BitVec 64} (ha : scratch d Sr a) :
    Out σ0 S m0 a ∧ ∀ {b : BitVec 64}, Mine σ0 S m0 b → b ≠ a := by
  obtain ⟨h1, -, -⟩ := rtPre_callee_scratch (pre_rt hpre) hSr hd ha
  exact ⟨.inr h1, fun hb he => hb.2 (he ▸ .inr h1)⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
