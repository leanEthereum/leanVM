module

public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Whir.X64.FoldRows.Cuts
public import ProverAsm.Whir.X64.FoldRows.Contract
public import ProverAsm.Whir.X64.FoldRows.Vars
public import ProverAsm.Bus.X64.Kit

/-!
# `fold_rows`: memory and the entry state

The function's outer memory `Out` is the runtime's memory at the entry and the stack below the
frame; its heap part `Hp` the runtime's memory at the entry and what was not data memory then (the
block it allocates). A byte the function only reads (`Mine`: the rows, the challenge, the GOT slot,
the table, the result until the exit) is data memory at the entry, not the runtime's and not on
the stack: no cut's dirty range reaches it (`mine_kept`).
-/

namespace ProverAsm.Whir.X64.FoldRows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (wfro_of)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The function's outer memory: the runtime's at the entry and the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 176) a

/-- The heap part of the frame: the runtime's memory at the entry and what was not data memory then,
where the block the function allocates lies. -/
def Hp (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => σ0.own a ∨ Unm m0 a

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's. -/
def Mine (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a

/-- A cut's dirty ranges are on the frame (region 0, the frame's 184 bytes) or on born regions,
each within its region. -/
def DirtyOk (c : Cut2) : Bool :=
  c.rs[0]? == some (17, 184) && c.dirty.all fun q =>
    (q.1 == 0 || c.born.contains q.1) && decide (q.2.2 ≤ sizeAt c.toCut q.1)

/-! ## The entry state -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {rows : List E} {w : Nat} {r : E}
  {m0 : MachineData}

/-- The table's address. -/
abbrev tabAddr : BitVec 64 := (Kraken.label! ".LCPI693_0").toBitVec

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : FoldRowsPre rt S σ0 rows w r m0) :
    RtPre rt S σ0 m0 ∧ (rspOf m0).toNat % 16 = 8 ∧ m0.df = false ∧
      (BytesAt m0.dmem tabAddr shuffleA ∧ Statement.BufAt m0 S tabAddr 16 ∧ tabAddr.toNat % 16 = 0 ∧
        Apart (reg m0 .rdi) 24 tabAddr 16 ∧ ∀ i < 16, ¬ σ0.own (tabAddr + BitVec.ofNat 64 i)) ∧
      Mapped m0.dmem (reg m0 .rdi) 24 ∧ EsAt m0.dmem (reg m0 .rsi) rows ∧
      (reg m0 .rdx).toNat = rows.length ∧ (reg m0 .rcx).toNat = w ∧ 0 < w ∧ 2 * w < 2 ^ 64 ∧
      EAt m0.dmem (reg m0 .r8) r ∧
      Regions σ0 m0 S [(reg m0 .rdi, 24), (reg m0 .rsi, 24 * rows.length), (reg m0 .r8, 24)] ∧
      GotAt m0 S ([(reg m0 .rdi, 24), (reg m0 .rsi, 24 * rows.length), (reg m0 .r8, 24)].filter
        fun r => 0 < r.2) ["malloc"] ∧
      ∀ i < 8, ¬ σ0.own (off (gotAddr "malloc") i) := by
  obtain ⟨h1, h2, h3, ⟨⟨⟨hb, -⟩, hbuf⟩, h16, hap, hown⟩, h5, h6, h7, h8, h9, hw, h10, h11⟩ := hpre
  obtain ⟨hgot, hgown⟩ := ProverAsm.Bus.X64.gotAt_of_regions h1 h11 (syms := ["malloc"]) (by decide)
  refine ⟨h1, h2, h3, ⟨hb, hbuf, h16, ?_, hown⟩, h5, h6, h7, h8, h9, hw, h10, h11, hgot,
    hgown "malloc" (List.mem_singleton_self _)⟩
  exact hap _ (List.mem_singleton_self _)

theorem pre_rt (hpre : FoldRowsPre rt S σ0 rows w r m0) : RtPre rt S σ0 m0 := (pre_parts hpre).1

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : FoldRowsPre rt S σ0 rows w r m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_rt hpre).1.1, (pre_rt hpre).1.2.1⟩

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem stack_ok (hpre : FoldRowsPre rt S σ0 rows w r m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  refine ⟨?_, (pre_rt hpre).2.2.2.1 a h⟩
  unfold scratchRet at h
  rw [inRange_iff (by omega), hlo] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  exact (pre_rt hpre).1.2.2 i hi

/-- The frame's 184 bytes, from 176 below the entry's RSP. -/
theorem frame_stack (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 176 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A frame byte: data memory at the entry, not the runtime's, not outer memory. -/
theorem frame_ok (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 176 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬Out σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hm, ho⟩ := stack_ok hpre (frame_stack hpre hS h1 h2)
  refine ⟨hm, ho, fun h => h.elim ho fun h => ?_⟩
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at h
  omega

/-- The outer memory is the runtime's at the entry or on the stack. -/
theorem out_cases (hpre : FoldRowsPre rt S σ0 rows w r m0) {a : BitVec 64} (h : Out σ0 S m0 a) :
    σ0.own a ∨ scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  refine h.imp id fun h => ?_
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at h ⊢
  omega

/-- A byte the function only reads is not outer memory. -/
theorem Mine.not_out (hpre : FoldRowsPre rt S σ0 rows w r m0) {a : BitVec 64} (h : Mine σ0 S m0 a) :
    ¬Out σ0 S m0 a := fun ho => (out_cases hpre ho).elim h.2.1 h.2.2

omit [Host] in
/-- A byte the function only reads is not where the entry had no data memory. -/
theorem Mine.not_unm {a : BitVec 64} (h : Mine σ0 S m0 a) : ¬Unm m0 a := fun hu => by
  have := h.1
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- A range of bytes at the entry that is data memory, none the runtime's, off the stack. -/
theorem mine_of_region (hpre : FoldRowsPre rt S σ0 rows w r m0) {b : BitVec 64} {n : Nat}
    (hmap : Mapped m0.dmem b n) (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i))
    {i : Nat} (hi : i < n) : Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnw, hap⟩ := hoff
  refine ⟨hmap i hi, hown i hi, fun hs => ?_⟩
  unfold scratchRet at hs
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0, toNat_add_ofNat _ _ (by omega)] at hs
  rw [toNat_sub_ofNat hS0] at hap
  omega

/-! ## Dirty ranges -/

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The frame's base. -/
theorem base17 (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) :
    g 17 = rspOf m0 - BitVec.ofNat 64 176 := by
  rw [← hA.fixed.base]; bv_omega

/-- **A dirty byte** is on the stack, the runtime's at the entry, or was not data memory then. -/
theorem dirty_cases (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : DirtyOk c = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) c.dirty a) : scratchRet m0 S a ∨ σ0.own a ∨ Unm m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  simp only [DirtyOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at hc
  obtain ⟨hrs, hd⟩ := hc
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  obtain ⟨hr, hsz⟩ := hd q hq
  rw [sizeAt_of hb'] at hsz
  have hnw := hA.wf.noWrap q.1 b sz hb
  rcases hr with h0 | hborn
  · rw [h0] at hb'
    rw [Cut.regions_get, hrs] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [base17 hA, toNat_sub_ofNat (by omega)] at h1 h2
    exact .inl (frame_stack hpre hS (by omega) (by omega))
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hA.born q.1 hborn b sz hb' i hi with h | h
    · exact (out_cases hpre h).elim (fun h => .inr (.inl h)) .inl
    · exact .inr (.inr (by unfold Unm; rw [h]; rfl))

/-- **A byte the function only reads is as at the entry.** -/
theorem mine_kept (hpre : FoldRowsPre rt S σ0 rows w r m0) (hS : 176 ≤ S)
    (hA : At2 k m0 176 (Out σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : DirtyOk c = true) {a : BitVec 64}
    (ha : Mine σ0 S m0 a) : st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h => ?_
  rcases h with h | h | h | h
  · rcases dirty_cases hpre hS hA hc h with h | h | h
    · exact ha.2.2 h
    · exact ha.2.1 h
    · exact ha.not_unm h
  · exact h.elim ha.2.1 ha.not_unm
  · exact ha.not_out hpre h
  · exact ha.not_unm h

/-! ## The inputs -/

omit [Host] in
theorem E_toBytes_length (x : E) : x.toBytes.length = 24 := by
  simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

omit [Host] in
theorem flatMap_toBytes_length (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih, E_toBytes_length]; simp; omega

/-- **The rows are the function's to read**: their bytes. -/
theorem rows_mine (hpre : FoldRowsPre rt S σ0 rows w r m0) {i : Nat} (hi : i < 24 * rows.length) :
    Mine σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, hes, -, -, -, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨hoff, hown⟩ := hall (reg m0 .rsi, 24 * rows.length) (by simp)
  refine mine_of_region hpre (fun j hj => ?_) hoff hown.1 hi
  rw [hes.2 j (by rw [flatMap_toBytes_length]; omega)]
  rfl

/-- **The result is the function's** until the exit: its 24 bytes. -/
theorem res_mine (hpre : FoldRowsPre rt S σ0 rows w r m0) {i : Nat} (hi : i < 24) :
    Mine σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, hmap, -, -, -, -, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨hoff, hown⟩ := hall (reg m0 .rdi, 24) (by simp)
  exact mine_of_region hpre hmap hoff hown.1 hi

/-- **The challenge is the function's to read.** -/
theorem chal_mine (hpre : FoldRowsPre rt S σ0 rows w r m0) {i : Nat} (hi : i < 24) :
    Mine σ0 S m0 (reg m0 .r8 + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hr, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨hoff, hown⟩ := hall (reg m0 .r8, 24) (by simp)
  refine mine_of_region hpre (fun j hj => ?_) hoff hown.1 hi
  rw [hr j (by rw [E_toBytes_length]; omega)]
  rfl

/-- **The GOT slot is the function's to read.** -/
theorem got_mine (hpre : FoldRowsPre rt S σ0 rows w r m0) {i : Nat} (hi : i < 8) :
    Mine σ0 S m0 (gotAddr "malloc" + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hgot, hgown⟩ := pre_parts hpre
  obtain ⟨-, hnw, hap, -⟩ := hgot.1 "malloc" (by simp)
  exact mine_of_region hpre (GotAt.mapped hgot (by simp)) ⟨hnw, hap⟩ hgown hi

/-- **The table is the function's to read.** -/
theorem tab_mine (hpre : FoldRowsPre rt S σ0 rows w r m0) {i : Nat} (hi : i < 16) :
    Mine σ0 S m0 (tabAddr + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, ⟨-, ⟨hmap, hnw, hap⟩, -, -, hown⟩, -⟩ := pre_parts hpre
  exact mine_of_region hpre hmap ⟨hnw, hap⟩ hown hi

end

end

end ProverAsm.Whir.X64.FoldRows
