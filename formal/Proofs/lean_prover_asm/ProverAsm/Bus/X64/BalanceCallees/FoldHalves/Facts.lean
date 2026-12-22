module

public import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Cuts
public import ProverAsm.Contract.Bus.BalanceCallees
public import ProverAsm.Bus.X64.Kit
public import ProverX64V3Clmul.Shim.Callees.Frame

/-!
# `from_iter<F192>`: memory and the entry state

The precondition is the frame library's (`FPre`) on the result and the iterator (`fpre`). A byte of the
function's frame is on the stack; a byte the function only reads (`Mine`: the result until the exit, the
iterator, the GOT slot, the table, `r`, the pairs) is data memory at the entry, none of the runtime's, off the
stack; a byte of the block `malloc` hands out (`Blk`) was the runtime's or not data memory at the entry. The three
kinds share no byte (`apart_of_kinds`), and no cut's dirty range reaches a byte the function only reads
(`mine_kept`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.FoldHalves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.BalanceCallees
open ProverX64V3Clmul.Shim.Callees (FPre Out objAddrs)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub inRange_nat toNat_off)

set_option Elab.async false

@[expose] public section

/-- The objects of the frame library: the result and the iterator. -/
abbrev objs : List (Reg64 × Nat) := [(.rdi, 24), (.rsi, 24)]

/-- The function's outer memory: the runtime's at the entry and the stack below the frame. -/
abbrev Ou (σ0 : RtState) (S : Nat) (m0 : MachineData) : BitVec 64 → Prop := Out σ0 S 48 m0 []

/-- The heap part of the frame: the runtime's memory at the entry and what was not data memory then. -/
def Hp (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => σ0.own a ∨ Unm m0 a

/-- A byte the function only reads: data memory at the entry, not the runtime's, not the stack's. -/
def Mine (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬scratchRet m0 S a

/-- A byte of the frame: 48 bytes below the entry's RSP to its return address. -/
def Frm (m0 : MachineData) (a : BitVec 64) : Prop :=
  (rspOf m0).toNat - 48 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8

/-- A byte the runtime may hand out: its own at the entry, or not data memory then. -/
def Blk (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop := σ0.own a ∨ Unm m0 a

/-- A cut's dirty ranges are on the frame (region 0, its first 48 bytes) or on born regions, each within its
region. -/
def DirtyOk (c : Cut2) : Bool :=
  c.rs[0]? == some (17, 56) && c.dirty.all fun q =>
    (q.1 == 0 && decide (q.2.2 ≤ 48) || c.born.contains q.1) && decide (q.2.2 ≤ sizeAt c.toCut q.1)

/-- A cut whose first regions are `rs0` and whose label regions are `labsAt`. -/
def Std0 (c : Cut2) : Bool := c.rs.take 5 == rs0 && c.labels == labsAt

/-- The table's address. -/
abbrev tabAddr [Kraken.Labels] : BitVec 64 := (Kraken.label! ".LCPI385_0").toBitVec

/-- The pairs' count. -/
abbrev nOf (v : List E) : Nat := v.length / 2

/-- The model's output. -/
abbrev outOf (v : List E) (r : E) : List E := (ProverAsm.Model.Bus.Balance.foldHalves r v.toArray).toList

theorem E_toBytes_length (x : E) : x.toBytes.length = 24 := by
  simp [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]

theorem flatMap_toBytes_length (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih, E_toBytes_length]; simp; omega

/-- Two ranges, neither empty nor wrapping, whose bytes are of kinds that share no byte are apart. -/
theorem apart_of_kinds {b b' : BitVec 64} {n n' : Nat} {P Q : BitVec 64 → Prop} (hn : 0 < n) (hn' : 0 < n') (hP : ∀ i < n, P (b + BitVec.ofNat 64 i))
    (hQ : ∀ i < n', Q (b' + BitVec.ofNat 64 i)) (hd : ∀ a, P a → Q a → False) : Apart b n b' n' := by
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn' hc
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range (b := b') h3 h4
  exact hd _ (hP i hi) (hj' ▸ hQ j hj)

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {v : List E} {r : E} {ptr rp : BitVec 64}
  {m0 : MachineData}

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) :
    RtPre rt S σ0 m0 ∧ m0.df = false ∧
      (BytesAt m0.dmem tabAddr reduceNibbles ∧ Statement.BufAt m0 S tabAddr 16 ∧ tabAddr.toNat % 16 = 0 ∧
        Apart (reg m0 .rdi) 24 tabAddr 16 ∧ ∀ i < 16, ¬ σ0.own (tabAddr + BitVec.ofNat 64 i)) ∧
      Mapped m0.dmem (reg m0 .rdi) 24 ∧ UsizeAt m0.dmem (reg m0 .rsi) ptr.toNat ∧
      UsizeAt m0.dmem (off (reg m0 .rsi) 8) (ptr.toNat + 24 * v.length) ∧
      UsizeAt m0.dmem (off (reg m0 .rsi) 16) rp.toNat ∧ v.length % 2 = 0 ∧ 24 * v.length < 2 ^ 63 ∧
      EsAt m0.dmem ptr v ∧ EsAt m0.dmem rp [r] ∧
      Regions σ0 m0 S [(reg m0 .rdi, 24), (reg m0 .rsi, 24), (ptr, 24 * v.length), (rp, 24)] := by
  obtain ⟨h1, h2, ht, hto, hta, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hpre
  obtain ⟨hb, hbuf, hal⟩ := ht _ (List.mem_singleton_self _)
  refine ⟨h1, h2, ⟨hb, hbuf, hal, hta _ (List.mem_singleton_self _),
    hto _ (List.mem_singleton_self _)⟩, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem stack_facts (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_parts hpre).1.1.1, (pre_parts hpre).1.1.2.1⟩

omit [Host] in
/-- A word's 8 bytes are data memory. -/
theorem mapped_of_usizeAt {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : Mapped d a 8 :=
  fun i hi => by rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]; rfl

/-- The iterator's 24 bytes are data memory. -/
theorem it_mapped (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) : Mapped m0.dmem (reg m0 .rsi) 24 := by
  obtain ⟨-, -, -, -, h0, h8, h16, -⟩ := pre_parts hpre
  intro i hi
  rcases (show i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i by omega) with h | h | h
  · exact mapped_of_usizeAt h0 i h
  · have := mapped_of_usizeAt h8 (i - 8) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
  · have := mapped_of_usizeAt h16 (i - 16) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega] at this

/-- **The frame library's precondition** on the result and the iterator. -/
theorem fpre (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) : FPre rt S σ0 objs m0 := by
  obtain ⟨hrt, hdf, -, hmR, -, -, -, -, -, -, -, ⟨hall, hpw⟩⟩ := pre_parts hpre
  refine ⟨hdf, hrt, fun o ho => ?_, ?_⟩
  · simp only [objAddrs, objs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ho
    rcases ho with rfl | rfl
    · obtain ⟨⟨hnw, hap⟩, hown, hg⟩ := hall _ (List.mem_cons_self ..)
      exact ⟨hmR, hnw, hap, hown, hg⟩
    · obtain ⟨⟨hnw, hap⟩, hown, hg⟩ := hall (reg m0 .rsi, 24) (by simp)
      exact ⟨it_mapped hpre, hnw, hap, hown, hg⟩
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true] at hpw
    simp only [objAddrs, objs, List.map_cons, List.map_nil, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨hpw.1.1, fun _ h => h.elim⟩

/-- The stack's bytes are data memory at the entry and not the runtime's. -/
theorem stack_ok (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratchRet at h
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
  exact ProverX64V3Clmul.Shim.Callees.stack_ok (fpre hpre) (by omega) (by omega)

/-- A frame byte is on the stack. -/
theorem frm_stack (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {a : BitVec 64}
    (h : Frm m0 a) : scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  unfold Frm at h
  omega

/-- A frame byte is not outer memory. -/
theorem frm_not_out (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {a : BitVec 64}
    (h : Frm m0 a) : ¬Ou σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rintro (ho | hs | ⟨_, hr, _⟩)
  · exact (stack_ok hpre (frm_stack hpre hS h)).2 ho
  · unfold Frm at h
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hs
    omega
  · cases hr

/-- Outer memory is the runtime's at the entry or on the stack. -/
theorem out_cases (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) {a : BitVec 64} (h : Ou σ0 S m0 a) :
    σ0.own a ∨ scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  rcases h with h | h | ⟨_, hr, _⟩
  · exact .inl h
  · refine .inr ?_
    unfold scratch
    rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at h ⊢
    omega
  · cases hr

theorem scratch_ret {a : BitVec 64} (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (h : scratch m0 S a) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  unfold scratch at h
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at h ⊢
  omega

/-! ## The three kinds of bytes -/

omit [Host] in
theorem Mine.not_blk {a : BitVec 64} (h : Mine σ0 S m0 a) : ¬Blk σ0 m0 a := fun hb =>
  hb.elim h.2.1 fun hu => by
    have := h.1
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

theorem Mine.not_frm (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {a : BitVec 64}
    (h : Mine σ0 S m0 a) : ¬Frm m0 a := fun hf => h.2.2 (frm_stack hpre hS hf)

theorem Mine.not_out (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) {a : BitVec 64} (h : Mine σ0 S m0 a) :
    ¬Ou σ0 S m0 a := fun ho =>
  (out_cases hpre ho).elim h.2.1 fun hs => h.2.2 (scratch_ret hpre hs)

theorem Blk.not_frm (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) (hS : 48 ≤ S) {a : BitVec 64}
    (h : Blk σ0 m0 a) : ¬Frm m0 a := fun hf => by
  obtain ⟨hm, ho⟩ := stack_ok hpre (frm_stack hpre hS hf)
  rcases h with h | h
  · exact ho h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- A range at the entry that is data memory, none the runtime's, off the stack. -/
theorem mine_of_region (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) {b : BitVec 64} {n : Nat}
    (hmap : Mapped m0.dmem b n) (hoff : OffStack m0 S b n) (hown : ∀ i < n, ¬σ0.own (off b i))
    {i : Nat} (hi : i < n) : Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnw, hap⟩ := hoff
  refine ⟨hmap i hi, hown i hi, fun hs => ?_⟩
  unfold scratchRet at hs
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega)] at hs
  rw [rsp_sub hS0] at hap
  omega

/-! ## The bytes the function only reads -/

/-- **The result is the function's** until the exit. -/
theorem res_mine (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) {i : Nat} (hi : i < 24) :
    Mine σ0 S m0 (reg m0 .rdi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, hmap, -, -, -, -, -, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := hall _ (List.mem_cons_self ..)
  exact mine_of_region hpre hmap hoff hown hi

/-- **The iterator is the function's to read.** -/
theorem it_mine (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) {i : Nat} (hi : i < 24) :
    Mine σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, ⟨hall, -⟩⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := hall (reg m0 .rsi, 24) (by simp)
  exact mine_of_region hpre (it_mapped hpre) hoff hown hi

/-- **The scalars are the function's to read.** -/
theorem v_mine (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) {i : Nat} (hi : i < 24 * v.length) :
    Mine σ0 S m0 (ptr + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hes, -, ⟨hall, -⟩⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := hall (ptr, 24 * v.length) (by simp)
  refine mine_of_region hpre (fun j hj => ?_) hoff hown hi
  rw [hes.2 j (by rw [flatMap_toBytes_length]; omega)]
  rfl

/-- **`r` is the function's to read.** -/
theorem rp_mine (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) {i : Nat} (hi : i < 24) :
    Mine σ0 S m0 (rp + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hr, ⟨hall, -⟩⟩ := pre_parts hpre
  obtain ⟨hoff, hown, -⟩ := hall (rp, 24) (by simp)
  refine mine_of_region hpre (fun j hj => ?_) hoff hown hi
  rw [hr.2 j (by rw [flatMap_toBytes_length]; simp; omega)]
  rfl

/-- **`malloc`'s GOT slot is the function's to read.** -/
theorem got_mine (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) {i : Nat} (hi : i < 8) :
    Mine σ0 S m0 (gotAddr "malloc" + BitVec.ofNat 64 i) := by
  obtain ⟨hrt, -⟩ := pre_parts hpre
  obtain ⟨hw, hnw, hown⟩ := hrt.2.2.2.2.1.1 "malloc" (by simp [runtimeSyms])
  refine ⟨?_, hown i hi, hrt.2.2.2.2.2 "malloc" (by simp [runtimeSyms]) i hi⟩
  have := WordAt.get? hw hi
  rw [this]; rfl

/-- **The table is the function's to read.** -/
theorem tab_mine (hpre : FoldHalvesPre rt S σ0 v r ptr rp m0) {i : Nat} (hi : i < 16) :
    Mine σ0 S m0 (tabAddr + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, ⟨-, ⟨hmap, hnw, hap⟩, -, -, hown⟩, -⟩ := pre_parts hpre
  exact mine_of_region hpre hmap ⟨hnw, hap⟩ hown hi

end

end

end ProverAsm.Bus.X64.BalanceCallees.FoldHalves
