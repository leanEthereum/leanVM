module

public import ProverAsm.Bus.X64.LayoutTables.Tables.Facts

/-!
# `tables`' phase H: the facts at its cuts

At `h343` the five `Table`s that are done (XOR, MUL, SET, DEREF, KECCAK) are records on the frame, with JUMP's
columns (a `Vec<String>`) and JUMP's flushes; JUMP's padding is still to make (`HTables`, its shapes `HShape`).
The result's buffer (ghost 22, 624 bytes) is a block `malloc` handed out. `HFacts` holds them with the runtime: its
live blocks are the new ones (`pad`, the buffer, the tables') and the entry's, in some order, and each new one was
handed out during the call (`NewBlk`), so none holds a byte of the caller's (`NewBlk.not_mine`) and any two are
apart (`hlive_pairwise`). `HFacts` is `Stage` at H's records: every phase's cuts state `Stage`, each phase with
its own records and blocks.

The records carry over a step whose writes miss them and the tables' blocks (`HTables.move`), JUMP's flushes
from `fo` to `fo'` when the step copied them.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-! ## The tables -/

/-- `tablesRs`' `i`th table. -/
def tab (i : Nat) : TableRs := tablesRs.getD i default

/-- JUMP's column count. -/
abbrev jumpLen : Nat := jumpColumnsRs.length

theorem jumpLen_eq : jumpLen = 14 := rfl

/-- The shapes of phase H's records: five `Table`s, JUMP's columns' buffer and names, JUMP's flushes. -/
structure HShape where
  xor : TableShape
  mul : TableShape
  set : TableShape
  deref : TableShape
  keccak : TableShape
  cols : Buf
  names : List Buf
  flushes : FlushesShape

/-- JUMP's columns' blocks. -/
def HShape.colBlocks (s : HShape) : List (BitVec 64 × Nat) := s.cols.block 24 ++ s.names.flatMap (·.block 1)

/-- The records' blocks. -/
def HShape.blocks (s : HShape) : List (BitVec 64 × Nat) :=
  s.xor.blocks ++ s.mul.blocks ++ s.set.blocks ++ s.deref.blocks ++ s.colBlocks ++ s.flushes.blocks ++
    s.keccak.blocks

/-- The records on the frame at `fr`: the XOR, MUL, SET, DEREF and KECCAK `Table`s, JUMP's columns, and JUMP's
flushes at `fo`, in `recsH`'s order. -/
def HTables (d : DataMem) (fr : BitVec 64) (fo : Nat) (s : HShape) : Prop :=
  TableAt d (off fr 1176) (tab 0) s.xor ∧ TableAt d (off fr 1032) (tab 1) s.mul ∧
    TableAt d (off fr 920) (tab 2) s.set ∧ TableAt d (off fr 88) (tab 3) s.deref ∧
    TableAt d (off fr 1832) (tab 5) s.keccak ∧ ColumnsAt d (off fr 872) jumpColumnsRs s.cols s.names ∧
    FlushesAt d (off fr fo) flushesJumpRs s.flushes

/-- **The records carried**: the five `Table`s' and JUMP's columns' bytes kept, JUMP's flushes moved from `fo` to
`fo'`, the blocks unchanged. -/
theorem HTables.move {d d' : DataMem} {fr : BitVec 64} {fo fo' : Nat} {s : HShape} (h : HTables d fr fo s)
    (hb : Agree d d' s.blocks) (hr : ∀ q ∈ (recsH fo).take 6, Same d d' (off fr q.1) (off fr q.1) q.2)
    (hf : Same d d' (off fr fo) (off fr fo') 48) : HTables d' fr fo' s := by
  obtain ⟨h0, h1, h2, h3, h5, hc, hfl⟩ := h
  have hm : ∀ {l : List (BitVec 64 × Nat)}, (∀ x ∈ l, x ∈ s.blocks) → Agree d d' l := fun hl => hb.mono hl
  unfold HShape.blocks at hm
  exact ⟨h0.move (hr (1176, 104) (by simp [recsH])) (hm fun x hx => by simp [hx]),
    h1.move (hr (1032, 104) (by simp [recsH])) (hm fun x hx => by simp [hx]),
    h2.move (hr (920, 104) (by simp [recsH])) (hm fun x hx => by simp [hx]),
    h3.move (hr (88, 104) (by simp [recsH])) (hm fun x hx => by simp [hx]),
    h5.move (hr (1832, 104) (by simp [recsH])) (hm fun x hx => by simp [hx]),
    hc.move (hr (872, 24) (by simp [recsH]))
        (hm fun x hx => by simp only [HShape.colBlocks, List.mem_append] at hx ⊢; tauto),
    hfl.move hf (hm fun x hx => by simp [hx])⟩

/-! ## The facts -/

/-- The blocks phase H has handed out besides `pad`: the result's buffer and the records'. -/
def hBlocks (g : Nat → BitVec 64) (s : HShape) : List (BitVec 64 × Nat) := (g 22, 624) :: s.blocks

/-- **A stage's facts** in `d`, the records of shape `Sh` at the frame (`At`), their blocks `B g s`, the blocks
`pad` new besides, `P` of the ghosts: the direction flag clear; `P g`; the runtime at some `σ`, whose live blocks
are `pad`, the records' and the entry's, in some order, each new one handed out during the call; the records on
the frame. Every phase's cuts state it, each with its own records. -/
def Stage [Kraken.Labels] {Sh : Type} (rt : Runtime) (σ0 : RtState) (m0 : MachineData)
    (P : (Nat → BitVec 64) → Prop) (B : (Nat → BitVec 64) → Sh → List (BitVec 64 × Nat))
    (At : DataMem → BitVec 64 → Sh → Prop) (pad : List (BitVec 64 × Nat)) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  d.df = false ∧ P g ∧ ∃ σ s, RtOk rt σ0 m0 σ d ∧ σ.live.Perm (pad ++ B g s ++ σ0.live) ∧
    (∀ x ∈ pad ++ B g s, NewBlk σ0 m0 σ d x.1 x.2) ∧ At d.dmem (rspOf m0 - BitVec.ofNat 64 2064) s

/-- The result's buffer (ghost 22) nonzero and 8-aligned. -/
def ResultBuf (g : Nat → BitVec 64) : Prop := g 22 ≠ 0 ∧ (g 22).toNat % 8 = 0

/-- **Phase H's facts** in `d`, JUMP's flushes at offset `fo` of the frame, the blocks `pad` new besides: `Stage`
with the result's buffer (`ResultBuf`) and the records `HTables`, the buffer one of the new blocks. -/
def HFacts [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (fo : Nat)
    (pad : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Stage rt σ0 m0 ResultBuf hBlocks (fun dm fr s => HTables dm fr fo s) pad g d

/-! ## Blocks -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {m0 d : MachineData}

/-- Any two live blocks are apart. -/
theorem live_pairwise {L : List (BitVec 64 × Nat)} (hrt : RtOk rt σ0 m0 σ d) (hp : σ.live.Perm (L ++ σ0.live)) :
    L.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
  ((hp.pairwise_iff fun {a b} h => by unfold Apart at h ⊢; omega).mp hrt.1.2.1.2.1).sublist
    (List.sublist_append_left _ _)

omit [Kraken.Labels] in
/-- A byte of a new block: the runtime's at the entry or not data memory then, not the runtime's now, not the
caller's. -/
theorem newBlk_byte {L : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d x.1 x.2) {p : BitVec 64}
    (hp : InRegions L p) : (σ0.own p ∨ Unm m0 p) ∧ ¬σ.own p ∧ ¬Mine σ0 S m0 p ∧ (d.dmem.get? p).isSome := by
  obtain ⟨x, hx, hin⟩ := hp
  have h := hnb x hx
  have hnw := h.2.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hin
  obtain ⟨i, hi, rfl⟩ := addr_of_range hin.1 hin.2
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2, NewBlk.not_mine h hi, h.1 i hi⟩

omit [Kraken.Labels] in
/-- Bytes of two blocks apart differ. -/
theorem apart_ne {x y : BitVec 64 × Nat} (hxy : Apart x.1 x.2 y.1 y.2) (hx : NoWrap x.1 x.2) (hy : NoWrap y.1 y.2)
    {p : BitVec 64} (hpx : InRange x.1 x.2 p) (hpy : InRange y.1 y.2 p) : False := by
  unfold NoWrap at hx hy
  rw [inRange_iff hx] at hpx
  rw [inRange_iff hy] at hpy
  unfold Apart at hxy
  omega

omit [Kraken.Labels] in
/-- A byte of the first of pairwise apart blocks, none wrapping, is in none of the others. -/
theorem not_in_rest {y : BitVec 64 × Nat} {L : List (BitVec 64 × Nat)}
    (hp : (y :: L).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) (hnw : ∀ x ∈ y :: L, NoWrap x.1 x.2)
    {a : BitVec 64} (ha : InRange y.1 y.2 a) : ¬InRegions L a := fun ⟨x, hx, hxa⟩ =>
  apart_ne (List.rel_of_pairwise_cons hp hx) (hnw y List.mem_cons_self) (hnw x (List.mem_cons_of_mem _ hx)) ha hxa

/-! ## Bytes a write may take -/

/-- A byte neither the runtime's nor a GOT slot's: a write there keeps the runtime's state (`RtOk.write`). -/
def Safe (σ : RtState) (a : BitVec 64) : Prop :=
  ¬σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t

/-- **The runtime across writes to safe bytes**, which leave the hole alone. -/
theorem RtOk.write {d' : MachineData} (h : RtOk rt σ0 m0 σ d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hh : HoleKept d d') (hR : ∀ a, R a → Safe σ a) :
    RtOk rt σ0 m0 σ d' :=
  h.frame hs hk hh (fun a ha => (hR a ha).1) fun l hl i hi ha => (hR _ ha).2 l hl i hi rfl

/-- A live block's byte is safe. -/
theorem safe_live (hrt : RtOk rt σ0 m0 σ d) {x : BitVec 64 × Nat} (hx : x ∈ σ.live) {a : BitVec 64}
    (ha : InRange x.1 x.2 a) : Safe σ a := by
  have hnw := (hrt.1.2.1.2.2 x hx).2.1
  unfold NoWrap at hnw
  refine ⟨fun ho => ?_, fun l hl t ht he => (hrt.1.2.2.2.1 x hx) l hl t ht (he ▸ ha)⟩
  rw [inRange_iff hnw] at ha
  obtain ⟨i, hi, rfl⟩ := addr_of_range ha.1 ha.2
  exact hrt.1.2.1.1 x hx i hi ho

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {m0 d : MachineData}

/-- A byte of the result is safe. -/
theorem safe_res (hpre : TablesPreI rt S σ0 m0) (hrt : RtOk rt σ0 m0 σ d) {a : BitVec 64}
    (ha : InRange (reg m0 .rdi) 24 a) : Safe σ a := by
  obtain ⟨-, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
  obtain ⟨⟨hnw, -⟩, -, hga⟩ := hall (reg m0 .rdi, 24) (by simp)
  unfold NoWrap at hnw
  have ha' := ha
  rw [inRange_iff hnw] at ha'
  obtain ⟨i, hi, rfl⟩ := addr_of_range ha'.1 ha'.2
  exact ⟨(res_mine hpre hi).not_own hrt, fun l hl t ht he => hga l hl t ht (he ▸ ha)⟩

/-- A stack byte is safe. -/
theorem safe_stack (hpre : TablesPreI rt S σ0 m0) (hrt : RtOk rt σ0 m0 σ d) {a : BitVec 64}
    (ha : scratchRet m0 S a) : Safe σ a := by
  obtain ⟨hm, hn⟩ := rtPre_stack_ok (pre_rt hpre) ha
  refine ⟨fun ho => (hrt.2 a ho).elim hn fun hu => ?_, fun l hl t ht he =>
    (pre_rt hpre).2.2.2.2.2 l hl t ht (he ▸ ha)⟩
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at hm
  cases hm

omit [Host] in
/-- Bytes a change of memory leaves alone. -/
theorem same_of_outside {d' : MachineData} {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    {b : BitVec 64} {n : Nat} (hn : ∀ i < n, ¬R (b + BitVec.ofNat 64 i)) : Same d.dmem d'.dmem b b n :=
  fun i hi => hs _ (hn i hi)

/-- **The records kept** across a change of memory outside the caller's bytes and the records' blocks. -/
theorem HTables.keep (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {d' : MachineData} {fo : Nat} {s : HShape}
    (h : HTables d.dmem (rspOf m0 - BitVec.ofNat 64 2064) fo s) (hfo : fo + 48 ≤ 2072) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hR : ∀ a, R a → ¬Mine σ0 S m0 a ∧ ¬InRegions s.blocks a) :
    HTables d'.dmem (rspOf m0 - BitVec.ofNat 64 2064) fo s := by
  have hrec : ∀ o n, o + n ≤ 2072 → Same d.dmem d'.dmem (off (rspOf m0 - BitVec.ofNat 64 2064) o)
      (off (rspOf m0 - BitVec.ofNat 64 2064) o) n := fun o n hon =>
    same_of_outside hs fun i hi hR' => (hR _ hR').1 (by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_mine hpre hS (by omega))
  refine h.move (fun p hp => hs p fun hR' => (hR p hR').2 hp) (fun q hq => hrec q.1 q.2 ?_) (hrec fo 48 hfo)
  simp only [recsH, List.take, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The records across a leaf** that leaves them alone, their blocks unchanged. -/
theorem HTables.leaf {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) {Sy : SState}
    {d' : MachineData} (hm : Match (c.envAt k g st.data) Sy d') {fo : Nat} {s : HShape}
    (h : HTables st.data.dmem (rspOf m0 - BitVec.ofNat 64 2064) fo s) (hfo : fo + 48 ≤ 2072)
    (hu : (recsH fo).all (fun q => untouched Sy 0 q.1 q.2) = true) (hag : Agree st.data.dmem d'.dmem s.blocks) :
    HTables d'.dmem (rspOf m0 - BitVec.ofNat 64 2064) fo s := by
  have hb0 := frame_region (d := st.data) hA hc
  simp only [List.all_eq_true] at hu
  have hrec : ∀ q ∈ recsH fo, Same st.data.dmem d'.dmem (off (rspOf m0 - BitVec.ofNat 64 2064) q.1)
      (off (rspOf m0 - BitVec.ofNat 64 2064) q.1) q.2 := fun q hq => untouched_same hm hb0 (by
    simp only [recsH, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega) (hu q hq)
  exact h.move hag (fun q hq => hrec q (List.mem_of_mem_take hq)) (hrec (fo, 48) (by simp [recsH]))

/-- The ranges phase H's leaves write: on the frame below the return address, on the result, or on a region from
6 on, each within its region. -/
def LimH (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 2064)) || (q.1 == 1 && decide (q.2.2 ≤ 24)) ||
    (decide (6 ≤ q.1) && decide (q.2.2 ≤ sizeAt c.toCut q.1))

/-- **A byte of phase H's ranges**: a frame byte (the caller's, on the scratch stack, no GOT slot's), a byte of the
result, or a byte of a region from 6 on. -/
theorem lim_cases (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {k : Nat} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) {lim : List (Nat × Nat × Nat)} (hl : LimH c lim = true)
    {d' : MachineData} {a : BitVec 64} (ha : InLim (c.envAt k g d') lim a) :
    (Mine σ0 S m0 a ∧ scratch m0 S a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t) ∨
      InRange (reg m0 .rdi) 24 a ∨
      ∃ r, 6 ≤ r ∧ ∃ b n, (c.regions g)[r]? = some (b, n) ∧ ∃ i < n, a = b + BitVec.ofNat 64 i := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hle := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  have hnw := hA.wf.noWrap q.1 b sz hb'
  rcases hle with (⟨h0, hhi⟩ | ⟨h1', hhi⟩) | ⟨h6, hhi⟩
  · rw [h0, frame_region (d := d') hA hc, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [rsp_sub (by omega)] at h1 h2
    exact .inl (frame_byte hpre hS (a := a) (by omega) (by omega))
  · rw [h1', region_get (d := d') hc (by decide)] at hb
    simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [(base0 hA hc).2.1] at h1 h2
    have hnw' : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := by
      obtain ⟨-, -, -, ⟨hall, -⟩, -⟩ := pre_parts hpre
      exact (hall (reg m0 .rdi, 24) (by simp)).1.1
    exact .inr (.inl ((inRange_iff hnw').mpr ⟨by omega, by omega⟩))
  · rw [sizeAt_of hb'] at hhi
    exact .inr (.inr ⟨q.1, h6, b, sz, hb', addr_of_range (by omega) (by omega)⟩)

/-- **A leaf's writes in phase H are safe** when its regions from 6 on lie in live blocks. -/
theorem lim_safe (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {k : Nat} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) (hrt : RtOk rt σ0 m0 σ d)
    {lim : List (Nat × Nat × Nat)} (hl : LimH c lim = true)
    (hblk : ∀ r, 6 ≤ r → ∀ b n, (c.regions g)[r]? = some (b, n) →
      ∃ x ∈ σ.live, ∀ i < n, InRange x.1 x.2 (b + BitVec.ofNat 64 i))
    {a : BitVec 64} (ha : InLim (c.envAt k g st.data) lim a) : Safe σ a := by
  rcases lim_cases hpre hS hA hc hl ha with ⟨hm, -, hg⟩ | h | ⟨r, hr, b, n, hb, i, hi, rfl⟩
  · exact ⟨hm.not_own hrt, hg⟩
  · exact safe_res hpre hrt h
  · obtain ⟨x, hx, hin⟩ := hblk r hr b n hb
    exact safe_live hrt hx (hin i hi)

/-- A block's byte handed out during the call is not on the stack. -/
theorem NewBlk.not_stack (hpre : TablesPreI rt S σ0 m0) {b : BitVec 64} {n : Nat} (h : NewBlk σ0 m0 σ d b n)
    {i : Nat} (hi : i < n) : ¬scratchRet m0 S (b + BitVec.ofNat 64 i) := fun hs => by
  obtain ⟨hm, hn⟩ := rtPre_stack_ok (pre_rt hpre) hs
  rcases (h.2.2 i hi).1 with h' | h'
  · exact hn h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

/-- **A leaf's writes on the frame** below the return address are on the caller's bytes. -/
theorem frame_lim (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {k : Nat} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 c P g st) (hc : Std0 c = true) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2064)) = true) {a : BitVec 64}
    (ha : InLim (c.envAt k g st.data) lim a) : Mine σ0 S m0 a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have hle := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hle
  rw [hle.1, frame_region hA hc, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [rsp_sub (by omega)] at h1 h2
  exact (frame_byte hpre hS (a := a) (by omega) (by omega)).1

/-- **What a runtime call may write** (its own memory, its scratch stack, what was not data memory), the call
entered at the frame's base: no byte of the caller's and none of a live block `L` handed out during the call. -/
theorem rc_apart (hpre : TablesPreI rt S σ0 m0) {Sr : Nat} (hSr : Sr + 2064 ≤ S) {d1 : MachineData}
    (hd1 : rspOf d1 = rspOf m0 - BitVec.ofNat 64 2064) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hrt : RtOk rt σ0 m0 σ d1)
    {L : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ L, NewBlk σ0 m0 σ d1 x.1 x.2) (hL : ∀ x ∈ L, x ∈ σ.live)
    {a : BitVec 64} (h : σ.own a ∨ scratch d1 Sr a ∨ False ∨ (d1.dmem.get? a).isNone) :
    ¬Mine σ0 S m0 a ∧ ¬InRegions L a := by
  refine ⟨fun hm => ?_, fun ⟨x, hx, hxa⟩ => ?_⟩
  · rcases h with h | h | h | h
    · exact hm.not_own hrt h
    · exact (callee_out hpre hSr hd1 h).2 hm rfl
    · exact h
    · have := hk0.getRt hm.not_own0 hm.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · have hb := hnb x hx
    have hnw := hb.2.1
    unfold NoWrap at hnw
    have hxa' := (inRange_iff hnw).mp hxa
    obtain ⟨i, hi, rfl⟩ := addr_of_range hxa'.1 hxa'.2
    rcases h with h | h | h | h
    · exact (safe_live hrt (hL x hx) hxa).1 h
    · exact NewBlk.not_stack hpre hb hi (rtPre_callee_scratch (pre_rt hpre) hSr hd1 h).2.1
    · exact h
    · have := hb.1 i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
