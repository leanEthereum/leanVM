module

public import ProverAsm.Contract.Layout.X64
public import ProverAsm.Witness.Commit
import Mathlib.Tactic.IntervalCases

/-!
# The witness build's fragments' preconditions hold

One memory `dmL` and one entry state per fragment of `ProverAsm.Contract.Layout.X64` on which all the fragment's
hypotheses on the entry state hold at once, at `prove_execution`'s location (`proveLayoutOfLoc`), its frame of
`2888` bytes:

- `layoutOfFrag_pre`: `LayoutOfFragPre` of a program of one instruction and a memory of one cell, every table
  empty.

The runtime is one whose invariant always holds, owning nothing, with no live block; no worker (the fragment does
not dispatch); `ProverAsm.Witness.Commit`'s labels (the runtime's GOT slots the 13 words from `0`, `TOPOLOGY` at
`0x2000`). The memory is the bytes of a list of apart regions (`storeAll`).
-/

@[expose] public section

namespace ProverAsm.Witness.LayoutFrag

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll mapped_of mapped_at noWrap_of
  regionsApart_of regions_of rt w z gotSlots_at gotWords_of gotAddr_dm gotApart_at addr_topology addr_pool addr_panic
  wordOf_at staticLay statics_in sharedApart_regions)

set_option maxRecDepth 100000

/-- The runtime owns nothing and has handed out no block. -/
def σL : RtState := ⟨fun _ ↦ False, [], ProverAsm.Runtime.Witness.oneTls 0x37000, fun _ ↦ 0, fun _ ↦ 0⟩

/-- No worker's scratch. -/
def scL : Scratches := ⟨fun _ ↦ 0, 0, fun _ ↦ (0, 0)⟩

/-- The pool's parameters `FragmentFrame` places the frame against: a pool at `0x30000000`, no worker, the
dispatcher's `WORKER_ID` at `0x6000`. -/
abbrev poolL : BitVec 64 := 0x30000000

/-- The pool's memory: the `Pool` alone (no worker). -/
theorem poolMemL_in {d : DataMem} {q : BitVec 64} (h : PoolMem poolL 0 0 d q) : InRegions [(poolL, 640)] q := by
  exact absurd h.1 (by decide)

/-- `prove_execution`'s frame (RSP `0` modulo `16`), the program, the execution, the result. -/
abbrev rspL : BitVec 64 := 0x100000
abbrev progL : BitVec 64 := 0x200000
abbrev execL : BitVec 64 := 0x210000
abbrev resL : BitVec 64 := 0x220000

/-- The regions: the runtime's 13 GOT slots, each holding `0`; the frame, `exec`'s address at `192`; the program,
its instructions' count `1` at `16`; the execution, its memory's length `1` at `24` and every table empty; the
result. -/
def entsL : List Ent := [
  (0, 104, (List.replicate 13 (w 0x401000)).flatten),
  (rspL, 2888, z 192 ++ w execL.toNat ++ z 2688),
  (progL, 24, z 16 ++ w 1),
  (execL, 296, z 24 ++ w 1 ++ z 264),
  (resL, 16, z 16)]

theorem layOkL : LayOk (entsL.map fun e ↦ (e.1, e.2.1)) := by decide

theorem entsL_len : ∀ e ∈ entsL, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory. -/
def dmL : DataMem := storeAll {} entsL

theorem holdL (i : Nat) (h : i < entsL.length) : HoldsAt dmL entsL[i].1 entsL[i].2.2 :=
  holdsAt_storeAll entsL {} entsL_len layOkL _ (List.getElem_mem h)

/-- The entry state of the `layout_of` fragment: `program` in RSI, the result in R14. -/
def sL : MachineData :=
  { regs := { rsp := UInt64.ofBitVec rspL, rsi := UInt64.ofBitVec progL, r14 := UInt64.ofBitVec resL },
    dmem := dmL }

theorem rsp_sL : rspOf sL = rspL := rfl

theorem execAt_sL : execAt sL = execL := by
  have h : wordOf dmL (rspL + BitVec.ofNat 64 192) 8 = _ := wordOf_at (holdL 1 (by decide)) 192 8 (by decide)
  simp only [execAt, frameWord, off, rsp_sL]
  rw [show sL.dmem = dmL from rfl, h]
  decide

theorem gotSlotsL : GotSlots σL dmL :=
  gotSlots_at (g := 0) (v := 0x401000) gotAddr_dm (by decide)
    (gotWords_of (holdL 0 (by decide) : HoldsAt dmL (BitVec.ofNat 64 0) (List.replicate 13 (w 0x401000)).flatten)
      (by decide) (by decide +kernel))
    (by decide) (fun _ h ↦ h) (fun _ h ↦ absurd h List.not_mem_nil)

/-- The regions `layout_of`'s call reads and writes, the result and the words read, at `sL`. -/
theorem regionsL_eq : [(proveLayoutOfLoc.layout sL, 208), (proveLayoutOfLoc.rowsArg sL, 48),
      (proveLayoutOfLoc.result sL, 16)] ++ proveLayoutOfLoc.reads sL =
    [(0x100980, 208), (0x1001E0, 48), (0x220000, 16), (0x200010, 8), (0x210018, 224)] := by
  simp only [proveLayoutOfLoc, execReads, execAt_sL, frameAt, off, rsp_sL]
  decide

theorem frameL_eq : proveLayoutOfLoc.frame sL = [(0x100000, 144), (0x100098, 40), (0x1000C8, 2688)] := by
  simp only [proveLayoutOfLoc, frameAt, off, rsp_sL]
  decide

/-- **The `layout_of` fragment's preconditions hold** at `prove_execution`'s location. -/
theorem layoutOfFrag_pre : LayoutOfFragPre rt 0 σL poolL 0 0x6000 0 scL proveLayoutOfLoc sL := by
  have hm : Mapped dmL rspL 2888 := mapped_of (holdL 1 (by decide)) 2888 (by decide)
  have h3 : HoldsAt dmL execL (z 24 ++ w 1 ++ z 264) := holdL 3 (by decide)
  refine ⟨rfl, by decide, ⟨by decide, noWrap_of (by decide), hm, fun i hi ↦ ⟨fun h ↦ h, ?_⟩, ?_,
    gotApart_at gotAddr_dm (by decide) (by decide) (Or.inl (by decide)),
    fun _ _ ⟨r, hr, _⟩ ↦ by simp [Scratches.regions] at hr, fun _ h ↦ absurd h List.not_mem_nil⟩,
    ⟨⟨Nat.zero_le _, by decide, by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]; exact mapped_of (holdL 1 (by decide)) 8
        (by decide)⟩, ProverAsm.Runtime.Witness.one_inv, ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil,
        fun _ h ↦ absurd h List.not_mem_nil⟩, fun _ _ h ↦ h, gotSlotsL,
      by unfold GotOffStack scratchRet InRange; decide⟩, ?_, mapped_of (holdL 4 (by decide)) 16 (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r, hr, -⟩; simp [Scratches.regions] at hr
  · rw [frameL_eq, show proveLayoutOfLoc.result sL = 0x220000 from rfl]
    exact sharedApart_regions [(poolL, 640)] staticLay (fun _ ↦ poolMemL_in)
      (fun _ ↦ statics_in addr_topology addr_pool addr_panic)
      (fun q h ↦ by rcases h with ⟨i, hi, -⟩ | ⟨h, -⟩ <;> omega)
      (fun h ↦ absurd h (by decide)) (fun h ↦ absurd h (by decide))
      (by rw [addr_topology]; exact noWrap_of (by decide)) (by rw [addr_pool]; exact noWrap_of (by decide))
      (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide)) (regionsApart_of _ _ (by decide))
      (fun _ _ h ↦ h) gotAddr_dm (by decide) (by decide)
  · intro r hr
    simp only [proveLayoutOfLoc, execReads, execAt_sL, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact mapped_at (holdL 2 (by decide)) 16 8 (by decide)
    · exact mapped_at h3 24 224 (by decide)
  · rw [regionsL_eq]
    exact regions_of sL 0 _ (by decide) (by decide) (by decide)
  · rw [show proveLayoutOfLoc.result sL = 0x220000 from rfl, rsp_sL]
    have := congrArg List.tail (congrArg List.tail (congrArg List.tail regionsL_eq))
    simp only [List.cons_append, List.tail_cons, List.nil_append] at this
    rw [this]
    exact regionsApart_of _ _ (by decide)
  · show (wordOf dmL (off progL 16) 8).log2 ≤ 32
    have hp2 : HoldsAt dmL progL (z 16 ++ w 1) := holdL 2 (by decide)
    rw [wordOf_at hp2 16 8 (by decide)]
    decide
  · show (wordOf dmL (off (execAt sL) 24) 8).log2 ≤ 32
    rw [execAt_sL, wordOf_at h3 24 8 (by decide)]
    decide
  · intro i hi
    simp only [proveLayoutOfLoc, Vector.getElem_ofFn]
    show wordOf dmL (off (execAt sL) (80 + 32 * i)) 8 ≤ 2 ^ 30
    rw [execAt_sL]
    interval_cases i <;> (rw [wordOf_at h3 _ 8 (by decide)]; decide)

end ProverAsm.Witness.LayoutFrag

end
