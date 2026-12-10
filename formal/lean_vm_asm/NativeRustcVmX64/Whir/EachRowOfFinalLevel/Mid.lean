module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Start
public import NativeRustcVmX64.Whir.RowsMove

/-!
# `each_row` with `final_level`'s closure: the inputs inside an iteration (x86-64)

The inputs read back in a body: query `j` (`query_word`), the queries' bounds (`qs_bound`), the
rows (`rowsAt_of_fr`). Apartness of the frame from an input (`frame_apart`).
-/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVm (WordAt WordsAt EWAt EWsAt BufWordsAt Region)

public section

variable {a : Region} {q : BitVec 64} {rows : RowsW} {m0 : MachineData} {j : Nat}

/-- Query `j`, as the entry's memory holds it. -/
theorem query_word [Labels] (hpre : EachRowFinalPre a q rows m0) {o : Nat} {m : MachineData}
    (hfr : FR m0 o m) (hj : j < (qsOf m0).size) :
    NativeRustcVm.wordOf m.dmem (reg m0 .rsi + BitVec.ofNat 64 (8 * j)) = (qsOf m0)[j]'hj := by
  have hsz := qs_size (m0 := m0)
  have hs := hfr.input_same (lay hpre) (pre_sin hpre) fun _ _ h ↦ h
  rw [NativeRustcVm.wordOf_congr (d := m0.dmem) fun i hi ↦ by
    rw [NativeRustcVm.addr_add_add]; exact hs _ (by omega)]
  simp [qsOf, eachRowArgs, wordSlice]

/-- An input's bytes, the same in a body. -/
theorem same_input [Labels] (hpre : EachRowFinalPre a q rows m0) {o : Nat} {m : MachineData}
    (hfr : FR m0 o m) {x : BitVec 64} {n : Nat} (hin : WhirIn m0 x n eachRowFinalStack) :
    NativeRustcVm.Layout.Same m0.dmem m.dmem x n :=
  hfr.input_same (lay hpre) hin fun _ _ h ↦ h

/-- **The rows**, unchanged in a body. -/
theorem rowsAt_of_fr [Labels] (hpre : EachRowFinalPre a q rows m0) {o : Nat} {m : MachineData}
    (hfr : FR m0 o m) : RowsAt m.dmem (reg m0 .rcx) a q rows := by
  have hr := same_input hpre hfr (pre_rin hpre)
  refine Levels.rowsAt_move (pre_rows hpre) (fun i hi u hu ↦ ?_) (same_input hpre hfr (pre_ain hpre))
    (same_input hpre hfr (pre_qin hpre))
  refine NativeRustcVm.Layout.BytesAt.of_same hu (n := 8) (fun t ht ↦ ?_)
    (by rw [NativeRustcVm.length_wordBytes])
  rw [off, NativeRustcVm.addr_add_add]
  exact hr _ (by have : rowsBytes = 48 := rfl; omega)

/-- The queries' bytes, as numbers: they do not wrap, and end below the stack or start above
RSP. -/
theorem qs_bound [Labels] (hpre : EachRowFinalPre a q rows m0) :
    (reg m0 .rsi).toNat + 8 * (qsOf m0).size ≤ 2 ^ 64 ∧
      ((reg m0 .rsi).toNat + 8 * (qsOf m0).size ≤ (rspOf m0).toNat - eachRowFinalStack ∨
        (rspOf m0).toNat + 8 ≤ (reg m0 .rsi).toNat) := by
  have hq := pre_sin hpre
  have hl := lay hpre
  have hsb := hl.baseN
  have hN := hl.sp
  rw [qs_size]
  refine ⟨hq.1.2, ?_⟩
  have := hq.2
  unfold OffStack Apart at this
  rw [hsb] at this
  omega

/-- **The frame's bytes `[o, o + c)`** are apart from an input. -/
theorem frame_apart [Labels] (hpre : EachRowFinalPre a q rows m0) {x : BitVec 64} {n : Nat}
    (hin : WhirIn m0 x n eachRowFinalStack) {o c : Nat} (hoc : o + c ≤ 2424) :
    Apart (fb m0 + BitVec.ofNat 64 o) c x n := by
  have hl := lay hpre
  have h0 := hl.apart0 hin.2
  have e := hl.addr (o := o) (by omega)
  unfold Apart at h0 ⊢
  rw [hl.base] at h0
  rw [e]
  omega

end

end NativeRustcVmX64.Whir.EachRowOfFinalLevel
