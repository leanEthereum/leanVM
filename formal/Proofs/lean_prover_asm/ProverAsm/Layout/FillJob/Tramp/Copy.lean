module

public import ProverAsm.Layout.FillJob.Tramp.Adv

/-!
# The fills' trampolines: a column's copies

A column's `8 L` bytes go from the buffer (column `c`'s at `rsp + buf + 256 c`) to window `c`'s task-`t` rows
(`dstOf t c`, at `256 t` in the window) in three copies: `memcpy` of the head, the non-temporal loop of the aligned
middle, `memcpy` of the tail. What each copy needs, apart from the machine:

- `Ok.winCopy`: a copy of the buffer's bytes `[n, n + len)` of column `c` to the window adds them to `WinOk`;
- `Ok.memKeep`, `Ok.bufKeepW`: a change of memory in the windows and the outer stack keeps the memory facts and the
  buffer;
- `Ok.winByte`, `Ok.winApart`: the column's task-`t` bytes are window bytes, apart from the claim's stack.
-/

namespace ProverAsm.Contract.Layout.FillTramp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Build.X64
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Contract.Layout
open ProverAsm.Witness.X64.Tramp (Copied eq_add_of_inRange)
open ProverAsm.Model.Witness.Tables (TableKind runRows Buf)

public section

section
variable [Kraken.Labels] {O : Offs} {x : Ctx}

/-- Window `c`'s task-`t` rows. -/
@[expose] def dstOf (x : Ctx) (t c : Nat) : BitVec 64 := (winAt x.a c).1 + BitVec.ofNat 64 (256 * t)

/-- Column `c` of the buffer. -/
@[expose] def srcOf (O : Offs) (x : Ctx) (c : Nat) : BitVec 64 := x.rsp O + BitVec.ofNat 64 (O.buf + 256 * c)

theorem Ok.height_lt (hx : Ok O x) : x.a.height < 2 ^ 64 := hx.inv.1.2.2.2.2.2.1.1

/-- A task's rows, `8 L` bytes, end at most at the window's end. -/
theorem Ok.rows_le (hx : Ok O x) {t : Nat} (ht : t < x.cl.stop) :
    0 < x.L t ∧ x.L t ≤ 32 ∧ 256 * t + 8 * x.L t ≤ 8 * x.a.height := by
  have tlt := hx.task_lt ht
  have hrr : runRows = 32 := rfl
  have hL : x.L t = min 32 (x.a.height - 32 * t) := rfl
  rw [hrr] at tlt
  omega

/-- A window of the height: not wrapping, its bytes the windows'. -/
theorem Ok.win_ok (hx : Ok O x) {c : Nat} (hc : c < x.a.windows.length) (hne : x.a.windows[c].2 ≠ 0) :
    NoWrap x.a.windows[c].1 (8 * x.a.height) := by
  have m := fillAddrs_mem (kind := x.kind) hc hne
  exact hx.layout.noWrap _ m

/-- **The column's task-`t` bytes are window bytes.** -/
theorem Ok.winByte (hx : Ok O x) {t c : Nat} (hc : c < x.a.windows.length) (hne : x.a.windows[c].2 ≠ 0)
    {j : Nat} (hj : 256 * t + j < 8 * x.a.height) :
    InRegions (fillColRegions x.kind x.a) (dstOf x t c + BitVec.ofNat 64 j) := by
  rw [dstOf, add_add_ofNat, winAt_eq hc]
  exact fillColRegions_of hc hne hj hx.layout

theorem Ok.dst_toNat (hx : Ok O x) {t c : Nat} (hc : c < x.a.windows.length) (hne : x.a.windows[c].2 ≠ 0)
    (ht : 256 * t < 8 * x.a.height) : (dstOf x t c).toNat = (winAt x.a c).1.toNat + 256 * t := by
  have hw := hx.win_ok hc hne
  unfold NoWrap at hw
  rw [dstOf, winAt_eq hc, toNat_add_ofNat _ _ (by omega)]

/-- A window byte is off the claim's stack and the outer stack. -/
theorem Ok.win_notStk (hx : Ok O x) {p : BitVec 64} (h : InRegions (fillColRegions x.kind x.a) p) :
    ¬ scratchRet x.m0 x.S p ∧ ¬ InRange x.lo (x.fr O - x.lo).toNat p :=
  ⟨fun hs ↦ hx.stk_notWin hs h, fun hl ↦ hx.stk_notWin (hx.lowStack hl) h⟩

/-- Bytes of a copy's write set: the windows' and the outer stack's. -/
abbrev WinLow (O : Offs) (x : Ctx) (p : BitVec 64) : Prop :=
  InRegions (fillColRegions x.kind x.a) p ∨ InRange x.lo (x.fr O - x.lo).toNat p

/-- **The memory facts survive a change in the windows and the outer stack.** -/
theorem Ok.memKeep (hx : Ok O x) {d d' : MachineData} (h : MemOk x d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ p, W p → WinLow O x p)
    (hdf : d'.df = false) : MemOk x d' :=
  h.frame hx hk hs (fun p hp ↦ (hW p hp).elim .inr fun hl ↦ .inl (hx.lowStack hl)) hdf

/-- **The buffer survives a change in the windows and the outer stack.** -/
theorem Ok.bufKeepW (hx : Ok O x) (hb : BufOk O) {d d' : DataMem} {B : Buf x.kind.nCommittedColumns}
    (h : BufAt d (x.rsp O + BitVec.ofNat 64 O.buf) B) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → WinLow O x p) : BufAt d' (x.rsp O + BitVec.ofNat 64 O.buf) B := by
  intro c hc
  have hcn : c < O.nCols := by rw [hx.nCols]; exact hc
  have hbi := hb.bufIn
  refine ⟨(h c hc).1, fun i hi ↦ ?_⟩
  have hl : i < 256 := by
    have := hi; rw [length_ksBytes, Vector.length_toList] at this; have hr : runRows = 32 := rfl; omega
  have ea : x.rsp O + BitVec.ofNat 64 O.buf + BitVec.ofNat 64 (8 * runRows * c) + BitVec.ofNat 64 i =
      x.fr O + BitVec.ofNat 64 (O.buf + 8 + (256 * c + i)) := by
    simp only [Ctx.rsp, add_add_ofNat]
    congr 2; have hr : runRows = 32 := rfl; rw [hr]; omega
  rw [ea, hs _ fun hw ↦ ?_, ← ea]
  · exact (h c hc).2 i hi
  · have hfb := hx.frameByte (i := O.buf + 8 + (256 * c + i)) (by omega)
    rcases hW _ hw with h1 | h1
    · exact (hx.win_notStk h1).1 hfb.1
    · exact hfb.2 h1

/-- **A copy of the buffer's column `c`, its bytes `[n, n + len)`**, to window `c`'s task-`t` rows, the other bytes
of the windows of the height kept: `WinOk` gains them. -/
theorem Ok.winCopy (hx : Ok O x) {t c n len : Nat} {d d' : DataMem} (ht : x.cl.start ≤ t) (hts : t < x.cl.stop)
    (hcn : c < O.nCols) (hne : (winAt x.a c).2 ≠ 0) (hnl : n + len ≤ 8 * x.L t) (h : WinOk x t c n d)
    (hB : BufAt d (x.rsp O + BitVec.ofNat 64 O.buf) (blockOut x.kind x.a t))
    (hcp : Copied d d' (dstOf x t c + BitVec.ofNat 64 n) (srcOf O x c + BitVec.ofNat 64 n) len)
    {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → InRegions (fillColRegions x.kind x.a) p → InRange (dstOf x t c + BitVec.ofNat 64 n) len p) :
    WinOk x t c (n + len) d' := by
  have hlen : x.a.windows.length = O.nCols := by rw [hx.nCols]; exact hx.inv.2.2.2.1
  have hc : c < x.a.windows.length := by omega
  have hne' : x.a.windows[c].2 ≠ 0 := by rwa [← winAt_eq hc]
  obtain ⟨hL0, hL32, hrow⟩ := hx.rows_le hts
  have hkc : c < x.kind.nCommittedColumns := by rw [← hx.nCols]; exact hcn
  refine winOk_copy hx.layout ht (by omega) (by omega) h hc hne' (fun j hj ↦ ?_) fun p hp hno ↦ ?_
  · have e1 : x.a.windows[c].1 + BitVec.ofNat 64 (256 * t + n + j) =
        dstOf x t c + BitVec.ofNat 64 n + BitVec.ofNat 64 j := by
      simp only [dstOf, winAt_eq hc, add_add_ofNat, Nat.add_assoc]
    have e2 : srcOf O x c + BitVec.ofNat 64 n + BitVec.ofNat 64 j =
        x.rsp O + BitVec.ofNat 64 O.buf + BitVec.ofNat 64 (256 * c + (n + j)) := by
      simp only [srcOf, add_add_ofNat, Nat.add_assoc]
    rw [e1, hcp j hj, e2, bufAt_get hB hkc (by omega), show 256 * t + n + j = 256 * t + (n + j) by omega,
      want_eq hkc (by omega)]
  · refine hs p fun hw ↦ ?_
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange (hW p hw hp)
    exact hno j hj (by simp only [dstOf, winAt_eq hc, add_add_ofNat, Nat.add_assoc])

omit [Kraken.Labels] in
/-- Two ranges, one of `P` bytes (`n` of them, at least the `n'` used) and one of none: apart. -/
theorem apart_of_bytes' {b b' : BitVec 64} {n n' m m' : Nat} (hn : 0 < n) (hm : 0 < m) (h1 : n' ≤ n) (h2 : m' ≤ m)
    {P : BitVec 64 → Prop} (hP : ∀ i < n, P (b + BitVec.ofNat 64 i)) (hQ : ∀ j < m, ¬ P (b' + BitVec.ofNat 64 j)) :
    Apart b n' b' m' := by
  have := apart_of_bytes hn hm hP hQ
  unfold Apart; omega

end

end

end ProverAsm.Contract.Layout.FillTramp
