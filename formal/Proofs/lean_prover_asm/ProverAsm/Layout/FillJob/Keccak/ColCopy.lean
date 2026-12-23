module

public import ProverAsm.Layout.FillJob.Keccak.ColCut

/-!
# `KECCAK`'s fill's trampoline: a column's copy

Window `c`'s task `t` rows (`dstA x t c`, `8 · rowsOf x t` bytes) take block `t`'s column `c` from
the buffer (`srcA x c`) in three parts: `memcpy` of the head (`headN`, up to the destination's next
64-byte boundary), the streaming loop of the middle (`midN`, whole 64-byte chunks), `memcpy` of
the rest.

- `Ok.winByte`, `Ok.srcByte`: a byte of the destination is the job's, of the claim's rows, mapped;
  a byte of the source is the frame's;
- `ColBytes.ext`: the bytes copied from the buffer extend the written prefix;
- `Ok.winCopy`: `memcpy` of `m` bytes at offset `n0` meets its precondition and leaves the
  destination's bytes the buffer's;
- `Ok.copyEff`: what `memcpy` did, as `At2.call` asks.
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Witness.X64.Tramp (Copied toNat_add_ofNat_of)
open ProverX64V3Clmul.Witness.Closure0Closure2

@[expose] public section

/-- The head's bytes of window `c`'s copy: up to the destination's next 64-byte boundary, at most
the block's bytes. -/
def headN [Kraken.Labels] (x : Ctx) (t c : Nat) : Nat :=
  min (8 * rowsOf x t) ((64 - (dstA x t c).toNat % 64) % 64)

/-- The middle's bytes: the whole 64-byte chunks after the head. -/
def midN [Kraken.Labels] (x : Ctx) (t c : Nat) : Nat :=
  (8 * rowsOf x t - headN x t c) - (8 * rowsOf x t - headN x t c) % 64

/-- Window `c` is of the height. -/
def WinOn (x : Ctx) (c : Nat) : Prop := ∃ hc : c < x.a.windows.length, x.a.windows[c].2 ≠ 0

section
variable [Kraken.Labels] {x : Ctx}

omit [Kraken.Labels] in
theorem win_eq {c : Nat} (hc : c < x.a.windows.length) : win x c = x.a.windows[c] := by
  unfold win; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]

omit [Kraken.Labels] in
/-- A task's rows within the height. -/
theorem rows_le {t : Nat} (ht : 32 * t < x.a.height) :
    256 * t + 8 * rowsOf x t ≤ 8 * x.a.height ∧ 0 < rowsOf x t ∧ rowsOf x t ≤ 32 := by
  unfold rowsOf runRows; omega

theorem headN_le (t c : Nat) : headN x t c ≤ 8 * rowsOf x t := Nat.min_le_left _ _

theorem head_mid_le (t c : Nat) : headN x t c + midN x t c ≤ 8 * rowsOf x t := by
  have := headN_le (x := x) t c; unfold midN; omega

/-- **A byte of window `c`'s task `t` rows**: its place, of the claim's rows, the job's. -/
theorem Ok.winByte (hx : Ok x) {t c : Nat} (hw : WinOn x c) (ht : 32 * t < x.a.height) {i : Nat}
    (hi : i < 8 * rowsOf x t) :
    (dstA x t c + BitVec.ofNat 64 i).toNat = (dstA x t c).toNat + i ∧
      (dstA x t c).toNat + 8 * rowsOf x t ≤ 2 ^ 64 ∧ RowsAt x t c (dstA x t c + BitVec.ofNat 64 i) := by
  obtain ⟨hc, hne⟩ := hw
  have hnw := hx.layout.noWrap _ (mem_fillAddrs (kind := .keccak) hc hne)
  have hr := rows_le (x := x) ht
  unfold NoWrap at hnw
  have e : (dstA x t c).toNat = (x.a.windows[c].1).toNat + 256 * t := by
    unfold dstA; rw [win_eq hc, toNat_add_ofNat_of (by omega)]
  refine ⟨toNat_add_ofNat_of (by omega), by omega, win_inWords hx hc hne hi⟩

/-- A byte of the claim's rows: the job's, off the claim's stack, outer memory, mapped since the
entry. -/
theorem Ok.rowsByte (hx : Ok x) {t c : Nat} {p : BitVec 64} (h : RowsAt x t c p) (ht1 : x.cl.start ≤ t)
    (ht2 : t < x.cl.stop) {d : DataMem} (hk : Kept x.m0.dmem d) :
    x.J p ∧ ¬ scratchRet x.m0 x.S p ∧ x.Out p ∧ (d.get? p).isSome :=
  have hJ := rowsAt_J hx h
  ⟨hJ, fun hs ↦ hx.noJ p hs hJ, .inr (.inr (.inr (.inr (rowsAt_out h ht1 ht2)))), hk _ (hx.jMapped hJ)⟩

omit [Kraken.Labels] in
/-- **The written prefix grows** by the bytes copied from the buffer. -/
theorem ColBytes.ext {t c n m : Nat} {d d' : DataMem} (h : ColBytes x t c n d)
    (hs : ∀ i < n, d'.get? (dstA x t c + BitVec.ofNat 64 i) = d.get? (dstA x t c + BitVec.ofNat 64 i))
    (hb : ∀ j < m, d'.get? (dstA x t c + BitVec.ofNat 64 (n + j)) =
      some (Sym.byteOf (kWord ((colOf x t c).toList.getD ((n + j) / 8) 0)) ((n + j) % 8))) :
    ColBytes x t c (n + m) d' := by
  intro i hi
  by_cases hin : i < n
  · rw [hs i hin]; exact h i hin
  · have := hb (i - n) (by omega)
    rwa [show n + (i - n) = i by omega] at this

omit [Kraken.Labels] in
/-- The written prefix survives a change of memory off it. -/
theorem ColBytes.frame {t c n : Nat} {d d' : DataMem} (h : ColBytes x t c n d) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W) (hW : ∀ i < n, ¬ W (dstA x t c + BitVec.ofNat 64 i)) : ColBytes x t c n d' :=
  fun i hi ↦ (hs _ (hW i hi)).trans (h i hi)

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- A byte of the source: the frame's. -/
theorem Ok.srcByte (hx : Ok x) {c i : Nat} (hc : c < 137) (hi : i < 256) :
    (srcA x c + BitVec.ofNat 64 i).toNat = (srcA x c).toNat + i ∧ (srcA x c).toNat + 256 ≤ 2 ^ 64 ∧
      scratchRet x.m0 x.S (srcA x c + BitVec.ofNat 64 i) ∧
      srcA x c + BitVec.ofNat 64 i = x.fr - 8#64 + BitVec.ofNat 64 (16400 + (256 * c + i)) := by
  have hft := hx.frTop
  obtain ⟨e, -⟩ := hx.bufCol hc hi
  rw [← srcA_eq] at e
  have e0 := (hx.bufCol (i := 0) hc (by decide)).1
  rw [← srcA_eq, BitVec.add_zero] at e0
  have h0 : (srcA x c).toNat = x.fr.toNat - 8 + (16400 + 256 * c) := by
    rw [e0, hx.frOff (by omega)]; omega
  refine ⟨by rw [e, hx.frOff (by omega), h0]; omega, by omega, by rw [e]; exact (hx.frameByte (by omega)).2.1, e⟩

/-- **`memcpy` of `m` bytes of window `c`'s copy at offset `n0`**, from RSP the frame less `8`:
its precondition, and after it the destination's bytes the source's, memory changed only there
and on the callee's stack. -/
theorem Ok.winCopy (hx : Ok x) {t c n0 m : Nat} (hw : WinOn x c) (hc : c < 137) (ht : 32 * t < x.a.height)
    (hnm : n0 + m ≤ 8 * rowsOf x t) {st1 : MachineData} (hr : rspOf st1 = x.fr - 8#64)
    (hk : Kept x.m0.dmem st1.dmem) (hdi : reg st1 .rdi = dstA x t c + BitVec.ofNat 64 n0)
    (hsi : reg st1 .rsi = srcA x c + BitVec.ofNat 64 n0) (hdx : (reg st1 .rdx).toNat = m)
    (hdf : st1.df = false) (ht1 : x.cl.start ≤ t) (ht2 : t < x.cl.stop) :
    (MemcpyPre st1 ∧ StackOk st1 x.Sb ∧ st1.df = false) ∧
      ∀ st2 : MachineData, ProverAsm.Runtime.UpToScratch x.Sb MemcpyPost st1 st2 →
        (∀ j < m, st2.dmem.get? (dstA x t c + BitVec.ofNat 64 (n0 + j)) =
          st1.dmem.get? (srcA x c + BitVec.ofNat 64 (n0 + j))) ∧
        SameOutside st1.dmem st2.dmem
          (fun p ↦ InRange (dstA x t c + BitVec.ofNat 64 n0) m p ∨ ProverAsm.Runtime.scratch st1 x.Sb p) ∧
        Kept st1.dmem st2.dmem ∧ (∀ r, calleeSaved r = true → reg st2 r = reg st1 r) := by
  have hr8 := (rows_le (x := x) ht)
  have hft := hx.frTop
  have win : ∀ j < m, (dstA x t c + BitVec.ofNat 64 n0 + BitVec.ofNat 64 j).toNat = (dstA x t c).toNat + (n0 + j) ∧
      RowsAt x t c (dstA x t c + BitVec.ofNat 64 n0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add]; exact ⟨(hx.winByte hw ht (by omega)).1, (hx.winByte hw ht (by omega)).2.2⟩
  have src : ∀ j < m, (srcA x c + BitVec.ofNat 64 n0 + BitVec.ofNat 64 j).toNat = (srcA x c).toNat + (n0 + j) ∧
      scratchRet x.m0 x.S (srcA x c + BitVec.ofNat 64 n0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add]
    exact ⟨(hx.srcByte hc (by omega)).1, (hx.srcByte hc (by omega)).2.2.1⟩
  have wB := hx.winByte hw ht (i := 0) (by omega)
  have sB := hx.srcByte hc (i := 0) (by decide)
  rw [BitVec.add_zero] at wB sB
  have dN : 0 < m → (dstA x t c + BitVec.ofNat 64 n0).toNat = (dstA x t c).toNat + n0 := fun hm ↦ by
    rw [toNat_add_ofNat_of (by omega)]
  have sN : 0 < m → (srcA x c + BitVec.ofNat 64 n0).toNat = (srcA x c).toNat + n0 := fun hm ↦ by
    rw [toNat_add_ofNat_of (by omega)]
  obtain ⟨hstk, hsub, hlow⟩ := hx.callee hr hk
  have frameIn : ∀ i < 51496, scratchRet x.m0 x.S (x.fr - 8#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ (hx.frameByte hi).2.1
  have notStk : ∀ j < m, ¬ scratchRet x.m0 x.S (dstA x t c + BitVec.ofNat 64 n0 + BitVec.ofNat 64 j) :=
    fun j hj ↦ (hx.rowsByte (win j hj).2 ht1 ht2 hk).2.1
  refine ⟨⟨⟨⟨Nat.zero_le _, hstk.2.1, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, hstk, hdf⟩, fun st2 hpost ↦ ?_⟩
  · rw [hr, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
    exact hk _ (isSome_of_not_unm (hx.stackOff (frameIn i (by omega))).2.1)
  · rw [hdi, hdx]; intro j hj; exact (hx.rowsByte (win j hj).2 ht1 ht2 hk).2.2.2
  · rw [hsi, hdx]; intro j hj; exact hk _ (isSome_of_not_unm (hx.stackOff (src j hj).2).2.1)
  · rw [hdi, hdx]; unfold NoWrap
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have := (dstA x t c + BitVec.ofNat 64 n0).isLt; omega
    · rw [dN hm]; omega
  · rw [hsi, hdx]; unfold NoWrap
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have := (srcA x c + BitVec.ofNat 64 n0).isLt; omega
    · rw [sN hm]; omega
  · rw [hdi, hsi, hdx]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · unfold Apart; omega
    · exact (apart_stack hm hm (fun j hj ↦ (src j hj).2) notStk).symm
  · rw [hdi, hdx, hr]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · unfold Apart
      have hq : ∀ i < 8 * rowsOf x t, (dstA x t c).toNat + i < (x.fr - 8#64).toNat ∨
          (x.fr - 8#64).toNat + 8 ≤ (dstA x t c).toNat + i := by
        intro i hi
        have hwi := hx.winByte hw ht hi
        by_contra hcon
        obtain ⟨j, hj, he⟩ := addr_of_range (b := x.fr - 8#64) (n := 8) (a := dstA x t c + BitVec.ofNat 64 i)
          (by rw [hwi.1]; omega) (by rw [hwi.1]; omega)
        exact (hx.rowsByte hwi.2.2 ht1 ht2 hk).2.1 (he ▸ frameIn j (by omega))
      have q0 := hq 0 (by omega)
      have q1 := hq (n0 - 1) (by omega)
      have := wB.2.1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n0 < 2 ^ 64 by omega)]
      omega
    · refine (apart_stack (by decide) hm (fun j hj ↦ ?_) notStk).symm
      exact frameIn j (by omega)
  · have hsrcM : Mapped st1.dmem (reg st1 .rsi) (reg st1 .rdx).toNat := by
      rw [hsi, hdx]; intro j hj; exact hk _ (isSome_of_not_unm (hx.stackOff (src j hj).2).2.1)
    have hsc : ∀ j < (reg st1 .rdx).toNat,
        ¬ ProverAsm.Runtime.scratch st1 x.Sb (reg st1 .rdi + BitVec.ofNat 64 j) := fun j hj h ↦ by
      rw [hdx] at hj
      rw [hdi] at h
      exact notStk j hj (hx.outLow (hlow _ h))
    obtain ⟨hcp, hso, hkp, hsv⟩ := Copied.of_memcpy hpost hsrcM hsc
    rw [hdi, hsi, hdx] at hcp
    rw [hdi, hdx] at hso
    refine ⟨fun j hj ↦ ?_, hso, hkp, hsv⟩
    have := hcp j hj
    rwa [ProverAsm.Witness.X64.Tramp.add_ofNat_add, ProverAsm.Witness.X64.Tramp.add_ofNat_add] at this

/-- **What `memcpy` of window `c`'s copy did**, as `At2.call` asks: memory changed in the callee's
range `clim`, on the callee's stack and in the claim's rows (outer memory). -/
theorem Ok.copyEff (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 48 x.Out NoH A P g st)
    (hborn : A.born = []) {st1 st2 : MachineState} (hr : rspOf st1.data = x.fr - 8#64)
    (hk1 : Kept x.m0.dmem st1.data.dmem) {D : BitVec 64} {m t c : Nat}
    (hD : ∀ p, InRange D m p → RowsAt x t c p) (ht1 : x.cl.start ≤ t) (ht2 : t < x.cl.stop)
    (hso : SameOutside st1.data.dmem st2.data.dmem
      (fun p ↦ InRange D m p ∨ ProverAsm.Runtime.scratch st1.data x.Sb p))
    (hk : Kept st1.data.dmem st2.data.dmem)
    (hsv : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r)
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} :
    CallEff (A.envAt k g st.data) x.Out x.m0 B g' p clim
      (fun a ↦ InRange D m a ∨ ProverAsm.Runtime.scratch st1.data x.Sb a) st1.data st2.data := by
  have rc : ∀ a, (InRange D m a ∨ ProverAsm.Runtime.scratch st1.data x.Sb a) → x.Out a := by
    rintro a (h | h)
    · exact .inr (.inr (.inr (.inr (rowsAt_out (hD a h) ht1 ht2))))
    · exact .inl ((hx.callee hr hk1).2.2 a h)
  exact ⟨hso.mono fun a h ↦ .inr (.inl h), fun a h ↦ .inl (rc a h), fun r b n hb i hi h ↦
    hA.outer r b n hb (by rw [hborn]; exact List.not_mem_nil) i hi (rc _ h), hk, hsv⟩

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
