module

public import ProverX64V3Clmul.Ntt.Transform.ValGa
public import ProverAsm.Contract.Commit.TransformJobs
public import ProverAsm.Runtime.Sites.NttDrivers
public import NativeProver.Transcript.Bytes

/-!
# The window after a gathered pass's claims

A gathered pass's claims (`gatheredEff`) read the window as the model's buffer (`winBuf`) and write their tasks'
rows back (`writeWin`). `Call.winAt_gathered`: on a window holding `V`, the claims of a tiling leave it holding
the model's claims on `V`, which a gathered pass's layers read only on the window (`gatheredG_congr`); with
`gatheredPass_site`, the model's pass (`Call.winAt_gatheredPass`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.Ntt LeanVM.Parameters
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

/-! ## A word's bytes -/

/-- A field element is its bytes. -/
theorem K.toBytes_inj {x y : K} (h : x.toBytes = y.toBytes) : x = y := by
  have := NativeProver.Transcript.wordBytes_injective h
  show K.ofLane x.lane = K.ofLane y.lane
  rw [this]

/-- **A word read where its bytes are.** -/
theorem ofLane_wordOf {d : DataMem} {a : BitVec 64} {x : K} (h : BytesAt d a x.toBytes) :
    K.ofLane (UInt64.ofNat (wordOf d a 8)) = x := by
  have hl : ∀ y : K, y.toBytes.length = 8 := fun y ↦ by
    simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  have hm : Mapped d a 8 := fun i hi ↦ by
    rw [h i (by rw [hl]; exact hi)]
    rfl
  refine K.toBytes_inj (List.ext_getElem? fun u ↦ ?_)
  by_cases hu : u < 8
  · rw [← HandOver.byte_of_wordOf hm hu, h u (by rw [hl]; exact hu), List.getElem?_eq_getElem]
  · rw [List.getElem?_eq_none (by rw [hl]; omega), List.getElem?_eq_none (by rw [hl]; omega)]

/-! ## The window as a buffer -/

namespace Call
variable [Kraken.Labels] (c : Call)

/-- Two buffers agree on the window's words. -/
def WinEq (F V : Buf) : Prop := ∀ r < c.a.windowRows, ∀ l < c.a.numNtts, F (c.a.firstRow + r) l = V (c.a.firstRow + r) l

end Call

section
variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
theorem winAddr_eq (r l : Nat) :
    winAddr c.a.w c.a.numNtts c.a.firstRow (c.a.firstRow + r) l = off c.a.w (8 * (r * c.a.numNtts + l)) := by
  unfold winAddr
  rw [Nat.add_sub_cancel_left]

omit [Kraken.Labels] in
/-- The window holding `F` read as the model's buffer is `F` on the window. -/
theorem Call.WinAt.winEq {F : Buf} {d : DataMem} (h : c.WinAt F d) :
    c.WinEq (winBuf d c.a.w c.a.numNtts c.a.firstRow) F := fun r hr l hl ↦ by
  unfold winBuf
  rw [winAddr_eq]
  exact ofLane_wordOf (h r hr l hl)

omit [Kraken.Labels] in
/-- A window holding `F` holds every buffer equal to `F` on it. -/
theorem Call.WinAt.of_eq {F V : Buf} {d : DataMem} (h : c.WinAt F d) (he : c.WinEq F V) : c.WinAt V d :=
  fun r hr l hl ↦ he r hr l hl ▸ h r hr l hl

omit [Kraken.Labels] in
theorem Call.WinEq.trans {F V U : Buf} (h1 : c.WinEq F V) (h2 : c.WinEq V U) : c.WinEq F U :=
  fun r hr l hl ↦ (h1 r hr l hl).trans (h2 r hr l hl)

omit [Kraken.Labels] in
/-- **The window written back** holds the buffer written. -/
theorem Call.winAt_writeWin (hnw : NoWrap c.a.w (8 * (c.a.windowRows * c.a.numNtts))) (d : DataMem) (F : Buf) :
    c.WinAt F (writeWin d c.a.w c.a.numNtts c.a.firstRow c.a.windowRows F) := fun r hr l hl ↦ by
  rw [← winAddr_eq]
  exact bytesAt_writeWin (by unfold NoWrap at hnw; omega) hr hl

end

/-! ## A gathered pass reads only the window -/

section
variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- A row in the window. -/
theorem inWin_iff {p : Nat} : InWin c.a.firstRow c.a.windowRows p ↔ ∃ r < c.a.windowRows, p = c.a.firstRow + r :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨p - c.a.firstRow, by omega, by omega⟩, fun ⟨r, hr, he⟩ ↦ ⟨by omega, by omega⟩⟩

omit [Kraken.Labels] in
/-- **A gathered pass's layers on the window read only the window**, for a pass on it (`Gathered.Ok`). -/
theorem gatheredG_congr {gp : Gathered} (hok : gp.Ok) (hfr : gp.firstRow = c.a.firstRow)
    (hheld : gp.held = c.a.windowRows) (src : Source) {F V : Buf} (he : c.WinEq F V) {l : Nat}
    (hl : l < c.a.numNtts) {p : Nat} (hp : InWin c.a.firstRow c.a.windowRows p) :
    gatheredG gp src F p l = gatheredG gp src V p l := by
  unfold gatheredG
  have hB : gp.B = 2 ^ (gp.D - gp.layer) := rfl
  refine layers_congr_win _ (m := gp.D - gp.layer) (by rw [← hfr, ← hB]; exact hok.first)
    (by rw [← hheld, ← hB]; exact hok.held) (Nat.le_refl _) hok.layer_g _ _ l (fun q hq ↦ ?_) p hp
  have hq' := hq
  obtain ⟨r, hr, rfl⟩ := inWin_iff.mp hq
  cases src with
  | replicas => exact he r hr l hl
  | inPlace =>
    show F (gp.firstRow + _ % gp.B) l = V (gp.firstRow + _ % gp.B) l
    have hBpos : 0 < gp.B := Nat.two_pow_pos _
    have hBle : gp.B ≤ c.a.windowRows := Nat.le_of_dvd (by omega) (hheld ▸ hok.held)
    rw [hfr]
    exact he _ (Nat.lt_of_lt_of_le (Nat.mod_lt _ hBpos) hBle) l hl
  | rows m => rfl
  | lanes msg n => rfl

omit [Kraken.Labels] in
/-- **A task's rows on the window read only the window.** -/
theorem loopEff_congr {gp : Gathered} (hok : gp.Ok) (hfr : gp.firstRow = c.a.firstRow)
    (hheld : gp.held = c.a.windowRows) (src : Source) (batch : Nat) (cl : Claim) {F V : Buf}
    (he : c.WinEq F V) :
    c.WinEq (loopEff (ownEff (gatheredOwnOf gp batch) fun f p ↦ gatheredG gp src f p) cl F)
      (loopEff (ownEff (gatheredOwnOf gp batch) fun f p ↦ gatheredG gp src f p) cl V) := by
  unfold loopEff
  generalize List.range' cl.start (cl.stop - cl.start) = ts
  induction ts generalizing F V with
  | nil => exact he
  | cons t ts ih =>
    refine ih fun r hr l hl ↦ ?_
    simp only [ownEff]
    split
    · exact gatheredG_congr hok hfr hheld src he hl (inWin_iff.mpr ⟨r, hr, rfl⟩)
    · exact he r hr l hl

end

/-! ## The claims -/

section
variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- **On a window holding `V`, a gathered pass's claims leave it holding the model's claims on `V`.** -/
theorem Call.winAt_gathered {gp : Gathered} (hok : gp.Ok) (hfr : gp.firstRow = c.a.firstRow)
    (hheld : gp.held = c.a.windowRows) (hn : gp.numNtts = c.a.numNtts)
    (hnw : NoWrap c.a.w (8 * (c.a.windowRows * c.a.numNtts))) (src : Source) (batch : Nat) :
    ∀ (cs : List Claim) {V : Buf} {d : DataMem}, c.WinAt V d →
      c.WinAt (runClaims (loopEff (ownEff (gatheredOwnOf gp batch) fun f p ↦ gatheredG gp src f p)) cs V)
        (runClaims (gatheredEff gp src batch c.a.w) cs d)
  | [], _, _, h => h
  | cl :: cs, V, d, h => by
    refine Call.winAt_gathered hok hfr hheld hn hnw src batch cs ?_
    show c.WinAt _ (writeWin d c.a.w gp.numNtts gp.firstRow gp.held _)
    rw [hn, hfr, hheld]
    exact (Call.winAt_writeWin hnw d _).of_eq (loopEff_congr hok hfr hheld src batch cl h.winEq)

end

end

end ProverX64V3Clmul.Ntt.Transform
