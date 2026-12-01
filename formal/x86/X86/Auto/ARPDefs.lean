module

public import X86.Auto.ViewSpec
public import X86.Auto.ViewAt
public import X86.Auto.AddScalarV
public import X86.Pilot.RoundPolySpec

/-!
# `ProverState::add_round_poly` (`Add_round_poly_7884dce4`): the contract as views

`add_round_poly(&mut self, coeffs, eq)` (`crates/fiat_shamir_prover/src/transcript.rs:98`): `add_scalar(c)` for each
coefficient but the fixed one (`!eq`), then `grind(grinding_bits(len - 1 + eq))`, which this binary's four callers
(constant lengths 3 and 4) let LLVM fold to `grind(0)`, the `len >= 2` assert gone: the contract is the binary's, for
any length, with no grind. `self` in RDI, `coeffs` at RSI, its length in RDX, `eq` in CL.
`PreV`: `self` holding the transcript `t0` and the stream `ys0` as views (`PSV`) over the stack (`add_scalar`'s and
`grind`'s windows with the allocator's, the return slot included) and `self`'s 256 bytes, `coeffs` and the round
constants read-only; at most four scalars pending, the stream's length bound. `PostV`: `self` holding the transcript
`observeAll` of the sent coefficients (`doneL`) and the stream with them pushed (`PSAt`), the stream's move writing
`self`'s last 232 bytes and the stack below the return slot (`VecMov`), the callee-saved registers and DF kept.
-/

namespace X86.Auto.ARP

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr X86.Auto.V
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf eqOf t0 doneL)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The owned cells: the stack with the return slot, `self`. -/
def own (m : MachineData) : List Rng := [(W 648 m, stack + 656), (selfOf m, 256)]

/-- The read-only cells: the coefficients, the round constants. -/
def ro (m : MachineData) : List Rng := [(xsP m, 16 * nOf m), (tbl rcL, 192)]

/-- The stream at the entry. -/
def ys0 (m : MachineData) : List (List (BitVec 64)) := RustStd.items (RustStd.Dec.words 2) m.dmem (vOf m)

/-- What the function writes besides the stream's block: `self`'s last 232 bytes, the stack below the return slot. -/
def Fw (m : MachineData) : List Rng := [(selfOf m + BitVec.ofNat 64 24, 232), (W 648 m, stack + 648)]

/-- **The precondition as views.** -/
structure PreV (m : MachineData) : Prop where
  ps : PSV m.dmem (own m) (ro m) (selfOf m) (t0 m) (ys0 m)
  sp : stack + 648 ≤ (rspOf m).toNat
  df : m.df = false
  al : (rspOf m).toNat % 16 = 8
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  fit : (ys0 m).length + nOf m < 2 ^ 58
  eq1 : eqOf m ≤ 1
  n1 : 0 < nOf m

/-- **The postcondition as views.** -/
structure PostV (m m' : MachineData) : Prop where
  ps : PSAt m'.dmem (selfOf m) (observeAll (t0 m) (doneL m (nOf m))) (ys0 m ++ doneL m (nOf m))
  mov : VecMov m.dmem m'.dmem (vOf m) 16 (Fw m)
  regs : ∀ r, calleeSaved r = true → reg m' r = reg m r
  df : m'.df = m.df

/-- The numbers the views give. -/
theorem geoV {m : MachineData} (hv : PreV m) : RoundPoly.Geo m := by
  have hS := hv.ps.sepO
  have cW := hS.cell (c := (W 648 m, stack + 656)) (by simp [own])
  have cS := hS.cell (c := (selfOf m, 256)) (by simp [own])
  have cX := hS.cell (c := (xsP m, 16 * nOf m)) (by simp [ro])
  have cR := hS.cell (c := (tbl rcL, 192)) (by simp [ro])
  have hn := hv.n1
  have h0 := hv.sp
  have sW : Apart (selfOf m) 256 (W 648 m) (stack + 656) :=
    (hS.ap_own (i := 1) (j := 0) rfl rfl (by decide)).apart (by dsimp only; omega) (by dsimp only; omega)
  have xS : Apart (xsP m) (16 * nOf m) (selfOf m) 256 := hS.apart_ro (x := (selfOf m, 256))
    (y := (xsP m, 16 * nOf m)) (by simp [own]) (by simp [ro]) (by dsimp only; omega) (by dsimp only; omega)
  have xW : Apart (xsP m) (16 * nOf m) (W 648 m) (stack + 656) := hS.apart_ro (x := (W 648 m, stack + 656))
    (y := (xsP m, 16 * nOf m)) (by simp [own]) (by simp [ro]) (by dsimp only; omega) (by dsimp only; omega)
  have rS : Apart (tbl rcL) 192 (selfOf m) 256 := hS.apart_ro (x := (selfOf m, 256)) (y := (tbl rcL, 192))
    (by simp [own]) (by simp [ro]) (by dsimp only; omega) (by dsimp only; omega)
  have rW : Apart (tbl rcL) 192 (W 648 m) (stack + 656) := hS.apart_ro (x := (W 648 m, stack + 656))
    (y := (tbl rcL, 192)) (by simp [own]) (by simp [ro]) (by dsimp only; omega) (by dsimp only; omega)
  have w0 : NoWrap (W 648 m) (stack + 656) := cW.2.1
  have wG : Apart (W 648 m) (stack + 656) base size := cW.2.2
  have s0 : NoWrap (selfOf m) 256 := cS.2.1
  have sG : Apart (selfOf m) 256 base size := cS.2.2
  have x0 : NoWrap (xsP m) (16 * nOf m) := cX.2.1
  have xG : Apart (xsP m) (16 * nOf m) base size := cX.2.2
  have r0 : NoWrap (tbl rcL) 192 := cR.2.1
  have rG : Apart (tbl rcL) 192 base size := cR.2.2
  have b0 := base_nw
  unfold NoWrap at w0 s0 x0 r0 b0
  unfold Apart at sW xS xW rS rW wG sG xG rG
  refine ⟨toNat_below h0, h0, w0, wG, b0, s0, sW, sG, x0, xS, xW, xG, r0, rS, rW, rG, ?_,
    toNat_below (by omega_only [h0])⟩
  unfold vOf
  rw [toNat_add_ofNat _ _ (by omega_only [s0])]

end

end

end X86.Auto.ARP
