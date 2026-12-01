module

public import X86.Auto.ViewSpec
public import X86.Auto.ViewAt
public import X86.Pilot.RoundPolySpec

/-!
# `ProverState::add_round_poly` (`Add_round_poly_7884dce4`): the contract as views

`add_round_poly(&mut self, coeffs, eq)` (`crates/fiat_shamir_prover/src/transcript.rs:98`): `add_scalar(c)` for each
coefficient but the fixed one (`!eq`), then `grind(0)`. `self` in RDI, `coeffs` at RSI, its length in RDX, `eq` in CL.
`PreV`: the stack (`add_scalar`'s and `grind`'s windows with the allocator's, the return slot included), `self`'s 256
bytes (the Fiat-Shamir state, then the stream's header) and the stream's block owned, `coeffs` read-only, apart;
the round constants' bytes and places (apart from the others and the registry); the classic facts (aligned, no
challenge held, at most four scalars pending, the stream a vector, its
length bound). `PostV` is the classic postcondition (`RoundPoly.Post`: the state `observeAll` of the sent scalars, the
stream the entry's with them pushed, its block reallocated, the effects outside `Fr`). `PreV.toClassic`: `PreV` gives
`RoundPoly.Pre`.
-/

namespace X86.Auto.ARP

open X86 X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr X86.Auto.V
open X86.Pilot.RoundPoly (selfOf xsP nOf vOf lenM capM ptrM blkM eqOf t0)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- The owned cells: the stack with the return slot, `self`, the stream's block. -/
def own (m : MachineData) : List Rng := [(W 648 m, stack + 656), (selfOf m, 256), (ptrM m, blkM m)]

/-- The read-only cells: the coefficients. -/
def ro (m : MachineData) : List Rng := [(xsP m, 16 * nOf m)]

/-- **The precondition as views.** -/
structure PreV (m : MachineData) : Prop where
  sep : Sep m.dmem (own m) (ro m)
  sp : stack + 648 ≤ (rspOf m).toNat
  df : m.df = false
  al : (rspOf m).toNat % 16 = 8
  ground : word m.dmem (selfOf m) = 0
  n4 : (t0 m).n ≤ 4
  vec : VecAt m.dmem (vOf m) 16
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  rcS : Apart (tbl rcL) 192 (selfOf m) 256
  rcW : Apart (tbl rcL) 192 (W 648 m) (stack + 656)
  rcG : Apart (tbl rcL) 192 base size
  rcB : capM m ≠ 0 → Apart (tbl rcL) 192 (ptrM m) (capM m * 16)
  fit : lenM m + nOf m < 2 ^ 58
  eq1 : eqOf m ≤ 1
  n1 : 0 < nOf m

/-- **The postcondition**: the classic one. -/
abbrev PostV (m m' : MachineData) : Prop := RoundPoly.Post m m'

omit [XHost] [AllocModel] in
theorem blk_eq {m : MachineData} (h : capM m ≠ 0) : blkM m = capM m * 16 := by
  unfold blkM capM at *
  unfold blkAt
  simp [h]

theorem PreV.toClassic {m : MachineData} (h : PreV m) : RoundPoly.Pre m := by
  have hS := h.sep
  have c0 := hS.cell (c := (W 648 m, stack + 656)) (by simp [own])
  have c1 := hS.cell (c := (selfOf m, 256)) (by simp [own])
  have c2 := hS.cell (c := (xsP m, 16 * nOf m)) (by simp [ro])
  have hn := h.n1
  have hSW : Apart (selfOf m) 256 (W 648 m) (stack + 656) :=
    (hS.ap_own (i := 1) (j := 0) rfl rfl (by decide)).apart (by omega) (by omega)
  have hB : ∀ {y : Rng}, capM m ≠ 0 → Ap (ptrM m, blkM m) y → 0 < y.2 →
      Apart (ptrM m) (capM m * 16) y.1 y.2 :=
    fun hc h1 h2 => by
    have := h1.apart (by dsimp only; rw [blk_eq hc]; omega) h2
    rwa [blk_eq hc] at this
  have hBW : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (W 648 m) (stack + 656) := fun hc =>
    hB hc (hS.ap_own (i := 2) (j := 0) rfl rfl (by decide)) (by dsimp only; omega)
  have hBS : capM m ≠ 0 → Apart (ptrM m) (capM m * 16) (selfOf m) 256 := fun hc =>
    hB hc (hS.ap_own (i := 2) (j := 1) rfl rfl (by decide)) (by dsimp only; omega)
  have hRO : ∀ {x : Rng} {y : Rng}, x ∈ own m → y ∈ ro m → 0 < x.2 → 0 < y.2 → Apart y.1 y.2 x.1 x.2 :=
    fun hx hy h1 h2 => hS.apart_ro hx hy h1 h2
  have hRB : ∀ {y : Rng}, y ∈ ro m → 0 < y.2 → capM m ≠ 0 → Apart y.1 y.2 (ptrM m) (capM m * 16) :=
    fun hy h2 hc => by
    have := hRO (x := (ptrM m, blkM m)) (by simp [own]) hy (by dsimp only; rw [blk_eq hc]; omega) h2
    rwa [blk_eq hc] at this
  have hcW : (W 648 m, stack + 656) ∈ own m := by simp [own]
  have hcS : (selfOf m, 256) ∈ own m := by simp [own]
  have hx : (xsP m, 16 * nOf m) ∈ ro m := by simp [ro]
  exact ⟨⟨h.sp, c0.1, c0.2.1, c0.2.2, h.df⟩, h.al, h.ground, h.n4, c1.1, c1.2.1, c1.2.2, hSW, h.vec, hBW, hBS,
    h.rcAt, h.rcNw, h.rcS, h.rcW, h.rcG, h.rcB, c2.1, c2.2.1, hRO hcS hx (by dsimp only; omega) (by dsimp only; omega),
    hRO hcW hx (by dsimp only; omega) (by dsimp only; omega), c2.2.2, fun hc => hRB hx (by dsimp only; omega) hc,
    h.fit, h.eq1, h.n1⟩

end

end

end X86.Auto.ARP
