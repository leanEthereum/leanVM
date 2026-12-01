module

public import X86.Auto.RoundDefs
public import X86.Pilot.RoundEntry
public import X86.Pilot.RoundEval

/-!
# `Sumcheck::round`: the views' precondition gives the classic one (`Round.Pre`)

The numbers and the callees' tables' apartness come from the classic kit; here the separation of the cells gives
every field of `Round.Pre`, as `SampleV.PreV.toClassic` does for `sample`.
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ProverTr
  X86.Auto.V
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {m : MachineData}

theorem PreV.toClassic (h : PreV m) : Round.Pre m := by
  have hV := h.ps
  have hS := hV.sepO
  have cW := hS.cell (c := (W 760 m, stack + 792)) (by simp [own])
  have cP := hS.cell (c := (psOf m, 256)) (by simp [own])
  have cQ := hS.cell (c := (selfOf m, 40)) (by simp [own])
  have cO := hS.cell (c := (oneP m, 24)) (by simp [ro])
  have cR := hS.cell (c := (tbl rcL, 192)) (by simp [ro])
  have cM := hS.cell (c := (FieldMul.tableAddr, 16)) (by simp [ro])
  have cG := hS.cell (c := (F128Inv.G, 16)) (by simp [ro])
  have cT := hS.cell (c := (X86.Pilot.F64Inv.T, 128)) (by simp [ro])
  have apO : ∀ {i j : Nat} {x y : Rng}, (own m)[i]? = some x → (own m)[j]? = some y → i ≠ j → 0 < x.2 → 0 < y.2 →
      Apart x.1 x.2 y.1 y.2 := fun hi hj hij h1 h2 => (hS.ap_own hi hj hij).apart h1 h2
  have apR : ∀ {x y : Rng}, x ∈ own m → y ∈ ro m → 0 < x.2 → 0 < y.2 → Apart y.1 y.2 x.1 x.2 :=
    fun hx hy h1 h2 => hS.apart_ro hx hy h1 h2
  have bl : ∀ {c : Rng}, c ∈ own m ++ ro m → 0 < c.2 → capAt m.dmem (vS (psOf m)) ≠ 0 →
      Apart c.1 c.2 (ptrAt m.dmem (vS (psOf m))) (capAt m.dmem (vS (psOf m)) * 16) := fun hc h1 h0 =>
    (hV.blkAp hc h0).apart h1 (by omega)
  have blp : capAt m.dmem (selfOf m) ≠ 0 →
      (ptrAt m.dmem (selfOf m), capAt m.dmem (selfOf m) * 16) ∈ own m := fun h0 => by unfold own blkCells; simp [h0]
  have hpt : capAt m.dmem (selfOf m) ≠ 0 → (own m)[3]? = some (ptrAt m.dmem (selfOf m),
      capAt m.dmem (selfOf m) * 16) := fun h0 => by unfold own blkCells; simp [h0]
  have hsl : (ys0 m).length = lenAt m.dmem (vS (psOf m)) := h.ps.ps.len.symm
  refine ⟨h.sp, cW.1, cW.2.1, cW.2.2, h.df, h.al, h.ps.ps.ground, h.ps.ps.n4, cP.1, cP.2.1, cP.2.2,
    apO (i := 1) (j := 0) rfl rfl (by decide) (by dsimp only; omega) (by dsimp only; omega), h.ps.ps.vec,
    fun h0 => bl (c := (W 760 m, stack + 792)) (by simp [own]) (by dsimp only; omega) h0 |>.symm,
    fun h0 => bl (c := (psOf m, 256)) (by simp [own]) (by dsimp only; omega) h0 |>.symm,
    by have := h.fitS; rw [hsl] at this; exact this, cQ.1, cQ.2.1, cQ.2.2,
    apO (i := 2) (j := 0) rfl rfl (by decide) (by dsimp only; omega) (by dsimp only; omega),
    apO (i := 2) (j := 1) rfl rfl (by decide) (by dsimp only; omega) (by dsimp only; omega),
    fun h0 => bl (c := (selfOf m, 40)) (by simp [own]) (by dsimp only; omega) h0, h.vecP,
    fun h0 => ?_, fun h0 => ?_, fun h0 => ?_, fun h0 h1 => ?_, h.fitP, cO.1, cO.2.1,
    apR (x := (W 760 m, stack + 792)) (y := (oneP m, 24)) (by simp [own]) (by simp [ro]) (by dsimp only; omega)
      (by dsimp only; omega),
    apR (x := (selfOf m, 40)) (y := (oneP m, 24)) (by simp [own]) (by simp [ro]) (by dsimp only; omega)
      (by dsimp only; omega),
    h.rcAt, cR.2.1, ?_, ?_, cR.2.2, fun h0 => ?_, cM.1, cM.2.1, h.fmA, ?_, h.fmV, ?_, cM.2.2, fun h0 => ?_,
    h.ivG, cG.2.1, h.ivGA, ?_, h.ivT, cT.2.1, ?_⟩
  · have h0' : capAt m.dmem (selfOf m) ≠ 0 := h0
    exact apO (i := 3) (j := 0) (hpt h0') rfl (by decide) (by dsimp only; omega) (by dsimp only; omega)
  · have h0' : capAt m.dmem (selfOf m) ≠ 0 := h0
    exact apO (i := 3) (j := 1) (hpt h0') rfl (by decide) (by dsimp only; omega) (by dsimp only; omega)
  · have h0' : capAt m.dmem (selfOf m) ≠ 0 := h0
    exact apO (i := 3) (j := 2) (hpt h0') rfl (by decide) (by dsimp only; omega) (by dsimp only; omega)
  · have h0' : capAt m.dmem (selfOf m) ≠ 0 := h0
    have h1' : capAt m.dmem (vS (psOf m)) ≠ 0 := h1
    exact bl (c := (ptrAt m.dmem (selfOf m), capAt m.dmem (selfOf m) * 16)) (by simp [blp h0'])
      (by dsimp only; omega) h1'
  · exact apR (x := (psOf m, 256)) (y := (tbl rcL, 192)) (by simp [own]) (by simp [ro]) (by dsimp only; omega)
      (by dsimp only; omega)
  · exact apR (x := (W 760 m, stack + 792)) (y := (tbl rcL, 192)) (by simp [own]) (by simp [ro])
      (by dsimp only; omega) (by dsimp only; omega)
  · exact bl (c := (tbl rcL, 192)) (by simp [ro]) (by dsimp only; omega) h0
  · exact apR (x := (W 760 m, stack + 792)) (y := (FieldMul.tableAddr, 16)) (by simp [own]) (by simp [ro])
      (by dsimp only; omega) (by dsimp only; omega)
  · exact apR (x := (psOf m, 256)) (y := (FieldMul.tableAddr, 16)) (by simp [own]) (by simp [ro])
      (by dsimp only; omega) (by dsimp only; omega)
  · exact bl (c := (FieldMul.tableAddr, 16)) (by simp [ro]) (by dsimp only; omega) h0
  · exact apR (x := (W 760 m, stack + 792)) (y := (F128Inv.G, 16)) (by simp [own]) (by simp [ro])
      (by dsimp only; omega) (by dsimp only; omega)
  · exact apR (x := (W 760 m, stack + 792)) (y := (X86.Pilot.F64Inv.T, 128)) (by simp [own]) (by simp [ro])
      (by dsimp only; omega) (by dsimp only; omega)

end

end

end X86.Auto.Rnd
