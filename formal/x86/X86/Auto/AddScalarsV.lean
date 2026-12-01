module

public import X86.Auto.PSVKit
public import X86.Pilot.AddScalarsDefs

/-!
# `ProverState::add_scalars` (`Add_scalars_7c6020c4`): the contract as views

`add_scalars(&mut self, xs)`: `add_scalar(x)` for each `x` of `xs`. `PreV t ys`: `self` holding `t` and the stream
`ys` as views over the stack window (`add_scalar`'s, the return slot included) and `self`'s 256 bytes, `xs` and the
round constants read-only; `xs` not empty. `PostV t ys`: `self` holding `observeAll t xs` and `ys ++ xs` (`PSAt`),
the stream's move writing `self`'s last 232 bytes and the window below the return slot (`VecMov`), the callee-saved
registers and DF kept. Both bridged from the kept classic contract (`AddScalars.Pre`/`Post`): no new walk.
-/

namespace X86.Auto.AddScalarsV

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V
open X86.Pilot.AddScalars (selfOf xsP nOf vOf xsOf)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The owned cells: the stack window with the return slot, `self`. -/
def own (m : MachineData) : List Rng := [(W 416 m, stack + 416 + 8), (selfOf m, 256)]

/-- The read-only cells: the scalars, the round constants. -/
def ro (m : MachineData) : List Rng := [(xsP m, 16 * nOf m), (tbl rcL, 192)]

/-- The cells the call writes: `self`'s last 232 bytes, the window below the return slot. -/
def F (m : MachineData) : List Rng := [(selfOf m + BitVec.ofNat 64 24, 232), (W 416 m, stack + 416)]

/-- **The precondition as views.** -/
structure PreV (t : T) (ys : List (List (BitVec 64))) (m : MachineData) : Prop where
  ps : PSV m.dmem (own m) (ro m) (selfOf m) t ys
  sp : stack + 416 ≤ (rspOf m).toNat
  df : m.df = false
  al : (rspOf m).toNat % 16 = 8
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  fit : ys.length + nOf m < 2 ^ 58
  n1 : 0 < nOf m

/-- **The postcondition as views.** -/
structure PostV (t : T) (ys : List (List (BitVec 64))) (m m' : MachineData) : Prop where
  ps : PSAt m'.dmem (selfOf m) (observeAll t (xsOf m)) (ys ++ xsOf m)
  mov : VecMov m.dmem m'.dmem (vOf m) 16 (F m)
  regs : ∀ r, calleeSaved r = true → reg m' r = reg m r
  df : m'.df = m.df

variable {t : T} {ys : List (List (BitVec 64))} {m m' : MachineData}

theorem PreV.toClassic (h : PreV t ys m) : AddScalars.Pre m := by
  have hV := h.ps
  have hS := hV.sepO
  have cW := hS.cell (c := (W 416 m, stack + 416 + 8)) (by simp [own])
  have cS := hS.cell (c := (selfOf m, 256)) (by simp [own])
  have cX := hS.cell (c := (xsP m, 16 * nOf m)) (by simp [ro])
  have cR := hS.cell (c := (tbl rcL, 192)) (by simp [ro])
  have hn := hV.ps.n4
  have hl := hV.ps.len
  have hfit := h.fit
  have hSW : Apart (selfOf m) 256 (W 416 m) (stack + 416 + 8) :=
    (hS.ap_own (i := 1) (j := 0) rfl rfl (by decide)).apart (by dsimp only; omega) (by dsimp only; omega)
  have hRO : ∀ {x y : Rng}, x ∈ own m → y ∈ ro m → 0 < x.2 → 0 < y.2 → Apart y.1 y.2 x.1 x.2 :=
    fun hx hy h1 h2 => hS.apart_ro hx hy h1 h2
  have hB : ∀ {c : Rng}, c ∈ own m ++ ro m → 0 < c.2 → capAt m.dmem (vOf m) ≠ 0 →
      Apart (ptrAt m.dmem (vOf m)) (capAt m.dmem (vOf m) * 16) c.1 c.2 := fun hc h0 hc0 =>
    ((hV.blkAp hc hc0).apart h0 (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by decide))).symm
  have hn0 : 0 < 16 * nOf m := by have := h.n1; omega
  refine ⟨⟨h.sp, cW.1, cW.2.1, cW.2.2, h.df⟩, h.al, hV.ps.ground, ?_, cS.1, cS.2.1, cS.2.2,
    by unfold Apart at hSW ⊢; omega, hV.ps.vec, fun hc => ?_,
    fun hc => hB (c := (selfOf m, 256)) (by simp [own]) (by dsimp only; omega) hc, h.rcAt, cR.2.1,
    hRO (x := (selfOf m, 256)) (y := (tbl rcL, 192)) (by simp [own]) (by simp [ro]) (by dsimp only; omega)
      (by dsimp only; omega),
    by have := hRO (x := (W 416 m, stack + 416 + 8)) (y := (tbl rcL, 192)) (by simp [own]) (by simp [ro])
         (by dsimp only; omega) (by dsimp only; omega); unfold Apart at this ⊢; omega,
    cR.2.2, fun hc => (hB (c := (tbl rcL, 192)) (by simp [ro]) (by dsimp only; omega) hc).symm, cX.1, cX.2.1,
    ?_, ?_, cX.2.2, fun hc => ?_, ?_⟩
  · show (word m.dmem (selfOf m + BitVec.ofNat 64 224)).toNat ≤ 4
    rw [hV.ps.tr.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hn
  · have := hB (c := (W 416 m, stack + 416 + 8)) (by simp [own]) (by dsimp only; omega) hc
    show Apart (ptrAt m.dmem (vOf m)) (capAt m.dmem (vOf m) * 16) (W 416 m) (stack + 424)
    unfold Apart at this ⊢
    omega
  · exact hRO (x := (selfOf m, 256)) (y := (xsP m, 16 * nOf m)) (by simp [own]) (by simp [ro])
      (by dsimp only; omega) hn0
  · have := hRO (x := (W 416 m, stack + 416 + 8)) (y := (xsP m, 16 * nOf m)) (by simp [own]) (by simp [ro])
      (by dsimp only; omega) hn0
    unfold Apart at this ⊢
    omega
  · exact (hB (c := (xsP m, 16 * nOf m)) (by simp [ro]) hn0 hc).symm
  · have hl' : lenAt m.dmem (vOf m) = ys.length := hl
    show lenAt m.dmem (vOf m) + nOf m < 2 ^ 58
    omega

theorem postV (h : PreV t ys m) (hq : AddScalars.Post m m') : PostV t ys m m' := by
  have hV := h.ps
  obtain ⟨htr, hV2, hl2, hel2, hold, hlive, hfr, hS⟩ := hq
  have hm : VecMov m.dmem m'.dmem (vOf m) 16 (F m) := by
    refine VecMov.ofOld hold hlive (hfr.mono fun a h => ?_) hS.2.1
    rcases h with h | h | h | h | h
    · exact .inl ⟨_, List.mem_cons_self .., h⟩
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inl ⟨(W 416 m, stack + 416), by simp [F], h⟩
    · exact .inr (.inr (.inr h))
  have hg := hV.groundOf (iS := 1) rfl hm (I := [0])
    (.cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ .nil) (by decide)
  have hit : RustStd.items (RustStd.Dec.words 2) m'.dmem (vS (selfOf m)) = ys ++ xsOf m := by
    have e2 : AddScalars.ysOf m = ys := by
      unfold AddScalars.ysOf AddScalars.ptrM AddScalars.lenM
      rw [← RustStd.itemsAt_words]
      exact hV.ps.it
    rw [e2] at hel2
    unfold RustStd.items
    rw [show lenAt m'.dmem (vS (selfOf m)) = _ from hl2]
    exact (RustStd.itemsAt_words _ _ _ _).trans hel2
  have hn := hV.ps.n4
  exact ⟨⟨hg, TAt.teq htr (observeAll_teq (teq_tOf hV.ps.tr (by omega)) _), observeAll_n hn _, hV2, hit⟩, hm, hS.1,
    hS.2.2⟩

end

end

end X86.Auto.AddScalarsV
