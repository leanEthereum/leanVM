module

public import X86.Auto.PSVKit

/-!
# `ProverState::add_scalar` (`Add_scalar_364b598d`): the contract as views

`add_scalar(&mut self, s)`: the transcript absorbs `s` (`ProverTr.absorb` with tag one), then `s` is pushed on the
stream (`grow_one` may reallocate its block). `PreV t xs`: `self` holding `t` and the stream `xs` as views over the
stack window (`absorb`'s and `grow_one`'s, the return slot included) and `self`'s 256 bytes, the round constants
read-only. `PostV t xs`: `self` holding `absorb t s` and `xs ++ [s]` (`PSAt`), the stream's move writing `self`'s last
232 bytes and the window below the return slot (`VecMov`), the callee-saved registers and DF kept. Both bridged from
the kept classic contract (`AddScalar.Pre`/`Post`): no new walk.
-/

namespace X86.Auto.AddScalarV

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V
open X86.Pilot.AddScalar (selfOf c0Of c1Of vOf)
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The owned cells: the stack window with the return slot, `self`. -/
def own (m : MachineData) : List Rng := [(W 384 m, stack + 384 + 8), (selfOf m, 256)]

/-- The read-only cells: the round constants. -/
def ro : List Rng := [(tbl rcL, 192)]

/-- The cells the call writes: `self`'s last 232 bytes, the window below the return slot. -/
def F (m : MachineData) : List Rng := [(selfOf m + BitVec.ofNat 64 24, 232), (W 384 m, stack + 384)]

/-- **The precondition as views.** -/
structure PreV (t : T) (xs : List (List (BitVec 64))) (m : MachineData) : Prop where
  ps : PSV m.dmem (own m) ro (selfOf m) t xs
  sp : stack + 384 ≤ (rspOf m).toNat
  df : m.df = false
  al : (rspOf m).toNat % 16 = 8
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  fit : xs.length < 2 ^ 58

/-- **The postcondition as views.** -/
structure PostV (t : T) (xs : List (List (BitVec 64))) (m m' : MachineData) : Prop where
  ps : PSAt m'.dmem (selfOf m) (absorb t (c0Of m) (c1Of m) 1) (xs ++ [[c0Of m, c1Of m]])
  mov : VecMov m.dmem m'.dmem (vOf m) 16 (F m)
  regs : ∀ r, calleeSaved r = true → reg m' r = reg m r
  df : m'.df = m.df

variable {t : T} {xs : List (List (BitVec 64))} {m m' : MachineData}

theorem PreV.toClassic (h : PreV t xs m) : AddScalar.Pre m := by
  have hV := h.ps
  have hS := hV.sepO
  have cW := hS.cell (c := (W 384 m, stack + 384 + 8)) (by simp [own])
  have cS := hS.cell (c := (selfOf m, 256)) (by simp [own])
  have cR := hS.cell (c := (tbl rcL, 192)) (by simp [ro])
  have hSW : Apart (selfOf m) 256 (W 384 m) (stack + 384 + 8) :=
    (hS.ap_own (i := 1) (j := 0) rfl rfl (by decide)).apart (by dsimp only; omega) (by dsimp only; omega)
  have hRS := hS.apart_ro (x := (selfOf m, 256)) (y := (tbl rcL, 192)) (by simp [own]) (by simp [ro])
    (by dsimp only; omega) (by dsimp only; omega)
  have hRW := hS.apart_ro (x := (W 384 m, stack + 384 + 8)) (y := (tbl rcL, 192)) (by simp [own]) (by simp [ro])
    (by dsimp only; omega) (by dsimp only; omega)
  have hBW : capAt m.dmem (vOf m) ≠ 0 → Apart (ptrAt m.dmem (vOf m)) (capAt m.dmem (vOf m) * 16) (W 384 m)
      (stack + 384 + 8) := fun hc0 =>
    ((hV.blkAp (c := (W 384 m, stack + 384 + 8)) (by simp [own]) hc0).apart (by dsimp only; omega)
      (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by decide))).symm
  have hBS : capAt m.dmem (vOf m) ≠ 0 → Apart (ptrAt m.dmem (vOf m)) (capAt m.dmem (vOf m) * 16) (selfOf m) 256 :=
    fun hc0 => ((hV.blkAp (c := (selfOf m, 256)) (by simp [own]) hc0).apart (by dsimp only; omega)
      (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by decide))).symm
  have hn := hV.ps.n4
  have hl := hV.ps.len
  have hfit := h.fit
  refine ⟨⟨h.sp, cW.1, cW.2.1, cW.2.2, h.df⟩, h.al, hV.ps.ground, ?_, cS.1, cS.2.1, cS.2.2,
    by unfold Apart at hSW ⊢; omega, hV.ps.vec, fun hc => ?_, fun hc => (hBS hc).mono (Nat.le_refl _) (by decide),
    h.rcAt, cR.2.1, hRS.mono (Nat.le_refl _) (by dsimp only; omega), by unfold Apart at hRW ⊢; omega, fun he => ?_⟩
  · show (word m.dmem (selfOf m + BitVec.ofNat 64 224)).toNat ≤ 5
    rw [hV.ps.tr.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · have := hBW hc
    show Apart (ptrAt m.dmem (vOf m)) (capAt m.dmem (vOf m) * 16) (W 384 m) (stack + 392)
    unfold Apart at this ⊢
    omega
  · have h4 : GrowAmortized.minNZ 16 = 4 := by decide
    have he' : lenAt m.dmem (vOf m) = capAt m.dmem (vOf m) := he
    have hl' : lenAt m.dmem (vOf m) = xs.length := hl
    show ncap 16 (capAt m.dmem (vOf m)) * 16 ≤ 2 ^ 63 - 8
    unfold ncap
    rw [h4, ← he', hl']
    omega

/-- The stream's move across `add_scalar`, from its classic postcondition. -/
theorem movOf (h : PreV t xs m) (hq : AddScalar.Post m m') : VecMov m.dmem m'.dmem (vOf m) 16 (F m) := by
  obtain ⟨-, -, hV2, hel2, hR, hF, hS⟩ := hq
  have hl1 : lenAt m'.dmem (vOf m) = xs.length + 1 := by
    have := congrArg List.length hel2
    simp only [elems, AddScalar.xsOf, List.length_map, List.length_range, List.length_append,
      List.length_singleton] at this
    rw [this, ← h.ps.ps.len]
    rfl
  have hc2 : capAt m'.dmem (vOf m) ≠ 0 := by have := hV2.le; omega
  have hnew : ∀ a, InRange (ptrAt m'.dmem (vOf m)) (capAt m'.dmem (vOf m) * 16) a →
      InBlk m.dmem (vOf m) 16 a ∨ m.dmem.get? a = none := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := in_off_eq (c := (_, _)) ha
    by_cases ho : InRange (AddScalar.ptrM m) (AddScalar.blkM m) (ptrAt m'.dmem (vOf m) + BitVec.ofNat 64 i)
    · exact .inl (inBlk_iff.mpr ho)
    · exact .inr (hR.1 i hi ho)
  refine ⟨hF.mono fun a ha => ?_, fun a ha => ?_, fun a hb hs => hS.2.1 a (fun h => hb (inBlk_iff.mpr h)) hs,
    fun q hs hb => hR.2.2 q (fun h0 he => hb (inBlk_iff.mpr ?_)) (fun he => ?_)⟩
  · rcases ha with ha | ha | ha | ha | ha
    · exact .inr (.inl ⟨(selfOf m + BitVec.ofNat 64 24, 232), List.mem_cons_self .., ha⟩)
    · exact .inl (inBlk_iff.mpr ha)
    · rcases hnew a ha with h' | h'
      · exact .inl h'
      · exact .inr (.inr (.inr h'))
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inl ⟨(W 384 m, stack + 384), by simp [F], ha⟩)
  · unfold InBlk blkCells at ha
    simp only [hc2, ↓reduceIte, List.mem_singleton, exists_eq_left] at ha
    exact hnew a ha
  · rw [he]
    show (ptrAt m.dmem (vOf m) - ptrAt m.dmem (vOf m)).toNat < blkAt m.dmem (vOf m) 16
    rw [BitVec.sub_self]
    exact Nat.pos_of_ne_zero h0
  · have hp : 0 < capAt m'.dmem (vOf m) * 16 := Nat.mul_pos (Nat.pos_of_ne_zero hc2) (by decide)
    have hin : InRange (ptrAt m'.dmem (vOf m)) (capAt m'.dmem (vOf m) * 16) q := by
      rw [he]
      unfold InRange
      rw [BitVec.sub_self]
      exact hp
    rcases hnew q hin with h' | h'
    · exact hb h'
    · rw [h'] at hs
      cases hs

theorem postV (h : PreV t xs m) (hq : AddScalar.Post m m') : PostV t xs m m' := by
  have hm := movOf h hq
  have hV := h.ps
  have hg := hV.groundOf (iS := 1) rfl hm (I := [0])
    (.cons ⟨_, rfl, ⟨Nat.le_refl _, by dsimp only; omega⟩⟩ .nil) (by decide)
  have hit : RustStd.items (RustStd.Dec.words 2) m'.dmem (vS (selfOf m)) = xs ++ [[c0Of m, c1Of m]] := by
    have e1 := hq.2.2.2.1
    have e2 : AddScalar.xsOf m = xs := by
      unfold AddScalar.xsOf AddScalar.ptrM AddScalar.lenM
      rw [← RustStd.itemsAt_words]
      exact hV.ps.it
    rw [e2] at e1
    exact (RustStd.itemsAt_words _ _ _ _).trans e1
  exact ⟨⟨hg, addScalar_tAt hV.ps.tr hV.ps.n4 hq, absorb_n hV.ps.n4, hq.2.2.1, hit⟩, hm, hq.2.2.2.2.2.2.1,
    hq.2.2.2.2.2.2.2.2⟩

/-- **The precondition from a caller's views**: the window inside its owned cell `iW`, `self` its state's cell `iS`,
the round constants inside its read-only cell `jR`. -/
theorem preOf {own' ro' : List Rng} {s : BitVec 64} (hV : PSV m.dmem own' ro' s t xs) (hs : reg m .rdi = s)
    {iW iS jR : Nat} (hW : WIn own' iW (W 384 m, stack + 384 + 8)) (hT : own'[iS]? = some (s, 256)) (hne : iW ≠ iS)
    (hR : WIn ro' jR (tbl rcL, 192)) (hsp : stack + 384 ≤ (rspOf m).toNat) (hdf : m.df = false)
    (hal : (rspOf m).toNat % 16 = 8) (hrc : BytesAt m.dmem (tbl rcL) rcBytes) (hfit : xs.length < 2 ^ 58) :
    PreV t xs m := by
  have e : selfOf m = s := hs
  refine ⟨?_, hsp, hdf, hal, hrc, hfit⟩
  unfold own
  rw [e]
  exact hV.sub (I := [iW, iS]) (J := [jR]) (by simp [hne]) (.cons hW (.cons ⟨_, hT, wi_refl _⟩ .nil)) (.cons hR .nil)

omit [XHostV] in
/-- **The postcondition in a caller's views**: the state one scalar further, the stream's move (the window inside
the caller's owned cell `iW`). -/
theorem postOf {own' ro' : List Rng} {s : BitVec 64} (hV : PSV m.dmem own' ro' s t xs) (hs : reg m .rdi = s)
    (hq : PostV t xs m m') {iW iS : Nat} (hW : WIn own' iW (W 384 m, stack + 384))
    (hT : own'[iS]? = some (s, 256)) :
    PSV m'.dmem own' ro' s (absorb t (reg m .rsi) (reg m .rdx) 1) (xs ++ [[reg m .rsi, reg m .rdx]]) ∧
      VecMov m.dmem m'.dmem (vS s) 16 [(s + BitVec.ofNat 64 24, 232), (W 384 m, stack + 384)] := by
  have e : selfOf m = s := hs
  have hm := hq.mov
  unfold F vOf at hm
  rw [e] at hm
  have hat := hq.ps
  rw [e] at hat
  have hnw := (hV.cell (List.mem_append_left _ (List.mem_of_getElem? hT))).2.1
  exact ⟨(hV.call hat hm (I := [iS, iW]) (.cons ⟨_, hT, wi_off hnw (by decide) (by decide)⟩ (.cons hW .nil))).1, hm⟩

omit [XHostV] in
/-- **`add_scalar` as a call that may free outer bytes** (`At2H.callOJ`'s effect): `self`'s last 232 bytes and the
stream's block at the call in the outer ranges `J` or not data memory there, its other writes its window. -/
theorem PostV.effJ {J : List (BitVec 64 × Nat)} (hq : PostV t xs m m') {s : BitVec 64} (hs : reg m .rdi = s)
    (hJ : ∀ a, InBlk m.dmem (vS s) 16 a ∨ (∃ c ∈ [(s + BitVec.ofNat 64 24, 232)], In c a) →
      m.dmem.get? a = none ∨ InOuter J a) :
    SameOutside m.dmem m'.dmem (fun a => InRange (rspOf m - BitVec.ofNat 64 (stack + 384)) (stack + 384) a ∨
        InRange base size a ∨ m.dmem.get? a = none ∨ InOuter J a) ∧
      (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧
      (∀ a, ¬ InOuter J a → (m.dmem.get? a).isSome → (m'.dmem.get? a).isSome) ∧ m'.df = m.df := by
  have e : selfOf m = s := hs
  have hm := hq.mov
  unfold F vOf at hm
  rw [e] at hm
  obtain ⟨h1, h2⟩ := VecMov.outer (F := [(s + BitVec.ofNat 64 24, 232)]) (W := (W 384 m, stack + 384)) hm hJ
  exact ⟨h1, hq.regs, h2, hq.df⟩

end

end

end X86.Auto.AddScalarV
