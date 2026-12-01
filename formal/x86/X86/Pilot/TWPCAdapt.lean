module

public import X86.Pilot.TWPCIx

/-!
# `write_pairs`' task semantics from `pair_values`: `Adapt D X`

At every `pair_values` call `New_call_6` makes for chunk `i` (`CallAt X m i c`), the call is the canonical call
(`Same c (c0 m i)`: its arguments, the inputs' bytes), its frame is `Frame`, so `pair_values`' precondition holds
(`pre_of`); its result words are `X.val m i` (`V_same`, `V_good`) and its rows `X.rows m i` (`RowsOk_same`).
-/

namespace X86.Pilot.TWPC

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PairValuesModel
open X86.Pilot.TWP (nC rowA rowN len nums)
open X86.Pilot.NC6TWP (rL CallAt)

@[expose] public section

variable [AllocModel] [XHostV] {D : Nat} {m c : MachineData} {i : Nat}

omit [AllocModel] in
theorem inRo {i : Nat} (hR : Req (c0 m i)) {o : BitVec 64 × Nat} (ho : o ∈ objs (c0 m i)) {k : Nat}
    (hk : k < o.2) : InRange o.1 o.2 (o.1 + BitVec.ofNat 64 k) :=
  inR hk (by have := (hR.ok o ho).2; unfold NoWrap at this; omega)

omit [AllocModel] in
theorem inObjs_of {i : Nat} (hR : Req (c0 m i)) {o : BitVec 64 × Nat} (ho : o ∈ objs (c0 m i)) {k : Nat}
    (hk : k < o.2) : InObjs (c0 m i) (o.1 + BitVec.ofNat 64 k) :=
  ⟨o, ho, inRo hR ho hk⟩

/-- **The call is the canonical call.** -/
theorem same_of (h : TWP.Pre D X m) (hi : i < nC m) (hc : CallAt X m i c) : Same c (c0 m i) :=
  ⟨hc.rsi, hc.rdx, hc.rcx, hc.r8, hc.r9, fun _ ho _ hk =>
    hc.same _ (.inr ⟨i, hi, inObjs_of (h.req.2.2.1 i hi) ho hk⟩)⟩

/-- **The call's frame.** -/
theorem frame_of (h : TWP.Pre D X m) (hi : i < nC m) (hc : CallAt X m i c) : Frame c (c0 m i) := by
  have hN := nums h
  have oN := hN.oN
  have c1 := hN.c1
  have c2 := hN.c2
  have l60 := hN.l60
  have hR := h.req.2.2.1 i hi
  have hiL : 3200 * i < len m := by
    have : i < nC m := hi
    unfold nC at this
    omega
  have hrA : (rowA m i).toNat = (TWP.outP m).toNat + 51200 * i := toNat_add_ofNat _ _ (by omega)
  have hrl : 16 * rL m i ≤ 16 * len m - 51200 * i := by unfold rL; omega
  have hrow : ∀ p, InRange (rowsP (c0 m i)) (16 * rowsN (c0 m i)) p → InRange (TWP.outP m) (16 * len m) p :=
    fun p hp => TWP.rows_out oN (by rw [NC6TWP.rL_rowN, ← c0_rowsN]; exact hp)
  refine ⟨hc.sp, hc.kMap, hc.kNw, hc.rdi, by rw [c0_rowsN]; exact hc.rMap, ?_, ?_,
    fun p hp => hc.kOut p (by rw [← c0_rowsN]; exact hp), fun o ho p hp => ?_, hc.df⟩
  · rw [c0_rowsN, c0_rowsP]
    unfold NoWrap
    omega
  · rw [c0_rowsN]
    unfold rL
    omega
  · have hro : X.ro m p := .inr ⟨i, hi, o, ho, hp⟩
    exact ⟨hc.kRo p hro, fun hw => (h.ro p hro).2.2 (hrow p hw)⟩

/-- **`X` is `pair_values` at every call `New_call_6` makes.** -/
theorem adapt (D : Nat) : NC6TWP.Adapt D X where
  S := rfl
  eqNw := fun _ h => h.req.1
  eqRo := fun _ _ _ hp => .inl hp
  reg := fun _ h => h.req.2.2.2
  eqLen := fun _ h => h.req.2.1
  pv := by
    intro m h i hi c hc
    have hR := h.req.2.2.1 i hi
    have hS := same_of h hi hc
    have hF := frame_of h hi hc
    refine ⟨pre_of hS hR hF, fun r hr => ?_⟩
    obtain ⟨hv, hrows, hfr, hsv⟩ := hr
    have hR0 : RowsOk (c0 m i) r.dmem := RowsOk_same hS hR hrows
    have hO : outP c = rspOf c + BitVec.ofNat 64 184 := hc.rdi
    have kN := hF.kN
    have kw := hF.kNw
    have sp := hF.sp
    unfold NoWrap at kw
    have hG : Good (c0 m i) r.dmem := ⟨hR0, fun k hk => hsv.2.1 _ (hF.rMap k hk), fun o ho k hk => by
      refine (hfr _ fun hw => ?_).trans (hS.mem o ho k hk)
      obtain ⟨hk1, hk2⟩ := hF.ro o ho _ (inRo hR ho hk)
      rcases hw with hw | hw | hw
      · rw [hO] at hw
        exact hk1 (Frame.out_in hF hw)
      · rw [e_rowsP hS, e_rowsN hS] at hw
        exact hk2 hw
      · unfold Wb at hw
        unfold InRange at hw hk1
        omega⟩
    refine ⟨fun j hj => ?_, fun _ => hR0⟩
    have hw := hv (j / 4) (by omega) (j % 4) (by omega)
    rw [hO, ← add_ofNat_add, show 184 + (32 * (j / 4) + 8 * (j % 4)) = 184 + 8 * j by omega] at hw
    rw [hw, val_eq hR hG, V_same hS hR _ (by omega) (by decide), V_same hS hR _ (by omega) (by decide)]
    unfold eqW
    rw [show 8 + 8 * 0 = 8 from rfl, show 8 + 8 * 1 = 16 from rfl, hc.e0, hc.e1]

end

end X86.Pilot.TWPC
