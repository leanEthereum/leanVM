module

public import X86.Pilot.STHLvPost
public import X86.Pilot.STPackedSpec
public import X86.Pilot.NewCall0XPacked

/-!
# `push_packed` on the streams: the ranges

From `NewCall0XPacked.Pre` at `m`, the ranges `Hints::push`'s precondition separates at a machine `m1` it is called in
(`STPacked.KP`): `G`, data memory apart from the window and the registry (the hints' header and blocks, the name);
the entry's header in the window; the entry's block `p`, fresh; the window below `Hints::push`'s return address;
the registry. `kat_kb`: data memory apart from the window and the registry is kept to `m1`.
-/

namespace X86.Pilot.STHLv

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush X86.Pilot.STKAt X86.Pilot.NewCall0XPacked

@[expose] public section

variable [AllocModel]

/-- Data memory, not wrapping, apart from `push_packed`'s window and the registry. -/
def G (m : MachineData) (x : BitVec 64 × Nat) : Prop :=
  x.2 ≠ 0 → Mapped m.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧ Apart x.1 x.2 (MallocKit.W KW m) (stack + KW + 8) ∧
    Apart x.1 x.2 base size

omit [AllocModel] in
theorem kw : KW = 392 := rfl

/-- The entry's header. -/
def eA (m : MachineData) : BitVec 64 := R 64 m + BitVec.ofNat 64 8

section
variable {hs : List Strm} {m m1 : MachineData} {p : BitVec 64}

/-- **Kept to a machine `Hints::push` is called in**: data memory apart from the registry and the window. -/
theorem kat_kb {fr eo : Nat} {w0 w1 : BitVec 64} (hk : KAt fr eo m m1 p w0 w1) (hs : Stk (fr + 328) m)
    {a : BitVec 64} {n : Nat} (hM : Mapped m.dmem a n) (hN : NoWrap a n) (hG : Apart a n base size)
    (hW : Apart a n (MallocKit.W (fr + 328) m) (stack + (fr + 328) + 8)) : KB m.dmem m1.dmem a n := fun t ht => by
  refine hk.fr _ fun hx => ?_
  rcases hx with hx | hx | hx
  · exact RustAlloc.not_fresh hk.fresh (hM t ht) hx
  · exact not_inRange_of_apart hG hN base_nw ht hx
  · exact not_inRange_of_apart (hW.mono (Nat.le_refl _) (by omega)) hN (hs.wNw.mono (by omega)) ht hx

/-- A fresh block apart from data memory. -/
theorem sr_fresh {d d' : DataMem} {n : Nat} (hF : Fresh d d' p n) {x : BitVec 64 × Nat}
    (hx : x.2 ≠ 0 → Mapped d x.1 x.2 ∧ NoWrap x.1 x.2) : SR x (p, n) := fun h0 hn => by
  obtain ⟨hM, hN⟩ := hx h0
  refine apart_of_out hN (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero hn) fun i hi hin => ?_
  have := mapped_in hM hin
  rw [hF.2.1 i hi] at this
  exact absurd this (by decide)

/-- The hints' header and blocks. -/
theorem g_hR (hsz : 0 < size) (h : Pre hs m) : ∀ x ∈ hR m hs, G m x := fun x hx h0 => by
  refine ⟨?_, h.bNw x hx h0, h.bW x hx h0, h.bG x hx h0 (by omega)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h.hMap.1
  · exact (blks_own h.hints x hx h0).1

/-- The name. -/
theorem g_nm (hsz : 0 < size) (h : Pre hs m) : G m (reg m .rsi, (reg m .rdx).toNat) := fun h0 =>
  ⟨h.nMap.1, h.nMap.2, h.nW h0, h.nG h0 (by omega)⟩

/-- The window and the entry's header as numbers. -/
theorem geoE (h : Pre hs m) : (MallocKit.W KW m).toNat = (rspOf m).toNat - (stack + KW) ∧
    (eA m).toNat = (rspOf m).toNat - 56 ∧ stack + KW ≤ (rspOf m).toNat ∧
    (MallocKit.W KW m).toNat + (stack + KW + 8) ≤ 2 ^ 64 ∧
    ((MallocKit.W KW m).toNat + (stack + KW + 8) ≤ base.toNat ∨
      base.toNat + size ≤ (MallocKit.W KW m).toNat) := by
  have h0 := h.stk.sp
  have w0 := h.stk.wNw
  have wG := h.stk.wG
  have hKW := kw
  unfold NoWrap at w0
  unfold Apart at wG
  have hR : (R 64 m).toNat = (rspOf m).toNat - 64 := toNat_below (by omega)
  refine ⟨h.stk.nat.1, ?_, h0, w0, wG⟩
  unfold eA
  rw [toNat_add_ofNat _ _ (by omega), hR]
  omega

/-- The entry's header: data memory in the window, not wrapping. -/
theorem mapE (h : Pre hs m) : Mapped m.dmem (eA m) 24 ∧ NoWrap (eA m) 24 := by
  obtain ⟨hW, hE, h0, w0, -⟩ := geoE h
  have hKW := kw
  exact part_ok h.stk.wMap h.stk.wNw (Kept.refl _) (by omega) (by omega)

/-- The window below `Hints::push`'s return address. -/
theorem mapWn (h : Pre hs m) : Mapped m.dmem (MallocKit.W KW m) (stack + 328 + 8) ∧
    NoWrap (MallocKit.W KW m) (stack + 328 + 8) :=
  ⟨h.stk.wMap.mono (by rw [kw]; omega), h.stk.wNw.mono (by rw [kw]; omega)⟩

theorem sr_E (h : Pre hs m) {x : BitVec 64 × Nat} (hx : G m x) : SR x (eA m, 24) := fun h0 _ => by
  obtain ⟨-, -, a, -⟩ := hx h0
  obtain ⟨hW, hE, h0', w0, -⟩ := geoE h
  unfold Apart at a ⊢
  omega_only [a, hW, hE, h0', kw]

theorem sr_Wn {x : BitVec 64 × Nat} (hx : G m x) : SR x (MallocKit.W KW m, stack + 328 + 8) := fun h0 _ =>
  (hx h0).2.2.1.mono (Nat.le_refl _) (by rw [kw]; omega)

theorem sr_G {x : BitVec 64 × Nat} (hx : G m x) : SR x (base, size) := fun h0 _ => (hx h0).2.2.2

theorem sr_EWn (h : Pre hs m) : SR (eA m, 24) (MallocKit.W KW m, stack + 328 + 8) := fun _ _ => by
  obtain ⟨hW, hE, h0, -⟩ := geoE h
  unfold Apart
  omega_only [hW, hE, h0, kw]

theorem sr_EG (h : Pre hs m) : SR (eA m, 24) (base, size) := fun _ _ => by
  obtain ⟨hW, hE, h0, w0, wG⟩ := geoE h
  unfold Apart
  omega_only [hW, hE, h0, w0, wG, kw]

theorem sr_WnG (h : Pre hs m) : SR (MallocKit.W KW m, stack + 328 + 8) (base, size) := fun _ _ =>
  h.stk.wG.mono (by rw [kw]; omega) (Nat.le_refl _)

/-- **The separation `Hints::push`'s precondition asks**, at `m`'s addresses. -/
theorem sepL (hsz : 0 < size) (h : Pre hs m) (hF : Fresh m.dmem m1.dmem p 16) :
    Sep (((reg m .rdi, 24) :: (eA m, 24) :: (reg m .rsi, (reg m .rdx).toNat) :: (p, 16) ::
      hBlksOf m.dmem (reg m .rdi) hs) ++ [(MallocKit.W KW m, stack + 328 + 8), (base, size)]) := by
  have gR := g_hR hsz h
  have gN := g_nm hsz h
  have gH : ∀ x ∈ hBlksOf m.dmem (reg m .rdi) hs, G m x := fun x hx => gR x (List.mem_cons_of_mem _ hx)
  have gM : ∀ {x : BitVec 64 × Nat}, G m x → x.2 ≠ 0 → Mapped m.dmem x.1 x.2 ∧ NoWrap x.1 x.2 :=
    fun hx h0 => ⟨(hx h0).1, (hx h0).2.1⟩
  obtain ⟨sH, sR⟩ := sep_cons.mp h.sep
  have nB : ∀ x ∈ hR m hs, SR (reg m .rsi, (reg m .rdx).toNat) x := fun x hx h1 h2 => h.nB h1 x hx h2
  have pW : SR (p, 16) (MallocKit.W KW m, stack + 328 + 8) := (sr_fresh hF fun _ => mapWn h).symm
  have pG : SR (p, 16) (base, size) := fun _ _ => hF.2.2.2
  refine List.pairwise_append.mpr ⟨?_, sep_cons.mpr ⟨fun y hy => ?_, List.pairwise_singleton _ _⟩, ?_⟩
  · refine sep_cons.mpr ⟨fun y hy => ?_, sep_cons.mpr ⟨fun y hy => ?_, sep_cons.mpr ⟨fun y hy => ?_,
      sep_cons.mpr ⟨fun y hy => (sr_fresh hF (gM (gH y hy))).symm, sR⟩⟩⟩⟩
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | rfl | hy
      · exact sr_E h (gR _ List.mem_cons_self)
      · exact (nB _ List.mem_cons_self).symm
      · exact sr_fresh hF (gM (gR _ List.mem_cons_self))
      · exact sH y hy
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact (sr_E h gN).symm
      · exact sr_fresh hF fun _ => mapE h
      · exact (sr_E h (gH y hy)).symm
    · simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact sr_fresh hF (gM gN)
      · exact nB y (List.mem_cons_of_mem _ hy)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    exact sr_WnG h
  · intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | rfl | hx <;> rcases hy with rfl | rfl
    · exact sr_Wn (gR _ List.mem_cons_self)
    · exact sr_G (gR _ List.mem_cons_self)
    · exact sr_EWn h
    · exact sr_EG h
    · exact sr_Wn gN
    · exact sr_G gN
    · exact pW
    · exact pG
    · exact sr_Wn (gH x hx)
    · exact sr_G (gH x hx)

end

end

end X86.Pilot.STHLv
