module

public import X86.Pilot.LayoutBuildShChk
public import X86.Pilot.LayoutBuildFlCols
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Code.F.New_call_f142c997
public import X86.Sym
public import X86.Pilot.FillCounts

/-!
# `cpu::layout::build`: the bytecode counters' dispatch family

`dispatch(len, New_call_11, &closure)` (`parallel::fill(windows[3], |i| gpow[bytecode_count[i]])`, the closure at frame
264 `(&(&gpow, &trace), ptr, 1, len, len)`, the captures at 432) as a family `cnF`: stack 16; inputs every byte of data
memory at the dispatch entry outside the dispatch's window, the registry and window 3's slots; range `s..e`'s outputs
its slots (`cnOut`); its result each slot `g_pow` at its count. `CnTab`: what the precondition's `TP` gives for it.
`CnD`: what the dispatch entry knows. `cn_pre`: `FillCounts.Pre` in a task's view.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- Window 3's slots `s..e` (`BYTECODE_FINAL_COUNTERS`). -/
noncomputable def cnOut (m : MachineData) (B : Bufs) (s e : Nat) (p : BitVec 64) : Prop :=
  InRange (wptr m B 3 + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) p

/-- **What the counters' tasks need of the entry**: window 3 within the counts, each count below `g_powers`' count,
the counts' bytes data memory outside the window and the registry, apart from the execution's header, the task's
label below `2^32`. -/
structure CnTab (D : Nat) (m : MachineData) : Prop where
  len : wl m 3 ≤ bcL m
  idx : ∀ i < wl m 3, bc m i < gpn m
  ro : ∀ p, InRange (bcP m) (4 * bcL m) p →
    (m.dmem.get? p).isSome ∧ ¬InRange (W D m) (wN D + 8) p ∧ ¬InRange base size p
  nw : NoWrap (bcP m) (4 * bcL m)
  hE : Apart (execP m) 248 (bcP m) (4 * bcL m)
  lab : (Labels.label X86.Code.F.New_call_10801be7.sym).toBitVec.toNat < 2 ^ 32

/-- **The counters' dispatch family.** -/
noncomputable def cnF (D : Nat) (m : MachineData) (B : Bufs) : Family where
  S := 16
  ro := fun d p => (d.dmem.get? p).isSome ∧ ¬InRange (stackWin (D + 16) d) (D + 16 + 8) p ∧
    ¬InRange base size p ∧
    ¬cnOut m B 0 (wl m 3) p
  out := fun _ s e p => cnOut m B s e p
  post := fun _ s e _ m1' => ∀ t, s ≤ t → t < e →
    word m1'.dmem (wptr m B 3 + BitVec.ofNat 64 (8 * t)) = gp m (bc m t)

/-- The closure's and the captures' words at the counters' dispatch. -/
noncomputable def LCn (m : MachineData) : List (Nat × BitVec 64) :=
  [(264, F m + BitVec.ofNat 64 432), (280, 1#64), (288, BitVec.ofNat 64 (wl m 3)),
    (296, BitVec.ofNat 64 (wl m 3)), (432, F m + BitVec.ofNat 64 368), (440, execP m + 56#64)]

/-- **What the counters' dispatch entry knows**: RSP the frame's base less 8, the closure at frame 264, `len`
tasks, `New_call_11`, the frame's words, the slots' pointer at 272, `BodyF`, the counts' facts. -/
structure CnD (D : Nat) (V : Vals) (m : MachineData) (B : Bufs) (d : MachineData) : Prop where
  rsp : rspOf d = B0 m
  data : dataOf d = F m + BitVec.ofNat 64 264
  nn : nOf d = wl m 3
  call : callOf d = Labels.label X86.Code.F.New_call_10801be7.sym
  fw : WordsAt d.dmem (F m) (fws m B ++ LCn m)
  c272 : wl m 3 ≠ 0 → word d.dmem (F m + BitVec.ofNat 64 272) = wptr m B 3
  bd : BodyF D V m B d
  tab : CnTab D m

/-! ## Window 3 -/

omit [AllocModel] [XHostV] in
/-- Column 3's window is in `q`. -/
theorem win3 (m : MachineData) : winOf m 3 = .q (wpos0 (nv m) (ncol m) 3) (wlen0 (nv m) 3) := by
  unfold winOf win
  split
  · rename_i hc
    exfalso
    unfold outCol at hc
    omega
  · split
    · rename_i hc
      exfalso
      obtain ⟨k, -, hk⟩ := hc
      unfold kBase at hk
      omega
    · split
      · rename_i hc
        exact absurd hc (by decide)
      · rfl

omit [AllocModel] [XHostV] in
theorem wl3 (m : MachineData) : wl m 3 = wlen0 (nv m) 3 := by
  unfold wl
  rw [win3]

omit [AllocModel] [XHostV] in
theorem wptr3 (m : MachineData) (B : Bufs) :
    wptr m B 3 = B.Q + BitVec.ofNat 64 (8 * wpos0 (nv m) (ncol m) 3) := by
  unfold wptr
  rw [win3]

/-- Window 3's slots: inside `q`, fresh at the entry, apart from the registry. -/
theorem cn_q {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {d : MachineData} (hb : BodyF D V m B d) {s e : Nat} (he : e ≤ wl m 3) {p : BitVec 64}
    (hp : cnOut m B s e p) :
    InRange B.Q (8 * qn m) p ∧ m.dmem.get? p = none ∧ ¬InRange base size p ∧ (d.dmem.get? p).isSome := by
  have hw := win_in_q h (c := 3) (by rw [h.ck.nc]; decide) (win3 m)
  rw [← wl3] at hw
  have qs := h.ck.qSz
  have qO := hb.own (B.Q, 8 * qn m) (by simp [Bufs.listF])
  have hn : 8 * (e - s) ≠ 0 := by intro h0; unfold cnOut InRange at hp; omega
  have q0 : 8 * qn m ≠ 0 := by omega
  obtain ⟨-, -, qm, qnw, qg, -⟩ := qO.2 q0
  unfold cnOut at hp
  rw [wptr3, addr_add] at hp
  have hin : InRange B.Q (8 * qn m) p := inSub qnw (by omega) hp
  exact ⟨hin, qO.none hin, fun hx => apX qg qnw base_nw hin hx, mapAt qm hin⟩

/-! ## A task's view -/

section
variable {D : Nat} {TP : MachineData → Prop} {V : Vals} {m d m1 : MachineData} {B : Bufs} {s e : Nat}

/-- A byte of data memory at the entry, at or above the frame's base or outside the window, off the registry, is an
input. -/
theorem cn_ro (h : Pre D TP m) (hD : CnD D V m B d) {p : BitVec 64} (hs : (m.dmem.get? p).isSome)
    (hw : (F m).toNat ≤ p.toNat ∨ ¬InRange (W D m) (wN D + 8) p) (hg : ¬InRange base size p) :
    (cnF D m B).ro d p := by
  have hk := hD.bd.cf.kept
  obtain ⟨-, -, wIn, -, -⟩ := dwin h hD.rsp hk (S := 16) (by decide)
  refine ⟨hk p hs, fun hx => ?_, hg, fun ho => ?_⟩
  · obtain ⟨h1, -, h3⟩ := wIn p hx
    rcases hw with hw | hw
    · omega
    · exact hw h1
  · have := (cn_q h hD.bd (Nat.le_refl _) ho).2.1
    rw [this] at hs
    exact absurd hs (by decide)

/-- A frame byte is an input. -/
theorem cn_roF (h : Pre D TP m) (hD : CnD D V m B d) {o : Nat} (ho : o < 744) :
    (cnF D m B).ro d (F m + BitVec.ofNat 64 o) := by
  have hN := nums h
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have e : F m + BitVec.ofNat 64 o = B0 m + BitVec.ofNat 64 (o + 8) := by rw [f_b0]
  have hin : InRange (B0 m) 760 (F m + BitVec.ofNat 64 o) := by rw [e]; exact inRange_self b0n (by omega)
  refine cn_ro h hD (mapAt b0m hin) (.inl ?_) fun hx => apX b0g b0n base_nw hin hx
  have hf := hN.f
  have top := hN.top
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

end

end

end

end X86.Pilot.LayoutBuild
