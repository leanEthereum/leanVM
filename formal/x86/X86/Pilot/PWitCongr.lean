module

public import X86.Pilot.PWitPut1

/-!
# `put_witness`'s precondition through writes in the window

`pre_congr`: a machine with `put_witness`'s argument registers and RSP, its data memory changed only in the window,
meets the precondition when the first does (a caller's frame writes, a tail call's pops). `post_congr`: the
postcondition against the first machine then.
-/

namespace X86.Pilot.PWit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Pilot.Put X86.Pilot.PBits X86.Pilot.PWitWalks

@[expose] public section

/-- `put_witness`'s argument registers and RSP agree. -/
structure SameArgs (m m' : MachineData) : Prop where
  rdi : reg m' .rdi = reg m .rdi
  rsi : reg m' .rsi = reg m .rsi
  rdx : reg m' .rdx = reg m .rdx
  rcx : reg m' .rcx = reg m .rcx
  r8 : reg m' .r8 = reg m .r8
  r9 : reg m' .r9 = reg m .r9
  rsp : rspOf m' = rspOf m
  df : m'.df = m.df

variable [AllocModel]

omit [AllocModel] in
theorem putsF_congr {f g : Nat → Nat × W2} {mw : MemW} {n : Nat} (h : ∀ k < n, f k = g k) :
    putsF f mw n = putsF g mw n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [putsF, ih fun k hk => h k (by omega), h n (by omega)]

section
variable {m m' : MachineData}

theorem winN_eq (ha : SameArgs m m') : WinN N m' = WinN N m := by funext q; unfold WinN W; rw [ha.rsp]

theorem rd_congr (hM : MemAt N m (MOf m)) (ha : SameArgs m m') (hf : SameOutside m.dmem m'.dmem (WinN N m))
    {x : BitVec 64} {n : Nat} (h : Rd m x n) : Rd m' x n :=
  ⟨rd_map hM h hf, h.2.1, by unfold W; rw [ha.rsp]; exact h.2.2⟩

theorem memEff0 (hM : MemAt N m (MOf m)) (hf : SameOutside m.dmem m'.dmem (WinN N m)) (hk : Kept m.dmem m'.dmem) :
    MemEff m.dmem m'.dmem (MOf m) (WinN N m) (memOf m.dmem (MOf m)) :=
  hM.walk hM.refl hf (fun _ h => h) hk

theorem kp_congr (hM : MemAt N m (MOf m)) (ha : SameArgs m m') (hf : SameOutside m.dmem m'.dmem (WinN N m))
    (hk : Kept m.dmem m'.dmem) {x : BitVec 64} {n : Nat} (h : Kp m x n) : Kp m' x n := by
  refine ⟨rd_congr hM ha hf h.1, by unfold MOf; rw [ha.rdi]; exact h.2.1, h.2.2.1, fun q hq hin => ?_⟩
  obtain ⟨-, n2, n3, -, -⟩ := kp_q hM h hq
  have hin' : InMem m'.dmem (MOf m) q := by unfold MOf at hin ⊢; rwa [ha.rdi] at hin
  rcases (effOf (memEff0 hM hf hk)).inMem hin' with h' | h'
  · exact n2 h'
  · rw [h'] at n3; exact absurd n3 (by decide)

/-- **The precondition's stream facts carry over.** -/
theorem fits_congr (hM : MemAt N m (MOf m)) (ha : SameArgs m m') (hf : SameOutside m.dmem m'.dmem (WinN N m))
    (hk : Kept m.dmem m'.dmem) {i : Nat} (h : Fits m i) : Fits m' i := by
  have eA : AOf m' = AOf m := ha.rsi
  have e2 : nP m' = nP m := ha.rdx
  have e3 : nL m' = nL m := ha.rcx
  have e4 : bOf m' = bOf m := by unfold bOf; rw [ha.r8]
  have e5 : lOf m' = lOf m := by unfold lOf; rw [ha.r9]
  have eM : MOf m' = MOf m := ha.rdi
  have hA := h.adv
  have exP : xP m' = xP m := by unfold xP; rw [eA]; exact rd_word hM hA hf (by decide)
  have exL : xL m' = xL m := by unfold xL; rw [eA]; exact rd_word hM hA hf (by decide)
  have ewP : wP m' = wP m := by unfold wP; rw [eA]; exact rd_word hM hA hf (by decide)
  have ewL : wL m' = wL m := by unfold wL; rw [eA]; exact rd_word hM hA hf (by decide)
  have eent : ∀ i', ent m' i' = ent m i' := fun i' => by unfold ent; rw [ewP]
  have eN : ∀ i' ≤ i, nameP m' i' = nameP m i' ∧ nameL m' i' = nameL m i' ∧ eP m' i' = eP m i' ∧
      eL m' i' = eL m i' := fun i' hi' => by
    have hW := ent_rd h hi'
    unfold nameP nameL eP eL
    rw [eent]
    exact ⟨rd_word hM hW hf (by decide), rd_word hM hW hf (by decide),
      rd_word hM hW hf (by decide), rd_word hM hW hf (by decide)⟩
  have eNE : ∀ i' ≤ i, (NameEq m' i' ↔ NameEq m i') := fun i' hi' => by
    obtain ⟨n1, n2, -, -⟩ := eN i' hi'
    unfold NameEq
    rw [n1, n2, e2, e3]
    by_cases hl : nameL m i' = nL m
    · by_cases hz : 0 < (nL m).toNat
      · obtain ⟨hN, -⟩ := h.names i' hi' hl hz
        have hT := h.tgt hz
        refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => ?_
        rw [rd_wordN hM hN hf (by omega), rd_wordN hM hT hf (by omega)]
      · exact and_congr_right fun _ => ⟨fun _ j hj => absurd hj (by omega), fun _ j hj => absurd hj (by omega)⟩
    · exact ⟨fun h' => absurd h'.1 hl, fun h' => absurd h'.1 hl⟩
  have eslot : slot m' i = slot m i := by unfold slot; rw [exP]
  have ecnt : cnt m' i = cnt m i := by
    unfold cnt; rw [eslot]; simpa using rd_word hM h.sl.1 hf (o := 0) (by decide)
  have eee : ee m' i = ee m i := by unfold ee; rw [ecnt, (eN i (Nat.le_refl i)).2.2.1]
  have edP : dP m' i = dP m i := by unfold dP; rw [eee]; exact rd_word hM h.en hf (by decide)
  have edL : dL m' i = dL m i := by unfold dL; rw [eee]; exact rd_word hM h.en hf (by decide)
  have evA : ∀ k, vA m' i k = vA m i k := fun k => by unfold vA; rw [edP]
  have efOf : ∀ k < lOf m, fOf m' i k = fOf m i k := fun k hk' => by
    have hV := val_rd h hk'
    unfold fOf
    rw [e4, evA]
    simp only [Prod.mk.injEq, true_and]
    exact ⟨by simpa using rd_word hM hV hf (o := 0) (by decide), rd_word hM hV hf (by decide)⟩
  have eMem : memOf m'.dmem (MOf m') = memOf m.dmem (MOf m) := by rw [eM]; exact (memEff0 hM hf hk).dec
  have ent_i := eN i (Nat.le_refl i)
  refine ⟨⟨by rw [ewL]; exact h.found.1, (eNE i (Nat.le_refl i)).mpr h.found.2.1, fun i' hi' hn =>
      h.found.2.2 i' hi' ((eNE i' (by omega)).mp hn)⟩, by rw [eA]; exact rd_congr hM ha hf hA,
    by rw [ewP, ewL]; exact rd_congr hM ha hf h.wit, by rw [ewP, ewL]; exact h.wlt,
    by rw [eA, ewP, ewL]; exact h.aw, fun i' hi' hl hz => ?_, fun hz => ?_, by rw [exL]; exact h.xlt,
    by rw [ecnt, ent_i.2.2.2]; exact h.clt, by rw [edL, e5]; exact h.dl, by rw [eslot]; exact kp_congr hM ha hf hk h.sl,
    by rw [eee]; exact rd_congr hM ha hf h.en, fun hz => ?_, by rw [eslot, eA]; exact h.sa,
    by rw [eslot, eent]; exact h.sw, by rw [eslot, eee]; exact h.se, fun hz => ?_, by rw [eA, eee]; exact h.ae,
    by rw [eent, eee]; exact h.we, ?_⟩
  · obtain ⟨n1, n2, -, -⟩ := eN i' hi'
    rw [n2, e3] at hl
    rw [e3] at hz ⊢
    obtain ⟨hN, hNT⟩ := h.names i' hi' hl hz
    rw [n1, e2]
    exact ⟨rd_congr hM ha hf hN, hNT⟩
  · rw [e3] at hz ⊢
    rw [e2]
    exact rd_congr hM ha hf (h.tgt hz)
  · rw [e5] at hz ⊢
    rw [edP]
    exact kp_congr hM ha hf hk (h.data hz)
  · rw [e5] at hz ⊢
    rw [eslot, edP]
    exact h.sd hz
  · unfold R0
    rw [eMem, e5, putsF_congr (g := fOf m i) efOf]
    exact h.ok

/-- **The precondition carries over.** -/
theorem pre_congr (ha : SameArgs m m') (hf : SameOutside m.dmem m'.dmem (WinN N m)) (hk : Kept m.dmem m'.dmem)
    (hpre : Pre m) : Pre m' := by
  have hM := hpre.mem
  have he := memEff0 hM hf hk
  obtain ⟨i, hfi⟩ := hpre.fits
  have hr : rspOf m' = rspOf m - BitVec.ofNat 64 0 := by rw [ha.rsp]; simp
  refine ⟨?_, i, fits_congr hM ha hf hk hfi⟩
  have e : MOf m' = MOf m := ha.rdi
  rw [e]
  exact hM.sub he ha.df hr (by omega) (by decide)

/-- The counter, its value and the run, the same. -/
theorem run_congr (hM : MemAt N m (MOf m)) (ha : SameArgs m m') (hf : SameOutside m.dmem m'.dmem (WinN N m))
    (hk : Kept m.dmem m'.dmem) {i : Nat} (h : Fits m i) :
    slot m' i = slot m i ∧ cnt m' i = cnt m i ∧ R0 m' i = R0 m i := by
  have eA : AOf m' = AOf m := ha.rsi
  have e4 : bOf m' = bOf m := by unfold bOf; rw [ha.r8]
  have e5 : lOf m' = lOf m := by unfold lOf; rw [ha.r9]
  have eM : MOf m' = MOf m := ha.rdi
  have exP : xP m' = xP m := by unfold xP; rw [eA]; exact rd_word hM h.adv hf (by decide)
  have ewP : wP m' = wP m := by unfold wP; rw [eA]; exact rd_word hM h.adv hf (by decide)
  have hW := ent_rd h (Nat.le_refl i)
  have eeP : eP m' i = eP m i := by unfold eP ent; rw [ewP]; exact rd_word hM hW hf (by decide)
  have eslot : slot m' i = slot m i := by unfold slot; rw [exP]
  have ecnt : cnt m' i = cnt m i := by
    unfold cnt; rw [eslot]; simpa using rd_word hM h.sl.1 hf (o := 0) (by decide)
  have eee : ee m' i = ee m i := by unfold ee; rw [ecnt, eeP]
  have edP : dP m' i = dP m i := by unfold dP; rw [eee]; exact rd_word hM h.en hf (by decide)
  have efOf : ∀ k < lOf m, fOf m' i k = fOf m i k := fun k hk' => by
    have hV := val_rd h hk'
    unfold fOf
    rw [e4, show vA m' i k = vA m i k by unfold vA; rw [edP]]
    simp only [Prod.mk.injEq, true_and]
    exact ⟨by simpa using rd_word hM hV hf (o := 0) (by decide), rd_word hM hV hf (by decide)⟩
  have eMem : memOf m'.dmem (MOf m') = memOf m.dmem (MOf m) := by rw [eM]; exact (memEff0 hM hf hk).dec
  refine ⟨eslot, ecnt, ?_⟩
  unfold R0
  rw [eMem, e5, putsF_congr (g := fOf m i) efOf]

/-- **The postcondition against the first machine.** -/
theorem post_congr (ha : SameArgs m m') (hf : SameOutside m.dmem m'.dmem (WinN N m)) (hk : Kept m.dmem m'.dmem)
    (hpre : Pre m) {d : MachineData} (hP : Post m' d) : ∀ i, Found m i → ∀ mw, R0 m i = some mw →
      reg d .rax = 0 ∧ MemEff m.dmem d.dmem (MOf m) (X m i) mw ∧ word d.dmem (slot m i) = cnt m i + 1#64 := by
  intro i hi mw hmw
  have hM := hpre.mem
  obtain ⟨i0, hfi⟩ := hpre.fits
  obtain rfl := found_unique hfi.found hi
  obtain ⟨es, ec, er⟩ := run_congr hM ha hf hk hfi
  obtain ⟨h1, h2, h3⟩ := hP.1 i0 (fits_congr hM ha hf hk hfi).found mw (by rw [er]; exact hmw)
  have eX : X m' i0 = X m i0 := by unfold X; rw [winN_eq ha, es]
  have eM : MOf m' = MOf m := ha.rdi
  rw [eX, eM] at h2
  rw [es, ec] at h3
  exact ⟨h1, memEff_trans (monoX hM (memEff0 hM hf hk) (fun q h => .inl h)) h2 fun _ h => h, h3⟩

end

end

end X86.Pilot.PWit
