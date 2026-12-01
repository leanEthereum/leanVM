module

public import X86.Pilot.EqSumsDiv
public import X86.Code.F.Multilinear_eq_sums_30834eaa
public import X86.Sym
public import X86.Pilot.DispatchAlloc

/-!
# `multilinear::eq_sums`: `malloc` and `free` at the frame's call slot

`allocBase`: an allocator call's stack at RSP `B + 8`. `mallocCall`: `malloc(n)`'s nonnull block with `Fm` kept;
`freeCall`: `free(p)` of a block allocated since the entry with `Fm` kept. Both state the change as the block, `Lw`
and the registry.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel]

/-- An allocator call's window from RSP `B + 8` lies in `Lw`. -/
theorem win_lw {D : Nat} {m d : MachineData} (hs : Stk (fr D) m) (hsp : rspOf d = B m + n64 8) {q : BitVec 64}
    (h : InRange (win d) (stack + 8) q) : Lw D m q := by
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have w0 := hs.wNw
  unfold NoWrap at w0
  have hB8 : (B m + n64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hw : (win d).toNat = (B m).toNat + 8 - stack := by
    unfold win
    rw [hsp, toNat_below (by rw [hB8]; omega_only [hsp0, hB, fr_eq D]), hB8]
  unfold Lw
  rw [inRange_iff (by rw [hw]; omega_only [hsp0, hB, hr8, fr_eq D]), hw] at h
  rw [inRange_iff (by omega_only [w0])]
  omega_only [h, hW, hB, hsp0, fr_eq D]

/-- **An allocator call's stack** at RSP `B + 8`. -/
theorem allocBase {D : Nat} {m d : MachineData} (hs : Stk (fr D) m) (hsp : rspOf d = B m + n64 8)
    (hk : Kept m.dmem d.dmem) (hdf : d.df = false) : Base d := by
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have hB8 : (B m + n64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hw : (win d).toNat = (B m).toNat + 8 - stack := by
    unfold win
    rw [hsp, toNat_below (by rw [hB8]; omega_only [hsp0, hB, fr_eq D]), hB8]
  obtain ⟨hM, hN⟩ := win_part hs hk (b := win d) (n := stack + 8) (by rw [hw]; omega_only [hsp0, hW, hB, fr_eq D])
    (by rw [hw]; omega_only [hsp0, hB, fr_eq D])
  have gw := hs.wG
  unfold Apart at gw
  refine ⟨by rw [hsp, hB8]; omega_only [hsp0, hB, fr_eq D], hM, hN, ?_, hdf⟩
  unfold Apart
  rw [hw]
  omega_only [gw, hsp0, hW, hB, fr_eq D]

/-- A fresh block misses the frame's words. -/
theorem fresh_off {m : MachineData} {d d' : DataMem} {p : BitVec 64} {n : Nat} (hF : Fresh d d' p n)
    (hBm : Mapped d (B m) 336) {o : Nat} (ho : o + 8 ≤ 336) {i : Nat} (hi : i < 8) :
    ¬InRange p n (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun h => by
  have e := EqTab.fresh_none hF h
  have := hBm (o + i) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, e] at this
  exact absurd this (by decide)

end

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- Frame words through a change confined to `X`, `Lw` and the registry. -/
theorem frame_keep3 {D : Nat} {m : MachineData} (hs : Stk (fr D) m) {d d' : DataMem} (hk : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' (fun q => X q ∨ Lw D m q ∨ InRange base size q))
    {l : List (Nat × BitVec 64)} (hl : l.all (fun p => decide (16 ≤ p.1) && decide (p.1 + 8 ≤ 336)) = true)
    (hX : ∀ p ∈ l, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) (h : WordsAt d (B m) l) :
    WordsAt d' (B m) l :=
  frame_keep hs hk (X := X) (hf.mono fun q h => by
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))) hl hX h

omit [XHostV] in
/-- `Fm` through a call confined to a block `p` that was not data memory at the entry, `Lw` and the registry. -/
theorem fm_call {D : Nat} {m d d' : MachineData} (hs : Stk (fr D) m) (hfm : Fm D m d) {p : BitVec 64} {n : Nat}
    (hp : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none) (hn : 0 < n)
    (hf : SameOutside d.dmem d'.dmem (fun q => InRange p n q ∨ Lw D m q ∨ InRange base size q))
    (hk : ∀ q, (m.dmem.get? q).isSome → (d'.dmem.get? q).isSome) (hdf : d'.df = d.df)
    (hl : ∀ q, q ≠ p → (m.dmem.get? q).isSome → live d'.dmem q = live d.dmem q) : Fm D m d' := by
  have hBm := frameM hs (Kept.refl m.dmem)
  have pin : ∀ q, InRange p n q → m.dmem.get? q = none := fun q h => by
    obtain ⟨i, hi, rfl⟩ := X86.Pilot.DispatchAlloc.inRange_rep h
    exact hp i hi
  refine ⟨⟨frame_keep3 hs hfm.cf.kept hf (by simp [ws]) (fun w hw j hj h => ?_) hfm.cf.words,
    hdf.trans hfm.cf.df, hk⟩, (hfm.fr.trans hf).mono fun q h => ?_, fun q hq => ?_⟩
  · have ho : w.1 + 8 ≤ 336 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have := hBm.1 (w.1 + j) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, pin _ h] at this
    exact absurd this (by decide)
  · rcases h with h | h | h | h
    · exact h
    · exact .inr (.inr (pin q h))
    · exact .inl (lw_fx hs h)
    · exact .inr (.inl h)
  · have hne : q ≠ p := fun e => by
      have := hp 0 hn
      rw [BitVec.add_zero, ← e] at this
      rw [this] at hq
      exact absurd hq (by decide)
    rw [hl q hne hq]
    exact hfm.lvo q hq

/-- **A call of `malloc(n)`** at RSP `B + 8`, `n` positive. -/
theorem mallocCall {D k i : Nat} {env : Env} (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    {m : MachineData} (hpre : Pre D m) {st : MachineState} (hpc : Stop.Ok env k st (.call "malloc" i))
    (hfm : Fm D m st.data) (hsp : rspOf st.data = B m + n64 8) {n : Nat} (hdi : (reg st.data .rdi).toNat = n)
    (hn : 0 < n) {R : MachineState → Prop}
    (cont : ∀ st' (p : BitVec 64), st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + n64 16 →
      Fm D m st'.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → reg st'.data .rax = p →
      p ≠ 0 → p.toNat % 16 = 0 → Fresh st.data.dmem st'.data.dmem p n →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange p n q ∨ Lw D m q ∨ InRange base size q) →
      live st'.data.dmem p = some n → (∀ q, q ≠ p → live st'.data.dmem q = live st.data.dmem q) →
      Kept st.data.dmem st'.data.dmem → Eventually stepX R st') : Eventually stepX R st := by
  have hs := hpre.stk
  have hk := hfm.cf.kept
  refine call_leaf hpc hmal (allocBase hs hsp hk (hfm.cf.df.trans hs.df)) fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hF, hal, hadd, hfr⟩ := hok h0
  rw [hdi] at hF hadd hfr
  have hfr' : SameOutside st.data.dmem st2.data.dmem
      (fun q => InRange (reg st2.data .rax) n q ∨ Lw D m q ∨ InRange base size q) := hfr.mono fun q h => by
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl (win_lw hs hsp (h.mono (by omega))))
  have hfm2 : Fm D m st2.data := fm_call hs hfm (fun j hj => none_of_kept hk (hF.2.1 j hj)) hn hfr'
    (fun q hq => hsv.2.1 q (hk q hq)) hsv.2.2 (fun q hq _ => hadd.2 q hq)
  exact cont st2 _ hpc2 (rsp_back hsp hsp2) hfm2 hsv.1 rfl h0 hal hF hfr' hadd.1 hadd.2 hsv.2.1

/-- **A call of `free(p)`** at RSP `B + 8`, `p` a block allocated since the entry. -/
theorem freeCall {D k i : Nat} {env : Env} (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre D m) {st : MachineState} (hpc : Stop.Ok env k st (.call "free" i))
    (hfm : Fm D m st.data) (hsp : rspOf st.data = B m + n64 8) {p : BitVec 64} {n : Nat} (hdi : reg st.data .rdi = p)
    (hb : Bk m st.data.dmem p n) (hn : 0 < n) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + n64 16 → Fm D m st'.data →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange p n q ∨ Lw D m q ∨ InRange base size q) →
      (∀ q, q ≠ p → live st'.data.dmem q = live st.data.dmem q) →
      (∀ q, ¬InRange p n q → (st.data.dmem.get? q).isSome → (st'.data.dmem.get? q).isSome) →
      Eventually stepX R st') : Eventually stepX R st := by
  have hs := hpre.stk
  have hk := hfm.cf.kept
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have hB8 : (B m + n64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hw : (win st.data).toNat = (B m).toNat + 8 - stack := by
    unfold win
    rw [hsp, toNat_below (by rw [hB8]; omega_only [hsp0, hB, fr_eq D]), hB8]
  have aW : Apart p n (W (fr D) m) (stack + fr D + 8) :=
    AllocZeroed.fresh_apart hb.fresh hn hs.wMap (by omega) hs.wNw
  unfold Apart at aW
  have hP : FreePre st.data := ⟨allocBase hs hsp hk (hfm.cf.df.trans hs.df), .inr ⟨n, by
    rw [hdi]
    exact ⟨hb.lv, hb.fresh.2.2.1, hb.fresh.1, hb.fresh.2.2.2, by
      unfold Apart; rw [hw]; omega_only [aW, hsp0, hW, hB, fr_eq D]⟩⟩⟩
  refine call_leaf hpc hfree hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨-, -, hlvo, hfr, hso⟩ := hq.2 n (by rw [hdi]; exact hb.lv) (by rw [hdi]; exact hb.ne)
  rw [hdi] at hlvo hfr hso
  have hfr' : SameOutside st.data.dmem st2.data.dmem (fun q => InRange p n q ∨ Lw D m q ∨ InRange base size q) :=
    hfr.mono fun q h => by
      rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl (win_lw hs hsp (h.mono (by omega))))
  have pin : ∀ q, InRange p n q → m.dmem.get? q = none := fun q h => by
    obtain ⟨j, hj, rfl⟩ := X86.Pilot.DispatchAlloc.inRange_rep h
    exact hb.none hj
  have hfm2 : Fm D m st2.data := fm_call hs hfm (fun j hj => hb.none hj) hn hfr'
    (fun q hq => hso.2.1 q (fun h => by rw [pin q h] at hq; exact absurd hq (by decide)) (hk q hq)) hso.2.2
    (fun q hq _ => hlvo q hq)
  exact cont st2 hpc2 (rsp_back hsp hsp2) hfm2 hso.1 hfr' hlvo hso.2.1
end

end

end X86.Pilot.EqSums
