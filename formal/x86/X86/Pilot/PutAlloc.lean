module

public import X86.Pilot.PutB

/-!
# `Mem::put`: allocator calls from the frame

`baseAt`: an allocator call's precondition with RSP at the frame. `memMalloc`: the `Mem` through `malloc` (the new
block fresh, the registry gains it); the new block as the work list's (`mm_malloc`).
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts

@[expose] public section

variable [AllocModel] {m : MachineData}

/-- An allocator call's window as numbers, RSP at the frame. -/
theorem win_nat (hpre : Pre m) {s : MachineData} (hsp : rspOf s = F m) :
    (win s).toNat = (rspOf m).toNat - 112 - stack := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  unfold win; rw [hsp, toNat_below (by omega_only [g2, g3]), g2]

/-- A byte of an allocator call's window is a window byte. -/
theorem allocWin (hpre : Pre m) {s : MachineData} (hsp : rspOf s = F m) {q : BitVec 64}
    (hq : InRange (win s) (stack + 8) q) : Win m q := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hw := win_nat hpre hsp
  rw [X86.Sym.inRange_iff (by rw [hw]; omega_only [g1, g3, g4]), hw] at hq
  exact win_of hpre (by omega_only [hq, g3]) (by omega_only [hq, g3])

/-- **An allocator call's precondition**, RSP at the frame. -/
theorem baseAt (hpre : Pre m) {s : MachineData} (hsp : rspOf s = F m)
    (hk : KeptOut m.dmem s.dmem (InMem m.dmem (MOf m))) (hdf : s.df = m.df) : Base s := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hw := win_nat hpre hsp
  have hcs : cStk = 4096 := rfl
  have hc := hpre.call
  refine ⟨by rw [hsp, g2]; omega_only [g3],
    mapped_sub (win_map hpre hk) hc.stk.wNw (by rw [hw, g1]; omega_only [g3]) (by rw [hw, g1]; omega_only [g3, hcs]),
    by unfold NoWrap; rw [hw]; omega_only [g1, g3, g4],
    apart_symm (LogBelow.apart_in (apart_symm hc.stk.wG) (by rw [hw, g1]; omega_only [g3])
      (by rw [hw, g1]; omega_only [g3, hcs])), by rw [hdf]; exact hc.stk.df⟩

/-- An allocator call's writes miss the frame's words from offset 8. -/
theorem allocWin_fr (hpre : Pre m) {s : MachineData} (hsp : rspOf s = F m) {t : Nat} (ht : 8 ≤ t) (ht' : t < 120) :
    ¬InRange (win s) stack (F m + BitVec.ofNat 64 t) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hw := win_nat hpre hsp
  rw [X86.Sym.inRange_iff (by rw [hw]; omega_only [g1, g3, g4]), hw,
    toNat_add_ofNat _ _ (by omega_only [g1, g2, g3, g4, ht']), g2]
  omega_only [g3, ht]

/-- **The `Mem` through `malloc`**: a change at bytes not data memory, the registry and the call's window; the
registry kept but at the new block. -/
theorem memMalloc (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hi : MemInv d (MOf m))
    (hhd : HdrApart d (MOf m)) (hMd : Mapped d (MOf m) 144) (he : Eff m.dmem d (MOf m) X) {p : BitVec 64}
    {n : Nat} (hn : 0 < n)
    (hfr : Fresh d d' p n) (hadd : Adds d d' p n) {W0 : BitVec 64} (hW : ∀ q, InRange W0 stack q → Win m q)
    (hf : SameOutside d d' fun q => InRange p n q ∨ InRange base size q ∨ InRange W0 stack q) (hk : Kept d d')
    (hX : ∀ q, Win m q → X q) :
    MemInv d' (MOf m) ∧ HdrApart d' (MOf m) ∧ Eff m.dmem d' (MOf m) X ∧ memOf d' (MOf m) = memOf d (MOf m) ∧
      ∀ i < n, ¬InMem d' (MOf m) (p + BitVec.ofNat 64 i) := by
  have hnone : ∀ q, InRange p n q → d.get? q = none := fun q h => by
    obtain ⟨hk', he'⟩ := inRange_eq h; rw [← he']; exact hfr.2.1 _ hk'
  have hbm : ∀ b ∈ memBlocks d (MOf m), ∀ i < b.2, (d.get? (b.1 + BitVec.ofNat 64 i)).isSome :=
    fun b hb i hi' => (hi.own b hb (by omega)).1 i hi'
  have hY : ∀ q, (InRange p n q ∨ InRange base size q ∨ InRange W0 stack q) →
      ¬InRange (MOf m) 144 q ∧ ¬InMem d (MOf m) q := fun q h => by
    rcases h with h | h | h
    · refine ⟨fun h' => ?_, fun ⟨b, hb, hin⟩ => ?_⟩
      · obtain ⟨hk', he'⟩ := inRange_eq h'
        have hs := hMd _ hk'
        rw [he', hnone q h] at hs
        exact absurd hs (by decide)
      · have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
        obtain ⟨hk', he'⟩ := inRange_eq hin
        have hs := hbm b hb _ hk'
        rw [he', hnone q h] at hs
        exact absurd hs (by decide)
    · exact ⟨fun h' => not_inRange_of_apart hpre.call.hG hpre.call.hNw base_nw (inRange_eq h').1
        (by rw [(inRange_eq h').2]; exact h), fun ⟨b, hb, hin⟩ => by
          have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
          obtain ⟨hk', he'⟩ := inRange_eq hin
          exact not_inRange_of_apart (hi.gh b hb h0) (hi.own b hb h0).2 base_nw hk' (by rw [he']; exact h)⟩
    · have hn' := win_near hpre he (hW q h)
      exact ⟨fun h' => hn' (.inl h'), fun h' => hn' (.inr (.inl h'))⟩
  have hpq : ∀ q n', 0 < n' → Mapped d q n' → q ≠ p := fun q n' hn' hm' he' => by
    have hs := hm' 0 hn'
    rw [BitVec.add_zero, he'] at hs
    have := hfr.2.1 0 hn
    rw [BitVec.add_zero] at this
    rw [this] at hs
    exact absurd hs (by decide)
  obtain ⟨hi', eB, eD⟩ := inv_reg hi hpre.call.hNw hf hY
    (fun b hb h0 => hadd.2 _ (hpq _ _ (by omega) (hi.own b hb h0).1))
    (fun b hb h0 i hi' => hk _ (hbm b hb i hi'))
  have hIM : ∀ q, InMem d' (MOf m) q ↔ InMem d (MOf m) q := fun q => by unfold InMem; rw [eB]
  refine ⟨hi', fun b hb => by rw [eB] at hb; exact hhd b hb, he.trans ⟨hf.mono fun q h => ?_,
    fun b hb i hi'' => by rw [eB] at hb; exact .inl (inMem_of hi hb hi''),
    fun q n' hn' hq hm' _ => by rw [hadd.2 q (hpq q n' hn' hm')]; exact hq, fun q _ hs => hk q hs⟩, eD,
    fun i hi'' h => ?_⟩
  · rcases h with h | h | h
    · exact .inr (.inr (.inr (.inl (hnone q h))))
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inr (.inl (hX q (hW q h))))
  · obtain ⟨b, hb, hin⟩ := (hIM _).mp h
    have h0 : b.2 ≠ 0 := by intro hz; unfold InRange at hin; omega
    obtain ⟨hk', he'⟩ := inRange_eq hin
    have hs := hbm b hb _ hk'
    rw [he', hfr.2.1 i hi''] at hs
    exact absurd hs (by decide)

end

end X86.Pilot.Put
