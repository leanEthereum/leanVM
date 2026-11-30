module

public import X86.Pilot.STEInv2

/-!
# `Hints::extend`: a turn's `Hints::stream`, the bridge

`sc_of`: `SC` at the call from `AtS`; `hsx_stream`: after it, the hints `HSx (hApp H name []) O`, RAX stream `i`'s
header, `hApp H name es = appI _ i es`.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

variable [AllocModel] {K : Nat} {o : BitVec 64} {hs os : List Strm}

/-- The headers miss the old blocks. -/
theorem Pre.hdrOut {m : MachineData} (hp : Pre K o hs os m) {u : Nat} (hu : u < 24) :
    ¬InAny (oldBlks o hs os m) (selfOf m + BitVec.ofNat 64 u) ∧ ¬InAny (oldBlks o hs os m) (o + BitVec.ofNat 64 u) := by
  have h' : Sep ((selfOf m, 24) :: (o, 24) :: ((hBlksOf m.dmem (selfOf m) hs ++ hBlksOf m.dmem o os) ++
    [(W K m, stack + K + 8), (base, size)])) := hp.sep
  obtain ⟨h1, h2⟩ := sep_cons.mp h'
  obtain ⟨h3, -⟩ := sep_cons.mp h2
  refine ⟨fun ⟨r, hr, hin⟩ => ?_, fun ⟨r, hr, hin⟩ => ?_⟩
  · have h0 : r.2 ≠ 0 := by unfold InRange at hin; omega
    exact not_both hp.hMap.2 (hp.oldN r hr h0) (h1 r (List.mem_cons_of_mem _ (List.mem_append_left _ hr))
      (by simp) h0) (inRange_self hu) hin
  · have h0 : r.2 ≠ 0 := by unfold InRange at hin; omega
    exact not_both hp.oMap.2 (hp.oldN r hr h0) (h3 r (List.mem_append_left _ hr) (by simp) h0) (inRange_self hu) hin

theorem hdrM {m : MachineData} {H O : List Strm} {d : DataMem} (hp : Pre K o hs os m)
    (hx : HSx K o hs os m H O d) : Mapped d (selfOf m) 24 ∧ Mapped d o 24 :=
  ⟨fun u hu => hx.ko _ (hp.hdrOut hu).1 (hp.hMap.1 u hu), fun u hu => hx.ko _ (hp.hdrOut hu).2 (hp.oMap.1 u hu)⟩

section
variable {m m1 : MachineData} {H O : List Strm} {t : Nat}

/-- **`Hints::stream`'s call in the hints' terms.** -/
theorem sc_of (hsz : 0 < size) (hK : 344 ≤ K) (hp : Pre K o hs os m) (ha : AtS K o hs os m H O t m1)
    (hl : H.length < 2 ^ 32) (hn : ∀ s ∈ O, s.1.length < 2 ^ 32) :
    SC m1 H ((o, 24) :: hBlksOf m1.dmem o O ++ [(W K m, stack + K + 8)]) := by
  have F := hp.far hsz
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  have hv : STStream.vOf m1 = selfOf m := ha.rdi
  have hW1 : (STStream.W m1).toNat = (rspOf m).toNat - 64 - (stack + 280) := by
    show (rspOf m1 - BitVec.ofNat 64 (stack + 280)).toNat = _
    rw [ha.rsp, toNat_below (by omega), g4]
  have hwin : ∀ {a : BitVec 64} {n : Nat}, Apart a n (W K m) (stack + K + 8) →
      Apart a n (STStream.W m1) (stack + 288) := fun hA => by
    unfold Apart at hA ⊢
    omega
  have wM := winM hp ha.hx
  have hx := ha.hx
  obtain ⟨sM, oM⟩ := hdrM hp hx
  obtain ⟨-, -, -, -, h5⟩ := sepx hx.sep
  obtain ⟨-, -, eN⟩ := (hintsAt_iff.mp hx.oth)
  obtain ⟨n1, nb, -⟩ := eN t ha.ht
  have hlen : lenAt m1.dmem (hEnt m1.dmem o t) = (O[t]'ha.ht).1.length := by
    rw [← nb]
    simp [bytesAt]
  obtain ⟨wM1, wN1⟩ := sub_ok (b := STStream.W m1) (n := stack + 288) wM hp.stk.wNw (by omega_only [hW1, g1, g2, hK])
    (by omega_only [hW1, g1, g2, hK])
  have nblk : STStream.nOf m1 ≠ 0 → blkR m1.dmem (hEnt m1.dmem o t) 1 =
      (ptrAt m1.dmem (hEnt m1.dmem o t), capAt m1.dmem (hEnt m1.dmem o t) * 1) ∧
      STStream.nmOf m1 = ptrAt m1.dmem (hEnt m1.dmem o t) ∧
      STStream.nOf m1 ≤ capAt m1.dmem (hEnt m1.dmem o t) * 1 ∧ capAt m1.dmem (hEnt m1.dmem o t) ≠ 0 := fun h0 => by
    have hnl : STStream.nOf m1 = lenAt m1.dmem (hEnt m1.dmem o t) := ha.rdx
    have hle := n1.le
    have hc : capAt m1.dmem (hEnt m1.dmem o t) ≠ 0 := by omega
    exact ⟨blk_of hc, ha.rsi, by omega, hc⟩
  have bm : blkR m1.dmem (hEnt m1.dmem o t) 1 ∈ hBlksOf m1.dmem (selfOf m) H ++ hBlksOf m1.dmem o O :=
    List.mem_append_right _ (mem_blkN ha.ht)
  refine ⟨⟨by rw [ha.rsp, g4]; omega, wM1, wN1, ?_, ha.df.trans hp.stk.df⟩, ?_, by rw [hv]; exact hx.self, ?_,
    by rw [hv]; exact sM, by rw [hv]; exact hp.hMap.2, by rw [hv]; exact F.sG, fun r hr h0 => ?_, fun r hr h0 => ?_,
    fun h0 => ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (mem_blkN ha.ht)), ?_⟩, fun h0 => ?_, fun h0 => ?_,
    by rw [show STStream.nOf m1 = _ from ha.rdx, hlen]; exact hn _ (List.getElem_mem ha.ht), hl⟩
  · have g := hp.stk.wG
    unfold Apart at g ⊢
    show _ ∨ _
    have : (W 280 m1).toNat = (STStream.W m1).toNat := rfl
    omega_only [g, hW1, g1, g2, hK, this]
  · rw [ha.rsp, g4]
    have := hp.al
    omega
  · rw [hv]
    refine sep_perm (List.perm_iff_count.mpr fun x => ?_) hx.sep
    simp only [List.count_cons, List.count_append, List.cons_append, List.count_nil]
    omega
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
    rcases hr with (rfl | hr) | rfl
    · exact ⟨oM, hp.oMap.2⟩
    · exact (blks_own hx.oth r hr h0).imp_right fun h => h.1
    · exact ⟨wM, hp.stk.wNw⟩
  · rw [hv] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hwin F.sW
    · exact hwin ((h5 r (List.mem_append_left _ hr)).2.2 h0 (by omega))
  · obtain ⟨e1, e2, e3, -⟩ := nblk h0
    rw [e1, e2]
    dsimp only
    exact ⟨Nat.le_refl _, by omega⟩
  · obtain ⟨e1, e2, e3, e4⟩ := nblk h0
    have h := (h5 _ bm).2.2
    rw [e1] at h
    have := h (by dsimp only; omega) (by omega)
    rw [e2]
    exact hwin (this.mono e3 (Nat.le_refl _))
  · obtain ⟨e1, e2, e3, e4⟩ := nblk h0
    obtain ⟨-, -, -, -, o5, -⟩ := n1.own e4
    rw [e2]
    exact o5.mono (by omega) (Nat.le_refl _)

end

end

end X86.Pilot.STE
