module

public import X86.Pilot.LeafBalanceSpFree

/-!
# `prove_balance`: a spare buffer's header written (938 to 911 or 952)

`finC`: from `M938`, a walk writing tree `t`'s header (the length needed as capacity and length, the fresh block as
pointer) ends the turn (`SpF t`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- **Tree `t`'s header written**: the turn done. -/
theorem finC (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {t : Nat}
    {p : BitVec 64} {st st1 : MachineState} (h : M938 C I K m al be point ls lam j r L chi t p st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 576 + 24 * t, 600 + 24 * t)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hrsp1 : rspOf st1.data = B m)
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp) (hdf1 : st1.data.df = st.data.df)
    (h13 : reg st1.data .r13 = BitVec.ofNat 64 (184 + 24 * t))
    (h12 : reg st1.data .r12 = BitVec.ofNat 64 (grps L (t + 1))) (h14 : reg st1.data .r14 = reg st.data .r14)
    (w0 : word st1.data.dmem (fa m (544 + 24 * t)) = BitVec.ofNat 64 (spLen L t))
    (w8 : ptrAt st1.data.dmem (fa m (544 + 24 * t)) = p)
    (w16 : lenAt st1.data.dmem (fa m (544 + 24 * t)) = spLen L t) :
    SpF C I K m al be point ls lam j r L chi t st1 := by
  have ht := h.lt
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hlim : limOk [(0, 576 + 24 * t, 600 + 24 * t)] = true := by
    rcases t3_cases ht with rfl | rfl | rfl <;> decide
  have hlR : limR [(0, 576 + 24 * t, 600 + 24 * t)] = true := by
    rcases t3_cases ht with rfl | rfl | rfl <;> decide
  have hown : Own K m st.data.dmem (rcBlks st.data.dmem m ++ ((p, 16 * spLen L t) ::
      (spOth st.data.dmem m t ++ eqBlks st.data.dmem m (eqOf point j)))) :=
    Own.perm h.own (List.Perm.filter _ (by rw [List.append_assoc]; exact List.perm_middle.symm))
  obtain ⟨hrc1, hrcE, hown1, hagL⟩ := frameStep hK hpre h.rc hown hlim hlR hf1 hk1 hrsp1 hrbp1 hdf1
  have hspZ : ∀ t' < 3, t' ≠ t → blkR st.data.dmem (fa m (544 + 24 * t')) 16 ∈ rcBlks st.data.dmem m ++
      ((p, 16 * spLen L t) :: (spOth st.data.dmem m t ++ eqBlks st.data.dmem m (eqOf point j))) :=
    fun t' ht' he => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨t', List.mem_filter.mpr ⟨List.mem_range.mpr ht', by simpa using he⟩, rfl⟩)))
  obtain ⟨hws1, heq1, heqE, hspR⟩ := keepRest ht (keepF_fw1 hK hpre ht ⟨by omega, by omega⟩ hf1) hagL h.ws h.eq
    (fun x hx => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx)))
    (fun t' ht' he => (h.sp t' ht' he).1) hspZ
  -- tree `t`'s buffer
  have hpm : (p, 16 * spLen L t) ∈ rcBlks st.data.dmem m ++
      ((p, 16 * spLen L t) :: (spOth st.data.dmem m t ++ eqBlks st.data.dmem m (eqOf point j))) :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hn0 : 16 * spLen L t ≠ 0 := by have := h.pos; omega
  obtain ⟨o1, o2, o3⟩ := hown1.live _ hpm hn0
  have hS := Own.apart hown1 hpm hn0 (b := Stack K m) (by simp) (by simp only [Stack]; omega)
  have hbig := h.big
  have hcap : capAt st1.data.dmem (fa m (544 + 24 * t)) = spLen L t := by
    unfold capAt; rw [w0, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hfo := fa_toNat hpre (m := m) (o := 544 + 24 * t) (by omega)
  have hvt : VecAt st1.data.dmem (fa m (544 + 24 * t)) 16 := by
    refine ⟨by rw [w16, hcap]; exact Nat.le_refl _, by rw [hcap]; omega, fun _ => ?_⟩
    rw [hcap, w8, Nat.mul_comm]
    exact ⟨h.p0, o1, o2, o3, h.pG, apart_in hS (by rw [hfo, g4]; omega) (by rw [hfo, g4, g5]; omega)⟩
  have hblkT : blkR st1.data.dmem (fa m (544 + 24 * t)) 16 = (p, 16 * spLen L t) := by
    unfold blkR; rw [blkAt_eq, hcap, w8, Nat.mul_comm]
  have hoE : spOth st1.data.dmem m t = spOth st.data.dmem m t := List.map_congr_left fun t' ht' => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp ht'
    exact (hspR t' (List.mem_range.mp h1) (by simpa using h2)).2.2
  have hP := spBlks_perm st1.data.dmem m ht
  rw [hblkT, hoE] at hP
  refine ⟨hrc1, h13, h12, h14.trans h.r14, hws1, heq1, fun t' ht' => ?_, ?_⟩
  · by_cases he : t' = t
    · subst he; exact ⟨hvt, fun _ => w16⟩
    · refine ⟨(hspR t' ht' he).1, fun hl' => ?_⟩
      rw [(hspR t' ht' he).2.1]
      exact (h.sp t' ht' he).2 (by omega)
  · rw [hrcE, heqE]
    refine Own.perm hown1 (List.Perm.filter _ ?_)
    rw [List.append_assoc]
    exact List.Perm.append_left _ (hP.append_right _).symm

end

end

end X86.Pilot.LeafBalanceRound
