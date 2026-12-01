module

public import X86.Pilot.DigHStoreW

/-!
# `hints::digit_hints`: the store's leaves

`toHead`: the element stored, the next group's head. `toRet`: after the last group, the header moved to `out`, the
postcondition. `turnS`: the walk `wS` to either.
-/

namespace X86.Pilot.DigH

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushLoopKit
open X86.Pilot.DigHWalks X86.Code.F.Hints_digit_hints_05ea7afd

@[expose] public section

variable [AllocModel] [XHostV]

/-- **To the next group's head.** -/
theorem toHead {k : Nat} {m : MachineData} (hpre : Pre m) {g : Nat} {st st' : MachineState} (hS : St k m g st)
    (hwf : (ES m st.data g).WF) (hm' : Match (ES m st.data g) wS.S0 st'.data) (hpc' : st'.pc = Host.addrOf (k + 18))
    (h1 : ¬lenOf m - g * szOf m - gl m g = 0) : OH k m (g + 1) st' := by
  have hP := hS.pt
  have hM := hP.mem
  obtain ⟨hBm, hBn⟩ := B_ok hpre hM.kept
  obtain ⟨slM, slN, sBA, sOA, hs, hpN⟩ := sl_ok hpre hM hS.room
  ok_split wS_ok with st0 sww0 sks0 sbx0 ssp0 s150 st1 sww1 spop ssp1 so0 so8 so16
  have hgle := gl_le (m := m) g
  have hgs := (ng_iff hpre.s1 g).mp hP.lt
  obtain ⟨-, hdec⟩ := rem_test (ES m st.data g) (a := lenOf m - g * szOf m) (b := gl m g) (Nat.min_le_right _ _)
    (by have := len_lt m; omega) hP.r15 hS.r14
  have hX := sfr hpre hS hwf hm' sww0 (Z := fun _ => False) (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl))
  have hX2 : SameOutside st.data.dmem st'.data.dmem fun q => InRange (hv m + BitVec.ofNat 64 16) 8 q ∨
      InRange (sl st.data.dmem m g) 16 q := hX.mono fun q hq => by
    rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr hq
    · exact hq.elim
  obtain ⟨hl', hel, -⟩ := slen hpre hS hwf hm' st0
  have hM' := hM.store hpre hS.room hX2 (hm'.kept hwf) hl' hel
  have hlast : ¬g + 1 = nG m := fun h => h1 (by have := (ng_last hpre.s1 hP.lt).mp h; unfold gl at *; omega)
  have hgl : gl m g = szOf m := by
    have := mt (ng_last hpre.s1 hP.lt).mpr hlast; unfold gl; omega
  have hBn' := hBn
  unfold NoWrap at hBn'
  unfold Apart at sBA
  have hout : ∀ o, 8 ≤ o → o < 24 ∨ 32 ≤ o → o < 104 → ¬(InRange (hv m + BitVec.ofNat 64 16) 8
      (B m + BitVec.ofNat 64 o) ∨ InRange (sl st.data.dmem m g) 16 (B m + BitVec.ofNat 64 o)) :=
    fun o h1 h2 h3 hq => by
      have e : (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := toNat_add_ofNat _ _ (by omega_only [hBn', h3])
      have e2 : (B m + BitVec.ofNat 64 24).toNat = (B m).toNat + 24 := toNat_add_ofNat _ _ (by omega_only [hBn'])
      rcases hq with hq | hq
      · rw [hhv, inRange_iff (by rw [e2]; omega_only [hBn']), e2, e] at hq
        omega_only [hq, h1, h2]
      · rw [inRange_iff slN, e] at hq
        omega_only [hq, sBA, hs, h1, h3]
  have hp' : ptrAt st'.data.dmem (hv m) = ptrAt st.data.dmem (hv m) := hX2.word fun i hi => by
    have e : hv m + BitVec.ofNat 64 8 + BitVec.ofNat 64 i = B m + BitVec.ofNat 64 (16 + i) := by
      unfold hv; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]
    rw [e]
    exact hout _ (by omega_only []) (by omega_only [hi]) (by omega_only [hi])
  have hlt' : g + 1 < nG m := by have := hP.lt; omega_only [this, hlast]
  refine ⟨hpc', ⟨hlt', (reg_of hm' sbx0).trans ?_, ?_, (reg_of hm' s150).trans ?_,
    (reg_of hm' ssp0).trans (eval_ptr rfl 8), hP.words.keep hX2 fun p hp i hi => ?_, hm'.df.trans hP.df, hM'⟩, ?_⟩
  · show BinOp.apply .add .W64 (reg st.data .rbx) (BitVec.ofNat 64 1) = _
    rw [hP.rbx, addN]
  · rw [show reg st'.data .r12 = _ from reg_all hm' sks0 (by simp)]; exact hP.r12.trans hp'.symm
  · rw [hdec, show lenOf m - g * szOf m - gl m g = lenOf m - (g + 1) * szOf m by rw [hgl, Nat.succ_mul]; omega]
  · have hle : 32 ≤ p.1 ∧ p.1 ≤ 96 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hout _ (by omega_only [hle]) (by omega_only [hle]) (by omega_only [hle, hi])
  · rw [show reg st'.data .r13 = _ from reg_all hm' sks0 (by simp)]; exact hS.r13.trans (gs_succ hgl)

end

end X86.Pilot.DigH
