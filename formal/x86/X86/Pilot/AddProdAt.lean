module

public import X86.Pilot.AddProdMid
public import X86.Cfg.Tac2

/-!
# `constraints::Form::add_product`: `add_term`'s precondition at the jump

`tg`: the acted-on group's place in the groups' block as numbers. `atPre`: `add_term`'s precondition from `Mid` and
`TailAt`.
-/

namespace X86.Pilot.AddProd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem g_le (m : MachineData) : gOf m ≤ lenM m := by
  have := firstKey_le (c := mnOf m) (xs := xsOf m)
  simpa [gOf, xsOf, elems] using this

/-- The groups' block at the jump and the acted-on group's terms' header in it, as numbers. -/
theorem tg {m : MachineData} {d0 : DataMem} (hM : Mid m d0) :
    capAt d0 (gv m) ≠ 0 ∧ gOf m < capAt d0 (gv m) ∧ gOf m < lenAt d0 (gv m) ∧
      (ptrAt d0 (gv m)).toNat + capAt d0 (gv m) * 32 ≤ 2 ^ 64 ∧
      (linV d0 m).toNat = (ptrAt d0 (gv m)).toNat + 32 * gOf m + 8 ∧
      Mapped d0 (ptrAt d0 (gv m)) (capAt d0 (gv m) * 32) ∧ ptrAt d0 (gv m) ≠ 0 ∧
      live d0 (ptrAt d0 (gv m)) = some (capAt d0 (gv m) * 32) ∧
      ((ptrAt d0 (gv m)).toNat + capAt d0 (gv m) * 32 ≤ base.toNat ∨
        base.toNat + size ≤ (ptrAt d0 (gv m)).toNat) ∧
      ((ptrAt d0 (gv m)).toNat + capAt d0 (gv m) * 32 ≤ (gv m).toNat ∨
        (gv m).toNat + 24 ≤ (ptrAt d0 (gv m)).toNat) ∧
      ((ptrAt d0 (gv m)).toNat + capAt d0 (gv m) * 32 ≤ (W 296 m).toNat ∨
        (W 296 m).toNat + (stack + 304) ≤ (ptrAt d0 (gv m)).toNat) := by
  have hle := hM.vec.le
  have hl := hM.len
  have hg := g_le m
  have hgl : gOf m < lenAt d0 (gv m) := by
    rw [hl]; split <;> omega
  have hc : capAt d0 (gv m) ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hM.vec.own hc
  have bW := hM.bW
  unfold NoWrap at o4
  unfold Apart at o5 o6 bW
  refine ⟨hc, by omega, hgl, o4, ?_, o3, o1, o2, o5, o6, bW⟩
  unfold linV slotAt
  have e1 : (ptrAt d0 (gv m) + BitVec.ofNat 64 (32 * gOf m)).toNat = (ptrAt d0 (gv m)).toNat + 32 * gOf m :=
    toNat_add_ofNat _ _ (by omega)
  rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]

theorem w264m {m : MachineData} (hpre : Pre m) : W 264 m = W 296 m + BitVec.ofNat 64 32 := by
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  apply BitVec.eq_of_toNat_eq
  have e : (W 264 m).toNat = (rspOf m).toNat - (stack + 264) := by
    unfold W; exact toNat_below (by omega_only [h0])
  rw [e, toNat_add_ofNat _ _ (by omega), hW]
  omega

theorem w264 {m d1 : MachineData} (hpre : Pre m) (hsp : rspOf d1 = rspOf m) :
    W 264 d1 = W 296 m + BitVec.ofNat 64 32 := by
  rw [← w264m hpre]
  unfold W
  rw [hsp]

/-- **`add_term`'s precondition** at the jump. -/
theorem atPre {m : MachineData} (hpre : Pre m) {d0 : DataMem} {d1 : MachineData} (hM : Mid m d0)
    (hT : TailAt m d0 d1) : AddTerm.Pre d1 := by
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  obtain ⟨hc, hgc, hgl, pn, ln, pM, -, -, pG, pV, pW⟩ := tg hM
  have wG := hpre.stk.wG
  unfold Apart at wG
  have g32 : 32 * gOf m + 32 ≤ capAt d0 (gv m) * 32 := by omega
  have hstk : Stk 264 d1 := ⟨by rw [hT.rsp]; omega_only [h0],
    by rw [w264 hpre hT.rsp, hT.dmem]; exact hM.wM.shift (by omega_only []),
    by rw [w264 hpre hT.rsp]; exact hpre.stk.wNw.shift (by omega_only []) (by omega_only []),
    by rw [w264 hpre hT.rsp]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega_only [w0])]; omega_only [wG],
    hT.df.trans hpre.stk.df⟩
  refine ⟨hstk, by rw [hT.rsp]; exact hpre.al, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [AddTerm.vOf, AddTerm.capM, AddTerm.ptrM, AddTerm.lenM, hT.rdi, hT.dmem, w264 hpre hT.rsp]
  · exact mapped_sub pM (by unfold NoWrap; omega) (by omega) (by omega)
  · unfold NoWrap; omega
  · unfold Apart; omega
  · unfold Apart
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · exact hM.lvec
  · intro h
    have := hM.lbW h
    unfold Apart at this ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · exact hM.lfit

end

end X86.Pilot.AddProd
