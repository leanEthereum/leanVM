module

public import X86.Pilot.GrpOrdRuns

/-!
# `child::group_order`: the call to `g_pow`

`lowW`, `lowR`, `lowO`: the frame's words, the runs written and `order`'s entries through writes below the frame.
`gPre`: `g_pow`'s precondition. `callG`: from a `w146` call leaf to `AtG`.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The stack below the frame and a callee's return slot. -/
abbrev LW (m : MachineData) (q : BitVec 64) : Prop := InRange (W m) (stack + 128) q

theorem lowW {m : MachineData} (h : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → LW m q) {o : Nat} (ho : 16 ≤ o) (ho' : o + 8 ≤ 160) :
    word d' (B m + BitVec.ofNat 64 o) = word d (B m + BitVec.ofNat 64 o) := by
  have wb := W_B h
  have fn := h.frame.2.1
  have hwn := h.wNw
  unfold NoWrap at fn hwn
  refine hf.word fun j hj hx => ?_
  have hx' := hX _ hx
  unfold LW at hx'
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [hwn]),
    toNat_add_ofNat _ _ (by omega_only [fn, ho', hj])] at hx'
  omega_only [hx', wb, ho]

/-- `runs`' bytes are apart from the stack. -/
theorem rb_notLW {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {d : MachineData} (hM : MemR m ob rb d) {j : Nat}
    (hj : j < 16 * gN m) : ¬LW m (rb + BitVec.ofNat 64 j) := by
  have hg : gN m ≠ 0 := by omega
  obtain ⟨-, hF, -, -⟩ := hM.blk.nz hg
  have a := AllocZeroed.fresh_apart hF (by omega) h.wMap (by omega_only []) h.wNw
  exact not_inRange_of_apart (a.mono (Nat.le_refl _) (by omega_only [])) hF.1 (h.wNw.mono (by omega_only [])) hj

theorem lowR {m : MachineData} (h : Pre m) {ob rb : BitVec 64} {d d' : MachineData} (hM : MemR m ob rb d)
    {X : BitVec 64 → Prop} (hf : SameOutside d.dmem d'.dmem X) (hX : ∀ q, X q → LW m q) {c : Nat} (hc : c ≤ gN m)
    (hR : RunsAt m d.dmem rb c) : RunsAt m d'.dmem rb c := fun r hr => by
  have k : ∀ o, o + 8 ≤ 16 → word d'.dmem (rb + BitVec.ofNat 64 (16 * r + o)) =
      word d.dmem (rb + BitVec.ofNat 64 (16 * r + o)) := fun o ho => hf.word fun j hj hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact rb_notLW h hM (by omega) (hX _ hx)
  exact ⟨(k 0 (by decide)).trans (hR r hr).1, (k 8 (by decide)).trans (hR r hr).2⟩

omit [AllocModel] [XHostV] in
theorem ordKeep {ob : BitVec 64} {n : Nat} {d d' : DataMem}
    (hk : ∀ j < 24 * n, d'.get? (ob + BitVec.ofNat 64 j) = d.get? (ob + BitVec.ofNat 64 j)) {f : Nat → El}
    (hO : OrdAt d ob f n) : OrdAt d' ob f n := fun q hq => by
  have k : ∀ o, o + 8 ≤ 24 → word d' (ob + BitVec.ofNat 64 (24 * q + o)) = word d (ob + BitVec.ofNat 64 (24 * q + o)) :=
    fun o ho => word_congr fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk _ (by omega)
  exact ⟨(k 0 (by decide)).trans (hO q hq).1, (k 8 (by decide)).trans (hO q hq).2.1,
    (k 16 (by decide)).trans (hO q hq).2.2⟩

/-- `g_pow`'s precondition, called 144 below the return address. -/
theorem gPre {m d : MachineData} (h : Pre m) (hsp : rspOf d = B m + BitVec.ofNat 64 8) (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (Fr m)) : GPow.Pre d := by
  have g := h.geo
  have gb := g.b
  have gl := g.lo
  have gt := g.top
  have gw := g.w
  have hal := h.al
  have e8 : (rspOf d).toNat = (B m).toNat + 8 := by rw [hsp, toNat_add_ofNat _ _ (by omega_only [gb, gl, gt])]
  have eF : (GPow.F d).toNat = (B m).toNat - 96 := by
    unfold GPow.F
    rw [toNat_below (by omega_only [e8, gb, gl]), e8]
    omega_only []
  obtain ⟨kM, kN, -⟩ := h.sub (b := GPow.F d) (k := 112) (by omega_only [eF, gw, gb, gl])
    (by omega_only [eF, gw, gb, gl])
  have lW := h.lW
  have hW' := h.hW
  have mW := h.mW
  unfold Apart at lW hW' mW
  refine ⟨by omega_only [e8, gb, gl], by omega_only [e8, gb, gl, hal], kM.of_kept hk, kN, h.lMap.of_kept hk, h.lNw,
    h.hMap.of_kept hk, h.hNw, fun j hj => ?_, h.mNw, by unfold Apart; omega_only [lW, eF, gw, gb, gl],
    by unfold Apart; omega_only [hW', eF, gw, gb, gl], by unfold Apart; omega_only [mW, eF, gw, gb, gl], h.lh⟩
  have hj' : j < 8 := hj
  rw [hf _ fun hx => ?_]
  · exact h.mAt j hj
  · rcases hx with hx | hx | hx
    · exact not_inRange_of_apart h.mG h.mNw base_nw hj' hx
    · exact not_inRange_of_apart (h.mW.mono (Nat.le_refl _) (by omega_only [])) h.mNw (h.wNw.mono (by omega_only []))
        hj' hx
    · have := h.mAt j hj
      rw [hx] at this
      exact absurd this (by simp)

end

end

end X86.Pilot.GrpOrd
