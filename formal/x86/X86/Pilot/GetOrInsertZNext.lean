module

public import X86.Pilot.GetOrInsertZTurn

/-!
# `cpu::hints::WordMap::get_or_insert`'s zeroing loop, the next head

`wZ`'s back edge: slot `i`'s tag zeroed, `ZH (i + 1)`.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The back edge**: `ZH (i + 1)` after slot `i`. -/
theorem zNext {k : Nat} {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {i : Nat} {st : MachineState}
    (hZ : ZH k m Q i st) (hlt : i + 1 < szOf m) {st' : MachineState} (hm' : Match (EZ m Q i st.data) wZ.S0 st'.data)
    (hpc' : st'.pc = Host.addrOf (k + 42)) : ZH k m Q (i + 1) st' := by
  have N := nq_of hpre hZ.fresh
  have g := N.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hi := hZ.lt
  have qnw := N.qnw
  have qW := N.qW
  have qG := N.qG
  have bnw := N.bnw
  have hqi : (Q + BitVec.ofNat 64 (24 * i)).toNat = Q.toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
  have hwf := EZ_wf hpre hZ
  ok_split wZ_ok with z1 z2 z3 z4 z5 z6 z7 z8 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16
  have hf0 := frR hm' hwf z7 (r := 2) rfl rfl
  have hf : SameOutside st.data.dmem st'.data.dmem (fun q => Q.toNat + 24 * i ≤ q.toNat ∧
      q.toNat < Q.toNat + 24 * i + 8) := hf0.mono fun q ⟨pr, hpr, h1, h2⟩ => by
    simp only [List.mem_singleton] at hpr
    subst hpr
    dsimp only at h1 h2
    rw [hqi] at h1 h2
    exact ⟨by omega, by omega⟩
  have hk' := hm'.kept hwf
  have hGk : ∀ o w, o + w ≤ 176 → ∀ j < w,
      ¬(Q.toNat + 24 * i ≤ (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat ∧
        (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat < Q.toNat + 24 * i + 8) := fun o w ho j hj hx => by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun j hj hx => by
    rw [toNat_add_ofNat _ _ (by omega)] at hx
    omega
  refine ⟨hpc', hZ.gr, hlt, ?_, ?_, (reg_all hm' z5 (by simp)).trans hZ.rbx, (reg_all hm' z5 (by simp)).trans hZ.r12,
    (reg_all hm' z5 (by simp)).trans hZ.r13, (reg_of hm' z4).trans (ptr0 rfl), (reg_all hm' z5 (by simp)).trans hZ.r15,
    (reg_of hm' z3).trans (eval_ptr rfl 16), ?_, (hf.wordN fun j hj => hGk 20 4 (by decide) j hj).trans hZ.w20,
    (hf.word fun j hj => hGk 32 8 (by decide) j hj).trans hZ.w32,
    (hf.word fun j hj => hGk 48 8 (by decide) j hj).trans hZ.w48,
    (hf.word fun j hj => hGk 72 8 (by decide) j hj).trans hZ.w72,
    (hf.word fun j hj => hGk 80 8 (by decide) j hj).trans hZ.w80, hZ.p0,
    ⟨hZ.fresh.1, hZ.fresh.2.1, hZ.fresh.2.2.1.of_kept hk', hZ.fresh.2.2.2⟩,
    ⟨by rw [hlv]; exact hZ.adds.1, fun q hq => (hlv q).trans (hZ.adds.2 q hq), hZ.adds.3⟩, fun j hj => ?_,
    (hZ.frame.trans hf).mono fun q hq => ?_⟩
  · rw [show reg st'.data .rax = _ from reg_of hm' z1]
    refine (eval_ptr (r := 2) rfl 24).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · rw [show reg st'.data .rcx = _ from reg_of hm' z2]
    show reg st.data .rcx - BitVec.ofNat 64 1 = _
    rw [hZ.rcx]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := N.sz63
    omega
  · refine hZ.cf.walk hm' hwf z7 (r := 0) (sz := 176) rfl rfl fun q hq hne b sz' hb => ?_
    simp only [List.mem_singleton] at hq
    subst hq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    unfold Apart
    dsimp only
    rw [hqi]
    omega
  · rcases Nat.lt_or_ge j i with hj' | hj'
    · rw [tag_congr hf fun b hb hx => ?_]
      · exact hZ.done j hj'
      · rw [toNat_add_ofNat _ _ (by omega)] at hx
        omega
    · obtain rfl : j = i := by omega
      unfold tagAt
      rw [← add_ofNat_zero (Q + BitVec.ofNat 64 (24 * j)),
        hm'.word hwf (r := 2) (sz := 8) (by rw [z8]; rfl) rfl (by decide), z6]
      rfl
  · rcases hq with hq | hq
    · exact hq
    · exact .inl ((inRange_iff hZ.fresh.1).mpr ⟨by omega, by omega⟩)

end

end

end X86.Pilot.GetOrInsert
