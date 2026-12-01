module

public import X86.Auto.LinkInv

/-!
# `Mem::link` by autoproof: a callee's frame

At a cut over the erased entry, every byte of the `Mem`'s blocks is in the one-byte outer ranges `J` (`ownJ`: it is
not data memory at the erased entry, outside the frame, the header, the window and the registry). So a `Mem`
callee's effect (`MemEff` with its window) is what `At2H.callOJ` asks (`callFrame`): its writes in the header, its
stack, the return address, the registry, `J` or bytes not data memory; data memory outside `J` kept.
-/

namespace X86.Auto.Link

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExecPages X86.Pilot.PushKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsCuts
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsLink X86.Pilot.PBits X86.Pilot.ExecScalarsRead
open X86.Code.F.Link_365d34c1 X86.Auto.LinkT

@[expose] public section

variable [AllocModel] [XHostV] {k : Nat} {m : MachineData}

/-- A range list in the frame (region 0, below its end) or the header (region 1). -/
def in01 (l : List (Nat × Nat × Nat)) : Bool :=
  l.all fun q => (q.1 == 0 && decide (q.2.2 ≤ 104)) || (q.1 == 1 && decide (q.2.2 ≤ 144))

/-- **Writes in the frame or the header**: the window or the header. -/
theorem inLim01 (hpre : Pre m) {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 m) 96 O A P g st) (hr0 : A.rs[0]? = some (17, 104)) (hr1 : A.rs[1]? = some (5, 144))
    {l : List (Nat × Nat × Nat)} (hl : in01 l = true) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) l a) : Link.Win m a ∨ InRange (MOf m) 144 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rcases hq' with ⟨h0, hle⟩ | ⟨h0, hle⟩
  · exact .inl (inLimWin hpre hA hr0 (l := [q]) (by simp [h0, hle])
      ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)
  · rw [h0] at hb
    have hb' : (A.regions g)[1]? = some (b, sz) := hb
    rw [Cut.regions_get, hr1] at hb'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have e5 : g 5 = reg m .rdi := hA.fixed.regs .rdi
    rw [e5] at h1 h2
    have hn := hpre.1.hNw
    unfold NoWrap at hn
    refine .inr ?_
    show InRange (reg m .rdi) 144 a
    rw [X86.Sym.inRange_iff hpre.1.hNw]
    omega

omit [XHostV] in
/-- The callees' window and the registry are no bytes of the `Mem`'s blocks. -/
theorem oa_out (hpre : Pre m) {d : MachineData} {mw : MemW} (he : Ef m (MOf m) d mw) {a : BitVec 64}
    (h : InOuter (OA m) a) (hm : InMem d.dmem (MOf m) a) : False := by
  have hM := hpre.1.memAt
  obtain ⟨o, ho, hin⟩ := h
  simp only [OA, allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl
  · refine Ef.winOut hM he ?_ hm
    obtain ⟨e0, e1, hsp, hn⟩ := frame hpre
    have hl := lStk_eq
    have hc := cW_eq
    have ew : (winBase (E0 m) 96 cW).toNat = (rspOf m).toNat - (stack + cW + 96) := by
      show (rspOf m - BitVec.ofNat 64 (stack + cW + 96)).toNat = _
      exact toNat_below (by omega_only [hsp, hl, hc])
    have n1 : NoWrap (winBase (E0 m) 96 cW) (stack + cW) := by
      unfold NoWrap; rw [ew]; omega_only [hsp, hn, hl, hc]
    have n2 : NoWrap (W lStk m) (stack + lStk + 8) := by unfold NoWrap; rw [e1]; omega_only [hsp, hn, hl]
    unfold Link.Win
    rw [X86.Sym.inRange_iff n1] at hin
    rw [X86.Sym.inRange_iff n2, e1]
    rw [ew] at hin
    omega_only [hin, hsp, hn, hl, hc]
  · obtain ⟨b, hb, hq⟩ := hm
    exact X86.Cfg.not_in_apart (he.inv.own b hb (ne0 hq)).2 base_nw (he.inv.gh b hb (ne0 hq)) hq hin

omit [XHostV] in
/-- **The `Mem`'s blocks are in `J`**: a frame over the erased entry whose ranges beside `J` are the window, the
header, the callees' window and the registry. -/
theorem ownJ (hpre : Pre m) {J : List (BitVec 64 × Nat)} {d : MachineData} {mw : MemW}
    (he : Ef m (MOf m) d mw) {R : BitVec 64 → Prop}
    (hf : SameOutside (E0 m).dmem d.dmem fun a => R a ∨ InOuter (OA m ++ J) a)
    (hR : ∀ a, R a → Link.Win m a ∨ InRange (MOf m) 144 a) {q : BitVec 64} (hq : InMem d.dmem (MOf m) q) :
    InOuter J q := by
  have hM := hpre.1.memAt
  obtain ⟨b, hb, hin⟩ := hq
  have hs := blk_some he.inv hb hin
  by_cases hJ : InOuter J q
  · exact hJ
  exfalso
  have h0 : (E0 m).dmem.get? q = none := by
    show (eraseM m _).dmem.get? q = none
    rw [eraseM_get]
    split
    · rfl
    · rename_i hx
      obtain ⟨hk, e⟩ := inRange_eq hin
      rcases he.new b hb _ hk with h | h
      · rw [e] at h; exact absurd h hx
      · rw [e] at h; exact h
  have hout := Ef.blkOut hM he hb hin
  rw [hf q fun h => ?_, h0] at hs
  · exact absurd hs (by decide)
  · rcases h with h | h
    · rcases hR q h with h | h
      · exact hout.1 h
      · exact hout.2 h
    · rcases inOuter_append.mp h with h | h
      · exact oa_out hpre he h ⟨b, hb, hin⟩
      · exact hJ h


/-- **A `Mem` callee's effect as `At2H.callOJ` asks it**, at a call leaf from a cut with no heap range, the leaf's and
the cut's writes in the frame or the header. -/
theorem callFrame (hpre : Pre m) {J : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
    (hA : At2H k (E0 m) 96 (OA m ++ J) A P g st) (hr0 : A.rs[0]? = some (17, 104))
    (hr1 : A.rs[1]? = some (5, 144)) (hH : A.heap = []) (h01 : in01 (A.dirty ++ limOf S) = true)
    {st1 st2 : MachineState}
    (hfoot : SameOutside (E0 m).dmem st1.data.dmem (LeafFoot A k g st.data (OA m ++ J) S))
    {mw mw' : MemW} (he1 : Ef m (MOf m) st1.data mw)
    (hr : rspOf st1.data = rspOf m - BitVec.ofNat 64 96)
    (he2 : MemEff st1.data.dmem st2.data.dmem (MOf m) (X86.Pilot.ExecScalarsMemSpec.Win st1.data) mw')
    (hregs : Regs st1.data st2.data) :
    SameOutside st1.data.dmem st2.data.dmem (fun a => InLim (A.envAt k g st.data) [(0, 0, 8), (1, 0, 144)] a ∨
        InRange (rspOf st1.data - BitVec.ofNat 64 (stack + cW)) (stack + cW) a ∨ InRange base size a ∨
        st1.data.dmem.get? a = none ∨ InOuter J a) ∧
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) ∧
      (∀ q, ¬InOuter J q → (st1.data.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome) ∧
      st2.data.df = st1.data.df := by
  have hH' : A.H k g st.data = [] := by unfold Cut2H.H; rw [hH]; rfl
  have hown : ∀ q, InMem st1.data.dmem (MOf m) q → InOuter J q := fun q hq =>
    ownJ hpre he1 (R := InLim (A.envAt k g st.data) (A.dirty ++ limOf S))
      (hfoot.mono fun a h => by
        rcases h with h | h | h
        · exact .inl h
        · exact .inr h
        · rw [hH'] at h
          obtain ⟨o, ho, -⟩ := h
          cases ho) (fun a h => inLim01 hpre hA hr0 hr1 h01 h) hq
  obtain ⟨e0, -, hsp, hn⟩ := frame hpre
  have hl := lStk_eq
  have hc := cW_eq
  have hcs : cStk = 4096 := rfl
  have e5 : g 5 = reg m .rdi := hA.fixed.regs .rdi
  have e17 : g 17 = rspOf m - BitVec.ofNat 64 96 := hA.fixed.base_eq
  have hb1 : (A.envAt k g st.data).regions[1]? = some (g 5, 144) := by
    show (A.regions g)[1]? = _
    rw [Cut.regions_get, hr1]
    rfl
  have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, 104) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hr0]
    rfl
  have e1 : (rspOf st1.data).toNat = (rspOf m).toNat - 96 := by rw [hr, ← e0]
  refine ⟨he2.same.mono fun a h => ?_, hregs.1, fun q hq hs => he2.kept q (fun h => hq (hown q h)) hs, hregs.2⟩
  rcases h with h | h | h | h | h
  · refine .inl ⟨(1, 0, 144), by simp, g 5, 144, hb1, ?_⟩
    rw [e5]
    have hn' := hpre.1.hNw
    unfold NoWrap at hn'
    change InRange (reg m .rdi) 144 a at h
    rw [X86.Sym.inRange_iff hpre.1.hNw] at h
    dsimp only
    omega
  · exact .inr (.inr (.inr (.inr (hown a h))))
  · unfold X86.Pilot.ExecScalarsMemSpec.Win W at h
    have ew : (rspOf st1.data - BitVec.ofNat 64 (stack + (cStk - 8))).toNat = (rspOf m).toNat - 96 - (stack + 4088) :=
      by rw [toNat_below (by rw [e1]; omega_only [hsp, hl, hcs]), e1, hcs]
    have nw : NoWrap (rspOf st1.data - BitVec.ofNat 64 (stack + (cStk - 8))) (stack + cStk) := by
      unfold NoWrap; rw [ew]; omega_only [hsp, hn, hl, hcs]
    rw [X86.Sym.inRange_iff nw, ew] at h
    by_cases hlo : a.toNat < (rspOf m).toNat - 96
    · refine .inr (.inl ?_)
      have ew' : (rspOf st1.data - BitVec.ofNat 64 (stack + cW)).toNat = (rspOf m).toNat - 96 - (stack + 4088) := by
        rw [toNat_below (by rw [e1]; omega_only [hsp, hl, hc]), e1, hc]
      have nw' : NoWrap (rspOf st1.data - BitVec.ofNat 64 (stack + cW)) (stack + cW) := by
        unfold NoWrap; rw [ew']; omega_only [hsp, hn, hl, hc]
      rw [X86.Sym.inRange_iff nw', ew']
      omega_only [h, hlo, hsp, hl, hc, hcs]
    · refine .inl ⟨(0, 0, 8), by simp, g 17, 104, hb0, ?_⟩
      rw [e17, e0]
      omega_only [h, hlo, hsp, hl, hcs]
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inl h))

end

end X86.Auto.Link
