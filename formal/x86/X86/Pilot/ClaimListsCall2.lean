module

public import X86.Pilot.ClaimListsMid

/-!
# `statement::claim_lists`'s second `__rust_alloc`

`__rust_alloc(64 n2, 1)` from `wM`'s call leaf (`RustAlloc.Post` directly: `out` and the first block were written
before), to `AtC`; then `wC` to the second loop's head.
-/

namespace X86.Pilot.ClaimLists

open X86.Sym X86.Code.F.Statement_claim_lists_04e726e0 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.ClaimListsOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **Back from the second `__rust_alloc`** (directive 86), the block at `p2`. -/
structure AtC (k : Nat) (m : MachineData) (p1 p2 : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 86)
  n0 : n2 m ≠ 0
  rsp : rspOf st.data = G m + BitVec.ofNat 64 16
  rbx : reg st.data .rbx = outOf m
  r12 : reg st.data .r12 = l2 m
  r14 : reg st.data .r14 = src2 m
  rax : reg st.data .rax = p2
  ks : ∀ q ∈ kept2, reg st.data q = reg m q
  cf : CallFrame m (G m) (ws m) st.data
  o0 : word st.data.dmem (outOf m) = l1 m
  o8 : word st.data.dmem (outOf m + BitVec.ofNat 64 8) = p1
  o16 : word st.data.dmem (outOf m + BitVec.ofNat 64 16) = l1 m
  ph : Ph m st.data.dmem p1 (src1 m) (n1 m)
  p0 : p2 ≠ 0
  fresh : Fresh m.dmem st.data.dmem p2 (64 * n2 m)
  ap : n1 m ≠ 0 → Apart p1 (64 * n1 m) p2 (64 * n2 m)
  live : LiveOut m st.data.dmem p1 p2
  frame : SameOutside m.dmem st.data.dmem (Wr m p1 p2)

/-- **From `AtC`**: the traps excluded, the second loop's head. -/
theorem fromAtC {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {p1 p2 : BitVec 64}
    {st : MachineState} (hA : AtC k m p1 p2 st) :
    Eventually (stepX) (fun st' => Head2 k m p1 p2 0 st') st := by
  have hk := hA.cf.kept
  have hwf := E3_wf hpre hk (ret := 0)
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have gal := g.al
  have hm : Match (Env.ofMachine st.data [(G m, 192), (outOf m, 48), (cl m, 48)] (fun _ => 0) 0) SC st.data := by
    match_auto using [SC] [hA.rsp, hA.rbx]
  ok_split wC_ok with hbx hcx hdx hsi hdi hsp h14 h12 hax hks h24 h32 hww hrg
  have hn := hA.n0
  have hl0 : (l2 m).toNat ≠ 0 := hn
  walk_leaves hp wC hwf hA.pc hm []
  · exfalso
    exact hA.p0 (((FromElemUsize.zero_test .rax true hc.1).mp rfl).symm ▸ hA.rax.symm)
  · exfalso
    have h := (FromElemUsize.zero_test .r12 true hc.1).mp rfl
    rw [show (Env.ofMachine st.data [(G m, 192), (outOf m, 48), (cl m, 48)] (fun _ => 0) 0).regs .r12 =
      reg st.data .r12 from rfl, hA.r12] at h
    exact hl0 (by rw [h]; rfl)
  · refine .done _ ?_
    have hk3 := hm'.kept hwf
    have hfB : SameOutside st.data.dmem st'.data.dmem (fun q => (G m).toNat + 24 ≤ q.toNat ∧
        q.toNat < (G m).toNat + 48) :=
      (frR hm' hwf hww (r := 0) rfl rfl).mono fun q ⟨pr, hpr, h1, h2⟩ => by
        simp only [List.mem_singleton] at hpr
        subst hpr
        exact ⟨h1, h2⟩
    obtain ⟨yG, yW, -, yB⟩ := YM_facts hpre
    have hY : ∀ q, ((G m).toNat + 24 ≤ q.toNat ∧ q.toNat < (G m).toNat + 48) → YM m q := fun q h =>
      .inl ⟨by omega, h.2⟩
    have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hfB fun j hj hx => yG _ (hY _ hx)
      ((inRange_iff base_nw).mpr (by
        have b0 := base_nw (self := ‹AllocModel›)
        unfold NoWrap at b0
        rw [toNat_add_ofNat _ _ (by omega)]; omega))
    have oW := hpre.oW
    have onw := hpre.oNw
    unfold Apart at oW
    unfold NoWrap at onw
    have hO : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        word st.data.dmem (outOf m + BitVec.ofNat 64 o) :=
      fun o ho => keepW hfB (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => by
        rw [toNat_add_ofNat _ _ (by omega)]; omega
    have hW : ∀ o, o + 8 ≤ 192 → word st'.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym wC.S2.mem 0 o 8).eval (Env.ofMachine st.data [(G m, 192), (outOf m, 48), (cl m, 48)]
          (fun _ => 0) 0) := fun o ho => hm'.word hwf (r := 0) (sz := 192) (by rw [hrg]; rfl) rfl ho
    have e0 := hO 0 (by decide)
    rw [BitVec.add_zero] at e0
    have hF := hA.fresh
    refine ⟨hpc', by omega, (reg_of hm' hsi).trans rfl, ?_, by ra [hA.r14], by ra [hA.rax], by ra [], by ra [],
      by ra [], by ra [hA.r12], by reg_auto [], fun q hq => (reg_all hm' hks hq).trans (hA.ks q hq),
      X86.Cfg.CallFrame.walk1 (st := st') (r := 0) (sz := 192) hA.cf hm' hwf hww rfl rfl rfl,
      by rw [hW 24 (by decide), h24]; exact hA.r12, by rw [hW 32 (by decide), h32]; exact hA.rax,
      e0.trans hA.o0, (hO 8 (by decide)).trans hA.o8, (hO 16 (by decide)).trans hA.o16,
      hA.ph.keep hfB (fun q hq hx => ?_) hk3, hA.p0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩, hA.ap,
      ⟨fun h => (hlv _).trans (hA.live.1 h), fun h => (hlv _).trans (hA.live.2.1 h),
        fun q h1 h2 => (hlv q).trans (hA.live.2.2 q h1 h2)⟩, fun t ht => absurd ht (by omega),
      (hA.frame.trans hfB).mono fun q hq => ?_⟩
    · show st'.data.regs.get64 .rdi = _
      rw [reg_of hm' hdi]
      show reg st.data .r12 = _
      rw [hA.r12]
      apply BitVec.eq_of_toNat_eq
      simp only [n2, Nat.sub_zero, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (l2 m).isLt).symm
    · have hn1 : n1 m ≠ 0 := by intro h; rw [h] at hq; unfold InRange at hq; omega
      exact yB _ _ _ (hA.ph.2 hn1).2.1 q hq (hY _ hx)
    · rcases hq with hq | hq
      · exact hq
      · exact yW _ _ _ (hY _ hq)

omit [XHostV] in
/-- The second call's frame misses a byte of a range mapped at the call and apart from the stack and registry. -/
theorem miss2 {m : MachineData} (hpre : Pre m) {d d' : DataMem} {p a q : BitVec 64} {n k : Nat}
    (hF : Fresh d d' p n) (hm : Mapped d a k) (hnw : NoWrap a k) (hG : Apart a k base size)
    (hW : Apart a k (WR 176 m) (stack + 216)) (h1 : a.toNat ≤ q.toNat) (h2 : q.toNat < a.toNat + k) :
    ¬(InRange p n q ∨ InRange base size q ∨ InRange (WR 176 m) (stack + 32) q) := by
  have b0 := base_nw (self := ‹AllocModel›)
  have wnw := hpre.stk.wNw
  unfold NoWrap at b0 wnw hnw
  unfold Apart at hG hW
  rintro (hx | hx | hx)
  · refine RustAlloc.not_fresh hF ?_ hx
    have := hm (q.toNat - a.toNat) (by omega)
    rwa [show a + BitVec.ofNat 64 (q.toNat - a.toNat) = q by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  · rw [inRange_iff base_nw] at hx; omega
  · rw [inRange_iff (hpre.stk.wNw.mono (by omega))] at hx; omega

end

end

end X86.Pilot.ClaimLists
