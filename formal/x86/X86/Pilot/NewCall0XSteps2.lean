module

public import X86.Pilot.NewCall0XSteps1
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's error, freeing the hints' block

`s1180`: with no block (capacity zero) the error's store; else `free` of the hints' block, to 1184.
-/

namespace X86.Pilot.NewCall0XSteps2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0W4

@[expose] public section

variable [AllocModel]

/-- What `free(p)` of a block `n` leaves, null or not, as one frame. -/
theorem free_post {m1 m2 : MachineData} {n : Nat} (hl : live m1.dmem (reg m1 .rdi) = some n)
    (hQ : FreePost m1 m2) :
    SameOutside m1.dmem m2.dmem (fun q => InRange (reg m1 .rdi) n q ∨ InRange base size q ∨
      InRange (win m1) stack q) ∧ (∀ r, calleeSaved r = true → reg m2 r = reg m1 r) ∧
    (∀ q, ¬InRange (reg m1 .rdi) n q → (m1.dmem.get? q).isSome → (m2.dmem.get? q).isSome) ∧ m2.df = m1.df ∧
    ∀ q, q ≠ reg m1 .rdi → live m2.dmem q = live m1.dmem q := by
  by_cases h0 : reg m1 .rdi = 0
  · obtain ⟨hs, hf, hc, hk, hdf⟩ := hQ.1 h0
    exact ⟨hf.mono fun q hq => hq.elim (fun h => h.elim) .inr, hc, fun q _ => hk q (fun h => h), hdf,
      fun q _ => hs q⟩
  · obtain ⟨-, -, hlv, hf, hc, hk, hdf⟩ := hQ.2 n hl h0
    exact ⟨hf, hc, hk, hdf, hlv⟩

variable [XHost]

/-- **The error: freeing the hints' block if any** (1180 to 1184 or 1628). -/
theorem s1180 {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost) : S1180 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hr := (rspOf m).isLt
  obtain ⟨hmR, -⟩ := mapR hpre hX.xb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1184)).toBitVec
  have hwf : E.WF := env0 hpre hX.xb.cf.kept _
  have hm : Match E S1180 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.r13.trans (sp_r m 1231)).trans (eval_ptr rfl 1247).symm, hX.xb.rsp.trans (eval_ptr rfl 16).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hcap : E.load 0 192 8 = BitVec.ofNat 64 (capAt st.data.dmem (SP m + BitVec.ofNat 64 176)) := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 176]
    exact toN _
  have hc64 : capAt st.data.dmem (SP m + BitVec.ofNat 64 176) < 2 ^ 64 := (word _ _).isLt
  ok_split w1180_ok with kp0 sp0 r80 r90 r120 r130 r150 mem0 rg0 kp1 rdi1 sp1 r121 r131 ra1 ww1 rg1
  walk_open hp w1180 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- No block: the error's store.
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    have hB := xb_dmem hX.xb he hm1.df hsp
    refine .done _ (.inr ⟨hpc1, (reg_of hm1 r120).trans (eval_ptr rfl 1232),
      (reg_of hm1 r130).trans (eval_ptr rfl 1247), (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp, hsp,
      hB.cf, hB.cst, hB.c1176, hB.fr, hB.kp, hB.lv, ?_, fun x hx => ?_⟩)
    · simp only [RVx, hX.bad]
      show [st1.data.regs.get64 .r15, st1.data.regs.get64 .r8] = _
      rw [reg_of hm1 r150, reg_of hm1 r80]
      rfl
    · simp only [BLx, hX.bad, List.not_mem_nil] at hx
  · -- The block: `free`.
    have hc : capAt st.data.dmem (SP m + BitVec.ofNat 64 176) ≠ 0 := by leaf_only hc1 [hcap] [hc64]
    have hFB := hX.blk hc
    have hnw := hFB.nw
    unfold NoWrap at hnw
    have hk1 := hm1.kept hwf
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun ⟨q, hq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      dsimp only at h1 h2
      exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
    have hrdi : reg st1.data .rdi = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 176) :=
      (reg_of hm1 rdi1).trans hX.rbx
    have hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8 := (reg_of hm1 sp1).trans (eval_ptr rfl 8)
    have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
    have hst : stack < 2 ^ 64 := by omega
    have hwin : (win st1.data).toNat = (R m).toNat + 8 - stack := by
      unfold win
      rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hst]
      omega
    have hW := part_ok hpre.kMap hpre.kNw (hX.xb.cf.kept.trans hk1) (b := win st1.data) (n := stack + 8)
      (by omega) (by omega)
    have hW0 := part_ok (z_d0 hpre hX.xb) hpre.kNw (Kept.refl _) (b := win st1.data) (n := stack + 8)
      (by omega) (by omega)
    have hkG := hpre.kG
    unfold Apart at hkG
    have hbnw := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hbnw
    have hpw : Apart (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 176))
        (capAt st.data.dmem (SP m + BitVec.ofNat 64 176) * 48) (win st1.data) (stack + 8) :=
      apart_fresh hFB.pos (by omega) hFB.nw hFB.fresh hW0.1
    have hpre1 : FreePre st1.data := by
      refine ⟨⟨by rw [hsp1, hR8]; omega, hW.1, hW.2, ?_, hm1.df.trans (hX.xb.cf.df.trans hpre.df)⟩,
        .inr ⟨capAt st.data.dmem (SP m + BitVec.ofNat 64 176) * 48, ?_⟩⟩
      · unfold Apart
        omega
      · rw [Owned, hrdi, hlv1]
        exact ⟨hFB.lv, hFB.map.of_kept hk1, hFB.nw, hFB.rg, hpw⟩
    refine call_leaf hpc1 hfree hpre1 fun st2 hpc2 hsp2 hQ => .done _ ?_
    obtain ⟨hf2, hcs, hk2, hdf2, hlv2⟩ := free_post (n := capAt st.data.dmem (SP m + BitVec.ofNat 64 176) * 48)
      (by rw [hrdi, hlv1]; exact hFB.lv) hQ
    rw [hrdi] at hf2 hk2 hlv2
    have hpd0 : d0.get? (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 176)) = none := by
      have := hFB.fresh 0 hFB.pos
      rwa [BitVec.add_zero] at this
    have hw2 := hpw
    unfold Apart at hw2
    refine .inl ⟨hpc2, xb_move hpre hX.xb (hf1.trans hf2) (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
      (hdf2.trans hm1.df) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) (fun q hq => ?_), hX.bad,
      (hcs .r12 rfl).trans ((reg_of hm1 r121).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
      (hcs .r13 rfl).trans ((reg_of hm1 r131).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm)),
      (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp)⟩
    · rcases hq with ⟨q', hq', h1, h2⟩ | hq | hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        subst hq'
        dsimp only at h1 h2
        exact .inl (r_in_Z hpre (by omega) (by omega))
      · exact .inr (.inr (fresh_at hFB.fresh hq))
      · exact .inr (.inl hq)
      · rw [inRange_iff (by omega), hwin] at hq
        exact .inl (by rw [inRange_iff g4]; omega)
    · rcases hq with ⟨q', hq', h1, h2⟩ | hq | hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
        subst hq'
        dsimp only at h1 h2
        intro o ho
        have : 832 ≤ o := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
        omega
      · exact fresh_xbO hpre hX.xb hFB.pos hFB.nw hFB.fresh hq
      · intro o ho
        have : o + 8 ≤ 3392 := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
        rw [inRange_iff hbnw] at hq
        omega
      · intro o ho
        have : 832 ≤ o := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
        rw [inRange_iff (by omega), hwin] at hq
        omega
    · have h1 := hk1 q (hX.xb.kp q hq)
      refine hk2 q (fun hin => ?_) h1
      rw [fresh_at hFB.fresh hin] at hq
      exact absurd hq (by decide)
    · have hne : q ≠ ptrAt st.data.dmem (SP m + BitVec.ofNat 64 176) := fun e => by
        rw [e, hpd0] at hq
        exact absurd hq (by decide)
      rw [hlv2 q hne, hlv1]

end

end X86.Pilot.NewCall0XSteps2
