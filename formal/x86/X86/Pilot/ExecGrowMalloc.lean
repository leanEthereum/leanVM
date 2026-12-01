module

public import X86.Pilot.ExecGrowDefs
public meta import X86.Code.F.Grow_f4b3744c
public meta import X86.Sym

/-!
# `cpu::execute::Mem::grow`: the head to the fill

From the loop's head: `malloc` of a page (`wH`, nonnull), the page's vector on the stack and the fill's head with no
cell written (`wM`), as `Fl m h p 0`.
-/

namespace X86.Pilot.ExecGrow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecGrowWalks X86.Code.F.Grow_f4b3744c

@[expose] public section

variable [AllocModel]

/-- The frame is data memory at the head. -/
theorem frameH {m : MachineData} (hpre : Pre m) {d : DataMem} (hh : HdM m d) :
    Mapped d (F m) 96 ∧ NoWrap (F m) 96 := by
  obtain ⟨hF, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := geo hpre
  have hn : NoWrap (W 296 m) (stack + 304) := by unfold NoWrap; exec_omega
  exact part_ok hh.wM hn (Kept.refl _) (by omega) (by exec_omega)

/-- A range of the frame is in the window below the return address. -/
theorem fInW {m : MachineData} (hpre : Pre m) {q : BitVec 64} {lo hi : Nat} (hhi : hi ≤ 88)
    (h : InRange (F m + BitVec.ofNat 64 lo) (hi - lo) q) : InRange (W 296 m) (stack + 296) q := by
  obtain ⟨hF, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := geo hpre
  rcases Nat.lt_or_ge lo hi with hl | hl
  · rw [inRange_add_iff (by exec_omega)] at h
    rw [inRange_iff (by exec_omega)]
    exec_omega
  · unfold InRange at h
    omega

/-- `malloc`'s window is in the frame's window. -/
theorem winIn {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = F m + BitVec.ofNat 64 8) :
    (win d).toNat = (W 296 m).toNat + 216 ∧ stack ≤ (rspOf d).toNat := by
  obtain ⟨hF, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := geo hpre
  have e : (rspOf d).toNat = (F m).toNat + 8 := by rw [hsp, toNat_add_ofNat _ _ (by exec_omega)]
  refine ⟨?_, by omega⟩
  unfold win
  rw [toNat_below (by omega), e]
  omega

variable [XHostV]

/-- **The head to the fill**: `malloc` of a page, the fill's head with no cell written. -/
theorem toFill {k : Nat} (hp : Placed code k)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (NonNull Alloc.MallocPost)) {m : MachineData} (hpre : Pre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 13)) (hx : Fx m st.data)
    (hr15 : reg st.data .r15 = BitVec.ofNat 64 (lenAt st.data.dmem (MOf m)))
    (hlt : lenAt st.data.dmem (MOf m) ≤ idxOf m / 65536) (hh : HdM m st.data.dmem) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 23) ∧
      ∃ p, Fl m st.data.dmem p 0 st'.data) st := by
  obtain ⟨hF, hW, h0, w0, mN, mW, wG, mG, b0, al, fw⟩ := geo hpre
  obtain ⟨hFm, hFn⟩ := frameH hpre hh
  have hal : (F m).toNat % 16 = 0 := by omega
  have hrsp := hx.rsp
  let E := Env.ofMachine st.data [(F m, 96)] (fun _ => 0) (Host.addrOf (k + 16)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SH st.data := by match_auto using [SH] [hrsp]
  ok_split wH_ok with hcs1 hdi1 hsp1 hret1 hww1 hr1
  walk_leaves hp wH hwf hpc hm []
  have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (F m + BitVec.ofNat 64 8) (16 - 8)) :=
    hm'.sameOutside_range hwf hww1 (r := 0) (sz := 96) rfl (hFn.mono (by decide)) (by decide)
  have hsp1' : rspOf st'.data = F m + BitVec.ofNat 64 8 := (reg_of hm' hsp1).trans (eval_ptr rfl 8)
  obtain ⟨hwin, hsps⟩ := winIn hpre hsp1'
  have hwM1 : Mapped st'.data.dmem (W 296 m) (stack + 304) := hh.wM.of_kept hk1
  have hwN : NoWrap (W 296 m) (stack + 304) := by unfold NoWrap; exec_omega
  refine call_leaf (env := E) hpc' hmal ⟨hsps, ?_, ?_, ?_, hm'.df.trans (hx.df.trans hpre.stk.df)⟩
    fun st2 hpc2 hsp2 hq => ?_
  · exact mapped_sub hwM1 hwN (by omega) (by exec_omega)
  · unfold NoWrap; exec_omega
  · unfold Apart; exec_omega
  obtain ⟨⟨-, hok, hsv⟩, hnz⟩ := hq
  obtain ⟨hFr, -, hAdd, hAF⟩ := hok hnz
  have hdi : reg st'.data .rdi = BitVec.ofNat 64 1572864 := reg_of hm' hdi1
  rw [hdi, BitVec.toNat_ofNat] at hFr hAdd hAF
  have hk2 : Kept st'.data.dmem st2.data.dmem := hsv.2.1
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := fun q hq =>
    (hsv.1 q hq).trans (reg_cs hm' hcs1 hq)
  have hsp2' : rspOf st2.data = F m + BitVec.ofNat 64 16 := by
    rw [hsp2, hsp1', BitVec.add_assoc]; rfl
  have hFm2 : Mapped st2.data.dmem (F m) 96 := (hFm.of_kept hk1).of_kept hk2
  let E2 := Env.ofMachine st2.data [(F m, 96)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hFm2, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm2 : Match E2 SH st2.data := by match_auto using [SH] [hsp2']
  have hpz : (st2.data.regs.get64 .rax).toNat ≠ 0 := fun h => hnz (BitVec.eq_of_toNat_eq h)
  ok_split wM_ok with hcs3 hk3 hcx3 hv3 hsp3 hw56 hw48 hw40 hww3 hr3
  walk_leaves hp wM hwf2 hpc2 hm2 [BitVec.and_self] as st3 hm3 hc3 hpc3
  have hk3' : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (F m + BitVec.ofNat 64 40) (64 - 40)) :=
    hm3.sameOutside_range hwf2 hww3 (r := 0) (sz := 96) rfl (hFn.mono (by decide)) (by decide)
  have hgF : ∀ i < 96, ¬InRange (reg st2.data .rax) 1572864 (F m + BitVec.ofNat 64 i) := fun i hi h => by
    obtain ⟨hi', hq⟩ := inRange_eq h
    have e := hFr.2.1 _ hi'
    rw [hq] at e
    have := hk1 _ (hFm i hi)
    rw [e] at this
    exact absurd this (by decide)
  have hwF : ∀ i < 96, 8 ≤ i → ¬InRange (win st'.data) stack (F m + BitVec.ofNat 64 i) := fun i hi h8 h => by
    rw [inRange_iff (by exec_omega), toNat_add_ofNat _ _ (by exec_omega)] at h
    omega
  have hgG : ∀ i < 96, ¬InRange base size (F m + BitVec.ofNat 64 i) := fun i hi h => by
    rw [inRange_iff (by exec_omega), toNat_add_ofNat _ _ (by exec_omega)] at h
    exec_omega
  have hcs' : ∀ q, calleeSaved q = true → reg st3.data q = reg st.data q := fun q hq =>
    (reg_cs hm3 hcs3 hq).trans (hcs q hq)
  have hregG : ∀ i < size, ¬InRange (F m + BitVec.ofNat 64 8) (16 - 8) (base + BitVec.ofNat 64 i) := fun i hi h => by
    rw [inRange_add_iff (by exec_omega), toNat_add_ofNat _ _ (by exec_omega)] at h
    exec_omega
  have hregG3 : ∀ i < size, ¬InRange (F m + BitVec.ofNat 64 40) (64 - 40) (base + BitVec.ofNat 64 i) :=
    fun i hi h => by
      rw [inRange_add_iff (by exec_omega), toNat_add_ofNat _ _ (by exec_omega)] at h
      exec_omega
  have hl1 := live_eq hf1 hregG
  have hl3 := live_eq hf3 hregG3
  have hW3 : ∀ o, o + 8 ≤ 96 → word st3.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wM.S1.mem 0 o 8).eval E2 :=
    fun o ho => hm3.word hwf2 (r := 0) (sz := 96) (by rw [hr3]; rfl) rfl ho
  refine .done _ ⟨hpc3, reg st2.data .rax, ⟨⟨by rw [hcs' _ rfl]; exact hx.rbx, by rw [hcs' _ rfl]; exact hx.r14,
    by rw [hcs' _ rfl]; exact hx.rbp, by rw [hcs' _ rfl]; exact hx.r12, by rw [hcs' _ rfl]; exact hx.r13,
    (reg_of hm3 hsp3).trans (eval_ptr rfl 16), ?_, hm3.df.trans (hsv.2.2.trans (hm'.df.trans hx.df))⟩,
    by rw [hcs' _ rfl]; exact hr15, hlt, hh, reg_all hm3 hk3 (by simp), (reg_of hm3 hcx3).trans rfl, by decide,
    by rw [hm3.vregs .mm0 _ hv3]; exact eval_zeroLanes, ?_, hnz, hFr.1, fun i hi => ?_,
    hFr.2.2.1.of_kept hk3', hFr.2.2.2, by rw [hl3]; exact hAdd.1, fun q hq => by rw [hl3, hAdd.2 q hq, hl1],
    fun i hi => absurd hi (by omega), ?_, (hk1.trans hk2).trans hk3'⟩⟩
  · -- the frame's words
    refine ((hx.words.keep hf1 fun p hp i hi h => ?_).keep hAF fun p hp i hi h => ?_).keep hf3 fun p hp i hi h => ?_
    all_goals
      have ho : 64 ≤ p.1 ∧ p.1 ≤ 88 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> simp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    · rw [inRange_add_iff (by exec_omega), toNat_add_ofNat _ _ (by exec_omega)] at h
      omega
    · rcases h with h | h | h
      · exact hgF _ (by omega) h
      · exact hgG _ (by omega) h
      · exact hwF _ (by omega) (by omega) h
    · rw [inRange_add_iff (by exec_omega), toNat_add_ofNat _ _ (by exec_omega)] at h
      omega
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (hW3 40 (by decide)).trans (by rw [hw40]; rfl)
    · exact (hW3 48 (by decide)).trans (by rw [hw48]; rfl)
    · exact (hW3 56 (by decide)).trans (by rw [hw56]; rfl)
  · rcases hs : st.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk1 _ (by rw [hs]; rfl)
      rw [hFr.2.1 i hi] at this
      exact absurd this (by decide)
  · -- data memory outside the registry and the window kept
    have e1 : Ext st.data.dmem st'.data.dmem fun q => InRange (W 296 m) (stack + 296) q :=
      (Ext.of_same hf1).mono fun q h _ => fInW hpre (by decide) h
    have e2 : Ext st'.data.dmem st2.data.dmem fun q => InRange base size q ∨ InRange (W 296 m) (stack + 296) q :=
      (Ext.of_same hAF).mono fun q h hs => by
        rcases h with h | h | h
        · obtain ⟨hi', hq⟩ := inRange_eq h
          have e := hFr.2.1 _ hi'
          rw [← hq, e] at hs
          exact absurd hs (by decide)
        · exact .inl h
        · refine .inr ?_
          rw [inRange_iff (by exec_omega)] at h ⊢
          exec_omega
    have e3 : Ext st2.data.dmem st3.data.dmem fun q => InRange (W 296 m) (stack + 296) q :=
      (Ext.of_same hf3).mono fun q h _ => fInW hpre (by decide) h
    exact ((e1.trans e2).trans e3).mono fun q h _ => by
      rcases h with (h | h | h) | h
      · exact .inr h
      · exact .inl h
      · exact .inr h
      · exact .inr h

end

end X86.Pilot.ExecGrow
