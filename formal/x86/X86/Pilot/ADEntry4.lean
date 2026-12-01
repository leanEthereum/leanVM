module

public import X86.Pilot.ADEntry3
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s entry: `g_pow`, the count and its padding

`g_pow(npi)` (`step48`), the count absorbed (`step50`), RBX set to three (`step55`), and a turn of the padding's loop
(`absorb(0, 0)` at 56, `turn56`) to the decrement at 62.
-/

namespace X86.Pilot.ADEntry

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
open X86.Pilot.SampleVecModel

@[expose] public section

theorem obs_zero (f : Fs) : obs f 0 = fsAbsorb f 0 0 1 := rfl

theorem obsAll_snoc (f : Fs) (xs : List V) (x : V) : obsAll f (xs ++ [x]) = obs (obsAll f xs) x := by
  unfold obsAll
  rw [List.foldl_append]
  rfl

/-- A frame in region 0 below `R0 + a`. -/
theorem lim_lt {m : MachineData} {lim : List (Nat × Nat × Nat)} {a : Nat}
    (hl : lim.all (fun p => decide (p.2.2 ≤ a)) = true) {q : BitVec 64} (h : InLim m lim q) :
    q.toNat < (R0 m).toNat + a := by
  obtain ⟨p, hp, x, y⟩ := h
  have := of_decide_eq_true (List.all_eq_true.mp hl p hp)
  omega

variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [AllocModel] in
theorem inOf_cnt (m : MachineData) : (inOf m).cnt = ofW (gpowAt m (npi m)) := by simp only [inOf]

/-- The transcript through a walk and a call that both write below 488 only. -/
theorem fs_low (hpre : Pre K Kc m) {d d' : DataMem} {f : Fs} (h : FsAt m d f) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → q.toNat < (R0 m).toNat + 496) : FsAt m d' f :=
  fsAt_keep h hf fun i hi hx => by have := hX _ hx; rw [fs_nat hpre hi] at this; omega

/-! ## `g_pow` -/

/-- After `g_pow` (50): `g_pow(npi)` in RAX. -/
structure A50 (k K : Nat) (m : MachineData) (st : MachineState) : Prop extends EB K m st where
  pc : st.pc = Host.addrOf (k + 50)
  r13 : st.data.regs.get64 .r13 = fa m 488
  rbx : st.data.regs.get64 .rbx = fa m 488
  fs : FsAt m st.data.dmem (f0 (inOf m))
  rax : st.data.regs.get64 .rax = gpowAt m (npi m)

/-- **`g_pow(npi)`** (48 to 50). -/
theorem step48 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {st : MachineState}
    (hA : A48 k K m st) : Eventually stepX (A50 k K m) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, hg, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 50)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 496 := hA.r13.trans (r0_fa m rfl).symm
  have hrbx : st.data.regs.get64 .rbx = R0 m + BitVec.ofNat 64 496 := hA.rbx.trans (r0_fa m rfl).symm
  have hm : Match E S48 st.data := by match_with using [S48] [hrsp, hr13, hrbx] []
  ok_split w48_ok with k48 hbx hdi hsp h13 r0 hww hrg
  walk_open hp w48 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = BitVec.ofNat 64 (npi m) := by
    refine (reg_of hm1 hdi).trans ?_
    show st.data.regs.get64 .r14 = _
    rw [hA.r14]
    exact BitVec.eq_of_toNat_eq (by simp [npi])
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1
    (fun q h => lo_nat hpre (inLim_nat h (by decide)).1 (inLim_nat h (by decide)).2.1) hk1 hm1.df
  refine call_leaf hpc1 hc.gp (gp_pre hpre hE1 hsp1) fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hax, hf2, hsv2⟩ := hq
  have hF : (GPow.F st1.data).toNat = (R0 m).toNat - 104 := (below_r0 hpre hsp1 (by decide)).1
  have hfr2 : ∀ q, InRange (GPow.F st1.data) 104 q → (R0 m).toNat - 104 ≤ q.toNat ∧ q.toNat < (R0 m).toNat := by
    intro q h
    rw [inRange_iff (by omega), hF] at h
    exact ⟨by omega, by omega⟩
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  have hX : ∀ q, InLim m [(0, 0, 8)] q ∨ InRange (GPow.F st1.data) 104 q →
      (R0 m).toNat ≤ q.toNat + 4000 ∧ q.toNat < (R0 m).toNat + 960 ∧
        (q.toNat < (R0 m).toNat + 24 ∨ (R0 m).toNat + 184 ≤ q.toNat) := fun q h => by
    rcases h with h | h
    · exact inLim_nat h (by decide)
    · have := hfr2 q h; omega
  refine ⟨eb_call hpre hA.toEB hf1 hf2 hX hk1 hsv2 hm1.df hsp2' (reg_all hm1 k48 (by simp)), hpc2, ?_, ?_, ?_, ?_⟩
  · rw [hsv2.1 .r13 rfl, reg_of hm1 h13]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)
  · rw [hsv2.1 .rbx rfl, reg_of hm1 hbx]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)
  · refine fs_low hpre hA.fs (hf1.trans hf2) fun q h => ?_
    rcases h with h | h
    · have := lim_lt (m := m) (a := 496) (by decide) h; omega
    · have := hfr2 q h; omega
  · rw [hax]
    exact gpowAt_of hdi1 (fun i hi => hE1.ro (GPow.loT, 524288) (by simp [roL]) i hi)
      (fun i hi => hE1.ro (GPow.hiT, 524288) (by simp [roL]) i hi)

/-! ## The count -/

/-- After the count's `absorb` (55). -/
structure A55 (k K : Nat) (m : MachineData) (st : MachineState) : Prop extends EB K m st where
  pc : st.pc = Host.addrOf (k + 55)
  r13 : st.data.regs.get64 .r13 = fa m 488
  rbx : st.data.regs.get64 .rbx = fa m 488
  fs : FsAt m st.data.dmem (obsAll (f0 (inOf m)) [(inOf m).cnt])

/-- `absorb`'s frame, as numbers. -/
theorem ab_fr (hpre : Pre K Kc m) {d : MachineData} (hsp : rspOf d = R0 m) (hdi : reg d .rdi = fa m 488)
    {q : BitVec 64} (h : InRange (FsAbsorb.selfOf d + BitVec.ofNat 64 24) 208 q ∨ InRange (FsAbsorb.F d) 336 q) :
    ((R0 m).toNat + 520 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 728) ∨
      ((R0 m).toNat - 336 ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨f0, -, f2⟩ := fa_win hpre (o := 488) (n := 232) (by decide)
  obtain ⟨-, -, h3, -, hg, -, hr, -⟩ := geo hpre
  have hF : (FsAbsorb.F d).toNat = (R0 m).toNat - 336 := (below_r0 hpre hsp (by decide)).1
  have hS : FsAbsorb.selfOf d = fa m 488 := hdi
  rcases h with h | h
  · rw [hS, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    exact .inl ⟨by omega, by omega⟩
  · rw [inRange_iff (by omega), hF] at h
    exact .inr ⟨by omega, by omega⟩

/-- **The count absorbed** (50 to 55). -/
theorem step50 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {st : MachineState}
    (hA : A50 k K m st) : Eventually stepX (A55 k K m) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 55)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 496 := hA.r13.trans (r0_fa m rfl).symm
  have hrbx : st.data.regs.get64 .rbx = R0 m + BitVec.ofNat 64 496 := hA.rbx.trans (r0_fa m rfl).symm
  have hm : Match E S50 st.data := by match_with using [S50] [hrsp, hr13, hrbx] []
  ok_split w50_ok with k50 hbx hcx hdx hsi hdi hsp h13 r0 hww hrg
  walk_open hp w50 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 488 := (reg_of hm1 hdi).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1
    (fun q h => lo_nat hpre (inLim_nat h (by decide)).1 (inLim_nat h (by decide)).2.1) hk1 hm1.df
  have hfs1 : FsAt m st1.data.dmem (f0 (inOf m)) :=
    fs_low hpre hA.fs hf1 fun q h => by have := lim_lt (m := m) (a := 496) (by decide) h; omega
  have hp0 : (f0 (inOf m)).pend.toNat ≤ 4 := by
    rw [f0_inOf]; exact (by decide : (0 : BitVec 64).toNat ≤ 4)
  have hP := ab_pre hpre hE1 hsp1 hdi1 hfs1 hp0
  refine call_leaf hpc1 hc.ab hP fun st2 hpc2 hsp2 hq => .done _ ?_
  have hfs2 := ab_fs hpre hsp1 hdi1 hP hq hfs1
  obtain ⟨-, -, hf2, hsv2⟩ := hq
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  refine ⟨eb_call hpre hA.toEB hf1 hf2 (fun q h => ?_) hk1 hsv2 hm1.df hsp2' (reg_all hm1 k50 (by simp)), hpc2,
    ?_, ?_, ?_⟩
  · rcases h with h | h
    · exact inLim_nat h (by decide)
    · rcases ab_fr hpre hsp1 hdi1 h with h | h <;> omega
  · rw [hsv2.1 .r13 rfl, reg_of hm1 h13]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)
  · rw [hsv2.1 .rbx rfl, reg_of hm1 hbx]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)
  · have hsi1 : reg st1.data .rsi = gpowAt m (npi m) := by
      exact (reg_of hm1 hsi).trans hA.rax
    have hdx1 : reg st1.data .rdx = 0 := reg_of hm1 hdx
    have hcx1 : reg st1.data .rcx = 1 := reg_of hm1 hcx
    rw [hsi1, hdx1, hcx1] at hfs2
    show FsAt m _ (obs (f0 (inOf m)) (inOf m).cnt)
    unfold obs
    rw [inOf_cnt, ofW, lo_pair, hi_pair]
    exact hfs2

end

end X86.Pilot.ADEntry
