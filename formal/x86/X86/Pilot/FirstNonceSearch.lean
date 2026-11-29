module

public import X86.Pilot.FirstNonce

/-!
# `first_nonce`'s search loop

A turn of the search loop (`search_turn`): the splat copied into the work buffer (`copy_step`), the four nonces written
into lane `a` and the states permuted (`perm_step`), the count of states to test (`count_step`), then the tests
(`test_turn`, looped). `search`: from the loop's head to the return.
-/

namespace X86.Pilot.FirstNonce

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_first_nonce
open X86.Pilot.KeccakF (rcL tbl)
open X86.Pilot.PermuteAvx2 (m0L m1L)
open X86.Pilot.KeccakOutputs (add_ofNat permL SA saves)

@[expose] public section

/-- The frame but lane `a`'s address slot and the splat: what a search turn may write. -/
def Wr (F p : BitVec 64) : Prop :=
  InRange F 1040 p ∨ InRange (F + BitVec.ofNat 64 1048) 72 p ∨ InRange (F + BitVec.ofNat 64 1920) 832 p

theorem wr_of {F p : BitVec 64} (hF : NoWrap F 2752) {lo hi : Nat} (h1 : F.toNat + lo ≤ p.toNat)
    (h2 : p.toNat < F.toNat + hi) (hle : hi ≤ 1040 ∨ (1048 ≤ lo ∧ hi ≤ 1120) ∨ (1920 ≤ lo ∧ hi ≤ 2752)) : Wr F p := by
  unfold NoWrap at hF
  rcases hle with hle | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  · refine .inr (.inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr ?_))
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · refine .inr (.inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr ?_))
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

theorem wr_of_inRange {F p : BitVec 64} (hF : NoWrap F 2752) {o n : Nat} (h : InRange (F + BitVec.ofNat 64 o) n p)
    (hn : 0 < n) (hle : o + n ≤ 1040 ∨ (1048 ≤ o ∧ o + n ≤ 1120) ∨ (1920 ≤ o ∧ o + n ≤ 2752)) : Wr F p := by
  have hF' := hF
  unfold NoWrap at hF'
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  exact wr_of (hi := o + n) hF h.1 (by omega) (by omega)

theorem frame_of_wr {F p : BitVec 64} (hF : NoWrap F 2752) (h : Wr F p) : InRange F 2752 p :=
  h.elim (fun h => h.mono (by omega)) fun h => h.elim (fun h => h.widen (by omega) hF (by omega))
    fun h => h.widen (by omega) hF (by omega)

section
variable [Host]

/-- A walk whose writes `writesWithin` places in the frame but the splat and lane `a`'s address slot changes only
that. -/
theorem frame_wr {F S : BitVec 64} {d d' : MachineData} {Q : SState} {ret : BitVec 64} (hM : MemF F S d.dmem)
    (hm : Match (EF F d ret) Q d') {lim : List (Nat × Nat × Nat)} (hw : writesWithin Q lim = true)
    (hlim : lim.all (fun p => p.1 == 0 && (decide (p.2.2 ≤ 1040) || (decide (1048 ≤ p.2.1) && decide (p.2.2 ≤ 1120)) ||
      (decide (1920 ≤ p.2.1) && decide (p.2.2 ≤ 2752)))) = true) : SameOutside d.dmem d'.dmem (Wr F) := by
  refine (hm.sameOutside_within (wf_EF hM ret) hw).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => ?_
  have h := List.all_eq_true.mp hlim p hp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hr, hle⟩ := h
  rw [hr] at hbq
  simp only [EF, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
  obtain ⟨rfl, rfl⟩ := hbq
  exact wr_of hM.fNw h1 h2 (by omega)

theorem SFix.of_wr {m : MachineData} {F : BitVec 64} {T : KeccakState} {a : Nat} {mask : BitVec 64} {e : Nat}
    {d d' : MachineData} (h : SFix m F T a mask e d) (hW : SameOutside d.dmem d'.dmem (Wr F))
    (hk : Kept d.dmem d'.dmem) (h15 : d'.regs.get64 .r15 = d.regs.get64 .r15)
    (h14 : d'.regs.get64 .r14 = d.regs.get64 .r14) (hsp : rspOf d' = rspOf d)
    (hbp : d'.regs.get64 .rbp = d.regs.get64 .rbp) (hdf : d'.df = d.df) : SFix m F T a mask e d' := by
  have hM := h.mem
  have f0 := hM.fNw
  have s0 := hM.sNw
  have fS := hM.fS
  unfold NoWrap at f0 s0
  unfold Apart at fS
  have hF : SameOutside d.dmem d'.dmem (InRange F 2752) := hW.mono fun q h => frame_of_wr hM.fNw h
  refine ⟨h15.trans h.r15, h14.trans h.r14, hsp.trans h.rsp, hbp.trans h.rbp, hdf.trans h.df, fun j hj s hs => ?_, ?_,
    fun p hp => ?_, ?_, hM.of_frame hF hk, (h.frame.trans hF).mono fun q h => h.elim id .inl, h.kept.trans hk⟩
  · rw [hW.word fun i hi => by unfold Wr; range_omega]
    exact h.splat j hj s hs
  · rw [hW.word fun i hi => by unfold Wr; range_omega]
    exact h.sl16
  · have hp8 : p.2 + 8 ≤ 56 := by
      simp only [X86.Pilot.KeccakOutputs.saves, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hF.word fun i hi => by range_omega]
    exact h.saves p hp
  · rw [hF.word fun i hi => by range_omega]
    exact h.ret

/-- Back from `memcpy`: the splat copied into the work buffer. -/
structure Copied (k : Nat) (m : MachineData) (F : BitVec 64) (T : KeccakState) (a : Nat) (mask : BitVec 64)
    (s e f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 44)
  ge : s ≤ f
  lt : f < e
  e64 : e < 2 ^ 64
  a25 : a < 25
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 f
  r12 : st.data.regs.get64 .r12 = 0
  r13 : st.data.regs.get64 .r13 = F + BitVec.ofNat 64 1920
  fix : SFix m F T a mask e st.data
  buf : ∀ j < 25, ∀ t < 4, word st.data.dmem (F + BitVec.ofNat 64 (1920 + (32 * j + 8 * t))) = (lane T j).toBitVec
  none : ∀ g, s ≤ g → g < f → ¬good T a mask g

/-- Back from `permute`: lane 2 of the four states in the work buffer. -/
structure Permuted (k : Nat) (m : MachineData) (F : BitVec 64) (T : KeccakState) (a : Nat) (mask : BitVec 64)
    (s e f : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 62)
  ge : s ≤ f
  lt : f < e
  e64 : e < 2 ^ 64
  a25 : a < 25
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 f
  r12 : st.data.regs.get64 .r12 = 0
  r13 : st.data.regs.get64 .r13 = F + BitVec.ofNat 64 1920
  fix : SFix m F T a mask e st.data
  out : ∀ t < 4, word st.data.dmem (F + BitVec.ofNat 64 (1984 + 8 * t)) = lane2 T a (f + t)
  none : ∀ g, s ≤ g → g < f → ¬good T a mask g

/-- **The copy**: the splat into the work buffer, by `memcpy`. -/
theorem copy_step {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} {F : BitVec 64} {T : KeccakState} {a : Nat} {mask : BitVec 64} {s e f : Nat}
    (st : MachineState) (hH : LHead k m F T a mask s e f st) :
    Eventually (step1 Host.exe) (Copied k m F T a mask s e f) st := by
  have hfx := hH.fix
  have hM := hfx.mem
  have f0 := hM.fNw
  have fal := hM.fAl
  unfold NoWrap at f0
  have hwf := wf_EF hM (Host.addrOf (k + 44)).toBitVec
  have hm : Match (EF F st.data (Host.addrOf (k + 44)).toBitVec) S39 st.data := by
    have h0 : Match (EF F st.data (Host.addrOf (k + 44)).toBitVec)
        (init [2752] [(.rsp, .ptr 0 1024), (.rdi, .ptr 0 1920), (.rsi, .ptr 0 1120)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, hH.rdi.trans (eval_ptr rfl 1920).symm,
        hH.rsi.trans (eval_ptr rfl 1120).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) hM.fAl
  have hD := fD_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hD
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hD1, hD2⟩, hD3⟩, hD4⟩, hD13⟩, hDbx⟩, hD12⟩, hD14⟩, hD15⟩, hDbp⟩ := hD
  refine walk_then hp fD hwf (by walk_ret) hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hw1 : SameOutside st.data.dmem st1.data.dmem (Wr F) := frame_wr hM hm1 fD_ww (by decide)
  have hsp1 : rspOf st1.data = F + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hD4).trans (eval_ptr rfl 1016)
  have hd1 : Memcpy.dst st1.data = F + BitVec.ofNat 64 1920 := (hm1.regs .rdi _ hD1).trans (eval_ptr rfl 1920)
  have hs1 : Memcpy.src st1.data = F + BitVec.ofNat 64 1120 := (hm1.regs .rsi _ hD2).trans (eval_ptr rfl 1120)
  have hn1 : Memcpy.len st1.data = 800 := by
    unfold Memcpy.len
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hD3]
    rfl
  have hz1 : Memcpy.zone st1.data = F + BitVec.ofNat 64 976 := by
    unfold Memcpy.zone
    rw [hsp1, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 976 + BitVec.ofNat 64 40 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hpre : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm1.df.trans hfx.df⟩ <;> try simp only [hd1, hs1, hn1, hz1]
    · exact (hM.fMap.shift (by omega)).of_kept hk1
    · exact hM.fNw.shift (by omega) (by omega)
    · exact (hM.fMap.shift (by omega)).of_kept hk1
    · exact hM.fNw.shift (by omega) (by omega)
    · range_omega
    · exact (hM.fMap.shift (by omega)).of_kept hk1
    · exact hM.fNw.shift (by omega) (by omega)
    · range_omega
    · range_omega
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]
      omega
  refine call_leaf hpc1 hmc hpre fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hcp, -, hf2, hsv2⟩ := hQ
  rw [hd1, hn1, hz1] at hf2
  rw [hd1, hs1, hn1] at hcp
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hw2 : SameOutside st.data.dmem st2.data.dmem (Wr F) :=
    (hw1.trans hf2).mono fun q h => h.elim id fun h => h.elim (fun h => wr_of_inRange hM.fNw h (by decide) (by omega))
      fun h => wr_of_inRange hM.fNw h (by decide) (by omega)
  refine ⟨hpc2, hH.ge, hH.lt, hH.e64, hH.a25, (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hDbx).trans hH.rbx),
    (hsv2.1 .r12 rfl).trans ((hm1.regs .r12 _ hD12).trans hH.r12),
    (hsv2.1 .r13 rfl).trans ((hm1.regs .r13 _ hD13).trans (eval_ptr rfl 1920)),
    hfx.of_wr hw2 hk2 ((hsv2.1 .r15 rfl).trans (hm1.regs .r15 _ hD15))
      ((hsv2.1 .r14 rfl).trans (hm1.regs .r14 _ hD14)) (hsp2.trans (by rw [hsp1, hfx.rsp, add_ofNat]))
      ((hsv2.1 .rbp rfl).trans (hm1.regs .rbp _ hDbp)) (hsv2.2.2.trans hm1.df), fun j hj t ht => ?_, hH.none⟩
  rw [← add_ofNat, word_of_copy hcp ((hM.fMap.shift (by omega)).of_kept hk2) ((hM.fMap.shift (by omega)).of_kept hk1)
    (o := 32 * j + 8 * t) (by omega), add_ofNat, hw1.word fun i hi => by unfold Wr; range_omega]
  exact hfx.splat j hj t ht

/-- Nonce `t` of the four. -/
theorem nonce_eval {E : Env} {f : Nat} (hb : E.regs .rbx = BitVec.ofNat 64 f) {t : Nat} :
    (nonceS t).eval E = BitVec.ofNat 64 (f + t) := by
  unfold nonceS
  split
  · rename_i h
    subst h
    exact hb
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show E.regs .rbx = _ from hb, ofNat_add_ofNat]

/-- **The nonces and the permutation**: nonce `f + t` into lane `a` of state `t`, then Keccak-f[1600]. -/
theorem perm_step {k : Nat} (hp : Placed code k)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post) {m : MachineData} {F : BitVec 64}
    {T : KeccakState} {a : Nat} {mask : BitVec 64} {s e f : Nat} (st : MachineState)
    (hC : Copied k m F T a mask s e f st) : Eventually (step1 Host.exe) (Permuted k m F T a mask s e f) st := by
  have hfx := hC.fix
  have hM := hfx.mem
  have f0 := hM.fNw
  have fal := hM.fAl
  unfold NoWrap at f0
  have ha := hC.a25
  obtain ⟨lf, hfe, hE⟩ := fE_some ha
  simp only [fELeaf, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true,
    List.mem_range] at hE
  obtain ⟨⟨⟨⟨⟨⟨⟨hstop, hreg⟩, hrdi⟩, hrsp⟩, hr13⟩, hbx, h12, h14, h15, hbp⟩, hnon⟩, hww⟩ := hE
  have hwf := wf_EF hM (Host.addrOf (k + 62)).toBitVec
  have hm : Match (EF F st.data (Host.addrOf (k + 62)).toBitVec) (S44 a) st.data := by
    have h0 : Match (EF F st.data (Host.addrOf (k + 62)).toBitVec)
        (init [2752] [(.rsp, .ptr 0 1024), (.r13, .ptr 0 1920)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, hC.r13.trans (eval_ptr rfl 1920).symm,
        trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) hM.fAl).withKnownWords fun w hw => ?_
    simp only [List.mem_singleton] at hw
    subst hw
    refine ⟨rfl, F, 2752, rfl, hM.fMap.shift (show 1040 + 8 ≤ 2752 by decide), hfx.sl16.trans ?_⟩
    rw [show (1920 + 32 * (a : Int)) = ((1920 + 32 * a : Nat) : Int) by omega]
    exact (eval_ptr rfl _).symm
  refine walk_then hp hfe hwf ⟨by simp only [hstop]; rfl, trivial⟩ hC.pc hm ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  rw [hstop] at hpc3
  have hr0 : lf.S.regions[0]? = some 2752 := by rw [hreg]; rfl
  have hk3 : Kept st.data.dmem st3.data.dmem := hm3.kept hwf
  have hraw := hm3.sameOutside_within hwf hww
  have hw3 : SameOutside st.data.dmem st3.data.dmem (Wr F) := hraw.mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl <;>
    · simp only [EF, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact wr_of hM.fNw h1 h2 (by dsimp only; omega)
  have hkeep : ∀ j < 25, j ≠ a → ∀ t < 4,
      word st3.data.dmem (F + BitVec.ofNat 64 (1920 + (32 * j + 8 * t))) = (lane T j).toBitVec := by
    intro j hj hja t ht
    refine (hraw.word fun i hi h => ?_).trans (hC.buf j hj t ht)
    obtain ⟨p, hp', b, sz, hbq, h1, h2⟩ := h
    simp (disch := omega) only [← add_ofNat_add, toNat_add_ofNat] at h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl <;>
    · simp only [EF, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      dsimp only at h1 h2
      omega
  have hlane : ∀ t < 4, word st3.data.dmem (F + BitVec.ofNat 64 (1920 + (32 * a + 8 * t))) =
      BitVec.ofNat 64 (f + t) := by
    intro t ht
    rw [show 1920 + (32 * a + 8 * t) = 1920 + 32 * a + 8 * t by omega, hm3.word hwf hr0 rfl (by omega), hnon t ht]
    exact nonce_eval hC.rbx
  have hsp3 : rspOf st3.data = F + BitVec.ofNat 64 1016 := (hm3.regs .rsp _ hrsp).trans (eval_ptr rfl 1016)
  have ha3 : X86.Pilot.KeccakF.a st3.data = F + BitVec.ofNat 64 1920 :=
    (hm3.regs .rdi _ hrdi).trans (eval_ptr rfl 1920)
  have hG3 : PermuteAvx2.G st3.data = F + BitVec.ofNat 64 176 := by
    unfold PermuteAvx2.G
    rw [hsp3, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 176 + BitVec.ofNat 64 840 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hM3 := hM.of_frame (hw3.mono fun q h => frame_of_wr hM.fNw h) hk3
  have r0 := hM.rcNw
  have h0n := hM.m0Nw
  have h1n := hM.m1Nw
  have a4 := hM.fRc
  have a5 := hM.fM0
  have a6 := hM.fM1
  unfold NoWrap at r0 h0n h1n
  unfold Apart at a4 a5 a6
  have hpreP : PermuteAvx2.Pre st3.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hM3.rcAt, hM3.rcNw, hM3.m0At, hM3.m0Nw, hM3.m0Al, hM3.m1At, hM3.m1Nw, hM3.m1Al,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hM3.rcM0, hM3.rcM1, hM3.m0M1⟩ <;> try simp only [ha3, hG3]
    · exact hM3.fMap.shift (by omega)
    · exact hM3.fNw.shift (by omega) (by omega)
    · rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hsp3, toNat_add_ofNat _ _ (by omega)]
      omega
    · exact hM3.fMap.shift (by omega)
    · exact hM3.fNw.shift (by omega) (by omega)
    all_goals range_omega
  have hAt : ∀ t < 4, PermuteAvx2.At st3.data t = setLane T a (UInt64.ofBitVec (BitVec.ofNat 64 (f + t))) := by
    intro t ht
    unfold PermuteAvx2.At setLane
    refine congrArg Vector.ofFn (funext fun j => ?_)
    rw [ha3, add_ofNat]
    split
    · rename_i hj
      rw [hj, hlane t ht]
    · rename_i hj
      rw [hkeep j.val j.isLt hj t ht]
  refine call_leaf hpc3 hpm hpreP fun st4 hpc4 hsp4 hQ => .done _ ?_
  obtain ⟨hout, hf4, hsv4⟩ := hQ
  rw [ha3, hG3] at hf4
  simp only [ha3] at hout
  have hw4 : SameOutside st.data.dmem st4.data.dmem (Wr F) :=
    (hw3.trans hf4).mono fun q h => h.elim id fun h => h.elim (fun h => wr_of_inRange hM.fNw h (by decide) (by omega))
      fun h => wr_of_inRange hM.fNw h (by decide) (by omega)
  refine ⟨hpc4, hC.ge, hC.lt, hC.e64, hC.a25, (hsv4.1 .rbx rfl).trans ((hm3.regs .rbx _ hbx).trans hC.rbx),
    (hsv4.1 .r12 rfl).trans ((hm3.regs .r12 _ h12).trans hC.r12),
    (hsv4.1 .r13 rfl).trans ((hm3.regs .r13 _ hr13).trans (eval_ptr rfl 1920)),
    hfx.of_wr hw4 (hk3.trans hsv4.2.1) ((hsv4.1 .r15 rfl).trans (hm3.regs .r15 _ h15))
      ((hsv4.1 .r14 rfl).trans (hm3.regs .r14 _ h14)) (hsp4.trans (by rw [hsp3, hfx.rsp, add_ofNat]))
      ((hsv4.1 .rbp rfl).trans (hm3.regs .rbp _ hbp)) (hsv4.2.2.trans hm3.df), fun t ht => ?_, hC.none⟩
  have := hout t ht 2 (by decide)
  rw [add_ofNat, hAt t ht, show 1920 + (32 * 2 + 8 * t) = 1984 + 8 * t by omega] at this
  exact this

/-- The count of states to test. -/
theorem min_eval {E : Env} {e f : Nat} (hfe : f < e) (he : e < 2 ^ 64) (h15 : E.regs .r15 = BitVec.ofNat 64 e)
    (hb : E.regs .rbx = BitVec.ofNat 64 f) : minS.eval E = BitVec.ofNat 64 (min (e - f) 4) := by
  have hsub : E.regs .r15 - E.regs .rbx = BitVec.ofNat 64 (e - f) := by
    rw [h15, hb]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  simp only [minS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hsub, BitVec.ult,
    BitVec.toNat_ofNat, Width.bits]
  split
  · rename_i hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc
    congr 1
    omega
  · rename_i hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hc
    congr 1
    omega

theorem cnt_eval {E : Env} {e f : Nat} (hfe : f < e) (he : e < 2 ^ 64) (h15 : E.regs .r15 = BitVec.ofNat 64 e)
    (hb : E.regs .rbx = BitVec.ofNat 64 f) : cntS.eval E = BitVec.ofNat 64 (8 * (min (e - f) 4 - 0)) := by
  show BinOp.apply .shl .W32 (minS.eval E) (BitVec.ofNat 64 3) = _
  rw [min_eval hfe he h15 hb]
  have : min (e - f) 4 = 1 ∨ min (e - f) 4 = 2 ∨ min (e - f) 4 = 3 ∨ min (e - f) 4 = 4 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> rfl

/-- **The count**: the four lanes 2 into the slots, the count of states to test into RAX. -/
theorem count_step {k : Nat} (hp : Placed code k) {m : MachineData} {F : BitVec 64} {T : KeccakState} {a : Nat}
    {mask : BitVec 64} {s e f : Nat} (st : MachineState) (hP : Permuted k m F T a mask s e f st) :
    Eventually (step1 Host.exe) (IHead k m F T a mask s e f 0) st := by
  have hfx := hP.fix
  have hM := hfx.mem
  have f0 := hM.fNw
  unfold NoWrap at f0
  have hlt := hP.lt
  have he64 := hP.e64
  have hwf := wf_EF hM 0
  have hm : Match (EF F st.data 0) S62 st.data := by
    have h0 : Match (EF F st.data 0) (init [2752] [(.rsp, .ptr 0 1024), (.r13, .ptr 0 1920)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, hP.r13.trans (eval_ptr rfl 1920).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) hM.fAl
  have hF := fF_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true,
    List.mem_range] at hF
  obtain ⟨⟨⟨⟨⟨hrax, hrdx⟩, hbx, h12, h14, h15, hbp⟩, hrsp⟩, hr13⟩, hsl⟩ := hF
  refine walk_then hp fF hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hw1 : SameOutside st.data.dmem st1.data.dmem (Wr F) := frame_wr hM hm1 fF_ww (by decide)
  refine ⟨hpc1, hP.ge, hP.lt, hP.e64, hP.a25, by omega, (hm1.regs .rbx _ hbx).trans hP.rbx,
    (hm1.regs .r12 _ h12).trans hP.r12, (hm1.regs .r13 _ hr13).trans (eval_ptr rfl 1920),
    (hm1.regs .rdx _ hrdx).trans rfl, (hm1.regs .rax _ hrax).trans (cnt_eval hlt he64 hfx.r15 hP.rbx),
    hfx.of_wr hw1 hk1 (hm1.regs .r15 _ h15) (hm1.regs .r14 _ h14)
      ((hm1.regs .rsp _ hrsp).trans ((eval_ptr rfl 1024).trans hfx.rsp.symm)) (hm1.regs .rbp _ hbp) hm1.df,
    fun j hj => ?_, fun g h1 h2 => hP.none g h1 (by omega)⟩
  rw [hm1.word hwf (r := 0) (o := 1056 + 8 * j) (sz := 2752) fF_reg rfl (by omega), hsl j hj]
  show (EF F st.data 0).load 0 (1984 + 8 * j) 8 = _
  rw [load_eq (r := 0) rfl hM.fMap (by omega)]
  exact hP.out j hj

/-- **A turn of the search**: the four nonces from `f` tested; the first that passes returned, or the range's end
returned, or the loop's head with the next four. -/
theorem search_turn {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post) {m : MachineData} {F : BitVec 64}
    {T : KeccakState} {a : Nat} {mask : BitVec 64} {s e f : Nat} (st : MachineState)
    (hH : LHead k m F T a mask s e f st) :
    Eventually (step1 Host.exe) (fun st' => Ret k m F T a mask s e st' ∨ LHead k m F T a mask s e (f + 4) st') st :=
  Eventually.bind (copy_step hp hmc st hH) fun st1 h1 =>
    Eventually.bind (perm_step hp hpm st1 h1) fun st2 h2 =>
      Eventually.bind (count_step hp st2 h2) fun st3 h3 =>
        Sym.loop (Q := fun st' => Ret k m F T a mask s e st' ∨ LHead k m F T a mask s e (f + 4) st')
          (fun j st => ∃ i, j = 4 - i ∧ IHead k m F T a mask s e f i st)
          (fun _ st ⟨i, hj, hI⟩ => Eventually.mono (test_turn hp st hI) fun st' h =>
            h.elim (fun ⟨hi, hI'⟩ => .inr ⟨4 - (i + 1), by omega, i + 1, rfl, hI'⟩) .inl)
          ⟨0, rfl, h3⟩

/-- **The search**: from the loop's head, the first nonce of the range that passes, or none. -/
theorem search {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post) {m : MachineData} {F : BitVec 64}
    {T : KeccakState} {a : Nat} {mask : BitVec 64} {s e f : Nat} (st : MachineState)
    (hH : LHead k m F T a mask s e f st) : Eventually (step1 Host.exe) (Ret k m F T a mask s e) st :=
  Sym.loop (Q := Ret k m F T a mask s e) (fun j st => ∃ f, j = e - f ∧ LHead k m F T a mask s e f st)
    (fun _ st ⟨f, hj, hH⟩ => Eventually.mono (search_turn hp hmc hpm st hH) fun st' h =>
      h.elim .inl fun hH' => .inr ⟨e - (f + 4), by have := hH.lt; have := hH'.lt; omega, f + 4, rfl, hH'⟩)
    ⟨f, rfl, hH⟩

end

end

end X86.Pilot.FirstNonce
