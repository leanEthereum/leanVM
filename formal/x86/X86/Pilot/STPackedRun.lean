module

public import X86.Pilot.STPackedSpec
public meta import X86.Code.F.Push_packed_e3db89c8
public meta import X86.Sym

/-!
# Pilot: `Hints::push_packed`, the contract

Walk `wA` to `malloc`, `wB` to `Hints::push` (the copy and the header; `KP` at the call), `wC` the pops, the frame's
words kept across `Hints::push` by `STKAt.after`.
-/

namespace X86.Pilot.STPacked

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STKAt
  X86.Pilot.STPackedWalks X86.Code.F.Push_packed_e3db89c8

@[expose] public section

variable [AllocModel] [XHostV]

/-- From `Hints::push`'s return: the pops, the return. -/
theorem tail {k : Nat} (hp : Placed code k) {m m3 : MachineData} (hpre : Pre m) {p : BitVec 64} (hKP : KP m m3 p)
    (hcf3 : CallFrame m (R 64 m) (ws m) m3) (hk3r : ∀ r ∈ kept2, reg m3 r = reg m r) (hdf3 : m3.df = m.df)
    {st4 : MachineState} (hpc4 : st4.pc = Host.addrOf (k + 25)) (hsp4' : rspOf st4.data = R 64 m + 8#64)
    (hq4 : STPush.PostF m3 st4.data) :
    Eventually stepX (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) st4 := by
  have hs := hpre.stk
  obtain ⟨-, hRn⟩ := (Stk.mono hs (by omega) : Stk 64 m).frame
  have hq4' := hq4
  obtain ⟨⟨_, _, _, _, _, hcs4, _, hdf4⟩, hfP⟩ := hq4'
  obtain ⟨hRm4, hwa⟩ := after hKP hs hpre.far hfP
  have hws4 : WordsAt st4.data.dmem (R 64 m) (ws m) := hwa (ws m) (fun q hq => by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp) hcf3.words
  let EC := Env.ofMachine st4.data [(R 64 m, 72)] (fun _ => 0) 0
  have hwfC : EC.WF := Env.wf_of ⟨⟨hRm4, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmC : Match EC SC st4.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp4'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wC_ok with hspC hpopC hwwC hrC
  have hw4 : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ ws m → word st4.data.dmem (R 64 m + BitVec.ofNat 64 o) = v :=
    fun h => hws4 _ h
  refine walk_then hp wC hwfC (by walk_ret) hpc4 hmC ⟨fun st5 ⟨hm5, _, hpc5⟩ => .done _ ?_, trivial⟩
  refine ⟨exit_ret (r := 0) rfl hRm4 (o := 64) (by decide) (hw4 (by simp [ws])) hpc5,
    exit_rsp hm5 rfl hspC (k := 72) (by rw [← r_add 64 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
    m3, p, st4.data, hKP, hq4,
    (hm5.sameOutside_within hwfC hwwC).mono fun q ⟨pr, hpr, _⟩ => by simp at hpr,
    exit_saved hm5 rfl hRm4 hpopC (fun p hp => ?_) (fun q hq hn => ?_), hm5.df.trans (hdf4.trans hdf3)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by decide, hw4 (by simp [ws])⟩
    · exact ⟨by decide, hw4 (by simp [ws])⟩
    · exact ⟨by decide, hw4 (by simp [ws])⟩
    · exact ⟨by decide, hw4 (by simp [ws])⟩
  · have hk : ∀ r ∈ kept2, reg st4.data r = reg m r := fun r hr => by
      have hc : calleeSaved r = true := by
        simp only [kept2, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl
      exact (hcs4 r hc).trans (hk3r r hr)
    have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hn
    · exact hk _ (by simp [kept2])
    · exact absurd (by simp) hn
    · exact hk _ (by simp [kept2])
    · exact absurd (by simp) hn
    · exact absurd (by simp) hn

/-- **The contract of `Hints::push_packed`**: placed anywhere, given `malloc`'s (nonnull) and `Hints::push`'s
contracts. -/
theorem spec {k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    (hpu : Spec (Labels.label pushL) STPush.Pre STPush.PostF) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hs := hpre.stk
  have hs64 : Stk 64 m := Stk.mono hs (by omega)
  obtain ⟨hW, hR⟩ := hs64.nat
  obtain ⟨hWb, -⟩ := hs.nat
  obtain ⟨hRm, hRn⟩ := hs64.frame
  have hRG := hs64.frameG
  have hs0 := hs.sp
  have w0 := hs.wNw
  unfold NoWrap at w0
  let EA := Env.ofMachine m [(R 64 m, 72)] (fun _ => 0) (Host.addrOf (k + 12)).toBitVec
  have hwf : EA.WF := Env.wf_of ⟨⟨hRm, hRn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match EA SA m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 64).trans (r_add 64 m)).symm, trivial⟩ trivial trivial
      trivial
  ok_split wA_ok with hdi0 hsp0 hbx0 h120 h140 h150 hk0 hw32 hw40 hw48 hw56 hw64 hww0 hr0
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 64 m) 64) := by
    have h := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 72) (lo := 0) (hi := 64) rfl (hRn.mono (by omega))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = R 64 m := (hm1.regs .rsp _ hsp0).trans (ptr0 rfl)
  have hW1 : ∀ o, o + 8 ≤ 72 → word st1.data.dmem (R 64 m + BitVec.ofNat 64 o) =
      (loadSym wA.S0.mem 0 o 8).eval EA := fun o ho => hm1.word hwf (r := 0) (sz := 72) (by rw [hr0]; rfl) rfl ho
  have hcf1 : CallFrame m (R 64 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact (hW1 32 (by decide)).trans (by rw [hw32]; rfl)
    · exact (hW1 40 (by decide)).trans (by rw [hw40]; rfl)
    · exact (hW1 48 (by decide)).trans (by rw [hw48]; rfl)
    · exact (hW1 56 (by decide)).trans (by rw [hw56]; rfl)
    · refine (hW1 64 (by decide)).trans ?_
      rw [hw64]
      show EA.load 0 64 8 = word m.dmem (rspOf m)
      rw [load_eq (r := 0) rfl hRm (by decide), r_add]
  refine call_leaf hpc1 hmal (mallocPre hs64 hsp1 hk1 hm1.df) fun st2 hpc2 hsp2 hq => ?_
  have hdi1 : (reg st1.data .rdi).toNat = 16 := by rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ hdi0]; rfl
  obtain ⟨hp0, hF, h16, hadd, hfr, hfr1, hsv⟩ := afterMalloc hs64 hsp1 hk1 hf1 hq
  rw [hdi1] at hF hadd hfr hfr1
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv.2.1
  have hcf2 : CallFrame m (R 64 m) (ws m) st2.data := hcf1.call hsv hfr1 fun p hp j hj hx => by
    have ho : 32 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx
    · exact not_inRange_of_apart hRG hRn base_nw (by omega) hx
    · revert hx
      rw [r_eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      range_omega
  have hsp2' : rspOf st2.data = R 64 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  have hreg2 : ∀ q, calleeSaved q = true → reg st2.data q = reg st1.data q := hsv.1
  have h122 : reg st2.data .r12 = srcOf m := (hreg2 .r12 rfl).trans (hm1.regs .r12 _ h120)
  have sW := hpre.sW
  have s0 := hpre.sN
  unfold Apart at sW
  unfold NoWrap at s0
  have aRs : Apart (R 64 m) 72 (srcOf m) 16 := by unfold Apart; omega_only [sW, hR, hWb, hs0, w0]
  have aRp : Apart (R 64 m) 72 (reg st2.data .rax) 16 :=
    (AllocZeroed.fresh_apart hF (by decide) hRm (by decide) hRn).symm
  have asp : Apart (srcOf m) 16 (reg st2.data .rax) 16 :=
    (AllocZeroed.fresh_apart hF (by decide) hpre.sM (by decide) hpre.sN).symm
  have hRm2 : Mapped st2.data.dmem (R 64 m) 72 := hRm.of_kept hk2
  have hsm2 := hpre.sM.of_kept hk2
  let EB := Env.ofMachine st2.data [(R 64 m, 72), (srcOf m, 16), (reg st2.data .rax, 16)] (fun _ => 0)
    (Host.addrOf (k + 25)).toBitVec
  have hwfB : EB.WF := Env.wf_of ⟨⟨hRm2, hRn⟩, ⟨hsm2, hpre.sN⟩, ⟨hF.2.2.1, hF.1⟩, trivial⟩
    (by
      refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ (rfl | rfl)
        · exact aRs
        · exact aRp
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro _ rfl
        exact asp)
  have hmB : Match EB SB st2.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hsp2'.trans (eval_ptr rfl 8).symm, h122.trans (ptr0 rfl).symm, (ptr0 rfl).symm, trivial⟩ trivial trivial
    trivial
  have hp3 : (Sym.ptr 2 0).eval EB = reg st2.data .rax := ptr0 rfl
  ok_split wB_ok with hspB hcxB hdiB hsiB hdxB hkB hc8 hc16 hc24 hcpy hwwB hrB
  refine walk_then hp wB hwfB (by walk_ret) hpc2 hmB
    ⟨fun st3 ⟨_, hc, _⟩ => ?_, fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  · -- `malloc` returned null: excluded.
    exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.ptr 2 0).eval EB) ((Sym.ptr 2 0).eval EB))
      (BitVec.ofNat 64 0) = true := hc.1
    rw [hp3] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
    exact hp0 h
  have hrl := (rspOf m).isLt
  have hsW64 : Apart (srcOf m) 16 (W 64 m) (stack + 64) := by unfold Apart; omega_only [sW, hW, hWb, hs0, w0]
  have hinc1 : ∀ q, InRange (W 64 m) (stack + 64) q → InRange (W (64 + 328) m) (stack + (64 + 328)) q :=
    fun q h => by
      rw [inRange_iff (by omega_only [hW, hs0, hrl])] at h
      rw [inRange_iff (by omega_only [hWb, hs0, hrl])]
      omega_only [h, hW, hWb, hs0]
  have hinc2 : ∀ q, InRange (R 64 m) 32 q → InRange (W (64 + 328) m) (stack + (64 + 328)) q := fun q h => by
    rw [inRange_iff (by omega_only [hR, hs0, hrl])] at h
    rw [inRange_iff (by omega_only [hWb, hs0, hrl])]
    omega_only [h, hR, hWb, hs0]
  have hR32 : NoWrap (R 64 m) 32 := hRn.mono (by omega)
  have hfB : SameOutside st2.data.dmem st3.data.dmem
      (fun q => InRange (R 64 m) 32 q ∨ InRange (reg st2.data .rax) 16 q) :=
    (hm3.sameOutside_within hwfB hwwB).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inl ((inRange_iff hR32).mpr ⟨by omega, by omega⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inr ((inRange_iff hF.1).mpr ⟨by omega, by omega⟩)
  have hk3 : Kept m.dmem st3.data.dmem := hk2.trans (hm3.kept hwfB)
  have hcf3 : CallFrame m (R 64 m) (ws m) st3.data := hcf2.keep hfB (fun p hp j hj hx => by
    have ho : 32 ≤ p.1 ∧ p.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx
    · rw [inRange_iff hR32, toNat_add_ofNat _ _ (by omega_only [hR, hs0, hrl, ho, hj, hWb, w0])] at hx
      omega
    · exact RustAlloc.not_fresh hF (hRm _ (by omega)) hx) hm3.df (hm3.kept hwfB)
  have hwB : ∀ o, o + 8 ≤ 72 → word st3.data.dmem (R 64 m + BitVec.ofNat 64 o) =
      (loadSym wB.S1.mem 0 o 8).eval EB := fun o ho => hm3.word hwfB (r := 0) (sz := 72) (by rw [hrB]; rfl) rfl ho
  have hkB' : ∀ q ∈ kept5, reg st3.data q = reg st2.data q := fun q hq =>
    hm3.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkB q hq))
  have hsp3 : rspOf st3.data = R 64 m := (hm3.regs .rsp _ hspB).trans (ptr0 rfl)
  have hcx3 : reg st3.data .rcx = R 64 m + BitVec.ofNat 64 8 := (hm3.regs .rcx _ hcxB).trans (eval_ptr rfl 8)
  have hdi3 : reg st3.data .rdi = reg m .rdi :=
    (hm3.regs .rdi _ hdiB).trans ((hreg2 .r15 rfl).trans (hm1.regs .r15 _ h150))
  have hsi3 : reg st3.data .rsi = reg m .rsi :=
    (hm3.regs .rsi _ hsiB).trans ((hreg2 .r14 rfl).trans (hm1.regs .r14 _ h140))
  have hdx3 : reg st3.data .rdx = reg m .rdx :=
    (hm3.regs .rdx _ hdxB).trans ((hreg2 .rbx rfl).trans (hm1.regs .rbx _ hbx0))
  have e16 : R 64 m + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = R 64 m + BitVec.ofNat 64 16 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e24 : R 64 m + BitVec.ofNat 64 8 + BitVec.ofNat 64 16 = R 64 m + BitVec.ofNat 64 24 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hent : STPush.ewords st3.data = [BitVec.ofNat 64 1, reg st2.data .rax, BitVec.ofNat 64 1] := by
    show [word st3.data.dmem (reg st3.data .rcx), word st3.data.dmem (reg st3.data .rcx + BitVec.ofNat 64 8),
      word st3.data.dmem (reg st3.data .rcx + BitVec.ofNat 64 16)] = _
    rw [hcx3, e16, e24, hwB 8 (by decide), hwB 16 (by decide), hwB 24 (by decide), hc8, hc16, hc24, hp3]
    rfl
  have hlv : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hfB fun i hi hx =>
    hx.elim (fun h => not_inRange_of_apart (hRG.mono (by omega) (Nat.le_refl _)).symm base_nw hR32 hi h)
      fun h => not_inRange_of_apart hF.2.2.2.symm base_nw hF.1 hi h
  have hbytes : ∀ i < 16, st3.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) =
      m.dmem.get? (srcOf m + BitVec.ofNat 64 i) := by
    intro i hi
    have h := hm3.copy hcpy rfl (by decide) rfl hi
    simp only [Nat.zero_add] at h
    have e2 : st2.data.dmem.get? (srcOf m + BitVec.ofNat 64 i) = m.dmem.get? (srcOf m + BitVec.ofNat 64 i) :=
      hfr _ fun hx => by
        rcases hx with hx | hx | hx
        · exact RustAlloc.not_fresh hF (hpre.sM i hi) hx
        · exact not_inRange_of_apart hpre.sG hpre.sN base_nw hi hx
        · exact not_inRange_of_apart hsW64 hpre.sN (hs64.wNw.mono (by omega)) hi hx
    rw [h]
    show some ((st2.data.dmem.get? (srcOf m + BitVec.ofNat 64 i)).getD 0) = _
    rw [e2]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hpre.sM i hi)
    rw [hx]
    rfl
  have hpm3 : Mapped st3.data.dmem (reg st2.data .rax) 16 := hF.2.2.1.of_kept (hm3.kept hwfB)
  have hKP : KP m st3.data (reg st2.data .rax) := by
    refine ⟨hsp3, hcx3, hdi3, hsi3, hdx3, hm3.df.trans (hcf2.df.trans hs.df), hent, hp0, h16,
      ⟨hF.1, hF.2.1, hpm3, hF.2.2.2⟩, ⟨by rw [hlv]; exact hadd.1, fun q hq => (hlv q).trans (hadd.2 q hq), hadd.3⟩,
      ?_, ?_,
      (hfr.trans hfB).mono fun q hq => ?_, hk3⟩
    · have := bytes_word hbytes hpre.sM hpm3 (o := 0) (by decide)
      rwa [BitVec.add_zero, BitVec.add_zero] at this
    · exact bytes_word hbytes hpre.sM hpm3 (o := 8) (by decide)
    · rcases hq with (h | h | h) | (h | h)
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (hinc1 q h))
      · exact .inr (.inr (hinc2 q h))
      · exact .inl h
  have hk3r : ∀ r ∈ kept2, reg st3.data r = reg m r := fun r hr => by
    have hc : calleeSaved r = true := by
      simp only [kept2, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> rfl
    have h5 : r ∈ kept5 := by
      simp only [kept2, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [kept5]
    exact (hkB' r h5).trans ((hreg2 r hc).trans (hm1.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp hk0 r hr))))
  exact call_leaf hpc3 hpu (hpre.pu _ _ hKP) fun st4 hpc4 hsp4 hq4 =>
    tail hp hpre hKP hcf3 hk3r (hm3.df.trans hcf2.df) hpc4 (hsp4.trans (by rw [hsp3])) hq4

end

end X86.Pilot.STPacked
