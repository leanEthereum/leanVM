module

public import X86.Pilot.RV2Fin2
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: the last level's openings

`s216`: back from `sample_queries`, its error refuted, `merkle_paths` (the queries' pointer saved at 8), back at 229
(`P229`).
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

variable [AllocModel] [XHostV]

theorem s216 {k : Nat} (hp : Placed code k) (hmp : Spec (Labels.label mpL) MerklePaths.Pre MerklePaths.Post)
    {m : MachineData} (hpre : Pre m) (hok : OkCfg m) {c : Cfg} {st : MachineState} (hA : A216 k m c st) :
    Eventually stepX (A229 k m c) st := by
  obtain ⟨y, q, hP⟩ := hA
  have hlL : (wpOf m).R < LOf m := Nat.lt_succ_self _
  obtain ⟨hq1, hq20⟩ := qc_le hpre hok hlL
  obtain ⟨hbl2, hbl64⟩ := bl_lt hok (Nat.le_refl _)
  obtain ⟨hk64, -⟩ := k_lt hok (Nat.le_refl _)
  have hwf := E1_wf hpre hP.b.ko (Host.addrOf (k + 229)).toBitVec
  have hm : Match (E1 m st.data (Host.addrOf (k + 229)).toBitVec) S216 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hP.r15.trans (eval_ptr rfl 64).symm, hP.b.rsp.trans (eval_ptr rfl 8).symm,
      trivial⟩ trivial trivial trivial
  have el : ∀ {o : Nat}, o + 8 ≤ 280 → (Sym.load 0 o 8).eval (E1 m st.data (Host.addrOf (k + 229)).toBitVec) =
      X86.word st.data.dmem (B m + BitVec.ofNat 64 o) := fun ho => E1_load hpre hP.b.ko _ ho
  ok_split w216_ok with k0 bx0 cx0 bp0 sp0 r15' mem0 rg0 k1 bx1 cx1 dx1 si1 di1 bp1 sp1 r8' r9' r15'' ra1 m8 ww1 rg1
  refine walk_then hp w216 hwf (by walk_ret) hP.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hc : CmpOp.apply .eq .W64 ((Sym.load 0 64 8).eval (E1 m st.data (Host.addrOf (k + 229)).toBitVec))
        (BitVec.ofNat 64 18446744073709551615) = true := hc1.1
    rw [el (by decide), hP.w64, eqN, lt64 (n := (wpOf m).qc (wpOf m).R) (by omega), lt64 (by decide)] at hc
    simp only [decide_eq_true_eq] at hc
    omega
  · obtain ⟨hf1, hk1, hw1, hfr1, hko1, hlv1, hcf1⟩ := ptb_walk hpre hP.b hm1 ww1 (by decide) (by decide) rfl
    have hcs : ∀ q ∈ [Reg64.rax, .r10, .r11, .r12, .r13, .r14], reg st1.data q = reg st.data q :=
      fun q hq => reg_all hm1 k1 hq
    have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 64 := (reg_of hm1 di1).trans (eval_ptr rfl 64)
    have hsi1 : reg st1.data .rsi = selfOf m := (reg_of hm1 si1).trans hP.b.r14
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 sp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 ((wpOf m).bl (wpOf m).R) := (reg_of hm1 dx1).trans hP.rbp
    have hcx1 : reg st1.data .rcx = q := by
      rw [show reg st1.data .rcx = _ from reg_of hm1 cx1, el (by decide)]; exact hP.w72
    have hr81 : reg st1.data .r8 = BitVec.ofNat 64 (sq (wpOf m) (wpOf m).R y).1.length := by
      rw [show reg st1.data .r8 = _ from reg_of hm1 r8', el (by decide), hP.len]; exact hP.w80
    have hr91 : reg st1.data .r9 = BitVec.ofNat 64 (lw (wpOf m).R) := (reg_of hm1 r9').trans hP.r13
    have hM1 := hP.mem.frame hpre hf1 hk1
    have hqb1 := hP.qb.keep (w_keepH hpre hf1 fun _ h => B_in hpre h) hk1
    have hdf : st1.data.df = false := hm1.df.trans (hP.b.df.trans hpre.stk.df)
    have hdx0 : reg st1.data .rdx ≠ 0 := by
      rw [hdx1]; intro h
      have := congrArg BitVec.toNat h
      rw [lt64 hbl64] at this
      simp at this
      omega
    have h8 : WordsAt st1.data.dmem (B m) [(8, q)] := fun p hp => by
      rw [List.mem_singleton.mp hp]
      exact (wword hpre hP.b.ko hm1 rg1 (o := 8) (by decide)).trans (by rw [m8, el (by decide)]; exact hP.w72)
    have hg1 : X86.word st1.data.dmem (selfOf m) = 0 := by rw [gnd_frame hpre hf1]; exact hP.gnd
    refine call_leaf hpc1 hmp (mpPre hpre hM1 hdi1 hsi1 hsp1 hdx0 hcx1 hr81 hqb1 (by rw [hP.len]; omega))
      fun st2 hpc2 hsp2 hq => .done _ ⟨y, q, ?_⟩
    obtain ⟨hok2, herr2, hg2, hxc, hsv⟩ := mpStep hpre hM1 hdi1 hsi1 hsp1 hk64 hdx1 hr91 hcx1 hr81 hqb1 hq
    exact ⟨hpc2, ptb_callF hpre hP.b hf1 hk1 hw1 hsp1 hm1.df (hcs .r14 (by simp)) hxc (fun _ h => h) hsv hsp2, hP.run,
      (hsv.1 .r12 rfl).trans ((hcs .r12 (by simp)).trans hP.r12),
      (hsv.1 .rbx rfl).trans (by rw [reg_of hm1 bx1, el (by decide)]; exact hP.w64),
      (hsv.1 .rbp rfl).trans ((reg_of hm1 bp1).trans (eval_ptr rfl 64)),
      words_xt hpre rfl h8 hxc (fun _ h => h) (8, q) (List.mem_singleton_self _),
      hqb1.xt hpre hxc (fun _ h => h) hsv.2.1, hP.qa, hP.len,
      fun x hx => ⟨(hok2 x hx).1, (hok2 x hx).2, hg2.trans hg1⟩, herr2⟩

end

end X86.Pilot.RV2
