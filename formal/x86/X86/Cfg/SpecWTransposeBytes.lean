module

public import X86.Cfg.SpecWTransposeBytesKit

/-!
# `transpose_bytes`, every step's writes confined

The pilot's `seg`, `entry`, `final`, `spec` over `wstep (Wt m0)`: the walks write the pushes (`saCov`) or the frame
(`covF`, the leaves' `writesWithin`), `memcpy` a part of the frame (`inW`) or the output.
-/

namespace X86.Pilot.TransposeBytes

open X86.Sym X86.Code.F.X86_transpose_bytes_83be3869 X86.Pilot.VecBytes

@[expose] public section

section
variable [XHostV]

/-- **A walk and its `memcpy(F + a, F + b, n)`**, from one point to the next. -/
theorem segW {k i j a b n : Nat} {cs cs' : List (Reg64 × Sym)} {M M' M'' : Nat → Option Nat} {m0 : MachineData}
    (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) (hpre : Pre m0)
    (hok : segOk (run code jumps [] i (SM (ks64 cs))) j a b n cs' M' M'' = true)
    (hw : wPart (run code jumps [] i (SM (ks64 cs))) M M' 0 4224 = true)
    (st : MachineState) (hpc : st.pc = Host.addrOf (k + i)) (hP : Pt m0 (ks64 cs) M st.data) :
    Eventually (wstep (Wt m0)) (fun st' => st'.pc = Host.addrOf (k + j) ∧ Pt m0 (ks64 cs') M'' st'.data) st := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := geo hpre
  unfold segOk at hok
  split at hok
  next lf hlf =>
    rw [hlf] at hw
    simp only [wPart] at hw
    ok_split hok with hstop hdi hsi hdx hsp hbp hcs h88 hww hrg hd1 hd2 hcp
    obtain ⟨ha64, hb64, han, hbn, hn0⟩ := of_decide_eq_true hd1
    obtain ⟨hab, ha88⟩ := of_decide_eq_true hd2
    have hk0 := hP.cf.kept
    have hwf := wf_EM hpre hk0 (Host.addrOf (k + j)).toBitVec
    have hm : Match (EM m0 st.data (Host.addrOf (k + j)).toBitVec) (SM (ks64 cs)) st.data :=
      match_SM hpre hP.frame hP.regs
    refine walk_thenW hp hlf hwf ⟨show Stop.RetOk _ k lf.stop by rw [hstop]; rfl, trivial⟩ ⟨written_box hww (r := 0)
        rfl (by decide) (covF hpre), trivial⟩ hpc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    rw [hstop] at hpc1
    have hr0 : lf.S.regions[0]? = some 4224 := by rw [hrg]; rfl
    have hF0 := f_mapped hpre hk0
    have hby1 := holds_walk (R := [(F m0, 4224), (T1, 32), (T2, 8)]) rfl hm1 hwf hr0 hw hP.bytes
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m0) 4224) := by
      have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 4224) (lo := 0) (hi := 4224) rfl hF0.2 (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hcf1 : CallFrame m0 (SA m0) (ws m0) st1.data := hP.cf.keep hf1 (ws_out hpre) hm1.df (hm1.kept hwf)
    have hF1 := f_mapped hpre hcf1.kept
    have hout1 : word st1.data.dmem (F m0 + BitVec.ofNat 64 88) = outOf m0 := by
      rw [hm1.word hwf (r := 0) (o := 88) (sz := 4224) hr0 rfl (by decide), h88]
      exact (load_eq (r := 0) rfl hF0.1 (by decide)).trans hP.outp
    have hdst : Memcpy.dst st1.data = F m0 + BitVec.ofNat 64 a := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl a)
    have hsrc : Memcpy.src st1.data = F m0 + BitVec.ofNat 64 b := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl b)
    have hlen : Memcpy.len st1.data = n := by
      show (st1.data.regs.get64 .rdx).toNat = n
      rw [hm1.regs .rdx _ hdx]
      show (BitVec.ofNat 64 n).toNat = n
      rw [BitVec.toNat_ofNat]
      omega
    have hrsp : rspOf st1.data = F m0 + BitVec.ofNat 64 56 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 56)
    have hzone := zone_eq hrsp
    have hdP := frame_part hF1.1 hF1.2 (Kept.refl _) han hn0
    have hsP := frame_part hF1.1 hF1.2 (Kept.refl _) hbn hn0
    have hzP := frame_part hF1.1 hF1.2 (Kept.refl _) (o := 16) (n := 48) (by decide) (by decide)
    have hpreM : Memcpy.Pre st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf1.df.trans hpre.df⟩ <;>
        simp only [hdst, hsrc, hlen, hzone, hrsp]
      · exact hdP.1
      · exact hdP.2
      · exact hsP.1
      · exact hsP.2
      · exact frame_apart hF1.2 han hbn hn0 hn0 hab
      · exact hzP.1
      · exact hzP.2
      · exact frame_apart hF1.2 han (by decide) hn0 (by decide) (.inr (by omega))
      · exact frame_apart hF1.2 hbn (by decide) hn0 (by decide) (.inr (by omega))
      · rw [fF hpre (by decide)]
        omega
    have hWm : ∀ p, Memcpy.Wt st1.data p → Wt m0 p := by
      rintro p (h | h)
      · rw [hdst, hlen] at h
        exact .inr (inW hpre (.inl (h.widen han hF0.2 hn0)))
      · rw [hzone] at h
        exact .inr (inW hpre (.inl (h.widen (by decide) hF0.2 (by decide))))
    refine CallFrame.stepW hcf1 hpc1 hmc hpreM hWm
      (X := fun p => InRange (F m0 + BitVec.ofNat 64 a) n p ∨ InRange (F m0 + BitVec.ofNat 64 16) 40 p)
      (fun d' hq => ⟨by have h := hq.2.2.1; rw [hdst, hlen, hzone] at h; exact h, hq.2.2.2⟩)
      (fun p hp j' hj' h => ws_out hpre p hp j' hj'
        (h.elim (fun h => h.widen han hF0.2 hn0) (fun h => h.widen (by decide) hF0.2 (by decide))))
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ⟨hpc2, ?_⟩
    obtain ⟨hq1, -, hq3, -⟩ := hq
    rw [hdst, hlen, hsrc] at hq1
    rw [hdst, hlen, hzone] at hq3
    refine ⟨fun p hp => ?_, (hcs2 .rbp rfl).trans ((hm1.regs .rbp _ hbp).trans hP.rbp), hcf2,
      (hq3.word (out88 hpre han ha88)).trans hout1, holds_copy hq1 hq3 (by omega) han hbn hcp hby1,
      ((hP.frame.trans hf1).trans hq3).mono fun p h => ?_⟩
    · simp only [ks64, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨rfl, (rsp_back hrsp hsp2).trans (eval_ptr rfl 64).symm⟩
      · have hc := List.all_eq_true.mp hcs p hp
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨hcs1, hreg⟩, hsim⟩ := hc
        exact ⟨hsim, (hcs2 p.1 hcs1).trans ((hm1.regs p.1 _ hreg).trans (simple_eval hsim rfl))⟩
    · rcases h with ((h | h) | h) | h | h
      · exact .inl h
      · exact .inr h
      · exact .inl h
      · exact .inl (h.widen han hF0.2 hn0)
      · exact .inl (h.widen (by decide) hF0.2 (by decide))
  next => exact absurd hok Bool.false_ne_true

/-- **The entry**: the pushes, the output pointer saved, the rows copied into the frame. -/
theorem entryW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m0 : MachineData} (hpre : Pre m0) :
    Eventually (wstep (Wt m0)) (fun st => st.pc = Host.addrOf (k + 16) ∧ Pt m0 (ks64 []) rowsM st.data)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := geo hpre
  obtain ⟨n1, n2, n3⟩ := geo0 hpre
  have hS := s_mapped hpre (Kept.refl m0.dmem)
  let ES := Env.ofMachine m0 [(SA m0, 56)] (fun _ => 0) 0
  have hwfS : ES.WF := Env.wf_of ⟨hS, trivial⟩ (List.pairwise_singleton _ _)
  have hmS : Match ES SE m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m0)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hdi1 hsi1 hsv1 hww1 hrg1
  refine walk_thenW hp wE hwfS (by walk_ret) (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 48) rfl (by decide)
      (saCov hpre)) rfl hmS ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside m0.dmem st1.data.dmem (InRange (SA m0) 48) := by
    have h := hm1.sameOutside_range hwfS hww1 (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hS.2.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept m0.dmem st1.data.dmem := hm1.kept hwfS
  have hw6 : ∀ i < 6, word st1.data.dmem (SA m0 + BitVec.ofNat 64 (8 * i)) =
      m0.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi => by
    rw [hm1.word hwfS (r := 0) (o := 8 * i) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hsv1 i (by simp only [List.mem_cons, List.not_mem_nil]; omega))]
    rfl
  have hret : word st1.data.dmem (SA m0 + BitVec.ofNat 64 48) = word m0.dmem (rspOf m0) := by
    rw [hf1.word fun i hi h => by rw [inRange_iff (by omega), ← add_ofNat_add, sF hpre (by omega)] at h; omega, sa48]
  have hcf1 : CallFrame m0 (SA m0) (ws m0) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw6 0 (by decide)
    · exact hw6 1 (by decide)
    · exact hw6 2 (by decide)
    · exact hw6 3 (by decide)
    · exact hw6 4 (by decide)
    · exact hw6 5 (by decide)
    · exact hret
  have hrsp1 : rspOf st1.data = F m0 + BitVec.ofNat 64 160 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval ES) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 4064) = _
    rw [show (Sym.ptr 0 0).eval ES = SA m0 from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    have hlt := (rspOf m0).isLt
    have hsp := hpre.sp
    rw [BitVec.toNat_sub, and_m32, fF hpre (by decide), n2, n1, BitVec.toNat_ofNat]
    simp only [Width.bits]
    omega
  have hrbp1 : st1.data.regs.get64 .rbp = SA m0 + BitVec.ofNat 64 40 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)
  have hf1' : SameOutside m0.dmem st1.data.dmem (fun p => InRange (F m0) 4224 p ∨ InRange (SA m0) 48 p) :=
    hf1.mono fun _ h => .inr h
  have hwfA := wf_EM hpre hk1 (Host.addrOf (k + 16)).toBitVec
  have hmA : Match (EM m0 st1.data (Host.addrOf (k + 16)).toBitVec) (SM [(.rsp, .ptr 0 160)]) st1.data :=
    match_SM hpre hf1' fun p hp => by
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨rfl, hrsp1.trans (eval_ptr rfl 160).symm⟩
  have hA := wA_ok
  unfold aOk at hA
  split at hA
  next lf hlf =>
    ok_split hA with hstop hdi hsi hdx hsp hbp h88 hww hrg
    refine walk_thenW hp hlf hwfA ⟨show Stop.RetOk _ k lf.stop by rw [hstop]; rfl, trivial⟩ ⟨written_box hww (r := 0)
        rfl (by decide) (covF hpre), trivial⟩ hpc1 hmA
      ⟨fun st2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
    rw [hstop] at hpc2
    have hr0 : lf.S.regions[0]? = some 4224 := by rw [hrg]; rfl
    have hF1 := f_mapped hpre hk1
    have hf2 : SameOutside st1.data.dmem st2.data.dmem (InRange (F m0) 4224) := by
      have h := hm2.sameOutside_range hwfA hww (r := 0) (sz := 4224) (lo := 0) (hi := 4224) rfl hF1.2 (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hcf2 : CallFrame m0 (SA m0) (ws m0) st2.data := hcf1.keep hf2 (ws_out hpre) hm2.df (hm2.kept hwfA)
    have hF2 := f_mapped hpre hcf2.kept
    have hout2 : word st2.data.dmem (F m0 + BitVec.ofNat 64 88) = outOf m0 := by
      rw [hm2.word hwfA (r := 0) (o := 88) (sz := 4224) hr0 rfl (by decide), h88]
      exact hm1.regs .rdi _ hdi1
    have hrows : ∀ q < 1024, VecBytes.memByte st2.data.dmem (rowsOf m0 + BitVec.ofNat 64 q) =
        VecBytes.memByte m0.dmem (rowsOf m0 + BitVec.ofNat 64 q) := fun q hq => by
      have hn := out_frame hpre hpre.rW hpre.rNw hq
      unfold VecBytes.memByte
      rw [hf2 _ fun h => hn (.inl h), hf1 _ fun h => hn (.inr h)]
    have hdst : Memcpy.dst st2.data = F m0 + BitVec.ofNat 64 1632 := (hm2.regs .rdi _ hdi).trans (eval_ptr rfl 1632)
    have hsrc : Memcpy.src st2.data = rowsOf m0 := (hm2.regs .rsi _ hsi).trans (hm1.regs .rsi _ hsi1)
    have hlen : Memcpy.len st2.data = 1024 := by
      show (st2.data.regs.get64 .rdx).toNat = 1024
      rw [hm2.regs .rdx _ hdx]
      rfl
    have hrsp : rspOf st2.data = F m0 + BitVec.ofNat 64 56 := (hm2.regs .rsp _ hsp).trans (eval_ptr rfl 56)
    have hzone := zone_eq hrsp
    have hdP := frame_part hF2.1 hF2.2 (Kept.refl _) (o := 1632) (n := 1024) (by decide) (by decide)
    have hzP := frame_part hF2.1 hF2.2 (Kept.refl _) (o := 16) (n := 48) (by decide) (by decide)
    have hfr := f_apart hpre hpre.rW
    have hpreM : Memcpy.Pre st2.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf2.df.trans hpre.df⟩ <;>
        simp only [hdst, hsrc, hlen, hzone, hrsp]
      · exact hdP.1
      · exact hdP.2
      · exact hpre.rMap.of_kept hcf2.kept
      · exact hpre.rNw
      · exact frame_apart_out hfr hF2.2 (by decide) (by decide)
      · exact hzP.1
      · exact hzP.2
      · exact frame_apart hF2.2 (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
      · exact (frame_apart_out hfr hF2.2 (by decide) (by decide)).symm
      · rw [fF hpre (by decide)]
        omega
    have hWm : ∀ p, Memcpy.Wt st2.data p → Wt m0 p := by
      rintro p (h | h)
      · rw [hdst, hlen] at h
        exact .inr (inW hpre (.inl (h.widen (by decide) hF2.2 (by decide))))
      · rw [hzone] at h
        exact .inr (inW hpre (.inl (h.widen (by decide) hF2.2 (by decide))))
    refine CallFrame.stepW hcf2 hpc2 hmc hpreM hWm
      (X := fun p => InRange (F m0 + BitVec.ofNat 64 1632) 1024 p ∨ InRange (F m0 + BitVec.ofNat 64 16) 40 p)
      (fun d' hq => ⟨by have h := hq.2.2.1; rw [hdst, hlen, hzone] at h; exact h, hq.2.2.2⟩)
      (fun p hp j' hj' h => ws_out hpre p hp j' hj'
        (h.elim (fun h => h.widen (by decide) hF1.2 (by decide)) (fun h => h.widen (by decide) hF1.2 (by decide))))
      fun st3 hpc3 hsp3 hq hcf3 hcs3 => .done _ ⟨hpc3, ?_⟩
    obtain ⟨hq1, -, hq3, -⟩ := hq
    rw [hdst, hlen, hsrc] at hq1
    rw [hdst, hlen, hzone] at hq3
    refine ⟨fun p hp => ?_, (hcs3 .rbp rfl).trans ((hm2.regs .rbp _ hbp).trans hrbp1), hcf3,
      (hq3.word (out88 hpre (by decide) (by decide))).trans hout2, fun o ho j hj => ?_,
      ((hf1'.trans hf2).trans hq3).mono fun p h => ?_⟩
    · simp only [ks64, List.mem_singleton] at hp
      subst hp
      exact ⟨rfl, (rsp_back hrsp hsp3).trans (eval_ptr rfl 64).symm⟩
    · unfold rowsM at hj
      split at hj
      · rename_i hin
        obtain rfl : o - 1632 = j := Option.some.inj hj
        rw [show F m0 + BitVec.ofNat 64 o = F m0 + BitVec.ofNat 64 1632 + BitVec.ofNat 64 (o - 1632) by
          rw [← add_ofNat_add, show 1632 + (o - 1632) = o by omega], memByte_of_bytesOf hq1 (by omega)]
        exact hrows _ (by omega)
      · cases hj
    · rcases h with ((h | h) | h) | h | h
      · exact .inl h
      · exact .inr h
      · exact .inl h
      · exact .inl (h.widen (by decide) hF1.2 (by decide))
      · exact .inl (h.widen (by decide) hF1.2 (by decide))
  next => exact absurd hA Bool.false_ne_true

/-- **The last walk, its `memcpy` to the output and the return.** -/
theorem finalW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m0 : MachineData} (hpre : Pre m0) (st : MachineState) (hpc : st.pc = Host.addrOf (k + 47))
    (hP : Pt m0 (ks64 (ksT 1)) (pre47 1) st.data) :
    Eventually (wstep (Wt m0)) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Post m0 st'.data)
      st := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := geo hpre
  have hok := wF_ok
  have hw := wF_w
  unfold fOk at hok
  split at hok
  next lf hlf =>
    rw [hlf] at hw
    simp only [wPart] at hw
    ok_split hok with hstop hdi hsi hdx hsp hbp hww hrg
    have hk0 := hP.cf.kept
    have hwf := wf_EM hpre hk0 (Host.addrOf (k + 160)).toBitVec
    have hm : Match (EM m0 st.data (Host.addrOf (k + 160)).toBitVec) (SM (ks64 (ksT 1))) st.data :=
      match_SM hpre hP.frame hP.regs
    refine walk_thenW hp hlf hwf ⟨show Stop.RetOk _ k lf.stop by rw [hstop]; rfl, trivial⟩ ⟨written_box hww (r := 0)
        rfl (by decide) (covF hpre), trivial⟩ hpc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
    rw [hstop] at hpc1
    have hr0 : lf.S.regions[0]? = some 4224 := by rw [hrg]; rfl
    have hF0 := f_mapped hpre hk0
    have hby1 := holds_walk (R := [(F m0, 4224), (T1, 32), (T2, 8)]) rfl hm1 hwf hr0 hw hP.bytes
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m0) 4224) := by
      have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 4224) (lo := 0) (hi := 4224) rfl hF0.2 (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hcf1 : CallFrame m0 (SA m0) (ws m0) st1.data := hP.cf.keep hf1 (ws_out hpre) hm1.df (hm1.kept hwf)
    have hF1 := f_mapped hpre hcf1.kept
    have hdst : Memcpy.dst st1.data = outOf m0 :=
      (hm1.regs .rdi _ hdi).trans ((load_eq (r := 0) rfl hF0.1 (by decide)).trans hP.outp)
    have hsrc : Memcpy.src st1.data = F m0 + BitVec.ofNat 64 3168 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 3168)
    have hlen : Memcpy.len st1.data = 1024 := by
      show (st1.data.regs.get64 .rdx).toNat = 1024
      rw [hm1.regs .rdx _ hdx]
      rfl
    have hrsp : rspOf st1.data = F m0 + BitVec.ofNat 64 56 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 56)
    have hzone := zone_eq hrsp
    have hsP := frame_part hF1.1 hF1.2 (Kept.refl _) (o := 3168) (n := 1024) (by decide) (by decide)
    have hzP := frame_part hF1.1 hF1.2 (Kept.refl _) (o := 16) (n := 48) (by decide) (by decide)
    have hfo := f_apart hpre hpre.oW
    have hpreM : Memcpy.Pre st1.data := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf1.df.trans hpre.df⟩ <;>
        simp only [hdst, hsrc, hlen, hzone, hrsp]
      · exact hpre.oMap.of_kept hcf1.kept
      · exact hpre.oNw
      · exact hsP.1
      · exact hsP.2
      · exact (frame_apart_out hfo hF1.2 (by decide) (by decide)).symm
      · exact hzP.1
      · exact hzP.2
      · exact (frame_apart_out hfo hF1.2 (by decide) (by decide)).symm
      · exact frame_apart hF1.2 (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
      · rw [fF hpre (by decide)]
        omega
    have hWm : ∀ p, Memcpy.Wt st1.data p → Wt m0 p := by
      rintro p (h | h)
      · rw [hdst, hlen] at h
        exact .inl h
      · rw [hzone] at h
        exact .inr (inW hpre (.inl (h.widen (by decide) hF0.2 (by decide))))
    refine CallFrame.stepW hcf1 hpc1 hmc hpreM hWm
      (X := fun p => InRange (outOf m0) 1024 p ∨ InRange (F m0 + BitVec.ofNat 64 16) 40 p)
      (fun d' hq => ⟨by have h := hq.2.2.1; rw [hdst, hlen, hzone] at h; exact h, hq.2.2.2⟩)
      (fun p hp j' hj' h => h.elim (ws_apart hpre hpre.oW hpre.oNw p hp j' hj')
        (fun h => ws_out hpre p hp j' hj' (h.widen (by decide) hF0.2 (by decide))))
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
    obtain ⟨hq1, -, hq3, -⟩ := hq
    rw [hdst, hlen, hsrc] at hq1
    rw [hdst, hlen, hzone] at hq3
    have hS2 := s_mapped hpre hcf2.kept
    let ESX := Env.ofMachine st2.data [(SA m0, 56)] (fun _ => 0) 0
    have hwfX : ESX.WF := Env.wf_of ⟨hS2, trivial⟩ (List.pairwise_singleton _ _)
    have hrbp2 : st2.data.regs.get64 .rbp = SA m0 + BitVec.ofNat 64 40 :=
      (hcs2 .rbp rfl).trans ((hm1.regs .rbp _ hbp).trans hP.rbp)
    have hmX : Match ESX SX st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hrbp2.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    ok_split wX_ok with hspX hpo hmem hrgX
    refine walk_thenW hp wX hwfX (by walk_ret) (allWithin_cov wX wX_w nofun) hpc2 hmX ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done
        _ ?_, trivial⟩
    have hd : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwfX hmem
    refine ⟨exit_ret rfl hS2.1 (by decide) (hcf2.word_at (o := 48) (by simp [ws])) hpc3,
      exit_rsp hm3 rfl hspX (by rw [← sa48 m0, BitVec.add_assoc]; rfl), fun n hn b hb => ?_, ?_,
      exit_saved hm3 rfl hS2.1 hpo (fun p hp => ?_)
        (fun q hq hn => (hn (by cases q <;> simp_all [calleeSaved, pops])).elim), hd ▸ hcf2.kept,
      hm3.df.trans hcf2.df⟩
    · rw [hd, memByte_of_bytesOf hq1 (by omega), ← add_ofNat_add]
      exact hby1 _ (by omega) _ (stage_ok n hn b hb)
    · rw [hd]
      refine ((hP.frame.trans hf1).trans hq3).mono fun p h => ?_
      rcases h with ((h | h) | h) | h | h
      · exact .inr (inW hpre (.inl h))
      · exact .inr (inW hpre (.inr h))
      · exact .inr (inW hpre (.inl h))
      · exact .inl h
      · exact .inr (inW hpre (.inl (h.widen (by decide) hF0.2 (by decide))))
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
      · exact ⟨by decide, hcf2.word_at (by simp [ws])⟩
  next => exact absurd hok Bool.false_ne_true

/-- **The contract**: placed anywhere, with `memcpy`'s, `transpose_bytes` writes byte `n` of row `b` as byte `b` of
output column `n`. -/
theorem specW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hmc hpre) fun s1 ⟨h1, P1⟩ => ?_
  refine Eventually.bindW (segW hp hmc hpre wB_ok wB_w s1 h1 P1) fun s2 ⟨h2, P2⟩ => ?_
  refine Eventually.bindW (segW hp hmc hpre wC_ok wC_w s2 h2 P2) fun s3 ⟨h3, P3⟩ => ?_
  refine Eventually.bindW (segW hp hmc hpre wD_ok wD_w s3 h3 P3) fun s4 ⟨h4, P4⟩ => ?_
  refine Eventually.bindW (segW hp hmc hpre wT0_ok wT0_w s4 h4 P4) fun s5 ⟨h5, P5⟩ => ?_
  refine Eventually.bindW (segW hp hmc hpre wK_ok wK_w s5 h5 P5) fun s6 ⟨h6, P6⟩ => ?_
  refine Eventually.bindW (segW hp hmc hpre wT1_ok wT1_w s6 h6 P6) fun s7 ⟨h7, P7⟩ => ?_
  exact finalW hp hmc hpre s7 h7 P7

end

end

end X86.Pilot.TransposeBytes
