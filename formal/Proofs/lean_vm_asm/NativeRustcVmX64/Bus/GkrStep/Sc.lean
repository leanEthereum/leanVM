module

public import NativeRustcVmX64.Bus.GkrStep.Head

/-! # The sumcheck, its tag, and the child buffers -/

namespace NativeRustcVmX64.Bus.GkrStep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.GkrStep
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Sumcheck

public section

private theorem ult64 : ∀ n < 64,
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 64) = true := by native_decide

private theorem pow_step (x : BitVec 64) (h : x.toNat = 1 ∨ x.toNat = 2) :
    (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply .trunc .W32 x)).toNat = 2 ^ x.toNat ∧
      (BinOp.apply .bts .W64 (BitVec.ofNat 64 1) x).toNat = 2 ^ x.toNat + 1 := by
  rcases h with h | h
  · obtain rfl : x = 1#64 := BitVec.eq_of_toNat_eq h
    native_decide
  · obtain rfl : x = 2#64 := BitVec.eq_of_toNat_eq h
    native_decide

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}

private theorem bounds (h : GkrStepPre a s0 g0 m0) : g0.point.size ≤ 63 := by
  have := pre_size h
  change _ ≤ 63 at this
  omega

private theorem sum_pre (h : GkrStepPre a s0 g0 m0) {d : MachineData} {s : TState} {x : EW}
    (fr : FR m0 0 d) (ht : TStateAt d.dmem (reg m0 .rdi) a s) (hg : GkrStateWAt d.dmem (reg m0 .rdx) g0)
    (hx : NativeRustcVm.EWAt d.dmem (off (fb m0) 2024) x)
    (hdi : reg d .rdi = off (fb m0) 1736) (hsi : reg d .rsi = reg m0 .rdi)
    (hdx : reg d .rdx = off (fb m0) 2024) (hcx : (reg d .rcx).toNat = 2 ^ (reg m0 .rsi).toNat + 1)
    (hr8 : reg d .r8 = off (reg m0 .rdx) 80) (hr9 : (reg d .r9).toNat = g0.point.size)
    (ha0 : stackArg d 0 = off (fb m0) 200) (ha1 : (stackArg d 1).toNat = g0.point.size) :
    SumcheckGkrPre a s x g0.point g0.point.size d := by
  let t := reg m0 .rdi
  let p := reg m0 .rdx
  let n := g0.point.size
  have hn : n ≤ 63 := bounds h
  have cx := ctxF h 2096 N_ge
  have ha := atC h (by native_decide) fr
  have hp := pre_gk h
  have hpw : NoWrap p 1592 := hp.2.1
  have hs := pre_stack h
  have ho := outFb h fr le0 (o := 1736) (n := 32) (by native_decide) (by native_decide)
  have hsx := outFb h fr le0 (o := 200) (n := 24*n) (by native_decide) (by omega)
  have hcl := outFb h fr le0 (o := 2024) (n := 24) (by native_decide) (by native_decide)
  have hcount : 2 ≤ 2 ^ (reg m0 .rsi).toNat + 1 ∧ 2 ^ (reg m0 .rsi).toNat + 1 ≤ maxCount := by
    rcases pre_step h with h | h <;> rw [h] <;> native_decide
  have hps : NativeRustcVm.EWsAt d.dmem (off p 80) g0.point.toList := by
    have := hg.point.2.2
    rwa [show off p 72 + 8#64 = off p 80 from off_add _ _ _] at this
  have hra : rspOf d + 8#64 = off (fb m0) 8 := by
    rw [fr.frame.sp, off_zero]
  have hargs : ArgsOk d 2 := by
    refine ⟨?_, ?_⟩
    · rw [hra]; exact mapped_off (cx.mapped_frame fr.frame.kept) (by native_decide)
    · rw [fr.frame.sp, off_zero, stackBelow_toNat (Nat.le_trans N_ge hs.1)]
      have := hs.2.1; omega
  have ep : (off p 80).toNat = p.toNat + 80 := toNat_off (by unfold NoWrap at hpw; omega)
  have hptsub : ∀ {q : BitVec 64} {z : Nat}, Apart p 1592 q z → Apart (off p 80) (24*n) q z := by
    intro q z hq
    unfold Apart at *
    rw [ep]
    change n ≤ 63 at hn
    omega
  have htp : Apart t tstateBytes (off (fb m0) 8) 16 := cx.apart_of_stack cx.tok.1 (by native_decide)
  have hpp : Apart p 1592 (off (fb m0) 200) (24*n) := cx.apart_of_stack hp.2.2.2.2.1 (by omega)
  unfold SumcheckGkrPre SumcheckOk SumcheckClaimOk
  rw [hdi, hsi, hdx, hcx, hr8, hr9, ha0, ha1, hra]
  refine ⟨hargs, ⟨cx.stackOk ha le0, cx.rcAt ha le0, ht, cx.tstateOk ha le0, hcount.1, hcount.2,
    ho, hsx, apartFb h (by native_decide) (by omega) (.inr (by omega)), got_atC h (by native_decide) fr le0 ?_⟩,
    ⟨hx, hcl, apartFb h (by native_decide) (by native_decide) (.inr (by native_decide)),
      apartFb h (by native_decide) (by omega) (.inr (by omega))⟩,
    rfl, hps, ?_, hptsub ((cx.outOk ha le0 hp).2.2.2.2.1), hptsub hp.2.2.1, hptsub hpp, rfl,
    htp, apartFb h (by omega) (by native_decide) (.inr (by native_decide)),
    hptsub (cx.apart_of_stack hp.2.2.2.2.1 (by native_decide)), apartFb h (by native_decide) (by native_decide) (.inr (by native_decide))⟩
  · intro l hl b hb
    have hl := (show (["memcpy"] : List Label).Sublist ["memcpy", "memset"] by native_decide).subset hl
    have hgot := ((pre_got h).1 l hl).2.2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hgot _ (by simp)
    · exact hgot _ (by simp)
    · exact got_apart_frame (pre_got h) h.1 hl N_ge (by change 1736 + 32 ≤ 2096; native_decide)
    · exact got_apart_frame (pre_got h) h.1 hl N_ge (by omega)
    · exact got_apart_frame (pre_got h) h.1 hl N_ge (by change 2024 + 24 ≤ 2096; native_decide)
    · exact hgot _ (by simp)
  · unfold NoWrap at hpw ⊢
    rw [ep]; omega

private theorem wf_set (h : GkrStepPre a s0 g0 m0) {d : MachineData} (fr : FR m0 24 d) {ret : BitVec 64} :
    (frameEnv m0 d 2096 [(gotAddr "memset", 8)] (fun _ ↦ 0) ret).WF := by
  have cx := ctxF h 2096 N_ge
  have hg := pre_got h
  have hl : ("memset" : Label) ∈ ["memcpy", "memset"] := by native_decide
  refine frame_wf ⟨cx.mapped_frame fr.frame.kept, cx.noWrap_frame⟩ (fun x hx ↦ ?_)
    (List.pairwise_pair.mpr (Apart.symm' (apart_frame (hg.1 _ hl).2.2.1 cx.spN N_ge)))
  rw [List.mem_singleton] at hx
  subst x
  exact ⟨Mapped.keeps (hg.mapped hl) fr.frame.kept, (hg.1 _ hl).2.1⟩

private theorem match_set (h : GkrStepPre a s0 g0 m0) {d : MachineData} (fr : FR m0 24 d) {ret : BitVec 64} :
    Match (frameEnv m0 d 2096 [(gotAddr "memset", 8)] (fun _ ↦ 0) ret) setS d := by
  have hm := match_ofMachine (m := d)
    (regions := [(fb m0, 2104), (gotAddr "memset", 8)]) (vars := fun _ ↦ 0) (ret := ret)
    (sregions := [2104, 8]) (known := [(.rsp, .ptr 0 24)])
    (labels := []) (bounds := []) (aliases := [(.gotSlot "memset", 1, 0)])
    ⟨rfl, rfl, trivial⟩ ⟨fr.frame.rsp_eval, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "memset")
  intro i hi
  have hl : ("memset" : Label) ∈ ["memcpy", "memset"] := by native_decide
  simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
    using (fr.got_same h _ hl i hi).trans ((pre_got h).byte hl hi)

/-- Save the claim in the limb order used by the comparison, then clear the child arrays. -/
private theorem init_children (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hset : Spec (Labels.label "memset") MemsetPre MemsetPost)
    {d : MachineData} {s : TState} {c cl : EW} {xs : Array EW} (fr : FR m0 24 d) (hr : Regs m0 xs d)
    (hcb : NativeRustcVm.EWAt d.dmem (off (fb m0) 1712) c)
    (hcl : NativeRustcVm.EWAt d.dmem (off (fb m0) 1744) cl)
    (hxs : NativeRustcVm.EWsAt d.dmem (off (fb m0) 200) xs.toList)
    (hsz : xs.size + (reg m0 .rsi).toNat ≤ busPointCap)
    (ht : TStateAt d.dmem (reg m0 .rdi) a s) (hg : GkrStateWAt d.dmem (reg m0 .rdx) g0)
    (hrun : run0 s0 g0 m0 = gkrChildren (reg m0 .rsi).toNat c cl xs s)
    (cont : ∀ d', AtCh a s0 g0 m0 c cl xs s d' →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d', Host.addrOf (k + b5Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b4Offset)⟩ := by
  let ret := (Host.addrOf (k + b4Offset + b4.length)).toBitVec
  let env := frameEnv m0 d 2096 [(gotAddr "memset", 8)] (fun _ ↦ 0) ret
  have wf : env.WF := wf_set h fr
  refine exec_then (infix_of b4_in_code (by simp [b4]) hp) exit_b4 wf (fun _ _ ↦ rfl)
    (match_set h fr) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hw, hw120, hw112, hw104, hdi, hsi, hdx, h13, hk⟩ := ok_b4
  obtain ⟨fr', hs'⟩ := fr.block0 (pre_stack h) N_ge wf hm hmid slots_le (fun w hp ↦ (W0_spec hw w hp).1)
  have hr' := hr.block hm hk
  have ht' := tsKeep h (hm.kept wf) hs' (fun _ hq ↦ .inl (fb_stack h hq)) ht
  have hg' := gsKeep h hs' (fun _ hq ↦ .inl (fb_stack h hq)) hg
  have hew := ewAt_iff.mp hcl
  rw [off_off, off_off] at hew
  have hw0 := wordAt_write hm (r := 0) (o := 120) rfl (by native_decide) hw120
  have hw1 := wordAt_write hm (r := 0) (o := 112) rfl (by native_decide) hw112
  have hw2 := wordAt_write hm (r := 0) (o := 104) rfl (by native_decide) hw104
  rw [loadFb (ret := ret) (rest := [(gotAddr "memset", 8)]) hew.1, UInt64.ofBitVec_toBitVec] at hw0
  rw [loadFb (ret := ret) (rest := [(gotAddr "memset", 8)]) hew.2.1, UInt64.ofBitVec_toBitVec] at hw1
  rw [loadFb (ret := ret) (rest := [(gotAddr "memset", 8)]) hew.2.2, UInt64.ofBitVec_toBitVec] at hw2
  have keep : ∀ {o : Nat} {bs : List UInt8}, 128 ≤ o → o + bs.length ≤ 2096 →
      NativeRustcVm.BytesAt d.dmem (off (fb m0) o) bs → NativeRustcVm.BytesAt st.data.dmem (off (fb m0) o) bs := by
    intro o bs hlo hhi hb
    refine keepB wf hm hmid hhi (fun w hmem _ ↦ ?_) hb
    obtain ⟨-, r, hmem, _, hw'⟩ := W0_spec hw w hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> exact .inl (by omega)
  have hd : reg st.data .rdi = off (fb m0) 1736 := (rv hm hdi).trans (eval_ptr0 1736)
  have hn : (reg st.data .rdx).toNat = 288 := congrArg BitVec.toNat (rv hm hdx)
  have hl := le16 (X := 0) (by simp)
  have cx := ctxF h 2080 (Nat.le_trans (by native_decide) N_ge)
  have hp' : MemsetPre st.data := by
    unfold MemsetPre
    rw [hd, hn]
    have ho := outFb h fr' hl (o := 1736) (n := 288) (by native_decide) (by native_decide)
    exact ⟨cx.stackOk (atC h (by native_decide) fr') hl, ho.1, ho.2.1,
      by simpa [stackBelow] using ho.2.2.2.2.1⟩
  refine fr'.call (c := 16) (Nc := 0) (lo := 1736) (len := 288)
    (X := NativeRustcVm.InRange (off (fb m0) 1736) 288) h.1 N_ge (by native_decide) hl
    (slots_call (by native_decide) (by native_decide)) (by native_decide) (outs_not_frame h) (fun _ ↦ .inr)
    hset hpc hp' (fun _ hp ↦ ⟨?_, hp.2.2.2⟩) fun m fr'' hp'' so cs ↦ ?_
  · have hs := hp.2.2.1
    rw [hd, hn] at hs
    exact NativeRustcVm.SameOutside.mono hs (fun _ ↦ .inr)
  have hs : ∀ q, NativeRustcVm.InRange (stackBelow st.data 0) 0 q ∨
      NativeRustcVm.InRange (off (fb m0) 1736) 288 q → NativeRustcVm.InRange (stackBelow m0 gkrStepStack) gkrStepStack q :=
    fun _ hq ↦ hq.elim (fun hq ↦ absurd hq (Nat.not_lt_zero _)) (fbo_stack h (by decide : 1736 + 288 ≤ 2096))
  have keep' : ∀ {o : Nat} {bs : List UInt8}, 16 ≤ o → o + bs.length ≤ 1736 →
      NativeRustcVm.BytesAt st.data.dmem (off (fb m0) o) bs → NativeRustcVm.BytesAt m.dmem (off (fb m0) o) bs := by
    intro o bs hlo hhi hb
    exact keepCall h fr' hl so hlo (by omega) (fun i hi hiq ↦
      fbo_apart h (o := 1736) (n := 288) (o' := o+i) (n' := 1) (by native_decide) (by omega)
        (.inr (by omega)) hiq (NativeRustcVm.inRange_self (by native_decide))) hb
  have hcap : busPointCap = 63 := rfl
  have hxlen : (xs.toList.flatMap NativeRustcVm.ewBytes).length = 24 * xs.size := by
    rw [NativeRustcVm.length_ewsBytes, Array.length_toList]
  refine at_pc (next_pc b4_next) (cont m ⟨fr'', hr'.call cs,
    (cs .r13 rfl).trans ((rv hm h13).trans (eval_ptr0 1736)),
    keep' (by native_decide) (by simp [NativeRustcVm.length_ewBytes]) (keep (by native_decide) (by simp [NativeRustcVm.length_ewBytes]) hcb),
    keep' (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) hw0,
    keep' (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) hw1,
    keep' (by native_decide) (by simp [NativeRustcVm.length_wordBytes]) hw2,
    keep' (by native_decide) (by rw [hxlen]; omega) (keep (by native_decide) (by rw [hxlen]; omega) hxs), hsz,
    tsKeep h hp''.2.2.2.2 so (fun q hq ↦ .inl (hs q hq)) ht', gsKeep h so (fun q hq ↦ .inl (hs q hq)) hg', hrun⟩)

/-- Run the equality-point sumcheck, and on success prepare the children's three reads. -/
theorem sc_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hsc : ∀ s x pt n, Spec (Labels.label NativeRustcVmX64.Vm.SumcheckOfGkrStep.entryLabel)
      (SumcheckGkrPre a s x pt n) (SumcheckGkrPost a s x pt n))
    (hset : Spec (Labels.label "memset") MemsetPre MemsetPost)
    (cont : ∀ d c cl xs s2, AtCh a s0 g0 m0 c cl xs s2 d →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b5Offset)⟩)
    {d : MachineData} (hd : AtPE a s0 g0 m0 d) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨d, Host.addrOf (k + b2Offset)⟩ := by
  let p := reg m0 .rdx
  let t := reg m0 .rdi
  let n := g0.point.size
  let c := s0.sponge.squeeze.1
  let x := polyEval g0.values c
  let s1 : TState := {s0 with sponge := s0.sponge.squeeze.2}
  let r := (sumcheckFn x (2 ^ (reg m0 .rsi).toNat + 1) (fun i ↦ g0.point[i]?) n).run s1
  have hrun : run0 s0 g0 m0 = r.bind (fun y ↦ gkrChildren (reg m0 .rsi).toNat c y.1.2 y.1.1 y.2) := by
    rw [show run0 s0 g0 m0 = (gkrStep (reg m0 .rsi).toNat g0).run s0 from rfl, gkrStep_run']
    rfl
  have hn := bounds h
  have hN : n < 64 := by change n ≤ 63 at hn; omega
  have hbits : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let ret := (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  let env := frameEnv m0 d 2096 [(p, 1592)] (fun _ ↦ 0) ret
  have wf : env.WF := wfS h hd.fr.frame.kept ret
  refine exec_then (infix_of b2_in_code (by simp [b2]) hp) exit_b2 wf (fun _ _ ↦ rfl)
    (match_sS hd.fr hd.rbx ret) fun st hm hpc ↦ ?_
  obtain ⟨hmid, hw, hw8, hw16, hdi, hsi, hdx, hcx, hr8, hr9, hbp, h12, hbx, hk⟩ := ok_b2
  obtain ⟨fr, hs⟩ := hd.fr.block0 (pre_stack h) N_ge wf hm hmid slots_le (fun w hw' ↦ (W0_spec hw w hw').1)
  have hts := tsKeep h (hm.kept wf) hs (fun _ hq ↦ .inl (fb_stack h hq)) hd.ts
  have hgs := gsKeep h hs (fun _ hq ↦ .inl (fb_stack h hq)) hd.gs
  have keep : ∀ {o : Nat} {bs : List UInt8}, 1712 ≤ o → o + bs.length ≤ 2096 →
      NativeRustcVm.BytesAt d.dmem (off (fb m0) o) bs → NativeRustcVm.BytesAt st.data.dmem (off (fb m0) o) bs := by
    intro o bs hlo hhi hb
    refine keepB wf hm hmid hhi (fun w hm _ ↦ ?_) hb
    obtain ⟨-, r, hm, _, hl⟩ := W0_spec hw w hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact .inl (by omega)
  have hcl := keep (bs := NativeRustcVm.ewBytes x) (o := 2024) (by native_decide) (by simp [NativeRustcVm.length_ewBytes]) hd.claim
  have hcb := keep (bs := NativeRustcVm.ewBytes c) (o := 1712) (by native_decide) (by simp [NativeRustcVm.length_ewBytes]) hd.combiner
  have hld : env.load 1 72 8 = BitVec.ofNat 64 n := by
    have hw := hd.gs.point.2.1
    rw [Array.length_toList] at hw
    exact load_ofMachine (r := 1) rfl hw
  have hlen : lenS.eval env = BitVec.ofNat 64 n := by
    show (if CmpOp.apply .ult .W64 (env.load 1 72 8) 64#64 then env.load 1 72 8 else 0#64) = _
    rw [hld, ult64 n hN]; rfl
  have hp80 : (Sym.ite (.cmp .ult .W64 (.load 1 72 8) (.lit 64)) (.ptr 1 80) (.lit 8)).eval env = off p 80 := by
    show (if CmpOp.apply .ult .W64 (env.load 1 72 8) 64#64 then env.base 1 + BitVec.ofInt 64 80 else 8#64) = _
    rw [hld, ult64 n hN]; rfl
  have pow := pow_step (reg m0 .rsi) (pre_step h)
  have hpow : (powS.eval env).toNat = 2 ^ (reg m0 .rsi).toNat := by
    change (BinOp.apply .shl .W64 1#64 (UnOp.apply .trunc .W32 (reg d .r14))).toNat = _
    rw [hd.r14]; exact pow.1
  have hcnt : ((Sym.bin .bts .W64 (.lit 1) (.reg .r14)).eval env).toNat = 2 ^ (reg m0 .rsi).toNat + 1 := by
    change (BinOp.apply .bts .W64 1#64 (reg d .r14)).toNat = _
    rw [hd.r14]; exact pow.2
  have edi : reg st.data .rdi = off (fb m0) 1736 := (rv hm hdi).trans (eval_ptr0 1736)
  have esi : reg st.data .rsi = t := (rv hm hsi).trans hd.r15
  have edx : reg st.data .rdx = off (fb m0) 2024 := (rv hm hdx).trans hd.r13
  have ecx := (congrArg BitVec.toNat (rv hm hcx)).trans hcnt
  have er8 : reg st.data .r8 = off p 80 := (rv hm hr8).trans hp80
  have er9 := (congrArg BitVec.toNat (rv hm hr9)).trans ((congrArg BitVec.toNat hlen).trans hbits)
  have ea0 : stackArg st.data 0 = off (fb m0) 200 := by
    rw [stackArg_of (c := 0) fr.frame.sp (i := 0) (wordAt_write hm (r := 0) (o := 8) rfl (by native_decide) hw8)]
    exact eval_ptr0 200
  have ea1 : (stackArg st.data 1).toNat = n := by
    rw [stackArg_of (c := 0) fr.frame.sp (i := 1) (wordAt_write hm (r := 0) (o := 16) rfl (by native_decide) hw16)]
    exact (congrArg BitVec.toNat hlen).trans hbits
  have hpre := sum_pre h fr hts hgs hcl edi esi edx ecx er8 er9 ea0 ea1
  let X := fun q ↦ NativeRustcVm.InRange (off (fb m0) 1736) 32 q ∨
    NativeRustcVm.InRange (off (fb m0) 200) (24*n) q ∨ NativeRustcVm.InRange t tstateBytes q ∨
    NativeRustcVm.InRange (off (fb m0) 2024) 24 q
  have hxrange : ∀ {o len : Nat}, 200 ≤ o → o + len ≤ 2048 → ∀ q,
      NativeRustcVm.InRange (off (fb m0) o) len q → NativeRustcVm.InRange (off (fb m0) 200) 1848 q := by
    intro o len hlo hhi q hq
    have hs := h.1.2.1
    rw [inRange_toNat (by rw [fb_off_toNat h.1 N_ge (by omega)]; have := h.1.1; omega),
      fb_off_toNat h.1 N_ge (by omega)] at hq
    rw [inRange_toNat (by rw [fb_off_toNat h.1 N_ge (by native_decide)]; have := h.1.1; omega),
      fb_off_toNat h.1 N_ge (by native_decide)]
    omega
  refine fr.call (c := 0) (Nc := sumcheckGkrStack) (lo := 200) (len := 1848) (X := X) h.1 N_ge
    (by native_decide) le0 (slots_call (by native_decide) (by native_decide)) (by native_decide) (outs_not_frame h) (fun q hq ↦ ?_)
    (hsc s1 x g0.point n) hpc hpre (fun _ hq ↦ ⟨?_, hq.2.2⟩) fun m fr1 hq so cs ↦ ?_
  · rcases hq with hq | hq | hq | hq
    · exact .inr (hxrange (by native_decide) (by native_decide) q hq)
    · exact .inr (hxrange (by native_decide) (by change n ≤ 63 at hn; omega) q hq)
    · exact .inl (.inl hq)
    · exact .inr (hxrange (by native_decide) (by native_decide) q hq)
  · have hs := hq.2.1
    rw [edi, ea0, esi, edx] at hs
    exact NativeRustcVm.SameOutside.mono hs fun _ hq ↦ by
      rcases hq with hq | hq | hq | hq | hq
      · exact .inr (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inl hq)))
      · exact .inr (.inr (.inr (.inr hq)))
      · exact .inl hq
  obtain ⟨⟨hopt, hslots, ht'⟩, -, -⟩ := hq
  rw [edi, ecx] at hopt
  rw [ea0, ecx] at hslots
  rw [esi, ecx] at ht'
  have hregs : Regs m0 g0.point st.data := ⟨(rv hm hbx).trans (eval_ptr rfl),
    (kr hm hk (by simp : .r14 ∈ _)).trans hd.r14, (kr hm hk (by simp : .r15 ∈ _)).trans hd.r15,
    (congrArg BitVec.toNat (rv hm hbp)).trans hpow,
    (congrArg BitVec.toNat (rv hm h12)).trans ((congrArg BitVec.toNat hlen).trans hbits)⟩
  have hgs1 := gsKeep h so (fun q hq ↦ by
    rcases hq with hq | hq | hq | hq | hq
    · exact .inl (calleeStack h (by native_decide) fr le0 hq)
    · exact .inl (fbo_stack h (by decide : 1736 + 32 ≤ 2096) hq)
    · exact .inl (fbo_stack h (by change n ≤ 63 at hn; omega : 200 + 24*n ≤ 2096) hq)
    · exact .inr hq
    · exact .inl (fbo_stack h (by decide : 2024 + 24 ≤ 2096) hq)) hgs
  have hcb1 := keepCall h fr le0 so (bs := NativeRustcVm.ewBytes c) (o := 1712) (by native_decide)
    (by simp [NativeRustcVm.length_ewBytes]) (fun i hi hq ↦ by
      rw [NativeRustcVm.length_ewBytes] at hi
      rcases hq with hq | hq | hq | hq
      · exact fbo_apart h (o := 1736) (n := 32) (o' := 1712+i) (n' := 1) (by native_decide) (by omega)
          (.inr (by omega)) hq (NativeRustcVm.inRange_self (by native_decide))
      · change n ≤ 63 at hn
        exact fbo_apart h (o := 200) (n := 24*n) (o' := 1712+i) (n' := 1) (by omega) (by omega)
          (.inl (by omega)) hq (NativeRustcVm.inRange_self (by native_decide))
      · exact fb_not_outs h (j := 1712+i) (by omega) (.inl hq)
      · exact fbo_apart h (o := 2024) (n := 24) (o' := 1712+i) (n' := 1) (by native_decide) (by omega)
          (.inr (by omega)) hq (NativeRustcVm.inRange_self (by native_decide))) hcb
  have wf3 := wf0 h fr1.frame.kept 0
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) exit_b3 wf3 nofun (next_pc b2_next)
    (match_ofMachine ⟨rfl, trivial⟩ ⟨fr1.frame.rsp_eval, trivial⟩ trivial trivial trivial) fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hm3', hmem3, hk3⟩ := ok_b3
  obtain ⟨fr3, hd3⟩ := FR.block_nil h fr1 wf3 hm3 hm3' hmem3
  simp only [PcOk] at hpc3
  sym_simp_at hpc3
  change OptEWAt m.dmem (off (fb m0) 1736) (r.map (·.1.2)) at hopt
  change (∀ ys v s', r = some ((ys, v), s') → NativeRustcVm.EWsAt m.dmem (off (fb m0) 200) ys.toList) at hslots
  change NextAt m.dmem t a r at ht'
  cases hr : r with
  | none =>
    rw [hr] at hopt
    have hz : (frameEnv m0 m 2096 [] (fun _ ↦ 0) 0).load 0 1736 4 = 0#64 := load4_of_tag (.inl rfl) hopt
    simp only [hz] at hpc3
    simp (config := {decide := true}) only [↓reduceIte] at hpc3
    exact at_pc (hpc3.trans (hp.label label_14_at)) (fail_spec hp h fr3 (by rw [hrun, hr]; rfl))
  | some z =>
    obtain ⟨⟨xs, cl⟩, s2⟩ := z
    rw [hr] at hopt
    obtain ⟨htg, hcl'⟩ := (hopt : OptEWAt m.dmem (off (fb m0) 1736) (some cl))
    have hz : (frameEnv m0 m 2096 [] (fun _ ↦ 0) 0).load 0 1736 4 = 1#64 := load4_of_tag (.inr rfl) htg
    simp only [hz] at hpc3
    simp (config := {decide := true}) only [↓reduceIte] at hpc3
    have hx : xs.size = g0.point.size := sumcheckFn_size _ _ _ _ hr
    have rg := (hregs.call cs).call (fun r hc ↦ kr hm3 hk3 (cs_mem hc))
    have rg' : Regs m0 xs st3.data := ⟨rg.rbx, rg.r14, rg.r15, rg.rbp, rg.r12.trans hx.symm⟩
    have hs' : xs.size + (reg m0 .rsi).toNat ≤ busPointCap := hx ▸ pre_size h
    have hc' : NativeRustcVm.EWAt m.dmem (off (fb m0) 1744) cl := by
      change NativeRustcVm.EWAt m.dmem (off (off (fb m0) 1736) 8) cl at hcl'
      rwa [off_off] at hcl'
    refine at_pc (hpc3.trans (next_pc b3_next)) (init_children hp h hset fr3 rg'
      (hd3 ▸ hcb1) (hd3 ▸ hc') (hd3 ▸ hslots xs cl s2 hr) hs'
      (hd3 ▸ ht' (xs, cl) s2 hr) (hd3 ▸ hgs1) (by rw [hrun, hr]; rfl) (cont · c cl xs s2))

end
end NativeRustcVmX64.Bus.GkrStep
