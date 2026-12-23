module

public import NativeRustcVmX64.Sumcheck.Plain.Exec
public import NativeRustcVmX64.Sumcheck.Loop
public meta import NativeRustcVmX64.Sumcheck.Plain.Exec

/-!
# `sumcheck` with `sumcheck_plain`'s closure: the frame, the entry, the exits (x86-64)

The prologue establishes the 240-byte frame and either skips directly to the result or enters
`b2`. The loop's saved registers and spills describe the polynomial, mutable claim and challenge
cursor. The successful exit reads the claim and both exits restore the saved registers.
-/

namespace NativeRustcVmX64.Sumcheck.Plain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck

@[expose] public section

/-- The frame base, below the entry's stack pointer. -/
abbrev fP (m0 : MachineData) : BitVec 64 := stackBelow m0 240

/-- The transcript, result, slots, number of rounds and polynomial count. -/
abbrev tP (m0 : MachineData) : BitVec 64 := reg m0 .rsi
abbrev outP (m0 : MachineData) : BitVec 64 := reg m0 .rdi
abbrev slP (m0 : MachineData) : BitVec 64 := reg m0 .r8
abbrev nP (m0 : MachineData) : Nat := (reg m0 .r9).toNat
abbrev cntP (m0 : MachineData) : Nat := (reg m0 .rcx).toNat

/-- The loop's frame. -/
abbrev FrP [Labels] (m0 : MachineData) (o : Nat) (m : MachineData) : Prop :=
  SF m0 (tP m0) (slP m0) (nP m0) sumcheckPlainStack 240 slots o m

/-- The four pointer and length spills the loop preserves. -/
structure Spills (m0 m : MachineData) : Prop where
  out : NativeRustcVm.WordAt m.dmem (off (fP m0) 8) (UInt64.ofBitVec (outP m0))
  claim : NativeRustcVm.WordAt m.dmem (off (fP m0) 16) (UInt64.ofBitVec (cp m0))
  stop : NativeRustcVm.WordAt m.dmem (off (fP m0) 24) (UInt64.ofNat (24 * nP m0))
  slots : NativeRustcVm.WordAt m.dmem (off (fP m0) 32) (UInt64.ofBitVec (slP m0))

/-- The callee-saved registers live at the loop head. -/
structure Regs (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  rbx : reg m .rbx = off (fP m0) 72
  rbp : reg m .rbp = cp m0
  r12 : reg m .r12 = reg m0 .rcx
  r13 : reg m .r13 = tP m0
  r15 : reg m .r15 = BitVec.ofNat 64 (24 * i)

/-- The model's run after `i` rounds, with the current claim at its borrowed address. -/
def RoundsP (a : NativeRustcVm.Region) (s : TState) (x : EW) (m0 : MachineData) (d : Mem 64)
    (i : Nat) : Prop :=
  ∃ c, NativeRustcVm.EWAt d (cp m0) c ∧ Rounds d (tP m0) a (slP m0) x (cntP m0) (fun _ ↦ none) s i c

/-- **The loop's invariant** at `.L2`, `i < n` rounds done. -/
structure Inv [Labels] (a : NativeRustcVm.Region) (s : TState) (x : EW) (m0 : MachineData)
    (i : Nat) (m : MachineData) : Prop where
  fr : FrP m0 8 m
  lt : i < nP m0
  spills : Spills m0 m
  regs : Regs m0 i m
  run : RoundsP a s x m0 m.dmem i

/-- At `.L5`: every round done. -/
structure Done [Labels] (a : NativeRustcVm.Region) (s : TState) (x : EW) (m0 m : MachineData) : Prop where
  fr : FrP m0 8 m
  out : NativeRustcVm.WordAt m.dmem (off (fP m0) 8) (UInt64.ofBitVec (outP m0))
  rbp : reg m .rbp = cp m0
  run : RoundsP a s x m0 m.dmem (nP m0)

/-- The exit frame always has a result window, plus a read-only claim window on success. -/
abbrev envO (m0 m : MachineData) (rest : List (BitVec 64 × Nat)) : Env :=
  frameEnv m0 m 240 ((outP m0, 32) :: rest) (fun _ ↦ 0) 0

/-- The body's environment. -/
abbrev envB (m0 m : MachineData) (ret : BitVec 64) : Env := frameEnv m0 m 240 [] (fun _ ↦ 0) ret

end

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 240 := by native_decide

theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide

theorem Keeps.reg {S : SState} {rs : List Reg64} (h : Keeps S rs = true) {r : Reg64} (hr : r ∈ rs) :
    S.reg r = some (.reg r) := by
  simp only [Keeps, List.all_eq_true, beq_iff_eq] at h
  exact h r hr

/-- Preserve the four spills through a block or call that misses their words. -/
theorem Spills.keep {m0 m m' : MachineData} (h : Spills m0 m)
    (hk : ∀ o w, 8 ≤ o → o + 8 ≤ 40 → NativeRustcVm.WordAt m.dmem (off (fP m0) o) w →
      NativeRustcVm.WordAt m'.dmem (off (fP m0) o) w) : Spills m0 m' :=
  ⟨hk 8 _ (by native_decide) (by native_decide) h.out, hk 16 _ (by native_decide) (by native_decide) h.claim,
    hk 24 _ (by native_decide) (by native_decide) h.stop, hk 32 _ (by native_decide) (by native_decide) h.slots⟩

/-- Propagate the live callee-saved registers across a block or call that leaves them alone. -/
theorem Regs.keep {m0 m m' : MachineData} {i : Nat} (h : Regs m0 i m)
    (hk : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], reg m' r = reg m r) : Regs m0 i m' :=
  ⟨(hk .rbx (by simp)).trans h.rbx, (hk .rbp (by simp)).trans h.rbp,
    (hk .r12 (by simp)).trans h.r12, (hk .r13 (by simp)).trans h.r13, (hk .r15 (by simp)).trans h.r15⟩

/-- `3 * (n <<< 3)` forms the byte length even before the machine's bounds are used. -/
private theorem eval_endBytes [Labels] {env : Env} :
    endBytes.eval env = BitVec.ofNat 64 (24 * (env.regs .r9).toNat) := by
  simp only [endBytes, Sym.eval, BinOp.apply, low_W64, ext_W64,
    show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_mul,
    BitVec.toNat_ofNat, Width.bits]
  omega

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {x : EW} {m0 : MachineData}

theorem geo (h : SumcheckPlainPre a s x m0) :
    Geo a s x m0 (tP m0) (outP m0) (slP m0) (cntP m0) (nP m0) sumcheckPlainStack 240 slots 192 :=
  ⟨h.1, by unfold sumcheckPlainStack; omega, by native_decide, by native_decide, h.2⟩

theorem wf_envO (h : SumcheckPlainPre a s x m0) {o : Nat} {m : MachineData} (hf : FrP m0 o m)
    (success : Bool) : (envO m0 m (if success then [(cp m0, 24)] else [])).WF := by
  have g := geo h
  cases success
  · change (envO m0 m []).WF
    refine frame_wf ⟨g.ctx.mapped_frame hf.frame.kept, g.ctx.noWrap_frame⟩ (fun z hz ↦ ?_)
      (List.pairwise_pair.mpr (Apart.symm' (apart_frame g.outOk.2.2.2.2.1 g.ctx.spN g.ctx.le)))
    rw [List.mem_singleton] at hz
    subst hz
    exact ⟨Mapped.keeps g.outOk.1 hf.frame.kept, g.outOk.2.1⟩
  · change (envO m0 m [(cp m0, 24)]).WF
    refine frame_wf ⟨g.ctx.mapped_frame hf.frame.kept, g.ctx.noWrap_frame⟩ (fun z hz ↦ ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨Mapped.keeps g.outOk.1 hf.frame.kept, g.outOk.2.1⟩
      · exact ⟨Mapped.keeps g.cpOk.1 hf.frame.kept, g.cpOk.2.1⟩
    · refine List.Pairwise.cons (fun z hz ↦ ?_) (List.pairwise_pair.mpr (g.claimOk.2.2.1.symm))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact (apart_frame g.outOk.2.2.2.2.1 g.ctx.spN g.ctx.le).symm
      · exact (apart_frame g.cpOk.2.2.2.2.1 g.ctx.spN g.ctx.le).symm

theorem wf_envB (h : SumcheckPlainPre a s x m0) {o : Nat} {m : MachineData} (hf : FrP m0 o m)
    (ret : BitVec 64) : (envB m0 m ret).WF :=
  frame_wf ⟨(geo h).ctx.mapped_frame hf.frame.kept, (geo h).ctx.noWrap_frame⟩ (by simp)
    (List.pairwise_singleton _ _)

theorem match_bodyS {m : MachineData} (hf : FrP m0 8 m) (ret : BitVec 64) :
    Match (envB m0 m ret) bodyS m :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hf.frame.rsp_eval, trivial⟩ trivial trivial trivial

theorem match_outS {m : MachineData} (hf : FrP m0 8 m)
    (hout : NativeRustcVm.WordAt m.dmem (off (fP m0) 8) (UInt64.ofBitVec (outP m0)))
    (hc : reg m .rbp = cp m0) : Match (envO m0 m [(cp m0, 24)]) outS m := by
  have hal : (Sym.load 0 8 8).eval (envO m0 m [(cp m0, 24)]) =
      (envO m0 m [(cp m0, 24)]).base 1 + BitVec.ofInt 64 0 := by
    rw [ofInt_zero64, BitVec.add_zero]
    exact load_ofMachine (o := 8) rfl hout
  exact match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hf.frame.rsp_eval, known_ptr rfl hc, trivial⟩
    trivial trivial ⟨hal, trivial⟩

theorem match_failS {m : MachineData} (hf : FrP m0 8 m)
    (hout : NativeRustcVm.WordAt m.dmem (off (fP m0) 8) (UInt64.ofBitVec (outP m0))) :
    Match (envO m0 m []) failS m := by
  have hal : (Sym.load 0 8 8).eval (envO m0 m []) = (envO m0 m []).base 1 + BitVec.ofInt 64 0 := by
    rw [ofInt_zero64, BitVec.add_zero]
    exact load_ofMachine (o := 8) rfl hout
  exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.frame.rsp_eval, trivial⟩ trivial trivial ⟨hal, trivial⟩

end

variable [Host] {a : NativeRustcVm.Region} {s : TState} {x : EW} {m0 : MachineData} {k : Nat}

/-- **The exits' common end**: after `b9`, the registers restored, the postcondition. -/
theorem exit_post (hpre : SumcheckPlainPre a s x m0) {m : MachineData} (hf : FrP m0 8 m)
    {rest : List (BitVec 64 × Nat)} (hwf : (envO m0 m rest).WF)
    {S' : SState} {st : MachineState} (hm' : Match (envO m0 m rest) S' st.data)
    (hepi : EpiOk 240 slots S' = true) (hW : ∀ w ∈ S'.mem, w.r = 1 ∧ w.off + w.n ≤ 32)
    (hpc : PcOk (envO m0 m rest) (.ret (.load 0 240 8)) 0 st)
    {r : Option ((Array EW × EW) × TState)}
    (hr : r = (sumcheckPlain x (cntP m0) (nP m0)).run s)
    (hxs : ∀ xs c s', r = some ((xs, c), s') →
      xs.toList.length ≤ nP m0 ∧ NativeRustcVm.EWsAt m.dmem (slP m0) xs.toList)
    (hts : NextAt m.dmem (tP m0) a r)
    (ho : OptEWAt st.data.dmem (outP m0) (r.map (·.1.2))) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ SumcheckPlainPost a s x m0 st.data := by
  have g := geo hpre
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf.frame hwf hm' hepi
  simp only [PcOk, Sym.eval] at hpc
  have hs : NativeRustcVm.SameOutside m.dmem st.data.dmem (NativeRustcVm.InRange (outP m0) 32) :=
    sameOutside_region hwf hm' (r := 1) rfl fun w hw ↦ ⟨(hW w hw).1, Nat.zero_le _, (hW w hw).2⟩
  have hosl : ∀ q, NativeRustcVm.InRange (outP m0) 32 q →
      ¬ NativeRustcVm.InRange (slP m0) (24 * nP m0) q := fun q hq ↦
    not_inRange_of_apart g.ok.2.2.2.2.2.2.2.2.1 g.outOk.2.1 g.slOk.2.1 hq
  refine ⟨hpc.trans (hf.frame.load_ret g.ok.1 (by unfold sumcheckPlainStack; omega)), hrsp, ?_⟩
  unfold SumcheckPlainPost
  dsimp only
  rw [← hr]
  refine ⟨⟨ho, fun xs c s' h ↦ g.sl_keep hs hosl (hxs xs c s' h).1 (hxs xs c s' h).2,
    fun x s' h ↦ (hts x s' h).frame (hm'.kept hwf) (fun q hq ↦ g.ctx.out_not_t g.outOk hq) hs⟩,
    NativeRustcVm.SameOutside.mono (hf.same.trans hs) fun q hq ↦ ?_, hsv⟩
  rcases hq with (hq | hq | hq | hq) | hq
  · exact .inr (.inr (.inr (.inr hq)))
  · exact .inr (.inr (.inl hq))
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inr (.inl hq)))
  · exact .inl hq

/-- **`b7`, `b9`**: every round done, the claim into the output, the exit. -/
theorem exit_done (hp : Placed code k) (hpre : SumcheckPlainPre a s x m0) {m : MachineData}
    (hd : Done a s x m0 m) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        SumcheckPlainPost a s x m0 st.data)
      ⟨m, Host.addrOf (k + NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.b7Offset)⟩ := by
  obtain ⟨c, hc, xs, sn, hrun, hsz, hxs, hts⟩ := hd.run
  have hr : (sumcheckPlain x (cntP m0) (nP m0)).run s =
      some ((xs, c), sn) := by
    rw [← sumcheckFn_none]; exact hrun
  have hwf := wf_envO hpre hd.fr true
  refine exec_then (infix_of b7_in_code (by simp [b7]) hp) exit_b7 hwf nofun
    (match_outS hd.fr hd.out hd.rbp) fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  rw [hp.label NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.label_6_at] at hpc1
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) exit_b9a hwf nofun hpc1 hm1
    fun st2 hm2 hpc2 ↦ Eventually.done _ ?_
  obtain ⟨hepi, hW, hW0, hW8, hW16, hW24⟩ := ok_b9a
  refine exit_post hpre hd.fr hwf hm2 hepi hW hpc2 hr.symm
    (fun xs' c s' h ↦ by cases h; exact ⟨by simp [hsz], hxs⟩)
    (fun x s' h ↦ by cases h; exact hts) ?_
  have w0 := wordAt_written hm2 (r := 1) (o := 0) rfl (by omega) hW0 (w := 1) rfl
  obtain ⟨hc0, hc1, hc2⟩ := ewAt_iff.mp hc
  rw [off_zero] at w0
  refine ⟨w0, ewAt_written hm2 (r := 1) (o := 8) rfl (by omega) hW8 hW16 hW24 ?_ ?_ ?_⟩
  · exact load_ofMachine (r := 2) (o := 0) rfl (by rwa [off_zero])
  · exact load_ofMachine (r := 2) (o := 8) rfl hc1
  · exact load_ofMachine (r := 2) (o := 16) rfl hc2

/-- **`b8`, `b9`**: a rejected round, `None` into the output, the exit. -/
theorem exit_fail (hp : Placed code k) (hpre : SumcheckPlainPre a s x m0) {m : MachineData}
    (hf : FrP m0 8 m)
    (hout : NativeRustcVm.WordAt m.dmem (off (fP m0) 8) (UInt64.ofBitVec (outP m0)))
    (hnone : (sumcheckFn x (cntP m0) (fun _ ↦ none) (nP m0)).run s = none) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        SumcheckPlainPost a s x m0 st.data)
      ⟨m, Host.addrOf (k + NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.b8Offset)⟩ := by
  have hwf := wf_envO hpre hf false
  refine exec_then (infix_of b8_in_code (by simp [b8]) hp) exit_b8 hwf nofun
    (match_failS hf hout) fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  refine exec_at (infix_of b9_in_code (by simp [b9]) hp) exit_b9b hwf nofun
    (hpc1.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.b8_next)) hm1 fun st2 hm2 hpc2 ↦ Eventually.done _ ?_
  obtain ⟨hepi, hW, hW0⟩ := ok_b9b
  refine exit_post hpre hf hwf hm2 hepi hW hpc2 (r := none)
    (by rw [← sumcheckFn_none]; exact hnone.symm) (fun _ _ _ h ↦ (nomatch h))
    (fun _ _ h ↦ (nomatch h)) ?_
  have w0 := wordAt_written hm2 (r := 1) (o := 0) rfl (by omega) hW0 (w := 0) rfl
  rw [off_zero] at w0
  exact w0

/-- The prologue enters the loop unless the round count is zero. -/
theorem entry_spec (hp : Placed code k) (hpre : SumcheckPlainPre a s x m0) :
    Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = Host.addrOf (k + b7Offset) ∧ Done a s x m0 st.data) ∨
        (st.pc = Host.addrOf (k + b2Offset) ∧ Inv a s x m0 0 st.data))
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  have g := geo hpre
  have hst := g.ok.1
  have hle : 240 ≤ sumcheckPlainStack := by unfold sumcheckPlainStack; omega
  let env := envB m0 m0 0
  have hwf : env.WF := frame_wf ⟨frame_mapped hst hle, frame_noWrap hst hle⟩ (by simp)
    (List.pairwise_singleton _ _)
  have hm : Match env entryS m0 :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial
  -- A prologue establishes the frame, leaving the original transcript and claim in place.
  have hpro : ∀ {S : SState} {d : MachineData}, Match env S d → ProOk 240 8 slots S = true →
      (∀ w ∈ S.mem, w.r = 0) → WordW 0 8 (.reg .rdi) S →
      FrP m0 8 d ∧ NativeRustcVm.WordAt d.dmem (off (fP m0) 8) (UInt64.ofBitVec (outP m0)) ∧
        RoundsP a s x m0 d.dmem 0 := by
    intro S d hmS hP hall hW8
    have hs : NativeRustcVm.SameOutside m0.dmem d.dmem (NativeRustcVm.InRange (fP m0) 240) :=
      sameOutside_low hwf hmS (r := 0) rfl (hi := 240) (by omega) fun w hw ↦
        ⟨hall w hw, belowRet_spec (belowRet_of_pro hP) w hw (hall w hw)⟩
    refine ⟨⟨Frame.of_prologue Frame.entry hwf hmS hP slots_le slots_cs,
      NativeRustcVm.SameOutside.mono hs fun _ hq ↦ .inl (g.ctx.inRange_frame hq)⟩,
      wordAt_written hmS (r := 0) (o := 8) rfl (by omega) hW8 rfl,
      x, g.claim_keep hs (fun _ hq ↦ g.not_cp_stack (g.ctx.inRange_frame hq)) hpre.2.1,
      rounds_zero (g.t_keep hs (hmS.kept hwf) (fun _ hq ↦ .inl (g.ctx.inRange_frame hq)) g.ok.2.2.1)⟩
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) exit_b0 hwf nofun hm
    fun st0 hm0 hpc0 ↦ ?_
  obtain ⟨hP0, hall0, hW0, hrbp0⟩ := ok_b0
  obtain ⟨hfr0, hout0, hr0⟩ := hpro hm0 hP0 hall0 hW0
  have hc0 : c0.eval env = decide (nP m0 = 0) := by
    simp only [c0, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
    rfl
  simp only [PcOk, hc0] at hpc0
  by_cases h0 : nP m0 = 0
  · simp only [h0, decide_true, ite_true] at hpc0
    refine .done _ (.inl ⟨hpc0.trans (hp.label label_5_at), hfr0, hout0,
      hm0.regs .rbp _ hrbp0, ?_⟩)
    rwa [h0]
  · simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hpc0
    refine exec_at (infix_of b1_in_code (by simp [b1]) hp) exit_b1 hwf nofun
      (hpc0.trans (by rw [Nat.add_assoc]; exact congrArg (fun j ↦ Host.addrOf (k + j)) b0_next))
      hm0 fun st1 hm1 hpc1 ↦ ?_
    obtain ⟨hP1, hall1, hW1, hclaim, hstop, hsl, hrbx1, hrbp1, hr121, hr131, hr151⟩ := ok_b1
    obtain ⟨hfr1, hout1, hrounds⟩ := hpro hm1 hP1 hall1 hW1
    simp only [PcOk] at hpc1
    have hnext : Host.addrOf (k + (b1Offset + b1.length)) = Host.addrOf (k + b2Offset) :=
      congrArg (fun j ↦ Host.addrOf (k + j)) b1_next
    refine .done _ (.inr ⟨hpc1.trans (by rw [Nat.add_assoc]; exact hnext), hfr1, Nat.pos_of_ne_zero h0,
      ⟨hout1, wordAt_written hm1 (r := 0) (o := 16) rfl (by omega) hclaim rfl,
        wordAt_written hm1 (r := 0) (o := 24) rfl (by omega) hstop eval_endBytes,
        wordAt_written hm1 (r := 0) (o := 32) rfl (by omega) hsl rfl⟩,
      ⟨(hm1.regs .rbx _ hrbx1).trans (eval_ptr0 72), hm1.regs .rbp _ hrbp1,
        hm1.regs .r12 _ hr121, hm1.regs .r13 _ hr131, hm1.regs .r15 _ hr151⟩, hrounds⟩)

end

end NativeRustcVmX64.Sumcheck.Plain
