module

public import NativeRustcVmX64.Bus.VerifyBusBalance.ClaimsC
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalar.Names

/-! Read the two cubic counters, clear the external claims and push the first claim. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt)

set_option linter.concreteInstances false

public section

abbrev ReadOneSpec [Host] (a : NativeRustcVm.Region) :=
  ∀ s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateReadScalar.entryLabel) (ReadScalarPre a s) (ReadScalarPost a s)

structure BeforeCounters (m0 : MachineData) (L : LayoutW) (w pt tv mem : Array EW) (beta : EW)
    (d : Mem 64) : Prop extends ClaimCore m0 L w pt tv beta d where
  wordCl : WordAt d (loc m0 88) (UInt64.ofBitVec (reg m0 .rcx))
  w104 : WordAt d (loc m0 104) (min L.logBytecode pt.size).toUInt64
  memory : EWsAt d (loc m0 2000) mem.toList
  msz : mem.size = 3

abbrev counterIv : List (Nat × Nat) := coreIv ++ [(88, 96), (104, 112), (2000, 2072)]

theorem BeforeCounters.keep {m0 L w pt tv mem beta d d'} (h : BeforeCounters m0 L w pt tv mem beta d)
    (hs : KeepIv counterIv m0 d d') : BeforeCounters m0 L w pt tv mem beta d' :=
  ⟨h.toClaimCore.keep (fun j ⟨p, hp, hl, hh⟩ ↦ hs j ⟨p, List.mem_append_left _ hp, hl, hh⟩),
    NativeRustcVm.Layout.WordAt.of_same h.wordCl (hs.sameIn (lo := 88) (hi := 96) (by simp) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Layout.WordAt.of_same h.w104 (hs.sameIn (lo := 104) (hi := 112) (by simp) (by decide) (by decide)) le_rfl,
    NativeRustcVm.Tables.EWsAt.of_same h.memory
      (hs.sameIn (lo := 2000) (hi := 2072) (n := 72) (by simp) (by decide) (by decide))
      (by rw [Array.length_toList, h.msz]), h.msz⟩

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

theorem scalarGot (h : VerifyBusBalancePre a s0 L m0) {N o n : Nat} {t : MachineData}
    (hf : St m0 80 t) (hn : 7168 - 80 + N ≤ NN) (ho : o + n ≤ 7168) :
    GotAt t N [(reg m0 .rdi, tstateBytes), (a.addr, a.size), (loc m0 o, n), (rcAddr, 192)] ["memcpy"] := by
  refine cal_got h hf (by decide) hn (by decide) fun l hl b hb ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
  · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)
  · exact got_apart_frame (pre_got h) (pre_stack h) hl N_ge (ob := o) (len := n) ho
  · exact ((pre_got h).1 l hl).2.2.2 _ (by simp)

private theorem keepOne (h : VerifyBusBalancePre a s0 L m0) {ivs : List (Nat × Nat)} {x u : MachineData}
    (hf : St m0 80 x)
    (hs : NativeRustcVm.SameOutside x.dmem u.dmem
      (fun q ↦ InRange (stackBelow x readScalarStack) readScalarStack q ∨ LocalT m0 272 32 q))
    (hle : ivs.all (fun p ↦ decide (p.2 ≤ 7168)) = true)
    (hge : ivs.all (fun p ↦ decide (80 ≤ p.1)) = true)
    (hdis : ivs.all (fun p ↦ decide (p.2 ≤ 272) || decide (272 + 32 ≤ p.1)) = true) :
    KeepIv ivs m0 x.dmem u.dmem :=
  keepLocalT h hf.frame.sp (by decide) le_rs hs (by decide) hle hge hdis

private theorem readOne (h : VerifyBusBalancePre a s0 L m0) (hspec : ReadOneSpec a)
    {s : TState} {t : MachineState} {next : Int64} (hf : St m0 80 t.data)
    (hpc : t.pc = Kraken.Labels.label! NativeRustcVmX64.Vm.TStateReadScalar.entryLabel ∧ retOf t.data = next)
    (ht : TStateAt t.data.dmem (reg m0 .rdi) a s) (edi : reg t.data .rdi = loc m0 272)
    (esi : reg t.data .rsi = reg m0 .rdi) {R : MachineState → Prop}
    (cont : ∀ u, St m0 88 u → OptEWAt u.dmem (loc m0 272) ((readScalar.run s).map (·.1)) →
      NextAt u.dmem (reg m0 .rdi) a (readScalar.run s) →
      NativeRustcVm.SameOutside t.data.dmem u.dmem
        (fun q ↦ InRange (stackBelow t.data readScalarStack) readScalarStack q ∨ LocalT m0 272 32 q) →
      (∀ r, calleeSaved r = true → reg u r = reg t.data r) →
      Eventually (step1 Host.exe) R ⟨u, next⟩) : Eventually (step1 Host.exe) R t := by
  have hle : 7168 - 80 + readScalarStack ≤ NN := le_rs
  refine callF h (c := 80) (Nc := readScalarStack) (lo := 272) (len := 32) (by decide) hle (by decide)
    (X := LocalT m0 272 32) (fun _ hx ↦ hx.elim .inr (fun ht ↦ .inl (.inl ht)))
    (hspec s) hf hpc ?_ ?_ fun u hu hq he hk ↦ ?_
  · unfold ReadScalarPre
    rw [edi, esi]
    exact ⟨cal_stack h hf (by decide) hle, cal_rc h hf (by decide) hle, ht,
      cal_tok h hf (by decide) hle, cal_local h hf (by decide) hle (by decide) (by decide), scalarGot h hf hle (by decide)⟩
  · intro u hq
    refine ⟨NativeRustcVm.SameOutside.mono hq.2.2.1 fun _ hx ↦ ?_, hq.2.2.2⟩
    rw [edi, esi] at hx
    exact hx.elim (fun h ↦ .inr (.inl h)) (fun h ↦ h.elim (fun h ↦ .inr (.inr h)) .inl)
  · exact cont u hu (by simpa only [ReadScalarPost, edi] using hq.1)
      (by simpa only [ReadScalarPost, esi] using hq.2.1) he hk

private theorem tagNone {d : MachineData} (h : WordAt d.dmem (loc m0 272) 0) :
    (tag8 272).eval (frameEnv m0 d 7168 [] (fun _ ↦ 0) 0) = true := by
  have hw := load1_of_tag (env := frameEnv m0 d 7168 [] (fun _ ↦ 0) 0) (r := 0) (w := 0) (.inl rfl) h
  change CmpOp.apply .eq .W8 ((frameEnv m0 d 7168 [] (fun _ ↦ 0) 0).load 0 272 1) 0#64 = true
  rw [hw]
  rfl

private theorem scalarTest (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    {b : List Directive} {i j : Nat} {S : SState} (hi : b.IsInfixAt code i) (hne : b ≠ []) (hn : i + b.length = j)
    (hr : exec b (fS 88) = some (S, .cond (tag8 272) lF)) (hok : TestOk S)
    {d : MachineData} (hf : St m0 88 d) {s : TState}
    (hout : OptEWAt d.dmem (loc m0 272) ((readScalar.run s).map (·.1)))
    (ht : NextAt d.dmem (reg m0 .rdi) a (readScalar.run s))
    (hfail : readScalar.run s = none → (verifyBusBalance L).run s0 = none)
    (next : ∀ x s' u, readScalar.run s = some (x, s') → St m0 88 u → u.dmem = d.dmem →
      (∀ r ∈ nsp, reg u r = reg d r) → EWAt u.dmem (loc m0 280) x →
      TStateAt u.dmem (reg m0 .rdi) a s' → Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨u, Host.addrOf (k + j)⟩) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + i)⟩ := by
  cases he : readScalar.run s with
  | none =>
    have hz : WordAt d.dmem (loc m0 272) 0 := by rw [he] at hout; exact hout
    exact phaseTest hp h hi hne hn hr hok hf (fun _ ↦ hfail he) fun _ _ _ _ hn ↦ by rw [tagNone hz] at hn; cases hn
  | some out =>
    obtain ⟨x, s'⟩ := out
    rw [he] at hout ht
    have htag : WordAt d.dmem (loc m0 272) 1 := hout.1
    have hx : EWAt d.dmem (loc m0 280) x := by simpa only [off_off] using hout.2
    exact phaseTest hp h hi hne hn hr hok hf
      (fun hs ↦ by rw [tag8_false htag] at hs; cases hs)
      fun u hu hd hk _ ↦ next x s' u he hu hd hk (hd ▸ hx) (hd ▸ ht x s' rfl)

private theorem firstClaim (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hclaim : PushClaimSpec) (hbs : ByteShareSpec a) (hext : ByteExtend) (next : FpCont a s0 L m0 k)
    {d : MachineData} {w pt tv mem : Array EW} {beta mf bf : EW} {s : TState}
    (fr : St m0 88 d) (A : BeforeCounters m0 L w pt tv mem beta d.dmem) (regs : ClaimRegs m0 L pt d)
    (hts : TStateAt d.dmem (reg m0 .rdi) a s) (hmf : EWAt d.dmem (loc m0 224) mf)
    (hbf : EWAt d.dmem (loc m0 280) bf) (hr : ShareRun s0 L w pt tv mem beta mf bf s) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b24Offset)⟩ := by
  have hS := pre_stack h
  have hC := pre_cl h
  let E := frameEnv m0 d 7168 [(reg m0 .rcx, 8)] (fun _ ↦ 0) (Host.addrOf (k + b24Offset + b24.length)).toBitVec
  have clSize : 8 ≤ claimsBytes := by decide
  have hc8 : NativeRustcVm.NoWrap (reg m0 .rcx) 8 := by
    exact Nat.le_trans (Nat.add_le_add_left clSize _) hC.2.1
  have hwf : E.WF := Bus.wf1 hS N_ge fr.frame.kept ⟨fun i hi ↦ hC.1 i (Nat.lt_of_lt_of_le hi clSize), hc8⟩
    (NativeRustcVm.Apart.mono hC.2.2.2.2.1 le_rfl (Nat.add_le_add_left clSize _) le_rfl le_rfl)
  have he : Match E clearClaimS d := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨fr.frame.rsp_eval, trivial⟩ trivial trivial ⟨by
      show E.load 0 88 8 = reg m0 .rcx + BitVec.ofInt 64 0
      rw [load_loc A.wordCl, UInt64.toBitVec_ofBitVec, ofInt_zero64, BitVec.add_zero], trivial⟩
  refine exec_then (infix_of b24_in_code (by simp [b24]) hp) run_b24 hwf (fun _ _ ↦ rfl) he fun t ht hpc ↦ ?_
  have hw : W01 80 272 0 8 (after b24 clearClaimS) := by decide
  have hm : Mid 80 (after b24 clearClaimS) := by decide
  have hwout : ∀ q, InRange (reg m0 .rcx) 8 q → outs m0 q := fun _ hq ↦ .inr (.inr (inRange_mono hq (by decide)))
  have hf := fr.blk hS hwf ht (after_eq run_b24 ▸ hm)
    (fun q hq ↦ wr1 hS (after_eq run_b24 ▸ hw) (by decide) (by decide) hc8 hwout hq)
  have hs : NativeRustcVm.SameOutside d.dmem t.data.dmem
      (fun q ↦ InRange (fb m0) 7168 q ∨ InRange (reg m0 .rcx) 8 q) := by
    intro q hq
    refine ht.get?_mem0 hwf fun hw' ↦ hq (written_fb1 hS N_ge ?_ hc8 hw')
    intro w hW
    rcases hw w ((after_eq run_b24).symm ▸ hW) with hl | hr
    · exact .inl ⟨hl.1, by omega⟩
    · exact .inr ⟨hr.1, hr.2.2⟩
  have hts' := ts_keep h (ht.kept hwf) hs
    (fun _ hq ↦ hq.elim (fun hq ↦ .inl (frame_stack hS hq)) (fun hq ↦ .inr (.inr (inRange_mono hq (by decide))))) hts
  have kv : KeepIv (counterIv ++ [(224, 248)]) m0 d.dmem t.data.dmem :=
    keepIv_block' hwf ht (writesIn_of_mid (after_eq run_b24 ▸ hm)) (by decide) (by decide)
  have At := A.keep (fun j ⟨p, hp, hl, hh⟩ ↦ kv j ⟨p, List.mem_append_left _ hp, hl, hh⟩)
  have hmf' := NativeRustcVm.Layout.EWAt.of_same hmf
    (kv.sameIn (lo := 224) (hi := 248) (by simp) (by decide) (by decide)) le_rfl
  have hbf' := clCopyEW ht (src := 280) (dst := 248) (by decide) hbf (by decide) (by decide) (by decide)
  have mc : ClaimMem m0 L w pt tv mem beta mf bf t.data.dmem :=
    ⟨At.toClaimCore, At.wordCl, At.w104, At.memory, At.msz, hmf', hbf'⟩
  have hc0 : WordAt t.data.dmem (reg m0 .rcx) 0 := by
    have hw := wordAt_write ht (r := 1) (o := 0) (v := .lit 0) rfl (by decide) (by decide)
    change WordAt t.data.dmem (off (reg m0 .rcx) 0) 0 at hw
    simpa only [off_zero] using hw
  have cl0 : ClaimsWAt t.data.dmem (reg m0 .rcx) #[] := ⟨by decide, hc0, fun _ hi ↦ by cases hi⟩
  have e1 : reg t.data .rdi = reg m0 .rcx := by
    refine (ht.regs _ (.load 0 88 8) rfl).trans ?_
    rw [NativeRustcVmX64.Arrays.eval_load, load_loc A.wordCl, UInt64.toBitVec_ofBitVec]
  have e2 : (reg t.data .rsi).toNat = 0 := by rw [show reg t.data .rsi = _ from ht.regs _ (.lit 0) rfl]; rfl
  have hval := claimMemValue At.memory At.msz (i := 0) (by decide)
  refine claimCall h hclaim hf hpc hts' cl0 (by decide) At.ptAt At.psz (pre_lay h).log_memory_le
    (by decide) (by decide) hval e1 e2 ((ht.regs _ (.reg .rbx) rfl).trans regs.rbx)
    ((ht.regs _ (.reg .r15) rfl).trans regs.r15) ((ht.regs _ _ rfl).trans (eval_ptr0 2000))
    fun u hu hAl hCl hTs hRegs hKeep ↦ ?_
  have hK : Keeps cs (after b24 clearClaimS) := by decide
  rw [Nat.add_assoc, b24_next]
  exact claims_rest hp h hclaim hbs hext next ⟨hu, mc.keep hKeep,
    regs.keep (fun r hr ↦ (hRegs r (claimRegs_saved r hr).1).trans ((after_eq run_b24 ▸ hK).reg ht (claimRegs_saved r hr).2.1)),
    hTs, hCl⟩ hAl hr

abbrev CounterRun (s0 : TState) (L : LayoutW) (w pt tv mem : Array EW) (beta : EW) (s : TState) : Prop :=
  (verifyBusBalance L).run s0 = (readScalar.run s).bind fun x ↦ (readScalar.run x.2).bind fun y ↦
    ((bytecodeShare w (pt.extract 0 L.logBytecode)).run y.2).bind fun z ↦
      some (resultOf L w beta pt tv mem x.1 y.1 z.1.1 z.1.2.1 z.1.2.2, z.2)

theorem counters_spec (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0)
    (hspec : ReadOneSpec a) (hclaim : PushClaimSpec) (hbs : ByteShareSpec a) (hext : ByteExtend)
    (next : FpCont a s0 L m0 k) {d : MachineData} {w pt tv mem : Array EW} {beta : EW} {s : TState}
    (fr : St m0 88 d) (A : BeforeCounters m0 L w pt tv mem beta d.dmem) (regs : ClaimRegs m0 L pt d)
    (hts : TStateAt d.dmem (reg m0 .rdi) a s) (hr : CounterRun s0 L w pt tv mem beta s) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b20Offset)⟩ := by
  have hS := pre_stack h
  have hw : W0 80 88 (after b20 (fS 88)) := by decide
  have hm : Mid 80 (after b20 (fS 88)) := by decide
  refine claimBlock h (infix_of b20_in_code (by simp [b20]) hp) run_b20 (after_eq run_b20 ▸ hm)
    (after_eq run_b20 ▸ hw) (by decide) fr fun t hf ht hs hpc ↦ ?_
  have wf := wf0 h fr.frame.kept (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b20Offset + b20.length)).toBitVec)
  have k₁ : KeepIv counterIv m0 d.dmem t.data.dmem :=
    keepIv_block wf ht (writesIn_of_mid (after_eq run_b20 ▸ hm)) (W0.reg0 (after_eq run_b20 ▸ hw)) (by decide) (by decide)
  have ht' := ts_keep h (ht.kept wf) hs (fun _ hx ↦ .inl (frame_stack hS hx)) hts
  refine readOne h hspec hf hpc ht' ((ht.regs _ _ rfl).trans (eval_ptr0 272))
    ((ht.regs _ (.reg .r13) rfl).trans regs.r13) fun u hu hOut hTs hSame hRegs ↦ ?_
  have k₂ : KeepIv counterIv m0 t.data.dmem u.dmem := keepOne h hf hSame (by decide) (by decide) (by decide)
  have hk : Keeps cs (after b20 (fS 88)) := by decide
  have regs₂ := regs.keep (fun r hr ↦ (hRegs r (claimRegs_saved r hr).1).trans
    ((after_eq run_b20 ▸ hk).reg ht (claimRegs_saved r hr).2.1))
  rw [Nat.add_assoc, b20_next]
  refine scalarTest hp h b21_in_code (by simp [b21]) b21_next run_b21 (by decide) hu hOut hTs
    (fun he ↦ by rw [hr, he]; rfl) fun mf s1 z hRead fz hd zRegs zmf zts ↦ ?_
  have Az := (A.keep (k₁.trans k₂))
  have Az' : BeforeCounters m0 L w pt tv mem beta z.dmem := hd ▸ Az
  have rz := regs₂.keep (fun r hr ↦ zRegs r (claimRegs_saved r hr).2.2)
  have hw₃ : W0 80 248 (after b22 (fS 88)) := by decide
  have hm₃ : Mid 80 (after b22 (fS 88)) := by decide
  refine claimBlock h (infix_of b22_in_code (by simp [b22]) hp) run_b22 (after_eq run_b22 ▸ hm₃)
    (after_eq run_b22 ▸ hw₃) (by decide) fz fun t₃ ft₃ mt₃ hs₃ hpc₃ ↦ ?_
  have wf₃ := wf0 h fz.frame.kept (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b22Offset + b22.length)).toBitVec)
  have k₃ : KeepIv counterIv m0 z.dmem t₃.data.dmem := keepIv_block' wf₃ mt₃
    (writesIn_of_mid (after_eq run_b22 ▸ hm₃)) (by decide) (by decide)
  have m₃ := clCopyEW mt₃ (src := 280) (dst := 224) (by decide) zmf (by decide) (by decide) (by decide)
  have ht₃ := ts_keep h (mt₃.kept wf₃) hs₃ (fun _ hx ↦ .inl (frame_stack hS hx)) zts
  refine readOne h hspec ft₃ hpc₃ ht₃ ((mt₃.regs _ _ rfl).trans (eval_ptr0 272))
    ((mt₃.regs _ (.reg .r13) rfl).trans rz.r13) fun u₃ hu₃ hOut₃ hTs₃ hs₄ hRegs₃ ↦ ?_
  have k₄ : KeepIv (counterIv ++ [(224, 248)]) m0 t₃.data.dmem u₃.dmem :=
    keepOne h ft₃ hs₄ (by decide) (by decide) (by decide)
  have C₄ := (Az'.keep k₃).keep (fun j ⟨p, hm, hl, hh⟩ ↦ k₄ j ⟨p, List.mem_append_left _ hm, hl, hh⟩)
  have m₄ := NativeRustcVm.Layout.EWAt.of_same m₃
    (k₄.sameIn (lo := 224) (hi := 248) (by simp) (by decide) (by decide)) le_rfl
  have hk₃ : Keeps cs (after b22 (fS 88)) := by decide
  have ru := rz.keep (fun r hr ↦ (hRegs₃ r (claimRegs_saved r hr).1).trans
    ((after_eq run_b22 ▸ hk₃).reg mt₃ (claimRegs_saved r hr).2.1))
  rw [Nat.add_assoc, b22_next]
  refine scalarTest hp h b23_in_code (by simp [b23]) b23_next run_b23 (by decide) hu₃ hOut₃ hTs₃
    (fun he ↦ by
      rw [hr, hRead]
      simp only [Option.bind_some, he, Option.bind_none]) fun bf s2 d₄ hb fd₄ hd₄ r₄ bf₄ ts₄ ↦ ?_
  have hrun : ShareRun s0 L w pt tv mem beta mf bf s2 := by
    rw [ShareRun, hr, hRead]
    simp only [Option.bind_some, hb]
  exact firstClaim hp h hclaim hbs hext next fd₄ (hd₄ ▸ C₄)
    (ru.keep (fun r hr ↦ r₄ r (claimRegs_saved r hr).2.2)) ts₄ (hd₄ ▸ m₄) bf₄ hrun

end
end NativeRustcVmX64.Bus.VerifyBusBalance
