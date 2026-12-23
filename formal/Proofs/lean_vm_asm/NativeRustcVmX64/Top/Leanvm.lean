module

public import NativeRustcVmX64.Top.Leanvm.Call

/-!
# `leanvm_verify` on x86-64

**`leanvmVerify_spec`**: rustc's `leanvm_verify`, placed anywhere in the program, meets its
contract (`LeanvmVerifyPre`, `LeanvmVerifyPost`) given `verify`'s. Before its prologue it reads the
context (region 1) and returns `0` (`exit8`, `exit7`) when the proof's length or the program's
count reaches `2^32` (`b0`), the working area is short (`b1`), or the working area or the program
is zero or misaligned (`b2`, `b3`); after it (`b4`), when the proof is not empty but its address is
zero (`b5`, `b6`), or the program is shorter than its header (`b10`, `b11`); else it copies the
public input to its frame and returns `verify`'s verdict (`b12`, `b13`).
-/

namespace NativeRustcVmX64.Top.Leanvm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.LeanvmVerify NativeRustcVmX64.Transcript
open NativeRustcVmX64.Top NativeVm NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVm.Top (workAreaBytes entryRegions ApartFrom Checks)
open NativeVm.Transcript (wd)
open NativeVm.Entry (CountsOk AreasOk)
open NativeRustcVmX64.Layout.BuildFrame (Keeps keeps_reg)

public section

theorem ofBV_ne_zero {x : UInt64} : x.toBitVec ≠ 0 ↔ x ≠ 0 := by
  constructor
  · intro h h'; exact h (by rw [h']; rfl)
  · intro h h'; exact h (UInt64.toBitVec_inj.mp (by rw [h']; rfl))

variable [Host] {k : Nat}

/-- **The verifier**: from the header's test on. -/
theorem tail (hp : Placed code k)
    (hver : ∀ a bytes, Spec (Labels.label NativeRustcVmX64.Vm.Verify.entryLabel) (VerifyPre a bytes)
      (VerifyPost bytes))
    {a : NativeVm.Entry.Areas} {bytes : List UInt8} {words : List UInt64} {pub : Vector UInt64 4}
    {m0 : MachineData} (hpre : LeanvmVerifyPre a bytes words pub m0)
    (hchk : Checks a bytes.length words.length) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b10Offset)) (hT : T10 a bytes words pub m0 st.data) :
    Eventually (step1 Host.exe)
      (Fin a m0 (if Model.verify words pub bytes then 1 else 0)) st := by
  have hst := hpre.1
  have hin := hpre.2.2.1
  have hc := hin.checked hchk.1 hchk.2
  have hS := leanvmVerifyStack_eq
  have hn64 := hin.n64
  have hfnw := frame_noWrap (F := 48) hst (by rw [hS]; omega)
  have hFm : ∀ d : MachineData, Kept m0.dmem d.dmem →
      NativeRustcVm.Mapped d.dmem (fb m0) (48 + 8) :=
    fun d hk ↦ Mapped.keeps (frame_mapped hst (by rw [hS]; omega)) hk
  obtain ⟨hf, hsame, eRax, eRsi, eR8, eR9, eRdx, eR10, eR11, eRbx, eRcx, eRcxP⟩ := hT
  -- `b10`: the header.
  have hwf := frame_wf (m0 := m0) (d := st.data) (F := 48) (rest := []) (vars := fun _ ↦ 0)
    (ret := 0) ⟨hFm _ hf.kept, hfnw⟩ (by simp) (List.pairwise_singleton _ _)
  refine exec_at (b10_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b10 hwf nofun hpc
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid1, hmem1, hk1⟩ := ok_b10
  have hf1 : Frame m0 48 slots 8 st1.data := Frame.of_block hf hwf hm1 hmid1 slots_le
  have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf hmem1
  have k1 : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .rbx],
      reg st1.data r = reg st.data r := fun r hr ↦ keeps_reg hm1 hk1 hr
  simp only [PcOk] at hpc1
  rw [cond_b10 _ (x := words.length.toUInt64.toBitVec) eRsi, toNat_len hn64] at hpc1
  by_cases h5 : words.length < 5
  · simp only [h5, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [verify_short h5]
    exact exitBody (b11_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b11 ok_b11 hst
      (hpc1.trans (by rw [Nat.add_assoc, b10_next])) hf1 (hd1 ▸ hsame) a
  simp only [h5, decide_false, Bool.not_false, ↓reduceIte] at hpc1
  rw [hp.label label_12_at] at hpc1
  have hn5 : 5 ≤ words.length := by omega
  -- `b12`: the public input to the frame, `call verify`.
  have hwf1 := frame_wf (m0 := m0) (d := st1.data) (F := 48) (rest := []) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + b12Offset + b12.length)).toBitVec) ⟨hFm _ hf1.kept, hfnw⟩ (by simp)
    (List.pairwise_singleton _ _)
  refine exec_at (b12_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b12 hwf1 (fun _ _ ↦ rfl)
    (hpc1.trans rfl)
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf1.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hmid2, hw2, w8, w16, w24, w32, hrdx2, hrdi2, hk2⟩ := ok_b12
  have hf2 : Frame m0 48 slots 0 st2.data := Frame.of_block hf1 hwf1 hm2 hmid2 slots_le
  have hs2 : NativeRustcVm.SameOutside st1.data.dmem st2.data.dmem (NativeRustcVm.InRange (fb m0) 40) :=
    sameOutside_low hwf1 hm2 (r := 0) rfl (by native_decide) hw2
  have hsame2 : NativeRustcVm.SameOutside m0.dmem st2.data.dmem (NativeRustcVm.InRange (fb m0) 48) :=
    fun q hq ↦ by
      rw [hs2 q fun h ↦ hq (by unfold NativeRustcVm.InRange at h ⊢; omega), hd1]
      exact hsame q hq
  have k2 : ∀ r ∈ [Reg64.rcx, .rsi, .r8, .r9], reg st2.data r = reg st1.data r :=
    fun r hr ↦ keeps_reg hm2 hk2 hr
  have wr : ∀ (o : Nat) (rg : Reg64) (v : UInt64), o + 8 ≤ 56 →
      (∀ j < 8, findWrite 0 (o + j) (after b12 bodyS).mem = some (.reg rg, j)) →
      reg st1.data rg = v.toBitVec →
      NativeRustcVm.WordAt st2.data.dmem (off (fb m0) o) v := fun o rg v ho hw hr ↦ by
    have := wordAt_write (r := 0) (b := fb m0) (sz := 56) hm2 rfl ho hw
    rwa [show (Sym.reg rg).eval (frameEnv m0 st1.data 48 [] (fun _ ↦ 0)
        (Host.addrOf (k + b12Offset + b12.length)).toBitVec) = reg st1.data rg from rfl, hr,
      UInt64.ofBitVec_toBitVec] at this
  have hpubw : NativeRustcVm.WordsAt st2.data.dmem (off (fb m0) 8) pub.toList := by
    refine NativeRustcVm.wordsAt_iff.mpr fun i hi ↦ ?_
    have hi4 : i < 4 := by simpa using hi
    rw [show off (fb m0) 8 + BitVec.ofNat 64 (8 * i) = off (fb m0) (8 + 8 * i) from off_off ..]
    interval_cases i
    · exact wr 8 .rdx _ (by native_decide) w8 ((k1 .rdx (by simp)).trans eRdx)
    · exact wr 16 .r10 _ (by native_decide) w16 ((k1 .r10 (by simp)).trans eR10)
    · exact wr 24 .r11 _ (by native_decide) w24 ((k1 .r11 (by simp)).trans eR11)
    · exact wr 32 .rbx _ (by native_decide) w32 ((k1 .rbx (by simp)).trans eRbx)
  have hT12 : T12 a bytes words pub m0 st2.data :=
    ⟨hf2, hsame2, (hm2.regs .rdi _ hrdi2).trans ((k1 .rax (by simp)).trans eRax),
      (k2 .rsi (by simp)).trans ((k1 .rsi (by simp)).trans eRsi),
      (hm2.regs .rdx _ hrdx2).trans (eval_ptr0 8),
      by rw [k2 .rcx (by simp), k1 .rcx (by simp)]; exact eRcx,
      fun hL ↦ by rw [k2 .rcx (by simp), k1 .rcx (by simp)]; exact eRcxP hL,
      (k2 .r8 (by simp)).trans ((k1 .r8 (by simp)).trans eR8),
      (k2 .r9 (by simp)).trans ((k1 .r9 (by simp)).trans eR9), hpubw⟩
  have hpre2 := pre_verify hpre hchk hn5 hT12
  refine call_then hpc2 (hver _ bytes) hpre2 fun st3 hpc3 hrsp3 hpost3 ↦ ?_
  obtain ⟨hok3, hs3, hsv3⟩ := hpost3
  have hprog : progOf st2.data (reg st2.data .rdi) (reg st2.data .rsi) = ⟨words.toArray⟩ := by
    rw [hT12.rdi, hT12.rsi]
    unfold progOf
    rw [toNat_len hn64]
    congr 1
    have hw : NativeRustcVm.WordsAt st2.data.dmem a.program.toBitVec words := by
      refine (NativeRustcVm.wordsAt_of_wordView hc.programWords).of_sameOutside hsame2
        fun i hi hq ↦ ?_
      have g := geo_of hpre hchk (by omega)
      have := g.pS
      have := g.F
      have := g.pN
      have := g.e8
      rw [NativeRustcVm.length_wordsBytes] at hi
      rw [inR (by unfold NativeRustcVm.NoWrap; omega), NativeRustcVm.toNat_add_ofNat (by
        simp only [UInt64.toNat_toBitVec]; omega)] at hq
      simp only [UInt64.toNat_toBitVec] at hq
      omega
    have := NativeRustcVm.wordsOf_of_wordsAt hw
    rw [this]
  have hok := hok3 pub (by rw [hT12.rdx]; exact hpubw)
  rw [hprog, ← verify_long hn5] at hok
  have hR3 : ∀ q, NativeRustcVm.InAny [⟨reg st2.data .r9, workAreaBytes⟩,
      frameR st2.data verifyStack] q →
      NativeRustcVm.InAny [⟨a.work.toBitVec, workAreaBytes⟩, frameR m0 leanvmVerifyStack] q ∧
        ¬ NativeRustcVm.InRange (fb m0) 56 q := by
    have g := geo_of hpre hchk (by omega)
    have := g.R
    have := g.F
    have := g.e8
    have := g.wS
    have := g.wN
    have hsp : rspOf st2.data = fb m0 := by rw [hf2.sp, off_zero]
    have hsb : (stackBelow st2.data verifyStack).toNat = lsb m0 := by
      rw [show verifyStack = 18720 from rfl, stackBelow_callee hsp (by omega), lsb_eq]
    intro q h
    rcases inAny2 h with h | h
    · rw [hT12.r9] at h
      refine ⟨⟨_, List.mem_cons_self, h⟩, fun h' ↦ ?_⟩
      change NativeRustcVm.InRange a.work.toBitVec workAreaBytes q at h
      rw [workAreaBytes_eq, inR (by unfold NativeRustcVm.NoWrap; simp; omega)] at h
      rw [inR (by unfold NativeRustcVm.NoWrap; omega)] at h'
      simp only [UInt64.toNat_toBitVec] at h
      omega
    · change NativeRustcVm.InRange (stackBelow st2.data verifyStack) verifyStack q at h
      rw [show verifyStack = 18720 from rfl] at h hsb
      rw [inR (by unfold NativeRustcVm.NoWrap; rw [hsb]; omega), hsb] at h
      refine ⟨⟨frameR m0 leanvmVerifyStack, by simp, ?_⟩, fun h' ↦ ?_⟩
      · change NativeRustcVm.InRange (stackBelow m0 leanvmVerifyStack) leanvmVerifyStack q
        rw [hS, inR (by unfold NativeRustcVm.NoWrap; rw [lsb_eq]; omega), lsb_eq]
        omega
      · rw [inR (by unfold NativeRustcVm.NoWrap; omega)] at h'
        omega
  have hf3 : Frame m0 48 slots 8 st3.data :=
    Frame.call hf2 hsv3 hrsp3 hs3 (fun q h ↦ by
      have := (hR3 q h).2; rwa [show (48 : Nat) + 8 = 56 from rfl]) hfnw slots_le
  -- `b13`: the verdict, the epilogue.
  have hwf3 := frame_wf (m0 := m0) (d := st3.data) (F := 48) (rest := []) (vars := fun _ ↦ 0)
    (ret := 0) ⟨hFm _ hf3.kept, hfnw⟩ (by simp) (List.pairwise_singleton _ _)
  refine exec_at (b13_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b13 hwf3 nofun
    (hpc3.trans (by rw [Nat.add_assoc, b12_next]))
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf3.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨hepi, hmem4, hrax4⟩ := ok_b13
  obtain ⟨hsv4, hrsp4⟩ := Frame.epilogue hf3 hwf3 hm4 hepi
  simp only [PcOk] at hpc4
  refine .done _ ⟨by rw [hpc4]; exact hf3.load_ret hst (by rw [hS]; omega), hrsp4, ?_, ?_, hsv4⟩
  · rw [show reg st4.data .rax = _ from hm4.regs .rax _ hrax4]
    exact zext_okAl hok
  · show NativeRustcVm.SameOutside m0.dmem st4.data.dmem _
    rw [hm4.dmem_eq hwf3 hmem4]
    show NativeRustcVm.SameOutside m0.dmem st3.data.dmem _
    intro q hq
    rw [show st3.data.dmem.get? q = st2.data.dmem.get? q from hs3 q fun h ↦ hq (hR3 q h).1]
    exact hsame2 q fun h ↦ hq (inFrame hst h)

/-- **`leanvm_verify` meets its contract.** -/
theorem leanvmVerify_spec (hp : Placed code k)
    (hver : ∀ a bytes, Spec (Labels.label NativeRustcVmX64.Vm.Verify.entryLabel) (VerifyPre a bytes)
      (VerifyPost bytes))
    (a : NativeVm.Entry.Areas) (bytes : List UInt8) (words : List UInt64) (pub : Vector UInt64 4) :
    Spec (Labels.label NativeRustcVmX64.Vm.LeanvmVerify.entryLabel) (LeanvmVerifyPre a bytes words pub)
      (LeanvmVerifyPost a bytes words pub) := by
  intro m0 hpre
  unfold NativeRustcVmX64.Vm.LeanvmVerify.entryLabel
  rw [hp.label entry_at]
  suffices h : Eventually (step1 Host.exe) (Fin a m0 (if Checks a bytes.length words.length then
      (if Model.verify words pub bytes then 1 else 0) else 0))
      ⟨m0, Host.addrOf (k + entryOffset)⟩ from
    Eventually.mono h fun st ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩
  have hst := hpre.1
  have hin := hpre.2.2.1
  have hapS := hpre.2.2.2.1
  have hS := leanvmVerifyStack_eq
  have hs : 18768 ≤ (rspOf m0).toNat := by have := hst.1; omega
  have h8 := hst.2.1
  have hR : (rspOf m0).toNat = lsb m0 + 18768 := by rw [lsb, stackBelow_toNat hs]; omega
  have hF : (fb m0).toNat = lsb m0 + 18720 := by rw [stackBelow_toNat (by omega)]; omega
  have hfnw := frame_noWrap (F := 48) hst (by rw [hS]; omega)
  have hFm : ∀ d : MachineData, Kept m0.dmem d.dmem →
      NativeRustcVm.Mapped d.dmem (fb m0) (48 + 8) :=
    fun d hk ↦ Mapped.keeps (frame_mapped hst (by rw [hS]; omega)) hk
  have hL64 := hin.L64
  have hn64 := hin.n64
  -- the context, apart from the frame
  have hcN : (reg m0 .rdi).toNat + 80 ≤ 2 ^ 64 := hin.fitCtx
  have hcS : (reg m0 .rdi).toNat + 80 ≤ lsb m0 ∨ lsb m0 + 18776 ≤ (reg m0 .rdi).toNat := by
    have h := hapS ⟨(ctxOf m0).toBitVec, 8 * NativeVm.Entry.ctxWords⟩ (by simp [entryRegions])
      (by show 0 < 8 * NativeVm.Entry.ctxWords; native_decide)
    unfold NativeRustcVm.Apart at h
    rw [hS, lsb_eq] at h
    exact h
  have hcM : NativeRustcVm.Mapped m0.dmem (reg m0 .rdi) 80 :=
    NativeRustcVm.mapped_of_wordView hin.ctxSome
  have hap : ((fb m0, 48 + 8) :: [(reg m0 .rdi, 80)]).Pairwise
      fun x y ↦ NativeRustcVm.Apart x.1 x.2 y.1 y.2 :=
    List.pairwise_pair.mpr (by unfold NativeRustcVm.Apart; dsimp only; rw [hF]; omega)
  have hwfC : ∀ d : MachineData, Kept m0.dmem d.dmem → ∀ ret,
      (frameEnv m0 d 48 [(reg m0 .rdi, 80)] (fun _ ↦ 0) ret).WF := fun d hk ret ↦
    frame_wf ⟨hFm d hk, hfnw⟩ (fun x hx ↦ by
      rw [List.mem_singleton] at hx; subst hx; exact ⟨Mapped.keeps hcM hk, hcN⟩) hap
  have ldc : ∀ (d : MachineData) (ret : BitVec 64),
      NativeRustcVm.SameOutside m0.dmem d.dmem (NativeRustcVm.InRange (fb m0) 48) →
      ∀ {i : Nat} {v : UInt64}, i < 10 → NativeRustcVm.wordView m0.dmem (wd (ctxOf m0) i) = some v →
      (frameEnv m0 d 48 [(reg m0 .rdi, 80)] (fun _ ↦ 0) ret).load 1 (8 * i) 8 = v.toBitVec := by
    intro d ret hs i v hi h
    refine load_ofMachine (r := 1) (b := reg m0 .rdi) (n := 80) rfl ?_
    refine keep_off (ctxWord h) hs fun j h1 h2 hq ↦ ?_
    rw [NativeRustcVm.length_wordBytes] at h2
    rw [inR (by unfold NativeRustcVm.NoWrap; omega), hF, toNat_off (by omega)] at hq
    omega
  have hs0 : NativeRustcVm.SameOutside m0.dmem m0.dmem (NativeRustcVm.InRange (fb m0) 48) :=
    fun _ _ ↦ rfl
  have hm0 : ∀ {d : MachineData} {ret : BitVec 64}, Frame m0 48 [] 48 d →
      reg d .rdi = reg m0 .rdi →
      Match (frameEnv m0 d 48 [(reg m0 .rdi, 80)] (fun _ ↦ 0) ret) entryS d := fun hf hrdi ↦
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.rsp_eval, known_ptr rfl hrdi, trivial⟩ trivial trivial
      trivial
  -- `b0`: the counts.
  have hwf0 := hwfC m0 (fun _ h ↦ h) 0
  refine exec_then (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b0 hwf0 nofun
    (hm0 Frame.entry rfl) fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hmid1, hmem1, hrax1, hrsi1, hr81, hrdi1⟩ := ok_b0
  have hf1 : Frame m0 48 [] 48 st1.data := Frame.of_block Frame.entry hwf0 hm1 hmid1 (by simp)
  have hd1 : st1.data.dmem = m0.dmem := hm1.dmem_eq hwf0 hmem1
  have eRax1 : reg st1.data .rax = 0#64 := hm1.regs .rax _ hrax1
  have eRsi1 : reg st1.data .rsi = words.length.toUInt64.toBitVec :=
    (hm1.regs .rsi _ hrsi1).trans (ldc m0 0 hs0 (i := 3) (by native_decide) hin.programLen)
  have eR81 : reg st1.data .r8 = bytes.length.toUInt64.toBitVec :=
    (hm1.regs .r8 _ hr81).trans (ldc m0 0 hs0 (i := 1) (by native_decide) hin.proofLen)
  have eRdi1 : reg st1.data .rdi = reg m0 .rdi := (hm1.regs .rdi _ hrdi1).trans (eval_ptr rfl)
  simp only [PcOk] at hpc1
  rw [cond_b0 _ (ldc m0 0 hs0 (i := 3) (by native_decide) hin.programLen)
    (ldc m0 0 hs0 (i := 1) (by native_decide) hin.proofLen), toNat_len hn64, toNat_len hL64] at hpc1
  have hsm : ∀ {d : MachineData}, d.dmem = m0.dmem →
      NativeRustcVm.SameOutside m0.dmem d.dmem (NativeRustcVm.InRange (fb m0) 48) :=
    fun hd q _ ↦ by rw [hd]
  by_cases hcnt : words.length < 2 ^ 32 ∧ bytes.length < 2 ^ 32
  swap
  · simp only [decide_eq_false hcnt, Bool.not_false, ↓reduceIte] at hpc1
    have hnc : ¬ Checks a bytes.length words.length := fun h ↦ hcnt ⟨h.1.2.1, h.1.1⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnc)]
    exact exit8 hp hst (hpc1.trans (hp.label label_4_at)) hf1 hd1 eRax1 a
  simp only [decide_eq_true hcnt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc1
  -- `b1`: the working area's count.
  have hwf1 := hwfC st1.data hf1.kept 0
  refine exec_at (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b1 hwf1 nofun
    (hpc1.trans rfl) (hm0 hf1 eRdi1) fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hmid2, hmem2, hk2, hrdi2⟩ := ok_b1
  have hf2 : Frame m0 48 [] 48 st2.data := Frame.of_block hf1 hwf1 hm2 hmid2 (by simp)
  have hd2 : st2.data.dmem = m0.dmem := (hm2.dmem_eq hwf1 hmem2).trans hd1
  have k2 : ∀ r ∈ [Reg64.rax, .rsi, .r8], reg st2.data r = reg st1.data r :=
    fun r hr ↦ keeps_reg hm2 hk2 hr
  have eRdi2 : reg st2.data .rdi = reg m0 .rdi := (hm2.regs .rdi _ hrdi2).trans (eval_ptr rfl)
  simp only [PcOk] at hpc2
  rw [cond_b1 _ (ldc st1.data 0 (hsm hd1) (i := 9) (by native_decide) hin.workCount)] at hpc2
  by_cases hwc : a.workCount.toBitVec.toNat < 100196
  · simp only [decide_eq_true hwc, ↓reduceIte] at hpc2
    have hnc : ¬ Checks a bytes.length words.length := fun h ↦ by
      have := h.1.2.2
      rw [NativeVm.Entry.workWords_val] at this
      simp only [UInt64.toNat_toBitVec] at hwc
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnc)]
    exact exit8 hp hst (hpc2.trans (hp.label label_4_at)) hf2 hd2
      ((k2 .rax (by simp)).trans eRax1) a
  simp only [decide_eq_false hwc, Bool.false_eq_true, ↓reduceIte] at hpc2
  -- `b2`: the working area.
  have hwf2 := hwfC st2.data hf2.kept 0
  refine exec_at (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b2 hwf2 nofun
    (hpc2.trans rfl) (hm0 hf2 eRdi2) fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hmem3, hr93, hk3, hrdi3⟩ := ok_b2
  have hf3 : Frame m0 48 [] 48 st3.data := Frame.of_block hf2 hwf2 hm3 hmid3 (by simp)
  have hd3 : st3.data.dmem = m0.dmem := (hm3.dmem_eq hwf2 hmem3).trans hd2
  have k3 : ∀ r ∈ [Reg64.rsi, .r8], reg st3.data r = reg st2.data r :=
    fun r hr ↦ keeps_reg hm3 hk3 hr
  have eRdi3 : reg st3.data .rdi = reg m0 .rdi := (hm3.regs .rdi _ hrdi3).trans (eval_ptr rfl)
  have eR93 : reg st3.data .r9 = a.work.toBitVec :=
    (hm3.regs .r9 _ hr93).trans (ldc st2.data 0 (hsm hd2) (i := 8) (by native_decide) hin.workPtr)
  simp only [PcOk] at hpc3
  rw [cond_area _ .rcx .rax (ldc st2.data 0 (hsm hd2) (i := 8) (by native_decide) hin.workPtr)] at hpc3
  by_cases hwa : a.work.toBitVec ≠ 0 ∧ a.work.toBitVec.toNat % 8 = 0
  swap
  · simp only [decide_eq_false hwa, Bool.not_false, ↓reduceIte] at hpc3
    have hnc : ¬ Checks a bytes.length words.length := fun h ↦
      hwa ⟨ofBV_ne_zero.mpr h.2.1, h.2.2.1⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnc)]
    exact exit7 hp hst (hpc3.trans (hp.label label_3_at)) hf3 hd3 a
  simp only [decide_eq_true hwa, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
  -- `b3`: the program.
  have hwf3 := hwfC st3.data hf3.kept 0
  refine exec_at (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b3 hwf3 nofun
    (hpc3.trans rfl) (hm0 hf3 eRdi3) fun st4 hm4 hpc4 ↦ ?_
  obtain ⟨hmid4, hmem4, hrax4, hk4, hrdi4⟩ := ok_b3
  have hf4 : Frame m0 48 [] 48 st4.data := Frame.of_block hf3 hwf3 hm4 hmid4 (by simp)
  have hd4 : st4.data.dmem = m0.dmem := (hm4.dmem_eq hwf3 hmem4).trans hd3
  have k4 : ∀ r ∈ [Reg64.rsi, .r8, .r9], reg st4.data r = reg st3.data r :=
    fun r hr ↦ keeps_reg hm4 hk4 hr
  have eRdi4 : reg st4.data .rdi = reg m0 .rdi := (hm4.regs .rdi _ hrdi4).trans (eval_ptr rfl)
  have eRax4 : reg st4.data .rax = a.program.toBitVec :=
    (hm4.regs .rax _ hrax4).trans (ldc st3.data 0 (hsm hd3) (i := 2) (by native_decide) hin.programPtr)
  simp only [PcOk] at hpc4
  rw [cond_area _ .rdx .rcx (ldc st3.data 0 (hsm hd3) (i := 2) (by native_decide) hin.programPtr)] at hpc4
  by_cases hpa : a.program.toBitVec ≠ 0 ∧ a.program.toBitVec.toNat % 8 = 0
  swap
  · simp only [decide_eq_false hpa, Bool.not_false, ↓reduceIte] at hpc4
    have hnc : ¬ Checks a bytes.length words.length := fun h ↦
      hpa ⟨ofBV_ne_zero.mpr h.2.2.2.1, h.2.2.2.2.1⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnc)]
    exact exit7 hp hst (hpc4.trans (hp.label label_3_at)) hf4 hd4 a
  simp only [decide_eq_true hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc4
  -- `b4`: the prologue, the public input's words, the proof's length.
  have hwf4 := hwfC st4.data hf4.kept 0
  refine exec_at (b4_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b4 hwf4 nofun
    (hpc4.trans rfl) (hm0 hf4 eRdi4) fun st5 hm5 hpc5 ↦ ?_
  obtain ⟨hpro5, hw5, hrdx5, hr105, hr115, hrbx5, hrdi5, hk5⟩ := ok_b4
  have hf5 : Frame m0 48 slots 8 st5.data :=
    Frame.of_prologue hf4 hwf4 hm5 hpro5 slots_le slots_cs
  have hs5 : NativeRustcVm.SameOutside m0.dmem st5.data.dmem (NativeRustcVm.InRange (fb m0) 48) :=
    fun q hq ↦ by
      rw [sameOutside_low hwf4 hm5 (r := 0) rfl (by native_decide) hw5 q hq]
      show st4.data.dmem.get? q = _
      rw [hd4]
  have k5 : ∀ r ∈ [Reg64.rax, .rsi, .r8, .r9], reg st5.data r = reg st4.data r :=
    fun r hr ↦ keeps_reg hm5 hk5 hr
  have eRdi5 : reg st5.data .rdi = reg m0 .rdi := (hm5.regs .rdi _ hrdi5).trans (eval_ptr rfl)
  have ldp : ∀ i (hi : i < 4), (frameEnv m0 st4.data 48 [(reg m0 .rdi, 80)] (fun _ ↦ 0) 0).load 1
      (8 * (4 + i)) 8 = pub[i].toBitVec := fun i hi ↦
    ldc st4.data 0 (hsm hd4) (by omega) (hin.pubWords i hi)
  have eR85 : reg st5.data .r8 = bytes.length.toUInt64.toBitVec :=
    (k5 .r8 (by simp)).trans ((k4 .r8 (by simp)).trans ((k3 .r8 (by simp)).trans
      ((k2 .r8 (by simp)).trans eR81)))
  have hT : ∀ {d : MachineData}, Frame m0 48 slots 8 d →
      NativeRustcVm.SameOutside m0.dmem d.dmem (NativeRustcVm.InRange (fb m0) 48) →
      (∀ r ∈ [Reg64.rax, .rdx, .rsi, .r8, .r9, .r10, .r11, .rbx], reg d r = reg st5.data r) →
      reg d .rcx ≠ 0 → (0 < bytes.length → reg d .rcx = a.proof.toBitVec) →
      T10 a bytes words pub m0 d := fun hf hs hk hc hcp ↦
    ⟨hf, hs, by rw [hk .rax (by simp), k5 .rax (by simp)]; exact eRax4,
      by rw [hk .rsi (by simp), k5 .rsi (by simp), k4 .rsi (by simp), k3 .rsi (by simp),
        k2 .rsi (by simp)]; exact eRsi1,
      by rw [hk .r8 (by simp)]; exact eR85,
      by rw [hk .r9 (by simp), k5 .r9 (by simp), k4 .r9 (by simp)]; exact eR93,
      (hk .rdx (by simp)).trans ((hm5.regs .rdx _ hrdx5).trans (ldp 0 (by native_decide))),
      (hk .r10 (by simp)).trans ((hm5.regs .r10 _ hr105).trans (ldp 1 (by native_decide))),
      (hk .r11 (by simp)).trans ((hm5.regs .r11 _ hr115).trans (ldp 2 (by native_decide))),
      (hk .rbx (by simp)).trans ((hm5.regs .rbx _ hrbx5).trans (ldp 3 (by native_decide))), hc, hcp⟩
  have hchk : bytes.length = 0 ∨ a.proof ≠ 0 → Checks a bytes.length words.length := fun h ↦
    ⟨⟨hcnt.2, hcnt.1, by
        rw [NativeVm.Entry.workWords_val]; simp only [UInt64.toNat_toBitVec] at hwc; omega⟩,
      ofBV_ne_zero.mp hwa.1, by simpa using hwa.2, ofBV_ne_zero.mp hpa.1, by simpa using hpa.2,
      fun hL ↦ h.resolve_left (by omega)⟩
  simp only [PcOk] at hpc5
  have eR84 : reg st4.data .r8 = bytes.length.toUInt64.toBitVec :=
    (k5 .r8 (by simp)).symm.trans eR85
  rw [cond_zero _ eR84] at hpc5
  have hL0 : (bytes.length.toUInt64.toBitVec = (0 : BitVec 64)) ↔ bytes.length = 0 := by
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [toNat_len hL64] at this; exact this
    · intro h; rw [h]; rfl
  have hfin : ∀ {st : MachineState}, st.pc = Host.addrOf (k + b10Offset) →
      Checks a bytes.length words.length → T10 a bytes words pub m0 st.data →
      Eventually (step1 Host.exe) (Fin a m0 (if Checks a bytes.length words.length then
        (if Model.verify words pub bytes then 1 else 0) else 0)) st := fun hpc hc hT ↦ by
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
    exact tail hp hver hpre hc hpc hT
  by_cases hLz : bytes.length = 0
  · -- `b9`: the empty proof's dangling address.
    simp only [decide_eq_true (hL0.mpr hLz), ↓reduceIte] at hpc5
    have hwf9 := frame_wf (m0 := m0) (d := st5.data) (F := 48) (rest := []) (vars := fun _ ↦ 0)
      (ret := 0) ⟨hFm _ hf5.kept, hfnw⟩ (by simp) (List.pairwise_singleton _ _)
    refine exec_at (b9_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b9 hwf9 nofun
      (hpc5.trans (hp.label label_7_at))
      (match_ofMachine ⟨rfl, trivial⟩ ⟨hf5.rsp_eval, trivial⟩ trivial trivial trivial)
      fun st6 hm6 hpc6 ↦ ?_
    obtain ⟨hmid6, hmem6, hrcx6, hk6⟩ := ok_b9
    simp only [PcOk] at hpc6
    refine hfin (hpc6.trans rfl) (hchk (Or.inl hLz))
      (hT (Frame.of_block hf5 hwf9 hm6 hmid6 slots_le) ?_ (fun r hr ↦ keeps_reg hm6 hk6 hr) ?_
        (fun h ↦ absurd hLz (by omega)))
    · rw [hm6.dmem_eq hwf9 hmem6]; exact hs5
    · rw [show reg st6.data .rcx = _ from hm6.regs .rcx _ hrcx6]
      show BitVec.ofNat 64 1 ≠ 0
      native_decide
  · simp only [decide_eq_false (fun h ↦ hLz (hL0.mp h)), Bool.false_eq_true, ↓reduceIte] at hpc5
    -- `b5`: the proof's address.
    have hwf5 := hwfC st5.data hf5.kept 0
    refine exec_at (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b5 hwf5 nofun
      (hpc5.trans rfl)
      (match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf5.rsp_eval, known_ptr rfl eRdi5, trivial⟩ trivial
        trivial trivial) fun st6 hm6 hpc6 ↦ ?_
    obtain ⟨hmid6, hmem6, hrcx6, hk6⟩ := ok_b5
    have hf6 : Frame m0 48 slots 8 st6.data := Frame.of_block hf5 hwf5 hm6 hmid6 slots_le
    have hs6 : NativeRustcVm.SameOutside m0.dmem st6.data.dmem (NativeRustcVm.InRange (fb m0) 48) := by
      rw [hm6.dmem_eq hwf5 hmem6]; exact hs5
    have hq : (frameEnv m0 st5.data 48 [(reg m0 .rdi, 80)] (fun _ ↦ 0) 0).load 1 0 8 =
        a.proof.toBitVec := ldc st5.data 0 hs5 (i := 0) (by native_decide) hin.proofPtr
    have eRcx6 : reg st6.data .rcx = a.proof.toBitVec := (hm6.regs .rcx _ hrcx6).trans hq
    simp only [PcOk] at hpc6
    rw [show ∀ (c : SBool) (env : Env), c.not.eval env = !c.eval env from fun _ _ ↦ rfl,
      cond_zero_load _ hq] at hpc6
    by_cases hq0 : a.proof.toBitVec = 0
    · simp only [decide_eq_true hq0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc6
      have hnc : ¬ Checks a bytes.length words.length := fun h ↦
        ofBV_ne_zero.mpr (h.2.2.2.2.2 (by omega)) hq0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnc)]
      exact exitBody (b6_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b6 ok_b6 hst
        (hpc6.trans rfl) hf6 hs6 a
    · simp only [decide_eq_false hq0, Bool.not_false, ↓reduceIte] at hpc6
      exact hfin (hpc6.trans (hp.label label_8_at)) (hchk (Or.inr (ofBV_ne_zero.mp hq0)))
        (hT hf6 hs6 (fun r hr ↦ keeps_reg hm6 hk6 hr) (by rw [eRcx6]; exact hq0)
          (fun _ ↦ eRcx6))

end

end NativeRustcVmX64.Top.Leanvm
