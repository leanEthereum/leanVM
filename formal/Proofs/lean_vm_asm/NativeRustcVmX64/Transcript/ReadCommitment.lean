module

public import NativeRustcVmX64.Transcript.Callee
public import NativeRustcVmX64.Transcript.ReadCommitment.Exec
public import NativeRustcVmX64.Transcript.Arith
public import NativeVm.Equiv.Transcript
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadCommitment.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadDigest.Names
public meta import NativeRustcVmX64.Transcript.ReadCommitment.Exec

/-! The digest reader observes the four words. This caller registers the digest with its shape. -/

namespace NativeRustcVmX64.Transcript.ReadCommitment

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateReadCommitment
open NativeRustcVm.Transcript NativeVm.Model

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 112 := by native_decide


private theorem run_eq (h w r : Nat) (s : TState) :
    (readCommitment h w r).run s = (readDigest.run s).map fun (d, t') ↦
      ((), { t' with roots := t'.roots.push ⟨d, h, w, r⟩ }) :=
  NativeVm.Equiv.readCommitment_run h w r s

private theorem readDigest_roots {s s' : TState} {d : LeanVM.Protocol.Digest256}
    (h : readDigest.run s = some (d, s')) : s'.roots = s.roots := by
  rw [NativeVm.Equiv.readDigest_run] at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h


theorem ofInt_neg384 : (BitVec.ofInt 64 (-384)).toNat = 2 ^ 64 - 384 := by
  rw [BitVec.toNat_ofInt]; rfl

theorem ofInt_neg720 : (BitVec.ofInt 64 (-720)).toNat = 2 ^ 64 - 720 := by
  rw [BitVec.toNat_ofInt]; rfl

theorem toUInt64_succ {n : Nat} (h : n + 1 < 2 ^ 64) :
    UInt64.ofBitVec (n.toUInt64.toBitVec + BitVec.ofNat 64 1) = (n + 1).toUInt64 := by
  apply UInt64.toNat_inj.mp
  have e : ∀ m, m < 2 ^ 64 → m.toUInt64.toNat = m := fun m hm ↦ by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hm
  rw [e _ h]
  show (n.toUInt64.toBitVec + BitVec.ofNat 64 1).toNat = _
  rw [BitVec.toNat_add, UInt64.toNat_toBitVec, e _ (by omega), BitVec.toNat_ofNat]
  omega

theorem toUInt64_toNat (x : BitVec 64) : x.toNat.toUInt64 = UInt64.ofBitVec x :=
  UInt64.toNat_inj.mp (by
    simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt x.isLt)

/-- An interval of the `TState` is at its offsets. -/
theorem touch_sub {t q : BitVec 64} {o n : Nat} (hT : NativeRustcVm.NoWrap t 728) (hle : o + n ≤ 728)
    (h : NativeRustcVm.InRange (off t o) n q) {W : Nat → Prop} (hW : ∀ j, o ≤ j → j < o + n → W j) :
    Touch t 728 W q := by
  obtain ⟨j, hj, ⟨h1, h2⟩, rfl⟩ := touch_of_inRange hT hle h
  exact ⟨j, hj, hW j h1 h2, rfl⟩

variable [Host] {k : Nat}

/-- What the transcript function may change: the `TState` and its stack. -/
abbrev Out (m0 : MachineData) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∨
    NativeRustcVm.InRange (stackBelow m0 readCommitmentStack) readCommitmentStack q

/-- **A call of `read_digest`** from the frame, its output at `fb + 40`. -/
theorem call_read
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadDigest.entryLabel) (ReadDigestPre a s) (ReadDigestPost a s))
    {a : NativeRustcVm.Region} {m0 : MachineData} (hst : StackOk m0 readCommitmentStack)
    (hrc : RcAt m0 readCommitmentStack) (htok : TStateOk m0 (reg m0 .rdi) a readCommitmentStack)
    (hgot : GotAt m0 readCommitmentStack [(reg m0 .rdi, tstateBytes),
      (a.addr, a.size), (rcAddr, 192)] ["memcpy"])
    {s' : TState} {st : MachineState} {env : Env} {next : Int64}
    (hpc : PcOk env (.call NativeRustcVmX64.Vm.TStateReadDigest.entryLabel) next st) (hf : Frame m0 112 slots 0 st.data)
    (hX7 : reg st.data .rdi = off (stackBelow m0 112) 40) (hX6 : reg st.data .rsi = reg m0 .rdi)
    (hts : TStateAt st.data.dmem (reg m0 .rdi) a s')
    (hso : NativeRustcVm.SameOutside m0.dmem st.data.dmem (Out m0)) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = next → Frame m0 112 slots 8 st'.data →
      OptDigestAt st'.data.dmem (off (stackBelow m0 112) 40) ((readDigest.run s').map (·.1)) →
      NextAt st'.data.dmem (reg m0 .rdi) a (readDigest.run s') →
      NativeRustcVm.SameOutside m0.dmem st'.data.dmem (Out m0) → Saved st.data st'.data →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  set t := reg m0 .rdi
  set fb := stackBelow m0 112
  have hn : readCommitmentStack ≤ (rspOf m0).toNat := hst.1
  have h8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hfnw : NativeRustcVm.NoWrap fb (112 + 8) := frame_noWrap hst (by native_decide)
  have hfnw112 : NativeRustcVm.NoWrap fb 112 := by unfold NativeRustcVm.NoWrap at hfnw ⊢; omega
  have hTn := hts.footprint.1.2
  have hTF : NativeRustcVm.Apart t 728 fb (112 + 8) := apart_frame htok.1 hn (by native_decide)
  have hsnw := noWrap_stackBelow hst
  have hrcOut : ∀ q, Out m0 q → ¬ NativeRustcVm.InRange rcAddr 192 q := by
    rintro q (hq | hq) h
    · exact not_inRange_of_apart (Apart.symm' htok.2.2) hrc.2.1 hTn h hq
    · exact not_inRange_of_apart hrc.2.2 hrc.2.1 hsnw h (inRange_mono hq (by omega))
  have hsp : rspOf st.data = fb := by rw [hf.sp, off_zero]
  have hpre : ReadDigestPre a s' st.data := by
    unfold ReadDigestPre
    rw [hX6, hX7]
    refine ⟨stackOk_callee hst hf.kept hsp (by native_decide),
      RcAt.callee hrc (rc_keep hso hrcOut) hsp hn (by native_decide), hts,
      TStateOk.callee htok hsp hn (by native_decide),
      OutOk.frame hst (by native_decide) hsp hf.kept (by native_decide) (by native_decide) htok hrc, ?_⟩
    refine got_callee hgot (got_keep hgot hst (writes := [(t, tstateBytes)])
      (by simp [t]) (by simpa using hTn) (by simpa using hso))
      hsp hn (by native_decide) ?_
    intro l hl b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact (hgot.1 l hl).2.2.2 (t, tstateBytes) (by simp [t])
    · exact (hgot.1 l hl).2.2.2 (a.addr, a.size) (by simp)
    · exact got_apart_frame hgot hst hl (ob := 40) (len := 40) (by native_decide) (by native_decide)
    · exact (hgot.1 l hl).2.2.2 (rcAddr, 192) (by simp)
  refine call_then hpc (hrs a s') hpre fun st' hpc' hrsp' ⟨hout, hnext, hs, hsv⟩ => ?_
  rw [hX7] at hout
  rw [hX6] at hnext
  rw [hX7, hX6] at hs
  have hcal : ∀ q, NativeRustcVm.InRange (stackBelow st.data readDigestStack) readDigestStack q →
      NativeRustcVm.InRange (stackBelow m0 readCommitmentStack) readCommitmentStack q ∧
        ¬ NativeRustcVm.InRange fb (112 + 8) q :=
    fun q hq ↦ inRange_callee hsp h8 hn (by native_decide) hq
  have hslot : ∀ j, 40 + 40 ≤ j → j < 112 + 8 → ∀ q, q = off fb j →
      ¬ (NativeRustcVm.InRange (off fb 40) 40 q ∨ NativeRustcVm.InRange t tstateBytes q ∨
        NativeRustcVm.InRange (stackBelow st.data readDigestStack) readDigestStack q) := by
    rintro j hj1 hj2 q rfl (h | h | h)
    · rw [inRange_off_iff (by omega) (by omega)] at h; omega
    · exact not_inRange_of_apart hTF hTn hfnw h (inRange_off_self hj2 (by omega))
    · exact (hcal _ h).2 (inRange_off_self hj2 (by omega))
  have hf' : Frame m0 112 slots 8 st'.data :=
    Frame.call_slots hf hsv hrsp' hs
      (fun p hp i hi ↦ hslot _ (by
        simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
        (by have := slots_le p hp; omega) _ rfl)
      (fun j hj ↦ hslot _ (by omega) (by omega) _ rfl)
  refine cont st' hpc' hf' hout hnext (fun q hq ↦ ?_) hsv
  simp only [Out, not_or] at hq
  have hqf : ¬ NativeRustcVm.InRange fb 112 q :=
    fun h ↦ hq.2 (inRange_frame_stack h8 hn (by native_decide) h)
  rw [hs q (by
    rintro (h | h | h)
    · exact hqf (inRange_of_off hfnw112 (by native_decide) h)
    · exact hq.1 h
    · exact hq.2 (hcal q h).1)]
  exact hso q (by simp only [Out, not_or]; exact hq)
private theorem finish_fail (hp : Placed code k) {m0 : MachineData} (hst : StackOk m0 readCommitmentStack)
    {st : MachineState} (hf : Frame m0 112 slots 8 st.data)
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TStateReadCommitment.b4Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      reg st'.data .rax = 0 ∧ st'.data.dmem = st.data.dmem ∧ Saved m0 st'.data) st := by
  have hwf := frame_wf (m0 := m0) (d := st.data) (F := 112) (rest := []) (vars := fun _ ↦ 0) (ret := 0)
    ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf.kept, frame_noWrap hst (by native_decide)⟩
    (by simp) (List.pairwise_singleton _ _)
  refine exec_at (infix_of b4_in_code (by simp [b4]) hp) run_b4 hwf nofun hpc
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf.rsp_eval, trivial⟩ trivial trivial trivial) fun st1 hm1 hpc1 ↦ ?_
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) (exec_after run_b4 run_b5n) hwf nofun
    (hpc1.trans (by rw [Nat.add_assoc]; rfl)) hm1 fun st2 hm2 hpc2 ↦ ?_
  obtain ⟨hepi, hmem, hrax⟩ := after_eq run_b5n ▸ fail
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf hwf hm2 hepi
  simp only [PcOk] at hpc2
  exact .done _ ⟨by rw [hpc2]; exact hf.load_ret hst (by native_decide), hrsp, hm2.regs .rax _ hrax,
    hm2.dmem_eq hwf hmem, hsv⟩

/-- R14 = the count's address minus `720`. -/
theorem r14_push {env : Env} {d : MachineData} {t : BitVec 64}
    (hTn : t.toNat + 728 ≤ 2 ^ 64) (hb2 : env.base 2 = off t 720)
    (hr14 : d.regs.get64 .r14 = t) : d.regs.get64 .r14 = (Sym.ptr 2 (-720)).eval env := by
  rw [Sym.eval, hr14, hb2]
  apply BitVec.eq_of_toNat_eq
  have hcw : (off t 720).toNat = t.toNat + 720 := toNat_off (by omega)
  rw [BitVec.toNat_add, hcw, ofInt_neg720]
  omega

omit [Host] in
theorem add64' (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp [BinOp.apply, low_W64, ext_W64]

/-- `56 · count`, for each count below `6`. -/
theorem offSym_eval {env : Env} {nr : Nat} (hnr6 : nr < 6)
    (hrax : env.regs .rax = nr.toUInt64.toBitVec) : offSym.eval env = BitVec.ofNat 64 (56 * nr) := by
  simp only [offSym, Sym.eval, hrax]
  interval_cases nr <;> native_decide

/-- `rootAddr` = the root's address minus `384`. -/
theorem alias_push {env : Env} {t : BitVec 64} {nr : Nat} (hnr6 : nr < 6)
    (hTn : t.toNat + 728 ≤ 2 ^ 64) (hb1 : env.base 1 = off t (384 + 56 * nr))
    (hb2 : env.base 2 = off t 720) (hrax : env.regs .rax = nr.toUInt64.toBitVec) :
    rootAddr.eval env = env.base 1 + BitVec.ofInt 64 (-384) := by
  have hrb : (off t (384 + 56 * nr)).toNat = t.toNat + (384 + 56 * nr) := toNat_off (by omega)
  have hcw : (off t 720).toNat = t.toNat + 720 := toNat_off (by omega)
  rw [rootAddr, Sym.eval, Sym.eval, offSym_eval hnr6 hrax, add64', hb1, hb2]
  generalize off t 720 = cw at hcw ⊢
  generalize off t (384 + 56 * nr) = rb at hrb ⊢
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hcw, hrb, ofInt_neg720, ofInt_neg384,
    BitVec.toNat_ofNat]
  omega

/-- `b3`'s start: region 1 the root `n`, region 2 the count, R14 the `TState`. -/
theorem match_push {m0 d : MachineData} {t : BitVec 64} {nr : Nat} (hnr6 : nr < 6)
    (hTn : t.toNat + 728 ≤ 2 ^ 64) (hf : Frame m0 112 slots 8 d)
    (hrax : d.regs.get64 .rax = nr.toUInt64.toBitVec) (hr14 : d.regs.get64 .r14 = t) :
    Match (frameEnv m0 d 112 [(off t (384 + 56 * nr), 56), (off t 720, 8)] (fun _ ↦ 0) 0)
      pushS d :=
  match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨hf.rsp_eval, r14_push hTn (Env.base_ofMachine _ _ _ _ rfl) hr14, trivial⟩ trivial trivial
    ⟨alias_push hnr6 hTn (Env.base_ofMachine _ _ _ _ rfl) (Env.base_ofMachine _ _ _ _ rfl) hrax,
      trivial⟩

/-- `b3` copies the four digest words and the tree shape to root slot `n`, increments the
count and sets AL to `1`; `b5` returns. -/
theorem push_run (hp : Placed code k) {m0 : MachineData} (hst : StackOk m0 readCommitmentStack)
    {a : NativeRustcVm.Region} {s2 : TState} {st : MachineState} (hf : Frame m0 112 slots 8 st.data)
    (hts : TStateAt st.data.dmem (reg m0 .rdi) a s2) (hlt : s2.roots.size < maxRoots)
    (hTF : NativeRustcVm.Apart (reg m0 .rdi) 728 (stackBelow m0 112) (112 + 8))
    (hrax : st.data.regs.get64 .rax = s2.roots.size.toUInt64.toBitVec)
    (hr14 : st.data.regs.get64 .r14 = reg m0 .rdi) {digest : LeanVM.Protocol.Digest256}
    (h12 : reg st.data .r12 = reg m0 .rsi) (h15 : reg st.data .r15 = reg m0 .rdx)
    (h3 : reg st.data .rbx = reg m0 .rcx)
    (hel : NativeRustcVm.WordsAt st.data.dmem (off (stackBelow m0 112) 8) digest.toList)
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TStateReadCommitment.b3Offset)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ (reg st'.data .rax).toNat % 256 = 1 ∧
      TStateAt st'.data.dmem (reg m0 .rdi) a { s2 with roots := (s2.roots.push
        ⟨digest, (reg m0 .rsi).toNat, (reg m0 .rdx).toNat,
          (reg m0 .rcx).toNat⟩) } ∧
      NativeRustcVm.SameOutside st.data.dmem st'.data.dmem
        (NativeRustcVm.InRange (reg m0 .rdi) tstateBytes) ∧
      Saved m0 st'.data) st := by
  set t := reg m0 .rdi
  set fb := stackBelow m0 112
  set nr := s2.roots.size with hnr
  have hnr6 : nr < 6 := hlt
  have hfnw : NativeRustcVm.NoWrap fb (112 + 8) := frame_noWrap hst (by native_decide)
  obtain ⟨⟨hTm, hTn⟩, -, -⟩ := hts.footprint
  have hTn' : t.toNat + 728 ≤ 2 ^ 64 := hTn
  set rb := off t (384 + 56 * nr)
  set cw := off t 720
  have hrb : rb.toNat = t.toNat + (384 + 56 * nr) := toNat_off (by omega)
  have hcw : cw.toNat = t.toNat + 720 := toNat_off (by omega)
  have hTF' : t.toNat + 728 ≤ fb.toNat ∨ fb.toNat + (112 + 8) ≤ t.toNat := hTF
  have hap1 : NativeRustcVm.Apart fb (112 + 8) rb 56 := by
    show fb.toNat + (112 + 8) ≤ rb.toNat ∨ rb.toNat + 56 ≤ fb.toNat; omega
  have hap2 : NativeRustcVm.Apart fb (112 + 8) cw 8 := by
    show fb.toNat + (112 + 8) ≤ cw.toNat ∨ cw.toNat + 8 ≤ fb.toNat; omega
  have hap3 : NativeRustcVm.Apart rb 56 cw 8 := by
    show rb.toNat + 56 ≤ cw.toNat ∨ cw.toNat + 8 ≤ rb.toNat; omega
  set env7 := frameEnv m0 st.data 112 [(rb, 56), (cw, 8)] (fun _ ↦ 0) 0
  have hwf7 : env7.WF := frame_wf (m0 := m0) (d := st.data) (F := 112)
    ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf.kept, hfnw⟩
    (rest2_ok ⟨mapped_off hTm (by show 384 + 56 * nr + 56 ≤ 728; omega),
        by show rb.toNat + 56 ≤ 2 ^ 64; omega⟩
      ⟨mapped_off hTm (by show 720 + 8 ≤ 728; omega), by show cw.toNat + 8 ≤ 2 ^ 64; omega⟩
      fun _ h ↦ h)
    (pairwise3 hap1 hap2 hap3)
  have hm7 : Match env7 pushS st.data := match_push hnr6 hTn' hf hrax hr14
  refine exec_at (infix_of b3_in_code (by simp [b3]) hp) run_b3 hwf7 nofun hpc hm7
    fun st8 hm8 hpc8 => ?_
  simp only [PcOk] at hpc8
  refine exec_at (infix_of b5_in_code (by simp [b5]) hp) (exec_after run_b3 run_b5s) hwf7 nofun
    (hpc8.trans (hp.label NativeRustcVmX64.Vm.TStateReadCommitment.label_4_at)) hm8 fun st9 hm9 hpc9 => ?_
  obtain ⟨hepi, hrax9, hwDigest, hw4, hw5, hw6, hwc, hws9⟩ := after_eq run_b5s ▸ push
  obtain ⟨hsv9, hrsp9⟩ := Frame.epilogue hf hwf7 hm9 hepi
  simp only [PcOk] at hpc9
  have hdigest : NativeRustcVm.WordsAt st9.data.dmem rb digest.toList := by
    rw [wordsAt_iff] at hel ⊢
    intro i hi
    have hi' : i < 4 := by simpa using hi
    have hload : env7.load 0 (8 + 8 * i) 8 = (digest.toList[i]'hi).toBitVec :=
      load_ofMachine (o := 8 + 8 * i) rfl (by have h := hel i hi; rwa [off_off] at h)
    have hv := wordAt_write hm9 (r := 1) (o := 8 * i) (b := rb) (sz := 56) rfl (by omega)
      (hwDigest i hi')
    rw [Sym.eval, hload, UInt64.ofBitVec_toBitVec] at hv
    exact hv
  have hv4 := wordAt_write hm9 (r := 1) (o := 32) (b := rb) (sz := 56) rfl (by native_decide) hw4
  rw [show (Sym.reg .r12).eval env7 = _ from h12] at hv4
  have hv5 := wordAt_write hm9 (r := 1) (o := 40) (b := rb) (sz := 56) rfl (by native_decide) hw5
  rw [show (Sym.reg .r15).eval env7 = _ from h15] at hv5
  have hv6 := wordAt_write hm9 (r := 1) (o := 48) (b := rb) (sz := 56) rfl (by native_decide) hw6
  rw [show (Sym.reg .rbx).eval env7 = _ from h3] at hv6
  have hvc := wordAt_write hm9 (r := 2) (o := 0) (b := cw) (sz := 8) rfl (by native_decide)
    (fun j hj ↦ by rw [Nat.zero_add]; exact hwc j hj)
  have hcnt' : (Sym.bin .add .W64 (.load 2 0 8) (.lit 1)).eval env7 =
      nr.toUInt64.toBitVec + BitVec.ofNat 64 1 := by
    sym_simp
    rw [load_ofMachine (o := 0) rfl (by rw [off_zero]; exact hts.n_roots)]
  rw [hcnt', toUInt64_succ (by omega), off_zero] at hvc
  have hroot : RootAt st9.data.dmem rb
      ⟨digest, (reg m0 .rsi).toNat, (reg m0 .rdx).toNat,
        (reg m0 .rcx).toNat⟩ := by
    refine ⟨(reg m0 .rsi).isLt, (reg m0 .rdx).isLt, (reg m0 .rcx).isLt, ?_, ?_, ?_, ?_⟩
    · exact hdigest
    · show NativeRustcVm.WordAt _ (off rb 32) (reg m0 .rsi).toNat.toUInt64
      rw [toUInt64_toNat]; exact hv4
    · show NativeRustcVm.WordAt _ (off rb 40) (reg m0 .rdx).toNat.toUInt64
      rw [toUInt64_toNat]; exact hv5
    · show NativeRustcVm.WordAt _ (off rb 48) (reg m0 .rcx).toNat.toUInt64
      rw [toUInt64_toNat]; exact hv6
  have hs9 : NativeRustcVm.SameOutside st.data.dmem st9.data.dmem (fun q ↦ Touch t tstateBytes
      (fun j ↦ (384 + 56 * nr ≤ j ∧ j < 440 + 56 * nr) ∨ 720 ≤ j) q ∨ False) := by
    intro q hq
    refine hm9.get?_mem0 hwf7 fun hW ↦ hq (Or.inl ?_)
    rcases touch_of_written2 hwf7 (r := 1) (r' := 2) (W := fun _ ↦ True) (W' := fun _ ↦ True)
      rfl rfl (fun w hw ↦ (hws9 w hw).imp (fun h ↦ ⟨h.1, h.2, fun _ _ _ ↦ trivial⟩)
        (fun h ↦ ⟨h.1, h.2, fun _ _ _ ↦ trivial⟩)) hW with h | h
    · exact touch_sub hTn (by omega) (inRange_of_touch (by show rb.toNat + 56 ≤ 2 ^ 64; omega) h)
        fun j h1 h2 ↦ Or.inl ⟨by omega, by omega⟩
    · exact touch_sub hTn (by omega) (inRange_of_touch (by show cw.toNat + 8 ≤ 2 ^ 64; omega) h)
        fun j h1 _ ↦ Or.inr h1
  refine .done _ ⟨by rw [hpc9]; exact hf.load_ret hst (by native_decide), hrsp9, ?_,
    hts.with_root (hm9.kept hwf7) (fun _ h ↦ h.elim) hs9 hlt hroot hvc, fun q hq ↦ ?_, hsv9⟩
  · rw [show reg st9.data .rax = _ from hm9.regs .rax _ hrax9]
    exact merge_one_mod _
  · refine hs9 q ?_
    rintro (⟨j, hj, -, rfl⟩ | h)
    · exact hq (inRange_off_self hj (by simp only [tstateBytes]; omega))
    · exact h

/-- The native commitment reader registers precisely the digest observed by `read_digest`. -/
theorem readCommitment_spec (hp : Placed code k)
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadDigest.entryLabel)
      (ReadDigestPre a s) (ReadDigestPost a s)) (a : NativeRustcVm.Region) (s : TState) :
    Spec (Labels.label NativeRustcVmX64.Vm.TStateReadCommitment.entryLabel)
      (ReadCommitmentPre a s) (ReadCommitmentPost a s) := by
  rintro m0 ⟨hst, hrc, hts, htok, hroots, hgot⟩
  set t := reg m0 .rdi
  set fb := stackBelow m0 112
  obtain ⟨⟨hTm, hTn⟩, ⟨hAm, hAn⟩, hTA⟩ := hts.footprint
  have hfnw : NativeRustcVm.NoWrap fb 120 := frame_noWrap hst (by native_decide)
  have hTF : NativeRustcVm.Apart t 728 fb 120 := apart_frame htok.1 hst.1 (by native_decide)
  have hAF : NativeRustcVm.Apart a.addr a.size fb 120 := apart_frame htok.2.1 hst.1 (by native_decide)
  have hF {q : BitVec 64} (h : NativeRustcVm.InRange fb 112 q) :
      NativeRustcVm.InRange (stackBelow m0 readCommitmentStack) readCommitmentStack q :=
    inRange_frame_stack hst.2.1 hst.1 (by native_decide) h
  have hwf (d : MachineData) (hk : Kept m0.dmem d.dmem) (ret : BitVec 64) :
      (frameEnv m0 d 112 [] (fun _ ↦ 0) ret).WF :=
    frame_wf ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hk, hfnw⟩ (by simp) (List.pairwise_singleton _ _)
  let e := frameEnv m0 m0 112 [] (fun _ ↦ 0)
    (Host.addrOf (k + NativeRustcVmX64.Vm.TStateReadCommitment.b0Offset + b0.length)).toBitVec
  have hwf0 : e.WF := hwf _ (fun _ h ↦ h) _
  unfold NativeRustcVmX64.Vm.TStateReadCommitment.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.TStateReadCommitment.entry_at]
  refine exec_then (infix_of b0_in_code (by simp [b0]) hp) run_b0 hwf0 (fun _ _ ↦ rfl)
    (match_ofMachine ⟨rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial trivial) fun d1 hm1 hpc1 ↦ ?_
  obtain ⟨hpro, hwr, hdi, hsi, hbx, h14, h15, h12⟩ := after_eq run_b0 ▸ ok_b0
  have hf1 : Frame m0 112 slots 0 d1.data := Frame.of_prologue Frame.entry hwf0 hm1 hpro slots_le (by native_decide)
  have hs : NativeRustcVm.SameOutside m0.dmem d1.data.dmem (NativeRustcVm.InRange fb 112) :=
    sameOutside_low hwf0 hm1 (r := 0) rfl (by native_decide) hwr
  have hts1 := hts.frame hf1.kept (fun q hq ↦ ⟨
    fun ht ↦ not_inRange_of_apart hTF hTn hfnw ht (inRange_mono hq (by native_decide)),
    fun ha ↦ not_inRange_of_apart hAF hAn hfnw ha (inRange_mono hq (by native_decide))⟩) hs
  have hso1 : NativeRustcVm.SameOutside m0.dmem d1.data.dmem (Out m0) :=
    SameOutside.mono hs (fun _ h ↦ Or.inr (hF h))
  have h3₁ : reg d1.data .rbx = reg m0 .rcx := hm1.regs .rbx _ hbx
  have h14₁ : reg d1.data .r14 = t := hm1.regs .r14 _ h14
  have h15₁ : reg d1.data .r15 = reg m0 .rdx := hm1.regs .r15 _ h15
  have h12₁ : reg d1.data .r12 = reg m0 .rsi := hm1.regs .r12 _ h12
  refine call_read hrs hst hrc htok hgot hpc1 hf1
    ((hm1.regs .rdi _ hdi).trans (eval_ptr0 40)) (hm1.regs .rsi _ hsi) hts1 hso1
    (fun d2 hpc2 hf2 hop hnext hso2 hsv2 ↦ ?_)
  refine exec_at (infix_of b1_in_code (by simp [b1]) hp) run_b1 (hwf _ hf2.kept 0) nofun
    (hpc2.trans (by rw [Nat.add_assoc]; rfl))
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf2.rsp_eval, trivial⟩ trivial trivial trivial)
    fun d3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hmem3, hcs3⟩ := after_eq run_b1 ▸ ok_b1
  have hf3 : Frame m0 112 slots 8 d3.data := Frame.of_block hf2 (hwf _ hf2.kept 0) hm3 hmid3 slots_le
  have hd3 : d3.data.dmem = d2.data.dmem := hm3.dmem_eq (hwf _ hf2.kept 0) hmem3
  have hso3 : NativeRustcVm.SameOutside m0.dmem d3.data.dmem (Out m0) := hd3.symm ▸ hso2
  have hregs (r : Reg64) (hc : calleeSaved r = true) : reg d3.data r = reg d1.data r :=
    (hm3.regs r _ (hcs3 r (mem_allRegs r) hc)).trans (hsv2.1 r hc)
  simp only [PcOk] at hpc3
  sym_simp_at hpc3
  cases hr : readDigest.run s with
  | none =>
    rw [hr] at hop
    have htag : (frameEnv m0 d2.data 112 []).load 0 40 4 = 0#64 := load4_of_tag (Or.inl rfl) hop
    simp (config := {decide := true}) only [htag, ↓reduceIte] at hpc3
    have hrnone : (readCommitment (reg m0 .rsi).toNat (reg m0 .rdx).toNat (reg m0 .rcx).toNat).run s = none := by
      rw [run_eq, hr]; rfl
    refine Eventually.mono (finish_fail hp hst hf3 (hpc3.trans (hp.label label_2_at)))
      fun d' ⟨hpc', hrsp, hal, hd', hsv⟩ ↦ ⟨hpc', hrsp, ?_, ?_, ?_, hsv⟩
    · unfold OkAl boolRet; rw [hrnone, hal]; rfl
    · intro u ss h; rw [hrnone] at h; cases h
    · intro q hq; rw [hd']; exact hso3 q hq
  | some p =>
    obtain ⟨digest, s'⟩ := p
    rw [hr] at hop
    obtain ⟨htag1, hdg⟩ := (hop : OptDigestAt d2.data.dmem (off fb 40) (some digest))
    have htag : (frameEnv m0 d2.data 112 []).load 0 40 4 = 1#64 := load4_of_tag (Or.inr rfl) htag1
    simp (config := {decide := true}) only [htag, ↓reduceIte] at hpc3
    have hts3 : TStateAt d3.data.dmem t a s' := hd3.symm ▸ hnext digest s' hr
    have hroots' : s'.roots.size < 6 := by rw [readDigest_roots hr]; exact hroots
    let e3 := frameEnv m0 d3.data 112 [(t, 728)]
    have hwf3 : e3.WF := frame_wf
      ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf3.kept, hfnw⟩
      (by intro b hb; obtain rfl := List.mem_singleton.mp hb; exact ⟨Mapped.keeps hTm hf3.kept, hTn⟩)
      (List.pairwise_pair.mpr (Apart.symm' hTF))
    refine exec_at (infix_of b2_in_code (by simp [b2]) hp) run_b2 hwf3 nofun
      (hpc3.trans (by rw [Nat.add_assoc]; rfl))
      (match_ofMachine ⟨rfl, rfl, trivial⟩
        ⟨hf3.rsp_eval, known_ptr rfl ((hregs .r14 rfl).trans h14₁), trivial⟩ trivial trivial trivial)
      fun d4 hm4 hpc4 ↦ ?_
    obtain ⟨hmid4, hw4, hax4, hr14₄, hcs4, hcopy⟩ := after_eq run_b2 ▸ ok_b2
    have hf4 : Frame m0 112 slots 8 d4.data := Frame.of_block hf3 hwf3 hm4 hmid4 slots_le
    have hs34 : NativeRustcVm.SameOutside d3.data.dmem d4.data.dmem (NativeRustcVm.InRange fb 40) :=
      sameOutside_low hwf3 hm4 (r := 0) rfl (by native_decide) hw4
    have hso4 : NativeRustcVm.SameOutside m0.dmem d4.data.dmem (Out m0) :=
      fun q hq ↦ (hs34 q fun h ↦ hq (Or.inr (hF (inRange_mono h (by native_decide))))).trans (hso3 q hq)
    have hts4 : TStateAt d4.data.dmem t a s' := hts3.frame (hm4.kept hwf3) (fun q hq ↦ ⟨
      fun ht ↦ not_inRange_of_apart hTF hTn hfnw ht (inRange_mono hq (by native_decide)),
      fun ha ↦ not_inRange_of_apart hAF hAn hfnw ha (inRange_mono hq (by native_decide))⟩) hs34
    have hc : e3.load 1 720 8 = s'.roots.size.toUInt64.toBitVec :=
      load_ofMachine (o := 720) rfl hts3.n_roots
    have hax : reg d4.data .rax = s'.roots.size.toUInt64.toBitVec := (hm4.regs .rax _ hax4).trans hc
    simp only [PcOk] at hpc4
    sym_simp_at hpc4
    have hn : s'.roots.size.toUInt64.toBitVec.toNat = s'.roots.size := by
      rw [UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hlt : s'.roots.size.toUInt64.toBitVec.ult 6#64 = true := by
      simp only [BitVec.ult, hn, show (6#64).toNat = 6 by native_decide, hroots', decide_true]
    simp only [hc, hlt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc4
    have hwords : NativeRustcVm.WordsAt d4.data.dmem (off fb 8) digest.toList := by
      have hinit : NativeRustcVm.WordsAt d3.data.dmem (off fb 48) digest.toList := by
        rw [hd3]; simpa only [off_off] using hdg
      rw [wordsAt_iff] at hinit ⊢
      intro i hi
      have hi' : i < 4 := by simpa using hi
      have hload : e3.load 0 (48 + 8 * i) 8 = (digest.toList[i]'hi).toBitVec :=
        load_ofMachine (o := 48 + 8 * i) rfl (by have h := hinit i hi; rwa [off_off] at h)
      have hw := wordAt_write hm4 (r := 0) (o := 8 + 8 * i) (b := fb) (sz := 120) rfl (by omega) (hcopy i hi')
      change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (e3.load 0 (48 + 8 * i) 8)) at hw
      rw [hload, UInt64.ofBitVec_toBitVec] at hw
      rwa [off_off]
    have hreg (r : Reg64) (hc : calleeSaved r = true) (hn : r ≠ .r14) :
        reg d4.data r = reg d1.data r :=
      (hm4.regs r _ (hcs4 r (mem_allRegs r) hc hn)).trans (hregs r hc)
    refine Eventually.mono (push_run hp hst hf4 hts4 hroots' hTF hax
      ((hm4.regs .r14 _ hr14₄).trans (eval_ptr rfl))
      ((hreg .r12 rfl (by native_decide)).trans h12₁) ((hreg .r15 rfl (by native_decide)).trans h15₁)
      ((hreg .rbx rfl (by native_decide)).trans h3₁) hwords
      (hpc4.trans (by rw [Nat.add_assoc]; rfl)))
      fun d' ⟨hpc', hrsp, hal, hts', hso', hsv⟩ ↦ ⟨hpc', hrsp, ?_, ?_, ?_, hsv⟩
    · unfold OkAl boolRet; rw [run_eq, hr]; exact hal
    · intro u ss h
      rw [run_eq, hr] at h
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hts'
    · exact fun q hq ↦ (hso' q fun h ↦ hq (Or.inl h)).trans (hso4 q hq)

end

end NativeRustcVmX64.Transcript.ReadCommitment
