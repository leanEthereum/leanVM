module

public import NativeRustcVmX64.Sumcheck.RoundPoly.NoneRead
public import Bridge.NativeRustcVmX64.Code.Vm.SumE.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names

/-! # The common coefficient calculation and the equality branch -/

namespace NativeRustcVmX64.Sumcheck.RoundPoly

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Sumcheck NativeRustcVmX64.Vm.TStateSumcheckRoundPoly
open NativeRustcVmX64.Bus.Gkr (Fr written_fb written_fb1_iv)
open NativeRustcVmX64.Tables.ColumnClaims
open NativeRustcVmX64.Arrays (eval_load eval_add eval_lit ewAt_of_writes ewsAt_congr)
open NativeRustcVm (EWAt EWsAt WordAt)

public section

abbrev SumSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.SumE.entryLabel) SumEPre SumEPost
abbrev MulSpec [Host] := Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost

/-- The three limbs read from the claim. -/
structure ClaimLanes (d : MachineData) (x : EW) : Prop where
  lo : reg d .r13 = x.c0.toBitVec
  mid : reg d .rbp = x.c1.toBitVec
  hi : reg d .r15 = x.c2.toBitVec

theorem ClaimLanes.keep {d d' : MachineData} {x : EW} (h : ClaimLanes d x)
    (hr : ∀ r, calleeSaved r = true → reg d' r = reg d r) : ClaimLanes d' x :=
  ⟨(hr .r13 rfl).trans h.lo, (hr .rbp rfl).trans h.mid, (hr .r15 rfl).trans h.hi⟩

variable [Host] {a : NativeRustcVm.Region} {s : TState} {x : EW} {e : Option EW} {m0 : MachineData} {k : Nat}

theorem lanes_of_load {d d' : MachineData} {ret} {S : SState} (hc : EWAt d.dmem (cAt m0) x)
    (hm : Match (env m0 d [(cAt m0,24)] ret) S d')
    (h0 : S.reg .r13 = some (.load 1 0 8)) (h1 : S.reg .rbp = some (.load 1 8 8))
    (h2 : S.reg .r15 = some (.load 1 16 8)) : ClaimLanes d' x := by
  obtain ⟨h0', h1', h2'⟩ := NativeRustcVm.ewAt_iff.mp hc
  exact ⟨(hm.regs _ _ h0).trans (load_ofMachine (r := 1) (o := 0) rfl (by simpa only [off_zero] using h0')),
    (hm.regs _ _ h1).trans (load_ofMachine (r := 1) (o := 8) rfl h1'),
    (hm.regs _ _ h2).trans (load_ofMachine (r := 1) (o := 16) rfl h2')⟩

/-- A message slice survives changes below the frame, or to a disjoint region. -/
theorem msg_keep (h : RoundPolyPre a s x e m0) {d d' : DataMem} {R : BitVec 64 → Prop}
    (hs : NativeRustcVm.SameOutside d d' R) {o n : Nat} (hon : o + n ≤ M)
    (hR : ∀ q, R q → ¬ NativeRustcVm.InRange (off (msgAt m0) o) n q) :
    ∀ j < n, d'.get? (off (msgAt m0) o + BitVec.ofNat 64 j) = d.get? (off (msgAt m0) o + BitVec.ofNat 64 j) := by
  have hn := NativeRustcVm.NoWrap.sub (msgOk h).2.1 hon
  intro j hj
  exact hs _ fun hq ↦ hR _ hq (NativeRustcVm.inRange_add hj (by
    change (off (msgAt m0) o).toNat + n ≤ 2 ^ 64 at hn; omega))

theorem stack_not_msg (h : RoundPolyPre a s x e m0) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (stackBelow m0 N) N q) : ¬ NativeRustcVm.InRange (msgAt m0) M q :=
  NativeRustcVm.Apart.not_inRange (Apart.symm' (msgOk h).2.2.2.2.1) (ctx_of h).noWrap_stack (msgOk h).2.1
    (inRange_mono hq (by omega))

theorem msg_apart (h : RoundPolyPre a s x e m0) {i j n l : Nat}
    (hij : i + n ≤ j ∨ j + l ≤ i)
    (hio : i < M) (hjo : j < M) : Apart (off (msgAt m0) i) n (off (msgAt m0) j) l := by
  have hn : (msgAt m0).toNat + M ≤ 2 ^ 64 := (msgOk h).2.1
  unfold Apart
  rw [toNat_off (by omega), toNat_off (by omega)]
  omega

omit [Host] in
theorem ew_keep {d d' : DataMem} {p : BitVec 64} {v : EW} (h : EWAt d p v)
    (hh : ∀ j < 24, d'.get? (p + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j)) : EWAt d' p v :=
  fun j hj ↦ (hh j (by rwa [NativeRustcVm.length_ewBytes] at hj)).trans (h j hj)

theorem pure_tstate (h : RoundPolyPre a s x e m0) {d d' : DataMem} {si : TState} {R : BitVec 64 → Prop}
    (ht : TStateAt d (tAt m0) a si) (hk : Kept d d') (hs : NativeRustcVm.SameOutside d d' R)
    (hR : ∀ q, R q → NativeRustcVm.InRange (stackBelow m0 N) N q ∨ NativeRustcVm.InRange (msgAt m0) M q) :
    TStateAt d' (tAt m0) a si :=
  ht.frame hk (fun q hq ↦ (hR q hq).elim (ctx_of h).stack_not_t ((ctx_of h).out_not_t (msgOk h))) hs

/-- Sum the tail into local offset `16`. The message and the tape are untouched by this call. -/
theorem callSum (h : RoundPolyPre a s x e m0) (hsum : SumSpec) {st : MachineState} {next : Int64}
    (hf : RF m0 0 st.data) (hpc : st.pc = Labels.label NativeRustcVmX64.Vm.SumE.entryLabel ∧ retOf st.data = next)
    {o : Nat} {xs : Array EW} (ho : o < M) (hon : o + 24 * xs.size ≤ M)
    (hd : reg st.data .rdi = off (fb m0) 16) (hi : reg st.data .rsi = off (msgAt m0) o)
    (hn : (reg st.data .rdx).toNat = xs.size) (hx : EWsAt st.data.dmem (off (msgAt m0) o) xs.toList)
    {Q : MachineState → Prop}
    (cont : ∀ d, RF m0 8 d → EWAt d.dmem (off (fb m0) 16) (sumE xs) →
      (∀ r, calleeSaved r = true → reg d r = reg st.data r) →
      Kept st.data.dmem d.dmem → NativeRustcVm.SameOutside st.data.dmem d.dmem
        (NativeRustcVm.InRange (stackBelow m0 N) N) → Eventually (step1 Host.exe) Q ⟨d, next⟩) :
    Eventually (step1 Host.exe) Q st := by
  have c := ctx_of h
  have hat := at_call h hf
  have hle : F + sumEStack ≤ N := by native_decide
  have hO := c.outOk_frame hat hle (o := 16) (n := 24) (by native_decide) (by native_decide)
  have hI := sub_out (c.outOk hat hle (msgOk h)) hon ho
  have pre : SumEPre st.data := by
    have hon' : o + 24 * xs.size ≤ 120 := hon
    refine ⟨c.stackOk hat hle, by rw [hn]; omega, ?_, ?_, ?_⟩
    · unfold SliceOk; rw [hi, hn]; exact ⟨⟨hI.1, hI.2.1⟩, hI.2.2.2.2.1⟩
    · unfold EWResultOk; rw [hd]; exact ⟨⟨hO.1, hO.2.1⟩, hO.2.2.2.2.1⟩
    · unfold EWResultApart; rw [hi, hd, hn]
      exact Apart.symm' (c.apart_of_stack
        (sub_apart (msgOk h).2.1 (msgOk h).2.2.2.2.1 hon ho) (o := 16) (k := 24) (by native_decide))
  refine Fr.call h.1 F_le (c := 0) (lo := 16) (len := 24) (by native_decide) hle
    (fun p hp ↦ let hb := call_slots p hp; ⟨hb.1, by omega, hb.2.2⟩) (by native_decide)
    (fun _ ↦ outs_not_frame h) (X := NativeRustcVm.InRange (off (fb m0) 16) 24) (fun _ hq ↦ .inr hq)
    hsum hf hpc pre (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq' ↦ by
      rw [hd] at hq'; exact hq'.elim .inr .inl, hq.2.2⟩) fun d hd' hq hso hcs ↦ ?_
  have hc := hq.1
  have hxs := NativeRustcVm.ewsOf_of_ewsAt hx
  rw [Array.length_toList] at hxs
  unfold slice at hc
  rw [hd, hi, hn, hxs, Array.toArray_toList] at hc
  refine cont d hd' hc hcs hq.2.2.2 (NativeRustcVm.SameOutside.mono hso fun _ hq' ↦ ?_)
  exact hq'.elim (fun hq' ↦ (c.inRange_callee hat hle hq').1)
    (fun hq' ↦ c.inRange_frame (inRange_of_off (c.noWrap_frame.mono (by decide : F ≤ F + 8))
      (o := 16) (l := 24) (by native_decide) hq'))

/-- The last block XORs the local coefficient into the saved claim limbs and stores one EW. -/
theorem writeCoeff (hp : Placed code k) (h : RoundPolyPre a s x e m0) {st : MachineState}
    (hf : RF m0 8 st.data) (hb : reg st.data .rbx = msgAt m0) (hc : ClaimLanes st.data x)
    {v : EW} {o j : Nat} (ho : o + 24 ≤ M)
    (hv : EWAt st.data.dmem (off (fb m0) j) v) {ds : List Directive} {oo : Nat} {S : SState}
    (hin : ds.IsInfixAt code oo) (hne : ds ≠ []) (hpc : st.pc = Host.addrOf (k + oo))
    (hr : exec ds msgS = some (S, .jump label_6)) (hmid : MidOk F 8 slots S = true)
    (hw : msgWrites S 0 o (o + 24))
    (hrx : S.reg .rax = some (.bin .merge .W8 (.reg .rax) (.lit 1)))
    (hwv : storesEW S o (xorAt j .r13) (xorAt (j+8) .rbp) (xorAt (j+16) .r15))
    {Q : MachineState → Prop}
    (cont : ∀ st', RF m0 8 st'.data → st'.pc = Labels.label label_6 → OkAl st'.data true →
      EWAt st'.data.dmem (off (msgAt m0) o) (x + v) →
      Kept st.data.dmem st'.data.dmem → NativeRustcVm.SameOutside st.data.dmem st'.data.dmem
        (NativeRustcVm.InRange (off (msgAt m0) o) 24) → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  refine block h hf (hin.trans hp.1 hne) hr (wf_msg h hf) (match_area (by native_decide) hf hb) hmid hpc
    (R := NativeRustcVm.InRange (off (msgAt m0) o) 24) ?_
    (fun _ hq ↦ .inr (.inl (inRange_of_off (msgOk h).2.1 ho hq))) fun d hd hm hs hpc' ↦ ?_
  · intro q hq
    have hwf := wf_msg h hf (ret := (Host.addrOf (k + oo + ds.length)).toBitVec)
    obtain ⟨w, hw', b, n, hb, j', hlo, hhi, rfl⟩ := written_off hwf hq
    rcases hw w hw' with ⟨_, hh⟩ | ⟨hr, hl, hh⟩
    · omega
    · rw [hr] at hb
      cases hb
      have hn : (msgAt m0).toNat + 120 ≤ 2 ^ 64 := (msgOk h).2.1
      have hlen : o + 24 ≤ 120 := ho
      have hj' : j' < 120 := by omega
      have heo : (off (msgAt m0) o).toNat = (msgAt m0).toNat + o := toNat_off (by omega)
      rw [NativeRustcVmX64.Bus.Gkr.inRange_toNat (by rw [heo]; omega), heo, toNat_off (by omega : (msgAt m0).toNat + j' < 2 ^ 64)]
      omega
  · have hal : OkAl d.data true := by
      unfold OkAl boolRet
      rw [show reg d.data .rax = _ from hm.regs _ _ hrx]
      exact merge_one_mod _
    obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp hv
    rw [off_add] at h1 h2
    let rs := [(fb m0, F+8), (msgAt m0, M)]
    let ret := (Host.addrOf (k + oo + ds.length)).toBitVec
    have e0 := load_ofMachine (m := st.data) (rs := rs) (vs := fun _ ↦ 0) (ret := ret) (r := 0) (o := j) rfl h0
    have e1 := load_ofMachine (m := st.data) (rs := rs) (vs := fun _ ↦ 0) (ret := ret) (r := 0) (o := j+8) rfl h1
    have e2 := load_ofMachine (m := st.data) (rs := rs) (vs := fun _ ↦ 0) (ret := ret) (r := 0) (o := j+16) rfl h2
    have he := ewAt_of_writes hm (r := 1) (o := o) rfl ho hwv.1 hwv.2.1 hwv.2.2
    have hval : ewArg ((xorAt j .r13).eval (env m0 st.data [(msgAt m0,M)] (Host.addrOf (k + oo + ds.length)).toBitVec))
        ((xorAt (j+8) .rbp).eval (env m0 st.data [(msgAt m0,M)] (Host.addrOf (k + oo + ds.length)).toBitVec))
        ((xorAt (j+16) .r15).eval (env m0 st.data [(msgAt m0,M)] (Host.addrOf (k + oo + ds.length)).toBitVec)) = x + v := by
      simp only [xorAt, Sym.eval, BinOp.apply, low_W64]
      change ewArg (reg st.data .r13 ^^^ _) (reg st.data .rbp ^^^ _) (reg st.data .r15 ^^^ _) = x + v
      rw [hc.lo, hc.mid, hc.hi, e0, e1, e2]
      cases x; cases v; rfl
    rw [hval] at he
    exact cont d hd hpc' hal he (hm.kept (wf_msg h hf)) hs

/-- The post-read equality path computes `claim + e * sum tail` and writes the constant. -/
theorem some_finish {v : EW} (hp : Placed code k) (h : RoundPolyPre a s x (some v) m0)
    (hsum : SumSpec) (hmul : MulSpec) {st : MachineState} (hf : RF m0 8 st.data)
    (hpc : st.pc = Host.addrOf (k + b3Offset))
    (rbx : reg st.data .rbx = msgAt m0) (r15 : reg st.data .r15 = cAt m0)
    (r12 : reg st.data .r12 = eAt m0) (rbp : reg st.data .rbp = off (msgAt m0) 24)
    (r14 : (reg st.data .r14).toNat = cnt m0 - 1)
    {xs : Array EW} {sf : TState} (hr : (readScalars (cnt m0 - 1)).run s = some (xs, sf))
    (ht : TStateAt st.data.dmem (tAt m0) a sf) (hx : EWsAt st.data.dmem (off (msgAt m0) 24) xs.toList) :
    Eventually (step1 Host.exe) (Goal m0 a s x (some v)) st := by
  have c := ctx_of h
  have hsz := readScalars_size hr
  have hsize := count_hi h
  have hon : 24 + 24 * xs.size ≤ M := by change _ ≤ 120; omega
  have hkeep {d d' : DataMem} (hs : NativeRustcVm.SameOutside d d'
      (NativeRustcVm.InRange (stackBelow m0 N) N)) :=
    msg_keep h hs hon fun _ hq hq' ↦ stack_not_msg h hq (inRange_of_off (msgOk h).2.1 hon hq')
  obtain ⟨hmid, hw, hregs⟩ := after_eq run_b3 ▸ ok_b3
  have hcf := claimOk h
  have hwf := wf_area h hf.frame.kept hcf.1.mapped hcf.2.1 hcf.2.2.1
    (ret := (Host.addrOf (k + b3Offset + b3.length)).toBitVec)
  refine block h hf (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hwf
    (match_area (by native_decide) hf r15) hmid hpc
    (fun q hq ↦ written_fb h.1 F_le (fun w hw' ↦ let hb := hw w hw'; ⟨hb.1, le_trans hb.2 (by native_decide)⟩) hq)
    (fun _ hq ↦ .inl hq) fun st1 hf1 hm hs hpc1 ↦ ?_
  have hc := lanes_of_load (claim_kept h hf) hm (hregs (.r13, .load 1 0 8) (by simp))
    (hregs (.rbp, .load 1 8 8) (by simp)) (hregs (.r15, .load 1 16 8) (by simp))
  have e1di : reg st1.data .rdi = off (fb m0) 16 :=
    (hm.regs _ _ (hregs (.rdi, .ptr 0 16) (by simp))).trans (eval_ptr0 16)
  have e1si : reg st1.data .rsi = off (msgAt m0) 24 :=
    (hm.regs _ _ (hregs (.rsi, .reg .rbp) (by simp))).trans rbp
  have e1dx : (reg st1.data .rdx).toNat = xs.size :=
    (congrArg BitVec.toNat (show reg st1.data .rdx = reg st.data .r14 from
      hm.regs _ _ (hregs (.rdx, .reg .r14) (by simp)))).trans (r14.trans hsz.symm)
  have e1r12 : reg st1.data .r12 = off (eAt m0) 8 := by
    rw [show reg st1.data .r12 = _ from hm.regs _ _ (hregs (.r12, .bin .add .W64 (.lit 8) (.reg .r12)) (by simp)),
      eval_add, eval_lit, BitVec.add_comm]
    exact congrArg (· + 8#64) r12
  have e1rbx : reg st1.data .rbx = msgAt m0 := (hm.regs _ _ (hregs (.rbx, .reg .rbx) (by simp [keep]))).trans rbx
  have hs₁ := NativeRustcVm.SameOutside.mono hs (fun _ ↦ c.inRange_frame)
  have ht1 := pure_tstate h ht (hm.kept hwf) hs₁ fun _ hq ↦ .inl hq
  have hx1 := ewsAt_congr hx fun j hj ↦ hkeep hs₁ j (by simpa using hj)
  refine callSum h hsum hf1 hpc1 (by native_decide) hon e1di e1si e1dx hx1 fun d2 hf2 hsum2 hcs2 hk2 hs2 ↦ ?_
  have ht2 := pure_tstate h ht1 hk2 hs2 fun _ hq ↦ .inl hq
  have hx2 := ewsAt_congr hx1 fun j hj ↦ hkeep hs2 j (by simpa using hj)
  obtain ⟨hmid4, hw4, hregs4⟩ := after_eq run_b4 ▸ ok_b4
  refine local_block h hf2 (st := ⟨d2, _⟩) (b4_in_code.trans hp.1 (by simp [b4])) run_b4 hmid4
    (fun w hw' ↦ let hb := hw4 w hw'; ⟨hb.1, le_trans hb.2 (by native_decide)⟩) rfl fun st3 hf3 hm3 hs3 hpc3 ↦ ?_
  have e3di : reg st3.data .rdi = off (fb m0) 48 :=
    (hm3.regs _ _ (hregs4 (.rdi, .ptr 0 48) (by simp))).trans (eval_ptr0 48)
  have e3si : reg st3.data .rsi = off (eAt m0) 8 :=
    (hm3.regs _ _ (hregs4 (.rsi, .reg .r12) (by simp))).trans ((hcs2 .r12 rfl).trans e1r12)
  have e3dx : reg st3.data .rdx = off (fb m0) 16 :=
    (hm3.regs _ _ (hregs4 (.rdx, .ptr 0 16) (by simp))).trans (eval_ptr0 16)
  have hc2 := hc.keep hcs2
  have hc3 : ClaimLanes st3.data x :=
    ⟨(hm3.regs _ _ (hregs4 (.r13, .reg .r13) (by simp [keep]))).trans hc2.lo,
      (hm3.regs _ _ (hregs4 (.rbp, .reg .rbp) (by simp [keep]))).trans hc2.mid,
      (hm3.regs _ _ (hregs4 (.r15, .reg .r15) (by simp [keep]))).trans hc2.hi⟩
  have hB3 : reg st3.data .rbx = msgAt m0 :=
    (hm3.regs _ _ (hregs4 (.rbx, .reg .rbx) (by simp [keep]))).trans ((hcs2 .rbx rfl).trans e1rbx)
  have hv := e_kept h hf3
  have hsum3 : EWAt st3.data.dmem (off (fb m0) 16) (sumE xs) :=
    NativeRustcVmX64.Arrays.bytesAt_keep hm3 (r := 0) (o := 16) rfl
      (by rw [NativeRustcVm.length_ewBytes]; native_decide)
      (by rw [NativeRustcVm.length_ewBytes]; native_decide) hsum2
  have hle : F + ewMulStack ≤ N := by native_decide
  have hat := at_call h hf3
  have hpre : EWMulPre st3.data := by
    have hO := c.outOk_frame hat hle (o := 48) (n := 24) (by native_decide) (by native_decide)
    have hI := c.outOk_frame hat hle (o := 16) (n := 24) (by native_decide) (by native_decide)
    have hE := optionOk h
    refine ⟨c.stackOk hat hle, ?_, ?_, ?_⟩
    · rw [e3di]; exact ⟨hO.1, hO.2.1, hO.2.2.2.2.1⟩
    · rw [e3si]
      exact ⟨hv.mapped, NativeRustcVm.NoWrap.sub hE.2.1 (by native_decide),
        c.apart hat hle (sub_apart hE.2.1 hE.2.2.1 (o := 8) (k := 24) (by native_decide) (by native_decide))⟩
    · rw [e3dx]; exact ⟨hI.1, hI.2.1, hI.2.2.2.2.1⟩
  have hwf3 := wf_frame h hf2 (ret := (Host.addrOf (k + b4Offset + b4.length)).toBitVec)
  have hs₃ := NativeRustcVm.SameOutside.mono hs3 (fun _ ↦ c.inRange_frame)
  have ht3 := pure_tstate h ht2 (hm3.kept hwf3) hs₃ fun _ hq ↦ .inl hq
  have hx3 := ewsAt_congr hx2 fun j hj ↦ hkeep hs₃ j (by simpa using hj)
  refine Fr.call h.1 F_le (c := 0) (lo := 48) (len := 24) (by native_decide) hle
    (fun p hp ↦ let hb := call_slots p hp; ⟨hb.1, by omega, hb.2.2⟩) (by native_decide)
    (fun _ ↦ outs_not_frame h) (X := NativeRustcVm.InRange (off (fb m0) 48) 24) (fun _ hq ↦ .inr hq)
    hmul hf3 hpc3 hpre (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun _ hq' ↦ by
      rw [e3di] at hq'; exact hq'.elim .inr .inl, hq.2.2⟩) fun d4 hf4 hm4 hs4 hcs4 ↦ ?_
  have hv4 := hm4.1
  rw [e3di, e3si, e3dx, NativeRustcVm.ewOf_of_ewAt hv, NativeRustcVm.ewOf_of_ewAt hsum3] at hv4
  have hs₄ := NativeRustcVm.SameOutside.mono hs4 fun _ hq ↦ hq.elim
    (fun hq ↦ (c.inRange_callee hat hle hq).1)
    (fun hq ↦ c.inRange_frame (inRange_of_off (c.noWrap_frame.mono (by decide : F ≤ F+8))
      (o := 48) (l := 24) (by native_decide) hq))
  have ht4 := pure_tstate h ht3 hm4.2.2.2 hs₄ fun _ hq ↦ .inl hq
  have hx4 := ewsAt_congr hx3 fun j hj ↦ hkeep hs₄ j (by simpa using hj)
  obtain ⟨hm5, hw5, hr5, hwv⟩ := after_eq run_b5 ▸ ok_b5
  refine writeCoeff hp h (st := ⟨d4, _⟩) hf4 ((hcs4 .rbx rfl).trans hB3) (hc3.keep hcs4)
    (by native_decide) hv4 b5_in_code (by native_decide) rfl run_b5 hm5 hw5
    (hr5 (.rax, .bin .merge .W8 (.reg .rax) (.lit 1)) (by simp)) hwv
    fun st5 hf5 hp5 ha5 hc5 hk5 hs5 ↦ ?_
  have hres : result m0 s x (some v) = some (#[x + v * sumE xs] ++ xs, sf) := by
    unfold result
    rw [roundPoly_some_run, hr]; rfl
  have hx5 := ewsAt_congr hx4 fun j hj ↦ msg_keep h hs5 hon (fun _ hq ↦
    NativeRustcVm.Apart.not_inRange (msg_apart h (i := 0) (n := 24) (j := 24) (l := 24 * xs.size)
      (Or.inl (by native_decide)) (by native_decide) (by native_decide))
      (NativeRustcVm.NoWrap.sub (msgOk h).2.1 (o := 0) (m := 24) (by native_decide))
      (NativeRustcVm.NoWrap.sub (msgOk h).2.1 hon) hq) j (by simpa using hj)
  have ht5 := pure_tstate h ht4 hk5 hs5 fun _ hq ↦ .inr
    (inRange_of_off (msgOk h).2.1 (o := 0) (l := 24) (by native_decide) hq)
  refine finish hp h hf5 hp5 (by rw [hres]; exact ha5) ?_ ?_
  · intro ys su hq
    rw [hres] at hq
    cases hq
    rw [Array.toList_append, NativeRustcVm.ewsAt_append]
    rw [off_zero] at hc5
    exact ⟨NativeRustcVm.ewsAt_singleton.mpr hc5, hx5⟩
  · intro ys su hq
    rw [hres] at hq
    cases hq
    exact ht5

end
end NativeRustcVmX64.Sumcheck.RoundPoly
