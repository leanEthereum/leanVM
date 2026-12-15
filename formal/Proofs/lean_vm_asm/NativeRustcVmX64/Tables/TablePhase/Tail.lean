module

public import NativeRustcVmX64.Tables.TablePhase.Steps
public import Bridge.NativeRustcVmX64.Code.Vm.TableSumcheck.Names

/-! # `table_phase`: the table sumcheck and the epilogue (x86-64) -/

namespace NativeRustcVmX64.Tables.TablePhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck
open NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Tables NativeRustcVmX64.Vm.TablePhase
open NativeRustcVmX64.Bus.Gkr (Fr)
open NativeRustcVm.Layout (LayoutWAt layoutBytes Same)
open NativeRustcVm.Bus (BusWAt busBytes)
open NativeRustcVm (wordOf EWAt WordAt)

public section

theorem ReadIn.sub {m : MachineData} {x : BitVec 64} {n N : Nat} {ws : List NativeRustcVm.Region}
    (h : ReadIn m x n N ws) {o k : Nat} (hk : o < n) (hok : o + k ≤ n) :
    ReadIn m (x + BitVec.ofNat 64 o) k N ws := by
  obtain ⟨⟨hm, hnw⟩, hst, hws⟩ := h
  unfold NoWrap at hnw
  have e : (x + BitVec.ofNat 64 o).toNat = x.toNat + o := NativeRustcVm.toNat_add_ofNat (by omega)
  refine ⟨⟨fun i hi ↦ ?_, by unfold NoWrap; rw [e]; omega⟩, ?_, fun w hw ↦ ?_⟩
  · rw [NativeRustcVm.addr_add_add]; exact hm _ (by omega)
  · have := hst; unfold OffStack Apart at this ⊢; rw [e]; omega
  · have := hws w hw; unfold Apart at this ⊢; rw [e]; omega

theorem ewsOf_take {d : DataMem} {x : BitVec 64} {xs : List EW} (h : NativeRustcVm.EWsAt d x xs)
    {j : Nat} (hj : j ≤ xs.length) : NativeRustcVm.ewsOf d x j = xs.take j := by
  have := NativeRustcVm.ewsOf_of_ewsAt (h.take j)
  rwa [List.length_take, Nat.min_eq_left hj] at this

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {L : LayoutW} {bus : BusResultW} {m0 : MachineData}

/-- The non-overlap of two local byte ranges. -/
theorem local_apart (h : TablePhasePre a s L bus m0) {i j n k : Nat}
    (hi : i + n ≤ 240) (hj : j + k ≤ 240) (hij : i + n ≤ j ∨ j + k ≤ i) :
    Apart (off (stackBelow m0 240) i) n (off (stackBelow m0 240) j) k := by
  have hn := (ctx h N_ge).noWrap_frame
  change (stackBelow m0 240).toNat + 248 ≤ 2 ^ 64 at hn
  unfold Apart
  rw [toNat_off (by omega), toNat_off (by omega)]
  omega

/-- The callee may read or write a local above its return address. -/
theorem local_out (h : TablePhasePre a s L bus m0) {d : MachineData} (hat : At m0 240 d) {Nc : Nat}
    (hle : 240 + Nc ≤ N) {o n : Nat} (ho : 8 ≤ o) (hon : o + n ≤ 240) :
    OutOk d (reg m0 .rdi) a (off (stackBelow m0 240) o) n Nc :=
  (ctx h N_ge).outOk_frame hat hle ho hon

theorem local_in (h : TablePhasePre a s L bus m0) {d : MachineData} (hat : At m0 240 d) {Nc : Nat}
    (hle : 240 + Nc ≤ N) {o n : Nat} (ho : 8 ≤ o) (hon : o + n ≤ 240) :
    ReadIn d (off (stackBelow m0 240) o) n Nc (wsOf m0) := by
  have hO := local_out h hat hle ho hon
  refine ⟨⟨hO.1, hO.2.1⟩, hO.2.2.2.2.1, fun w hw ↦ ?_⟩
  simp only [wsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact hO.2.2.1
  · exact Apart.symm' ((ctx h N_ge).apart_of_stack (pre_parts h).2.2.2.2.2.1.2.2.2.2.1 hon)

theorem local_keep (h : TablePhasePre a s L bus m0) {d d' : MachineData}
    (hat : At m0 240 d) {Nc : Nat} (hle : 240 + Nc ≤ N) {R : BitVec 64 → Prop}
    (hs : NativeRustcVm.SameOutside d.dmem d'.dmem
      (fun q ↦ NativeRustcVm.InRange (stackBelow d Nc) Nc q ∨ R q)) {o n : Nat} (ho : 8 ≤ o)
    (hon : o + n ≤ 240) (hR : ∀ q, R q → ¬NativeRustcVm.InRange (off (stackBelow m0 240) o) n q) :
    ∀ j < n, d'.dmem.get? (off (stackBelow m0 240) o + BitVec.ofNat 64 j) =
      d.dmem.get? (off (stackBelow m0 240) o + BitVec.ofNat 64 j) := by
  have hO := local_out h hat hle ho hon
  have hnw := noWrap_stackBelow ((ctx h N_ge).stackOk hat hle)
  intro j hj
  refine hs _ fun hq ↦ hq.elim (fun hq ↦ ?_) fun hq ↦ hR _ hq ?_
  · exact NativeRustcVm.Apart.not_inRange_add hO.2.2.2.2.1 hO.2.1 hnw hj (inRange_mono hq (by omega))
  · exact NativeRustcVm.inRange_add hj (by have := hO.2.1; unfold NoWrap at this; omega)

theorem keep_hi {d d' : MachineData} {S : SState} {ret : BitVec 64}
    (hwf : (frameEnv m0 d 240 [] (fun _ ↦ 0) ret).WF)
    (hm : Match (frameEnv m0 d 240 [] (fun _ ↦ 0) ret) S d') (hin : writesIn S = true) {B : Nat}
    (hw : ∀ w ∈ S.mem, w.off + w.n ≤ B) {j : Nat} (hBj : B ≤ j) (hj : j < 248) :
    d'.dmem.get? (off (stackBelow m0 240) j) = d.dmem.get? (off (stackBelow m0 240) j) :=
  hm.get?_mem0 hwf (not_written0 hwf hm hin hj fun w hw' _ ↦ .inl (by have := hw w hw'; omega))

end

variable [Host] {a : NativeRustcVm.Region} {s : TState} {L : LayoutW} {bus : BusResultW}
  {m0 : MachineData} {k : Nat}

theorem tail3 (hp : Placed code k)
    (hsum : ∀ a s heights bus, Spec (Labels.label NativeRustcVmX64.Vm.TableSumcheck.entryLabel)
      (TableSumcheckPre a s heights bus) (TableSumcheckPost a s heights bus))
    (h : TablePhasePre a s L bus m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b3Offset)) (fr : St m0 8 st.data)
    (r12 : reg st.data .r12 = reg m0 .rdi) (r15 : reg st.data .r15 = reg m0 .rsi)
    (rbx : reg st.data .rbx = reg m0 .rdx) (r13 : reg st.data .r13 = off (stackBelow m0 240) 24)
    (r14 : reg st.data .r14 = off (stackBelow m0 240) 72)
    (rbp : reg st.data .rbp = off (stackBelow m0 240) 168)
    (hev : WordAt st.data.dmem (off (stackBelow m0 240) 16) (UInt64.ofBitVec (reg m0 .rcx)))
    (hpw : NativeRustcVm.EWsAt st.data.dmem (off (stackBelow m0 240) 24)
      (powers s.sponge.squeeze.1 5).toList)
    (htg : EWAt st.data.dmem (off (stackBelow m0 240) 168)
      (dot ((powers s.sponge.squeeze.1 5).extract 2 5) bus.totals))
    (hts : TStateAt st.data.dmem (reg m0 .rdi) a { s with sponge := s.sponge.squeeze.2 }) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      TablePhasePost a s L bus m0 st'.data) st := by
  have p := pre_parts h
  have c := ctx h N_ge
  set P := powers s.sponge.squeeze.1 5
  have hP5 : P.size = 5 := size_powers _ _
  let s' : TState := { s with sponge := s.sponge.squeeze.2 }
  obtain ⟨hmid, h0, hw, hregs, hslot⟩ := after_eq run_b3 ▸ ok_b3
  refine blk h fr (b3_in_code.trans hp.1 (by simp [b3])) run_b3 hmid h0 hpc
    fun st1 fr1 hm hs hpc1 ↦ ?_
  have hwf := wfF h fr (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + b3Offset + b3.length)).toBitVec)
  have e1di : reg st1.data .rdi = reg m0 .rdi :=
    (hm.regs _ _ (hregs (.rdi, .reg .r12) (by simp))).trans r12
  have e1si : reg st1.data .rsi = reg m0 .rsi + BitVec.ofNat 64 32 := by
    rw [show reg st1.data .rsi = _ from hm.regs _ _ (hregs (.rsi, .bin .add .W64 (.lit 32) (.reg .r15)) (by simp)),
      NativeRustcVmX64.Arrays.eval_add, NativeRustcVmX64.Arrays.eval_lit, BitVec.add_comm]
    exact congrArg (· + BitVec.ofNat 64 32) r15
  have e1dx : reg st1.data .rdx = reg m0 .rdx :=
    (hm.regs _ _ (hregs (.rdx, .reg .rbx) (by simp))).trans rbx
  have e1cx : reg st1.data .rcx = off (stackBelow m0 240) 24 :=
    (hm.regs _ _ (hregs (.rcx, .reg .r13) (by simp))).trans r13
  have e18 : reg st1.data .r8 = off (stackBelow m0 240) 72 :=
    (hm.regs _ _ (hregs (.r8, .reg .r14) (by simp))).trans r14
  have e19 : reg st1.data .r9 = off (stackBelow m0 240) 168 :=
    (hm.regs _ _ (hregs (.r9, .reg .rbp) (by simp))).trans rbp
  have hsp1 : rspOf st1.data = stackBelow m0 240 := by rw [fr1.frame.sp, off_zero]
  have hsa : stackArg st1.data 0 = reg m0 .rcx := by
    unfold stackArg
    rw [hsp1]
    have he := wordAt_write hm (r := 0) (o := 8) rfl (by omega) hslot
    change (wordOf st1.data.dmem (off (stackBelow m0 240) 8)).toBitVec = _
    rw [NativeRustcVm.wordOf_of_wordAt he, NativeRustcVmX64.Arrays.eval_load,
      NativeRustcVmX64.Arrays.load8_eq, Env.base_eq (b := stackBelow m0 240) (n := 248) rfl,
      Env.ofMachine_mem0, NativeRustcVm.wordOf_of_wordAt hev]
  have hle : 240 + tableSumcheckStack ≤ N := by decide
  have hat : At m0 240 st1.data := at_call h fr1 (o := 0) (by decide)
  have hk := hm.kept hwf
  have hts1 : TStateAt st1.data.dmem (reg m0 .rdi) a s' :=
    tstate_keep h hts hk hs fun _ hq ↦ .inl (frame_in h hq)
  have hloc : ∀ j, 16 ≤ j → j < 248 → st1.data.dmem.get? (off (stackBelow m0 240) j) =
      st.data.dmem.get? (off (stackBelow m0 240) j) :=
    fun _ hj hj' ↦ keep_hi hwf hm (writesIn_of_mid hmid) hw hj hj'
  have hpw1 : NativeRustcVm.EWsAt st1.data.dmem (off (stackBelow m0 240) 24) P.toList :=
    NativeRustcVmX64.Arrays.ewsAt_congr hpw fun j hj ↦ by
      rw [off_add]; exact hloc _ (by omega) (by simp [hP5] at hj; omega)
  have hcp : arrE st1.data (reg st1.data .rcx) 2 = P.extract 0 2 := by
    unfold arrE; rw [e1cx, ewsOf_take hpw1 (by simp [hP5]), extract_take]
  have hfp : arrE st1.data (reg st1.data .r8) 3 = P.extract 2 5 := by
    unfold arrE
    have hd := hpw1.drop 2
    rw [off_add] at hd
    rw [e18, ewsOf_take hd (by simp [hP5]), List.take_of_length_le (by simp [hP5]), extract_drop hP5]
  have htarget : NativeRustcVm.ewOf st1.data.dmem (reg st1.data .r9) = dot (P.extract 2 5) bus.totals := by
    rw [e19]
    apply NativeRustcVm.ewOf_of_ewAt
    intro j hj
    rw [off_add, hloc _ (by omega) (by rw [NativeRustcVm.length_ewBytes] at hj; omega), ← off_add]
    exact htg j hj
  have hrun : (tablePhase L bus).run s = (tableSumcheck L.tableLogHeights bus.forms
      (arrE st1.data (reg st1.data .rcx) 2) (arrE st1.data (reg st1.data .r8) 3) bus.point
      (NativeRustcVm.ewOf st1.data.dmem (reg st1.data .r9))).run s' := by
    rw [hcp, hfp, htarget, tablePhase_run]
  have hL := NativeRustcVm.Tables.LayoutWAt.of_same p.2.2.2.2.2.2.2.2.2.1
    (same_in h fr1 p.2.2.2.2.2.2.2.2.1)
  have hB := NativeRustcVm.Tables.BusWAt.of_same p.2.2.2.2.2.2.2.2.2.2.2
    (same_in h fr1 p.2.2.2.2.2.2.2.2.2.2.1)
  have harg := local_out h hat hle (o := 8) (n := 8) (by decide) (by decide)
  have htargetOut := local_out h hat hle (o := 168) (n := 24) (by decide) (by decide)
  have hevals := p.2.2.2.2.2.1
  have hheights := ReadIn.sub p.2.2.2.2.2.2.2.2.1 (o := 32) (k := 48) (by decide) (by decide)
  have hbus := p.2.2.2.2.2.2.2.2.2.2.1
  -- The by-value target in R9 is mutable. None of the callee's read-only slices alias it.
  have addTarget {x : BitVec 64} {n : Nat}
      (hr : ReadIn st1.data x n tableSumcheckStack (wsOf m0))
      (ha : Apart x n (off (stackBelow m0 240) 168) 24) :
      ReadIn st1.data x n tableSumcheckStack
        (wsOf m0 ++ [⟨off (stackBelow m0 240) 168, 24⟩]) := by
    refine ⟨hr.1, hr.2.1, fun w hw ↦ ?_⟩
    rw [List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact hr.2.2 w hw
    · exact ha
  have hargs : ArgsOk st1.data 1 := by
    refine ⟨by rw [hsp1]; exact harg.1, ?_⟩
    rw [hsp1]
    have hn := c.noWrap_frame
    change (stackBelow m0 240).toNat + 248 ≤ 2 ^ 64 at hn
    omega
  have hpre : TableSumcheckPre a s' L.tableLogHeights bus st1.data := by
    unfold TableSumcheckPre
    rw [e1di, hsa, e1si, e1dx, e1cx, e18, e19, hsp1]
    refine ⟨c.stackOk hat hle, c.rcAt hat hle, rodata_call h fr1 (o := 0) (by decide) hle,
      hargs, hts1, c.tstateOk hat hle, c.outOk hat hle hevals, htargetOut, ?_,
      Apart.symm' harg.2.2.1, c.apart_of_stack hevals.2.2.2.2.1 (o := 8) (k := 8) (by decide),
      local_apart h (by decide) (by decide) (by decide),
      p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, ?_, ?_, hL.heightsAt, ?_, hB, ?_, ?_, ?_⟩
    · exact Apart.symm' (c.apart_of_stack hevals.2.2.2.2.1 (o := 168) (k := 24) (by decide))
    · intro t
      exact Apart.symm' (c.apart_of_stack (p.2.2.1 t).2.2 (by decide))
    · exact addTarget (readIn_call h fr1 (o := 0) (by decide) hle hheights)
        (c.apart_of_stack hheights.2.1 (by decide))
    · exact addTarget (readIn_call h fr1 (o := 0) (by decide) hle hbus)
        (c.apart_of_stack hbus.2.1 (by decide))
    · exact addTarget (local_in h hat hle (by decide) (by decide))
        (local_apart h (by decide) (by decide) (by decide))
    · exact addTarget (local_in h hat hle (by decide) (by decide))
        (local_apart h (by decide) (by decide) (by decide))
    · refine got_call h fr1 (o := 0) (by decide) hle (List.Sublist.refl _) ?_
      intro l hl b hb
      have hg := ((got h).1 l hl).2.2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hg _ (by simp)
      · exact hg _ (by simp)
      · exact hg _ (by simp)
      · exact got_apart_frame (got h) p.1 hl (ob := 8) (len := 8) N_ge (by decide)
      · have hn := p.2.2.2.2.2.2.2.2.1.1.2
        change (reg m0 .rsi).toNat + layoutBytes ≤ 2 ^ 64 at hn
        have hsz : 32 + 48 ≤ layoutBytes := by decide
        have he : (reg m0 .rsi + BitVec.ofNat 64 32).toNat = (reg m0 .rsi).toNat + 32 :=
          NativeRustcVm.toNat_add_ofNat (by omega)
        change Apart (gotAddr l) 8 (reg m0 .rsi + BitVec.ofNat 64 32) 48
        have ha : Apart (gotAddr l) 8 (reg m0 .rsi) layoutBytes := hg (reg m0 .rsi, layoutBytes) (by simp)
        exact Apart.sub ha (by rw [he]; omega) (by rw [he]; omega)
      · exact hg _ (by simp)
      · exact got_apart_frame (got h) p.1 hl (ob := 24) (len := 48) N_ge (by decide)
      · exact got_apart_frame (got h) p.1 hl (ob := 72) (len := 72) N_ge (by decide)
      · exact got_apart_frame (got h) p.1 hl (ob := 168) (len := 24) N_ge (by decide)
      · exact hg _ (by simp)
      · exact hg _ (by simp)
  let X := fun q ↦ outs m0 q ∨ NativeRustcVm.InRange (off (stackBelow m0 240) 168) 24 q
  refine Fr.call p.1 N_ge (c := 0) (lo := 168) (len := 24) (by decide) hle
    call_slots (by decide) (fun _ ↦ outs_not_frame h) (X := X) (fun _ hq ↦ hq)
    (hsum a s' L.tableLogHeights bus) fr1 hpc1 hpre
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.2.2.1 fun _ hq' ↦ by
      rw [e1di, hsa, e19] at hq'
      rcases hq' with ht | he | hc | hs
      · exact .inr (.inl (.inl ht))
      · exact .inr (.inl (.inr he))
      · exact .inr (.inr hc)
      · exact .inl hs,
      hq.2.2.2.2⟩) fun m2 fr2 hq _ _ ↦ ?_
  obtain ⟨q0, q1, q2, -, -⟩ := hq
  rw [← hrun] at q0 q1 q2
  rw [hsa] at q1
  rw [e1di] at q2
  exact exit4 hp h (st := ⟨m2, _⟩) rfl fr2 q0 q1 q2

end

end NativeRustcVmX64.Tables.TablePhase
