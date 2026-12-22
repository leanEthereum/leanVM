module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Exit
public import NativeRustcVmX64.Sumcheck.Common
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names

/-! Read the product into its zeroed frame buffer and branch on the read's verdict. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open NativeRustcVmX64.Sumcheck (Ctx At testAl_eq)
open NativeRustcVm.Transcript (tstateBytes TStateAt off)
open LeanVM.Protocol.Verifier (productBits)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData}

/-- The layer's first read leaves these arguments and the product live at `b3`. -/
structure ProductRead (m0 : MachineData) (a : NativeRustcVm.Region) (p : Array EW)
    (s : TState) (d : MachineData) : Prop where
  frame : Body m0 (wFront m0) 8 d
  tape : TStateAt d.dmem (tA m0) a s
  product : NativeRustcVm.EWsAt d.dmem (off (stackBelow m0 frameBytes) 2744) p.toList
  scratch : NativeRustcVm.WordAt d.dmem (off (stackBelow m0 frameBytes) 112)
    (UInt64.ofBitVec (sA m0))
  claim : reg d .r14 = cA m0
  step : reg d .rbp = reg m0 .rdx
  log : reg d .r12 = reg m0 .rsi
  tapeReg : reg d .r13 = tA m0

omit [Host] in
/-- The pre-check writes are a subregion of the layer's complete footprint. -/
theorem wFront_outs (g : Geo m0) : ∀ q, wFront m0 q → outs m0 q := by
  intro q h
  rcases h with h | h
  · exact .inl h
  · right; right
    change InRange (lA m0) 124416 q
    have hl := g.lN
    have he : (off (sA m0) NativeRustcVm.KeccakGkr.eqOff).toNat = (sA m0).toNat + 161280 := g.sa (by native_decide)
    have hs := g.hs
    rw [Sym.inRange_iff (by rw [he]; omega), he] at h
    rw [Sym.inRange_iff (by omega), hl]
    omega

omit [Host] in
private theorem localIn (g : Geo m0) {j n : Nat} {q : BitVec 64}
    (hj : 8 ≤ j) (hn : j + n ≤ 3872)
    (h : InRange (off (stackBelow m0 frameBytes) j) n q) :
    InRange (off (stackBelow m0 frameBytes) 8) 3864 q := by
  have j' := g.fa (o := j) (by omega)
  have i' := g.fa (o := 8) (by native_decide)
  have ht := g.top; have hN := g.hN
  rw [Sym.inRange_iff (by rw [j']; omega), j'] at h
  rw [Sym.inRange_iff (by rw [i']; omega), i']
  omega

omit [Host] in
private theorem localMiss (g : Geo m0) {j n l : Nat} (hj : j + n ≤ 3872) (hl : l < 3928)
    (hap : l < j ∨ j + n ≤ l) :
    ¬InRange (off (stackBelow m0 frameBytes) j) n (off (stackBelow m0 frameBytes) l) := by
  have j' := g.fa (o := j) (by omega)
  have l' := g.fa hl
  have ht := g.top; have hN := g.hN
  rw [Sym.inRange_iff (by rw [j']; omega), j', l']
  omega

/-- A zeroing call with its destination above the outgoing return slot. -/
theorem localMemsetPre (h : VerifyLayerPre a s c m0) {W : BitVec 64 → Prop}
    (hW : ∀ q, W q → outs m0 q) {d : MachineData} (hb : Body m0 W 0 d) {j n : Nat}
    (hdi : reg d .rdi = off (stackBelow m0 frameBytes) j) (hdx : (reg d .rdx).toNat = n)
    (hj : 8 ≤ j) (hn : j + n ≤ 3872) : MemsetPre d := by
  have cx : Ctx m0 (tA m0) a verifyLayerStack 3920 := ctx h (by native_decide)
  have ha := hb.at_ h hW (by native_decide)
  have hEnd : j + n ≤ 3920 := by omega
  have hOut : OutOk d (tA m0) a (off (stackBelow m0 frameBytes) j) n 0 :=
    cx.outOk_frame ha (by native_decide) hj hEnd
  simp only [MemsetPre, hdi, hdx]
  refine ⟨cx.stackOk ha (by native_decide), hOut.1, hOut.2.1, ?_⟩
  have ha' := hOut.2.2.2.2.1
  simpa [stackBelow] using ha'

private theorem initialTape (h : VerifyLayerPre a s c m0) {o : Nat} {d : MachineData}
    (hb : Body m0 (fun _ ↦ False) o d) : TStateAt d.dmem (tA m0) a s := by
  have cx : Ctx m0 (tA m0) a verifyLayerStack 3920 := ctx h (by native_decide)
  exact (pre_ts h).frame hb.fr.kept (fun q hq ↦ (hq.elim (fun hq ↦ cx.stack_not_t hq) False.elim)) hb.same

omit [Host] in
private theorem emptyBodyToFront {o : Nat} {d : MachineData} (hb : Body m0 (fun _ ↦ False) o d) :
    Body m0 (wFront m0) o d := ⟨hb.fr, fun _ hq ↦ hb.same _ fun h ↦ h.elim (.inl · |> hq) False.elim⟩

private theorem startAt {st : MachineState} {pc : Int64} {R : MachineState → Prop}
    (e : st.pc = pc) (h : Eventually (step1 Host.exe) R ⟨st.data, pc⟩) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, p⟩ := st
  cases e
  exact h

/-- From the entry to the projection's register setup. -/
theorem front (hp : Placed code k)
    (hms : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hrs : Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hpre : VerifyLayerPre a s c m0)
    (hcont : ∀ p s1 d, (readScalars productBits).run s = some (p, s1) →
      ProductRead m0 a p s1 d →
      Eventually (step1 Host.exe) (Goal a s c m0) ⟨d, Host.addrOf (k + b3Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m0) ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  let E₀ := envB m0 m0 [(gotAddr "memset", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have g := geo_of hpre
  have hS := pre_stack hpre
  have hWo := wFront_outs g
  have hG := (pre_got hpre).1 "memset" (by simp)
  have hwf₀ : E₀.WF := frame_wf (frame_ok hS fun _ hp ↦ hp)
    (fun p hp ↦ by simp only [List.mem_singleton] at hp; subst p
                   exact ⟨(pre_got hpre).mapped (by simp), hG.2.1⟩)
    (List.pairwise_pair.mpr (apart_frame hG.2.2.1 hS.1 (by decide : frameBytes ≤ verifyLayerStack)).symm)
  have hm₀ : Match E₀ (gotS frameBytes "memset") m0 := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨match_rsp, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      simpa [E₀, Sym.eval, Env.base, frameEnv] using (pre_got hpre).byte (by simp : "memset" ∈ _) hi
  refine exec_then (blk hp b0_in_code (by native_decide)) e0 hwf₀ (fun _ _ ↦ rfl) hm₀ fun st₀ hm₀' hpc₀ ↦ ?_
  have hb₀ : Body m0 (fun _ ↦ False) 0 st₀.data :=
    ⟨Frame.of_prologue Frame.entry hwf₀ hm₀' (by native_decide) slots_le slots_cs,
      fun q hq ↦ hm₀'.get?_mem0 hwf₀ fun hw ↦ hq (written_chg g (by native_decide)
          (hex0 (by native_decide)) hw)⟩
  have hdi₀ : reg st₀.data .rdi = off (stackBelow m0 frameBytes) 2744 :=
    (hm₀'.regs .rdi _ rfl).trans (eval_ptr0 2744)
  have hdx₀ : (reg st₀.data .rdx).toNat = 1128 := congrArg BitVec.toNat (hm₀'.regs .rdx _ rfl)
  have hscratch₀ : NativeRustcVm.WordAt st₀.data.dmem (off (stackBelow m0 frameBytes) 112)
      (UInt64.ofBitVec (sA m0)) :=
    NativeRustcVmX64.Sumcheck.wordAt_written (r := 0) (o := 112) (sz := 3928) (v := .reg .r8)
      hm₀' rfl (by native_decide) (by native_decide) rfl
  refine call_then hpc₀ hms (localMemsetPre hpre (fun _ h ↦ h.elim) hb₀ hdi₀ hdx₀ (by native_decide) (by native_decide))
    fun st₁ hpc₁ hsp₁ hp₁ ↦ ?_
  obtain ⟨_, _, hW₁, hs₁⟩ := hp₁
  simp only [hdi₀, hdx₀] at hW₁
  have hW₁' : SameOutside st₀.data.dmem st₁.data.dmem
      (fun q ↦ InRange (stackBelow st₀.data 0) 0 q ∨ InRange (off (stackBelow m0 frameBytes) 2744) 1128 q) :=
    NativeRustcVm.SameOutside.mono hW₁ fun _ hq ↦ .inr hq
  have hb₁ := Body.call g (W := fun _ ↦ False) (fun _ h ↦ h.elim) hb₀ (by native_decide) hs₁ hsp₁
    (Sk := 0) (by native_decide) hW₁' fun _ hq ↦ .inr (localIn g (by native_decide) (by native_decide) hq)
  have hscratch₁ := (frSame_call g hb₀ (by native_decide) hW₁' (o := 112) (n := 8) (by native_decide) (by native_decide)
    (fun _ hq ↦ by
      intro hq'; have hfo := g.fa (o := 112) (by native_decide)
      have hfi := g.fa (o := 2744) (by native_decide)
      have hN := g.hN; have ht := g.top
      rw [Sym.inRange_iff (by rw [hfi]; omega), hfi] at hq
      rw [Sym.inRange_iff (by rw [hfo]; omega), hfo] at hq'
      omega)).word hscratch₀ (by native_decide)
  refine startAt (e := hpc₁.trans (by rw [Nat.add_assoc])) ?_
  let E₁ := envB m0 st₁.data [] (fun _ ↦ 0) (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have hwf₁ : E₁.WF := wf0 hS hb₁
  have hm₁ : Match E₁ bodyS st₁.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb₁.rsp, trivial⟩ trivial trivial trivial
  refine Body.blk (o' := 0) g hb₁ hwf₁ (blk hp b1_in_code (by native_decide)) e1 (fun _ _ ↦ rfl) hm₁
    (by native_decide) (hex0 (by native_decide)) fun st₂ hm₂ hpc₂ hb₂ _ ↦ ?_
  have hdi₂ : reg st₂.data .rdi = tA m0 :=
    (hm₂.regs .rdi _ rfl).trans ((hs₁.1 .r13 rfl).trans (hm₀'.regs .r13 _ rfl))
  have hsi₂ : reg st₂.data .rsi = off (stackBelow m0 frameBytes) 2744 :=
    (hm₂.regs .rsi _ rfl).trans ((hs₁.1 .r15 rfl).trans ((hm₀'.regs .r15 _ rfl).trans (eval_ptr0 2744)))
  have hdx₂ : (reg st₂.data .rdx).toNat = productBits := congrArg BitVec.toNat (hm₂.regs .rdx _ rfl)
  have cx : Ctx m0 (tA m0) a verifyLayerStack 3920 := ctx hpre (by native_decide)
  have hat := hb₂.at_ hpre (fun _ h ↦ h.elim) (by native_decide)
  have pre₂ : ReadScalarsPre a s st₂.data := by
    simp only [ReadScalarsPre, hdi₂, hsi₂, hdx₂]
    refine ⟨cx.stackOk hat (by native_decide), cx.rcAt hat (by native_decide), initialTape hpre hb₂,
      cx.tstateOk hat (by native_decide), cx.outOk_frame hat (by native_decide) (by native_decide) (by native_decide), ?_⟩
    refine (hb₂.got hpre (fun _ h ↦ h.elim) (by native_decide) (by native_decide) ?_).symbols (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact ⟨_, by simp, le_rfl, le_rfl⟩
    · exact ⟨_, by simp, le_rfl, le_rfl⟩
    · refine ⟨(stackBelow m0 verifyLayerStack, verifyLayerStack + 8), by simp, ?_, ?_⟩
      all_goals
        have hN := g.hN
        have hh := g.fa (o := 2744) (by native_decide)
        simp only [stack_eq, show productBits = 47 from rfl]
        rw [show stackBelow m0 5240 = stackBelow m0 verifyLayerStack by rw [stack_eq], g.sbN, hh]
        omega
    · exact ⟨_, by simp, le_rfl, le_rfl⟩
  refine call_then hpc₂ hrs pre₂ fun st₃ hpc₃ hsp₃ hp₃ ↦ ?_
  obtain ⟨hok, hprod, hnext, hW₃, hs₃⟩ := hp₃
  simp only [hdi₂, hsi₂, hdx₂] at hok hprod hnext hW₃
  have hW₃' : SameOutside st₂.data.dmem st₃.data.dmem (fun q ↦
      InRange (stackBelow st₂.data readScalarsStack) readScalarsStack q ∨
        InRange (off (stackBelow m0 frameBytes) 2744) 1128 q ∨ InRange (tA m0) tstateBytes q) :=
    NativeRustcVm.SameOutside.mono hW₃ fun _ hq ↦ hq.elim (.inr ∘ .inl) (fun h ↦ h.elim (.inr ∘ .inr) .inl)
  have hb₃ : Body m0 (wFront m0) 8 st₃.data :=
    Body.call g hWo (emptyBodyToFront hb₂) (by native_decide) hs₃ hsp₃ (by native_decide) hW₃'
      fun _ hq ↦ hq.elim (fun h ↦ .inr (localIn g (by native_decide) (by native_decide) h)) (fun h ↦ .inl (.inl h))
  refine startAt (e := hpc₃.trans (by rw [Nat.add_assoc])) ?_
  have hwf₃ := wf0 hS hb₃ (vars := fun _ ↦ 0) (ret := 0)
  have hm₃ : Match (envB m0 st₃.data [] (fun _ ↦ 0) 0) bodyS st₃.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb₃.rsp, trivial⟩ trivial trivial trivial
  refine Body.blk (o' := 8) g hb₃ hwf₃ (blk hp b2_in_code (by native_decide)) e2 nofun hm₃
    (by native_decide) (hex0 (by native_decide)) fun st₄ hm₄ hpc₄ hb₄ _ ↦ ?_
  have htest : (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)).eval
      (envB m0 st₃.data [] (fun _ ↦ 0) 0) = !((readScalars productBits).run s).isSome := by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
    rw [testAl_eq]
    unfold OkAl at hok
    rw [show (st₃.data.regs.get64 .rax).toNat % 256 = _ from hok]
    cases ((readScalars productBits).run s).isSome <;> rfl
  simp only [PcOk, htest] at hpc₄
  have hreg : ∀ r, calleeSaved r = true → reg st₄.data r = reg st₀.data r := fun r hr ↦
    (hm₄.regs r (.reg r) (by cases r <;> first | rfl | exact absurd hr (by native_decide))).trans
      ((hs₃.1 r hr).trans ((hm₂.regs r (.reg r)
        (by cases r <;> first | rfl | exact absurd hr (by native_decide))).trans (hs₁.1 r hr)))
  cases hr : (readScalars productBits).run s with
  | none =>
    simp only [hr, Option.isSome_none, Bool.not_false, ↓reduceIte] at hpc₄
    refine startAt (hpc₄.trans (lbl hp b80_in_code rfl)) (exit40 hp hpre hWo hb₄ ?_ ?_)
    · rw [hreg .rbx rfl, show reg st₀.data .rbx = 0 from hm₀'.regs .rbx _ rfl,
        runL, run_rest, hr]; rfl
    · rw [runL, run_rest, hr]
      intro _ _ he; cases he
  | some ps =>
    obtain ⟨p, s1⟩ := ps
    simp only [hr, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc₄
    have hmem₄ := hm₄.dmem_eq hwf₃ rfl
    have hscratch₂ := (frSame_blk hwf₁ hm₂ (by native_decide) (o := 112) (n := 8)
      (by native_decide) (by native_decide)).word hscratch₁ (by native_decide)
    have hscratch₃ := (frSame_call g hb₂ (by native_decide) hW₃' (o := 112) (n := 8) (by native_decide) (by native_decide)
      (fun q hq ↦ by
        intro hq'; have hfo := g.fa (o := 112) (by native_decide)
        have hfi := g.fa (o := 2744) (by native_decide)
        have hN := g.hN; have ht := g.top; have hts := g.hts
        rw [Sym.inRange_iff (by rw [hfo]; omega), hfo] at hq'
        rcases hq with hq | hq
        · rw [Sym.inRange_iff (by rw [hfi]; omega), hfi] at hq
          omega
        · change InRange (tA m0) 728 q at hq
          rw [Sym.inRange_iff g.ht] at hq
          omega)).word hscratch₂ (by native_decide)
    refine startAt (hpc₄.trans (by rw [Nat.add_assoc]; rfl)) (hcont p s1 _ hr ?_)
    refine ⟨hb₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmem₄]; exact hnext p s1 hr
    · rw [hmem₄]; exact hprod p s1 hr
    · rw [hmem₄]; exact hscratch₃
    · exact (hreg .r14 rfl).trans (hm₀'.regs .r14 _ rfl)
    · exact (hreg .rbp rfl).trans (hm₀'.regs .rbp _ rfl)
    · exact (hreg .r12 rfl).trans (hm₀'.regs .r12 _ rfl)
    · exact (hreg .r13 rfl).trans (hm₀'.regs .r13 _ rfl)

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
