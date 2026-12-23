module

public import NativeRustcVmArm.Sumcheck.ClimbLevel.Inv

/-!
# `climb_level`'s calls and ends (AArch64)

`call_hash`: `hash_pair` from the frame, its output at `80`, its arguments 32 bytes each apart from
its stack (`ArgOk`: in the frame, `argOk_frame`, or a node's digest, `argOk_node`). `call_back`:
`back_digest`, its output at `40`. Each keeps `Mem0`, with the `TState` `back_digest` leaves.
`finish`: `b17`, X1 = X19 and the epilogue.
-/

namespace NativeRustcVmArm.Sumcheck.ClimbLevel

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TStateClimbLevel
open NativeRustcVmArm.Transcript NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Transcript.ClimbLevel

@[expose] public section

/-- An argument of `hash_pair`: a digest at `x`, apart from the stack below the frame. -/
def ArgOk (m0 : MachineData) (d : MachineData) (x : BitVec 64) (D : LeanVM.Protocol.Digest256) :
    Prop :=
  NativeRustcVm.WordsAt d.dmem x D.toList ∧ NativeRustcVm.NoWrap x 32 ∧
    NativeRustcVm.Apart x 32 (stackBelow m0 climbLevelStack) 704

end

public section

variable {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState} {ns : List NodeW}

theorem length_digest (D : LeanVM.Protocol.Digest256) :
    (D.toList.flatMap NativeRustcVm.wordBytes).length = 32 := by
  rw [length_flatMap_wordBytes]; simp

theorem argOk_frame (g : Geo m0) {d : MachineData} {o : Nat} (ho' : o + 32 ≤ 208)
    {D : LeanVM.Protocol.Digest256}
    (h : NativeRustcVm.WordsAt d.dmem (off (fb m0) o) D.toList) : ArgOk m0 d (off (fb m0) o) D := by
  refine ⟨h, g.noWrap (by omega), ?_⟩
  have := g.le
  unfold NativeRustcVm.Apart
  rw [g.offN (by omega), g.stk]
  omega

theorem argOk_node [Labels] (A : Areas m0 a ns.length) {d : MachineData} {i : Nat}
    (hi : i < ns.length) (h : NodeAt d.dmem (off m0.regs.X1.toBitVec (40 * i)) ns[i]) :
    ArgOk m0 d (off m0.regs.X1.toBitVec (40 * i + 8)) ns[i].digest := by
  have hnw := A.nnw
  have ho : (off m0.regs.X1.toBitVec (40 * i + 8)).toNat =
      m0.regs.X1.toBitVec.toNat + (40 * i + 8) := toNat_off (by omega)
  refine ⟨by rw [← off_off]; exact h.2, by unfold NativeRustcVm.NoWrap; omega, ?_⟩
  have := A.nS
  unfold NativeRustcVm.Apart at this ⊢
  rw [ho]
  rw [N_eq] at this ⊢
  omega

variable [Host] {k : Nat}

/-- **`hash_pair`** from the frame, its output at `80`. -/
theorem call_hash
    (hhp : Spec (Labels.label NativeRustcVmArm.Vm.HashPair.entryLabel) HashPairPre HashPairPost)
    (hpre : ClimbLevelPre a s ns m0) {ps : List NodeW} {s' : TState} {st : MachineState}
    {env : Env} {nx : Int64} (hpc : PcOk env (.call NativeRustcVmArm.Vm.HashPair.entryLabel) nx st)
    (h : Mem0 m0 a ps s' st.data) (hx0 : st.data.regs.X0.toBitVec = off (fb m0) 80)
    {L R : LeanVM.Protocol.Digest256} (hL : ArgOk m0 st.data st.data.regs.X1.toBitVec L)
    (hR : ArgOk m0 st.data st.data.regs.X2.toBitVec R) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = nx → Mem0 m0 a ps s' st'.data →
      NativeRustcVm.WordsAt st'.data.dmem (off (fb m0) 80) (hashPair L R).toList →
      Saved st.data st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have g := geo hpre.1
  have A := areas hpre
  obtain ⟨hst, hrc, -, htok, -⟩ := hpre
  have hf := h.frame
  have hn : climbLevelStack ≤ m0.regs.SP.toNat := hst.2.1
  have hspN : st.data.regs.SP.toNat = m0.regs.SP.toNat - 208 := by
    rw [← UInt64.toNat_toBitVec, hf.sp, frameBase_toNat hn (by native_decide)]
  have hcs : stackBelow st.data hashPairStack = stackBelow m0 climbLevelStack := by
    have := stackBelow_frame (n := climbLevelStack) hf.sp hn (by native_decide)
    exact this
  have hrcOut : ∀ q, Out m0 q → ¬ NativeRustcVm.InRange rcAddr 192 q := by
    rintro q (hq | hq | hq) hr
    · exact not_inRange_of_apart (Apart.symm' A.xR) hrc.2.1 A.xnw hr hq
    · exact not_inRange_of_apart (Apart.symm' A.tR) hrc.2.1 A.tnw hr hq
    · exact not_inRange_of_apart hrc.2.2 hrc.2.1 (by rw [N_eq]; exact g.snw) hr hq
  have hfm : Mapped st.data.dmem (fb m0) 208 :=
    Mapped.keeps (frame_mapped (F := 208) hst (by native_decide)) hf.kept
  have hargs : ∀ {x : BitVec 64} {D : LeanVM.Protocol.Digest256}, ArgOk m0 st.data x D →
      Mapped st.data.dmem x 32 ∧ NativeRustcVm.NoWrap x 32 ∧
        NativeRustcVm.Apart x 32 (stackBelow st.data hashPairStack) hashPairStack :=
    fun ⟨hw, hnw, hap⟩ ↦ ⟨by have := hw.mapped; simp only [Vector.length_toList] at this; exact this, hnw,
      by rw [hcs, hashPairStack_eq]; exact hap⟩
  have hpre' : HashPairPre st.data := by
    unfold HashPairPre
    obtain ⟨hLm, hLn, hLa⟩ := hargs hL
    obtain ⟨hRm, hRn, hRa⟩ := hargs hR
    rw [hx0]
    refine ⟨stackOk_callee hst hf.kept hf.sp (by native_decide) (by native_decide) (by native_decide),
      RcAt.callee hrc (rc_keep h.same hrcOut) hn (by native_decide) hspN (by native_decide), hLm, hLn, hRm, hRn,
      mapped_off hfm (by omega), g.noWrap (by omega), hLa, hRa, ?_, ?_⟩
    · rw [hcs, hashPairStack_eq]
      have := g.le
      unfold NativeRustcArm.Apart
      rw [g.offN (by omega), g.stk]
      omega
    · have h3 := hrc.2.2
      have := g.le
      unfold NativeRustcArm.Apart at h3 ⊢
      rw [g.offN (by omega)]
      rw [g.stk, N_eq] at h3
      omega
  refine call_then hpc hhp hpre' fun st' hpc' ⟨hpost, hso, hsv⟩ ↦ ?_
  rw [hx0] at hpost hso
  rw [hcs] at hso
  have hsnw : NativeRustcVm.NoWrap (stackBelow m0 climbLevelStack) hashPairStack := by
    unfold NativeRustcVm.NoWrap; rw [g.stk, hashPairStack_eq]; have := g.le; have := g.lt; omega
  have notR : ∀ j, (j < 80 ∨ 112 ≤ j) → j < 208 →
      ¬ (NativeRustcVm.InRange (off (fb m0) 80) 32 (off (fb m0) j) ∨
        NativeRustcVm.InRange (stackBelow m0 climbLevelStack) hashPairStack (off (fb m0) j)) := by
    intro j h1 h2 hq
    have hj := g.offN (o := j) (by omega)
    have h80 := g.offN (o := 80) (by omega)
    have := g.le
    rcases hq with hq | hq
    · rw [inRange_iff' (g.noWrap (by omega)), hj, h80] at hq; omega
    · rw [inRange_iff' hsnw, hj, g.stk, hashPairStack_eq] at hq; omega
  have hRS : ∀ q, (NativeRustcVm.InRange (off (fb m0) 80) 32 q ∨
      NativeRustcVm.InRange (stackBelow m0 climbLevelStack) hashPairStack q) →
      NativeRustcVm.InRange (stackBelow m0 climbLevelStack) climbLevelStack q := by
    rintro q (hq | hq)
    · exact g.in_stack (by omega) hq
    · exact inRange_mono hq (by native_decide)
  have hm : Mem0 m0 a ps s' st'.data := by
    refine ⟨Frame.call_slots hf hsv hso
        (fun p hp i hi ↦ notR _ (Or.inr (by have := slots_ge p hp; omega))
          (by have := slots_le p hp; omega)),
      (hsv.1 .X21 rfl).trans h.x21, (hsv.1 .X22 rfl).trans h.x22, (hsv.1 .X23 rfl).trans h.x23,
      by rw [show st'.data.regs.X24 = st.data.regs.X24 from hsv.1 .X24 rfl]; exact h.x24,
      (hsv.1 .X26 rfl).trans h.x26, h.cap,
      nodesAt_keep h.out hso fun j hj hq ↦ ?_,
      h.ts.frame hsv.2.2 (fun q hq ↦ ⟨fun ht ↦ ?_, fun ha ↦ ?_⟩) hso,
      fun q hq ↦ (hso q fun h' ↦ hq (Or.inr (Or.inr (hRS q h')))).trans (h.same q hq),
      by rw [show st'.data.regs.X19 = st.data.regs.X19 from hsv.1 .X19 rfl]; exact h.x19,
      by rw [show st'.data.regs.X25 = st.data.regs.X25 from hsv.1 .X25 rfl]; exact h.x25⟩
    · have hj' : j < 9040 := by have := h.cap; unfold queryCap at this; omega
      exact not_inRange_of_apart A.xS A.xnw (by rw [N_eq]; exact g.snw)
        (NativeRustcVm.inRange_add hj' (by omega)) (hRS _ hq)
    · exact not_inRange_of_apart A.tS A.tnw (by rw [N_eq]; exact g.snw) ht (hRS _ hq)
    · exact not_inRange_of_apart A.aS A.anw (by rw [N_eq]; exact g.snw) ha (hRS _ hq)
  exact cont st' hpc' hm (hpost L R hL.1 hR.1) hsv


/-- **`back_digest`** from the frame, its output at `40`. -/
theorem call_back
    (hbd : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.TStateBackDigest.entryLabel)
      (BackDigestPre a s) (BackDigestPost a s))
    (hpre : ClimbLevelPre a s ns m0) {ps : List NodeW} {s' : TState} {st : MachineState}
    {env : Env} {nx : Int64}
    (hpc : PcOk env (.call NativeRustcVmArm.Vm.TStateBackDigest.entryLabel) nx st)
    (h : Mem0 m0 a ps s' st.data) (hx0 : st.data.regs.X0.toBitVec = off (fb m0) 40)
    (hx1 : st.data.regs.X1.toBitVec = m0.regs.X0.toBitVec) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = nx → Frame m0 208 slots st'.data →
      OptDigestAt st'.data.dmem (off (fb m0) 40) ((backDigest.run s').map (·.1)) →
      (∀ x s'', backDigest.run s' = some (x, s'') → Mem0 m0 a ps s'' st'.data) →
      NativeRustcVm.SameOutside m0.dmem st'.data.dmem (Out m0) → Saved st.data st'.data →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have g := geo hpre.1
  have A := areas hpre
  have hst := hpre.1
  have hrc := hpre.2.1
  have htok := hpre.2.2.2.1
  have hf := h.frame
  have hn : climbLevelStack ≤ m0.regs.SP.toNat := hst.2.1
  have hp : BackDigestPre a s' st.data := by
    unfold BackDigestPre
    rw [hx1, hx0]
    exact ⟨stackOk_callee hst hf.kept hf.sp (by native_decide) (by native_decide) (by native_decide), h.ts,
      TStateOk.callee htok hf.sp hn (by native_decide) (by native_decide),
      OutOk.frame hst (by native_decide) (by native_decide) hf.sp hf.kept (by native_decide) htok hrc⟩
  refine call_then hpc (hbd a s') hp fun st' hpc' ⟨hopt, hnext, hso, hsv⟩ ↦ ?_
  rw [hx0] at hopt hso
  rw [hx1] at hnext hso
  have hbs : ∀ q, NativeRustcVm.InRange (stackBelow st.data backDigestStack) backDigestStack q →
      NativeRustcVm.InRange (stackBelow m0 climbLevelStack) climbLevelStack q ∧
        ¬ NativeRustcVm.InRange (fb m0) 208 q :=
    fun q hq ↦ inRange_callee hf.sp hn (by native_decide) (by native_decide) hq
  have notR : ∀ j, (j < 40 ∨ 80 ≤ j) → j < 208 →
      ¬ (NativeRustcVm.InRange (off (fb m0) 40) 40 (off (fb m0) j) ∨
        NativeRustcVm.InRange m0.regs.X0.toBitVec tstateBytes (off (fb m0) j) ∨
        NativeRustcVm.InRange (stackBelow st.data backDigestStack) backDigestStack
          (off (fb m0) j)) := by
    rintro j h1 h2 (hq | hq | hq)
    · have hj := g.offN (o := j) (by omega)
      have h40 := g.offN (o := 40) (by omega)
      rw [inRange_iff' (g.noWrap (by omega)), hj, h40] at hq; omega
    · exact (A.t_frame g (inRange_off_self (by omega) (by omega))).1 hq
    · exact (hbs _ hq).2 (inRange_off_self (by omega) (by omega))
  have hRO : ∀ q, (NativeRustcVm.InRange (off (fb m0) 40) 40 q ∨
      NativeRustcVm.InRange m0.regs.X0.toBitVec tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow st.data backDigestStack) backDigestStack q) → Out m0 q := by
    rintro q (hq | hq | hq)
    · exact Or.inr (Or.inr (g.in_stack (by omega) hq))
    · exact Or.inr (Or.inl hq)
    · exact Or.inr (Or.inr (hbs q hq).1)
  have hf' : Frame m0 208 slots st'.data :=
    Frame.call_slots hf hsv hso
      (fun p hp i hi ↦ notR _ (Or.inr (by have := slots_ge p hp; omega))
        (by have := slots_le p hp; omega))
  have hsame : NativeRustcVm.SameOutside m0.dmem st'.data.dmem (Out m0) :=
    fun q hq ↦ (hso q fun h' ↦ hq (hRO q h')).trans (h.same q hq)
  refine cont st' hpc' hf' hopt (fun x s'' hr ↦ ⟨hf',
    (hsv.1 .X21 rfl).trans h.x21, (hsv.1 .X22 rfl).trans h.x22, (hsv.1 .X23 rfl).trans h.x23,
    by rw [show st'.data.regs.X24 = st.data.regs.X24 from hsv.1 .X24 rfl]; exact h.x24,
    (hsv.1 .X26 rfl).trans h.x26, h.cap,
    nodesAt_keep h.out hso fun j hj hq ↦ ?_, hnext x s'' hr, hsame,
    by rw [show st'.data.regs.X19 = st.data.regs.X19 from hsv.1 .X19 rfl]; exact h.x19,
    by rw [show st'.data.regs.X25 = st.data.regs.X25 from hsv.1 .X25 rfl]; exact h.x25⟩)
    hsame hsv
  have hj' : j < 9040 := by have := h.cap; unfold queryCap at this; omega
  have hin := NativeRustcVm.inRange_add (a := m0.regs.X3.toBitVec) hj' (by omega)
  rcases hq with hq | hq | hq
  · exact not_inRange_of_apart A.xS A.xnw (by rw [N_eq]; exact g.snw) hin
      (g.in_stack (by omega) hq)
  · exact not_inRange_of_apart A.xT A.xnw A.tnw hin hq
  · exact not_inRange_of_apart A.xS A.xnw (by rw [N_eq]; exact g.snw) hin (hbs _ hq).1

omit [Host] in
/-- The frame's environment alone is well formed. -/
theorem wf0 (hst : StackOk m0 climbLevelStack) {d : MachineData} (hf : Frame m0 208 slots d) :
    (frameEnv m0 d 208 []).WF :=
  Env.wf_of ⟨⟨Mapped.keeps (frame_mapped (F := 208) hst (by native_decide)) hf.kept,
    frame_noWrap (m := m0) (F := 208) (by have := hst.2.1; rw [N_eq] at this; omega)⟩, trivial⟩
    (List.pairwise_singleton _ _)

omit [Host] in
/-- `frS` describes the frame. -/
theorem match_frS [Labels] (hst : StackOk m0 climbLevelStack) {d : MachineData}
    (hf : Frame m0 208 slots d) : Match (frameEnv m0 d 208 []) frS d :=
  match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hst (by native_decide) (by native_decide), trivial⟩
    (by rw [hf.sp]; exact (eval_ptr rfl).symm) trivial trivial trivial trivial

/-- **The end** (`b17`): X1 = X19, the epilogue, from a state `S` of the frame's environment. -/
theorem finish (hp : Placed code k) (hst : StackOk m0 climbLevelStack) {d : MachineData}
    (hf : Frame m0 208 slots d) {S S' : SState} {v w : Sym}
    (hx : exec b17 S = some (S', .ret)) (hE : EndOk S' v w) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b17Offset))
    (hm : Match (frameEnv m0 d 208 []) S st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧
      st'.data.regs.X0.toBitVec = v.eval (frameEnv m0 d 208 []) ∧
      st'.data.regs.X1.toBitVec = w.eval (frameEnv m0 d 208 []) ∧
      st'.data.dmem = d.dmem ∧ Saved m0 st'.data) st := by
  obtain ⟨hepi, hmem, hx0, hx1⟩ := hE
  have hwf := wf0 hst hf
  refine exec_at (infix_of b17_in_code (by simp [b17]) hp) hx hwf hpc hm fun st' hm' hpc' => ?_
  obtain ⟨hsv, hsl⟩ := Frame.epilogue hf hwf hm' hepi
  have hx30 : st'.data.regs.X30 = m0.regs.X30 := hsl (120, .X30) (by simp [slots])
  exact .done _ ⟨by simp only [PcOk] at hpc'; rw [hpc']; simp only [retOf, hx30],
    hm'.regs .X0 _ hx0, hm'.regs .X1 _ hx1, hm'.dmem_eq hwf hmem, hsv⟩

end

end NativeRustcVmArm.Sumcheck.ClimbLevel
