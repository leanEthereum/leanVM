module

public import NativeRustcVmX64.Sumcheck.ClimbLevel.Inv
public meta import NativeRustcVmX64.Spec.Sumcheck

/-!
# `climb_level`'s calls and ends (x86-64)

`call_hash`: `hash_pair` from the frame (RSP at its base), its output at `72`, its arguments
32 bytes each apart from its stack (`ArgOk`: in the frame from `8`, `argOk_frame`, or a node's
digest, `argOk_node`). `call_back`: `back_digest`, its output at `104`. Each keeps `Mem0`, with
the `TState` `back_digest` leaves. `finish`: `b18`, RDX = R13 and the epilogue.
-/

namespace NativeRustcVmX64.Sumcheck.ClimbLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateClimbLevel
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVm.Transcript NativeVm.Model
open NativeRustcVm.Transcript.ClimbLevel

@[expose] public section

/-- An argument of `hash_pair`: a digest at `x`, apart from the stack below the frame's return
address slot. -/
def ArgOk (m0 : MachineData) (d : MachineData) (x : BitVec 64) (D : LeanVM.Protocol.Digest256) :
    Prop :=
  NativeRustcVm.WordsAt d.dmem x D.toList ∧ NativeRustcVm.NoWrap x 32 ∧
    NativeRustcVm.Apart x 32 (stackBelow m0 climbLevelStack) (784 + 8)

end

public section

variable {m0 : MachineData} {a : NativeRustcVm.Region} {s : TState} {ns : List NodeW}

theorem length_digest (D : LeanVM.Protocol.Digest256) :
    (D.toList.flatMap NativeRustcVm.wordBytes).length = 32 := by
  rw [length_flatMap_wordBytes]; simp

/-- A digest in the frame from `8`. -/
theorem argOk_frame (g : Geo m0) {d : MachineData} {o : Nat} (ho : 8 ≤ o) (ho' : o + 32 ≤ 192)
    {D : LeanVM.Protocol.Digest256}
    (h : NativeRustcVm.WordsAt d.dmem (off (fb m0) o) D.toList) : ArgOk m0 d (off (fb m0) o) D := by
  refine ⟨h, g.noWrap (by omega) (by omega), ?_⟩
  have := g.le
  unfold NativeRustcVm.Apart
  rw [g.offN (by omega), g.stk]
  omega

/-- Node `i`'s digest. -/
theorem argOk_node [Labels] (A : Areas m0 a ns.length) {d : MachineData} {i : Nat}
    (hi : i < ns.length) (h : NodeAt d.dmem (off (reg m0 .rsi) (40 * i)) ns[i]) :
    ArgOk m0 d (off (reg m0 .rsi) (40 * i + 8)) ns[i].digest := by
  have hnw := A.nnw
  have ho : (off (reg m0 .rsi) (40 * i + 8)).toNat = (reg m0 .rsi).toNat + (40 * i + 8) :=
    toNat_off (by omega)
  refine ⟨by rw [← off_off]; exact h.2, by unfold NativeRustcVm.NoWrap; omega, ?_⟩
  have := A.nS
  unfold NativeRustcVm.Apart at this ⊢
  rw [ho]
  rw [N_eq] at this ⊢
  omega

/-- The frame's bytes from `o` below its return address are in the stack. -/
theorem Geo.in_stack (g : Geo m0) {o l : Nat} (h : o + l ≤ 192) (ho : o < 192) {q : BitVec 64}
    (hq : NativeRustcVm.InRange (off (fb m0) o) l q) :
    NativeRustcVm.InRange (stackBelow m0 climbLevelStack) climbLevelStack q := by
  have := g.le
  rw [inRange_iff' (g.noWrap (by omega) (by omega)), g.offN (by omega)] at hq
  rw [inRange_iff' (by rw [N_eq]; exact g.snw.mono (by omega)), g.stk, N_eq]
  omega

variable [Host] {k : Nat}

/-- **`hash_pair`** from the frame, its output at `72`. -/
theorem call_hash
    (hhp : Spec (Labels.label NativeRustcVmX64.Vm.HashPair.entryLabel) HashPairPre HashPairPost)
    (hpre : ClimbLevelPre a s ns m0) {ps : List NodeW} {s' : TState} {st : MachineState}
    {env : Env} {nx : Int64} (hpc : PcOk env (.call NativeRustcVmX64.Vm.HashPair.entryLabel) nx st)
    (h : Mem0 m0 a ps s' 0 st.data) (hdi : reg st.data .rdi = off (fb m0) 72)
    {L R : LeanVM.Protocol.Digest256} (hL : ArgOk m0 st.data (reg st.data .rsi) L)
    (hR : ArgOk m0 st.data (reg st.data .rdx) R) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = nx → Mem0 m0 a ps s' 8 st'.data →
      NativeRustcVm.WordsAt st'.data.dmem (off (fb m0) 72) (hashPair L R).toList →
      Saved st.data st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have g := geo hpre.1
  have A := areas hpre
  obtain ⟨hst, hrc, -, htok, -, -, -, -, -, -, -, -, hgot⟩ := hpre
  have hf := h.frame
  have hsp : rspOf st.data = fb m0 := by rw [hf.sp, off_zero]
  have hcs : stackBelow st.data hashPairStack = stackBelow m0 climbLevelStack := by
    rw [stackBelow_callee hsp (by rw [hashPairStack_eq]; have := g.le; omega)]; rfl
  have hrcOut : ∀ q, Out m0 q → ¬ NativeRustcVm.InRange rcAddr 192 q := by
    rintro q (hq | hq | hq) hr
    · exact not_inRange_of_apart (Apart.symm' A.xR) hrc.2.1 A.xnw hr hq
    · exact not_inRange_of_apart (Apart.symm' A.tR) hrc.2.1 A.tnw hr hq
    · exact not_inRange_of_apart hrc.2.2 hrc.2.1 (noWrap_stackBelow hst) hr
        (inRange_mono hq (by omega))
  have hargs : ∀ {x : BitVec 64} {D : LeanVM.Protocol.Digest256}, ArgOk m0 st.data x D →
      NativeRustcVm.Mapped st.data.dmem x 32 ∧ NativeRustcVm.NoWrap x 32 ∧
        NativeRustcVm.Apart x 32 (stackBelow st.data hashPairStack) (hashPairStack + 8) :=
    fun ⟨hw, hnw, hap⟩ ↦ ⟨by have := hw.mapped; simpa using this, hnw,
      by rw [hcs, hashPairStack_eq]; exact hap⟩
  have hfm : NativeRustcVm.Mapped st.data.dmem (fb m0) 200 :=
    Mapped.keeps (frame_mapped hst (F := 192) (by native_decide)) hf.kept
  have hpre' : HashPairPre st.data := by
    unfold HashPairPre
    obtain ⟨hLm, hLn, hLa⟩ := hargs hL
    obtain ⟨hRm, hRn, hRa⟩ := hargs hR
    rw [hdi]
    refine ⟨stackOk_callee hst hf.kept hsp (by native_decide),
      RcAt.callee hrc (rc_keep h.same hrcOut) hsp hst.1 (by native_decide), hLm, hLn, hRm, hRn,
      mapped_off hfm (by omega), g.noWrap (by omega) (by omega), hLa, hRa, ?_,
      Apart.symm' (g.apart_frame hrc.2.2 (o := 72) (k := 32) (by omega) (by omega)), ?_⟩
    · rw [hcs, hashPairStack_eq]
      have := g.le
      unfold NativeRustcX64.Apart
      rw [g.offN (by omega), g.stk]
      omega
    · refine got_callee hgot (got_keep hgot hst
        (writes := [(reg m0 .rdi, tstateBytes), (reg m0 .rcx, nodeBytes * queryCap)])
        (by simp) (by
          intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact A.tnw
          · exact A.xnw)
        (SameOutside.mono h.same fun q hq ↦ by
          rcases hq with hq | hq | hq
          · exact Or.inl ⟨(reg m0 .rcx, nodeBytes * queryCap),
              List.mem_cons_of_mem _ (List.mem_singleton_self _), hq⟩
          · exact Or.inl ⟨(reg m0 .rdi, tstateBytes), List.mem_cons_self .., hq⟩
          · exact Or.inr hq)) hsp hst.1 (by native_decide) ?_
      intro l hl b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact got_apart_frame hgot hst hl (ob := 72) (len := 32) (by native_decide) (by native_decide)
      · exact (hgot.1 l hl).2.2.2 (rcAddr, 192) (by simp)
  refine call_then hpc hhp hpre' fun st' hpc' hrsp' ⟨hpost, hso, hsv⟩ ↦ ?_
  rw [hdi] at hpost hso
  rw [hcs] at hso
  have hsnw : NativeRustcVm.NoWrap (stackBelow m0 climbLevelStack) hashPairStack := by
    unfold NativeRustcVm.NoWrap; rw [g.stk, hashPairStack_eq]; have := g.le; have := g.lt; omega
  have notR : ∀ j, (j < 72 ∨ 104 ≤ j) → j < 200 →
      ¬ (NativeRustcVm.InRange (off (fb m0) 72) 32 (off (fb m0) j) ∨
        NativeRustcVm.InRange (stackBelow m0 climbLevelStack) hashPairStack (off (fb m0) j)) := by
    intro j h1 h2 hq
    have hj := g.offN (o := j) (by omega)
    have h72 := g.offN (o := 72) (by omega)
    have := g.le
    rcases hq with hq | hq
    · rw [inRange_iff' (g.noWrap (by omega) (by omega)), hj, h72] at hq; omega
    · rw [inRange_iff' hsnw, hj, g.stk, hashPairStack_eq] at hq; omega
  have hRS : ∀ q, (NativeRustcVm.InRange (off (fb m0) 72) 32 q ∨
      NativeRustcVm.InRange (stackBelow m0 climbLevelStack) hashPairStack q) →
      NativeRustcVm.InRange (stackBelow m0 climbLevelStack) climbLevelStack q := by
    rintro q (hq | hq)
    · exact g.in_stack (by omega) (by omega) hq
    · exact inRange_mono hq (by native_decide)
  have hword : ∀ {o : Nat} {w : UInt64}, 48 ≤ o → o + 8 ≤ 72 →
      NativeRustcVm.WordAt st.data.dmem (off (fb m0) o) w →
      NativeRustcVm.WordAt st'.data.dmem (off (fb m0) o) w := fun h1 h2 hw ↦
    NativeRustcVm.BytesAt.of_sameOutside hw hso fun i hi ↦ by
      rw [off_add]; exact notR _ (Or.inl (by have : i < 8 := hi; omega)) (by have : i < 8 := hi; omega)
  have hm : Mem0 m0 a ps s' 8 st'.data := by
    refine ⟨Frame.call_slots hf hsv hrsp' hso
        (fun p hp i hi ↦ notR _ (Or.inr (by have := slots_ge p hp; omega))
          (by have := slots_le p hp; omega))
        (fun j hj ↦ notR _ (Or.inr (by omega)) (by omega)),
      hword (by omega) (by omega) h.wt, hword (by omega) (by omega) h.wn,
      hword (by omega) (by omega) h.wv, h.cap,
      nodesAt_keep h.out hso fun j hj hq ↦ ?_,
      h.ts.frame hsv.2 (fun q hq ↦ ⟨fun ht ↦ ?_, fun ha ↦ ?_⟩) hso,
      fun q hq ↦ (hso q fun h' ↦ hq (Or.inr (Or.inr (hRS q h')))).trans (h.same q hq),
      (hsv.1 .r13 rfl).trans h.r13, (hsv.1 .r14 rfl).trans h.r14⟩
    · have hj' : j < 9040 := by have := h.cap; unfold queryCap at this; omega
      exact not_inRange_of_apart A.xS A.xnw g.snw (NativeRustcVm.inRange_add hj' (by omega))
        (inRange_mono (hRS _ hq) (by omega))
    · exact not_inRange_of_apart A.tS A.tnw g.snw ht (inRange_mono (hRS _ hq) (by omega))
    · exact not_inRange_of_apart A.aS A.anw g.snw ha (inRange_mono (hRS _ hq) (by omega))
  exact cont st' hpc' hm (hpost L R hL.1 hR.1) hsv


/-- **`back_digest`** from the frame, its output at `104`. -/
theorem call_back
    (hbd : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateBackDigest.entryLabel)
      (BackDigestPre a s) (BackDigestPost a s))
    (hpre : ClimbLevelPre a s ns m0) {ps : List NodeW} {s' : TState} {st : MachineState}
    {env : Env} {nx : Int64}
    (hpc : PcOk env (.call NativeRustcVmX64.Vm.TStateBackDigest.entryLabel) nx st)
    (h : Mem0 m0 a ps s' 0 st.data) (hdi : reg st.data .rdi = off (fb m0) 104)
    (hsi : reg st.data .rsi = reg m0 .rdi) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = nx → Frame m0 192 slots 8 st'.data →
      OptDigestAt st'.data.dmem (off (fb m0) 104) ((backDigest.run s').map (·.1)) →
      (∀ x s'', backDigest.run s' = some (x, s'') → Mem0 m0 a ps s'' 8 st'.data) →
      NativeRustcVm.SameOutside m0.dmem st'.data.dmem (Out m0) → Saved st.data st'.data →
      Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have g := geo hpre.1
  have A := areas hpre
  have hst := hpre.1
  have hrc := hpre.2.1
  have htok := hpre.2.2.2.1
  have hf := h.frame
  have hsp : rspOf st.data = fb m0 := by rw [hf.sp, off_zero]
  have hp : BackDigestPre a s' st.data := by
    unfold BackDigestPre
    rw [hsi, hdi]
    exact ⟨stackOk_callee hst hf.kept hsp (by native_decide), h.ts,
      TStateOk.callee htok hsp hst.1 (by native_decide),
      OutOk.frame hst (by native_decide) hsp hf.kept (by native_decide) (by native_decide) htok hrc⟩
  refine call_then hpc (hbd a s') hp fun st' hpc' hrsp' ⟨hopt, hnext, hso, hsv⟩ ↦ ?_
  rw [hdi] at hopt hso
  rw [hsi] at hnext hso
  have h0 : ∀ q, ¬ NativeRustcVm.InRange (stackBelow st.data backDigestStack) backDigestStack q :=
    fun q hq ↦ by unfold NativeRustcVm.InRange at hq; rw [show backDigestStack = 0 from rfl] at hq; omega
  have notR : ∀ j, (j < 104 ∨ 144 ≤ j) → j < 200 →
      ¬ (NativeRustcVm.InRange (off (fb m0) 104) 40 (off (fb m0) j) ∨
        NativeRustcVm.InRange (reg m0 .rdi) tstateBytes (off (fb m0) j) ∨
        NativeRustcVm.InRange (stackBelow st.data backDigestStack) backDigestStack
          (off (fb m0) j)) := by
    rintro j h1 h2 (hq | hq | hq)
    · have hj := g.offN (o := j) (by omega)
      have h104 := g.offN (o := 104) (by omega)
      rw [inRange_iff' (g.noWrap (by omega) (by omega)), hj, h104] at hq; omega
    · exact (A.t_frame g (inRange_off_self (by omega) (by omega))).1 hq
    · exact h0 _ hq
  have hRO : ∀ q, (NativeRustcVm.InRange (off (fb m0) 104) 40 q ∨
      NativeRustcVm.InRange (reg m0 .rdi) tstateBytes q ∨
      NativeRustcVm.InRange (stackBelow st.data backDigestStack) backDigestStack q) → Out m0 q := by
    rintro q (hq | hq | hq)
    · exact Or.inr (Or.inr (g.in_stack (by omega) (by omega) hq))
    · exact Or.inr (Or.inl hq)
    · exact absurd hq (h0 q)
  have hword : ∀ {o : Nat} {w : UInt64}, 48 ≤ o → o + 8 ≤ 72 →
      NativeRustcVm.WordAt st.data.dmem (off (fb m0) o) w →
      NativeRustcVm.WordAt st'.data.dmem (off (fb m0) o) w := fun h1 h2 hw ↦
    NativeRustcVm.BytesAt.of_sameOutside hw hso fun i hi ↦ by
      rw [off_add]; exact notR _ (Or.inl (by have : i < 8 := hi; omega)) (by have : i < 8 := hi; omega)
  have hf' : Frame m0 192 slots 8 st'.data :=
    Frame.call_slots hf hsv hrsp' hso
      (fun p hp i hi ↦ notR _ (Or.inr (by have := slots_ge p hp; omega))
        (by have := slots_le p hp; omega))
      (fun j hj ↦ notR _ (Or.inr (by omega)) (by omega))
  have hsame : NativeRustcVm.SameOutside m0.dmem st'.data.dmem (Out m0) :=
    fun q hq ↦ (hso q fun h' ↦ hq (hRO q h')).trans (h.same q hq)
  refine cont st' hpc' hf' hopt (fun x s'' hr ↦ ⟨hf', hword (by omega) (by omega) h.wt,
    hword (by omega) (by omega) h.wn, hword (by omega) (by omega) h.wv, h.cap,
    nodesAt_keep h.out hso fun j hj hq ↦ ?_, hnext x s'' hr, hsame,
    (hsv.1 .r13 rfl).trans h.r13, (hsv.1 .r14 rfl).trans h.r14⟩) hsame hsv
  have hj' : j < 9040 := by have := h.cap; unfold queryCap at this; omega
  have hin := NativeRustcVm.inRange_add (a := reg m0 .rcx) hj' (by omega)
  rcases hq with hq | hq | hq
  · exact not_inRange_of_apart A.xS A.xnw g.snw hin
      (inRange_mono (g.in_stack (by omega) (by omega) hq) (by omega))
  · exact not_inRange_of_apart A.xT A.xnw A.tnw hin hq
  · exact h0 _ hq

/-- **The end** (`b18`): RDX = R13, the epilogue, from a state `S` of the frame's environment. -/
theorem finish (hp : Placed code k) (hst : StackOk m0 climbLevelStack) {d : MachineData}
    (hf : Frame m0 192 slots 8 d) {S S' : SState} {v w : Sym}
    (hx : exec b18 S = some (S', .ret (.load 0 192 8))) (hE : EndOk S' v w) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + NativeRustcVmX64.Vm.TStateClimbLevel.b18Offset))
    (hm : Match (frameEnv m0 d 192 [] (fun _ ↦ 0) 0) S st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      reg st'.data .rax = v.eval (frameEnv m0 d 192 [] (fun _ ↦ 0) 0) ∧
      reg st'.data .rdx = w.eval (frameEnv m0 d 192 [] (fun _ ↦ 0) 0) ∧
      st'.data.dmem = d.dmem ∧ Saved m0 st'.data) st := by
  obtain ⟨hepi, hmem, hrax, hrdx⟩ := hE
  have hwf := frame_wf (m0 := m0) (d := d) (F := 192) (rest := []) (vars := fun _ ↦ 0) (ret := 0)
    ⟨Mapped.keeps (frame_mapped hst (by native_decide)) hf.kept, frame_noWrap hst (by native_decide)⟩
    (by simp) (List.pairwise_singleton _ _)
  refine exec_at (infix_of b18_in_code (by simp [b18]) hp) hx hwf nofun hpc hm
    fun st' hm' hpc' => ?_
  obtain ⟨hsv, hrsp⟩ := Frame.epilogue hf hwf hm' hepi
  simp only [PcOk] at hpc'
  exact .done _ ⟨by rw [hpc']; exact hf.load_ret hst (by native_decide), hrsp, hm'.regs .rax _ hrax,
    hm'.regs .rdx _ hrdx, hm'.dmem_eq hwf hmem, hsv⟩

end

end NativeRustcVmX64.Sumcheck.ClimbLevel
