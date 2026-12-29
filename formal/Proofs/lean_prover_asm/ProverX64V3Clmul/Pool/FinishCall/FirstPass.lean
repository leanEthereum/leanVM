module

public import ProverX64V3Clmul.Pool.FinishCall.FixSite

/-!
# The first pass of `finish` in the pinned `segments::run` (x86-64)

`FinG.first_pass`: from `L567` (directive `3625`) the pinned code reaches a stop entry, or `L608` (`3847`) with `FixOut`: the state after the fixups
that `append_call_of_passes` takes. Two paths:
- two tasks and two threads or more: the pool's dispatch (`pool_pass`, under `ClaimDrains`);
- else the trampoline in place on the range `0 … nT` (`pass_inline`); without a segment the code calls nothing.

`FinPre` and `FixPre` are INPUT facts about `L567`'s memory, not a proved real entry.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Trace (apart_of_not_inRange)
open ProverX64V3Clmul.Pool.FinishCall.Fix (HeadOut)

namespace FinG

@[expose] public section

variable [Kraken.Labels] (F : FinG)

/-- **What the first pass leaves in the state `m` at `L608`**: RSP, the direction flag clear, and `FixOut` for some state of the runtime and lines of the
workers' scratches. -/
def PassEnd (rt : Runtime) (m : MachineData) : Prop :=
  reg m .rsp = F.R ∧ m.df = false ∧ ∃ σ1 l1, F.FixOut rt σ1 l1 m.dmem

end

public section

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {sb : BitVec 64 → Prop} {d d' : DataMem}

/-- The runtime's memory and the scratches are off what the pass writes in all. -/
theorem FixPre.off (hx : F.FixPre sb) (h : F.FinPre rt) {q : BitVec 64} (hq : F.NearW q ∨ F.FixWrites q) :
    (F.d.get? q).isSome ∧ OffRt F.σ F.T F.tbs F.off F.lines q :=
  hq.elim h.ctx.near_off fun hq ↦ ⟨(hx.still q (.inr hq)).m, (hx.still q (.inr hq)).off⟩

/-! ## In place -/

/-- **The pass's end where the fixups ran in place**: `d` before them, `d'` after, which is `d` with the tasks run but for the stack below the frame. -/
theorem fixOut_local (h : F.FinPre rt) (hx : F.FixPre sb) (N : F.Near d) (hW : FWords F.R F.d d)
    (hpool : 2 ≤ F.T → ∀ q, InRange F.p poolBytes q → d.get? q = F.d.get? q) (hk : Kept d d')
    (hs : ∀ q, ¬ (stk F.R F.S q ∧ q.toNat < F.R.toNat) → d'.get? q = (F.fixRun d).get? q) :
    F.FixOut rt F.σ F.lines d' := by
  have hkd : Kept F.d d' := fun q hq ↦ hk q (N.kept q hq)
  have hsame : SameOutside F.d d' fun q ↦ F.NearW q ∨ F.FixWrites q := fun q hq ↦
    ((hs q fun hs' ↦ hq (.inl (.inl hs'.1))).trans (fixRun_off d fun hw ↦ hq (.inr hw))).trans (N.same q fun hn ↦ hq (.inl hn))
  have hfr : FWords F.R F.d d' := hW.trans fun o ho ↦ by
    obtain ⟨e, hst⟩ := h.ctx.frame_byte (o := o) (by omega)
    exact (hs _ fun hs' ↦ by omega).trans (fixRun_off d fun hw ↦ (hx.still _ (.inr hw)).stk hst)
  have hP : 2 ≤ F.T → ∀ q, PoolMem F.p F.wp F.T F.d q → d'.get? q = F.d.get? q := fun hT q hq ↦ by
    have hc := h.pool_clean hT hq
    refine ((hs q fun hs' ↦ hc.2.2.1 hs'.1).trans (fixRun_off d fun hw ↦ ((hx.still q (.inr hw)).pool hT).1 hq)).trans ?_
    by_cases hp : InRange F.p poolBytes q
    · exact hpool hT q hp
    · exact N.same q fun hn ↦ hn.elim hc.2.2.1 fun hn ↦ hn.elim hc.2.2.2 fun hn ↦ hp hn.2
  refine ⟨?_, ?_, ?_, hfr, ?_⟩
  · exact ⟨fun q _ hm ↦ hkd q hm, fun q hq ↦ .inl hq, fun i hi q hq ↦ .inr (.inr ⟨i, hi, hq⟩), fun b hb hn ↦ absurd hb hn, fun b hb _ ↦ hb, ⟨rfl, rfl⟩,
      fun hT ↦ ⟨.write hkd (PoolAt.array (h.ctx.poolPre hT).pool).2 fun q hq ↦ hP hT q (hq.elim (fun hq ↦ ⟨hT, .inl (BarFix.sub hq (by decide) (by decide))⟩)
        fun hq ↦ ⟨hT, .inr (.inl hq)⟩), (PoolIdle.of_pre (h.ctx.poolPre hT)).of_agree fun i hi ↦ hP hT _ ⟨hT, .inl (inRange_add (by decide) hi)⟩⟩⟩
  · exact RtAt.of_same h.ctx.rtAt hkd hsame (fun _ hq ↦ (hx.off h hq).2.1) fun l hl i hi hq ↦ (hx.off h hq).2.2.1 l hl i hi (BarFix.self _)
  · intro i hi
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.tls i hi
    exact ⟨scratchAt_keep h1 (fun q hq ↦ hsame q fun hn ↦ (hx.off h hn).2.2.2 i hi (.inl hq)) fun q hq ↦ hkd q (live_mapped h.live (h2 (linePos hq)) hq),
      h2, h3, h4, h5, fun q hq ↦ ⟨hkd q (h6 q hq).1, (h6 q hq).2⟩, h7⟩
  · exact hx.bytes h.cell_fix N (Fix.chunkW_pos F.L F.T) fun q hq ↦ hs q fun hs' ↦ hq (.inl hs'.1)

end

public section

variable [Host] {k kt : Nat} {F : FinG} {rt : Runtime} {sb : BitVec 64 → Prop}

/-- **The fixups in place**, from the test at `3839` to `L608`. -/
theorem pass_inline (hp : NativeRustcX64.Placed code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt) (h208 : 208 ≤ F.Sd)
    (h : F.FinPre rt) (hx : F.FixPre sb) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3839)) (hrsp : reg st.data .rsp = F.R)
    (hdf : st.data.df = false) (hrbx : reg st.data .rbx = BitVec.ofNat 64 F.nT)
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 (F.L + Fix.chunkW F.L F.T - 1)) (hr15 : reg st.data .r15 = BitVec.ofNat 64 (Fix.chunkW F.L F.T))
    (N : F.Near st.data.dmem) (henv : FinishFixupsEnvAt (F.fixF sb) st.data.dmem) (hW : FWords F.R F.d st.data.dmem)
    (hpool : 2 ≤ F.T → ∀ q, InRange F.p poolBytes q → st.data.dmem.get? q = F.d.get? q) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 3847) ∧ F.PassEnd rt st'.data)) st := by
  have hF := h.stack.frame
  have hlo := hF.lo
  have hhi := hF.hi
  have h1 := h.stack.sd
  have h2 := h.stack.sap
  have hL := h.stack.L55
  have hwp := Fix.chunkW_pos F.L F.T
  have hwl := Fix.chunkW_le F.L F.T
  refine (Fix.inline_call hp hF (n := F.nT) (M := F.L + Fix.chunkW F.L F.T - 1) (w := Fix.chunkW F.L F.T) (by omega) (by omega)
    (fun i hi ↦ N.kept _ (h.stk_off (hF.frame_stk hi)).1) hpc hrsp hrbx hr14 hr15).bind fun st1 hs1 ↦ ?_
  rcases hs1 with ⟨hlt, hpc1, hrsp1, hdf1, hm1⟩ | ⟨hle, hpc1, hrsp1, hret, hrdi, hrsi, hrdx, hdf1, hk1, hs1⟩
  · -- No segment.
    have hn : F.nT = 0 := Nat.div_eq_of_lt hlt
    have ho := fixOut_local (d' := st1.data.dmem) h hx N hW hpool (by rw [hm1]; exact fun _ hq ↦ hq) fun q _ ↦ by
      rw [hm1, fixRun, hn]
      rfl
    exact .done _ (.inr ⟨hpc1, hrsp1, hdf1.trans hdf, _, _, ho⟩)
  · have hn : 0 < F.nT := Nat.div_pos hle hwp
    have hnL : F.nT ≤ F.L := Fixups.nTasks_le (F.fixF sb)
    have hbelow : ∀ {q}, scratchRet st1.data 208 q → stk F.R F.S q ∧ q.toNat < F.R.toNat := fun {q} hq ↦ by
      have hq : wakeSt F.R 208 q := by
        unfold scratchRet at hq
        rwa [hrsp1] at hq
      refine ⟨wakeSt_stk hF (Sw := 208) (by omega) hq, ?_⟩
      have e := hF.wakeSt_toNat (Sw := 208) (by omega)
      unfold wakeSt at hq
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e] at hq
      omega
    have hret8 : ∀ {q}, InRange (F.R - 8#64) 8 q → stk F.R F.S q ∧ q.toNat < F.R.toNat := fun {q} hq ↦ by
      refine ⟨hF.stk_of_frame (by unfold InRange at hq ⊢; omega), ?_⟩
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.fb]; omega), hF.fb] at hq
      omega
    have N1 : F.Near st1.data.dmem := N.trans hk1 fun q hq ↦ hs1 q fun hin ↦ hq (.inl (hret8 hin).1)
    have henv1 : FinishFixupsEnvAt (F.fixF sb) st1.data.dmem := env_keep henv fun q hq ↦ hs1 q fun hin ↦ by
      have := h.env_above hq
      have := (hret8 hin).2
      omega
    have hst : StackOk st1.data 208 := by
      refine ⟨by rw [hrsp1, hF.fb]; omega, by rw [hrsp1, hF.fb]; omega, fun i hi ↦ N1.kept _ (h.stk_off (hbelow ?_).1).1⟩
      exact inRange_add (by decide) hi
    have hrun := (Fixups.trampoline_run (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) hpT (S := 208) (by decide) (F := F.fixF sb) (fx := F.fx)
      (c := ⟨0, F.nT, 0⟩) hn (Nat.le_refl _) (m := st1.data) hrdi (by rw [hrsi]; rfl) (by rw [hrdx]; exact Nat.mod_eq_of_lt (by omega)) hst
      (fun q hq hj ↦ by
        obtain ⟨hs, hb⟩ := hbelow hq
        rcases fixF_J hj with hj | hj
        · have := h.env_above hj
          omega
        · exact (hx.still q hj).stk hs) (hx.inv h N1 henv1)
      ⟨fun _ _ ↦ ⟨trivial, trivial⟩, fun _ _ ↦ trivial, fun _ _ _ _ _ _ _ _ ↦ ⟨trivial, trivial⟩⟩).step1
    have est : st1 = ⟨st1.data, Kraken.label! finishFixupsTrampoline⟩ := by rw [← hpc1]
    rw [est]
    refine hrun.mono fun st2 h2 ↦ ?_
    rcases h2 with h2 | ⟨hpc2, hrsp2, hso, hsv, hdf2⟩
    · exact .inl h2
    refine .inr ⟨hpc2.trans hret, ?_, hdf2.trans (hdf1.trans hdf), ?_⟩
    · show rspOf st2.data = _
      rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
    · have ho := fixOut_local (d' := st2.data.dmem) h hx N1
        (hW.trans fun o ho ↦ hs1 _ fun hin ↦ by
          have := (h.ctx.frame_byte (o := o) (by omega)).1
          have := (hret8 hin).2
          omega)
        (fun hT q hq ↦ (hs1 q fun hin ↦ ((h.ctx.sitePlace hT).pool q hq).1 (hret8 hin).1).trans (hpool hT q hq)) hsv.2 fun q hq ↦ by
          rw [fixRun, ← regionsEff_whole _ F.nT 0]
          exact hso q fun hs ↦ hq (hbelow (BarFix.toRet hs))
      exact ⟨_, _, ho⟩

/-! ## The pass -/

/-- The head's precondition. -/
theorem FixPre.head (hx : F.FixPre sb) (h : F.FinPre rt) : Fix.HeadPre F.R F.it F.base F.L F.T F.d := by
  have hF := h.stack.frame
  have ht : ∀ i < topoBytes, F.Still (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦ h.ctx.stat (.inl (.inl (inRange_add (by decide) hi)))
  refine ⟨fun i hi ↦ (h.stk_off (hF.frame_stk hi)).1, hF.noWrap, hF.apart (by decide) fun i hi ↦ (ht i hi).stk, hF.apart (by decide) fun i hi ↦ ?_,
    h.pool.pub.topo, h.pool.pub.topoNw, h.ctx.T59, h.pool.pub.inTask, by have := F.it.isLt; unfold NoWrap; omega,
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ (ht i hi).it hin, h.stack.wL, h.stack.wBase, hx.wIt, by have := h.stack.L55; omega⟩
  obtain rfl : i = 0 := by omega
  rw [BitVec.add_zero]
  exact h.it_stk

/-- **The first pass of `finish`.** From `L567` (directive `3625`) in the pinned `segments::run`, with `FinPre` and the fixups' job at its site
(`FixPre`), RSP the frame's address and the direction flag clear, the code reaches a stop entry (`AtStop`; nothing is said of why), or `L608` (`3847`)
with `FixOut` for some state of the runtime and lines of the workers' scratches (`PassEnd`).

Premises:
- `hp`, `hpT`: the linked image holds the pinned `segments::run` and trampoline; assumed of the host;
- `hd`: the pool's one contract on the machine, at this thread's `WORKER_ID` and the stack `F.Sd`;
- `h208`, `hbud`: that stack holds the trampoline's 208 bytes, and a call of the runtime;
- `h`, `hx`: INPUT facts about `L567`'s memory; their docstrings name the suppliers, or say that there is none on this base. -/
theorem first_pass (hp : NativeRustcX64.Placed code k) (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt)
    (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd) (hbud : rt.budget ≤ F.Sd) (h : F.FinPre rt) (hx : F.FixPre sb)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625)) (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false) (hmem : st.data.dmem = F.d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ (st'.pc = Host.addrOf (k + 3847) ∧ F.PassEnd rt st'.data)) st := by
  have hF := h.stack.frame
  have hhi := hF.hi
  have ht : ∀ i < topoBytes, F.Still (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦ h.ctx.stat (.inl (.inl (inRange_add (by decide) hi)))
  refine (Fix.head_spec hp hpc hrsp (hmem ▸ hx.head h)).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, H⟩
  · exact .done _ (.inl h1)
  have hrsp1 : reg st1.data .rsp = F.R := H.rsp
  have hdf1 : st1.data.df = false := H.df.trans hdf
  have hkept1 : Kept F.d st1.data.dmem := hmem ▸ H.kept
  have hout : ∀ q, ¬ InRange (F.R + BitVec.ofNat 64 448) 600 q → ¬ InRange F.it 1 q → st1.data.dmem.get? q = F.d.get? q := fun q a b ↦
    (H.out q a b).trans (by rw [hmem])
  have N1 : F.Near st1.data.dmem := ⟨hkept1, fun q hq ↦
    hout q (fun hin ↦ hq (.inl (hF.win_stk (lo := 448) (n := 600) (by decide) (by decide) hin))) fun hin ↦ hq (.inr (.inl hin))⟩
  have hW1 : FWords F.R F.d st1.data.dmem := fun o ho ↦ by
    have hc : o < 2448 ∧ ((o < 448 ∨ 1048 ≤ o) ∨ (712 ≤ o ∧ o < 800) ∨ (816 ≤ o ∧ o < 1024) ∨ (656 ≤ o ∧ o < 664)) := by omega
    obtain ⟨e, hst⟩ := h.ctx.frame_byte hc.1
    rcases hc.2 with hc' | hc'
    · refine hout _ (fun hin ↦ ?_) fun hin ↦ h.it_stk (BarFix.one hin ▸ hst)
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.off_toNat (by decide)]; omega), e, hF.off_toNat (by decide)] at hin
      omega
    · refine (H.rm _ ?_).trans (by rw [hmem])
      refine hc'.imp (fun hc' ↦ ?_) (Or.imp (fun hc' ↦ ?_) fun hc' ↦ ?_)
      · show InRange (F.R + BitVec.ofNat 64 712) 88 _
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.off_toNat (by decide)]; omega), e, hF.off_toNat (by decide)]
        omega
      · show InRange (F.R + BitVec.ofNat 64 816) 208 _
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.off_toNat (by decide)]; omega), e, hF.off_toNat (by decide)]
        omega
      · show InRange (F.R + BitVec.ofNat 64 656) 8 _
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hF.off_toNat (by decide)]; omega), e, hF.off_toNat (by decide)]
        omega
  have hpool1 : 2 ≤ F.T → ∀ q, PoolMem F.p F.wp F.T F.d q → st1.data.dmem.get? q = F.d.get? q := fun hT q hq ↦ by
    have hc := h.pool_clean hT hq
    exact hout q (fun hin ↦ hc.2.2.1 (hF.win_stk (lo := 448) (n := 600) (by decide) (by decide) hin)) hc.2.2.2
  have hfm : Mapped st1.data.dmem (F.R - 8#64) 2456 := H.frame
  have hnL : F.nT ≤ F.L := Fixups.nTasks_le (F.fixF sb)
  have hn64 : F.nT < 2 ^ 64 := by have := h.stack.L55; omega
  refine (Fix.pub_head hp hF hpc1 hrsp1 H.rbx hn64 hfm (N1.topo h.ctx) h.pool.pub.topoNw (hF.apart (by decide) fun i hi ↦ (ht i hi).stk)
    h.pool.tlt).bind fun st2 h2 ↦ ?_
  obtain ⟨hpc2, hm2, hrsp2, hdf2, hreg2⟩ := h2
  rcases hpc2 with ⟨hpc2, -, hT⟩ | ⟨hpc2, -⟩
  · -- The pool.
    have hW3 : FWords F.R F.d st2.data.dmem := hm2 ▸ hW1
    refine (SiteG.pool_pass Fix.passCode rfl rfl hp hbud h.ctx (hx.job h).wide hT hpc2 hrsp2 (hdf2.trans hdf1)
      (.inl ⟨rfl, (hreg2 .rbx (by simp [Fix.pubKeep])).trans H.rbx⟩) (hm2 ▸ N1)
      (fun i hi ↦ by rw [hm2]; exact hpool1 hT _ ⟨hT, .inl (inRange_ofLt hi)⟩)
      (hx.runs hpT hd h208 h hT (hm2 ▸ H.env _))).mono fun st3 h3 ↦ h3.imp_right fun ⟨hpc3, ho⟩ ↦ ?_
    obtain ⟨hrsp3, hdf3, -, hfr3, -⟩ := id ho
    obtain ⟨σ', l', dm, hr3, hrt3, htl3, hN3, hby3⟩ := ho.effect h.ctx hT
    have hfr4 : FWords F.R F.d st3.data.dmem := hW3.trans fun o ho ↦
      hfr3 _ (by omega) (by
        show o < 80 ∨ 80 + 8 ≤ o
        omega)
    exact ⟨hpc3, hrsp3, hdf3, σ', l', hr3, hrt3,
      htl3, hfr4, hx.bytes h.cell_fix hN3 (Fix.chunkW_pos F.L F.T) hby3⟩
  · -- In place.
    exact pass_inline hp hpT h208 h hx hpc2 hrsp2 (hdf2.trans hdf1) ((hreg2 .rbx (by simp [Fix.pubKeep])).trans H.rbx)
      ((hreg2 .r14 (by simp [Fix.pubKeep])).trans H.r14)
      ((hreg2 .r15 (by simp [Fix.pubKeep])).trans H.r15) (hm2 ▸ N1) (hm2 ▸ H.env _) (hm2 ▸ hW1) fun hT q hq ↦ by
        rw [hm2]
        exact hpool1 hT q ⟨hT, .inl hq⟩

#guard_axioms first_pass

end

end FinG

end ProverX64V3Clmul.Pool.FinishCall
