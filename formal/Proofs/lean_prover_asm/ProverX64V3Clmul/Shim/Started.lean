module

public import ProverX64V3Clmul.Shim.Start
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap
public meta import ProverX64V3Clmul.Shim.Start

/-!
# `leanvm_prover_prove`: from `start`'s result to `cpu::prove`

`startOk_final`: past `start`'s success, the rate's and the buffer's checks: a bad input to the
second drop loop with the status `1` (`W_rate`, `W_buf`), else the call of `cpu::prove`
(`prove_final`). `started_final`: `start`'s failure, the return with its status
(`entryPost_err`); its success, the run (`run_of`) at `startOk`.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop}

/-- **Past the rate's and the buffer's checks**: from `startOk` to the second drop loop (a bad
input) or `cpu::prove`'s call. -/
theorem startOk_final (G : Hyps PR C c x R) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH startOk (QStartOk PR c x) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  obtain ⟨r, hr, hrt, hdf, hg66, hg67, hd, hso⟩ := hA.p
  have he := G.he
  have hrate : (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 1 184 8) (.lit 32)) (.lit 0)).eval
      (startOk.envAt c.k g s.data) = decide (x.rho < 2 ^ 32) := by
    rw [shr32_eval, rho_load he rfl rfl rfl rfl hA, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (rho_lt he)]
  have hcapc : (SBool.cmp .eq .W64 (.load 2 8 8) (.lit 0)).eval (startOk.envAt c.k g s.data) =
      decide (c.cap = 0) := by
    rw [eval_cmp0, out_cap he rfl rfl rfl hA]
    exact ofNat_beq (he_cap_lt he) (by decide)
  have hbufc : (SBool.cmp .eq .W64 (.load 2 0 8) (.lit 0)).eval (startOk.envAt c.k g s.data) =
      decide (c.buf.toNat = 0) := by
    rw [eval_cmp0, out_buf he rfl rfl rfl hA, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff,
      ← BitVec.toNat_inj]
    simp
  -- A bad input: the second drop loop, the status `1`.
  have toBad : ∀ {S : SState} {s1 : MachineState}, Match (startOk.envAt c.k g s.data) S s1.data →
      s1.pc = Host.addrOf (c.k + (lEntry L2 true).i) →
      edgeOk2 sigBad startOk (lEntry L2 true) 6 S [(0, 0, frameSize)] = true →
      (startOk.dirty ++ [(0, 0, frameSize)]).all (covered sigBad [] startOk (lEntry L2 true)) =
        true →
      r.W C c x = ⟨ProverAsm.Model.Shim.statusBadInput, 0, 0, none⟩ →
      Eventually (step1 Host.exe) (Final C c x) s1 := by
    intro S s1 hm hpc hok hcv hW
    obtain ⟨hgw, -, -, -⟩ := start_ghosts he hr hso (σ := sigBad) (fun _ _ h ↦ lookup_append_of h)
      rfl rfl hA hg66 hg67 hd
    exact ProverX64V3Clmul.Shim.entry2 he hr G.hp G.hfree G.hdrop
      (to_entry he rfl hA hrt (fun _ _ _ _ ↦ rfl) hdf hm hpc hok rfl hcv (by rw [hW]; exact hgw)
        (by rw [hW]; rfl) fun bs h ↦ by rw [hW] at h; cases h)
  -- The call of `cpu::prove`.
  have toCall : ∀ {S : SState} {s1 : MachineState}, Match (startOk.envAt c.k g s.data) S s1.data →
      s1.pc = Host.addrOf (c.k + callProve.i) →
      edgeOk2 sigStart startOk callProve 6 S [(0, 0, frameSize)] = true →
      (startOk.dirty ++ [(0, 0, frameSize)]).all (covered sigStart [] startOk callProve) = true →
      x.rho < 2 ^ 32 → ¬ (c.cap ≠ 0 ∧ c.buf.toNat = 0) →
      Eventually (step1 Host.exe) (Final C c x) s1 := by
    intro S s1 hm hpc hok hcv hrho hbuf
    obtain ⟨hgw, h22, h23, hpub⟩ := start_ghosts he hr hso (σ := sigStart) (fun _ _ h ↦ h) rfl rfl
      hA hg66 hg67 hd
    refine prove_final (G.hyp hr) G.hcpu (next_edge he rfl hA hrt hdf hm hpc hok rfl hcv
      (fresh2_none (by decide)) (fun q hq ↦ ?_) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      fun hrt' hdf' _ ↦ ⟨hrt', hdf', hgw, hrho, h23, hbuf, h22, hpub⟩)
    simp only [callProve, mk, List.mem_singleton] at hq
    subst hq
    exact alias_outA rfl h22 ((gOf_notin _ (by decide)).trans (hA.fixed.regs .rsi))
  refine At2.walk G.hp hA wStartOk ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The rate past `2 ^ 32`.
    have h := hc.1
    beta_reduce at h
    rw [eval_not, hrate] at h
    exact toBad hm hpc (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)
      (W_rate (by simpa using h))
  · -- No buffer.
    have h1 := hc.1
    have h2 := hc.2.1
    beta_reduce at h1 h2
    rw [hcapc] at h1
    rw [eval_not, hrate] at h2
    exact toCall hm hpc (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)
      (by simpa using h2) fun h ↦ h.1 (by simpa using h1)
  · -- A buffer of nonzero capacity at `0`.
    have h1 := hc.1
    have h2 := hc.2.1
    have h3 := hc.2.2.1
    beta_reduce at h1 h2 h3
    rw [hbufc] at h1
    rw [hcapc] at h2
    rw [eval_not, hrate] at h3
    have hrho : x.rho < 2 ^ 32 := by simpa using h3
    exact toBad hm hpc (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)
      (W_buf hrho ⟨by simpa using h2, by simpa using h1⟩)
  · -- The call.
    have h1 := hc.1
    have h3 := hc.2.2.1
    beta_reduce at h1 h3
    rw [hbufc] at h1
    rw [eval_not, hrate] at h3
    exact toCall hm hpc (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)
      (by simpa using h3) fun h ↦ (by simpa using h1 : ¬ c.buf.toNat = 0) h.2

/-- **The run `start` returned**: its words in the slot of `d`, its blocks handed out since the
call `m1`, to give back. -/
theorem run_of {σ σ' : RtState} {m1 : MachineData} {d : DataMem} (hn1 : RtNow c σ m1.dmem)
    (hk1 : KeptRel (rtRel c.σ₀.own) c.m0.dmem m1.dmem) (hn2 : RtNow c σ' d) {A : Areas}
    {pI pH pA pNB pNL pS pE pV : Nat} {o : List Bool} (henc : Encodes x A)
    (hmf : x.adv.mainFrame < 2 ^ 32)
    (hareas : ProverAsm.Model.Shim.AreaOk pI A.instructions.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pH A.hints.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pA A.armSizes.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pNB (nameBytes A.names).length 1 ∧
      ProverAsm.Model.Shim.AreaOk pNL A.names.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pS A.streams.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pE A.entries.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pV A.values.length 8)
    {program p' : ProverAsm.Model.Shim.Program} {o' : List Bool}
    (hs : ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
      (ProverAsm.Model.Shim.Contents.ofAreas A) o = .ok (program, o')) (hperm : HintPerm program p')
    {bl : List HeapBlock} {bs : List UInt8} (hbl : bs.length = 216) (hbs : BytesAt d c.res bs)
    (hprog : PR.progOf d bs p' bl) (hpok : ProgramOk d c.res) (hpbl : bl = programBlocks d c.res)
    (hslice : SliceAt 48 8 PR.witnessElem d (fieldOf d c.res 28) program.decoded.witness)
    (hwlen : fieldOf d c.res 29 = program.decoded.witness.length)
    (hle : fieldOf d c.res 29 ≤ fieldOf d c.res 27) (hcap : fieldOf d c.res 27 < 2 ^ 63)
    (hshape : WitnessShape d (fieldOf d c.res 28) (fieldOf d c.res 29))
    (h30 : fieldOf d c.res 30 = c.outp.toNat)
    (hpub : ∀ j < 6, fieldOf d c.res (31 + j) = (publicInputWords x.input).getD j 0)
    (hown : Owned σ m1 σ'
      (bl ++ wBlocks d (fieldOf d c.res 28) (fieldOf d c.res 29) (fieldOf d c.res 27))) :
    ∃ r : Run, RunOk PR c x r ∧ Rt c (r.elems 0 ++ r.wb ++ r.bl) r.dh d ∧ r.dh = d ∧
      SlotOk c x r := by
  have hfresh : ∀ b ∈ bl ++ wBlocks d (fieldOf d c.res 28) (fieldOf d c.res 29)
      (fieldOf d c.res 27), FreshB c b := fun b hb i hi ↦
    fresh_of_new hn1 hk1 ((hown.2 b hb).2.2 i hi)
  have htodo : TodoOk c σ'
      (bl ++ wBlocks d (fieldOf d c.res 28) (fieldOf d c.res 29) (fieldOf d c.res 27)) d d :=
    ⟨hown.1, fun b hb ↦ ⟨(hown.2 b hb).2.1, hfresh b hb, fun _ _ ↦ rfl, (hown.2 b hb).1⟩⟩
  rw [← hperm.witness] at hslice hwlen
  refine ⟨⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, p', bl, bs, d, fieldOf d c.res 28,
    fieldOf d c.res 29, fieldOf d c.res 27⟩, ⟨henc, hmf, hareas, ⟨program, ?_, hperm⟩, hbl, hprog, hbs, hpok,
      hpbl, hslice, hwlen,
    ⟨hle, hcap⟩, LibcWitness.wordOf_lt _ _, hshape, hfresh, hown.1⟩,
    ⟨σ', hn2, TodoOk.perm ?_ htodo⟩, rfl, ⟨hbs, rfl, rfl, rfl, h30, hpub⟩⟩
  · show startRun (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
      (ProverAsm.Model.Shim.Contents.ofAreas A) o = .ok program
    simp [startRun, StateT.run', hs]
  · show (bl ++ (elemsBlocks d (BitVec.ofNat 64 (fieldOf d c.res 28)) 0 (fieldOf d c.res 29) ++
      vecBlock 48 (fieldOf d c.res 27) (fieldOf d c.res 28))).Perm
      (elemsBlocks d (BitVec.ofNat 64 (fieldOf d c.res 28)) 0 (fieldOf d c.res 29 - 0) ++
        vecBlock 48 (fieldOf d c.res 27) (fieldOf d c.res 28) ++ bl)
    rw [Nat.sub_zero]
    exact List.perm_append_comm

/-- **After `start`**: its failure, the return with its status; its success, the run, then the
checks and `cpu::prove`. -/
theorem started_final (G : Hyps PR C c x R) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH started (QStarted PR c x) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  have he := G.he
  obtain ⟨hdf, hg66, hg67, σ, m1, σ', hn1, hk1, hn2, A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, henc,
    hmf, hI, hH, hAr, hNB, hNL, hS, hE, hV, hm0⟩ := hA.p
  have hl : ∀ k, (Sym.load 0 (48 + 8 * k) 8).eval (started.envAt c.k g s.data) =
      BitVec.ofNat 64 (fieldOf s.data.dmem c.res k) := slot_load rfl hA.fixed fun _ ↦ rfl
  have hw0 : (SBool.cmp .eq .W64 (.load 0 48 8) (.lit 18446744073709551615)).eval
      (started.envAt c.k g s.data) = decide (fieldOf s.data.dmem c.res 0 = 2 ^ 64 - 1) := by
    rw [eval_cmp, show Sym.load 0 48 8 = Sym.load 0 (48 + 8 * 0) 8 from rfl, hl, eval_lit]
    exact ofNat_beq (LibcWitness.wordOf_lt _ _) (by decide)
  refine At2.walk G.hp hA wStarted ⟨trivial, trivial, trivial⟩
    ⟨fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, fun s1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `start` failed: the return with its status.
    have h := hc.1
    beta_reduce at h
    rw [hw0] at h
    have h0 : fieldOf s.data.dmem c.res 0 = 2 ^ 64 - 1 := by simpa using h
    rcases hs : ProverAsm.Model.Shim.start
      (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
      (ProverAsm.Model.Shim.Contents.ofAreas A) o with st | ⟨program, o'⟩
    · simp only [hs] at hm0
      have hb : (started.envAt c.k g s.data).base 0 = c.base :=
        Env.base_eq (base0 rfl hA.fixed s.data _)
      have h4 : (Sym.load 0 56 4).eval (started.envAt c.k g s.data) =
          BitVec.ofNat 64 (fieldOf s.data.dmem c.res 1 % 2 ^ 32) := by
        show (started.envAt c.k g s.data).load 0 56 4 = _
        rw [load4, hb]
        show BitVec.ofNat 64 (wordOf s.data.dmem _ 4) = _
        rw [wordOf_four]
        unfold fieldOf Ctx.res
        rw [addr_add]
      refine .done _ (exit_with he hA rfl rfl rfl (by decide) hm hdf hpc (by heavy_decide)
        (L := 0) (F := 0) hg66 hg67 (by decide) fun hout _ ↦ entryPost_err henc hmf
          ⟨hI, hH, hAr, hNB, hNL, hS, hE, hV⟩ hs ?_ hout)
      show (s1.data.regs.get64 .rax).toNat % 2 ^ 32 = st
      rw [hm.regs .rax (.load 0 56 4) (by heavy_decide), h4]
      show (BitVec.ofNat 64 (fieldOf s.data.dmem c.res 1 % 2 ^ 32)).toNat % 2 ^ 32 = st
      rw [BitVec.toNat_ofNat]
      have := hm0.2
      omega
    · simp only [hs] at hm0
      exact absurd h0 hm0.1
  · -- `start` succeeded: the run.
    have h := hc.1
    beta_reduce at h
    rw [hw0] at h
    have h0 : fieldOf s.data.dmem c.res 0 ≠ 2 ^ 64 - 1 := by simpa using h
    rcases hs : ProverAsm.Model.Shim.start
      (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
      (ProverAsm.Model.Shim.Contents.ofAreas A) o with st | ⟨program, o'⟩
    · simp only [hs] at hm0
      exact absurd hm0.1 h0
    simp only [hs] at hm0
    obtain ⟨-, p', bl, hperm, ⟨⟨bs, hbl, hbs, hprog⟩, hpok, hpbl⟩, hslice, hwlen, hle, hcap, hshape, h30, hpub,
      hown⟩ := hm0
    obtain ⟨r, hr, hrt, hdh, hso⟩ := run_of hn1 hk1 hn2 henc hmf
      ⟨hI, hH, hAr, hNB, hNL, hS, hE, hV⟩ hs hperm hbl hbs hprog hpok hpbl hslice hwlen hle hcap hshape h30
      hpub hown
    obtain ⟨-, -, hsame⟩ := leaf_rt he rfl hA hm (lim := []) (by heavy_decide) rfl hrt
    have hd : ∀ p, s1.data.dmem.get? p = r.dh.get? p := fun p ↦
      (hsame p not_inLim_nil).trans (by rw [hdh])
    have hb2 : (startOk.envAt c.k g s1.data).base 2 = c.outp :=
      Env.base_eq (base2 rfl hA.fixed s1.data _)
    have hstep := next_edge he rfl hA hrt hdf hm hpc (B := startOk) (P' := QStartOk PR c x)
      (σ := []) (p := 6) (lim := []) (by heavy_decide) rfl (by heavy_decide)
      (fresh2_none (by decide)) (fun q hq ↦ by
        simp only [startOk, mk, List.mem_singleton] at hq
        subst hq
        rw [gOf_nil]
        show (Sym.load 0 (48 + 8 * 30) 8).eval _ = _ + BitVec.ofInt 64 (0 : Int)
        rw [slot_load rfl hA.fixed hd 30, hso.outp, hb2]
        simp)
      (by rw [gOf_nil]; exact align344 he rfl hA.fixed)
      fun hrt' hdf' _ ↦ ⟨r, hr, hrt', hdf', hg66, hg67, hd, hso⟩
    rw [gOf_nil] at hstep
    exact startOk_final G hstep

end

end

end ProverX64V3Clmul.Shim
