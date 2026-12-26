module

public import ProverX64V3Clmul.Mle.EvalPar.Zero
public meta import ProverX64V3Clmul.Mle.EvalPar.Exec

/-!
# `mle_eval_par`'s slots, from `high` to `IN_TASK`'s `tls_index` (x86-64)

`slots_spec`: from `AtSlots` (directive 83), `TOPOLOGY`'s `T` (`TopologyAt`), the closure's words in
the frame, the layout's overflow check (a stop), `posix_memalign` (a stop on failure), the tags cleared
(`zero4_loop`, `zero1_loop`), to `AtTls` (directive 193).
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar ProverX64V3Clmul.Field.MultilinearMleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area Born Gf mleDisp)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of eq_add_of_inRange)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

/-! ## Frame words across walks and calls -/

public section

variable [Kraken.Labels] {m0 : MachineData}

/-- **A frame word a walk does not write** keeps its value: the walk's writes are in region `0`, the
frame's `312` bytes from `fb m0`, and miss the word's bytes. -/
theorem walk_word {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d') (hwf : env.WFRo)
    (hb : env.regions[0]? = some (fb m0, 312)) (hr0 : ∀ w ∈ S'.mem, w.r = 0) {o n v : Nat}
    (hon : o + n ≤ 312)
    (hnot : ∀ t < n, ∀ w ∈ S'.mem, ¬ (w.off ≤ o + t ∧ o + t < w.off + w.n))
    (hw : WordAt env.mem0 (fb m0 + BitVec.ofNat 64 o) n v) :
    WordAt d'.dmem (fb m0 + BitVec.ofNat 64 o) n v := by
  have hnw := hwf.noWrap 0 _ _ hb
  refine hw.of_agree fun t ht ↦ hm.get?_mem0_ro hwf fun ⟨w, hwm, b, sz, hb', h1, h2⟩ ↦ ?_
  rw [hr0 w hwm, hb] at hb'
  cases hb'
  rw [FillDbl.addr_ofNat_add, toNat_add (by omega)] at h1 h2
  exact hnot t ht w hwm ⟨by omega, by omega⟩

omit [Kraken.Labels] in
/-- `eq` of a register's low 32 bits with `0`. -/
theorem eq32_zero {x : BitVec 64}
    (h : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) (BitVec.ofNat 64 0) = true) :
    x.setWidth 32 = 0 := by
  simp [CmpOp.apply, BinOp.apply, low, ext, Width.bits] at h
  exact h

omit [Kraken.Labels] in
theorem andMask_apply {x : Nat} (hx : x < 2 ^ 57) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 144115188075855868) (BitVec.ofNat 64 x) = BitVec.ofNat 64 (4 * (x / 4)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := x) (by omega), Nat.mod_eq_of_lt (a := 144115188075855868) (by decide), and_mask4 hx]
  omega

omit [Kraken.Labels] in
theorem ZeroMem.of_eq {sl : BitVec 64} {T : Nat} {d0 d d' : DataMem} {n : Nat} (h : ZeroMem sl T d0 d n)
    (hk : Kept d d') (he : ∀ q, d'.get? q = d.get? q) : ZeroMem sl T d0 d' n :=
  ⟨fun q hq ↦ hk q (h.kept q hq), fun q hq ↦ (he q).trans (h.same q hq),
    fun w hw ↦ (h.tags w hw).of_agree fun _ _ ↦ he _⟩

omit [Kraken.Labels] in
theorem zext8_apply : ∀ x < 256, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
  decide +kernel

omit [Kraken.Labels] in
/-- `x << 7` in 32 bits, for `x < 4`. -/
theorem shl32_7 : ∀ x < 4, BinOp.apply .shl .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 7) =
    BitVec.ofNat 64 (128 * x) := by
  decide

end

/-! ## The slots -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {table : List K} {pt : List E}

/-- **The slots**: from `high`'s fill to `IN_TASK`'s `tls_index` (`AtTls`), or a stop. -/
theorem slots_spec (hp : Placed code k) (hpm : PosixMemalignSpec rt Sc)
    (he : Ent rt S Sc σ X lines m0 table pt) {σc : RtState} {linesc : Nat → BitVec 64 × Nat}
    {p hi : BitVec 64} {st : MachineState} (h : AtSlots k rt S σ X lines m0 σc linesc pt p hi st)
    {R : MachineState → Prop} (hR : ∀ st, AtStop st → R st)
    (cont : ∀ st σc linesc sl, AtTls k rt S σ X lines m0 σc linesc pt table.length p hi sl st →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  have hb0 := he.base
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hFnw := hb0.fb_noWrap
  have hfbW : (fb m0).toNat + 312 ≤ 2 ^ 64 := hFnw
  have hTc : Sc + 304 ≤ S := by omega
  have hmid := h.mid
  have hdisp := hmid.disp
  have hpub := hdisp.pub
  obtain ⟨perf, eff, hperf, heff, hTT, hT1⟩ := TopologyAt.counts hpub.topo
  have hT64 : X.T < 2 ^ 64 := by
    by_cases hT2 : 2 ≤ X.T
    · have := (ProverX64V3Clmul.Runtime.PoolAt.array (hdisp.pool hT2).pool).2
      unfold NoWrap workerBytes at this
      omega
    · omega
  -- A stop at the frame's base.
  have hr8 : ∀ {st' : MachineState} {S' : SState} {env : Env}, Match env S' st'.data →
      S'.reg .rsp = some (.ptr 0 8) → env.base 0 = fb m0 → reg st'.data .rsp - 8#64 = fb m0 :=
    fun {st' S' env} hm hs hb ↦ by
      show st'.data.regs.get64 .rsp - 8#64 = fb m0
      rw [hm.regs _ _ hs]
      show env.base 0 + BitVec.ofInt 64 8 - 8#64 = fb m0
      rw [hb, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.add_sub_cancel]
  have hstop : ∀ {i j : Nat} {l : Label} {S' : SState} {st' : MachineState},
      run code (jumpTable code) [] i stopS = some [⟨[], S', .call l j⟩] → l ∈ stopEntries →
      st'.pc = Host.addrOf (k + i) → reg st'.data .rsp - 8#64 = fb m0 →
      Mapped st'.data.dmem (fb m0) 312 → Eventually (step1 Host.exe) R st' :=
    fun {i j l S' st'} hw hl hpc hr hmap ↦ by
      have hmap8 : Mapped st'.data.dmem (fb m0) 8 := EqTabSer.Mapped.sub hmap le_rfl (by omega) (by omega)
      rw [← hr] at hmap8
      exact stop_of_walk hp hw hl hpc hmap8 (by rw [hr]; unfold NoWrap; omega) hR
  -- The walk to `posix_memalign`: the frame, `TOPOLOGY`, `posix_memalign`'s GOT slot.
  have htopoS : ∀ i < 20, X.Shared linesc st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inl (.inl (.inl (FillTab.inRange_add_of_lt hi))))
  obtain ⟨hgw, hgnw, -⟩ := (hmid.frame.2.2.2.2.2.1).1 "posix_memalign" (by simp [runtimeSyms])
  have A01 : Apart (fb m0) 312 (addrOf topologyLabel) 20 :=
    EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦
      (hmid.stack hb0 (hb0.fb_scratch hin)).2.2.1 (htopoS j hj)
  have A02 : Apart (fb m0) 312 (gotAddr "posix_memalign") 8 :=
    EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦
      hb0.rt.2.2.2.2.2 "posix_memalign" (by simp [runtimeSyms]) j hj (hb0.fb_scratch hin)
  set env : Env := { Env.ofMachine st.data [(fb m0, 312), (addrOf topologyLabel, 20),
    (gotAddr "posix_memalign", 8)] (fun _ ↦ 0) (Host.addrOf (k + 135)).toBitVec with roRegions := [1, 2] }
    with henv
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hmid.fb_mapped hb0, hFnw⟩, ⟨TopologyAt.mapped hpub.topo, hpub.topoNw⟩,
      ⟨hgw.1, hgnw⟩, trivial⟩ fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq3 := (List.getElem?_eq_some_iff.mp h1).1
    have hq3' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at hq3 hq3'
    simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hq0 : q = 0 := by omega
    subst hq0
    interval_cases q' <;>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2 hne <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2 <;>
      first | exact (hne rfl).elim | exact A01 | exact A02
  have hm0 : Match env topoS st.data := by
    have h0 := match_ofMachine_ro (m := st.data)
      (regions := [(fb m0, 312), (addrOf topologyLabel, 20), (gotAddr "posix_memalign", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 135)).toBitVec) (ro := [1, 2])
      (sregions := [312, 20, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := [(topologyLabel, 1)])
      (bounds := []) (aliases := [(.label "posix_memalign@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8; exact h.rsp, trivial⟩
      ⟨rfl, trivial⟩ trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "posix_memalign") fun i hi ↦ ?_
    rw [show env.mem0 = st.data.dmem from rfl, show env.base 2 = gotAddr "posix_memalign" from rfl,
      Nat.zero_add, hgw.byte hi]
    rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
  have hL16 : env.load 1 16 4 = BitVec.ofNat 64 0 := Trace.eval_load (TopologyAt.once hpub.topo)
  have hL0 : env.load 1 0 8 = BitVec.ofNat 64 perf :=
    Trace.eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                        rw [BitVec.add_zero]; exact hperf)
  have hL8 : env.load 1 8 8 = BitVec.ofNat 64 eff := Trace.eval_load heff
  have htS : tS.eval env = BitVec.ofNat 64 X.T := by
    show BinOp.apply .add .W64 (env.load 1 0 8) (env.load 1 8 8) = _
    rw [hL0, hL8, Trace.add_ofNat_apply, hTT]
  -- The overflow check passed: `T < 2^57`.
  have hovf : CmpOp.apply .eq .W8 (ovfS.eval env) (BitVec.ofNat 64 0) = true → X.T < 2 ^ 57 := fun hc ↦ by
    have hb2 := ovf_lt hc
    change ((!CmpOp.apply .ult .W64 (tS.eval env) (BitVec.ofNat 64 144115188075855871)) &&
      !CmpOp.apply .eq .W64 (tS.eval env) (BitVec.ofNat 64 144115188075855871)) = false at hb2
    rw [htS, Trace.ult_apply hT64 (by decide), Trace.eq_apply hT64 (by decide)] at hb2
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hb2
    omega
  have hsz : ∀ (_ : X.T < 2 ^ 57), szS.eval env = BitVec.ofNat 64 (128 * X.T) := fun hT ↦ by
    show BinOp.apply .shl .W64 (tS.eval env) (BitVec.ofNat 64 7) = _
    rw [htS, Trace.shl_apply _ _ (by decide), show 2 ^ 7 * X.T = 128 * X.T by norm_num]
  refine walk_then hp wSlots hwf (by simp [AllOf, Stop.RetOk, env]) h.pc hm0
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · -- `TOPOLOGY` uninitialized: it is.
    obtain ⟨-, ⟨hc, -⟩, -⟩ := h1
    change (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 16 4) (env.load 1 16 4))
      (BitVec.ofNat 64 0)) = true at hc
    rw [hL16] at hc
    exact absurd hc (by decide)
  · -- No slot: `T ≥ 1`.
    obtain ⟨-, hc, -⟩ := h1
    simp only [CondsOk, AllOf, and_true] at hc
    obtain ⟨c1, c2, -⟩ := hc
    have hT := hovf c2
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (szS.eval env) (szS.eval env)) (BitVec.ofNat 64 0) = true at c1
    rw [FillTab.and64_self_apply, hsz hT, Trace.eq_apply (by omega) (by decide)] at c1
    simp only [decide_eq_true_eq] at c1
    omega
  swap
  · -- The overflow: `handle_error`.
    obtain ⟨hm, -, hpc⟩ := h1
    exact hstop wStop124 (by simp [stopEntries]) hpc (hr8 hm slotsFacts.2.2.2.2.2.2.2.2.2.2.2 rfl)
      (fun i hi ↦ (hm.kept_ro hwf) _ (hmid.fb_mapped hb0 i hi))
  -- `posix_memalign(F + 120, 128, 128 T)`.
  obtain ⟨hm, hc, hpc, hret1⟩ := h1
  simp only [CondsOk, AllOf, and_true] at hc
  obtain ⟨-, c2, -⟩ := hc
  have hT57 := hovf c2
  obtain ⟨hrdi1, hrsi1, hrdx1, hrsp1, hrbp1, hrbx1, hr14_1, hr15_1, hkeep1, hmem1, -, -⟩ := slotsFacts
  have hrsp1' : rspOf st1.data = fb m0 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs _ _ hrsp1]
    exact Trace.add_ofInt_zero _
  have hk1 := hm.kept_ro hwf
  have hr0 : ∀ w ∈ wSlots.S2.mem, w.r = 0 := by rw [hmem1]; decide
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InRange (fb m0) 256) := fun q hq ↦
    hm.get?_mem0_ro hwf (not_written_below (N := 256) rfl (fun w hw ↦ ⟨hr0 w hw, by
      rw [hmem1] at hw; revert w; decide⟩) (by decide) hfbW hq)
  have hmid1 := hmid.frame_writes hb0 hk1 hs1
  set out := fb m0 + BitVec.ofNat 64 128 with hout
  have hrdi1' : reg st1.data .rdi = out := hm.regs _ _ hrdi1
  have hrdx1' : reg st1.data .rdx = BitVec.ofNat 64 (128 * X.T) := (hm.regs _ _ hrdx1).trans (hsz hT57)
  have hrsi1' : reg st1.data .rsi = BitVec.ofNat 64 128 := hm.regs _ _ hrsi1
  have houtS : ∀ i < 8, scratchRet m0 S (out + BitVec.ofNat 64 i) := fun i hi ↦
    hb0.fb_scratch (by rw [hout, FillDbl.addr_ofNat_add]; exact FillTab.inRange_add_of_lt (by omega))
  have houtN : ∀ i < 8, (out + BitVec.ofNat 64 i).toNat = (fb m0).toNat + 128 + i := fun i hi ↦ by
    rw [hout, FillDbl.addr_ofNat_add, toNat_add (by omega)]; omega
  have houtT : out.toNat = (fb m0).toNat + 128 := by rw [hout, toNat_add (by omega)]
  have hcs1 : ∀ q, scratchRet st1.data Sc q → q.toNat < (fb m0).toNat + 8 := fun q hq ↦ by
    rw [KeccakGkr.scratchRet_iff (by rw [hrsp1', h5]; omega) (by rw [hrsp1', h5]; omega), hrsp1'] at hq
    omega
  refine Eventually.bind (Spec.apply (hpm σc) hpc
    ⟨⟨hmid1.rtPre hb0 hrsp1' hTc, ⟨7, by decide, by rw [hrsi1']; rfl⟩,
      by rw [hrdi1']; exact fun i hi ↦ (hmid1.stack hb0 (houtS i hi)).1,
      by rw [hrdi1', hout]; unfold NoWrap; rw [toNat_add (by omega)]; omega,
      fun i hi ↦ by
        rw [hrdi1']
        exact ⟨(hmid1.stack hb0 (houtS i hi)).2.1, fun hs ↦ by have := hcs1 _ hs; rw [houtN i hi] at this; omega⟩,
      by rw [hrdi1']; exact fun l hl i hi hin ↦ hb0.rt.2.2.2.2.2 l hl i hi (by
        obtain ⟨j, hj, he⟩ := eq_add_of_inRange hin
        rw [he]; exact houtS j hj),
      by rw [hrdx1', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩,
      hm.df.trans h.df⟩) fun st2 ⟨hpc2, hrsp2, ⟨σ2, hpost⟩, hdf2⟩ ↦ ?_
  have hrsp2' : rspOf st2.data = fb m0 + 8#64 := by rw [hrsp2, hrsp1']
  -- The walk after it, the frame's base.
  have hfm2 : ∀ {d : DataMem}, KeptOff (fun q ↦ σc.own q ∨ False) st1.data.dmem d → Mapped d (fb m0) 312 :=
    fun hk i hi ↦ hk _ (fun h ↦ h.elim (hmid1.stack hb0 (hb0.fb_scratch (FillTab.inRange_add_of_lt hi))).2.1 id)
      (hmid1.fb_mapped hb0 i hi)
  have hhk2 := hpost.2
  rcases hpost.1 with ⟨heax, q, hrp, hng, hqw, hha, hqal, hlive2⟩ | ⟨heax, hrp, hlive2⟩
  swap
  · -- Failure: `handle_error`.
    refine fr_then hp wSlotsB (by rw [hpc2, hret1]) hrsp2' (hfm2 hrp.1.2) hFnw (fun _ ↦ 0) 0
      (by simp [AllOf, Stop.RetOk]) ⟨fun st3 h3 hk3 _ ↦ ?_, fun st3 h3 hk3 _ ↦ ?_, fun st3 h3 hk3 _ ↦ ?_, trivial⟩
    · obtain ⟨hm3, -, hpc3⟩ := h3
      exact hstop wStop124 (by simp [stopEntries]) hpc3 (hr8 hm3 slotsBFacts.1 rfl)
        (fun i hi ↦ hk3 _ (hfm2 hrp.1.2 i hi))
    · obtain ⟨hm3, -, hpc3⟩ := h3
      exact hstop wStop124 (by simp [stopEntries]) hpc3 (hr8 hm3 slotsBFacts.2.1 rfl)
        (fun i hi ↦ hk3 _ (hfm2 hrp.1.2 i hi))
    · obtain ⟨-, hc, -⟩ := h3
      simp only [CondsOk, AllOf, and_true] at hc
      obtain ⟨-, c2⟩ := hc
      change (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (reg st2.data .rax) (reg st2.data .rax))
        (BitVec.ofNat 64 0)) = false at c2
      simp only [Bool.not_eq_false'] at c2
      exact absurd (eq32_zero c2) heax
  -- Success: the slots at `q`.
  have hng' := frame_of_noGift hrp hng
  have hsub2 : ∀ b ∈ σc.live, b ∈ σ2.live := fun b hb ↦ by rw [hlive2]; exact List.mem_cons_of_mem _ hb
  have hmid2 := hmid1.step hb0 hrsp1' hTc hng' hhk2 (fun q hq ↦ hq.imp_right fun hq ↦ by
      rw [hrdi1', hout] at hq
      exact FillTab.inRange_of_sub (N := 256) (by unfold NoWrap; omega) (by decide) (by decide) hq) hsub2 fun b hb ↦ by
      rw [hlive2] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · refine .inr fun x hx ↦ ?_
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
        exact (hha.2.2 j hj).1.imp_right fun h ↦ h.elim id False.elim
      · exact .inl hb
  have hla1 : LiveApart σc st1.data.dmem := hmid1.frame.2.2.1
  rw [hrdx1', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hha hlive2
  have hSz : 0 < 128 * X.T := by omega
  have hqLive : (q, 128 * X.T) ∈ σ2.live := by rw [hlive2]; exact List.mem_cons_self
  have hqGf : ∀ i < 128 * X.T, Gf σ X lines m0 (q + BitVec.ofNat 64 i) := fun i hi ↦ by
    rcases (hha.2.2 i hi).1 with ho | hn' | hf
    · rcases hmid1.frame.2.2.2.2.1 _ ho with h' | h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
      · exact h'
    · exact hmid1.gf_of_none hn'
    · exact hf.elim
  have hqOff : ∀ i < X.T, ∀ j < 128 * X.T,
      ¬ InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 (q + BitVec.ofNat 64 j) :=
    fun i hi j hj hin ↦ hmid1.disp.fresh_not_line hla1
      ((hha.2.2 j hj).1.imp_right fun h ↦ h.elim (fun h ↦ h) False.elim) ⟨i, hi, hin⟩
  have hslB : Blk σ X lines m0 σ2 linesc q (128 * X.T) := ⟨hSz, hqLive, hqGf, hqOff⟩
  -- Frame words across `posix_memalign`: every word but `out`.
  have hpw : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 312 → (o + 8 ≤ 128 ∨ 136 ≤ o) →
      WordAt st1.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v → WordAt st2.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v :=
    fun {o v} ho1 ho2 ho3 hw ↦ hw.of_agree fun t ht ↦ by
      have hqN : (fb m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 t).toNat = (fb m0).toNat + o + t := by
        rw [FillDbl.addr_ofNat_add, toNat_add (by omega)]; omega
      have hq0 : scratchRet m0 S (fb m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 t) := hb0.fb_scratch (by
        rw [Runtime.inRange_iff hfbW, hqN]; omega)
      obtain ⟨hmq, hoq, -, -⟩ := hmid1.stack hb0 hq0
      refine KeccakGkr.Frame.get_eq hng' hoq (fun hw ↦ ?_) (fun h ↦ h) hmq
      have hF := h5
      have hR1 := h1
      have hR2 := h2
      have hF1 : Sc ≤ (fb m0).toNat := by clear * - hS h1 h5; omega
      rcases hw with hw | hw
      · rw [scratch_iff (by rw [hrsp1']; exact hF1), hrsp1', hqN] at hw
        clear * - hw ho3 ht
        omega
      · rw [hrdi1', Runtime.inRange_iff (by rw [houtT]; omega), houtT, hqN] at hw
        clear * - hw ho3 ht
        omega
  -- The posix result word.
  have hqw' : WordAt st2.data.dmem out 8 q.toNat := by rw [← hrdi1']; exact hqw
  refine fr_then hp wSlotsB (by rw [hpc2, hret1]) hrsp2' (hfm2 hrp.1.2) hFnw (fun _ ↦ 0) 0
    (by simp [AllOf, Stop.RetOk]) ⟨fun st3 h3 hk3 _ ↦ ?_, fun st3 h3 hk3 _ ↦ ?_, fun st3 h3 hk3 hu3 ↦ ?_, trivial⟩
  · obtain ⟨hm3, -, hpc3⟩ := h3
    exact hstop wStop124 (by simp [stopEntries]) hpc3 (hr8 hm3 slotsBFacts.1 rfl)
      (fun i hi ↦ hk3 _ (hfm2 hrp.1.2 i hi))
  · obtain ⟨hm3, -, hpc3⟩ := h3
    exact hstop wStop124 (by simp [stopEntries]) hpc3 (hr8 hm3 slotsBFacts.2.1 rfl)
      (fun i hi ↦ hk3 _ (hfm2 hrp.1.2 i hi))
  -- At 153.
  obtain ⟨hm3, hc3, hpc3⟩ := h3
  obtain ⟨-, -, hrcx3, hmem3, hrsp3, hkeep3⟩ := slotsBFacts
  set env3 := Env.ofMachine st2.data [(fb m0, 312)] (fun _ ↦ 0) 0
  have hwf3 : env3.WFRo := (Env.wf_of (env := env3) ⟨⟨hfm2 hrp.1.2, hFnw⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hLq : env3.load 0 128 8 = q := by
    rw [Trace.eval_load (v := q.toNat) hqw', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hq0 : q ≠ 0 := by
    simp only [CondsOk, AllOf, and_true] at hc3
    have c1 := hc3.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env3.load 0 128 8) (env3.load 0 128 8))
      (BitVec.ofNat 64 0) = false at c1
    rw [FillTab.and64_self_apply, hLq] at c1
    intro he; subst he; exact absurd c1 (by decide)
  have hsv2 := hrp.1
  have hr14 : reg st2.data .r14 = BitVec.ofNat 64 perf := (hsv2.1 .r14 rfl).trans ((hm.regs _ _ hr14_1).trans hL0)
  have hr15 : reg st2.data .r15 = BitVec.ofNat 64 eff := (hsv2.1 .r15 rfl).trans ((hm.regs _ _ hr15_1).trans hL8)
  have hTv : BinOp.apply .add .W64 (reg st2.data .r14) (reg st2.data .r15) = BitVec.ofNat 64 X.T := by
    rw [hr14, hr15, Trace.add_ofNat_apply, hTT]
  have hk3' : Kept st2.data.dmem st3.data.dmem := hk3
  have hr0' : ∀ w ∈ wSlotsB.S2.mem, w.r = 0 := by rw [hmem3]; decide
  have hs3 : SameOutside st2.data.dmem st3.data.dmem (InRange (fb m0) 256) := fun q' hq ↦
    hu3 q' (not_written_below (N := 256) rfl (fun w hw ↦ ⟨hr0' w hw, by
      rw [hmem3] at hw; revert w; decide⟩) (by decide) hfbW hq)
  have hmid3 := hmid2.frame_writes hb0 hk3' hs3
  -- The frame's words at 153.
  have hw1 : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 312 → (o + 8 ≤ 128 ∨ 136 ≤ o) → (o + 8 ≤ 32 ∨ 40 ≤ o) →
      (o + 8 ≤ 64 ∨ 72 ≤ o) → WordAt st1.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} ho1 ho2 ho3 ho4 ho5 hw ↦
    walk_word hm3 hwf3 rfl hr0' ho2 (fun t ht w hw ↦ by
      rw [hmem3] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> simp only <;> omega) (hpw ho1 ho2 ho3 hw)
  have hw0 : ∀ {o v : Nat}, o + 8 ≤ 312 →
      (∀ t < 8, ∀ w ∈ wSlots.S2.mem, ¬ (w.off ≤ o + t ∧ o + t < w.off + w.n)) →
      WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v → WordAt st1.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v :=
    fun hon hnot hw ↦ walk_word hm hwf rfl hr0 hon hnot hw
  have hwr : ∀ {o : Nat} {sv : Sym}, o + 8 ≤ 312 → (∀ t < 8, findWrite 0 (o + t) wSlots.S2.mem = some (sv, t)) →
      WordAt st1.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 (sv.eval env).toNat :=
    fun hon hf ↦ FillDbl.wordAt_of_find (q := 0) hm rfl hon hf
  have hwr3 : ∀ {o : Nat} {sv : Sym}, o + 8 ≤ 312 → (∀ t < 8, findWrite 0 (o + t) wSlotsB.S2.mem = some (sv, t)) →
      WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 (sv.eval env3).toNat :=
    fun hon hf ↦ FillDbl.wordAt_of_find (q := 0) hm3 rfl hon hf
  have hlv := h.lv
  have hlvlt : lvOf pt < 256 := by unfold lvOf; omega
  have hHlt : hOf pt < 2 ^ 64 := by
    have : hOf pt ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by have := he.n63; omega)
    omega
  have hTN : (BitVec.ofNat 64 X.T).toNat = X.T := by rw [BitVec.toNat_ofNat]; omega
  have hHN : (BitVec.ofNat 64 (hOf pt)).toNat = hOf pt := by rw [BitVec.toNat_ofNat]; omega
  have W16 : WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 16) 8 (lvOf pt) := by
    have := hw1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (hwr (o := 16) (sv := .un (.zext .W8) .W32 (.load 0 72 1)) (by decide) (by rw [hmem1]; decide))
    have e : (Sym.un (.zext .W8) .W32 (.load 0 72 1)).eval env = BitVec.ofNat 64 (lvOf pt) := by
      show UnOp.apply (.zext .W8) .W32 (env.load 0 72 1) = _
      rw [Trace.eval_load (byte0 hlv hlvlt), zext8_apply _ hlvlt]
    rwa [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have W72 := hw1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (hw0 (o := 72) (by decide) (by rw [hmem1]; decide) hlv)
  have W32 : WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 32) 8 q.toNat := by
    have := hwr3 (o := 32) (sv := .load 0 128 8) (by decide) (by rw [hmem3]; decide)
    rwa [show (Sym.load 0 128 8).eval env3 = q from hLq] at this
  have W128 : WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 128) 8 q.toNat :=
    walk_word hm3 hwf3 rfl hr0' (by decide) (by rw [hmem3]; decide) hqw'
  have W40 : WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 40) 8 X.T := by
    have := hw1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (hwr (o := 40) (sv := tS) (by decide) (by rw [hmem1]; decide))
    rwa [htS, hTN] at this
  have W64 : WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 64) 8 X.T := by
    have := hwr3 (o := 64) (sv := .bin .add .W64 (.reg .r14) (.reg .r15)) (by decide) (by rw [hmem3]; decide)
    rwa [show (Sym.bin .add .W64 (.reg .r14) (.reg .r15)).eval env3 = BitVec.ofNat 64 X.T from hTv, hTN] at this
  have W96 : WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 96) 8 (128 * X.T) := by
    have := hw1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (hwr (o := 96) (sv := szS) (by decide) (by rw [hmem1]; decide))
    rwa [hsz hT57, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  have W104 : WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 104) 8 (hOf pt) := by
    have := hw1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (hwr (o := 104) (sv := .reg .r15) (by decide) (by rw [hmem1]; decide))
    rwa [show (Sym.reg .r15).eval env = BitVec.ofNat 64 (hOf pt) from h.r15, hHN] at this
  have W112 : WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 112) 8 hi.toNat := by
    have := hw1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (hwr (o := 112) (sv := .reg .r14) (by decide) (by rw [hmem1]; decide))
    rwa [show (Sym.reg .r14).eval env = hi from h.r14] at this
  have W120 : WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 120) 8 (hOf pt) := by
    have := hw1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (hwr (o := 120) (sv := .reg .r15) (by decide) (by rw [hmem1]; decide))
    rwa [show (Sym.reg .r15).eval env = BitVec.ofNat 64 (hOf pt) from h.r15, hHN] at this
  have W152 := hw1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (hw0 (o := 152) (by decide) (by rw [hmem1]; decide) h.out)
  have W160 := hw1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (hw0 (o := 160) (by decide) (by rw [hmem1]; decide) h.lowCap)
  have W168 := hw1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (hw0 (o := 168) (by decide) (by rw [hmem1]; decide) h.lowPtr)
  have W176 := hw1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (hw0 (o := 176) (by decide) (by rw [hmem1]; decide) h.lowLen)
  have hptr : ∀ {o j : Nat}, o + 8 ≤ 312 → (∀ t < 8, findWrite 0 (o + t) wSlots.S2.mem = some (.ptr 0 j, t)) →
      136 ≤ o →
      WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 (fb m0 + BitVec.ofNat 64 j).toNat := fun {o j} hon hf h3 ↦
    hw1 (by omega) hon (.inr h3) (.inr (by omega)) (.inr (by omega)) (hwr hon hf)
  have W200 := hptr (o := 200) (j := 216) (by decide) (by rw [hmem1]; decide) (by decide)
  have W208 := hptr (o := 208) (j := 15) (by decide) (by rw [hmem1]; decide) (by decide)
  have W216 := hptr (o := 216) (j := 104) (by decide) (by rw [hmem1]; decide) (by decide)
  have W224 := hptr (o := 224) (j := 160) (by decide) (by rw [hmem1]; decide) (by decide)
  have W248 := hptr (o := 248) (j := 72) (by decide) (by rw [hmem1]; decide) (by decide)
  have W232 : WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 232) 8 (reg m0 .rsi).toNat := by
    have := hw1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (hwr (o := 232) (sv := .reg .rbx) (by decide) (by rw [hmem1]; decide))
    rwa [show (Sym.reg .rbx).eval env = reg m0 .rsi from h.rbx] at this
  have W240 : WordAt st3.data.dmem (fb m0 + BitVec.ofNat 64 240) 8 table.length := by
    have := hw1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (hwr (o := 240) (sv := .reg .r12) (by decide) (by rw [hmem1]; decide))
    rwa [show (Sym.reg .r12).eval env = reg m0 .rdx from h.r12, he.len] at this
  have hwords3 : ∀ w ∈ tlsWords m0 pt p hi q X.T table.length, WordAt st3.data.dmem w.1 8 w.2 := by
    simp only [tlsWords, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨W16, W72, W32, W128, W40, W64, W96, W104, W112, W120, W152, W160, W168, W176, W200, W208, W216,
      W224, W232, W240, W248⟩
  have hsv1 := hsv2.1
  have hla0 : LiveApart σc st.data.dmem := hmid.frame.2.2.1
  have hla3 : LiveApart σ2 st3.data.dmem := hmid3.frame.2.2.1
  have hla2 : LiveApart σ2 st2.data.dmem := hmid2.frame.2.2.1
  -- `low` and `high`: blocks of the run, their bytes as at `st`.
  have hnl2 : ∀ i < X.T, ∀ x, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 x →
      RtMem σc X.T linesc st1.data.dmem x := fun i hi x hx ↦ .inr (.inr ⟨i, hi, hx⟩)
  have hlow2 := h.low.step hla1 (hsub2 _ h.low.live) hnl2
  have hhi2 := h.high.step hla1 (hsub2 _ h.high.live) hnl2
  have hkeepB : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → ∀ x, InRange a n x →
      st3.data.dmem.get? x = st.data.dmem.get? x := fun {a n} hb x hx ↦ by
    have hg : Gf σ X lines m0 x := by obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx; exact hb.gf j hj
    have hns := hb0.gf_not_stack hg
    have hfr : ¬ InRange (fb m0) 256 x := fun hin ↦ hns (hb0.fb_scratch (by unfold InRange at hin ⊢; omega))
    have hb1 := hb.byte hla1 hx
    rw [hs3 x hfr, KeccakGkr.Frame.get_eq hng' hb1.1 (fun hw ↦ hw.elim
        (fun hs ↦ hns (hb0.callee_scratchRet hrsp1' hTc (FillTab.scratchRet_of_scratch hs)).1)
        (fun ho ↦ by
          rw [hrdi1'] at ho
          obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange ho
          exact hns (houtS j hj))) (fun h ↦ h) hb1.2.1, hs1 x hfr]
  have hneq : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → (q, 128 * X.T) ≠ (a, n) :=
    fun {a n} hb he' ↦ by
      have hqa : q = a := congrArg Prod.fst he'
      have hb1 := hb.byte hla1 (q := a + BitVec.ofNat 64 0) (FillTab.inRange_add_of_lt hb.pos)
      rcases (hha.2.2 0 hSz).1 with ho | hn' | hf
      · exact hb1.1 (hqa ▸ ho)
      · exact KeccakGkr.not_isNone_of_isSome hb1.2.1 (hqa ▸ hn')
      · exact hf
  have hapart : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → ∀ x, InRange a n x →
      ¬ InRange q (128 * X.T) x := fun {a n} hb x hx hq ↦
    live_not_both hla2 hqLive (hsub2 _ hb.live) (hneq hb) hq hx
  -- The end: the slots' tags clear.
  have hgeo : ZGeo m0 q X.T st3.data.dmem :=
    ⟨hT57, fun i hi ↦ hk3' _ (hha.1 i hi), hha.2.1,
      fun x hx hfx ↦ hb0.gf_not_stack (by obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx; exact hqGf j hj)
        (hb0.fb_scratch hfx),
      fun i hi ↦ hk3' _ (hfm2 hrp.1.2 i hi), hFnw⟩
  have hv12 : reg st3.data .r12 = reg m0 .rdx :=
    (reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep3 (by simp)).trans ((hsv1 .r12 rfl).trans
      ((reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep1 (by simp)).trans h.r12))
  have hvbp : reg st3.data .rbp = BitVec.ofNat 64 (2 ^ 63) :=
    (reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep3 (by simp)).trans ((hsv1 .rbp rfl).trans
      ((hm.regs _ _ hrbp1).trans rfl))
  have hvbx : reg st3.data .rbx = BitVec.ofNat 64 144115188075855868 :=
    (reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep3 (by simp)).trans ((hsv1 .rbx rfl).trans
      (hm.regs _ _ hrbx1))
  have hv14 : reg st3.data .r14 = BitVec.ofNat 64 perf :=
    (reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep3 (by simp)).trans hr14
  have hv15 : reg st3.data .r15 = BitVec.ofNat 64 eff :=
    (reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep3 (by simp)).trans hr15
  have hvcx : reg st3.data .rcx = BitVec.ofNat 64 X.T := (hm3.regs _ _ hrcx3).trans hTv
  have fin : ∀ st', ZOut 193 k m0 q X.T st3.data.dmem (BitVec.ofNat 64 (2 ^ 63)) (reg m0 .rdx) X.T st' →
      Eventually (step1 Host.exe) R st' := fun st' hz ↦ by
    have hz' := hz.mem
    have hmidF := hmid3.writes hz'.kept hz'.same (fun x hx ↦ (hslB.byte hla3 hx).2.1) fun x hx ↦ by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
      have hg := hqGf j hj
      have hb := hslB.byte hla3 hx
      refine ⟨hg.elim (fun hl ↦ .inr (.inr (.inl (.inr (.inr hl))))) (fun hb ↦ .inr (.inr (.inr hb))), hb.1,
        FillTab.gotApart_byte ((hmid3.frame.2.2.2.2.2.1).2.1 _ hqLive) hha.2.1 hj,
        hmid3.gf_not_shared hb0 hg hb.2.2, fun hin ↦ hb0.gf_not_stack hg (hb0.fb_scratch (by
          rw [Runtime.inRange_iff (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)] at hin
          rw [Runtime.inRange_iff hfbW]; omega))⟩
    have hkF : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → ∀ x, InRange a n x →
        st'.data.dmem.get? x = st.data.dmem.get? x := fun hb x hx ↦
      (hz'.same x (hapart hb x hx)).trans (hkeepB hb x hx)
    exact cont st' σ2 linesc q {
      pc := hz.pc, rsp := hz.rsp, df := hz.df
      r12 := hz.r12, r13 := hz.r13, rbp := hz.rbp, T57 := hT57, mid := hmidF
      words := fun w hw ↦ (hwords3 w hw).of_agree fun i hi ↦ hz'.same _ fun hq ↦ by
        simp only [tlsWords, List.mem_cons, List.not_mem_nil, or_false] at hw
        have hfr : InRange (fb m0) 312 (w.1 + BitVec.ofNat 64 i) := by
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl <;>
          · rw [FillDbl.addr_ofNat_add]; exact FillTab.inRange_add_of_lt (by omega)
        exact hgeo.apart _ hq hfr
      low := hlow2
      lowVal := fun threads ↦ by
        rw [← h.lowVal threads]
        exact weightsAt_congr' fun i hi ↦ hkF h.low _ (FillTab.inRange_add_of_lt hi)
      high := hhi2
      highVal := fun x hx ↦ FillDbl.eAt_of_agree (h.highVal x hx) fun t ht ↦ by
        rw [FillDbl.addr_ofNat_add]
        exact hkF h.high _ (FillTab.inRange_add_of_lt (by omega))
      slots := hslB
      slAl := by have := hqal; rwa [hrsi1'] at this
      tags := hz'.tags
      slLow := hapart h.low
      slHigh := hapart h.high
      lowHigh := h.lowHigh
      fresh := h.fresh.trans (NewLiveIn.of_sub (σ' := σ2) (e := [(q, 128 * X.T)]) fun b hb ↦ by
        rw [hlive2] at hb
        exact (List.mem_cons.mp hb).symm.imp_right List.mem_singleton.mpr) }
  -- From 182: the last `T % 4` tags.
  have h182 : ∀ st', ZOut 182 k m0 q X.T st3.data.dmem (BitVec.ofNat 64 (2 ^ 63)) (reg m0 .rdx)
      (4 * (X.T / 4)) st' → Eventually (step1 Host.exe) R st' := fun st' hz ↦ by
    obtain ⟨hax, hcx, hdx, hsp, hmem, hkeep⟩ := zero1hFacts
    refine fr_then hp wZero1h hz.pc hz.rsp (fun i hi ↦ hz.mem.kept _ (hgeo.fmap i hi)) hFnw (fun _ ↦ 0) 0
      (by simp [AllOf, Stop.RetOk]) ⟨fun st5 h5' hk5 hu5 ↦ ?_, trivial⟩
    obtain ⟨hm5, -, hpc5⟩ := h5'
    have hregs : ∀ r ∈ [Reg64.rbp, .r12, .r13], reg st5.data r = reg st'.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm5.regs r v h) hkeep hr
    have hT4 : X.T % 4 < 4 := Nat.mod_lt _ (by decide)
    refine zero1_loop hp hgeo fin (X.T % 4) 0 rfl st5 {
      pc := hpc5
      rsp := by show st5.data.regs.get64 .rsp = _; rw [hm5.regs _ _ hsp]; rfl
      df := hm5.df.trans hz.df
      rcx := by
        show st5.data.regs.get64 .rcx = _
        rw [hm5.regs _ _ hcx]
        show BinOp.apply .add .W64 (reg st'.data .r13) (BinOp.apply .shl .W64 (reg st'.data .rcx)
          (BitVec.ofNat 64 7)) = _
        rw [hz.r13, hz.rcx rfl, Trace.shl_apply _ _ (by decide), Trace.add_apply,
          show 2 ^ 7 * (4 * (X.T / 4)) = 128 * (4 * (X.T / 4)) by norm_num]
      rax := by
        show st5.data.regs.get64 .rax = _
        rw [hm5.regs _ _ hax]
        show BinOp.apply .shl .W32 (reg st'.data .rax) (BitVec.ofNat 64 7) = _
        rw [hz.rax rfl, shl32_7 _ hT4]
      rdx := by show st5.data.regs.get64 .rdx = _; rw [hm5.regs _ _ hdx]; rfl
      r13 := (hregs .r13 (by simp)).trans hz.r13
      rbp := (hregs .rbp (by simp)).trans hz.rbp
      r12 := (hregs .r12 (by simp)).trans hz.r12
      lt := Nat.pos_of_ne_zero (hz.nz rfl)
      mem := hz.mem.of_eq hk5 fun x ↦ hu5 x fun ⟨w, hw, _⟩ ↦ by rw [hmem] at hw; simp at hw }
  -- The zeroing's split.
  obtain ⟨hzax, hzcx, hzdx, hzbx, hz13, hzsp, hzax2, hzcx2, hz132, hzsp2, hzm1, hzm2, hzk1, hzk2⟩ := zeroFacts
  have hrsp3' : rspOf st3.data = fb m0 + 8#64 := by
    show st3.data.regs.get64 .rsp = _; rw [hm3.regs _ _ hrsp3]; rfl
  refine fr_then hp wZero hpc3 hrsp3' (hgeo.fmap) hFnw (fun _ ↦ 0) 0 (by simp [AllOf, Stop.RetOk])
    ⟨fun st4 h4 _ _ ↦ ?_, fun st4 h4 hk4 hu4 ↦ ?_, fun st4 h4 hk4 hu4 ↦ ?_, trivial⟩
  · obtain ⟨-, hc, -⟩ := h4
    simp only [CondsOk, AllOf, and_true] at hc
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st3.data .rcx) (reg st3.data .rcx))
      (BitVec.ofNat 64 0) = true at hc
    rw [FillTab.and64_self_apply, hvcx, Trace.eq_apply hT64 (by decide)] at hc
    simp only [decide_eq_true_eq] at hc
    omega
  · obtain ⟨hm4, hc, hpc4⟩ := h4
    simp only [CondsOk, AllOf, and_true] at hc
    obtain ⟨c1, -⟩ := hc
    change (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (reg st3.data .r15)
      (reg st3.data .r14)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3)) = true at c1
    rw [hv14, hv15, Trace.add_ofNat_apply, show eff + perf = X.T by omega, sub_apply hT1 hT64,
      Trace.ult_apply (by omega) (by decide)] at c1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1
    set env4 := Env.ofMachine st3.data [(fb m0, 312)] (fun _ ↦ 0) 0
    have hL32 : env4.load 0 32 8 = q := by rw [Trace.eval_load (v := q.toNat) W32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hL40 : env4.load 0 40 8 = BitVec.ofNat 64 X.T := Trace.eval_load W40
    have hregs : ∀ r ∈ [Reg64.rbp, .r12], reg st4.data r = reg st3.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm4.regs r v h) hzk1 hr
    refine zero4_loop hp hgeo (vbp := BitVec.ofNat 64 (2 ^ 63)) (v12 := reg m0 .rdx)
      (fun i st5 n hi hz ↦ hi.elim (fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact fin st5 hz)
        (fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact h182 st5 hz)) _ 0 rfl st4 {
      pc := hpc4
      rsp := by show st4.data.regs.get64 .rsp = _; rw [hm4.regs _ _ hzsp]; rfl
      df := hm4.df.trans (hm3.df.trans hdf2)
      rcx := hm4.regs _ _ hzcx
      rdx := by
        show st4.data.regs.get64 .rdx = _
        rw [hm4.regs _ _ hzdx]
        show BinOp.apply .add .W64 (env4.load 0 32 8) (BitVec.ofNat 64 384) = _
        rw [hL32, Trace.add_apply]
      rbx := by
        show st4.data.regs.get64 .rbx = _
        rw [hm4.regs _ _ hzbx]
        show BinOp.apply .and .W64 (reg st3.data .rbx) (env4.load 0 40 8) = _
        rw [hvbx, hL40, andMask_apply hT57]
      rax := by
        show st4.data.regs.get64 .rax = _
        rw [hm4.regs _ _ hzax]
        show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env4.load 0 40 8)) (BitVec.ofNat 64 3) = _
        rw [hL40, and3_apply]
      r13 := (hm4.regs _ _ hz13).trans hL32
      rbp := (hregs .rbp (by simp)).trans hvbp
      r12 := (hregs .r12 (by simp)).trans hv12
      lt := by omega
      mem := ⟨hk4, fun x _ ↦ hu4 x fun ⟨w, hw, _⟩ ↦ by rw [hzm1] at hw; simp at hw, fun w hw ↦ absurd hw (by omega)⟩ }
  · obtain ⟨hm4, hc, hpc4⟩ := h4
    simp only [CondsOk, AllOf, and_true] at hc
    obtain ⟨c1, -⟩ := hc
    change (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (reg st3.data .r15)
      (reg st3.data .r14)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3)) = false at c1
    rw [hv14, hv15, Trace.add_ofNat_apply, show eff + perf = X.T by omega, sub_apply hT1 hT64,
      Trace.ult_apply (by omega) (by decide)] at c1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c1
    set env4 := Env.ofMachine st3.data [(fb m0, 312)] (fun _ ↦ 0) 0
    have hL40 : env4.load 0 40 8 = BitVec.ofNat 64 X.T := Trace.eval_load W40
    have hL32 : env4.load 0 32 8 = q := by rw [Trace.eval_load (v := q.toNat) W32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hregs : ∀ r ∈ [Reg64.rbp, .r12], reg st4.data r = reg st3.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm4.regs r v h) hzk2 hr
    exact h182 st4 {
      pc := hpc4
      rsp := by show st4.data.regs.get64 .rsp = _; rw [hm4.regs _ _ hzsp2]; rfl
      df := hm4.df.trans (hm3.df.trans hdf2)
      r13 := (hm4.regs _ _ hz132).trans hL32
      rbp := (hregs .rbp (by simp)).trans hvbp
      r12 := (hregs .r12 (by simp)).trans hv12
      rax := fun _ ↦ by
        show st4.data.regs.get64 .rax = _
        rw [hm4.regs _ _ hzax2]
        show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (env4.load 0 40 8)) (BitVec.ofNat 64 3) = _
        rw [hL40, and3_apply]
      rcx := fun _ ↦ (hm4.regs _ _ hzcx2).trans (by rw [show 4 * (X.T / 4) = 0 by omega]; rfl)
      nz := fun _ ↦ by omega
      mem := ⟨hk4, fun x _ ↦ hu4 x fun ⟨w, hw, _⟩ ↦ by rw [hzm2] at hw; simp at hw, fun w hw ↦ absurd hw (by omega)⟩ }

end

end ProverX64V3Clmul.Mle.EvalPar
