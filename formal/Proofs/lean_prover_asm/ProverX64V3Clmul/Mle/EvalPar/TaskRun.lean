module

public import ProverX64V3Clmul.Mle.EvalPar.SlotsRun
public meta import ProverX64V3Clmul.Mle.EvalPar.Exec

/-!
# `mle_eval_par`'s `IN_TASK` (x86-64)

From `AtTls` (directive 193): the closure's environment in the frame (`goWords`), `__tls_get_addr`
on `IN_TASK`'s `tls_index`, `IN_TASK` tested (clear) and set, the rows `len >> low_vars`, and the
split (`task_spec`): fewer than two rows or threads to the inline path (333), else to `POOL` (220),
`AtGo`. `AtGo` keeps the memory `dz` from before the set: the machine's agrees with it but at
`IN_TASK`, which holds `1`.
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

@[expose] public section

/-- The frame's words at the dispatch: `tlsWords`, and the slots' view `(sl, 1, T)` at `F + 120`, the
environment's two words at `F + 176`. -/
def goWords (m0 : MachineData) (pt : List E) (p hi sl : BitVec 64) (T tl : Nat) : List (BitVec 64 × Nat) :=
  tlsWords m0 pt p hi sl T tl ++ [(fb m0 + BitVec.ofNat 64 136, 1), (fb m0 + BitVec.ofNat 64 144, T),
    (fb m0 + BitVec.ofNat 64 184, (fb m0 + BitVec.ofNat 64 128).toNat),
    (fb m0 + BitVec.ofNat 64 192, (fb m0 + BitVec.ofNat 64 200).toNat)]

/-- **At the dispatch** (directive `i`, 333 or 220): RSP `F`, R14 `IN_TASK`, R12 the rows, R13 the slots, RBX `T`, RBP
`CLOSED`; the machine's memory is `dz` but at `IN_TASK`, which holds `1`; `dz` holds the run's state,
the frame's words, the three blocks and their contents. -/
structure AtGo [Host] (i k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (m0 : MachineData) (σc : RtState)
    (linesc : Nat → BitVec 64 × Nat) (pt : List E) (tl : Nat) (p hi sl : BitVec 64) (dz : DataMem)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  r14 : reg st.data .r14 = X.it
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tl / 2 ^ lvOf pt)
  r13 : reg st.data .r13 = sl
  rbx : reg st.data .rbx = BitVec.ofNat 64 X.T
  rbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ 63)
  agree : ∀ q, q ≠ X.it → st.data.dmem.get? q = dz.get? q
  itSet : st.data.dmem.get? X.it = some 1
  T57 : X.T < 2 ^ 57
  mid : Mid rt S σ X lines m0 σc linesc { st.data with dmem := dz }
  words : ∀ w ∈ goWords m0 pt p hi sl X.T tl, WordAt dz w.1 8 w.2
  low : Blk σ X lines m0 σc linesc p (192 * w8Of pt)
  lowVal : ∀ threads, weightsAt dz p (w8Of pt) = ProverAsm.Mle.packedEq threads (pt.take (lvOf pt))
  high : Blk σ X lines m0 σc linesc hi (24 * hOf pt)
  highVal : ∀ x < hOf pt,
    EAt dz (hi + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight (pt.drop (lvOf pt)) x)
  slots : Blk σ X lines m0 σc linesc sl (128 * X.T)
  slAl : sl.toNat % 128 = 0
  tags : ∀ w < X.T, WordAt dz (sl + BitVec.ofNat 64 (128 * w)) 8 0
  slLow : ∀ x, InRange p (192 * w8Of pt) x → ¬ InRange sl (128 * X.T) x
  slHigh : ∀ x, InRange hi (24 * hOf pt) x → ¬ InRange sl (128 * X.T) x
  lowHigh : ∀ x, InRange p (192 * w8Of pt) x → ¬ InRange hi (24 * hOf pt) x
  fresh : NewLiveIn σ σc X.T lines linesc [(p, 192 * w8Of pt), (hi, 24 * hOf pt), (sl, 128 * X.T)]

end

/-! ## `IN_TASK` -/

/-- `shr` by a count below `64`. -/
private theorem shr_apply_toNat (x : BitVec 64) {c : Nat} (hc : c < 64) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 c)).toNat = x.toNat / 2 ^ c := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 c) = c := by
    unfold shiftCount shiftMask
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  exact (BitVec.toNat_ushiftRight x c).trans (Nat.shiftRight_eq_div_pow _ _)

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {table : List K} {pt : List E}

/-- **`IN_TASK` tested and set, and the split**, after `__tls_get_addr` (directive 204). -/
theorem task_split (hp : Placed code k) (he : Ent rt S Sc σ X lines m0 table pt)
    (hb0 : Base rt S Sc σ X lines m0) {σc : RtState} {linesc : Nat → BitVec 64 × Nat}
    {p hi sl : BitVec 64} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 204))
    (hrsp : rspOf st.data = fb m0 + 8#64) (hdf : st.data.df = false)
    (hrax : reg st.data .rax = X.tb + BitVec.ofNat 64 X.dtp) (hr12 : reg st.data .r12 = reg m0 .rdx)
    (hr13 : reg st.data .r13 = sl) (hrbx : reg st.data .rbx = BitVec.ofNat 64 X.T) (hrbp : reg st.data .rbp = BitVec.ofNat 64 (2 ^ 63))
    (hT57 : X.T < 2 ^ 57) (hmid : Mid rt S σ X lines m0 σc linesc st.data)
    (hW : ∀ w ∈ goWords m0 pt p hi sl X.T table.length, WordAt st.data.dmem w.1 8 w.2)
    (hlow : Blk σ X lines m0 σc linesc p (192 * w8Of pt))
    (hlowV : ∀ threads, weightsAt st.data.dmem p (w8Of pt) =
      ProverAsm.Mle.packedEq threads (pt.take (lvOf pt)))
    (hhigh : Blk σ X lines m0 σc linesc hi (24 * hOf pt))
    (hhighV : ∀ x < hOf pt, EAt st.data.dmem (hi + BitVec.ofNat 64 (24 * x))
      (ProverAsm.Mle.eqWeight (pt.drop (lvOf pt)) x))
    (hslots : Blk σ X lines m0 σc linesc sl (128 * X.T)) (hslAl : sl.toNat % 128 = 0)
    (htags : ∀ w < X.T, WordAt st.data.dmem (sl + BitVec.ofNat 64 (128 * w)) 8 0)
    (hslLow : ∀ x, InRange p (192 * w8Of pt) x → ¬ InRange sl (128 * X.T) x)
    (hslHigh : ∀ x, InRange hi (24 * hOf pt) x → ¬ InRange sl (128 * X.T) x)
    (hlowHigh : ∀ x, InRange p (192 * w8Of pt) x → ¬ InRange hi (24 * hOf pt) x)
    (hfresh : NewLiveIn σ σc X.T lines linesc [(p, 192 * w8Of pt), (hi, 24 * hOf pt), (sl, 128 * X.T)])
    {R : MachineState → Prop}
    (inline : ∀ st' σc dz, AtGo 333 k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st' →
      Eventually (step1 Host.exe) R st')
    (pool : ∀ st' σc dz, 2 ≤ table.length / 2 ^ lvOf pt → 2 ≤ X.T →
      AtGo 220 k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hFnw := hb0.fb_noWrap
  set d := st.data.dmem with hd
  have hdisp := hmid.disp
  have hpub := hdisp.pub
  obtain ⟨perf, eff, hperf, heff, hTT, hT1⟩ := TopologyAt.counts hpub.topo
  have hitS : X.Shared linesc d X.it := .inr (.inl (.inr (.inl (FillTab.inRange_self _))))
  have hfr_it : ∀ q, InRange (fb m0) 312 q → q ≠ X.it := fun q hq he ↦
    (hmid.stack hb0 (hb0.fb_scratch hq)).2.2.1 (he ▸ hitS)
  have htopoS : ∀ i < 20, X.Shared linesc d (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (.inl (.inl (Runtime.inRange_add (by decide) hi))))
  have A01 : Apart (fb m0) 312 (addrOf topologyLabel) 20 :=
    EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦
      (hmid.stack hb0 (hb0.fb_scratch hin)).2.2.1 (htopoS j hj)
  have A02 : Apart (fb m0) 312 X.it 1 := EqTabSer.apart_of_out (by decide) (by decide) hFnw
    fun j hj hin ↦ hfr_it _ hin (by
      obtain rfl : j = 0 := (by omega)
      exact BitVec.add_zero _)
  have A12 : Apart (addrOf topologyLabel) 20 X.it 1 :=
    EqTabSer.apart_of_out (by decide) (by decide) hpub.topoNw fun j hj hin ↦ hpub.itStatics (by
      obtain rfl : j = 0 := (by omega)
      rw [BitVec.add_zero] at hin
      exact .inl hin)
  set env : Env := { Env.ofMachine st.data [(fb m0, 312), (addrOf topologyLabel, 20), (X.it, 1)]
    (fun _ ↦ 0) 0 with roRegions := [1] } with henv
  have hitM : (d.get? X.it).isSome := by
    have := hpub.inTask.1 0 (by decide); rwa [BitVec.add_zero] at this
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hmid.fb_mapped hb0, hFnw⟩, ⟨TopologyAt.mapped hpub.topo, hpub.topoNw⟩,
      ⟨fun i hi ↦ by
        obtain rfl : i = 0 := (by omega)
        show (d.get? (X.it + BitVec.ofNat 64 0)).isSome = true
        rw [BitVec.add_zero]; exact hitM, X.it.isLt⟩, trivial⟩ fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq3 := (List.getElem?_eq_some_iff.mp h1).1
    have hq3' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at hq3 hq3'
    simp only [env, List.mem_singleton] at hq
    interval_cases q <;> interval_cases q' <;>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2 hne hq <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2 <;>
      first | exact (hne rfl).elim | exact (hq trivial).elim | exact A01 | exact A02 |
        exact Trace.apart_symm A02 | exact Trace.apart_symm A12
  have hm0 : Match env taskS st.data :=
    match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8; exact hrsp, trivial⟩
      ⟨rfl, trivial⟩ trivial
      ⟨by
        show BinOp.apply .add .W64 (reg st.data .rax) (addrOf inTaskDtpoffLabel) = X.it + BitVec.ofInt 64 0
        rw [Trace.add_apply, hrax, Trace.add_ofInt_zero]
        rfl, trivial⟩
  have hL16 : env.load 1 16 4 = BitVec.ofNat 64 0 := Trace.eval_load (TopologyAt.once hpub.topo)
  have hL0 : env.load 1 0 8 = BitVec.ofNat 64 perf :=
    Trace.eval_load (by show WordAt d (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                        rw [BitVec.add_zero]; exact hperf)
  have hL8 : env.load 1 8 8 = BitVec.ofNat 64 eff := Trace.eval_load heff
  have hLit : env.load 2 0 1 = BitVec.ofNat 64 0 :=
    Trace.eval_load (by show WordAt d (X.it + BitVec.ofNat 64 0) 1 0; rw [BitVec.add_zero]; exact hpub.inTask)
  have hLlv : env.load 0 16 8 = BitVec.ofNat 64 (lvOf pt) := Trace.eval_load
    (hW (fb m0 + BitVec.ofNat 64 16, lvOf pt) (by simp [goWords, tlsWords]))
  have hlv64 : lvOf pt < 64 := by unfold lvOf; omega
  have htl : (reg m0 .rdx).toNat = table.length := he.len
  have hrows : (Sym.bin .shr .W64 (.reg .r12) (.load 0 16 8)).eval env =
      BitVec.ofNat 64 (table.length / 2 ^ lvOf pt) := by
    show BinOp.apply .shr .W64 (reg st.data .r12) (env.load 0 16 8) = _
    rw [hLlv]
    refine BitVec.eq_of_toNat_eq ?_
    rw [shr_apply_toNat _ hlv64, hr12, htl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by rw [← htl]; exact (reg m0 .rdx).isLt)
  -- What each path out leaves.
  have out : ∀ (S' : SState), S' ∈ [wTask.S2, wTask.S3] → ∀ st' : MachineState,
      Match env S' st'.data → ∀ i, st'.pc = Host.addrOf (k + i) →
      AtGo i k rt S σ X lines m0 σc linesc pt table.length p hi sl d st' := by
    intro S' hS' st' hm i hpc'
    obtain ⟨hr14, hr12', hsp, hmem, hkeep⟩ := mleTaskFacts S' hS'
    have hreg : ∀ q ∈ [Reg64.rbx, .rbp, .r13], reg st'.data q = reg st.data q :=
      fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep hq
    have hagree : ∀ q, q ≠ X.it → st'.data.dmem.get? q = d.get? q := fun q hq ↦
      hm.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ by
        rw [hmem] at hw
        simp only [List.mem_singleton] at hw
        subst hw
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        have := X.it.isLt
        simp at h1 h2
        exact hq (BitVec.eq_of_toNat_eq (by omega))
    have hset : st'.data.dmem.get? X.it = some 1 := by
      have := hm.mem 2 X.it 1 rfl 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this, memByte, hmem]
      simp [findWrite, Sym.byteOf, Sym.eval]
    exact {
      pc := hpc'
      rsp := by
        show st'.data.regs.get64 .rsp = _
        rw [hm.regs _ _ hsp]
        rfl
      df := hm.df.trans hdf
      r14 := by
        show st'.data.regs.get64 .r14 = _
        rw [hm.regs _ _ hr14]
        show BinOp.apply .add .W64 (reg st.data .rax) (addrOf inTaskDtpoffLabel) = X.it
        rw [Trace.add_apply, hrax]
        rfl
      r12 := by
        show st'.data.regs.get64 .r12 = _
        rw [hm.regs _ _ hr12']
        exact hrows
      r13 := (hreg .r13 (by simp)).trans hr13
      rbx := (hreg .rbx (by simp)).trans hrbx
      rbp := (hreg .rbp (by simp)).trans hrbp
      agree := hagree
      itSet := hset
      T57 := hT57
      mid := hmid.congr rfl
      words := hW
      low := hlow
      lowVal := hlowV
      high := hhigh
      highVal := hhighV
      slots := hslots
      slAl := hslAl
      tags := htags
      slLow := hslLow
      slHigh := hslHigh
      lowHigh := hlowHigh
      fresh := hfresh }
  have hrowsN : table.length / 2 ^ lvOf pt < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by rw [← htl]; exact (reg m0 .rdx).isLt)
  refine walk_then hp wTask hwf (by simp [AllOf, Stop.RetOk]) hpc hm0
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · -- `IN_TASK` set: it is clear.
    obtain ⟨-, ⟨hc, -⟩, -⟩ := h1
    change (!CmpOp.apply .eq .W8 (env.load 2 0 1) (BitVec.ofNat 64 0)) = true at hc
    rw [hLit] at hc
    exact absurd hc (by decide)
  · -- `TOPOLOGY` uninitialized: it is.
    obtain ⟨-, ⟨hc, -⟩, -⟩ := h1
    change (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 16 4) (env.load 1 16 4))
      (BitVec.ofNat 64 0)) = true at hc
    rw [hL16] at hc
    exact absurd hc (by decide)
  · -- One row or none: inline.
    obtain ⟨hm, -, hpc'⟩ := h1
    exact inline st1 σc d (out _ (by simp) st1 hm 333 hpc')
  · -- One thread: inline.
    obtain ⟨hm, -, hpc'⟩ := h1
    exact inline st1 σc d (out _ (by simp) st1 hm 333 hpc')
  · -- The pool.
    obtain ⟨hm, ⟨hc1, hc2, -⟩, hpc'⟩ := h1
    change (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 1 8 8) (env.load 1 0 8))
      (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.load 1 8 8)
        (env.load 1 0 8)) (BitVec.ofNat 64 1)) = false at hc1
    change CmpOp.apply .ult .W64 ((Sym.bin .shr .W64 (.reg .r12) (.load 0 16 8)).eval env)
      (BitVec.ofNat 64 2) = false at hc2
    rw [hL8, hL0, Trace.add_ofNat_apply, show BitVec.ofNat 64 (eff + perf) =
      BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) from BitVec.eq_of_toNat_eq (by simp),
      Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide),
      Trace.eq_apply (Nat.mod_lt _ (by decide)) (by decide)] at hc1
    rw [hrows, Trace.ult_apply hrowsN (by decide)] at hc2
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hc1 hc2
    have : 2 ≤ (eff + perf) % 2 ^ 64 := by omega
    have : (eff + perf) % 2 ^ 64 ≤ eff + perf := Nat.mod_le _ _
    exact pool st1 σc d (by omega) (by omega) (out _ (by simp) st1 hm 220 hpc')

/-- **`IN_TASK` tested and set, and the split**: from `AtTls`, the closure's words, the call of
`__tls_get_addr`, then `task_split`. -/
theorem task_spec (hp : Placed code k) (htls : TlsGetAddrSpec rt Sc X.tb)
    (hplt : PltJmp "__tls_get_addr")
    (he : Ent rt S Sc σ X lines m0 table pt) (hb0 : Base rt S Sc σ X lines m0) {σc : RtState}
    {linesc : Nat → BitVec 64 × Nat}
    {p hi sl : BitVec 64} {st : MachineState}
    (h : AtTls k rt S σ X lines m0 σc linesc pt table.length p hi sl st) {R : MachineState → Prop}
    (inline : ∀ st' σc dz, AtGo 333 k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st' →
      Eventually (step1 Host.exe) R st')
    (pool : ∀ st' σc dz, 2 ≤ table.length / 2 ^ lvOf pt → 2 ≤ X.T →
      AtGo 220 k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hFnw := hb0.fb_noWrap
  have hfbW : (fb m0).toNat + 312 ≤ 2 ^ 64 := hFnw
  have hTc : Sc + 304 ≤ S := by omega
  have hmid := h.mid
  have hw : ∀ {o v : Nat}, (fb m0 + BitVec.ofNat 64 o, v) ∈ tlsWords m0 pt p hi sl X.T table.length →
      WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun hm ↦ h.words _ hm
  have W40 : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 40) 8 X.T := hw (by simp [tlsWords])
  have hT64 : X.T < 2 ^ 64 := by have := h.T57; omega
  -- The closure's words and the call.
  obtain ⟨hdi1, hsp1, hbx1, hmem1, hkeep1⟩ := tlsFacts
  refine fr_then hp wTls h.pc h.rsp (hmid.fb_mapped hb0) hFnw (fun _ ↦ 0) (Host.addrOf (k + 204)).toBitVec
    (by simp [AllOf, Stop.RetOk]) ⟨fun st1 h1' hk1 hu1 ↦ ?_, trivial⟩
  have hTc : Sc + 304 ≤ S := by omega
  obtain ⟨hm1, -, hpc1, hret1⟩ := h1'
  set env1 := Env.ofMachine st.data [(fb m0, 312)] (fun _ ↦ 0) (Host.addrOf (k + 204)).toBitVec
  have hwf1 : env1.WFRo := (Env.wf_of (env := env1) ⟨⟨hmid.fb_mapped hb0, hFnw⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hrsp1 : rspOf st1.data = fb m0 := by
    show st1.data.regs.get64 .rsp = _; rw [hm1.regs _ _ hsp1]; exact Trace.add_ofInt_zero _
  have hr0 : ∀ w ∈ wTls.S0.mem, w.r = 0 := by rw [hmem1]; decide
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InRange (fb m0) 256) := fun q hq ↦
    hu1 q (not_written_below (N := 256) rfl (fun w hw ↦ ⟨hr0 w hw, by
      rw [hmem1] at hw; revert w; decide⟩) (by decide) hfbW hq)
  have hmid1 := hmid.frame_writes hb0 hk1 hs1
  have hL40 : env1.load 0 40 8 = BitVec.ofNat 64 X.T := Trace.eval_load W40
  have hTN : (BitVec.ofNat 64 X.T).toNat = X.T := by rw [BitVec.toNat_ofNat]; omega
  have hkw : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 312 → (o + 8 ≤ 128 ∨ 152 ≤ o) → (o + 8 ≤ 184 ∨ 200 ≤ o) →
      WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v → WordAt st1.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v :=
    fun {o v} _ ho2 ho3 ho4 hw' ↦ walk_word hm1 hwf1 rfl hr0 ho2 (fun t ht w hw ↦ by
      rw [hmem1] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega) hw'
  have hwr : ∀ {o : Nat} {sv : Sym}, o + 8 ≤ 312 → (∀ t < 8, findWrite 0 (o + t) wTls.S0.mem = some (sv, t)) →
      WordAt st1.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 (sv.eval env1).toNat :=
    fun hon hf ↦ FillDbl.wordAt_of_find (q := 0) hm1 rfl hon hf
  have hW1 : ∀ w ∈ goWords m0 pt p hi sl X.T table.length, WordAt st1.data.dmem w.1 8 w.2 := by
    simp only [goWords, tlsWords, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      false_imp_iff, implies_true, and_true]
    refine ⟨hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])), ?_,
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])),
      hkw (by decide) (by decide) (by decide) (by decide) (hw (by simp [tlsWords])), ?_, ?_, ?_, ?_⟩
    · have := hwr (o := 128) (sv := .reg .r13) (by decide) (by rw [hmem1]; decide)
      rwa [show (Sym.reg .r13).eval env1 = sl from h.r13] at this
    · have := hwr (o := 136) (sv := .lit 1) (by decide) (by rw [hmem1]; decide)
      exact this
    · have := hwr (o := 144) (sv := .load 0 40 8) (by decide) (by rw [hmem1]; decide)
      rwa [show (Sym.load 0 40 8).eval env1 = BitVec.ofNat 64 X.T from hL40, hTN] at this
    · exact hwr (o := 184) (sv := .ptr 0 128) (by decide) (by rw [hmem1]; decide)
    · exact hwr (o := 192) (sv := .ptr 0 200) (by decide) (by rw [hmem1]; decide)
  -- A block's bytes are none of the frame's.
  have hblk_fr : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → ∀ q, InRange a n q →
      ¬ scratchRet m0 S q := fun {a n} hb q hq hs ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact hb0.gf_not_stack (hb.gf j hj) hs
  have hblk1 : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → ∀ q, InRange a n q →
      st1.data.dmem.get? q = st.data.dmem.get? q := fun hb q hq ↦
    hu1 q (not_written_below (N := 256) rfl (fun w hw ↦ ⟨hr0 w hw, by
      rw [hmem1] at hw; revert w; decide⟩) (by decide) hfbW fun hin ↦
        hblk_fr hb q hq (hb0.fb_scratch (by unfold InRange at hin ⊢; omega)))
  -- `__tls_get_addr` on `IN_TASK`'s `tls_index`.
  have hpc1' : st1.pc = Kraken.label! "__tls_get_addr@PLT" := hpc1
  have hrdi1 : reg st1.data .rdi = addrOf inTaskTlsIndexLabel := hm1.regs _ _ hdi1
  have hidx := hmid1.disp.tlsIdx
  refine Eventually.bind (Spec.apply (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σc) hpc1'
    ⟨hmid1.rtPre hb0 hrsp1 hTc, by rw [hrdi1]; exact hidx.2.1, by rw [hrdi1]; exact hidx.2.2,
      hm1.df.trans h.df⟩) fun st2 ⟨hpc2, hrsp2, ⟨⟨σ', hpost, hlive, hrax⟩, hdf2⟩⟩ ↦ ?_
  have hmid2 := hmid1.call hb0 hrsp1 hTc hpost hrax.2 (fun _ h ↦ h.elim)
    (fun b hb hpos hne ↦ by rw [hlive]; exact hmid1.live b hb hpos hne)
    (fun i hi hpos ↦ by rw [hlive]; exact (hmid1.disp.tls i hi).2.1 hpos) (fun b hb ↦ .inl (hlive ▸ hb))
  have hkeep2 : ∀ q, InRange (fb m0 + 8#64) 304 q → st2.data.dmem.get? q = st1.data.dmem.get? q :=
    fun q hq ↦ hmid1.frame_keep hb0 hrsp1 hTc hpost (fun _ h ↦ h.elim) hq
  have hW2 : ∀ w ∈ goWords m0 pt p hi sl X.T table.length, WordAt st2.data.dmem w.1 8 w.2 := by
    intro w hw
    have h1 := hW1 w hw
    -- Every word of `goWords` is at an offset in `[16, 256)`.
    have hoff : ∃ o, 8 ≤ o ∧ o + 8 ≤ 312 ∧ w.1 = fb m0 + BitVec.ofNat 64 o := by
      simp only [goWords, tlsWords, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨_, by decide, by decide, rfl⟩
    obtain ⟨o, ho1, ho2, he⟩ := hoff
    rw [he] at h1 ⊢
    exact h1.of_agree fun i hi ↦ hkeep2 _ (by
      rw [FillDbl.addr_ofNat_add, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        show o + i = 8 + (o - 8 + i) by omega, ← FillDbl.addr_ofNat_add]
      exact Runtime.inRange_add (by decide) (by omega))
  -- The run's blocks: their bytes kept by the walk and the call.
  have hblk2 : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n → ∀ q, InRange a n q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun {a n} hb q hq ↦ by
    have hla := hmid1.frame.2.2.1
    have hbb := hb.byte hla (d := st1.data.dmem) hq
    rw [← hblk1 hb q hq]
    exact KeccakGkr.Frame.get_eq (KeccakGkr.Frame.of_post hpost) hbb.1
      (fun hs ↦ hblk_fr hb q hq (hb0.callee_scratchRet hrsp1 hTc (FillTab.scratchRet_of_scratch hs)).1)
      (fun h ↦ h.elim) hbb.2.1
  have hblkσ : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n →
      Blk σ X lines m0 σ' linesc a n := fun hb ↦ ⟨hb.pos, by rw [hlive]; exact hb.live, hb.gf, hb.offLines⟩
  have hlowV : ∀ threads, weightsAt st2.data.dmem p (w8Of pt) =
      ProverAsm.Mle.packedEq threads (pt.take (lvOf pt)) := fun threads ↦ by
    rw [← h.lowVal threads]
    exact weightsAt_congr' fun j hj ↦ hblk2 h.low _ (Runtime.inRange_add (by
      have := (hmid.frame.2.2.1.2.2 _ h.low.live).2.1; unfold NoWrap at this; omega) hj)
  have hhighV : ∀ x < hOf pt, EAt st2.data.dmem (hi + BitVec.ofNat 64 (24 * x))
      (ProverAsm.Mle.eqWeight (pt.drop (lvOf pt)) x) := fun x hx ↦
    FillDbl.eAt_of_agree (h.highVal x hx) fun t ht ↦ by
      rw [FillDbl.addr_ofNat_add]
      exact hblk2 h.high _ (Runtime.inRange_add (by
        have := (hmid.frame.2.2.1.2.2 _ h.high.live).2.1; unfold NoWrap at this; omega) (by omega))
  have htags : ∀ w < X.T, WordAt st2.data.dmem (sl + BitVec.ofNat 64 (128 * w)) 8 0 := fun w hw ↦
    (h.tags w hw).of_agree fun t ht ↦ by
      rw [FillDbl.addr_ofNat_add]
      have hnw := (hmid.frame.2.2.1.2.2 _ h.slots.live).2.1
      have hT := h.T57
      unfold NoWrap at hnw
      simp only at hnw
      exact hblk2 h.slots _ (Runtime.inRange_add (by omega) (by omega))
  -- The registers after the call.
  have hreg1 : ∀ q ∈ [Reg64.rbp, .r12, .r13], reg st1.data q = reg st.data q :=
    fun q hq ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep1 hq
  have hrbx1 : reg st1.data .rbx = BitVec.ofNat 64 X.T := (hm1.regs _ _ hbx1).trans hL40
  have hrax2 : reg st2.data .rax = X.tb + BitVec.ofNat 64 X.dtp := by rw [hrax.1, hrdi1, hidx.1.2]
  have hr12 : reg st2.data .r12 = reg m0 .rdx :=
    (hpost.1.1 .r12 rfl).trans ((hreg1 .r12 (by simp)).trans h.r12)
  have hrbx2 : reg st2.data .rbx = BitVec.ofNat 64 X.T := (hpost.1.1 .rbx rfl).trans hrbx1
  have hr13 : reg st2.data .r13 = sl :=
    (hpost.1.1 .r13 rfl).trans ((hreg1 .r13 (by simp)).trans h.r13)
  have hrbp2 : reg st2.data .rbp = BitVec.ofNat 64 (2 ^ 63) :=
    (hpost.1.1 .rbp rfl).trans ((hreg1 .rbp (by simp)).trans h.rbp)
  have hrsp2' : rspOf st2.data = fb m0 + 8#64 := by rw [hrsp2, hrsp1]
  exact task_split hp he hb0 (hpc2.trans hret1) hrsp2' hdf2 hrax2 hr12 hr13 hrbx2 hrbp2 h.T57 hmid2 hW2
    (hblkσ h.low) hlowV (hblkσ h.high) hhighV (hblkσ h.slots) h.slAl htags h.slLow h.slHigh h.lowHigh
    ((h.fresh.trans (.of_live_eq hlive)).weaken fun _ hb _ ↦ by rwa [List.append_nil] at hb)
    inline pool

end

end ProverX64V3Clmul.Mle.EvalPar
