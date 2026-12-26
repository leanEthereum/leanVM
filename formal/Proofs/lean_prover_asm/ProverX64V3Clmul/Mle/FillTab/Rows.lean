module

public import ProverX64V3Clmul.Mle.FillTab.Tables
public import ProverX64V3Clmul.Pool.FillEq.Head
public meta import ProverX64V3Clmul.Mle.FillTab.Exec

/-!
# `fill_eq_table`'s rows and `IN_TASK`'s address (x86-64)

From the recursive call's return (`AtRows`): `TOPOLOGY` (`32T`, a stop when it is `0`), the rows
`R = min(H, max(⌈H / 32T⌉, 64))` by a 64- or a 32-bit `div`, the closure's words in the frame, the
width `W = R · 1024`, the task count `⌈2^n / W⌉` by a second `div`, and `__tls_get_addr` on
`IN_TASK`'s `tls_index` (`rows_spec`), to `AtTask`: the frame holds the dispatch's fifteen words of
`layout` (`FillLayout.words`), R15 the task count, RAX the thread's block plus the index's offset.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearFillEqTable
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Mle.FillDbl (eAt_of_agree)
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff inRange_num)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of eq_add_of_inRange)
open ProverX64V3Clmul.Pool (slice)
open ProverX64V3Clmul.Pool.FillEq (cnt_apply shr_or_eq_zero div64_apply div32_apply mul_apply)

@[expose] public section

/-- The rows of a chunk, from `H` rows of `high` and the divisor `32T` as the machine has it. -/
def rowsOf (H Tp : Nat) : Nat := min H (max ((H + Tp - 1) / Tp) 64)

/-- **The dispatch's layout** in the frame from `m0`: the environment at `F + 64`, the closure's
words from `F + 104`, the view at `F + 120`, `low`'s and `high`'s `Vec`s at `F + 40` and `F + 72`;
the output `out`, `low` at `lo`, `high` at `hi`, `R` rows of `high` per chunk. -/
def layout (m0 : MachineData) (lo hi : BitVec 64) (R : Nat) (r : List E) : FillLayout where
  data := fb m0 + BitVec.ofNat 64 72
  e := fb m0 + BitVec.ofNat 64 152
  f := fb m0 + BitVec.ofNat 64 120
  caps := fb m0 + BitVec.ofNat 64 168
  lowV := fb m0 + BitVec.ofNat 64 48
  highV := fb m0 + BitVec.ofNat 64 80
  rowsp := fb m0 + BitVec.ofNat 64 112
  v := fb m0 + BitVec.ofNat 64 128
  base := reg m0 .rdx
  hp := hi
  lp := lo
  n := 2 ^ r.length
  L := 1024
  H := 2 ^ (r.length - 10)
  rows := R

/-- **At `IN_TASK`'s test** (directive 145): RSP `F`, RAX `__tls_get_addr`'s result, R15 the task
count; the frame holds the layout's words and both `Vec`s' capacities; both tables. -/
structure AtTask [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (r : List E) (m0 : MachineData) (σc : RtState)
    (linesc : Nat → BitVec 64 × Nat) (lo hi : BitVec 64) (R : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 145)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  rax : reg st.data .rax = X.tb + BitVec.ofNat 64 X.dtp
  r15 : reg st.data .r15 = BitVec.ofNat 64 (layout m0 lo hi R r).tasks
  n16 : 16 ≤ r.length
  rows : 0 < R ∧ R ≤ 2 ^ (r.length - 10)
  mid : Mid rt S σ X lines r m0 σc linesc st.data
  low : Table σ m0 X σc linesc st.data.dmem lo (r.take 10)
  high : Table σ m0 X σc linesc st.data.dmem hi (r.drop 10)
  words : ∀ w ∈ (layout m0 lo hi R r).words, WordAt st.data.dmem w.1 8 w.2
  lowCap : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 48) 8 1024
  highCap : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 80) 8 (2 ^ (r.length - 10))
  distinct : lo ≠ hi
  /-- No block newly live but the tables' and the scratches' lines. -/
  fresh : NewLiveIn σ σc X.T lines linesc (tableBlocks r lo hi)

end

/-! ## Values -/

public section

theorem trunc32_apply {x : Nat} (hx : x < 2 ^ 32) :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, low, ext, Width.bits, Nat.mod_eq_of_lt (show x < 4294967296 by omega),
    Nat.mod_eq_of_lt (show x < 18446744073709551616 by omega)]

theorem ceil_le {H Tp : Nat} (hT : 0 < Tp) : (H + Tp - 1) / Tp ≤ H := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp [Nat.div_eq_of_lt (show Tp - 1 < Tp by omega)]
  · refine Nat.div_le_of_le_mul ?_
    have : H - 1 ≤ Tp * (H - 1) := Nat.le_mul_of_pos_left _ hT
    have e : Tp * H = Tp * (H - 1) + Tp := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega

theorem rowsOf_pos {H Tp : Nat} (hH : 64 ≤ H) : 0 < rowsOf H Tp := by
  unfold rowsOf; omega

theorem rowsOf_le (H Tp : Nat) : rowsOf H Tp ≤ H := Nat.min_le_left _ _

/-- **The rows' value** from the first `div`'s quotient and remainder. -/
theorem rows_eval [Kraken.Labels] {env : Env} {H Tp : Nat} (hT : 0 < Tp) (hH : H < 2 ^ 60)
    (h0 : env.vars 0 = BitVec.ofNat 64 (H / Tp)) (h1 : env.vars 1 = BitVec.ofNat 64 (H % Tp))
    (h14 : env.regs .r14 = BitVec.ofNat 64 H) :
    rowsS.eval env = BitVec.ofNat 64 (rowsOf H Tp) := by
  have hc := ceil_le (H := H) hT
  have hceil : (ceilS 0 1).eval env = BitVec.ofNat 64 ((H + Tp - 1) / Tp) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (env.vars 0) (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 (env.vars 1) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1
        else BitVec.ofNat 64 0) = _
    rw [h0, h1, cnt_apply (by omega) hT]
  have hmax : maxS.eval env = BitVec.ofNat 64 (max ((H + Tp - 1) / Tp) 64) := by
    show (if (!CmpOp.apply .ult .W64 ((ceilS 0 1).eval env) (BitVec.ofNat 64 65)) then
      (ceilS 0 1).eval env else BitVec.ofNat 64 64) = _
    rw [hceil, Trace.ult_apply (by omega) (by decide)]
    by_cases hlt : (H + Tp - 1) / Tp < 65
    · simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      congr 1; omega
    · simp only [hlt, decide_false, Bool.not_false, ↓reduceIte]
      congr 1; omega
  show (if CmpOp.apply .ult .W64 (env.regs .r14) (maxS.eval env) then env.regs .r14 else maxS.eval env) = _
  rw [h14, hmax, Trace.ult_apply (by omega) (by omega)]
  unfold rowsOf
  by_cases hlt : H < max ((H + Tp - 1) / Tp) 64
  · simp only [hlt, decide_true, ↓reduceIte]; congr 1; omega
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; congr 1; omega

theorem shl5_apply (x : Nat) : BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 5) =
    BitVec.ofNat 64 (32 * x % 2 ^ 64) := by
  rw [Trace.shl_apply _ _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp

theorem eq0_apply {x : Nat} (hx : x < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 0) = decide (x = 0) :=
  Trace.eq_apply hx (by decide)

end

/-! ## A stop from the frame -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

/-- **A block that calls a stop entry**, reached from the frame (RSP `F`), memory mapped as at a
state of the run. -/
theorem stop_at {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (hp : Placed code k) {i j : Nat} {l : Label} {S' : SState}
    (hw : run code (jumpTable code) [] i stopS = some [⟨[], S', .call l j⟩]) (hl : l ∈ stopEntries)
    (hmid : Mid rt S σ X lines r m0 σc linesc m) (hpre : FillTabPre rt S Sc σ X lines r m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hrsp : reg st.data .rsp = fb m0 + 8#64)
    (hk : Kept m.dmem st.data.dmem) : Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st := by
  obtain ⟨hS, -, hR, hR8, hfb, -⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hr : reg st.data .rsp - 8#64 = fb m0 := by rw [hrsp, BitVec.add_sub_cancel]
  have hmap : Mapped st.data.dmem (fb m0) 8 :=
    EqTabSer.Mapped.sub (fun i hi ↦ hk _ (hmid.fb_mapped hpre i hi)) le_rfl (by omega)
      (by rw [hfb]; omega)
  rw [← hr] at hmap
  exact stop_of_walk hp hw hl hpc hmap (by rw [hr]; unfold NoWrap; rw [hfb]; omega) fun st h ↦ .inr h

end

/-! ## Tables across memory that agrees on them -/

public section

variable [Kraken.Labels] {σ σc σc' : RtState} {m0 : MachineData} {X : Disp}
  {linesc : Nat → BitVec 64 × Nat} {d d' : DataMem} {a : BitVec 64} {rr : List E}

/-- A table survives memory that agrees on its bytes. -/
theorem Table.of_agree (h : Table σ m0 X σc linesc d a rr)
    (hag : ∀ i < 24 * 2 ^ rr.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    Table σ m0 X σc linesc d' a rr :=
  ⟨h.live, h.born, h.offLines, fun x hx ↦ eAt_of_agree (h.val x hx) fun t ht ↦ by
    rw [FillDbl.addr_ofNat_add]; exact hag _ (by omega)⟩

end

/-! ## The rows -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

/-- **The rows, the closure's words, the task count and `__tls_get_addr`**: from `AtRows`, a stop or
`AtTask`. -/
theorem rows_spec (hp : Placed code k) (htls : TlsGetAddrSpec rt Sc X.tb)
    (hplt : PltJmp "__tls_get_addr")
    (hpre : FillTabPre rt S Sc σ X lines r m0) {σc : RtState} {linesc : Nat → BitVec 64 × Nat}
    {lo hi : BitVec 64} {st : MachineState} (h : AtRows k rt S σ X lines r m0 σc linesc lo hi st)
    (cont : ∀ st σc linesc R, AtTask k rt S σ X lines r m0 σc linesc lo hi R st →
      Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st) :
    Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st := by
  obtain ⟨hS, hSc, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hFnw : NoWrap (fb m0) 248 := by unfold NoWrap; rw [hfb]; omega
  have hn60 := hpre.len_lt
  have hn16 := h.n16
  have hT : Sc + levelBytes ≤ S := by unfold levelBytes; omega
  have hmid := h.mid
  set d := st.data.dmem with hd
  obtain ⟨perf, eff, hperf, heff, hTT, hT1⟩ := TopologyAt.counts hmid.disp.pub.topo
  have hperf64 := Trace.lt_of_wordAt hperf
  have heff64 := Trace.lt_of_wordAt heff
  set H := 2 ^ (r.length - 10) with hH
  set N := 2 ^ r.length with hN
  set Tp := 32 * (eff + perf) % 2 ^ 64 with hTp
  set R := rowsOf H Tp with hRdef
  set W := R * 1024 with hW
  have hH64 : 64 ≤ H := by
    rw [hH]; exact (Nat.pow_le_pow_right (by decide) (show 6 ≤ r.length - 10 by omega) : 2 ^ 6 ≤ _)
  have hHN : H * 1024 = N := by rw [hH, hN, show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add]; congr 1; omega
  have hN60 : N < 2 ^ 60 := Nat.pow_lt_pow_right (by decide) hn60
  have hRpos : 0 < R := rowsOf_pos hH64
  have hRle : R ≤ H := rowsOf_le H Tp
  have hWpos : 0 < W := by omega
  have hWN : W ≤ N := by omega
  have hTp64 : Tp < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hW64 : W < 2 ^ 64 := by omega
  have hW64' := hW64
  let vars : Nat → BitVec 64 := fun i ↦
    if i = 0 then BitVec.ofNat 64 (H / Tp) else if i = 1 then BitVec.ofNat 64 (H % Tp)
    else if i = 2 then BitVec.ofNat 64 (N / W) else BitVec.ofNat 64 (N % W)
  set env : Env := { Env.ofMachine st.data [(fb m0, 248), (addrOf topologyLabel, 20)] vars
    (Host.addrOf (k + 145)).toBitVec with roRegions := [1] } with henv
  -- The frame and `TOPOLOGY` are apart: `TOPOLOGY` is shared, the frame is the stack.
  have htopoM := TopologyAt.mapped hmid.disp.pub.topo
  have htopoNw := hmid.disp.pub.topoNw
  have hap : Apart (fb m0) 248 (addrOf topologyLabel) 20 :=
    EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦
      (hmid.stack hpre (hpre.fb_scratch hin)).2.2.1
        (.inr (.inl (.inl (.inl (Runtime.inRange_add (by decide) hj)))))
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hmid.fb_mapped hpre, hFnw⟩, ⟨htopoM, htopoNw⟩, trivial⟩
      fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env, List.mem_singleton] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact hap
  have hm0 : Match env topoS st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8; exact h.rsp, trivial⟩
      ⟨rfl, trivial⟩ trivial trivial
  -- The values the walks read.
  have hL0 : env.load 1 0 8 = BitVec.ofNat 64 perf :=
    Trace.eval_load (by show WordAt d (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                        rw [BitVec.add_zero]; exact hperf)
  have hL8 : env.load 1 8 8 = BitVec.ofNat 64 eff := Trace.eval_load heff
  have hL16 : env.load 1 16 4 = BitVec.ofNat 64 0 :=
    Trace.eval_load (TopologyAt.once hmid.disp.pub.topo)
  have hLL : env.load 0 64 8 = BitVec.ofNat 64 1024 := Trace.eval_load h.lowLen
  have hLout : env.load 0 16 8 = BitVec.ofNat 64 (reg m0 .rdx).toNat := Trace.eval_load h.out
  have hE14 : env.regs .r14 = BitVec.ofNat 64 H := h.r14
  have hEbx : env.regs .rbx = BitVec.ofNat 64 N := h.rbx
  have hv0 : env.vars 0 = BitVec.ofNat 64 (H / Tp) := rfl
  have hv1 : env.vars 1 = BitVec.ofNat 64 (H % Tp) := rfl
  have hv2 : env.vars 2 = BitVec.ofNat 64 (N / W) := rfl
  have hv3 : env.vars 3 = BitVec.ofNat 64 (N % W) := rfl
  have htS : topoTS.eval env = BitVec.ofNat 64 Tp := by
    show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (env.load 1 8 8) (env.load 1 0 8))
      (BitVec.ofNat 64 5) = _
    rw [hL8, hL0, Trace.add_ofNat_apply, shl5_apply]
  have hrowsE : ∀ (_ : 0 < Tp), rowsS.eval env = BitVec.ofNat 64 R := fun hT0 ↦
    rows_eval hT0 (by omega) hv0 hv1 hE14
  have hwidthE : ∀ (_ : 0 < Tp), widthS.eval env = BitVec.ofNat 64 W := fun hT0 ↦ by
    show BinOp.apply .mul .W64 (rowsS.eval env) (env.load 0 64 8) = _
    rw [hrowsE hT0, hLL, Pool.FillEq.mul_apply]
  have hrsp8 : ∀ {S' : SState} {m : MachineData}, Match env S' m → S'.reg .rsp = some (.ptr 0 8) →
      reg m .rsp = fb m0 + 8#64 := fun {S' m} hm hs ↦ by
    show m.regs.get64 .rsp = _
    rw [hm.regs _ _ hs]
    rfl
  -- `__tls_get_addr`'s call, on either path: `AtTask` after it.
  have tlsLeaf : ∀ S' ∈ [wTlsAA.S0, wTlsAB.S0], ∀ st' : MachineState, Match env S' st'.data →
      st'.pc = Kraken.label! "__tls_get_addr@PLT" → retOf st'.data = Host.addrOf (k + 145) →
      reg st'.data .r15 = BitVec.ofNat 64 ((N + W - 1) / W) → 0 < Tp →
      Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st' := by
    intro S' hS' st' hm hpc hret hr15 hT0
    obtain ⟨hmem, hrsp0, hrdi, -, -, -, -, h13, h14⟩ :=
      tlsFacts S' (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hS' ⊢; tauto)
    have hk1 := hm.kept_ro hwf
    have hs1 : SameOutside d st'.data.dmem (InRange (fb m0) 192) := fun q hq ↦
      hm.get?_mem0_ro hwf (not_written_below rfl (by rw [hmem]; decide) (by decide)
        (by rw [hfb]; omega) hq)
    have hmid1 := hmid.frame_writes hpre hk1 hs1
    have hrsp1 : rspOf st'.data = fb m0 := by
      show st'.data.regs.get64 .rsp = _
      rw [hm.regs _ _ hrsp0]
      exact Trace.add_ofInt_zero _
    have hrdi' : reg st'.data .rdi = addrOf inTaskTlsIndexLabel := hm.regs _ _ hrdi
    have hidx := hmid1.disp.tlsIdx
    refine Eventually.bind (Spec.apply (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σc) hpc
      ⟨hmid1.rtPre hpre hrsp1 hT, by rw [hrdi']; exact hidx.2.1, by rw [hrdi']; exact hidx.2.2,
        hm.df.trans h.df⟩) fun st2 ⟨hpc2, hrsp2, ⟨⟨σ', hpost, hlive, hrax, hhk⟩, hdf2⟩⟩ ↦ ?_
    have hmid2 := hmid1.call hpre hrsp1 hpost hhk (fun _ h ↦ h.elim)
      (fun b hb hpos hne ↦ by rw [hlive]; exact hmid1.live b hb hpos hne)
      (fun i hi hpos ↦ by rw [hlive]; exact (hmid1.disp.tls i hi).2.1 hpos)
      (fun b hb ↦ .inl (hlive ▸ hb))
    have hkeep2 : ∀ q, InRange (fb m0 + 8#64) 232 q → st2.data.dmem.get? q = st'.data.dmem.get? q :=
      fun q hq ↦ hmid1.frame_keep hpre hrsp1 hT hpost (fun _ h ↦ h.elim) hq
    have hw1 : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 240 → WordAt st'.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
        WordAt st2.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h1 h2 hw ↦
      hw.of_agree fun i hi ↦ hkeep2 _ (by
        rw [FillDbl.addr_ofNat_add, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
          show o + i = 8 + (o - 8 + i) by omega, ← FillDbl.addr_ofNat_add]
        exact Runtime.inRange_add (by decide) (by omega))
    have hfind : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 248 → (∀ t < 8, findWrite 0 (o + t) tlsMem = some (v, t)) →
        WordAt st'.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun ho hf ↦
      FillDbl.wordAt_of_find hm rfl ho (by rw [hmem]; exact hf)
    have hold : ∀ {o v : Nat}, o + 8 ≤ 248 → (∀ t < 8, findWrite 0 (o + t) tlsMem = none) →
        WordAt d (fb m0 + BitVec.ofNat 64 o) 8 v → WordAt st'.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v :=
      fun {o v} ho hf hw ↦ hw.of_agree fun t ht ↦ by
        rw [FillDbl.addr_ofNat_add, hm.mem 0 _ _ rfl _ (by omega)]
        unfold memByte
        rw [hmem, hf t ht]
        rfl
    have hptr : ∀ o : Nat, ((Sym.ptr 0 o).eval env).toNat = (fb m0 + BitVec.ofNat 64 o).toNat :=
      fun o ↦ rfl
    -- A table's byte, kept by the walk and the call.
    have hborn : ∀ q, Born σ m0 q → (d.get? q).isSome → ¬ σc.own q →
        st2.data.dmem.get? q = d.get? q := fun q hb hm' ho ↦ by
      rw [KeccakGkr.Frame.get_eq (KeccakGkr.Frame.of_post hpost) ho (fun hs ↦ hpre.born_not_stack hb
          (hpre.callee_scratchRet hrsp1 hT (by unfold scratch at hs; unfold scratchRet InRange at *; omega)))
          (fun h ↦ h.elim) (hk1 q hm'),
        hs1 q fun hin ↦ hpre.born_not_stack hb (hpre.fb_scratch (by unfold InRange at hin ⊢; omega))]
    have htab : ∀ {a : BitVec 64} {rr : List E}, Table σ m0 X σc linesc d a rr →
        Table σ m0 X σ' linesc st2.data.dmem a rr := fun {a rr} ht ↦
      have ht' := ht.of_agree (d' := st2.data.dmem) fun i hi ↦
        hborn _ (ht.born i hi) (((hmid.frame.2.2.1).2.2 _ ht.live).1 i hi) ((hmid.frame.2.2.1).1 _ ht.live i hi)
      ⟨by rw [hlive]; exact ht.live, ht'.born, ht'.offLines, ht'.val⟩
    refine cont st2 σ' linesc R {
      pc := hpc2.trans hret
      rsp := by rw [hrsp2, hrsp1]
      df := hdf2
      rax := by rw [hrax, hrdi', hidx.1.2]
      r15 := (hpost.1.1 .r15 rfl).trans hr15
      n16 := hn16
      rows := ⟨hRpos, hRle⟩
      mid := hmid2
      low := htab h.low
      high := htab h.high
      words := ?_
      distinct := h.distinct
      fresh := (h.fresh.trans (.of_live_eq hlive)).weaken fun _ hb _ ↦ by rwa [List.append_nil] at hb
      lowCap := hw1 (by decide) (by decide) (hold (by decide) (by decide) h.lowCap)
      highCap := by
        have := hw1 (o := 80) (by decide) (by decide) (hfind (v := .reg .r14) (by decide) (by decide))
        rwa [show ((Sym.reg .r14).eval env).toNat = H by
          show (env.regs .r14).toNat = H; rw [hE14, BitVec.toNat_ofNat]; omega] at this }
    intro w hw
    simp only [FillLayout.words, layout, List.mem_cons, List.not_mem_nil, or_false] at hw
    have e8 : ∀ o : Nat, fb m0 + BitVec.ofNat 64 o + 8#64 = fb m0 + BitVec.ofNat 64 (o + 8) :=
      fun o ↦ FillDbl.addr_ofNat_add _ _ _
    have e16 : ∀ o : Nat, fb m0 + BitVec.ofNat 64 o + 16#64 = fb m0 + BitVec.ofNat 64 (o + 16) :=
      fun o ↦ FillDbl.addr_ofNat_add _ _ _
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hw1 (by decide) (by decide) (hfind (v := .ptr 0 152) (by decide) (by decide))
    · exact hw1 (by decide) (by decide) (hfind (v := .ptr 0 120) (by decide) (by decide))
    · rw [e8]; exact hw1 (by decide) (by decide) (hfind (v := .ptr 0 128) (by decide) (by decide))
    · have := hw1 (o := 128) (by decide) (by decide) (hfind (v := .load 0 16 8) (by decide) (by decide))
      rwa [show ((Sym.load 0 16 8).eval env).toNat = (reg m0 .rdx).toNat by
        show (env.load 0 16 8).toNat = _; rw [hLout, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]] at this
    · rw [e8]
      have := hw1 (o := 136) (by decide) (by decide) (hfind (v := widthS) (by decide) (by decide))
      rwa [hwidthE hT0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW64] at this
    · rw [e16]
      have := hw1 (o := 144) (by decide) (by decide) (hfind (v := .reg .rbx) (by decide) (by decide))
      rwa [show ((Sym.reg .rbx).eval env).toNat = N by
        show (env.regs .rbx).toNat = N; rw [hEbx, BitVec.toNat_ofNat]; omega] at this
    · exact hw1 (by decide) (by decide) (hfind (v := .ptr 0 168) (by decide) (by decide))
    · exact hw1 (by decide) (by decide) (hfind (v := .ptr 0 48) (by decide) (by decide))
    · rw [e8]; exact hw1 (by decide) (by decide) (hfind (v := .ptr 0 80) (by decide) (by decide))
    · rw [e16]; exact hw1 (by decide) (by decide) (hfind (v := .ptr 0 112) (by decide) (by decide))
    · have := hw1 (o := 112) (by decide) (by decide) (hfind (v := rowsS) (by decide) (by decide))
      rwa [hrowsE hT0, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    · rw [e8]; exact hw1 (by decide) (by decide) (hold (by decide) (by decide) h.lowPtr)
    · rw [e16]; exact hw1 (by decide) (by decide) (hold (by decide) (by decide) h.lowLen)
    · rw [e8]
      have := hw1 (o := 88) (by decide) (by decide) (hfind (v := .reg .r13) (by decide) (by decide))
      rwa [show ((Sym.reg .r13).eval env) = hi from h.r13] at this
    · rw [e16]
      have := hw1 (o := 96) (by decide) (by decide) (hfind (v := .reg .r14) (by decide) (by decide))
      rwa [show ((Sym.reg .r14).eval env).toNat = H by
        show (env.regs .r14).toNat = H; rw [hE14, BitVec.toNat_ofNat]; omega] at this
  have hdivAt : ∀ {i : Nat} {dd : Directive}, slice code i 1 = [dd] → i ≤ 140 →
      [dd].IsInfixAt Host.prog (k + i) := fun {i dd} he hi ↦ by
    have := hp.1.slice' i 1 (by have := codeLen; omega)
    rwa [he] at this
  have hWne64 : low .W64 (BitVec.ofNat 64 W) ≠ 0 := fun hz ↦ by
    have := congrArg BitVec.toNat hz
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    have : W % 2 ^ 64 = W := Nat.mod_eq_of_lt hW64
    simp_all
  have hWne32 : W < 2 ^ 32 → low .W32 (BitVec.ofNat 64 W) ≠ 0 := fun h32 hz ↦ by
    have := congrArg BitVec.toNat hz
    simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    have : W % 2 ^ 64 % 2 ^ 32 = W := by rw [Nat.mod_eq_of_lt hW64, Nat.mod_eq_of_lt h32]
    simp_all
  -- After the first `div`: the width, the second `div`, `__tls_get_addr`.
  have after1 : ∀ (i : Nat) (S0 : SState), run code (jumpTable code) cuts i S0 =
      run code (jumpTable code) cuts 91 (divS 0 1 wRows.S3) → 0 < Tp → ∀ st' : MachineState,
      st'.pc = Host.addrOf (k + i) → Match env S0 st'.data →
      Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st' := by
    intro i S0 hw hT0 st' hpc hm
    obtain ⟨hax2, hcx2, hdx2, hax1, hcx1, hdx1, hsp0, -⟩ := rowsABFacts
    refine walk_then hp (hw.trans wRowsA) hwf (by simp [AllOf, Stop.RetOk]) hpc hm
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ ↦ ?_, fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
    · -- A zero width: `panic`.
      exact stop_at hp wStop343 (by simp [stopEntries]) hmid hpre hpc3 (hrsp8 hm3 hsp0) (hm3.kept_ro hwf)
    · -- `len` and the width below `2^32`: a 32-bit `div`.
      obtain ⟨hc1, -⟩ := hc3
      change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (env.regs .rbx)
        (widthS.eval env)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true at hc1
      rw [hEbx, hwidthE hT0, shr_or_eq_zero (by omega) (by omega)] at hc1
      obtain ⟨hN32, hW32⟩ := of_decide_eq_true hc1
      obtain ⟨hq, hrm⟩ := div32_apply N W hN32 hW32
      obtain ⟨d3, pc3⟩ := st3
      simp only at hpc3
      subst hpc3
      refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 2) (j := 3)
        (hdivAt divs.2.2.2 (by decide)) hm3 (by rw [hm3.regs _ _ hdx1]; rfl)
        (by rw [hm3.regs _ _ hcx1, hwidthE hT0]; exact hWne32 hW32)
        (by rw [hm3.regs _ _ hax1, hm3.regs _ _ hcx1]
            show env.vars 2 = udivW .W32 (UnOp.apply .trunc .W32 (env.regs .rbx)) (widthS.eval env)
            rw [hEbx, hwidthE hT0, hq]; exact hv2)
        (by rw [hm3.regs _ _ hax1, hm3.regs _ _ hcx1]
            show env.vars 3 = umodW .W32 (UnOp.apply .trunc .W32 (env.regs .rbx)) (widthS.eval env)
            rw [hEbx, hwidthE hT0, hrm]; exact hv3)) fun st4 h4 ↦ ?_
      obtain ⟨hpc4, hm4⟩ := h4
      refine walk_then hp wTlsAB hwf ⟨rfl, trivial⟩ hpc4 hm4
        ⟨fun st5 ⟨hm5, _, hpc5, hret5⟩ ↦ tlsLeaf _ (by simp) st5 hm5 hpc5 hret5 ?_ hT0, trivial⟩
      rw [show reg st5.data .r15 = (ceil32S 2 3).eval env from hm5.regs _ _ tlsR15.2]
      show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (UnOp.apply .trunc .W32 (env.vars 2))
        (BitVec.ofNat 64 18446744073709551615))
        (if CmpOp.apply .ult .W64 (env.vars 3) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1
          else BitVec.ofNat 64 0) = _
      rw [hv2, trunc32_apply (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hN32), hv3,
        cnt_apply (by omega) hWpos]
    · -- A 64-bit `div`.
      obtain ⟨d3, pc3⟩ := st3
      simp only at hpc3
      subst hpc3
      refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 2) (j := 3)
        (hdivAt divs.2.2.1 (by decide)) hm3 (by rw [hm3.regs _ _ hdx2]; rfl)
        (by rw [hm3.regs _ _ hcx2, hwidthE hT0]; exact hWne64)
        (by rw [hm3.regs _ _ hax2, hm3.regs _ _ hcx2]
            show env.vars 2 = udivW .W64 (env.regs .rbx) (widthS.eval env)
            rw [hEbx, hwidthE hT0, (div64_apply N W (by omega) hW64').1]; exact hv2)
        (by rw [hm3.regs _ _ hax2, hm3.regs _ _ hcx2]
            show env.vars 3 = umodW .W64 (env.regs .rbx) (widthS.eval env)
            rw [hEbx, hwidthE hT0, (div64_apply N W (by omega) hW64').2]; exact hv3)) fun st4 h4 ↦ ?_
      obtain ⟨hpc4, hm4⟩ := h4
      refine walk_then hp wTlsAA hwf ⟨rfl, trivial⟩ hpc4 hm4
        ⟨fun st5 ⟨hm5, _, hpc5, hret5⟩ ↦ tlsLeaf _ (by simp) st5 hm5 hpc5 hret5 ?_ hT0, trivial⟩
      rw [show reg st5.data .r15 = (ceilS 2 3).eval env from hm5.regs _ _ tlsR15.1]
      show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (env.vars 2)
        (BitVec.ofNat 64 18446744073709551615))
        (if CmpOp.apply .ult .W64 (env.vars 3) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1
          else BitVec.ofNat 64 0) = _
      rw [hv2, hv3, cnt_apply (by omega) hWpos]
  obtain ⟨hax3, hcx3, hdx3, hax2, hcx2, hdx2, hsp0, hsp1⟩ := rowsFacts
  have hTp0 : ∀ {c : SBool}, c = .cmp .eq .W64 topoTS (.lit 0) → c.eval env = false → 0 < Tp :=
    fun {c} hc h ↦ by
      subst hc
      change CmpOp.apply .eq .W64 (topoTS.eval env) (BitVec.ofNat 64 0) = false at h
      rw [htS, eq0_apply hTp64] at h
      have := of_decide_eq_false h
      omega
  refine walk_then hp wRows hwf (by simp [AllOf, Stop.RetOk]) h.pc hm0
    ⟨fun st1 ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_,
      fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- `TOPOLOGY` uninitialized: it is.
    obtain ⟨hc1, -⟩ := hc
    change (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 16 4) (env.load 1 16 4))
      (BitVec.ofNat 64 0)) = true at hc1
    rw [hL16] at hc1
    exact absurd hc1 (by decide)
  · -- No thread: a division by zero.
    exact stop_at hp wStop452 (by simp [stopEntries]) hmid hpre hpc1 (hrsp8 hm1 hsp1) (hm1.kept_ro hwf)
  · -- `H` and `32T` below `2^32`: a 32-bit `div`.
    obtain ⟨hc1, hc2, -⟩ := hc
    have hT0 := hTp0 rfl hc2
    change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (env.regs .r14)
      (topoTS.eval env)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true at hc1
    rw [hE14, htS, shr_or_eq_zero (by omega) hTp64] at hc1
    obtain ⟨hH32, hT32⟩ := of_decide_eq_true hc1
    obtain ⟨hq, hrm⟩ := div32_apply H Tp hH32 hT32
    obtain ⟨d1, pc1⟩ := st1
    simp only at hpc1
    subst hpc1
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 0) (j := 1)
      (hdivAt divs.2.1 (by decide)) hm1 (by rw [hm1.regs _ _ hdx2]; rfl)
      (by rw [hm1.regs _ _ hcx2, htS]; intro hz; have := congrArg BitVec.toNat hz
          simp [low, Width.bits] at this; omega)
      (by rw [hm1.regs _ _ hax2, hm1.regs _ _ hcx2]
          show env.vars 0 = udivW .W32 (UnOp.apply .trunc .W32 (env.regs .r14)) (topoTS.eval env)
          rw [hE14, htS, hq]; exact hv0)
      (by rw [hm1.regs _ _ hax2, hm1.regs _ _ hcx2]
          show env.vars 1 = umodW .W32 (UnOp.apply .trunc .W32 (env.regs .r14)) (topoTS.eval env)
          rw [hE14, htS, hrm]; exact hv1)) fun st2 h2 ↦ ?_
    exact after1 96 _ rowsB_eq hT0 st2 h2.1 h2.2
  · -- A 64-bit `div`.
    obtain ⟨-, hc2, -⟩ := hc
    have hT0 := hTp0 rfl hc2
    obtain ⟨hq, hrm⟩ := div64_apply H Tp (by omega) hTp64
    obtain ⟨d1, pc1⟩ := st1
    simp only at hpc1
    subst hpc1
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 0) (j := 1)
      (hdivAt divs.1 (by decide)) hm1 (by rw [hm1.regs _ _ hdx3]; rfl)
      (by rw [hm1.regs _ _ hcx3, htS]; intro hz; have := congrArg BitVec.toNat hz
          simp [low, Width.bits] at this; omega)
      (by rw [hm1.regs _ _ hax3, hm1.regs _ _ hcx3]
          show env.vars 0 = udivW .W64 (env.regs .r14) (topoTS.eval env)
          rw [hE14, htS, hq]; exact hv0)
      (by rw [hm1.regs _ _ hax3, hm1.regs _ _ hcx3]
          show env.vars 1 = umodW .W64 (env.regs .r14) (topoTS.eval env)
          rw [hE14, htS, hrm]; exact hv1)) fun st2 h2 ↦ ?_
    exact after1 91 _ rfl hT0 st2 h2.1 h2.2

end

end ProverX64V3Clmul.Mle.FillTab
