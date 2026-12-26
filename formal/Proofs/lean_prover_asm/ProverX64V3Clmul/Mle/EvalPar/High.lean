module

public import ProverX64V3Clmul.Mle.EvalPar.Ent
public import ProverX64V3Clmul.Mle.FillTab.Inline
public meta import ProverX64V3Clmul.Mle.EvalPar.Exec

/-!
# `mle_eval_par`'s `high` (x86-64)

From `packed_eq`'s return (`AtHigh`, directive 46): the out pointer saved at `F + 144`,
`malloc(24 · 2^(n - low_vars))` (else `handle_error`, a stop; `n < low_vars` and a shift above `58`
are stops too), then `fill_eq_table(point + 24 low_vars, n - low_vars, high, 2^(n - low_vars))` under
its contract (`FillTabSpec`), to directive 83 (`AtSlots`): `high` holds `eq(point[low_vars..], ·)`.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters LeanVM.Prover ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar ProverX64V3Clmul.Field.MultilinearMleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area AreaRo Born Gf mleDisp FillTabSpec FillTabPre FillTabPost
  stackFor levelBytes)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of eq_add_of_inRange)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

@[expose] public section

/-- `low_vars`, `min(n, 10)`. -/
abbrev lvOf (pt : List E) : Nat := min pt.length 10

/-- `low`'s count of `Weights8`, `2^low_vars / 8`. -/
abbrev w8Of (pt : List E) : Nat := 2 ^ lvOf pt / 8

/-- `high`'s entries, `2^(n - low_vars)`. -/
abbrev hOf (pt : List E) : Nat := 2 ^ (pt.length - lvOf pt)

/-- **At the slots** (directive 83): RSP `F`, the table in RBX, its length in R12, `high` in R14,
its length in R15; the run's state; the frame's words (the point, `low_vars`, the result, `low`'s
`Vec`); `low` and `high`, blocks of the run, apart, holding their tables; no block newly live but theirs
and the scratches' lines. -/
structure AtSlots [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (m0 : MachineData) (σc : RtState)
    (linesc : Nat → BitVec 64 × Nat) (pt : List E) (p hi : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 83)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  rbx : reg st.data .rbx = reg m0 .rsi
  r12 : reg st.data .r12 = reg m0 .rdx
  r14 : reg st.data .r14 = hi
  r15 : reg st.data .r15 = BitVec.ofNat 64 (hOf pt)
  mid : Mid rt S σ X lines m0 σc linesc st.data
  point : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 40) 8 (reg m0 .rcx).toNat
  lv : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 72) 8 (lvOf pt)
  out : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 152) 8 (reg m0 .rdi).toNat
  lowCap : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 160) 8 (w8Of pt)
  lowPtr : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 168) 8 p.toNat
  lowLen : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 176) 8 (w8Of pt)
  low : Blk σ X lines m0 σc linesc p (192 * w8Of pt)
  lowVal : ∀ threads, weightsAt st.data.dmem p (w8Of pt) =
    ProverAsm.Mle.packedEq threads (pt.take (lvOf pt))
  high : Blk σ X lines m0 σc linesc hi (24 * hOf pt)
  highVal : ∀ x < hOf pt,
    EAt st.data.dmem (hi + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight (pt.drop (lvOf pt)) x)
  lowHigh : ∀ x, InRange p (192 * w8Of pt) x → ¬ InRange hi (24 * hOf pt) x
  fresh : NewLiveIn σ σc X.T lines linesc [(p, 192 * w8Of pt), (hi, 24 * hOf pt)]

end

/-! ## Values -/

public section

theorem sub_apply {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

theorem addr24_apply (a : BitVec 64) (l : Nat) :
    BinOp.apply .add .W64 a (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 l)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 l) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
      a + BitVec.ofNat 64 (24 * l) := by
  rw [Trace.mul_apply, Trace.add_ofNat_apply, Trace.mul_apply, Trace.add_apply,
    show (l + l * 2) * 8 = 24 * l by ring]

/-- `weightsAt` reads only its block's bytes. -/
theorem weightsAt_congr' {d d' : DataMem} {wp : BitVec 64} {W : Nat}
    (hd : ∀ i < 192 * W, d'.get? (wp + BitVec.ofNat 64 i) = d.get? (wp + BitVec.ofNat 64 i)) :
    weightsAt d' wp W = weightsAt d wp W := by
  unfold weightsAt
  refine List.map_congr_left fun c hc ↦ ?_
  rw [List.mem_range] at hc
  have hr : ∀ off, off + 8 ≤ 192 * W →
      word64 d' (wp + BitVec.ofNat 64 off) = word64 d (wp + BitVec.ofNat 64 off) := fun off h ↦ by
    unfold word64
    refine congrArg _ (wordOf_congr fun j hj ↦ ?_)
    rw [FillDbl.addr_ofNat_add]
    exact hd _ (by omega)
  congr 1 <;> funext q <;> exact hr _ (by have := q.isLt; omega)

theorem lvOf_le (pt : List E) : lvOf pt ≤ pt.length := Nat.min_le_left _ _

theorem length_drop_lv (pt : List E) : (pt.drop (lvOf pt)).length = pt.length - lvOf pt := by
  rw [List.length_drop]

end

/-! ## `high` -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {table : List K} {pt : List E}

/-- **`high` filled**: from `packed_eq`'s return, `malloc` and `fill_eq_table` under their contracts,
to the slots (`AtSlots`), or a stop. -/
theorem high_spec (hp : Placed code k) (hmal : MallocSpec rt Sc) (hFill : FillTabSpec rt Sc X)
    (he : Ent rt S Sc σ X lines m0 table pt) {σc : RtState} {linesc : Nat → BitVec 64 × Nat}
    {p : BitVec 64} {st : MachineState} (h : AtHigh k rt S σ X lines m0 σc linesc pt p st)
    {R : MachineState → Prop} (hR : ∀ st, AtStop st → R st)
    (cont : ∀ st σc linesc hi, AtSlots k rt S σ X lines m0 σc linesc pt p hi st →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st := by
  have hb0 := he.base
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hFnw := hb0.fb_noWrap
  have hn := he.n
  have hn63 := he.n63
  have hn3 := he.n3
  have hlvD : lvOf pt = min pt.length 10 := rfl
  have hmid := h.mid
  have hlow0 : Blk σ X lines m0 σc linesc p (192 * w8Of pt) := by have := h.low; rwa [hn] at this
  have hfbW : (fb m0).toNat + 312 ≤ 2 ^ 64 := by unfold NoWrap at hFnw; omega
  -- A stop at the frame's base: its return slot.
  have hstop : ∀ {i j : Nat} {l : Label} {S' : SState} {st' : MachineState},
      run code (jumpTable code) [] i stopS = some [⟨[], S', .call l j⟩] → l ∈ stopEntries →
      st'.pc = Host.addrOf (k + i) → reg st'.data .rsp - 8#64 = fb m0 →
      Mapped st'.data.dmem (fb m0) 312 → Eventually (step1 Host.exe) R st' :=
    fun {i j l S' st'} hw hl hpc hr hk ↦ by
      have hmap : Mapped st'.data.dmem (fb m0) 8 :=
        EqTabSer.Mapped.sub hk le_rfl (by omega) (by omega)
      rw [← hr] at hmap
      exact stop_of_walk hp hw hl hpc hmap (by rw [hr]; unfold NoWrap; omega) hR
  have hr8 : ∀ {st' : MachineState} {S' : SState} {env : Env}, Match env S' st'.data →
      S'.reg .rsp = some (.ptr 0 8) → env.base 0 = fb m0 → reg st'.data .rsp - 8#64 = fb m0 :=
    fun {st' S' env} hm hs hb ↦ by
      show st'.data.regs.get64 .rsp - 8#64 = fb m0
      rw [hm.regs _ _ hs]
      show env.base 0 + BitVec.ofInt 64 8 - 8#64 = fb m0
      rw [hb, show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.add_sub_cancel]
  obtain ⟨hgw, hgnw, -⟩ := (hmid.frame.2.2.2.2.2.1).1 "malloc" (by simp [runtimeSyms])
  have hgap : Apart (fb m0) 312 (gotAddr "malloc") 8 :=
    EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦
      hb0.rt.2.2.2.2.2 "malloc" (by simp [runtimeSyms]) j hj (hb0.fb_scratch hin)
  refine got_then "malloc" hp wHighA h.pc h.rsp (hmid.fb_mapped hb0) hFnw hgw hgnw hgap (fun _ ↦ 0)
    (Host.addrOf (k + 70)).toBitVec (by simp [AllOf, Stop.RetOk])
    ⟨fun st4 h4 hk34 _ ↦ ?_, fun st4 h4 hk34 hu34 ↦ ?_, fun st4 h4 hk34 _ ↦ ?_, trivial⟩
  · -- `n < low_vars`: `slice_index_fail`.
    obtain ⟨hm, -, hpc⟩ := h4
    exact hstop wStop486 (by simp [stopEntries]) hpc (hr8 hm highAFacts.2.2.2.2.2.2.2.1 rfl)
      fun i hi ↦ hk34 _ (hmid.fb_mapped hb0 i hi)
  swap
  · -- The shift above `58`: `handle_error`.
    obtain ⟨hm, -, hpc⟩ := h4
    exact hstop wStop58 (by simp [stopEntries]) hpc (hr8 hm highAFacts.2.2.2.2.2.2.2.2 rfl)
      fun i hi ↦ hk34 _ (hmid.fb_mapped hb0 i hi)
  -- `malloc(24 · 2^(n - low_vars))`.
  obtain ⟨hm, -, hpc, hret4⟩ := h4
  obtain ⟨hrdi4, hrbp4, hr13_4, hr14_4, hrsp4, hkeep4, hmem4, -, -⟩ := highAFacts
  set env := { Env.ofMachine st.data [(fb m0, 312), (gotAddr "malloc", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 70)).toBitVec with roRegions := [1] }
  have hlvle := lvOf_le pt
  have hlvW : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 72) 8 (lvOf pt) := by
    have := h.lv; rwa [hn] at this
  have hlvE : (Sym.load 0 72 8).eval env = BitVec.ofNat 64 (lvOf pt) := Trace.eval_load hlvW
  have hnhi : nHiS.eval env = BitVec.ofNat 64 (pt.length - lvOf pt) := by
    show BinOp.apply .sub .W64 (reg st.data .r14) ((Sym.load 0 72 8).eval env) = _
    rw [hlvE, h.r14, show reg m0 .r8 = BitVec.ofNat 64 pt.length by
      rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq], sub_apply hlvle (by omega)]
  have hsh : shS.eval env = BitVec.ofNat 64 (pt.length - lvOf pt) := by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (nHiS.eval env)) (BitVec.ofNat 64 63) = _
    rw [hnhi, FillTab.sh_apply _ (by omega)]
  have hHlt : hOf pt ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) (by omega)
  have hrdi : reg st4.data .rdi = BitVec.ofNat 64 (24 * hOf pt) := by
    show st4.data.regs.get64 .rdi = _
    rw [hm.regs _ _ hrdi4]
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 24) (shS.eval env) = _
    rw [hsh, Trace.shl_apply _ _ (by omega), Nat.mul_comm]
  have hrsp4' : rspOf st4.data = fb m0 := by
    show st4.data.regs.get64 .rsp = _
    rw [hm.regs _ _ hrsp4]
    exact Trace.add_ofInt_zero _
  have hs4 : SameOutside st.data.dmem st4.data.dmem (InRange (fb m0) 160) := fun q hq ↦
    hu34 q (not_written_below (N := 160) rfl (by rw [hmem4]; decide) (by decide) hfbW hq)
  have hmid4 := hmid.frame_writes hb0 hk34 fun q hq ↦ hs4 q fun hin ↦ hq (by unfold InRange at hin ⊢; omega)
  have hout4 : WordAt st4.data.dmem (fb m0 + BitVec.ofNat 64 152) 8 (reg m0 .rdi).toNat := by
    have := FillDbl.wordAt_of_find (q := 0) (o := 152) (v := .reg .r15) hm rfl (by decide) (by rw [hmem4]; decide)
    rwa [show (Sym.reg .r15).eval env = reg m0 .rdi from h.r15] at this
  have hw4 : ∀ {o n v : Nat}, 8 ≤ o → o + n ≤ 152 ∨ 160 ≤ o → o + n ≤ 312 →
      WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) n v → WordAt st4.data.dmem (fb m0 + BitVec.ofNat 64 o) n v :=
    fun ho1 ho2 ho3 hw ↦ hw.of_agree fun i hi ↦ hu34 _ (not_written_off rfl
      (by rw [FillDbl.addr_ofNat_add, toNat_add (by omega)]) (o := _) fun w hw' ↦ by
        rw [hmem4] at hw'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        rcases hw' with rfl | rfl <;> simp <;> omega)
  have hdf4 : st4.data.df = false := hm.df.trans h.df
  have hTc : Sc + 304 ≤ S := by omega
  -- `malloc`'s size `24 · 2^(n - low_vars)` is positive (`MallocSpec`'s `0 < RDI`).
  have hpos4 : 0 < (reg st4.data .rdi).toNat := by
    have : 24 * hOf pt < 2 ^ 64 := by omega
    rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  refine Eventually.bind (Spec.apply (hmal σc) hpc ⟨hmid4.rtPre hb0 hrsp4' hTc, hpos4, hdf4⟩)
    fun st5 ⟨hpc5, hrsp5, ⟨σ2, hal⟩, hdf5⟩ ↦ ?_
  have hla4 : LiveApart σc st4.data.dmem := hmid4.frame.2.2.1
  have hll : ∀ i < X.T, 0 < (linesc i).2 → lineBlock (linesc i) ∈ σ2.live := fun i hi hpos ↦ by
    have := (hmid4.disp.tls i hi).2.1 hpos
    rcases hal.2 with ⟨-, he⟩ | ⟨-, -, -, he⟩ <;> rw [he] <;> simp [this]
  have hsub2 : ∀ b ∈ σc.live, b ∈ σ2.live := fun b hb ↦ by
    rcases hal.2 with ⟨-, he⟩ | ⟨-, -, -, he⟩ <;> rw [he] <;> simp [hb]
  have hmid5 : Mid rt S σ X lines m0 σ2 linesc st5.data :=
    hmid4.call hb0 hrsp4' hTc hal.1 hal.2.2 (fun _ h ↦ h.elim) (fun b hb hpos hne ↦ hsub2 b
      (hmid4.live b hb hpos hne)) hll (FillTab.allocated_fresh hal)
  have hsv5 := hal.1.1
  have hfr5 : Frame rt σc σ2 (scratch st4.data Sc) (fun _ ↦ False) st4.data st5.data :=
    KeccakGkr.Frame.of_post hal.1
  have hw5 : ∀ {o n v : Nat}, 8 ≤ o → o + n ≤ 312 → WordAt st4.data.dmem (fb m0 + BitVec.ofNat 64 o) n v →
      WordAt st5.data.dmem (fb m0 + BitVec.ofNat 64 o) n v := fun ho hon hw ↦
    hmid4.frame_word hb0 hrsp4' hTc hfr5 (fun q hq ↦ .inl hq) (fun _ h ↦ h.elim) ho hon hw
  have hrsp5' : rspOf st5.data = fb m0 + 8#64 := by rw [hrsp5, hrsp4']
  -- `low`, kept by `malloc`.
  have hlow5 : Blk σ X lines m0 σ2 linesc p (192 * w8Of pt) :=
    hlow0.step (d := st4.data.dmem) hla4 (hsub2 _ hlow0.live) fun i hi q hq ↦ .inr (.inr ⟨i, hi, hq⟩)
  have hlowB : ∀ q, InRange p (192 * w8Of pt) q → st5.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    have hb := hlow0.byte hla4 hq
    have hg : Gf σ X lines m0 q := by obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq; exact hlow0.gf j hj
    have hu := hmid4.gf_untouched hb0 hrsp4' hTc hg hb.2.2
    rw [KeccakGkr.Frame.get_eq hfr5 hb.1 hu.1 (fun h ↦ h) hb.2.1, hs4 q fun hin ↦
      hb0.gf_not_stack hg (hb0.fb_scratch (by unfold InRange at hin ⊢; omega))]
  -- The walk to `fill_eq_table`'s call.
  refine fr_then hp wHigh (by rw [hpc5, hret4]) hrsp5' (hmid5.fb_mapped hb0) hFnw (fun _ ↦ 0)
    (Host.addrOf (k + 83)).toBitVec (by simp [AllOf, Stop.RetOk])
    ⟨fun st6 h6 hk56 _ ↦ ?_, fun st6 h6 hk56 hu56 ↦ ?_, trivial⟩
  · -- `malloc` failed: `handle_error`.
    obtain ⟨hm6, -, hpc6⟩ := h6
    exact hstop wStop58 (by simp [stopEntries]) hpc6 (hr8 hm6 highFacts.2.2.2.2.2.2.2.2.2 rfl)
      fun i hi ↦ hk56 _ (hmid5.fb_mapped hb0 i hi)
  obtain ⟨hm6, hc6, hpc6, hret6⟩ := h6
  obtain ⟨hrdi6, hrsi6, hrdx6, hrcx6, hrsp6, hmem6, hr14_6, hr15_6, hkeep6, -⟩ := highFacts
  have hhi0 : reg st5.data .rax ≠ 0 := FillTab.ne_zero_of_cond hc6.1
  rcases hal.2 with ⟨h0, -⟩ | ⟨-, hha, -, hlive2⟩
  · exact absurd h0 hhi0
  set hi := reg st5.data .rax with hhi_def
  rw [hrdi] at hha hlive2
  have hHN : (BitVec.ofNat 64 (24 * hOf pt)).toNat = 24 * hOf pt := by
    rw [BitVec.toNat_ofNat]; omega
  rw [hHN] at hha hlive2
  have hHpos : 0 < 24 * hOf pt := by positivity
  have hhiLive : (hi, 24 * hOf pt) ∈ σ2.live := by rw [hlive2]; exact List.mem_cons_self
  -- `high`'s bytes: the runtime's or unmapped at `malloc`'s call.
  have hhiGf : ∀ i < 24 * hOf pt, Gf σ X lines m0 (hi + BitVec.ofNat 64 i) := fun i hi' ↦ by
    rcases (hha.2.2 i hi').1 with ho | hn' | hf
    · rcases hmid4.frame.2.2.2.2.1 _ ho with h' | h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
      · exact h'
    · exact hmid4.gf_of_none hn'
    · exact hf.elim
  have hhiOff : ∀ i < X.T, ∀ j < 24 * hOf pt,
      ¬ InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 (hi + BitVec.ofNat 64 j) :=
    fun i hi' j hj hin ↦ hmid4.disp.fresh_not_line hla4
      ((hha.2.2 j hj).1.imp_right fun h ↦ h.elim (fun h ↦ h) False.elim) ⟨i, hi', hin⟩
  have hhiBlk : Blk σ X lines m0 σ2 linesc hi (24 * hOf pt) := ⟨hHpos, hhiLive, hhiGf, hhiOff⟩
  have hs8 : SameOutside st5.data.dmem st6.data.dmem (InRange (fb m0) 8) := fun q hq ↦
    hu56 q (not_written_below (N := 8) rfl (by rw [hmem6]; decide) (by decide) hfbW hq)
  have hmid6 := hmid5.frame_writes hb0 hk56 fun q hq ↦ hs8 q fun hin ↦ hq (by unfold InRange at hin ⊢; omega)
  have hrsp6 : rspOf st6.data = fb m0 := by
    show st6.data.regs.get64 .rsp = _
    rw [hm6.regs _ _ hrsp6]
    exact Trace.add_ofInt_zero _
  have hw6 : ∀ {o n v : Nat}, 8 ≤ o → o + n ≤ 312 → WordAt st5.data.dmem (fb m0 + BitVec.ofNat 64 o) n v →
      WordAt st6.data.dmem (fb m0 + BitVec.ofNat 64 o) n v :=
    fun ho _ hw ↦ hw.of_agree fun i hi ↦ hs8 _ fun hin ↦ by
      rw [FillDbl.addr_ofNat_add, Runtime.inRange_iff (by omega), toNat_add (by omega)] at hin
      omega
  -- The registers at `fill_eq_table`'s entry.
  set env5 := Env.ofMachine st5.data [(fb m0, 312)] (fun _ ↦ 0) (Host.addrOf (k + 83)).toBitVec
  have hrbp5 : reg st5.data .rbp = BitVec.ofNat 64 (lvOf pt) :=
    (hsv5.1 .rbp rfl).trans ((hm.regs _ _ hrbp4).trans hlvE)
  have hr13_5 : reg st5.data .r13 = BitVec.ofNat 64 (pt.length - lvOf pt) :=
    (hsv5.1 .r13 rfl).trans ((hm.regs _ _ hr13_4).trans hsh)
  have hr14_5 : reg st5.data .r14 = BitVec.ofNat 64 (pt.length - lvOf pt) :=
    (hsv5.1 .r14 rfl).trans ((hm.regs _ _ hr14_4).trans hnhi)
  have hpt5 : WordAt st5.data.dmem (fb m0 + BitVec.ofNat 64 40) 8 (reg m0 .rcx).toNat :=
    hw5 (by decide) (by decide) (hw4 (by decide) (by decide) (by decide) h.point)
  have hpow : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 (pt.length - lvOf pt)) =
      BitVec.ofNat 64 (hOf pt) := by
    rw [Trace.shl_apply _ _ (by omega), Nat.mul_one]
  have hrdi6' : reg st6.data .rdi = reg m0 .rcx + BitVec.ofNat 64 (24 * lvOf pt) := by
    show st6.data.regs.get64 .rdi = _
    rw [hm6.regs _ _ hrdi6]
    show BinOp.apply .add .W64 ((Sym.load 0 40 8).eval env5) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (reg st5.data .rbp) (BinOp.apply .mul .W64 (reg st5.data .rbp)
        (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [show (Sym.load 0 40 8).eval env5 = BitVec.ofNat 64 (reg m0 .rcx).toNat from Trace.eval_load hpt5, hrbp5, BitVec.ofNat_toNat, BitVec.setWidth_eq, addr24_apply _ _]
  have hrsi6' : reg st6.data .rsi = BitVec.ofNat 64 (pt.drop (lvOf pt)).length := by
    rw [length_drop_lv]; exact (hm6.regs _ _ hrsi6).trans hr14_5
  have hrcx6' : reg st6.data .rcx = BitVec.ofNat 64 (2 ^ (pt.drop (lvOf pt)).length) := by
    rw [length_drop_lv]
    show st6.data.regs.get64 .rcx = _
    rw [hm6.regs _ _ hrcx6]
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg st5.data .r13) = _
    rw [hr13_5, hpow]
  have hrdx6' : reg st6.data .rdx = hi := hm6.regs _ _ hrdx6
  have hdf6 : st6.data.df = false := hm6.df.trans hdf5
  have hT304 : S - 304 + 304 ≤ S := by omega
  -- `fill_eq_table`'s precondition.
  have hla6 : LiveApart σ2 st6.data.dmem := hmid6.frame.2.2.1
  have hlen : (pt.drop (lvOf pt)).length = pt.length - lvOf pt := length_drop_lv pt
  have hpre6 : FillTabPre rt (S - 304) Sc σ2 X linesc (pt.drop (lvOf pt)) st6.data := {
    rt := hmid6.rtPre hb0 hrsp6 hT304
    df := hdf6
    rsp16 := by have := he.rsp16; rw [hrsp6, h5]; omega
    hS := by
      unfold stackFor levelBytes
      rw [hlen]
      have : (pt.length - lvOf pt) / 10 ≤ 5 := by omega
      have : 240 * ((pt.length - lvOf pt) / 10 + 1) ≤ 1440 := by omega
      omega
    hSc := he.hSc
    rsi := hrsi6'
    rcx := hrcx6'
    rAt := by
      rw [hrdi6']
      refine MleEval.EsAt.drop (fun i hi' ↦ FillDbl.eAt_of_agree (he.ptAt i hi') fun t ht ↦ ?_) _
      rw [FillDbl.addr_ofNat_add]
      have := hmid6.area_keep he.ptA he.outPt (24 * i + t) (by omega)
      exact this
    rA := by
      rw [hrdi6', hlen]
      by_cases h0 : pt.length - lvOf pt = 0
      · rw [h0, Nat.mul_zero]; exact Area.zero' _
      · exact hmid6.area_call hb0 hrsp6 he.ptA (o := 24 * lvOf pt) (by omega) (by omega)
    out := by
      rw [hrdx6', hlen]
      refine ⟨fun i hi' ↦ hk56 _ (hha.1 i hi'), hha.2.1, fun i hi' hs ↦ hb0.gf_not_stack (hhiGf i hi')
        (hb0.callee_scratchRet hrsp6 hT304 hs).1, (hmid6.frame.2.2.2.2.2.1).2.1 _ hhiLive,
        fun i hi' ↦ ⟨(hha.2.2 i hi').2.1, hmid6.gf_not_shared hb0 (hhiGf i hi')
          fun ⟨j, hj, hl⟩ ↦ hhiOff j hj i hi' hl⟩⟩
    apOR := fun hpos ↦ by
      rw [hrdx6', hrdi6', hlen]
      rw [hlen] at hpos
      exact gf_apart hHpos (by omega) hha.2.1 hhiGf fun j hj ↦ by
        rw [FillDbl.addr_ofNat_add]
        exact he.ptA.ro.off (i := 24 * lvOf pt + j) (by omega)
    one := hmid6.areaRo_word he.oneA he.outOne he.one
    oneA := by simpa using hmid6.areaRo_call hb0 hrsp6 he.oneA (o := 0) (by omega) (by decide)
    s32 := hmid6.areaRo_word he.s32A he.outS32 he.s32
    s32Al := he.s32Al
    s32A := by simpa using hmid6.areaRo_call hb0 hrsp6 he.s32A (o := 0) (by omega) (by decide)
    s16 := hmid6.areaRo_word he.s16A he.outS16 he.s16
    s16Al := he.s16Al
    s16A := by simpa using hmid6.areaRo_call hb0 hrsp6 he.s16A (o := 0) (by omega) (by decide)
    apOConst := by
      rw [hrdx6', hlen]
      exact ⟨gf_apart hHpos (by decide) hha.2.1 hhiGf fun j hj ↦ he.oneA.off hj,
        gf_apart hHpos (by decide) hha.2.1 hhiGf fun j hj ↦ he.s32A.off hj,
        gf_apart hHpos (by decide) hha.2.1 hhiGf fun j hj ↦ he.s16A.off hj⟩
    disp := hmid6.disp
    stack := fun q hq ↦ (hmid6.stack hb0 (hb0.callee_scratchRet hrsp6 hT304 hq).1).2.2.1
    there := hmid6.there hb0 }
  obtain ⟨d6, pc6⟩ := st6
  simp only at hpc6 hret6
  subst hpc6
  refine Eventually.bind (hFill (S - 304) σ2 linesc (pt.drop (lvOf pt)) d6 hpre6) fun st7 h7 ↦ ?_
  rcases h7 with ⟨hpc7, hrsp7, hpost⟩ | hstop7
  swap
  · exact .done _ (hR _ hstop7)
  obtain ⟨hsv7, hdf7, hhk7, hval7, σ3, lines3, hfr7, hlive7, hnl7, hdisp7, hsi7, hnew7⟩ := hpost
  have hmid7 := hmid6.compose hb0 hrsp6 hT304 hfr7 hhk7 (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inl hq
      · rw [hrdx6', hlen] at hq
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
        exact .inr (.inr (.inr (.inl (hhiGf j hj))))
      · exact .inr (.inr (.inl hq)))
    (fun q hq ↦ hq) hlive7 hnl7 hdisp7 hsi7
  have hw7 : ∀ {o n v : Nat}, 8 ≤ o → o + n ≤ 312 → WordAt d6.dmem (fb m0 + BitVec.ofNat 64 o) n v →
      WordAt st7.data.dmem (fb m0 + BitVec.ofNat 64 o) n v := fun ho hon hw ↦
    hmid6.frame_word hb0 hrsp6 hT304 hfr7 (fun q hq ↦ by
        rcases hq with hq | hq | hq
        · exact .inl hq
        · rw [hrdx6', hlen] at hq
          obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
          exact .inr (.inr (.inl (hhiGf j hj)))
        · exact .inr (.inl hq))
      (fun q ⟨i, hi', hl⟩ ↦ hmid6.newLines i hi' q hl) ho hon hw
  have hww : ∀ {o n v : Nat}, 8 ≤ o → o + n ≤ 152 ∨ 160 ≤ o → o + n ≤ 312 →
      WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) n v → WordAt st7.data.dmem (fb m0 + BitVec.ofNat 64 o) n v :=
    fun ho1 ho2 ho3 hw ↦ hw7 ho1 ho3 (hw6 ho1 ho3 (hw5 ho1 ho3 (hw4 ho1 ho2 ho3 hw)))
  -- `low` and `high` after the call.
  have hloLive : (p, 192 * w8Of pt) ∈ σ2.live := hlow5.live
  have hhiNeLine : ∀ i < X.T, (hi, 24 * hOf pt) ≠ lineBlock (linesc i) := fun i hi' he' ↦
    hhiBlk.ne_line hi' he'.symm
  have hlow7 : Blk σ X lines m0 σ3 lines3 p (192 * w8Of pt) :=
    hlow5.step (d := d6.dmem) hla6 (hlive7 _ hloLive hlow5.pos fun i hi' he' ↦ hlow5.ne_line hi' he'.symm)
      hnl7
  have hhi7 : Blk σ X lines m0 σ3 lines3 hi (24 * hOf pt) :=
    hhiBlk.step (d := d6.dmem) hla6 (hlive7 _ hhiLive hHpos hhiNeLine) hnl7
  -- `low`'s bytes: none of `high`'s, untouched by the call.
  have hdis2 := hla6.2.1
  have hlohi : ∀ q, InRange p (192 * w8Of pt) q → ¬ InRange hi (24 * hOf pt) q := fun q hq hq' ↦ by
    have hne : (hi, 24 * hOf pt) ≠ (p, 192 * w8Of pt) := fun he' ↦ by
      have hpe : hi = p := congrArg Prod.fst he'
      have hb := hlow0.byte hla4 (q := p + BitVec.ofNat 64 0)
        (FillTab.inRange_add_of_lt (by have := hlow0.pos; omega))
      rcases (hha.2.2 0 hHpos).1 with ho | hn' | hf
      · exact hb.1 (hpe ▸ ho)
      · exact KeccakGkr.not_isNone_of_isSome hb.2.1 (hpe ▸ hn')
      · exact hf
    exact live_not_both hla6 hloLive hhiLive hne.symm hq hq'
  have hlowB7 : ∀ q, InRange p (192 * w8Of pt) q → st7.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    have hg : Gf σ X lines m0 q := by obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq; exact hlow5.gf j hj
    have hb6 := hlow5.byte hla6 hq
    have hu := hmid6.gf_untouched hb0 hrsp6 hT304 hg hb6.2.2
    rw [hlow5.keep hfr7 hla6 (fun q' hq' hw ↦ by
        rcases hw with hw | hw | hw
        · exact (hmid6.gf_untouched hb0 hrsp6 hT304 (by
            obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq'; exact hlow5.gf j hj) (hlow5.byte hla6 hq').2.2).1 hw
        · rw [hrdx6', hlen] at hw; exact hlohi q' hq' hw
        · exact (hmid6.gf_untouched hb0 hrsp6 hT304 (by
            obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq'; exact hlow5.gf j hj) (hlow5.byte hla6 hq').2.2).2.1 hw) hq,
      hs8 q fun hin ↦ hb0.gf_not_stack hg (hb0.fb_scratch (by unfold InRange at hin ⊢; omega)), hlowB q hq]
  refine cont st7 σ3 lines3 hi {
    pc := by rw [hpc7]; exact hret6
    rsp := by rw [hrsp7, hrsp6]
    df := hdf7
    rbx := (hsv7.1 .rbx rfl).trans ((reg_of_keepsAll (fun r v h ↦ hm6.regs r v h) hkeep6 (by simp)).trans
      ((hsv5.1 .rbx rfl).trans ((reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep4 (by simp)).trans h.rbx)))
    r12 := (hsv7.1 .r12 rfl).trans ((reg_of_keepsAll (fun r v h ↦ hm6.regs r v h) hkeep6 (by simp)).trans
      ((hsv5.1 .r12 rfl).trans ((reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep4 (by simp)).trans h.r12)))
    r14 := (hsv7.1 .r14 rfl).trans (hm6.regs _ _ hr14_6)
    r15 := (hsv7.1 .r15 rfl).trans (by
      show d6.regs.get64 .r15 = _
      rw [hm6.regs _ _ hr15_6]
      show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg st5.data .r13) = _
      rw [hr13_5, hpow])
    mid := hmid7
    point := hww (by decide) (by decide) (by decide) h.point
    lv := by have := hww (by decide) (by decide) (by decide) h.lv; rwa [hn] at this
    out := hw7 (by decide) (by decide) (hw6 (by decide) (by decide) (hw5 (by decide) (by decide) hout4))
    lowCap := by have := hww (by decide) (by decide) (by decide) h.lowCap; rwa [hn] at this
    lowPtr := hww (by decide) (by decide) (by decide) h.lowPtr
    lowLen := by have := hww (by decide) (by decide) (by decide) h.lowLen; rwa [hn] at this
    low := hlow7
    lowVal := fun threads ↦ by
      have hv := h.lowVal threads
      rw [hn] at hv
      rw [show w8Of pt = 2 ^ min pt.length 10 / 8 from rfl, show lvOf pt = min pt.length 10 from rfl, ← hv]
      exact weightsAt_congr' fun i hi ↦ hlowB7 _ (FillTab.inRange_add_of_lt hi)
    high := hhi7
    highVal := fun x hx ↦ by have := hval7 x (by rw [hlen]; exact hx); rwa [hrdx6'] at this
    lowHigh := hlohi
    fresh := by
      have h1 := h.fresh
      rw [hn] at h1
      exact (h1.trans (NewLiveIn.of_sub (σ' := σ2) (e := [(hi, 24 * hOf pt)]) fun b hb ↦ by
        rw [hlive2] at hb
        exact (List.mem_cons.mp hb).symm.imp_right List.mem_singleton.mpr)).trans_nil hnew7 }

end

end ProverX64V3Clmul.Mle.EvalPar
