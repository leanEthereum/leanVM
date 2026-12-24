module

public import ProverX64V3Clmul.Mle.EvalPar.Mid
public import ProverX64V3Clmul.Runtime.Live

/-!
# `mle_eval_par`'s run from the entry to `high` (x86-64)

- `MleEvalParPre.base`: the entry's `Base`, for the dispatch `mleDisp` of the worker `w0`.
- `Mid.start`: `Mid` at the call of `packed_eq` (`AtPacked`), the frame's `304` bytes written.
- `Mid.compose`: `Mid` across a callee whose effect is a `Frame` from the frame's base that writes
  its stack, the frame's locals, the dispatch's bytes, `Born` bytes and the result, gives the runtime
  the scratches' lines, and leaves the dispatch's shared memory (`DispAt`) with new lines.
- `packed_mid`: `packed_eq`'s return (`PackedEqPost`) gives `AtHigh`: `low`'s `Vec` at `F + 152`,
  its `Weights8` block `Blk` holding `packedEq` of the point's first `low_vars` coordinates.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area Born Gf gf_iff mleDisp DispParts)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqPost)
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff inRange_num)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of eq_add_of_inRange)

/-! ## The entry's `Base` -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {table : List K} {point : List E} {m : MachineData}

/-- **The entry's `Base`**, for the dispatch `mleDisp` of the worker `w0` at `cell`. -/
theorem _root_.ProverAsm.Contract.Commit.MleEvalPar.MleEvalParPre.base
    (hpre : MleEvalParPre rt S σ T pool wp cell sc table point m) (hS : stackNeed Sc ≤ S) {w0 : Nat}
    (hw0 : WordAt m.dmem cell 8 w0) (hlt : w0 < T) :
    Base rt S Sc σ (mleDisp T pool wp cell w0 sc) sc.lines m := by
  have hp := hpre.parts
  have hmap : Mapped m.dmem (reg m .rdi) 24 := hpre.2.2.2.2.2.2.2.2.2.1
  refine ⟨hp.rt, hS, hp.dispAt hw0 hlt, fun q hq ↦ hp.stack q hq, ?_⟩
  exact hp.area (r := (reg m .rdi, 24)) (by simp [mleRegions])
    (fun h ↦ by cases congrArg Prod.snd h) (fun h ↦ by cases congrArg Prod.snd h)
    (fun h ↦ by have := congrArg Prod.snd h; simp [vtableCall] at this)
    (fun h ↦ by cases congrArg Prod.snd h) le_rfl hmap

end

/-! ## The run's state at the call of `packed_eq` and across callees -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}

/-- **`Mid` at the call of `packed_eq`**: the frame's `304` bytes written, the saved words in place. -/
theorem Mid.start (hb0 : Base rt S Sc σ X lines m0) {st : MachineState} (h : AtPacked k m0 st) :
    Mid rt S σ X lines m0 σ lines st.data := by
  have hfr : ∀ q, InRange (fb m0) 304 q → scratchRet m0 S q := fun q hq ↦
    FillTab.scratchRet_of_scratch (hb0.fb_scratch' hq)
  have hsame : ∀ q, ¬ InRange (fb m0) 304 q → st.data.dmem.get? q = m0.dmem.get? q := h.same
  refine ⟨(FillTab.frame_of_same (G := fun _ ↦ False) hb0.rt h.kept hsame
      (fun q hq ↦ (hb0.stack_byte (hfr q hq)).2.1)
      (fun l hl i hi hq ↦ hb0.rt.2.2.2.2.2 l hl i hi (hfr _ hq))).mono
      (fun q hq ↦ .inl (hb0.fb_scratch' hq)) fun _ h ↦ False.elim h,
    fun b hb _ _ ↦ hb, fun i hi q hq ↦ .inl ⟨i, hi, hq⟩,
    DispAt.of_agree hb0.disp h.kept (fun q hq ↦ hsame q fun hin ↦ (hb0.stack_byte (hfr q hin)).2.2.1 hq)
      (fun q hq ↦ (hb0.disp.own q hq).1) fun i hi ↦ (hb0.disp.tls i hi).2.1,
    fun hT q hq ↦ hsame q fun hin ↦ (hb0.stack_byte (hfr q hin)).2.2.1 (Disp.shared_of_array hT hq),
    ⟨fun j hj ↦ hsame _ fun hin ↦ ?_, h.push⟩⟩
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  rw [Runtime.inRange_iff (by rw [h5]; omega), h5, toNat_add (by omega)] at hin
  omega

omit [Host] in
variable [Kraken.Labels] in
/-- A byte the dispatch writes at `m` is one `Mid` allows to write, off the saved words. -/
theorem Mid.W_wf {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines m0 σc linesc m) {q : BitVec 64} (hq : X.W linesc m.dmem q) :
    Wf S σ X lines m0 q := by
  rcases hq with ⟨hT, hpm⟩ | hit | hl
  · exact .inr (.inr (.inl (.inl ⟨hT, (poolMem_congr (h.arr hT) q).mp hpm⟩)))
  · exact .inr (.inr (.inl (.inr (.inl hit))))
  · obtain ⟨i, hi, hl⟩ := hl
    rcases h.newLines i hi q hl with hl' | hb
    · exact .inr (.inr (.inl (.inr (.inr hl'))))
    · exact .inr (.inr (.inr hb))

/-- **`Mid` across a callee** from the frame's base, with `T ≤ S - 304` bytes of stack: its effect a
`Frame` that writes its stack, the frame's first `256` bytes, the dispatch's bytes, `Born` bytes and
the result, gives the runtime the scratches' lines, keeps the live blocks but the lines, and leaves
the dispatch's shared memory with new lines made of the memory the runtime could change. -/
theorem Mid.compose {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    (hrsp : rspOf m = fb m0) {T : Nat} (hT : T + 304 ≤ S) {σc' : RtState}
    {linesc' : Nat → BitVec 64 × Nat} {Wc Gc : BitVec 64 → Prop} {m' : MachineData}
    (hf : Frame rt σc σc' Wc Gc m m')
    (hW : ∀ q, Wc q → scratch m T q ∨ InRange (fb m0) 256 q ∨ X.W linesc m.dmem q ∨ Gf σ X lines m0 q ∨
      InRange (reg m0 .rdi) 24 q)
    (hG : ∀ q, Gc q → ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q)
    (hlive : ∀ b ∈ σc.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (linesc i)) → b ∈ σc'.live)
    (hnl : ∀ i < X.T, ∀ q, InRange (lineBlock (linesc' i)).1 (lineBlock (linesc' i)).2 q →
      RtMem σc X.T linesc m.dmem q)
    (hD : DispAt X σc' linesc' m'.dmem)
    (harr : 2 ≤ X.T → ∀ q, InRange X.wp (workerBytes * X.T) q → m'.dmem.get? q = m.dmem.get? q) :
    Mid rt S σ X lines m0 σc' linesc' m' := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hsc : ∀ q, scratch m T q → scratch m0 S q := fun q hq ↦
    (hb0.callee_scratchRet hrsp hT (FillTab.scratchRet_of_scratch hq)).2 (by
      rw [scratch_iff (by rw [hrsp, h5]; omega), hrsp] at hq; omega)
  have hgf : ∀ q, Gc q → Gf σ X lines m0 q := fun q hq ↦ by
    obtain ⟨i, hi, hl⟩ := hG q hq
    exact h.newLines i hi q hl
  refine ⟨(h.frame.trans hf).mono (fun q hq ↦ hq.elim id fun hw ↦ ?_) (fun q hq ↦ hq.elim id (hgf q)),
    fun b hb hpos hne ↦ hlive b (h.live b hb hpos hne) hpos (h.live_ne_line hb0 hb hpos hne),
    fun i hi q hq ↦ ?_, hD, fun hT' q hq ↦ (harr hT' q hq).trans (h.arr hT' q hq),
    h.saves.of_agree fun q hq ↦ ?_⟩
  · rcases hW q hw with hw | hw | hw | hw | hw
    · exact .inl (hsc q hw)
    · exact .inl (hb0.fb_scratch' (by unfold InRange at hw ⊢; omega))
    · exact h.W_wf hw
    · rcases hw with hl | hb
      · exact .inr (.inr (.inl (.inr (.inr hl))))
      · exact .inr (.inr (.inr hb))
    · exact .inr (.inl hw)
  · rcases hnl i hi q hq with ho | hn | hl
    · rcases h.frame.2.2.2.2.1 q ho with h' | h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
      · exact h'
    · exact .inr (.inr (KeccakGkr.isNone_of_kept h.frame.1 hn))
    · obtain ⟨j, hj, hl⟩ := hl
      exact h.newLines j hj q hl
  · -- The saved words: above the callee's stack, the frame's locals and the result.
    have hq0 : scratchRet m0 S q := by
      rw [hb0.scratchRet_iff]
      rw [Runtime.inRange_iff (by rw [toNat_add (by omega), h5]; omega), toNat_add (by omega), h5] at hq
      omega
    have hqN : (fb m0).toNat + 256 ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 312 := by
      rw [Runtime.inRange_iff (by rw [toNat_add (by omega), h5]; omega), toNat_add (by omega)] at hq
      omega
    obtain ⟨hm, ho, hs, -⟩ := h.stack hb0 hq0
    refine KeccakGkr.Frame.get_eq hf ho (fun hw ↦ ?_) (fun hg ↦ hb0.gf_not_stack (hgf q hg) hq0) hm
    rcases hW q hw with hw | hw | hw | hw | hw
    · rw [scratch_iff (by rw [hrsp, h5]; omega), hrsp] at hw; omega
    · rw [Runtime.inRange_iff (by rw [h5]; omega)] at hw; omega
    · exact hs (.inl hw)
    · exact hb0.gf_not_stack hw hq0
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hw
      exact hb0.out.2.2.1 j hj hq0

end

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}

/-- **A frame byte above the return slot survives a callee** from the frame's base that writes its
stack (below the frame), the dispatch's bytes, `Gf` bytes and the result, and gives the runtime `Gf`
bytes. -/
theorem Mid.frame_byte {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    (hrsp : rspOf m = fb m0) {T : Nat} (hT : T + 304 ≤ S) {σc' : RtState} {Wc Gc : BitVec 64 → Prop}
    {m' : MachineData} (hf : Frame rt σc σc' Wc Gc m m')
    (hW : ∀ q, Wc q → scratch m T q ∨ X.W linesc m.dmem q ∨ Gf σ X lines m0 q ∨
      InRange (reg m0 .rdi) 24 q)
    (hG : ∀ q, Gc q → Gf σ X lines m0 q) {q : BitVec 64} (hq : InRange (fb m0 + 8#64) 304 q) :
    m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  rw [Runtime.inRange_iff (by rw [toNat_add (by omega), h5]; omega), show (8#64 : BitVec 64) =
    BitVec.ofNat 64 8 from rfl, toNat_add (by omega), h5] at hq
  have hq0 : scratchRet m0 S q := by rw [hb0.scratchRet_iff]; omega
  obtain ⟨hm, ho, hs, -⟩ := h.stack hb0 hq0
  refine KeccakGkr.Frame.get_eq hf ho (fun hw ↦ ?_) (fun hg ↦ hb0.gf_not_stack (hG q hg) hq0) hm
  rcases hW q hw with hw | hw | hw | hw
  · rw [scratch_iff (by rw [hrsp, h5]; omega), hrsp, h5] at hw; omega
  · exact hs (.inl hw)
  · exact hb0.gf_not_stack hw hq0
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hw
    exact hb0.out.2.2.1 j hj hq0

/-- A frame word above the return slot survives such a callee. -/
theorem Mid.frame_word {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    (hrsp : rspOf m = fb m0) {T : Nat} (hT : T + 304 ≤ S) {σc' : RtState} {Wc Gc : BitVec 64 → Prop}
    {m' : MachineData} (hf : Frame rt σc σc' Wc Gc m m')
    (hW : ∀ q, Wc q → scratch m T q ∨ X.W linesc m.dmem q ∨ Gf σ X lines m0 q ∨
      InRange (reg m0 .rdi) 24 q)
    (hG : ∀ q, Gc q → Gf σ X lines m0 q) {o n v : Nat} (ho : 8 ≤ o) (hon : o + n ≤ 312)
    (hw : WordAt m.dmem (fb m0 + BitVec.ofNat 64 o) n v) : WordAt m'.dmem (fb m0 + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ h.frame_byte hb0 hrsp hT hf hW hG (by
    rw [FillDbl.addr_ofNat_add, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      show o + i = 8 + (o - 8 + i) by omega, ← FillDbl.addr_ofNat_add]
    exact Runtime.inRange_add (by decide) (by omega))

/-- A `Gf` byte off the scratches' lines is no byte such a callee writes or is given. -/
theorem Mid.gf_untouched {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Mid rt S σ X lines m0 σc linesc m) (hb0 : Base rt S Sc σ X lines m0)
    (hrsp : rspOf m = fb m0) {T : Nat} (hT : T + 304 ≤ S) {q : BitVec 64} (hg : Gf σ X lines m0 q)
    (hl : ¬ ∃ i < X.T, InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 q) :
    ¬ scratch m T q ∧ ¬ X.W linesc m.dmem q ∧ ¬ InRange (reg m0 .rdi) 24 q := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  refine ⟨fun hs ↦ hb0.gf_not_stack hg (hb0.callee_scratchRet hrsp hT (FillTab.scratchRet_of_scratch hs)).1,
    fun hw ↦ h.gf_not_shared hb0 hg hl (.inl hw), fun hr ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hr
  obtain ⟨hm, ho, hs⟩ := hb0.out.off hj
  rcases hg with ⟨i, hi, hl'⟩ | hb | hb
  · exact hs (.inl (.inr (.inr ⟨i, hi, hl'⟩)))
  · exact ho hb
  · exact KeccakGkr.not_isNone_of_isSome hm hb

end

/-! ## `packed_eq`'s return -/

@[expose] public section

/-- **After `packed_eq`** (directive 46): RSP `F`, the table in RBX, its length in R12, `n` in R14,
the result in R15, RBP and R13 the entry's; the run's state, with `low`'s `Vec` `(W, p, W)` at
`F + 152`, its block of `Weights8` (`Blk`) holding `packedEq` of the point's first `low_vars`
coordinates, the point and `low_vars` at `F + 32` and `F + 64`; no block newly live but `low`'s and
the scratches' lines. -/
structure AtHigh [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (m0 : MachineData) (σc : RtState)
    (linesc : Nat → BitVec 64 × Nat) (pt : List E) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 46)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  rbx : reg st.data .rbx = reg m0 .rsi
  r12 : reg st.data .r12 = reg m0 .rdx
  r14 : reg st.data .r14 = reg m0 .r8
  r15 : reg st.data .r15 = reg m0 .rdi
  rbp : reg st.data .rbp = reg m0 .rbp
  r13 : reg st.data .r13 = reg m0 .r13
  mid : Mid rt S σ X lines m0 σc linesc st.data
  point : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 40) 8 (reg m0 .rcx).toNat
  lv : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 72) 8 (min (reg m0 .r8).toNat 10)
  lowCap : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 160) 8 (2 ^ min (reg m0 .r8).toNat 10 / 8)
  lowPtr : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 168) 8 p.toNat
  lowLen : WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 176) 8 (2 ^ min (reg m0 .r8).toNat 10 / 8)
  low : Blk σ X lines m0 σc linesc p (192 * (2 ^ min (reg m0 .r8).toNat 10 / 8))
  lowVal : ∀ threads, weightsAt st.data.dmem p (2 ^ min (reg m0 .r8).toNat 10 / 8) =
    ProverAsm.Mle.packedEq threads (pt.take (min pt.length 10))
  fresh : NewLiveIn σ σc X.T lines linesc [(p, 192 * (2 ^ min (reg m0 .r8).toNat 10 / 8))]

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData}

/-- **`packed_eq`'s return gives `AtHigh`**: from the call (`AtPacked`) and `packed_eq`'s
postcondition on the point's first `low_vars` coordinates, the dispatch's bytes `D` of the call's
memory. -/
theorem packed_mid (hb0 : Base rt S Sc σ X lines m0) {pt : List E}
    (hn : (reg m0 .r8).toNat = pt.length) {st st' : MachineState} (h : AtPacked k m0 st)
    (hpc : st'.pc = Host.addrOf (k + 46)) (hrsp : rspOf st'.data = rspOf st.data + 8#64)
    (hpost : PackedEqPost rt (S - 304) σ X lines (X.W lines st.data.dmem)
      (pt.take (min pt.length 10)) st.data st'.data) :
    ∃ σc linesc p, AtHigh k rt S σ X lines m0 σc linesc pt p st' := by
  obtain ⟨hS, h1, h2, h5, -⟩ := hb0.geo
  unfold stackNeed at hS
  have hmid := Mid.start hb0 h
  have hlen : (pt.take (min pt.length 10)).length = min (reg m0 .r8).toNat 10 := by
    rw [List.length_take, hn]; omega
  have h3 := h.n3
  have hW8 : 0 < 2 ^ min (reg m0 .r8).toNat 10 / 8 := by
    have : 2 ^ 3 ≤ 2 ^ min (reg m0 .r8).toNat 10 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨hsv, hdf, σ', p, hfr, hcap, hptr, hlenW, hval, hblk, hlive, lines', hD, hnl, hoff, harr, hnew⟩ :=
    hpost
  rw [hlen] at hcap hlenW hval hblk hnew hoff
  obtain ⟨-, hpal, hplive, hpgf⟩ := hblk hW8
  have hrdi : reg st.data .rdi = fb m0 + BitVec.ofInt 64 160 := h.rdi
  have hrdi' : reg st.data .rdi = fb m0 + BitVec.ofNat 64 160 := hrdi
  -- The new lines: made of what the runtime could change, not the dispatch's fixed bytes.
  have hnl' : ∀ i < X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
      RtMem σ X.T lines st.data.dmem q := fun i hi q hq ↦ by
    rcases hnl i hi q hq with ho | hn' | hd
    · exact .inl ho
    · exact .inr (.inl hn')
    · rcases hd with ⟨hT, hpm⟩ | hit | hl
      · exact absurd (.inl ⟨hT, (poolMem_congr (harr hT) q).mpr hpm⟩) (hD.linesApart i hi q hq)
      · exact absurd (.inr (.inl hit)) (hD.linesApart i hi q hq)
      · exact .inr (.inr hl)
  have hmid' := hmid.compose hb0 h.rsp (T := S - 304) (by omega) hfr
    (fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact .inl hq
      · rw [hrdi'] at hq
        exact .inr (.inl (FillTab.inRange_of_sub (by
          have := hb0.fb_noWrap; unfold NoWrap at this ⊢; omega) (by decide) (by decide) hq))
      · exact .inr (.inr (.inl hq)))
    (fun q hq ↦ hq) hlive hnl' hD harr
  -- A frame word above the return slot, off `low`'s `Vec`, is kept.
  have hkeep : ∀ o, 8 ≤ o → o + 8 ≤ 312 → (o + 8 ≤ 160 ∨ 184 ≤ o) → ∀ v,
      WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt st'.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun o ho1 ho2 ho3 v hw ↦
    hw.of_agree fun i hi ↦ by
      have hq0 : scratchRet m0 S (fb m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
        hb0.fb_scratch (by
          rw [FillDbl.addr_ofNat_add]
          exact Runtime.inRange_add (by decide) (by omega))
      have hqN : (fb m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (fb m0).toNat + o + i := by
        rw [FillDbl.addr_ofNat_add, toNat_add (by omega)]; omega
      obtain ⟨hm, ho, hs, -⟩ := hmid.stack hb0 hq0
      refine KeccakGkr.Frame.get_eq hfr ho (fun hw ↦ ?_) (fun hg ↦ ?_) hm
      · rcases hw with hw | hw | hw
        · rw [scratch_iff (by rw [h.rsp, h5]; omega), h.rsp] at hw; omega
        · rw [hrdi', Runtime.inRange_iff (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)] at hw
          omega
        · exact hs (.inl hw)
      · obtain ⟨j, hj, hl⟩ := hg
        exact hs (.inl (.inr (.inr ⟨j, hj, hl⟩)))
  have hcw : ∀ {o : Nat} {v : Nat}, WordAt st'.data.dmem (reg st.data .rdi + BitVec.ofNat 64 o) 8 v →
      WordAt st'.data.dmem (fb m0 + BitVec.ofNat 64 (160 + o)) 8 v := fun hw ↦ by
    rwa [hrdi', BitVec.add_assoc, ← BitVec.ofNat_add] at hw
  refine ⟨σ', lines', p, {
    pc := hpc
    rsp := by rw [hrsp, h.rsp]
    df := hdf
    rbx := (hsv.1 .rbx rfl).trans h.rbx
    r12 := (hsv.1 .r12 rfl).trans h.r12
    r14 := (hsv.1 .r14 rfl).trans h.r14
    r15 := (hsv.1 .r15 rfl).trans h.r15
    rbp := (hsv.1 .rbp rfl).trans h.rbp
    r13 := (hsv.1 .r13 rfl).trans h.r13
    mid := hmid'
    point := hkeep 40 (by decide) (by decide) (by decide) _ h.point
    lv := hkeep 72 (by decide) (by decide) (by decide) _ h.lv
    lowCap := hcw (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcap)
    lowPtr := hcw (o := 8) hptr
    lowLen := hcw (o := 16) hlenW
    low := ⟨by positivity, hplive, fun i hi ↦ ?_, fun i hi j hj hin ↦ hoff i hi _ hin (FillTab.inRange_add_of_lt hj)⟩
    lowVal := hval
    fresh := hnew }⟩
  rcases hpgf i hi with ho | hn' | hl
  · exact .inr (.inl ho)
  · exact .inr (.inr (KeccakGkr.isNone_of_kept h.kept hn'))
  · obtain ⟨j, hj, hl⟩ := hl
    exact .inl ⟨j, hj, hl⟩

end

end ProverX64V3Clmul.Mle.EvalPar
