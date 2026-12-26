module

public import ProverX64V3Clmul.Mle.FillTab.Rows
public meta import ProverX64V3Clmul.Mle.FillTab.Exec

/-!
# `fill_eq_table`'s tail (x86-64)

From the dispatch's end (directive 278, `AtFree`), whichever path ran the claims: `IN_TASK` cleared,
`free(high)`, `free(low)`, the pops and `ret`, to `FillTabPost` (`tail_spec`).

`AtFree` holds the run's state (`Mid`) of the memory `dz` that the machine's agrees with but at
`IN_TASK` (still set), the output's entries `eq(r, ·)` and both tables' blocks live.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearFillEqTable
open NativeRustcX64.Sym.Cfg (freePre_live)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Mle.FillDbl (eAt_of_agree)
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff inRange_num)
open ProverX64V3Clmul.Calib (load_ret)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add toNat_sub_of eq_add_of_inRange)

@[expose] public section

/-- A block the run allocated: live in `σc`, of `Born` bytes off the scratches' lines. -/
structure Block [Kraken.Labels] (σ : RtState) (m0 : MachineData) (X : Disp) (σc : RtState)
    (linesc : Nat → BitVec 64 × Nat) (a : BitVec 64) (n : Nat) : Prop where
  pos : 0 < n
  live : (a, n) ∈ σc.live
  born : ∀ i < n, Born σ m0 (a + BitVec.ofNat 64 i)
  offLines : ∀ i < X.T, ∀ j < n,
    ¬ InRange (lineBlock (linesc i)).1 (lineBlock (linesc i)).2 (a + BitVec.ofNat 64 j)

/-- **At the dispatch's end** (directive 278): RSP `F`, RBX `IN_TASK`'s address; the machine's
memory is `dz` but at `IN_TASK`, and `dz` holds the run's state, `eq(r, ·)` in `out`, both tables'
`Vec`s in the frame, their blocks. -/
structure AtFree [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (r : List E) (m0 : MachineData) (σc : RtState)
    (linesc : Nat → BitVec 64 × Nat) (lo hi : BitVec 64) (dz : DataMem) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 278)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  rbx : reg st.data .rbx = X.it
  agree : ∀ q, q ≠ X.it → st.data.dmem.get? q = dz.get? q
  itMapped : (st.data.dmem.get? X.it).isSome
  n16 : 16 ≤ r.length
  mid : Mid rt S σ X lines r m0 σc linesc { st.data with dmem := dz }
  val : ∀ x < 2 ^ r.length,
    EAt dz (reg m0 .rdx + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x)
  lowCap : WordAt dz (fb m0 + BitVec.ofNat 64 48) 8 1024
  lowPtr : WordAt dz (fb m0 + BitVec.ofNat 64 56) 8 lo.toNat
  highCap : WordAt dz (fb m0 + BitVec.ofNat 64 80) 8 (2 ^ (r.length - 10))
  highPtr : WordAt dz (fb m0 + BitVec.ofNat 64 88) 8 hi.toNat
  low : Block σ m0 X σc linesc lo (24 * 1024)
  high : Block σ m0 X σc linesc hi (24 * 2 ^ (r.length - 10))
  distinct : lo ≠ hi
  /-- No block newly live but the tables' and the scratches' lines. -/
  fresh : NewLiveIn σ σc X.T lines linesc [(lo, 24 * 1024), (hi, 24 * 2 ^ (r.length - 10))]

end

/-! ## The run's state across equal memory and `free` -/

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat} {m m' : MachineData}

/-- `Mid` reads only memory. -/
theorem Mid.congr (h : Mid rt S σ X lines r m0 σc linesc m) (hd : m'.dmem = m.dmem) :
    Mid rt S σ X lines r m0 σc linesc m' :=
  ⟨h.frame.congr hd, h.live, h.newLines, hd ▸ h.disp, fun hT ↦ by rw [hd]; exact h.since hT,
    hd ▸ h.saves, fun q hq hn ↦ by rw [hd]; exact h.hole q hq hn⟩

/-- A block of `m0`'s live ones of at least one byte is none of the run's blocks. -/
theorem Block.ne_live {a : BitVec 64} {n : Nat} (hb : Block σ m0 X σc linesc a n)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {b : BitVec 64 × Nat} (hl : b ∈ σ.live) (hpos : 0 < b.2) :
    b ≠ (a, n) := by
  rintro rfl
  obtain ⟨hown, -, hmap⟩ := hpre.rt.2.2.1
  have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero _
  rcases hb.born 0 hb.pos with h | h
  · exact hown _ hl 0 hpos (by rw [h0] at h ⊢; exact h)
  · exact KeccakGkr.not_isNone_of_isSome (by have := (hmap _ hl).1 0 hpos; exact this) h

/-- A scratch's line is none of the run's blocks. -/
theorem Block.ne_line {a : BitVec 64} {n : Nat} (hb : Block σ m0 X σc linesc a n) {i : Nat}
    (hi : i < X.T) : lineBlock (linesc i) ≠ (a, n) := fun he ↦
  hb.offLines i hi 0 hb.pos (by rw [he]; unfold InRange; simp [hb.pos])

end

/-! ## `free` -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

/-- **`free` of a block the run allocated**, from the frame's base: `Mid` after, the block no longer
live. -/
theorem free_step (hfree : FreeSpec rt Sc) (hpre : FillTabPre rt S Sc σ X lines r m0)
    {σc : RtState} {linesc : Nat → BitVec 64 × Nat} {a : BitVec 64} {n : Nat}
    {st : MachineState} (hmid : Mid rt S σ X lines r m0 σc linesc st.data)
    (hb : Block σ m0 X σc linesc a n) (hpc : st.pc = Kraken.label! "free")
    (hrsp : rspOf st.data = fb m0) (hrdi : reg st.data .rdi = a) (hdf : st.data.df = false)
    {R : MachineState → Prop}
    (cont : ∀ st' σc', st'.pc = retOf st.data → rspOf st'.data = fb m0 + 8#64 →
      st'.data.df = false → σc'.live = σc.live.erase (a, n) →
      Mid rt S σ X lines r m0 σc' linesc st'.data →
      (∀ q, InRange (fb m0 + 8#64) 232 q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ q, ¬ InRange a n q → (st.data.dmem.get? q).isSome → ¬ σc.own q →
        ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hS, hSc, -, -, -, -⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hT : Sc + levelBytes ≤ S := by unfold levelBytes; omega
  have hla := hmid.frame.2.2.1
  have hoff : ∀ i < n, ¬ scratchRet st.data Sc (reg st.data .rdi + BitVec.ofNat 64 i) := by
    rw [hrdi]
    exact fun i hi hs ↦ hpre.born_not_stack (hb.born i hi) (hpre.callee_scratchRet hrsp hT hs)
  refine Eventually.bind (Spec.apply (hfree σc n) hpc
    ⟨freePre_live (hmid.rtPre hpre hrsp hT) (by show (reg st.data .rdi, n) ∈ _; rw [hrdi]; exact hb.live) hoff, hdf⟩)
    fun st' ⟨hpc', hrsp', ⟨σ', hp⟩, hdf'⟩ ↦ ?_
  have hhk := hp.2
  rcases hp.1 with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · exact absurd (h0.symm.trans hrdi) (fun he ↦ by
      have := (hla.2.2 _ hb.live).2.2.1; exact this he.symm)
  rw [hrdi] at hpost hlive
  have hG : ∀ q, InRange a n q → Born σ m0 q ∧ ¬ X.Shared linesc st.data.dmem q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact ⟨hb.born i hi, hmid.born_not_shared hpre (hb.born i hi)
      fun ⟨j, hj, hin⟩ ↦ hb.offLines j hj i hi hin⟩
  have hmid' := hmid.call hpre hrsp hpost hhk hG
    (fun b hbl hpos hne ↦ by
      rw [hlive]
      exact List.mem_erase_of_ne (hb.ne_live hpre hbl hpos) |>.mpr (hmid.live b hbl hpos hne))
    (fun i hi hpos ↦ by
      rw [hlive]
      exact List.mem_erase_of_ne (hb.ne_line hi) |>.mpr ((hmid.disp.tls i hi).2.1 hpos))
    (fun b hbl ↦ .inl (List.mem_of_mem_erase (hlive ▸ hbl)))
  refine cont st' σ' hpc' (by rw [hrsp', hrsp]) hdf' hlive hmid'
    (fun q hq ↦ hmid.frame_keep hpre hrsp hT hpost (fun q hg ↦ (hG q hg).1) hq) fun q hq hm ho hs ↦ ?_
  refine KeccakGkr.Frame.get_eq (KeccakGkr.Frame.of_postRel hpost fun _ h ↦ h) ho (fun hsc ↦ hs ?_) hq hm
  exact hpre.callee_scratchRet hrsp hT (by unfold scratch at hsc; unfold scratchRet InRange at *; omega)

end

/-! ## The tail -/

public section

theorem dmem_ext {d d' : DataMem} (h : ∀ q, d'.get? q = d.get? q) : d' = d :=
  Std.ExtHashMap.ext_getElem? fun a ↦ by
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact h a

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

/-- **The tail**: from `AtFree`, `IN_TASK` cleared, both tables freed, the pops and `ret`:
`FillTabPost`. -/
theorem tail_spec (hp : Placed code k) (hfree : FreeSpec rt Sc)
    (hpre : FillTabPre rt S Sc σ X lines r m0) {σc : RtState} {linesc : Nat → BitVec 64 × Nat}
    {lo hi : BitVec 64} {dz : DataMem} {st : MachineState}
    (h : AtFree k rt S σ X lines r m0 σc linesc lo hi dz st) :
    Eventually (step1 Host.exe) (Goal rt S σ X lines r m0) st := by
  obtain ⟨hS, hSc, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hFnw : NoWrap (fb m0) 248 := by unfold NoWrap; rw [hfb]; omega
  have hn60 := hpre.len_lt
  have hmidz := h.mid
  have hdisp := hmidz.disp
  have hit0 : WordAt dz X.it 1 0 := hdisp.pub.inTask
  have hitS : X.Shared linesc dz X.it := .inr (.inl (.inr (.inl (inRange_self _))))
  -- The stack is not `IN_TASK`.
  have hstk_it : ∀ q, scratchRet m0 S q → q ≠ X.it := fun q hq he ↦
    (hmidz.stack hpre hq).2.2.1 (he ▸ hitS)
  have hfr_it : ∀ q, InRange (fb m0) 248 q → q ≠ X.it := fun q hq ↦ hstk_it q (hpre.fb_scratch hq)
  -- `dz`'s words at the frame are the machine's.
  have hwz : ∀ {o v : Nat}, o + 8 ≤ 248 → WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun i hi ↦ by
    rw [FillDbl.addr_ofNat_add]
    exact h.agree _ (hfr_it _ (EqTabSer.inRange_add hFnw (by omega)))
  -- An output byte: off the stack, the runtime and the dispatch's bytes at the entry.
  have hout : ∀ i < 24 * 2 ^ r.length, (m0.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 i)).isSome ∧
      ¬ σ.own (reg m0 .rdx + BitVec.ofNat 64 i) ∧
      ¬ X.Shared lines m0.dmem (reg m0 .rdx + BitVec.ofNat 64 i) ∧
      ¬ scratchRet m0 S (reg m0 .rdx + BitVec.ofNat 64 i) := fun i hi ↦
    ⟨(hpre.out.off hi).1, (hpre.out.off hi).2.1, (hpre.out.off hi).2.2, (hpre.out.byte hpre hi).2⟩
  have hnotBlock : ∀ {a : BitVec 64} {n : Nat}, Block σ m0 X σc linesc a n → ∀ i < 24 * 2 ^ r.length,
      ¬ InRange a n (reg m0 .rdx + BitVec.ofNat 64 i) := fun hb i hi hin ↦ by
    obtain ⟨j, hj, he⟩ := eq_add_of_inRange hin
    rcases hb.born j hj with h' | h'
    · exact (hout i hi).2.1 (he ▸ h')
    · exact KeccakGkr.not_isNone_of_isSome (hout i hi).1 (he ▸ h')
  have hT : Sc + levelBytes ≤ S := by unfold levelBytes; omega
  -- `IN_TASK` cleared and `free(high)`'s call.
  obtain ⟨hgw, hgnw, -⟩ := (hmidz.frame.2.2.2.2.2.1).1 "free" (by simp [runtimeSyms])
  have hgit : ∀ i < 8, gotAddr "free" + BitVec.ofNat 64 i ≠ X.it := fun i hi he ↦
    hdisp.pub.itGot "free" (by simp [runtimeSyms]) i hi (by rw [he]; exact inRange_self _)
  have hgw' : WordAt st.data.dmem (gotAddr "free") 8 (Kraken.label! "free").toBitVec.toNat :=
    hgw.of_agree fun i hi ↦ h.agree _ (hgit i hi)
  have hgstk : ∀ i < 8, ¬ scratchRet m0 S (gotAddr "free" + BitVec.ofNat 64 i) :=
    hpre.rt.2.2.2.2.2 "free" (by simp [runtimeSyms])
  have A01 : Apart (fb m0) 248 X.it 1 := EqTabSer.apart_of_out (by decide) (by decide) hFnw
    fun j hj hin ↦ hfr_it _ hin (by
      obtain rfl : j = 0 := (by omega)
      exact BitVec.add_zero _)
  have A02 : Apart (fb m0) 248 (gotAddr "free") 8 := EqTabSer.apart_of_out (by decide) (by decide) hFnw
    fun j hj hin ↦ hgstk j hj (hpre.fb_scratch hin)
  have A12 : Apart X.it 1 (gotAddr "free") 8 := EqTabSer.apart_of_out (by decide) (by decide)
    (X.it.isLt : NoWrap X.it 1) fun j hj hin ↦ hgit j hj (eq_of_inRange_one hin)
  set env : Env := { Env.ofMachine st.data [(fb m0, 248), (X.it, 1), (gotAddr "free", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 284)).toBitVec with roRegions := [2] } with henv
  have hfmap : Mapped st.data.dmem (fb m0) 248 := fun i hi ↦ by
    rw [h.agree _ (hfr_it _ (EqTabSer.inRange_add hFnw hi))]; exact hmidz.fb_mapped hpre i hi
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hfmap, hFnw⟩, ⟨fun i hi ↦ by
      obtain rfl : i = 0 := (by omega)
      show (st.data.dmem.get? (X.it + BitVec.ofNat 64 0)).isSome = true
      rw [BitVec.add_zero]; exact h.itMapped, (X.it.isLt : NoWrap X.it 1)⟩,
      ⟨hgw'.1, hgnw⟩, trivial⟩ fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq3 := (List.getElem?_eq_some_iff.mp h1).1
    have hq3' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at hq3 hq3'
    simp only [env, List.mem_singleton] at hq
    interval_cases q <;> interval_cases q' <;>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at h1 h2 hne hq <;>
      obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2 <;>
      first | exact (hne rfl).elim | exact (hq trivial).elim | exact A01 | exact A02 |
        exact Trace.apart_symm A01 | exact A12
  have hm0 : Match env freeS st.data := by
    have h0 := match_ofMachine_ro (m := st.data) (regions := [(fb m0, 248), (X.it, 1), (gotAddr "free", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 284)).toBitVec) (ro := [2])
      (sregions := [248, 1, 8]) (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := [])
      (bounds := []) (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨by show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8; exact h.rsp,
        by show reg st.data .rbx = X.it + BitVec.ofInt 64 0; rw [h.rbx]; exact (BitVec.add_zero _).symm,
        trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free") fun i hi ↦ ?_
    rw [show env.mem0 = st.data.dmem from rfl, show env.base 2 = gotAddr "free" from rfl,
      Nat.zero_add, hgw'.byte hi]
    rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
  obtain ⟨hdi1, hsp1, hmem1⟩ := freeFacts
  refine walk_then hp wFree hwf (by simp [AllOf, Stop.RetOk, env]) h.pc hm0
    ⟨fun st1 h1 ↦ ?_, fun st1 h1 ↦ ?_, trivial⟩
  · -- `high`'s capacity is not `0`.
    obtain ⟨-, hc, -⟩ := h1
    obtain ⟨hc1, -⟩ := hc
    change CmpOp.apply .eq .W64 (env.load 0 80 8) (BitVec.ofNat 64 0) = true at hc1
    rw [Trace.eval_load (hwz (by decide) h.highCap), eq0_apply (by
      have : 2 ^ (r.length - 10) < 2 ^ 60 := Nat.pow_lt_pow_right (by decide) (by omega)
      omega)] at hc1
    exact absurd (of_decide_eq_true hc1) (Nat.two_pow_pos _).ne'
  obtain ⟨hm1, -, hpc1, hret1⟩ := h1
  have hk1 := hm1.kept_ro hwf
  have hitbyte : st1.data.dmem.get? X.it = some 0 := by
    have := hm1.mem 1 X.it 1 rfl 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this, memByte, hmem1]
    simp [findWrite, Sym.byteOf, Sym.eval]
  have hdzit : dz.get? X.it = some 0 := by
    have := hit0.byte (i := 0) (by decide)
    rwa [BitVec.add_zero] at this
  have hsz8 : SameOutside dz st1.data.dmem (InRange (fb m0) 8) := fun q hq ↦ by
    by_cases hqi : q = X.it
    · subst hqi; rw [hitbyte, hdzit]
    · rw [hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1', h2'⟩ ↦ by
          rw [hmem1] at hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
              Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            exact hq ((Runtime.inRange_iff (by omega)).mpr ⟨by omega, by simp at h2'; omega⟩)
          · simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            have := X.it.isLt
            simp at h1' h2'
            exact hqi (BitVec.eq_of_toNat_eq (by omega))]
      exact h.agree q hqi
  have hsz1 : SameOutside dz st1.data.dmem (InRange (fb m0) 192) := fun q hq ↦
    hsz8 q fun hin ↦ hq (by unfold InRange at hin ⊢; omega)
  have hkz1 : Kept dz st1.data.dmem := fun q hq ↦ by
    by_cases hqi : q = X.it
    · subst hqi; rw [hitbyte]; rfl
    · exact hk1 q (show (st.data.dmem.get? q).isSome = true by rw [h.agree q hqi]; exact hq)
  have hmid1 := hmidz.frame_writes hpre hkz1 hsz1
  have hrsp1 : rspOf st1.data = fb m0 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs _ _ hsp1]
    exact Trace.add_ofInt_zero _
  have hrdi1 : reg st1.data .rdi = hi := by
    show st1.data.regs.get64 .rdi = hi
    rw [hm1.regs _ _ hdi1]
    show env.load 0 88 8 = hi
    rw [Trace.eval_load (hwz (by decide) h.highPtr), Trace.ofNat_toNat']
  refine free_step hfree hpre hmid1 h.high hpc1 hrsp1 hrdi1 (hm1.df.trans h.df)
    fun st2 σ1 hpc2 hrsp2 hdf2 hlive1 hmid2 hframe2 hkeep2 ↦ ?_
  -- `free(low)`'s call.
  have hrsp2' : rspOf st2.data = fb m0 + 8#64 := hrsp2
  obtain ⟨hgw2, hgnw2, -⟩ := (hmid2.frame.2.2.2.2.2.1).1 "free" (by simp [runtimeSyms])
  have hw2 : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 240 → WordAt dz (fb m0 + BitVec.ofNat 64 o) 8 v →
      WordAt st2.data.dmem (fb m0 + BitVec.ofNat 64 o) 8 v := fun {o v} h1 h2 hw ↦
    hw.of_agree fun i hi ↦ by
      rw [hframe2 _ (by
          rw [FillDbl.addr_ofNat_add, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
            show o + i = 8 + (o - 8 + i) by omega, ← FillDbl.addr_ofNat_add]
          exact Runtime.inRange_add (by decide) (by omega)),
        ← hsz8 _ fun hin ↦ by
          rw [FillDbl.addr_ofNat_add, Runtime.inRange_iff (by rw [hfb]; omega),
            toNat_add (by rw [hfb]; omega)] at hin
          omega]
  obtain ⟨hdi3, hsp3, hmem3⟩ := free2Facts
  refine got_then "free" hp wFree2 (by rw [hpc2, hret1]) hrsp2' (hmid2.fb_mapped hpre) hFnw hgw2 hgnw2
    A02 (fun _ ↦ 0) (Host.addrOf (k + 289)).toBitVec (by simp [AllOf, Stop.RetOk])
    ⟨fun st3 h3 _ _ ↦ ?_, fun st3 h3 hk3 hu3 ↦ ?_, trivial⟩
  · obtain ⟨-, hc, -⟩ := h3
    obtain ⟨hc1, -⟩ := hc
    change CmpOp.apply .eq .W64 (Env.load _ 0 48 8) (BitVec.ofNat 64 0) = true at hc1
    rw [Trace.eval_load (hw2 (by decide) (by decide) h.lowCap), eq0_apply (by decide)] at hc1
    exact absurd (of_decide_eq_true hc1) (by decide)
  obtain ⟨hm3, -, hpc3, hret3⟩ := h3
  have hs23 : SameOutside st2.data.dmem st3.data.dmem (InRange (fb m0) 8) := fun q hq ↦
    hu3 q (not_written_below (N := 8) rfl (by rw [hmem3]; decide) (by decide) (by rw [hfb]; omega) hq)
  have hmid3 := hmid2.frame_writes hpre hk3 fun q hq ↦ hs23 q fun hin ↦ hq (by unfold InRange at hin ⊢; omega)
  have hrsp3 : rspOf st3.data = fb m0 := by
    show st3.data.regs.get64 .rsp = _
    rw [hm3.regs _ _ hsp3]
    exact Trace.add_ofInt_zero _
  have hrdi3 : reg st3.data .rdi = lo := by
    show st3.data.regs.get64 .rdi = lo
    rw [hm3.regs _ _ hdi3]
    show Env.load _ 0 56 8 = lo
    rw [Trace.eval_load (hw2 (by decide) (by decide) h.lowPtr), Trace.ofNat_toNat']
  have hne : (lo, 24 * 1024) ≠ (hi, 24 * 2 ^ (r.length - 10)) := fun he ↦
    h.distinct (Prod.mk.inj he).1
  have hlow1 : Block σ m0 X σ1 linesc lo (24 * 1024) :=
    ⟨h.low.pos, by rw [hlive1]; exact (List.mem_erase_of_ne hne).mpr h.low.live, h.low.born,
      h.low.offLines⟩
  refine free_step hfree hpre hmid3 hlow1 hpc3 hrsp3 hrdi3 (hm3.df.trans hdf2)
    fun st4 σ2 hpc4 hrsp4 hdf4 hlive2 hmid4 hframe4 hkeep4 ↦ ?_
  -- The pops and `ret`.
  obtain ⟨hbx5, h125, h135, h145, h155, hbp5, hsp5, hmem5⟩ := exitFacts
  refine fr_then hp wExit (by rw [hpc4, hret3]) hrsp4 (hmid4.fb_mapped hpre) hFnw (fun _ ↦ 0) 0
    (by simp [AllOf, Stop.RetOk]) ⟨fun st5 h5 hk5 hu5 ↦ ?_, trivial⟩
  obtain ⟨hm5, -, hpc5⟩ := h5
  have hd5 : st5.data.dmem = st4.data.dmem :=
    dmem_ext fun q ↦ hu5 q fun ⟨w, hw, _⟩ ↦ by rw [hmem5] at hw; cases hw
  have hmid5 := hmid4.congr hd5
  have hstk : StackOk m0 240 := StackOk.mono hpre.rt.1 (by omega)
  have hpush : ∀ j < 6, ∀ {o : Nat}, o = 192 + 8 * j →
      Env.load (Env.ofMachine st4.data [(fb m0, 248)] (fun _ ↦ 0) 0) 0 o 8 = reg m0 (pushedAt j) :=
    fun j hj o ho ↦ by
      subst ho
      rw [Trace.eval_load (hmid4.saves.push j hj), Trace.ofNat_toNat']
  -- Both tables freed: no block newly live but the scratches' lines.
  have hnew : NewLiveIn σ σ2 X.T lines linesc [] := by
    have hsub : ∀ {σa σb : RtState} {b0 : BitVec 64 × Nat}, σb.live = σa.live.erase b0 →
        NewLiveIn σa σb X.T linesc linesc [] := fun he ↦
      .of_sub fun b hb ↦ by rw [he] at hb; exact .inl (List.mem_of_mem_erase hb)
    have hlo : (lo, 24 * 1024) ∉ σ2.live := by
      rw [hlive2]; exact not_mem_erase hmid3.frame.2.2.1.2.1 h.low.pos
    have hhi : (hi, 24 * 2 ^ (r.length - 10)) ∉ σ2.live := fun hm ↦ by
      rw [hlive2] at hm
      have hm1 := List.mem_of_mem_erase hm
      rw [hlive1] at hm1
      exact not_mem_erase hmidz.frame.2.2.1.2.1 h.high.pos hm1
    refine ((h.fresh.trans (hsub hlive1)).trans (hsub hlive2)).weaken fun b hb hb2 ↦ ?_
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact absurd hb2 hlo
    · exact absurd hb2 hhi
  refine .done _ (.inl ⟨?_, ?_, hmid5.post (fun q hq ↦ ?_) (hm5.df.trans hdf4) hnew ?_⟩)
  · rw [hpc5]
    exact load_ret (m := st4.data) (rest := []) hstk fun j hj ↦ hmid4.saves.ret j hj
  · show st5.data.regs.get64 .rsp = _
    rw [hm5.regs _ _ hsp5]
    show fb m0 + BitVec.ofInt 64 248 = rspOf m0 + 8#64
    unfold fb stackBelow levelBytes
    rw [show BitVec.ofInt 64 248 = BitVec.ofNat 64 240 + 8#64 from rfl, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  · cases q <;> simp only [calleeSaved, Bool.false_eq_true] at hq
    · exact (hm5.regs _ _ hbx5).trans (hpush 0 (by decide) rfl)
    · exact (hm5.regs _ _ hbp5).trans (hpush 5 (by decide) rfl)
    · exact (hm5.regs _ _ h125).trans (hpush 1 (by decide) rfl)
    · exact (hm5.regs _ _ h135).trans (hpush 2 (by decide) rfl)
    · exact (hm5.regs _ _ h145).trans (hpush 3 (by decide) rfl)
    · exact (hm5.regs _ _ h155).trans (hpush 4 (by decide) rfl)
  · -- The output, as in `dz`.
    intro x hx
    refine eAt_of_agree (h.val x hx) fun t ht ↦ ?_
    rw [FillDbl.addr_ofNat_add]
    have hi' : 24 * x + t < 24 * 2 ^ r.length := by omega
    obtain ⟨hmq, hoq, hsq, hstq⟩ := hout _ hi'
    have hinFb : ∀ {n : Nat}, ¬ InRange (fb m0) n (reg m0 .rdx + BitVec.ofNat 64 (24 * x + t)) ∨ n > 248 :=
      fun {n} ↦ by
        by_cases hn : n ≤ 248
        · exact .inl fun hin ↦ hstq (hpre.fb_scratch (by unfold InRange at hin ⊢; omega))
        · exact .inr (by omega)
    have hn8 : ¬ InRange (fb m0) 8 (reg m0 .rdx + BitVec.ofNat 64 (24 * x + t)) :=
      (hinFb (n := 8)).resolve_right (by omega)
    have hm1q : (st1.data.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 (24 * x + t))).isSome :=
      hmid1.kept_at hmq hoq hsq
    have hm3q : (st3.data.dmem.get? (reg m0 .rdx + BitVec.ofNat 64 (24 * x + t))).isSome :=
      hmid3.kept_at hmq hoq hsq
    rw [hd5, hkeep4 _ (hnotBlock h.low _ hi') hm3q (hmid3.not_own hmq hoq hsq) hstq, hs23 _ hn8,
      hkeep2 _ (hnotBlock h.high _ hi') hm1q (hmid1.not_own hmq hoq hsq) hstq, hsz8 _ hn8]

end

end ProverX64V3Clmul.Mle.FillTab
