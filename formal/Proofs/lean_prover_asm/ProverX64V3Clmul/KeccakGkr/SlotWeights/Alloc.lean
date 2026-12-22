module

public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Div

/-!
# `slot_weights`' allocation

`call_malloc`: from a cut over the base regions (`eC` for `depth > 24`, `d1C` past the division),
the call of `malloc(24 · 64 · 2^slot_log)` through its GOT slot, `malloc`'s contract, then the cut
`mC` after it with `PM`: `eq`'s table and entries kept, `slot_log` in ghost `24`, the result in
ghost `25`, the null pointer or a block the run now holds.

- `base_regions`, `base_mapped0`: the base regions, data memory at the entry.
- `Run.call`: the run across a runtime call that gives back nothing of the run's.
- `block_keep`: a block of the run keeps its bytes across a runtime call.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Model.KeccakGkr (Shape)
open LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)

set_option Elab.async false

@[expose] public section

/-- The output's length, `64 · 2^slot_log`. -/
abbrev lenOf (sh : Shape) : Nat := 64 * 2 ^ sh.slotLog

/-- **After `malloc`**: `eq`'s `Vec` and entries, `slot_log` (ghost `24`), and the result (ghost
`25`): the null pointer, or a block of `24 · len` bytes the run holds. -/
structure PM [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (D : BitVec 64 → Prop)
    (m0 : MachineData) (sh : Shape) (c : KeccakClaim) (g : Nat → BitVec 64) (d : MachineData) :
    Prop where
  labs : Labs g
  df : d.df = false
  cap : g 21 = BitVec.ofNat 64 (nOf sh c)
  len : g 23 = BitVec.ofNat 64 (nOf sh c)
  ne : g 22 ≠ 0
  eqv : ∀ x < nOf sh c, EAt d.dmem (g 22 + BitVec.ofNat 64 (24 * x))
    (ProverAsm.Mle.eqWeight (rOf sh c) x)
  slot : g 24 = BitVec.ofNat 64 sh.slotLog
  slotLe : sh.slotLog ≤ 10
  res : (g 25 = 0 ∧ Run rt S σ D m0 [(g 22, 24 * nOf sh c)] d) ∨
    (g 25 ≠ 0 ∧ Run rt S σ D m0 [(g 22, 24 * nOf sh c), (g 25, 24 * lenOf sh)] d)

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σc σ2 : RtState} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 d1 d2 : MachineData}

/-- **The run across a runtime call** from `d1` (RSP `128` below the entry's) that gives back
nothing of the run's: its scratch stack is below the frame. -/
theorem Run.call (hpre : SwPre rt S σ D sh c pp wp first count m0)
    (hf : Frame rt σ σc (W S D m0) D m0 d1) (hr : rspOf d1 = rspOf m0 - BitVec.ofNat 64 frameBytes)
    {G : BitVec 64 → Prop} (hpost : RtPost rt S σc σ2 G d1 d2)
    (hG : ∀ p, G p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ D p) :
    Frame rt σ σ2 (W S D m0) D m0 d2 :=
  Frame.drop_gift ((hf.trans (Frame.of_post hpost)).mono (fun _ hp ↦ hp.elim id fun h ↦
    .inl (scratch_below hpre.rt.1.1 hr h).1) fun _ h ↦ h) hG

/-- **A block of the run keeps its bytes** across a runtime call from `d1` that gives back none of
them. -/
theorem block_keep (hpre : SwPre rt S σ D sh c pp wp first count m0)
    (hf : Frame rt σ σc (W S D m0) D m0 d1) (hr : rspOf d1 = rspOf m0 - BitVec.ofNat 64 frameBytes)
    {G : BitVec 64 → Prop} (hpost : RtPost rt S σc σ2 G d1 d2) {b : BitVec 64 × Nat}
    (hb : b ∈ σc.live) (hborn : ∀ p, InRange b.1 b.2 p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ D p)
    (hG : ∀ p, InRange b.1 b.2 p → ¬ G p) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    d2.dmem.get? p = d1.dmem.get? p := by
  refine hpost.2.2.2.1 p fun h ↦ ?_
  obtain ⟨hno, -⟩ := Frame.live_off hf hb hp
  rcases h with h | h | h | h
  · exact hno h
  · have hs := (scratch_below hpre.rt.1.1 hr h).1
    have hsr : scratchRet m0 (S + frameBytes) p := by
      unfold scratch at hs
      unfold scratchRet InRange at *
      omega
    rcases hborn p hp with h' | h' | h'
    · exact hpre.rt.2.2.2.1 p hsr h'
    · have hm := hpre.rt.1.2.2
      unfold scratchRet InRange at hsr
      have := hm _ hsr
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
      exact not_isNone_of_isSome this h'
    · exact hpre.dNotStack p h' hsr
  · exact hG p hp h
  · have hm := (hf.2.2.1.2.2 b hb).1
    rw [inRange_eq hp] at h
    exact not_isNone_of_isSome (hm _ hp) h

/-- **The base regions** of a cut over `baseRs`, from the fixed ghosts and the labels. -/
theorem base_regions {A : Cut} (hArs : A.rs = baseRs) {g : Nat → BitVec 64}
    (hfix : Fixed m0 frameBytes g) (hl : Labs g) :
    A.regions g = [(rspOf m0 - BitVec.ofNat 64 frameBytes, 136), (reg m0 .rdi, 24),
      (reg m0 .rcx, 48), (gotAddr "malloc", 8), (gotAddr "free", 8), (addrOf tableLabel, 16)] := by
  simp only [Cut.regions, hArs, baseRs, List.map_cons, List.map_nil]
  rw [hfix.base_eq, show (5 : Nat) = Reg64.rdi.idx from rfl, hfix.regs .rdi,
    show (2 : Nat) = Reg64.rcx.idx from rfl, hfix.regs .rcx, hl.malloc, hl.free, hl.table]

/-- **The base regions are data memory at the entry.** -/
theorem base_mapped0 (hpre : SwPre rt S σ D sh c pp wp first count m0) {A : Cut}
    (hArs : A.rs = baseRs) {g : Nat → BitVec 64} (hfix : Fixed m0 frameBytes g) (hl : Labs g)
    {r : Nat} {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) {i : Nat}
    (hi : i < n) : (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  rw [base_regions hArs hfix hl] at hb
  have hr : r < 6 := by
    by_contra hc
    rw [List.getElem?_eq_none (by simp; omega)] at hb
    cases hb
  have hT := hpre.rt.1.1
  have hgs := hpre.rt.2.2.2.2.1
  interval_cases r <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb
  · have := (StackOk.mono hpre.rt.1 (show frameBytes ≤ S + frameBytes by omega)).2.2 i hi
    exact this
  · exact hpre.out.1 i hi
  · exact hpre.claimA.1 i hi
  · exact (hgs.1 "malloc" (by simp [runtimeSyms])).1.1 i hi
  · exact (hgs.1 "free" (by simp [runtimeSyms])).1.1 i hi
  · exact hpre.tableA.1 i hi

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 : MachineData}

/-- **`malloc`'s call**: from a cut over the base regions with `EqF`, a walk's call leaf of
`malloc(24 · len)` (back at `43`) under `σs`, which gives `slot_log` and keeps the other ghosts;
`malloc`'s contract, then `mC` with `PM`. -/
theorem call_malloc (hpre : SwPre rt S σ D sh c pp wp first count m0) (hmal : MallocSpec rt S)
    {A : Cut2} (hArs : A.rs = baseRs) (hAb : A.born = [])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) NoH A P g st) (hE : EqF rt S σ D m0 sh c g st.data)
    {S1 : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S1 st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" 43)) {σs : List (Nat × Sym)}
    (hok : callOk2 σs [(.rax, 25)] [] A mC 6 S1 lim0 [] [] = true)
    (hcov : (A.dirty ++ lim0 ++ []).all (covered σs (exOf [(.rax, 25)] []) A mC) = true)
    (hw : writesWithin S1 lim0 = true) (hrsp : S1.reg .rsp = some (.ptr 0 0))
    (hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (24 * lenOf sh))
    (hσ : ∀ q ∈ σs, q.1 = 24) (h24 : (sv σs 24).eval (A.envAt k g st.data) = BitVec.ofNat 64 sh.slotLog)
    (hL : sh.slotLog ≤ 10) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ ∃ g', At2 k m0 frameBytes (Out S σ D m0) NoH mC (PM rt S σ D m0 sh c) g' st2)
      st1 := by
  have hT := hpre.rt.1.1
  have hT' : frameBytes ≤ (rspOf m0).toNat := by omega
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 frameBytes := hA.fixed.base_eq
  have hr0 : A.rs[0]? = some (17, 136) := by rw [hArs]; rfl
  have hso : SameOutside st.data.dmem st1.data.dmem (Fr m0) :=
    (hm.sameOutside_within hA.wf hw).mono fun a h ↦
      inLim_fr (cu := A.toCut) hr0 hA.fixed hT' (by simp [lim0]) h
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrun1 := Run.step hpre hE.run hk hso fun p hp ↦ .inl hp
  have hv1 := eqv_step hpre hE.run List.mem_cons_self hE.eqv hso
  obtain ⟨σc, hf, hbl⟩ := hrun1
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 frameBytes := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp, ← h17]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp [Env.base, Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hArs, baseRs]
  have hdf1 : st1.data.df = false := hm.df.trans hE.df
  have hk01 : Kept m0.dmem st1.data.dmem := hf.1
  have hvars : (A.envAt k g st.data).vars = g := rfl
  have hstk := hpre.rt.1
  have hPc : RtPre rt S σc st1.data ∧ st1.data.df = false :=
    ⟨RtPre.at_frame (j := frameBytes) hpre.rt hf hpre.dNotStack hrsp1, hdf1⟩
  refine Eventually.mono (At2.call hA hm hpc (hmal σc) hPc rfl hok
    (Rc := fun a ↦ σc.own a ∨ scratch st1.data S a ∨ (st1.data.dmem.get? a).isNone)
    fun st2 ⟨⟨σ2, hal⟩, hdf2⟩ ↦ ?_) fun _ h ↦ ⟨_, h⟩
  have hpost := hal.1
  have hkeep : ∀ j, j ≠ 24 → j ≠ 25 →
      gC σs [(.rax, 25)] [] (A.envAt k g st.data) st2.data j = g j := fun j h1 h2 ↦ by
    have hl : σs.lookup j = none := ProverX64V3Clmul.Field.Powers.lookup_none fun q hq he ↦
      h1 (he ▸ hσ q hq)
    simp [gC, Ne.symm h2, sv, hl, Sym.eval, hvars]
  have hg24 : gC σs [(.rax, 25)] [] (A.envAt k g st.data) st2.data 24 = BitVec.ofNat 64 sh.slotLog := by
    simp only [gC, List.find?_cons, List.find?_nil]
    exact h24
  have hg25 : gC σs [(.rax, 25)] [] (A.envAt k g st.data) st2.data 25 = reg st2.data .rax := by
    simp [gC]
  have hn : (reg st1.data .rdi).toNat = 24 * lenOf sh := by
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hrdi, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have : 2 ^ sh.slotLog ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hL
    unfold lenOf
    rw [show (2 : Nat) ^ 64 = 18446744073709551616 from rfl]
    rw [show (2 : Nat) ^ 10 = 1024 from rfl] at this
    omega
  rw [hn] at hal
  have hfeq : Frame rt σ σ2 (W S D m0) D m0 st2.data := Run.call hpre hf hrsp1 hpost (fun _ h ↦ h.elim)
  have heqb := (hbl _ List.mem_cons_self)
  have hv2 : ∀ x < nOf sh c, EAt st2.data.dmem (g 22 + BitVec.ofNat 64 (24 * x))
      (ProverAsm.Mle.eqWeight (rOf sh c) x) := fun x hx ↦
    EAt.of_agree (hv1 x hx) fun t ht ↦ by
      have hnw := Run.noWrap hE.run List.mem_cons_self
      unfold NoWrap at hnw
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact block_keep hpre hf hrsp1 hpost heqb.1 heqb.2 (fun _ _ h ↦ h)
        (inRange_add (by omega) (by simp at hnw; omega))
  have hlive2 : ∀ b ∈ σc.live, b ∈ σ2.live := fun b hb ↦ by
    rcases hal.2 with ⟨-, hl⟩ | ⟨-, -, -, hl⟩ <;> rw [hl]
    · exact hb
    · exact List.mem_cons_of_mem _ hb
  refine ⟨⟨fun a ha ↦ hpost.2.2.2.1 a fun h ↦ ha ?_, fun a h ↦ ?_, fun r b n hb i hi h ↦ ?_,
      hpost.1.2, hpost.1.1⟩, (fun q hq ↦ by cases hq), fresh2_none (Nat.le_of_eq rfl),
    (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcov (h.elim id False.elim)), ?_⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact h.elim
    · exact .inr (.inl (.inr (.inr h)))
  · rcases h with h | h | h
    · rcases hf.2.2.2.2.1 a h with h' | h' | h'
      · exact .inl (.inl h')
      · exact .inr h'
      · exact .inl (.inr (.inr h'))
    · exact .inl (.inr (.inl (scratch_below hT hrsp1 h).2))
    · exact .inr (isNone_of_kept hk01 h)
  · have hout := hA.outer r b n hb (by simp [hAb]) i hi
    rcases h with h | h | h
    · rcases hf.2.2.2.2.1 _ h with h' | h' | h'
      · exact hout (.inl h')
      · exact not_isNone_of_isSome (base_mapped0 hpre hArs hA.fixed hE.labs hb hi) h'
      · exact hout (.inr (.inr h'))
    · exact hout (.inr (.inl (scratch_below hT hrsp1 h).2))
    · exact not_isNone_of_isSome (hk _ (hA.wf.mapped r b n hb i hi)) h
  · -- `PM` after the call.
    refine ⟨⟨?_, ?_, ?_⟩, hdf2, by rw [hkeep 21 (by decide) (by decide)]; exact hE.cap,
      by rw [hkeep 23 (by decide) (by decide)]; exact hE.len,
      by rw [hkeep 22 (by decide) (by decide)]; exact hE.ne,
      by rw [hkeep 22 (by decide) (by decide)]; exact hv2, hg24, hL, ?_⟩
    · rw [hkeep 18 (by decide) (by decide)]; exact hE.labs.malloc
    · rw [hkeep 19 (by decide) (by decide)]; exact hE.labs.free
    · rw [hkeep 20 (by decide) (by decide)]; exact hE.labs.table
    rw [hg25, hkeep 22 (by decide) (by decide)]
    rcases hal.2 with ⟨h0, hl⟩ | ⟨hne, hh, -, hl⟩
    · refine .inl ⟨h0, σ2, hfeq, fun b hb ↦ ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨hlive2 _ heqb.1, heqb.2⟩
    · refine .inr ⟨hne, σ2, hfeq, fun b hb ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ⟨hlive2 _ heqb.1, heqb.2⟩
      · refine ⟨by rw [hl]; exact List.mem_cons_self, fun p hp ↦ ?_⟩
        rw [inRange_eq hp]
        rcases (hh.2.2 _ hp).1 with h | h | h
        · exact hf.2.2.2.2.1 _ h |>.imp id (Or.imp id id)
        · exact .inr (.inl (isNone_of_kept hk01 h))
        · exact h.elim

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
