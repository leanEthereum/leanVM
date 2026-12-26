module

public import ProverX64V3Clmul.KeccakGkr.SlotWeights.Div

/-!
# `slot_weights`' allocation

`call_malloc`: from a cut over the base regions (`eC` for `depth > 24`, `d1C` past the division),
the call of `malloc(24 · 64 · 2^slot_log)` through its GOT slot, `malloc`'s contract, then the cut
`mC` after it with `PM`: `eq`'s table and entries kept, `slot_log` in ghost `24`, the result in
ghost `25`, the null pointer or a block the run now holds.

- `base_regions`, `base_mapped0`: the base regions, data memory at the entry.
- `block_keep`: a block of the run keeps its bytes across a runtime call.
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.KeccakGkr
open ProverAsm.Model.KeccakGkr (Shape)
open ProverX64V3Clmul.Mle.FillTab (Disp)
open LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Field.Powers (gOf_keep gOf_given)

set_option Elab.async false

@[expose] public section

/-- The output's length, `64 · 2^slot_log`. -/
abbrev lenOf (sh : Shape) : Nat := 64 * 2 ^ sh.slotLog

/-- **After `malloc`**: `eq`'s `Vec` and entries, `slot_log` (ghost `24`), and the result (ghost
`25`): the null pointer, or an `8`-aligned block of `24 · len` bytes the run holds. -/
structure PM [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (D : BitVec 64 → Prop)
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
  res : (g 25 = 0 ∧ Run rt S σ X lines D m0 [(g 22, 24 * nOf sh c)] d) ∨
    (g 25 ≠ 0 ∧ (g 25).toNat % 8 = 0 ∧
      Run rt S σ X lines D m0 [(g 22, 24 * nOf sh c), (g 25, 24 * lenOf sh)] d ∧
      Apart (g 22) (24 * nOf sh c) (g 25) (24 * lenOf sh))

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σc σ2 : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 d1 d2 : MachineData}

/-- **A block of the run keeps its bytes** across a runtime call from `d1` that gives back none of
them. -/
theorem block_keep (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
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
theorem base_mapped0 (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) {A : Cut}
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

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState}
  {Sc : Nat} {X : Disp} {lines : Nat → BitVec 64 × Nat} {D : BitVec 64 → Prop}
  {sh : Shape} {c : KeccakClaim} {pp wp : BitVec 64} {first count : Nat} {m0 : MachineData}

/-- **`malloc`'s call**: from a cut over the base regions with `EqF`, a walk's call leaf of
`malloc(24 · len)` (back at `43`) under `σs`, which gives `slot_log` and keeps the other ghosts;
`malloc`'s contract, then `mC` with `PM`. -/
theorem call_malloc (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0)
    (hmal : MallocSpec rt S)
    {A : Cut2} (hArs : A.rs = baseRs) (hAb : A.born = [])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) NoH A P g st (rtRel (SwRel σ X lines))) 
    (hE : EqF rt S σ X lines D m0 sh c g st.data)
    {S1 : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) S1 st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" 43)) {σs : List (Nat × Sym)}
    (hok : callOk2 σs [(.rax, 25)] [] A mC 6 S1 lim0 [] [] = true)
    (hcov : (A.dirty ++ lim0 ++ []).all (covered σs (exOf [(.rax, 25)] []) A mC) = true)
    (hw : writesWithin S1 lim0 = true) (hrsp : S1.reg .rsp = some (.ptr 0 0))
    (hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (24 * lenOf sh))
    (hσ : ∀ q ∈ σs, q.1 = 24) (h24 : (sv σs 24).eval (A.envAt k g st.data) = BitVec.ofNat 64 sh.slotLog)
    (hL : sh.slotLog ≤ 10) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ ∃ g', At2 k m0 frameBytes (Out S σ D m0) NoH mC
        (PM rt S σ X lines D m0 sh c) g' st2 (rtRel (SwRel σ X lines)))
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
  obtain ⟨σc, l', hR⟩ := hrun1
  obtain ⟨hf, hbl⟩ := hR.byD
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 frameBytes := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp, ← h17]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp [Env.base, Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hArs, baseRs]
  have hdf1 : st1.data.df = false := hm.df.trans hE.df
  have hk01 : KeptOff (SwRel σ X lines) m0.dmem st1.data.dmem := hR.frame.1
  have hvars : (A.envAt k g st.data).vars = g := rfl
  have hstk := hpre.rt.1
  have hPc : RtPre rt S σc st1.data ∧ 0 < (NativeRustcX64.reg st1.data Reg64.rdi).toNat ∧ st1.data.df = false := by
    refine ⟨RtPre.at_frame (j := frameBytes) hpre.rt hf hpre.dNotStack hrsp1, ?_, hdf1⟩
    have hge := Nat.one_le_two_pow (n := sh.slotLog)
    have hle : 2 ^ sh.slotLog ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hL
    show 0 < (st1.data.regs.get64 .rdi).toNat
    rw [hrdi]
    show 0 < (BitVec.ofNat 64 (24 * (64 * 2 ^ sh.slotLog))).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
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
  have hR2 := hR.call hpre hrsp1 (Frame.of_post hpost) (fun _ h ↦ h.elim) (fun b hb ↦ .inl (hlive2 b hb))
    (hR.disp.new_off ⟨hpost, hal.2⟩)
  refine ⟨⟨fun a ha ↦ hpost.2.2.2.1 a fun h ↦ ha ?_, fun a h ↦ ?_, fun r b n hb i hi h ↦ ?_,
      hpost.1.2.map_rt fun q h ↦ ⟨.inl (h.elim id False.elim), (hR.frame.2.2.2.2.1 q (h.elim id False.elim)).elim
        (fun h ↦ .inl (.inl h)) fun h ↦ h.elim .inr fun h ↦ .inl (.inr h)⟩, hpost.1.1⟩, (fun q hq ↦ by cases hq), fresh2_none (Nat.le_of_eq rfl),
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
    · rcases rel_of_none hk01 h with (h' | h') | h'
      · exact .inl (.inl h')
      · exact .inl (.inr (.inr (oldLine_d hpre h')))
      · exact .inr h'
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
    have heqR : ∀ b ∈ [(g 22, 24 * nOf sh c)], b ∈ σ2.live ∧
        (∀ p, InRange b.1 b.2 p → σ.own p ∨ (m0.dmem.get? p).isNone ∨ oldLine X lines p) ∧
        (∀ b' ∈ σ.live, 0 < b'.2 → (∀ i < X.T, b' ≠ lineBlock (lines i)) → b ≠ b') ∧
        ∀ p, InRange b.1 b.2 p → ¬ X.Shared l' st1.data.dmem p := fun b hb ↦ by
      rw [List.mem_singleton] at hb
      subst hb
      exact ⟨hlive2 _ heqb.1, (hR.blocks _ List.mem_cons_self).2, hR.fresh _ List.mem_cons_self,
        hR.blOff _ List.mem_cons_self⟩
    rcases hal.2 with ⟨h0, hl⟩ | ⟨hne, hh, halign, hl⟩
    · exact .inl ⟨h0, σ2, l', hR2 heqR⟩
    · -- The new block's bytes were the runtime's or unmapped at the call.
      have hborn : ∀ p, InRange (reg st2.data .rax) (24 * lenOf sh) p →
          σc.own p ∨ (st1.data.dmem.get? p).isNone := fun p hp ↦ by
        rw [inRange_eq hp]
        rcases (hh.2.2 _ hp).1 with h | h | h
        · exact .inl h
        · exact .inr h
        · exact h.elim
      have h8 : 2 ^ 3 ≤ 24 * lenOf sh := by
        have := Nat.one_le_two_pow (n := sh.slotLog)
        unfold lenOf
        omega
      refine .inr ⟨hne, halign 3 (by decide) h8, ⟨σ2, l', hR2 fun b hb ↦ ?_⟩, ?_⟩
      swap
      · have hnw := Run.noWrap hE.run List.mem_cons_self
        refine ProverX64V3Clmul.Field.Powers.apart_of_ne (by positivity) (by positivity) hnw
          fun i hi j hj he ↦ ?_
        have hno := (Frame.live_off hf heqb.1 (inRange_add (a := g 22) hi (by unfold NoWrap at hnw; simp at hnw; omega))).1
        have hmp := (hf.2.2.1.2.2 _ heqb.1).1 i hi
        rw [he] at hno hmp
        rcases (hh.2.2 j hj).1 with h | h | h
        · exact hno h
        · exact not_isNone_of_isSome hmp h
        · exact h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact heqR _ List.mem_cons_self
      · refine ⟨by rw [hl]; exact List.mem_cons_self, fun p hp ↦ ?_, fun b' hb' hpos hnl he ↦ ?_,
          fun p hp hs ↦ ?_⟩
        · rcases hborn p hp with h | h
          · exact hR.frame.2.2.2.2.1 _ h
          · exact (rel_of_none hk01 h).elim (fun h ↦ h.elim .inl fun h ↦ .inr (.inr h)) fun h ↦ .inr (.inl h)
        · -- An entry block, live at the call, is no new block.
          subst he
          have hl' := hR.keep _ hb' hpos hnl
          have h0 := inRange_first hpos
          rcases hborn _ h0 with h | h
          · exact (Frame.live_off hf hl' h0).1 h
          · have hm := (hf.2.2.1.2.2 _ hl').1 0 hpos
            rw [BitVec.add_zero] at hm
            exact not_isNone_of_isSome hm h
        · rcases hborn p hp with h | h
          · exact (hR.disp.own p hs).1 h
          · exact not_isNone_of_isSome (hR.disp.mapped p hs) h

omit [Host] in
/-- `movb $24, %al; movzbl %al, %eax`: AX is `24`. -/
theorem merge24 (x : BitVec 64) :
    UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 24)) = 24#64 := by
  simp only [UnOp.apply, BinOp.apply, low, ext, BitVec.replaceLow]
  apply BitVec.eq_of_toNat_eq
  simp [Width.bits]
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.or_mod_two_pow, Nat.shiftLeft_eq, Nat.mul_mod_left,
    Nat.zero_or]

omit [Host] in
/-- `slot_log` is `0` for `depth > 24`. -/
theorem slotLog_deep {sh : Shape} (h : 24 < sh.depth) : sh.slotLog = 0 := by
  simp [Shape.slotLog, Shape.slots, Shape.segments, Nat.div_eq_of_lt h, LeanVM.log2Ceil,
    LeanVM.bitLength]

/-- **From `eC`**: `depth ≤ 24` to the division's cut, else `malloc(1536)` (`slot_log = 0`). -/
theorem edgeE (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) (hmal : MallocSpec rt S)
    (hp : Placed OpenSlotWeights.code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) NoH eC (EqF rt S σ X lines D m0 sh c) g st (rtRel (SwRel σ X lines))) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k m0 frameBytes (Out S σ D m0) NoH d0C (PD0 rt S σ X lines D m0 sh c) g' st' (rtRel (SwRel σ X lines))) ∨
      ∃ g', At2 k m0 frameBytes (Out S σ D m0) NoH mC (PM rt S σ X lines D m0 sh c) g' st' (rtRel (SwRel σ X lines))) st := by
  have hE := hA.p
  have hvars : (eC.envAt k g st.data).vars = g := rfl
  have h3 : g 3 = BitVec.ofNat 64 sh.depth := (hA.fixed.regs .rdx).trans hpre.depth
  have hdl := hpre.depthLt
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hT' : frameBytes ≤ (rspOf m0).toNat := by have := hpre.rt.1.1; omega
  refine At2.walk hp hA wE ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `depth ≤ 24`: the division's cut.
    have hc1 : ((SBool.cmp .ult .W64 (.var 3) (.lit 24)).or (SBool.cmp .eq .W64 (.var 3) (.lit 24))).eval
        (eC.envAt k g st.data) = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hvars, h3, BitVec.ult, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq, BitVec.toNat_ofNat] at hc1
    have hd24 : sh.depth ≤ 24 := by
      rcases hc1 with h | h
      · rw [h64] at hdl h; omega
      · have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat] at this
        rw [h64] at hdl this
        omega
    have hso : SameOutside st.data.dmem st'.data.dmem (Fr m0) :=
      (hm.sameOutside_within hA.wf (ProverX64V3Clmul.Field.Powers.edgeOkF_writes ok_wE_div.1)).mono
        fun a h ↦ inLim_fr (cu := eC.toCut) rfl hA.fixed hT' (by simp [lim0]) h
    refine .done _ (.inl ⟨gOf σD (eC.envAt k g st.data), hA.nextF (B := d0C) hm (by rw [hpc]; rfl)
      ok_wE_div.1
      (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wE_div.2.1 (h.elim id False.elim)))
      ⟨EqF.step hpre hE (fun j h1 h2 ↦ gOf_keep fun q hq he ↦ by
          simp only [σD, List.mem_singleton] at hq; subst hq; simp at he; omega)
        (hm.kept_ro hA.wf) hm.df hso, hd24, ?_⟩⟩)
    rw [gOf_given (σ := σD) rfl, ok_wE_div.2.2]
    exact merge24 _
  · -- `depth > 24`: `malloc(1536)`.
    have hc1 : ((SBool.cmp .ult .W64 (.var 3) (.lit 24)).or (SBool.cmp .eq .W64 (.var 3) (.lit 24))).eval
        (eC.envAt k g st.data) = false := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hvars, h3, BitVec.ult, Bool.or_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne, BitVec.toNat_ofNat] at hc1
    have hd : 24 < sh.depth := by
      obtain ⟨h1, h2⟩ := hc1
      rw [h64] at hdl h1
      have : sh.depth ≠ 24 := fun h ↦ h2 (by rw [h])
      omega
    have hL := slotLog_deep hd
    refine Eventually.mono (call_malloc hpre hmal (A := eC) rfl rfl hA hE hm hpc ok_wE_malloc.1
      ok_wE_malloc.2.1 ok_wE_malloc.2.2.1 ok_args.2.1 ?_ (by simp [σS0]) ?_ (by omega)) fun _ h ↦ .inr h
    · rw [hm.regs .rdi _ ok_args.1, lenOf, hL]; rfl
    · rw [hL]
      show (regOf wE.S1 .r14).eval _ = _
      rw [ok_wE_malloc.2.2.2]; rfl

/-- **From `d1C`**: `malloc(1536 << slot_log)`. -/
theorem edgeD1 (hpre : SwPre rt S Sc σ X lines D sh c pp wp first count m0) (hmal : MallocSpec rt S)
    (hp : Placed OpenSlotWeights.code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameBytes (Out S σ D m0) NoH d1C (PD1 rt S σ X lines D m0 sh c) g st (rtRel (SwRel σ X lines))) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k m0 frameBytes (Out S σ D m0) NoH mC
        (PM rt S σ X lines D m0 sh c) g' st' (rtRel (SwRel σ X lines))) st := by
  obtain ⟨hE, hd24, hq⟩ := hA.p
  have hd0 := hpre.depth0
  set q := 24 / sh.depth with hqdef
  have hq1 : 0 < q := Nat.div_pos hd24 hd0
  have hq25 : q < 25 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  have hqS : qS.eval (d1C.envAt k g st.data) = BitVec.ofNat 64 q := by
    show UnOp.apply (.zext .W8) .W32 (st.data.regs.get64 .rax) = _
    simp only [UnOp.apply, low, ext]
    rw [show (st.data.regs.get64 .rax).setWidth Width.W8.bits = BitVec.ofNat 8 q from hq]
    have h1 : q < 256 := by omega
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega : q < 4294967296),
      Nat.mod_eq_of_lt (by omega : q < 18446744073709551616)]
  have hslot : slotS.eval (d1C.envAt k g st.data) = BitVec.ofNat 64 sh.slotLog := by
    rw [show sh.slotLog = LeanVM.log2Ceil (25 * q) from rfl, ← (slotF_table q hq25 hq1).1]
    simp only [slotS, q5S, Sym.eval, hqS]
    rfl
  have hL : sh.slotLog ≤ 10 := by
    rw [show sh.slotLog = LeanVM.log2Ceil (25 * q) from rfl]
    exact (slotF_table q hq25 hq1).2
  refine At2.walk hp hA wD ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine call_malloc hpre hmal (A := d1C) rfl rfl hA hE hm hpc ok_wD.1 ok_wD.2.1 ok_wD.2.2.1
    ok_args.2.2 ?_ (by simp [σS]) ?_ hL
  · rw [hm.regs .rdi _ ok_wD.2.2.2.2]
    simp only [Sym.eval, hslot]
    exact (shl_table _ hL).2
  · show (regOf wD.S0 .r14).eval _ = _
    rw [ok_wD.2.2.2.1, hslot]

end

end ProverX64V3Clmul.KeccakGkr.SlotWeights
