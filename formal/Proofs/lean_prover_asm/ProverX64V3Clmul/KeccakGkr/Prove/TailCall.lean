module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailRun

/-!
# `Witness::prove`'s calls once the transcript's proof grew (x86-64)

From the proof's growth on, the cuts' outer memory is `OutT`: `Out` and the proof's old block, which
the runtime may take back and hand out again. A cut with no born region over `OutT` is one over
`Out` with the old block as heap writes (`at2_ofT`), so the entry's facts about the cuts' regions
hold (`regByte`). A callee's effect as `At2.call` takes it: `callEffT`, with the footprint `RcOfT`.

The layouts' facts move to a later memory that agrees on their bytes, with a weaker byte predicate
(`natAt_move`, `vecEAt_move`, `openingAt_move`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (NatAt KAt F192At SliceAt ElemsAt VecAt VecEAt KeccakOpeningAt)

@[expose] public section

variable [Kraken.Labels]

/-- The outer memory once the transcript's proof grew: `Out` and the proof's old block. -/
def OutT (c : Call) (p : BitVec 64) : Prop := Out c p ∨ ProofB c p

/-- A callee's footprint: `OutT`, or memory unmapped at the entry, in none of `env`'s regions. -/
def RcOfT (c : Call) (env : Env) (a : BitVec 64) : Prop :=
  (OutT c a ∨ Unm c.m0 a) ∧ ¬InRegs env a

end

/-! ## Layouts in a later memory -/

public section

variable {R R' : BitVec 64 → Prop} {d d' : DataMem}

theorem natAt_move {a : BitVec 64} {n v : Nat} (h : NatAt R d a n v)
    (hm : ∀ p, R p → R' p ∧ d'.get? p = d.get? p) : NatAt R' d' a n v :=
  ⟨h.1, fun i hi ↦ ((hm _ (h.2.2 i hi)).2).trans (h.2.1 i hi), fun i hi ↦ (hm _ (h.2.2 i hi)).1⟩

theorem f192At_move {a : BitVec 64} {x : LeanVM.Parameters.E} (h : F192At R d a x)
    (hm : ∀ p, R p → R' p ∧ d'.get? p = d.get? p) : F192At R' d' a x :=
  ⟨natAt_move h.1 hm, natAt_move h.2.1 hm, natAt_move h.2.2 hm⟩

theorem vecEAt_move {a : BitVec 64} {xs : List LeanVM.Parameters.E} (h : VecEAt R d a xs)
    (hm : ∀ p, R p → R' p ∧ d'.get? p = d.get? p) : VecEAt R' d' a xs := by
  obtain ⟨cap, ptr, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨cap, ptr, natAt_move h1 hm, natAt_move h2 hm, natAt_move h3 hm, h4, h5, h6, h7, h8,
    fun i hi ↦ f192At_move (h9 i hi) hm⟩

theorem openingAt_move {a : BitVec 64} {pt sl : List LeanVM.Parameters.E}
    (h : KeccakOpeningAt R d a pt sl) (hm : ∀ p, R p → R' p ∧ d'.get? p = d.get? p) :
    KeccakOpeningAt R' d' a pt sl :=
  ⟨vecEAt_move h.1 hm, vecEAt_move h.2 hm⟩

end

/-! ## Cuts over `OutT` -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **A cut over `OutT` with no born region** is one over `Out`, the proof's old block among the
heap writes. -/
theorem at2_ofT {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (OutT c) NoH A P g st (rtRel (RelC c))) (hb : A.born = []) :
    At2 k c.m0 2008 (Out c) (fun _ ↦ ProofB c) A P g st (rtRel (RelC c)) where
  pc := hA.pc
  fixed := hA.fixed
  wf := hA.wf
  m := hA.m
  kept := hA.kept
  frame := hA.frame.mono fun q h ↦ by
    rcases h with h | h | (h | h) | h
    · exact .inl h
    · exact h.elim
    · exact .inr (.inr (.inl h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  outer := fun r b n hr hnb i hi ho ↦ hA.outer r b n hr hnb i hi (.inl ho)
  born := fun r hr ↦ by rw [hb] at hr; cases hr
  p := hA.p

/-- **A callee's effect, as `At2.call` takes it**, from the leaf `st1` of a cut `A` over `OutT`
with no born region and the entry's regions, RSP `2000` below the entry's: memory changed only in
the runtime's memory, the callee's stack, `Wx` and where it was unmapped, `Wx` in the ranges `clim`
(with `cstk`), in a block of the run, `OutT` or unmapped at the entry; the callee-saved registers
kept. -/
theorem callEffT (he : Entry c) {A B : Cut2} {PA : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 st2 : MachineState}
    (hA : At2 k c.m0 2008 (OutT c) NoH A PA g st (rtRel (RelC c))) (hAb : A.born = []) (hE : OnEntry A)
    {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8}
    {pv : VecHdr} {σc : RtState} (hrun : RunT c lines bl sp' pf' pv σc st1.data)
    (hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000)
    {clim : List (Nat × Nat × Nat)} (hcl : cstk ∈ clim) {Wx : BitVec 64 → Prop}
    (hWx : ∀ p, Wx p → InLim (A.envAt k g st.data) clim p ∨ (∃ b ∈ bl, InRange b.1 b.2 p) ∨
      OutT c p ∨ Unm c.m0 p)
    {Gr : BitVec 64 → Prop} (hk : KeptOff (fun p ↦ σc.own p ∨ Gr p) st1.data.dmem st2.data.dmem)
    (hs : SameOutside st1.data.dmem st2.data.dmem
      (fun p ↦ σc.own p ∨ scratch st1.data c.S p ∨ Wx p ∨ (st1.data.dmem.get? p).isNone))
    (hsv : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r)
    (g' : Nat → BitVec 64) (p : Nat) (hGr : ∀ q, Gr q → Prov c q := by exact fun _ h ↦ h.elim) :
    CallEff (A.envAt k g st.data) (OutT c) c.m0 B g' p clim (RcOfT c (A.envAt k g st.data))
      st1.data st2.data (rtRel (RelC c)) := by
  let env := A.envAt k g st.data
  have hA' := at2_ofT hA hAb
  have hprov : ∀ q, Prov c q → OutT c q ∨ Unm c.m0 q := fun q hq ↦ by
    rcases hq with h | h | h | h
    · exact .inl (.inl (.inl h))
    · exact .inr h
    · exact .inl (.inl (.inr (.inr (.inr (.inr h)))))
    · exact .inl (.inr h)
  have hreg : ∀ q, InRegs env q → ¬(OutT c q ∨ Unm c.m0 q) := fun q hin h ↦ by
    obtain ⟨r, b, n, hr, hrin⟩ := hin
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hrin
    rcases h with h | h
    · exact hA.outer r b n hr (by rw [hAb]; exact List.not_mem_nil) i hi h
    · exact not_unm_of_isSome (regByte he hA' hE ⟨r, b, n, hr, hrin⟩).2 h
  have hrel : ∀ q, σc.own q ∨ Gr q → RcOfT c env q ∧ (RelC c q ∨ Unm c.m0 q) := fun q hq ↦ by
    have hb : Prov c q := hq.elim (fun h ↦ hrun.born (.inl h)) (hGr q)
    have ho := hprov q hb
    refine ⟨⟨ho, fun hin ↦ ?_⟩, ?_⟩
    · exact hreg q hin ho
    · exact rel_of_prov hb
  have hcat : ∀ q, (σc.own q ∨ scratch st1.data c.S q ∨ Wx q ∨ (st1.data.dmem.get? q).isNone) →
      InLim env clim q ∨ OutT c q ∨ Unm c.m0 q := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact .inr (hprov q (hrun.born (.inl hq)))
    · rcases scratch_split he hA' (by rw [hE.rs]; rfl) hr1 hq with h | h
      · exact .inr (.inl (.inl (.inr (.inl h))))
      · exact .inl (inLim_mono (fun q' hq' ↦ by
          rw [List.mem_singleton] at hq'; rw [hq']; exact hcl) h)
    · rcases hWx q hq with h | ⟨b, hb, hin⟩ | h
      · exact .inl h
      · exact .inr (hprov q ((hrun.blocks b hb).2 q hin))
      · exact .inr h
    · exact .inr (hprov q (hrun.born (.inr hq)))
  refine ⟨fun q hq ↦ hs q fun hx ↦ hq ?_, fun q hq ↦ hq.1, fun r b n hr i hi hq ↦
    hq.2 ⟨r, b, n, hr, inRange_of_lt _ hi⟩, hk.map_rt hrel, hsv⟩
  rcases hcat q hx with h | h
  · exact .inl h
  · by_cases hin : InRegs env q
    · exact (hreg q hin h).elim
    · exact .inr (.inl ⟨h, hin⟩)

end

end ProverX64V3Clmul.KeccakGkr.Prove
