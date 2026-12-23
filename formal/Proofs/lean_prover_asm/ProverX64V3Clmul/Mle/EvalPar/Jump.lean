module

public import ProverAsm.Contract.Commit.MleEvalJump
public import ProverX64V3Clmul.Runtime.Publish
import ProverAsm.Heavy

/-!
# `mle_eval_par`'s return through its tail jump

On a whole table below `PAR_THRESHOLD`, `mle_eval_par` jumps to `mle_eval` in a state `m'` that
differs from its entry `m` only in the stack below RSP (the pushes), with RSP, RDI and the
callee-saved registers the entry's. `mle_eval` returns as `mle_eval_par` does (`MleEvalParPost`),
stated against `m'`; `MleEvalParPost.of_jump` states it against `m`.

`DispatchPost.of_stack` is the general step: a dispatch's return stated against a state that
differs from `m` only on `m`'s stack is one stated against `m`. The stack is no byte of a block
the dispatch leaves live and did not find live (those bytes are the runtime's memory, unmapped
memory or a scratch line, `DispatchRt`), so the bytes `m'` wrote there are left to the stack's
clause of `DispatchMem`.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Runtime (poolMem_congr addr_of_sub')

@[expose] public section

/-- A byte unmapped in memory that keeps `d`'s mapped bytes was unmapped in `d`. -/
theorem isNone_of_kept {d d' : DataMem} (hk : Kept d d') {p : BitVec 64}
    (h : (d'.get? p).isNone) : (d.get? p).isNone := by
  cases e : d.get? p with
  | none => rfl
  | some _ =>
    have := hk p (by rw [e]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

variable [Kraken.Labels]

/-- **A dispatch's return, moved back to `m`**: `DispatchPost` stated against `m'`, whose memory is
`m`'s but on `m`'s stack and keeps `m`'s mapped bytes, with `m`'s RSP and callee-saved registers,
is `DispatchPost` stated against `m`, when the stack is mapped, none of the runtime's, and apart
from the scratches' lines and the workers' array. -/
theorem DispatchPost.of_stack {rt : Runtime} {S : Nat} {σ σ' : RtState} {pool wp cell dtpoff : BitVec 64}
    {T : Nat} {sc : Scratches} {W : BitVec 64 → Prop} {m m' m'' : MachineData}
    (hst : StackOk m S) (hno : ∀ p, scratch m S p → ¬ σ.own p)
    (hlines : ∀ i < T, ∀ p, InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 p →
      ¬ scratch m S p)
    (harr : ∀ q, InRange wp (workerBytes * T) q → ¬ scratch m S q)
    (hrsp : rspOf m' = rspOf m) (hsv : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hk : Kept m.dmem m'.dmem) (hd : SameOutside m.dmem m'.dmem (scratch m S))
    (h : DispatchPost rt S σ σ' pool wp cell dtpoff T sc W m'.dmem m' m'') :
    DispatchPost rt S σ σ' pool wp cell dtpoff T sc W m.dmem m m'' := by
  obtain ⟨lines', ⟨hrt, hlive, hready, hpm, hnl, hnew, hown⟩, ⟨hsv', hk'⟩, hdf, hso⟩ := h
  have hpmq : ∀ q, PoolMem pool wp T m'.dmem q ↔ PoolMem pool wp T m.dmem q :=
    poolMem_congr fun q hq ↦ hd q (harr q hq)
  have hrtm : ∀ p, RtMem σ T sc.lines m'.dmem p → RtMem σ T sc.lines m.dmem p :=
    fun p h ↦ h.imp_right (·.imp_left (isNone_of_kept hk))
  have hscr : ∀ p, scratch m' S p ↔ scratch m S p := fun p ↦ by
    unfold scratch
    rw [hrsp]
  -- A stack byte is mapped.
  have hsmap : ∀ p, scratch m S p → (m.dmem.get? p).isSome := fun p hp ↦ by
    have hi := hst.2.2 (p - (rspOf m - BitVec.ofNat 64 S)).toNat (by unfold scratch InRange at hp; omega)
    rwa [addr_of_sub'] at hi
  refine ⟨lines', ⟨hrt, hlive, hready, fun q hq ↦ (hpmq q).1 (hpm q hq),
    fun i hi p hp ↦ (hnl i hi p hp).imp_left (hrtm p), fun b hb hn p hp ↦ (hnew b hb hn p hp).imp_left (hrtm p),
    fun p hp ↦ (hown p hp).imp_right (·.imp_left (isNone_of_kept hk))⟩,
    ⟨fun r hr ↦ (hsv' r hr).trans (hsv r hr), fun p hp ↦ hk' p (hk p hp)⟩, hdf, fun p hp ↦ ?_⟩
  by_cases hs : scratch m S p
  · -- A stack byte is in no new live block, so it is in the stack's clause.
    refine absurd (.inl ⟨.inl hs, fun ⟨b, hb, hnb, _, hin⟩ ↦ ?_⟩) hp
    rcases hnb with hn | ⟨i, hi, rfl⟩
    · rcases hnew b hb hn p hin with (ho | hun | ⟨i, hi, hl⟩) | ⟨_, hr, _⟩
      · exact hno p hs ho
      · have := hsmap p hs
        rw [Option.isNone_iff_eq_none.mp (isNone_of_kept hk hun)] at this
        cases this
      · exact hlines i hi p hl hs
      · cases hr
    · exact hlines i hi p hin hs
  · have heq : m'.dmem.get? p = m.dmem.get? p := hd p hs
    have hdm' : DispatchMem S σ pool wp T sc m' p → DispatchMem S σ pool wp T sc m p := fun hdm ↦ by
      rcases hdm with h1 | h1 | h1 | h1 | h1
      · exact .inl ((hscr p).1 h1)
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl (heq ▸ h1)))
      · exact .inr (.inr (.inr (.inl ((hpmq p).1 h1))))
      · exact .inr (.inr (.inr (.inr (h1.imp_right (·.imp_right (heq ▸ ·))))))
    rw [hso p fun h' ↦ hp (h'.imp_left fun h'' ↦ ⟨hdm' h''.1, h''.2⟩), heq]

/-- **`mle_eval_par`'s return through its tail jump**: `MleEvalParPost` from the jump's state `m'`
(memory `m`'s but on the stack, mapped bytes kept, RSP, RDI and the callee-saved registers `m`'s)
is `MleEvalParPost` from the entry `m`. -/
theorem MleEvalParPost.of_jump {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat}
    {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {table : List K} {point : List E}
    {m m' m'' : MachineData} (h : MleEvalParPre rt S σ T pool wp cell tlsIndex dtpoff sc table point m)
    (hrsp : rspOf m' = rspOf m) (hrdi : reg m' .rdi = reg m .rdi)
    (hsv : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r)
    (hk : Kept m.dmem m'.dmem) (hd : SameOutside m.dmem m'.dmem (scratch m S))
    (hpost : MleEvalParPost rt S σ T pool wp cell dtpoff sc table point m' m'') :
    MleEvalParPost rt S σ T pool wp cell dtpoff sc table point m m'' := by
  obtain ⟨-, -, hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, hsa, hss, -⟩ := h
  have hoff : ∀ {a : BitVec 64} {n : Nat}, OffStack m S a n → ∀ p, InRange a n p → ¬ scratch m S p :=
    fun ho p hp hs ↦ Fragment.not_scratchRet_of_offStack hrt.1 ho hp (scratchRet_of_scratch hs)
  obtain ⟨σ', hdp, hit, hval⟩ := hpost
  rw [hrdi] at hdp hval
  refine ⟨σ', DispatchPost.of_stack hrt.1 (fun p hp ↦ hrt.2.2.2.1 p (scratchRet_of_scratch hp))
    (fun i hi ↦ hoff (hss _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)))
    (fun q hq hs ↦ (hsa.2.2.2 q (.inl (.inr (.inl hq)))).1 (scratchRet_of_scratch hs))
    hrsp hsv hk hd hdp, hit, hval⟩

end

#guard_axioms ProverX64V3Clmul.Mle.EvalPar.MleEvalParPost.of_jump

end ProverX64V3Clmul.Mle.EvalPar
