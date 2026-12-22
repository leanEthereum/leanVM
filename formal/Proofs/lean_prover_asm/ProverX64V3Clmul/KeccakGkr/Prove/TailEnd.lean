module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailAt267
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksTail

/-!
# `Witness::prove`'s end: the run once the transcript grew, and the return (x86-64)

Past `add_scalar` the transcript's proof has a new block (`pv`), and the run's facts are
`RunT`'s: `RunAt`'s with the proof's old block among the bytes written and given back (`ProofB`),
the transcript with its new proof. The cuts from `open`'s return on (`TailCuts`) name the proof's
old block as heap writes (`ProofH`).

- `PD c pl bl g d`: after `open` (`c2046`) and along the drops: the model's script run to the
  opening `o` and the transcript `sp'`, `pf'` (`drive`), the run with the blocks `bl` still to
  drop, the opening at RDI, none of its bytes the runtime's or the run's blocks';
- `ret_step`: from `c2070`, every block dropped, the return, with `ProvePost`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (KeccakOpeningAt VecEAt)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

@[expose] public section

variable [Kraken.Labels]

/-- The transcript's heap with its proof's block `pv`. -/
def hT (c : Call) (pv : VecHdr) : PsHeap := { c.h with proof := pv }

/-- A byte of the proof's block at the entry. -/
def ProofB (c : Call) (p : BitVec 64) : Prop := InRegions (c.h.proof.block 1) p

/-- A byte the run may hand out: the runtime's, unmapped, an old line's or the proof's old
block's at the entry. -/
def Prov (c : Call) (p : BitVec 64) : Prop :=
  c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p ∨ ProofB c p

/-- **The run once the transcript's proof grew** to the block `pv`, its bytes `pf'`: as `RunAt`,
the frame also writing and giving back the proof's old block. -/
structure RunT (c : Call) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge)
    (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (d : MachineData) : Prop where
  frame : Frame c.rt c.σ σc (fun p ↦ Wr c p ∨ ProofB c p) (fun p ↦ oldLine c p ∨ ProofB c p)
    c.m0 d
  keep : ∀ b ∈ c.σ.live, 0 < b.2 → b ∉ c.h.proof.block 1 →
    (∀ i < c.X.T, b ≠ lineBlock (c.lines i)) → b ∈ σc.live
  blocks : ∀ b ∈ bl, b ∈ σc.live ∧ ∀ p, InRange b.1 b.2 p → Prov c p
  blOff : ∀ b ∈ bl, ∀ p, InRange b.1 b.2 p → ¬c.X.Shared lines d.dmem p ∧
    ¬InRange (reg c.m0 .rdx) psSize p ∧ ¬InRegions (hT c pv).blocks p
  disp : DispAt c.X σc lines d.dmem
  linesFrom : ∀ i < c.X.T, ∀ p, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p →
    Prov c p
  stackX : ∀ q, scratchRet c.m0 c.n q ∨ InRange (reg c.m0 .rdx) psSize q ∨
    InRegions (hT c pv).blocks q → ¬c.X.Shared lines d.dmem q
  ps : ProverStateAt σc d.dmem (reg c.m0 .rdx) sp' pf' c.os (hT c pv)

/-- The cuts' heap writes from `add_scalar` on: the proof's old block. -/
def ProofH (c : Call) : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ p ↦ ProofB c p

/-- **After `open`, along the drops**, the blocks `bl` still to drop: the model's script, with the
layer prover `pl`, run to the opening `o` and the transcript `sp'`, `pf'`; the run; the opening at
RDI, none of its bytes the runtime's or in `bl`. -/
structure PD (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (bl : List Region) (d : MachineData) : Prop where
  df : d.df = false
  res : ∃ (o : ProverAsm.Model.KeccakGkr.Opening) (sp' : Sponge) (pf' : List UInt8),
    drive (c.w.prove pl c.committed c.output) c.sp c.pf = some (o, sp', pf') ∧
    ∃ lines pv σc, RunT c lines bl sp' pf' pv σc d ∧
      KeccakOpeningAt (fun p ↦ ¬σc.own p ∧ ¬InRegions bl p) d.dmem (reg c.m0 .rdi) o.point
        o.slices

end

/-! ## Memory that agrees everywhere -/

public section

theorem vecEAt_agree {R : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64}
    {xs : List LeanVM.Parameters.E} (h : VecEAt R d a xs) (hag : ∀ p, d'.get? p = d.get? p) :
    VecEAt R d' a xs := by
  obtain ⟨cap, ptr, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨cap, ptr, natAt_agree h1 fun _ _ ↦ hag _, natAt_agree h2 fun _ _ ↦ hag _,
    natAt_agree h3 fun _ _ ↦ hag _, h4, h5, sliceE_agree h6 fun _ _ ↦ hag _⟩

/-- A transcript's blocks are live. -/
theorem psAt_live {σ : RtState} {d : DataMem} {a : BitVec 64} {sp : Sponge} {pf : List UInt8}
    {os : List (List UInt8)} {h : PsHeap} (hp : ProverStateAt σ d a sp pf os h) :
    ∀ b ∈ h.blocks, b ∈ σ.live := by
  intro b hb
  obtain ⟨-, hpv, -, hobl, hsl, hslots, -⟩ := hp
  simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap] at hb
  rcases hb with (hb | hb) | ⟨s, hs, hb⟩
  · exact (hpv.2.1 b hb).1
  · exact (hobl b hb).1
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact ((hslots i (by rw [← hsl]; exact hi) hi).2.1 b hb).1

variable [Kraken.Labels] {c : Call}

/-- **The run survives a stretch that writes nothing.** -/
theorem RunT.same {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge}
    {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d d' : MachineData}
    (h : RunT c lines bl sp' pf' pv σc d) (hk : Kept d.dmem d'.dmem)
    (hag : ∀ p, d'.dmem.get? p = d.dmem.get? p) : RunT c lines bl sp' pf' pv σc d' := by
  have hrt : RtAt c.rt σc d.dmem := ⟨h.frame.2.1, h.frame.2.2.1, h.frame.2.2.2.2.2⟩
  have f2 : Frame c.rt σc σc (fun _ ↦ False) (fun _ ↦ False) d d' :=
    Frame.of_same hrt hk (fun p _ ↦ hag p) (fun _ h ↦ h.elim) fun _ _ _ _ h ↦ h
  have hsh : ∀ q, c.X.Shared lines d'.dmem q ↔ c.X.Shared lines d.dmem q :=
    ProverX64V3Clmul.Mle.FillTab.Disp.shared_congr fun _ q _ ↦ hag q
  refine ⟨(h.frame.trans f2).mono (fun _ h ↦ h.elim id False.elim)
      (fun _ h ↦ h.elim id False.elim), h.keep, h.blocks,
    fun b hb p hp ↦ by rw [hsh]; exact h.blOff b hb p hp,
    ProverX64V3Clmul.Mle.FillTab.DispAt.of_agree h.disp hk (fun q _ ↦ hag q)
      (fun q hq ↦ (h.disp.own q hq).1) fun i hi ↦ (h.disp.tls i hi).2.1,
    h.linesFrom, fun q hq ↦ by rw [hsh]; exact h.stackX q hq,
    psAt_keep h.ps hk (W := fun _ ↦ False) (fun p _ ↦ hag p) (fun _ h ↦ h.elim)
      (psAt_live h.ps)⟩

end

/-! ## The return -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **`prove`'s return**: at the caller's return address, RSP `8` above the entry's, with
`ProvePost`. -/
abbrev Done (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    ProvePost c.rt c.S c.σ c.X c.lines pl c.w c.committed c.output c.sp c.pf c.os c.h c.m0 st.data

/-- **The return**, every block dropped (`c2070`): the epilogue writes nothing, so memory is as the
cut has it, and the frame's and the exit's facts give `ProvePost`. -/
theorem ret_step (hp : Placed WitnessProve.code k) (he : Entry c)
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) (ProofH c) c2070 (fun _ d ↦ PD c pl [] d) g st) :
    Eventually (step1 Host.exe) (Done c pl) st := by
  obtain ⟨hdf, o, sp', pf', hdrive, lines, pv, σc, hrun, hop⟩ := hA.p
  obtain ⟨hn1, hn2, hlo, hbase, hn, hS⟩ := he.rsp_toNat
  refine At2.walk hp hA w2070 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c2070.envAt k g st.data
  obtain ⟨h1, h2, hsv, hso⟩ := hA.exit hm hpc x2070
  have hww : writesWithin w2070.S0 [] = true := by
    have := x2070
    simp only [exitOk, Bool.and_eq_true] at this
    exact this.2
  have hk := hm.kept_ro hA.wf
  have hag : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf hww p fun ⟨_, hq, _⟩ ↦ absurd hq List.not_mem_nil
  have hrun' := hrun.same hk hag
  have hR : (fun p ↦ ¬σc.own p ∧ ¬InRegions [] p) = (fun p ↦ σc.own p → False) :=
    funext fun p ↦ propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil⟩⟩
  rw [hR] at hop
  -- The regions the cut writes: the frame's (on the stack), the opening, the transcript.
  have hb0 : env.regions[0]? = some (c.base, 2016) := region0 hA rfl
  have hb1 : env.regions[1]? = some (reg c.m0 .rdi, 48) := by
    show (c2070.regions g)[1]? = _
    rw [Cut.regions_get]
    show some (g Reg64.rdi.idx, 48) = _
    rw [hA.fixed.regs .rdi]
  have hb3 : env.regions[3]? = some (reg c.m0 .rdx, psSize) := by
    show (c2070.regions g)[3]? = _
    rw [Cut.regions_get]
    show some (g Reg64.rdx.idx, 288) = _
    rw [hA.fixed.regs .rdx]
  obtain ⟨nw1, nw3, -, -, -⟩ := he.apart3
  have hsc : ∀ p, c.base.toNat ≤ p.toNat → p.toNat < c.base.toNat + 2008 →
      scratch c.m0 c.n p := fun p hl hh ↦ by
    rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)]
    omega
  -- What the exit may have changed is `RtPost`'s.
  have hchg : ∀ p, (InLim env (c2070.dirty ++ []) p ∨ ProofH c g p ∨ Out c p ∨ Unm c.m0 p) →
      c.σ.own p ∨ scratch c.m0 c.n p ∨ (InRange (reg c.m0 .rdi) 48 p ∨
        InRange (reg c.m0 .rdx) psSize p ∨ InRegions (c.h.proof.block 1) p ∨
        c.X.W c.lines c.m0.dmem p) ∨ (c.m0.dmem.get? p).isNone := by
    intro p hp
    rcases hp with ⟨q, hq, b, sz, hb, hql, hqh⟩ | hp | (hp | hp | hp) | hp
    · simp only [c2070, tbase, base, List.append_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      rcases hq with (rfl | rfl) | rfl
      · rw [hb0] at hb
        cases hb
        exact .inr (.inl (hsc p (by simp only at hql; omega) (by simp only at hqh; omega)))
      · rw [hb3] at hb
        cases hb
        refine .inr (.inr (.inl (.inr (.inl ?_))))
        rw [inRange_iff nw3]
        simp only at hql hqh
        exact ⟨by omega, by simp only [psSize] at *; omega⟩
      · rw [hb1] at hb
        cases hb
        refine .inr (.inr (.inl (.inl ?_)))
        rw [inRange_iff nw1]
        simp only at hql hqh
        omega
    · exact .inr (.inr (.inl (.inr (.inr (.inl hp)))))
    · exact .inl hp
    · rw [inRange_iff (by omega)] at hp
      refine .inr (.inl ?_)
      rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)]
      omega
    · exact .inr (.inr (.inl (.inr (.inr (.inr hp)))))
    · exact .inr (.inr (.inr hp))
  have hown : ∀ p, σc.own p → c.σ.own p ∨ (c.m0.dmem.get? p).isNone ∨ oldLine c p ∨
      ProofB c p := fun p hp ↦ by
    rcases hrun'.frame.2.2.2.2.1 p hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  refine .done _ ⟨h1, h2, o, sp', pf', hdrive, σc, pv,
    ⟨hsv, hrun'.frame.2.1, hrun'.frame.2.2.1, fun p hp ↦ hso p fun h ↦ hp (hchg p h),
      fun p hp ↦ ?_, hrun'.frame.2.2.2.2.2⟩,
    hm.df.trans hdf, fun p hp ↦ ?_, hrun'.ps,
    ⟨vecEAt_agree hop.1 hag, vecEAt_agree hop.2 hag⟩, hrun'.keep, lines, hrun'.disp,
    fun i hi p hp ↦ ?_⟩
  · rcases hown p hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
    · exact .inr (.inr (.inr (.inr (.inl h))))
  · rcases hown p hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl h))
  · rcases hrun'.linesFrom i hi p hp with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
    · exact .inr (.inr (.inl h))

end

end ProverX64V3Clmul.KeccakGkr.Prove
