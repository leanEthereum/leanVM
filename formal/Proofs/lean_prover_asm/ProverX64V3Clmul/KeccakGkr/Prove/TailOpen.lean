module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailEnd
public import ProverX64V3Clmul.KeccakGkr.Prove.TailTCall

/-!
# `Witness::prove`'s state after `open` (x86-64)

`open_pd`: from the run at `open`'s call and `open`'s return (`OpenKPost`), the state the drops
start from (`PD`), given that the script so far composed with `open`'s is the model's.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {d d' : MachineData}

/-- **The run with fewer blocks.** -/
theorem RunT.sub (h : RunT c lines bl sp pf pv σc d) {bl' : List Region}
    (hs : ∀ b ∈ bl', b ∈ bl) : RunT c lines bl' sp pf pv σc d :=
  { h with blocks := fun b hb ↦ h.blocks b (hs b hb), blOff := fun b hb ↦ h.blOff b (hs b hb) }

/-- **After `open`**, called from `d` with the opening at RDI and the transcript at RSI, its stack
on the run's, taking the run's blocks `a.taken`: the drops' state with the run's other blocks
`bl'`, of positive size and apart, where the script so far run with `open`'s is the model's. -/
theorem open_pd (he : Entry c) (h : RunT c lines bl sp pf pv σc d) {N : Nat}
    (hsc : ∀ p, scratch d N p → scratchRet c.m0 c.n p)
    (hrdi : reg d .rdi = reg c.m0 .rdi) (hrsi : reg d .rsi = reg c.m0 .rdx)
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    {sh : ProverAsm.Model.KeccakGkr.Shape} {committed : Array LeanVM.Parameters.K}
    {cl : LeanVM.Protocol.Verifier.KeccakClaim} {a : OpenMoved}
    (hF : ∀ b ∈ a.taken, b ∈ bl) (hpos : ∀ b ∈ bl, 0 < b.2) {bl' : List Region}
    (hbl' : ∀ b ∈ bl', b ∈ bl ∧ b ∉ a.taken)
    (hdisj : bl'.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    (hdrive : ∀ o sp' pf',
      drive (ProverAsm.Model.KeccakGkr.«open» sh committed cl a.eq a.ai) sp pf = some (o, sp', pf') →
      drive (c.w.prove pl c.committed c.output) c.sp c.pf = some (o, sp', pf'))
    (hpost : OpenKPost c.rt N σc c.X lines sh committed cl a sp pf c.os (hT c pv) d d') :
    PD c pl bl' d' := by
  obtain ⟨o, sp', pf', σ2, ob, sb, hdr, hop, -, -, -, -, htc⟩ := hpost
  rw [hrdi] at hop htc
  rw [hrsi] at htc
  obtain ⟨_, hdf, _, _, _, _, _, _, _, _, _, _, _, hnb⟩ := id htc
  obtain ⟨lines', pv', hrun⟩ := h.tcall he hsc (fun p hp ↦ .inr (.inl hp)) hF hpos hbl' htc
  have hk := hrun.frame.1
  obtain ⟨-, -, hap, -, -⟩ := he.apart3
  refine ⟨hdf, ⟨o, sp', pf', hdrive o sp' pf' hdr, lines', pv', σ2,
    hrun.sub fun b hb ↦ List.mem_append_right _ hb,
    openingAt_move hop fun p hp ↦ ⟨?_, rfl⟩⟩, fun b hb ↦ hpos b (hbl' b hb).1, hdisj⟩
  rcases hp with hp | hp
  · -- The opening's 48 bytes.
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
    have hnp := he.opening_not_prov hp
    exact ⟨fun ho ↦ hnp (hrun.born (.inl ho)),
      fun ⟨b, hb, hin⟩ ↦ hnp ((hrun.blocks b (List.mem_append_right _ hb)).2 _ hin),
      he.notStack_of_apart he.apart3.1 hap hi, hk _ (he.outMap i hi)⟩
  · -- The opening's blocks, which `open` handed out.
    obtain ⟨b, hb, hin⟩ := hp
    obtain ⟨hl, -, hpb⟩ := hnb b hb
    obtain ⟨hg, hno, hsm, -⟩ := hpb p hin
    refine ⟨hno, fun ⟨q, hq, hqin⟩ ↦ h.notGv hF (hbl' q hq).1 (hbl' q hq).2 hqin hg,
      he.prov_off (h.gv_prov hF hg), hsm⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
