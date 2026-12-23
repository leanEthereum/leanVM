module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailReloc
public import ProverX64V3Clmul.KeccakGkr.Prove.TailModel
public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopCuts

/-!
# `Witness::prove`'s layer loop: its states (x86-64)

`LoopA`: the claim at code offset `1032` (frame byte `1048`), the step (ghost `76`) at most
`depth`; the loop's head (`c1992`, the step below `depth`) and the cut after the claim's `memcpy`
(`c1990`). `LoopB ob`: `prove_layer`'s result at `576` (`592`), the step below `depth`, the old
claim's blocks `ob` still to free (`c2002`, `c2006`, `c2011`). Both hold the run with the
scratch's blocks (`tbOf`, `pdOf`), `open`'s moved blocks and the drops' (`loopRest`), the scratch,
`eq` at `496` and the `AtInstance` at `344` (`MovedAt`), and the model's script left to run
(`Whole`).

A byte of the frame's pieces or of the run's blocks keeps its value across a call that does not
write it (`RunT.callKeep`), and the layouts with it (`claimAt_held`, `scratchAt_held`,
`movedAt_held`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement (VecEAt SliceAt KAt at')
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

@[expose] public section

variable [Kraken.Labels]

/-- A byte of a piece of the frame's region, `16` bytes or more above its base. -/
def FrameP (c : Call) (p : BitVec 64) : Prop :=
  ∃ o n, 16 ≤ o ∧ o + n ≤ 2008 ∧ InRange (fa c o) n p

/-- The scratch's table and pads (ghosts `77`, `78` and `79`, `80`). -/
def tbOf (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 78, (g 77).toNat)
def pdOf (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 80, (g 79).toNat)

/-- The run's blocks but the claims': the scratch's, `open`'s moved ones, the drops'. -/
def loopRest (g : Nat → BitVec 64) (a : OpenMoved) : List Region :=
  scratchBlocks (tbOf g) (pdOf g) ++ a.taken ++ bl2058 g

/-- **`open`'s moved arguments** before they move: `eq` at frame byte `e`, the `AtInstance` at `i`,
each `Vec` in its header and its block. -/
def MovedAt (c : Call) (a : OpenMoved) (e i : Nat) (d : DataMem) : Prop :=
  VecEAt (fun p ↦ InRange (fa c e) 24 p ∨ InRegions [vecBlock a.eb] p) d (fa c e) a.eq.toList ∧
    WordAt d (fa c e) 8 a.eb.2 ∧ WordAt d (fa c (e + 8)) 8 a.eb.1.toNat ∧
    PairVecEAt (fun p ↦ InRange (fa c i) 72 p ∨ InRegions [pairBlock a.sb] p) d (fa c i)
      a.ai.sums.toList ∧
    WordAt d (fa c i) 8 a.sb.2 ∧ WordAt d (fa c (i + 8)) 8 a.sb.1.toNat ∧
    VecEAt (fun p ↦ InRange (fa c i) 72 p ∨ InRegions [vecBlock a.cb] p) d (fa c (i + 24))
      a.ai.committedWeights.toList ∧
    WordAt d (fa c (i + 24)) 8 a.cb.2 ∧ WordAt d (fa c (i + 32)) 8 a.cb.1.toNat ∧
    VecEAt (fun p ↦ InRange (fa c i) 72 p ∨ InRegions [vecBlock a.bb] p) d (fa c (i + 48))
      a.ai.blockWeights.toList ∧
    WordAt d (fa c (i + 48)) 8 a.bb.2 ∧ WordAt d (fa c (i + 56)) 8 a.bb.1.toNat

/-- **The model's script left to run** from the claim `cl` at step `i`: the layers left, then
`open`, complete the model's `prove`. -/
abbrev Whole (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (a : OpenMoved) (i : Nat) (cl : LeanVM.Protocol.Verifier.KeccakClaim) (sp : Sponge)
    (pf : List UInt8) : Prop :=
  Cont (pl c.w) (fun cl ↦ ProverAsm.Model.KeccakGkr.«open» (shM c) c.committed cl a.eq a.ai)
    (c.w.prove pl c.committed c.output) c.sp c.pf c.w.shape.depth i cl sp pf

/-- **The claim at `1032`** (`c1992`, `c1990`), ghosts `g`. -/
structure LoopA (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g30 : g 30 = BitVec.ofNat 64 c.w.shape.depth
  g31 : g 31 = BitVec.ofNat 64 c.w.shape.nLog
  le : (g 76).toNat ≤ c.w.shape.depth
  res : ∃ (cl : LeanVM.Protocol.Verifier.KeccakClaim) (a : OpenMoved)
    (lines : Nat → BitVec 64 × Nat) (pv : VecHdr) (σc : RtState) (sp : Sponge) (pf : List UInt8),
    RunT c lines (claimBlocks (lastPb g) (lastWb g) ++ loopRest g a) sp pf pv σc d ∧
    (∀ b ∈ claimBlocks (lastPb g) (lastWb g) ++ loopRest g a, 0 < b.2) ∧
    (claimBlocks (lastPb g) (lastWb g) ++ loopRest g a).Pairwise
      (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
    ClaimAt (ClaimR (fa c 1048) (lastPb g) (lastWb g)) d.dmem (fa c 1048) (lastPb g) (lastWb g)
      cl ∧
    ScratchAt d.dmem (fa c 256) (tbOf g) (pdOf g) ∧ MovedAt c a 512 360 d.dmem ∧
    Whole c pl a (g 76).toNat cl sp pf

/-- **`prove_layer`'s result at `576`** (`c2002`, `c2006`, `c2011`), the old claim's blocks `ob g`
still to free, ghosts `g`. -/
structure LoopB (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (ob : (Nat → BitVec 64) → List Region) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  g30 : g 30 = BitVec.ofNat 64 c.w.shape.depth
  g31 : g 31 = BitVec.ofNat 64 c.w.shape.nLog
  lt : (g 76).toNat < c.w.shape.depth
  res : ∃ (cl : LeanVM.Protocol.Verifier.KeccakClaim) (pb wb : BitVec 64 × Nat) (a : OpenMoved)
    (lines : Nat → BitVec 64 × Nat) (pv : VecHdr) (σc : RtState) (sp : Sponge) (pf : List UInt8),
    RunT c lines (ob g ++ (claimBlocks pb wb ++ loopRest g a)) sp pf pv σc d ∧
    (∀ b ∈ ob g ++ (claimBlocks pb wb ++ loopRest g a), 0 < b.2) ∧
    (ob g ++ (claimBlocks pb wb ++ loopRest g a)).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
    ClaimAt (ClaimR (fa c 592) pb wb) d.dmem (fa c 592) pb wb cl ∧
    ScratchAt d.dmem (fa c 256) (tbOf g) (pdOf g) ∧ MovedAt c a 512 360 d.dmem ∧
    Whole c pl a ((g 76).toNat + 1) cl sp pf

end

/-! ## Bytes kept -/

public section

variable [Kraken.Labels] {c : Call} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState}

omit [Kraken.Labels] in
theorem frameP_of {o n : Nat} (ho : 16 ≤ o) (hon : o + n ≤ 2008) {p : BitVec 64}
    (hp : InRange (fa c o) n p) : FrameP c p := ⟨o, n, ho, hon, hp⟩

variable (he : Entry c)
include he

/-- A frame piece's byte is on the entry's stack, `16` bytes or more above the frame's base. -/
theorem frameP_bytes {p : BitVec 64} (hp : FrameP c p) :
    scratchRet c.m0 c.n p ∧ c.base.toNat + 16 ≤ p.toNat ∧ p.toNat < c.base.toNat + 2016 := by
  obtain ⟨o, n, ho, hon, hin⟩ := hp
  exact he.framePiece_bytes (r := (fa c o, n)) ⟨o, ho, hon, rfl⟩ hin

/-- **A byte of the frame's pieces or of the run's blocks across a call** from the frame (RSP
`2000` below the entry's) that changed memory only in the runtime's, on its stack, in `G` and
where it was unmapped: kept unless in `G`. -/
theorem RunT.callKeep {d1 : MachineData} (h : RunT c lines bl sp pf pv σc d1)
    (hr : rspOf d1 = rspOf c.m0 - BitVec.ofNat 64 2000) {G : BitVec 64 → Prop}
    {d2 : MachineData}
    (hs : SameOutside d1.dmem d2.dmem
      (fun p ↦ σc.own p ∨ scratch d1 c.S p ∨ G p ∨ (d1.dmem.get? p).isNone))
    {p : BitVec 64} (hp : FrameP c p ∨ InRegions bl p) (hG : ¬G p) :
    d2.dmem.get? p = d1.dmem.get? p := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hla := h.frame.2.2.1
  refine hs p fun hx ↦ ?_
  rcases hp with hf | ⟨b, hb, hin⟩
  · obtain ⟨hst, hlo, hhi⟩ := frameP_bytes he hf
    rcases hx with hx | hx | hx | hx
    · exact he.prov_off (h.born (.inl hx)) hst
    · have hrd : (rspOf d1).toNat = (rspOf c.m0).toNat - 2000 := by
        rw [hr, NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)] at hx
      omega
    · exact hG hx
    · exact not_isNone_of_isSome (he.stack_mapped hst)
        (ProverX64V3Clmul.KeccakGkr.isNone_of_kept h.frame.1 hx)
  · have hbl := h.blocks b hb
    rcases hx with hx | hx | hx | hx
    · exact live_not_own hla hbl.1 hin hx
    · exact he.prov_off (hbl.2 p hin) (he.scratch_call hr hx)
    · exact hG hx
    · exact not_isNone_of_isSome (live_mapped hla hbl.1 hin) hx

omit he in
omit [Kraken.Labels] in
/-- **A claim held** in a piece of the frame and blocks of the run, their bytes kept. -/
theorem claimAt_held {F : BitVec 64 → Prop} {o : Nat} {pb wb : BitVec 64 × Nat}
    {cl : LeanVM.Protocol.Verifier.KeccakClaim} {d d' : DataMem}
    (h : ClaimAt (ClaimR (fa c o) pb wb) d (fa c o) pb wb cl)
    (hF : ∀ p, InRange (fa c o) 456 p → F p) (hbl : ∀ b ∈ claimBlocks pb wb, b ∈ bl)
    (hm : ∀ p, F p ∨ InRegions bl p → d'.get? p = d.get? p) :
    ClaimAt (ClaimR (fa c o) pb wb) d' (fa c o) pb wb cl := by
  have hk : ∀ p, ClaimR (fa c o) pb wb p → d'.get? p = d.get? p := fun p hp ↦ hm p (by
    rcases hp with hp | ⟨b, hb, hin⟩
    · exact .inl (hF p hp)
    · exact .inr ⟨b, hbl b hb, hin⟩)
  exact claimAt_move h (fun p hp ↦ ⟨hp, hk p hp⟩) fun i hi ↦
    hk _ (.inl (inRange_of_lt _ (by omega)))

omit he in
omit [Kraken.Labels] in
/-- The scratch held in the frame (`fa c 256`), its bytes kept. -/
theorem scratchAt_held {tb pb : BitVec 64 × Nat} {d d' : DataMem}
    (h : ScratchAt d (fa c 256) tb pb)
    (hm : ∀ p, InRange (fa c 256) 48 p → d'.get? p = d.get? p) : ScratchAt d' (fa c 256) tb pb := by
  have hw : ∀ (o : Nat), o + 8 ≤ 48 → ∀ i < 8,
      d'.get? (fa c 256 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        d.get? (fa c 256 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o ho i hi ↦ by
    rw [add_add_ofNat, add_add_ofNat]
    exact hm _ (by rw [← add_add_ofNat]; exact inRange_of_lt _ (by omega))
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h0.of_agree fun i hi ↦ ?_, h1.of_agree (hw 8 (by norm_num)),
    h2.of_agree (hw 16 (by norm_num)), h3.of_agree (hw 24 (by norm_num)),
    h4.of_agree (hw 32 (by norm_num)), h5.of_agree (hw 40 (by norm_num)), h6, h7⟩
  simpa using hw 0 (by norm_num) i hi

omit he in
omit [Kraken.Labels] in
/-- `open`'s moved arguments held in the frame (`eq` at `e`, the `AtInstance` at `i`) and the
run's blocks, their bytes kept. -/
theorem movedAt_held {F : BitVec 64 → Prop} {a : OpenMoved} {e i : Nat} {d d' : DataMem}
    (h : MovedAt c a e i d)
    (hFe : ∀ p, InRange (fa c e) 24 p → F p) (hFi : ∀ p, InRange (fa c i) 72 p → F p)
    (hbl : ∀ b ∈ a.taken, b ∈ bl)
    (hm : ∀ p, F p ∨ InRegions bl p → d'.get? p = d.get? p) : MovedAt c a e i d' := by
  have hv : ∀ (o n : Nat), (∀ p, InRange (fa c o) n p → F p) → ∀ x ∈ a.taken, ∀ p,
      InRange (fa c o) n p ∨ InRegions [x] p →
      (InRange (fa c o) n p ∨ InRegions [x] p) ∧ d'.get? p = d.get? p :=
    fun o n hF x hx p hp ↦ ⟨hp, hm p (by
      rcases hp with hp | ⟨b, hb, hin⟩
      · exact .inl (hF p hp)
      · rw [List.mem_singleton] at hb; subst hb; exact .inr ⟨_, hbl _ hx, hin⟩)⟩
  have hfa : ∀ o j, fa c o + BitVec.ofNat 64 j = fa c (o + j) := fun o j ↦ add_add_ofNat _ _ _
  have hw : ∀ (o n k v : Nat), (∀ p, InRange (fa c o) n p → F p) → k + 8 ≤ n →
      WordAt d (fa c (o + k)) 8 v → WordAt d' (fa c (o + k)) 8 v := fun o n k v hF hk hw ↦
    hw.of_agree fun j hj ↦ hm _ (.inl (hF _ (by
      rw [hfa, show o + k + j = o + (k + j) by omega, ← hfa]
      exact inRange_of_lt _ (by omega))))
  have hT : ∀ x, x ∈ a.taken ↔ x = vecBlock a.eb ∨ x = pairBlock a.sb ∨ x = vecBlock a.cb ∨
      x = vecBlock a.bb := fun x ↦ by simp [OpenMoved.taken]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨vecEAt_move h1 (hv e 24 hFe _ ((hT _).2 (.inl rfl))),
    hw e 24 0 _ hFe (by omega) h2, hw e 24 8 _ hFe (by omega) h3,
    pairVecEAt_move h4 (hv i 72 hFi _ ((hT _).2 (.inr (.inl rfl)))),
    hw i 72 0 _ hFi (by omega) h5, hw i 72 8 _ hFi (by omega) h6,
    vecEAt_move h7 (hv i 72 hFi _ ((hT _).2 (.inr (.inr (.inl rfl))))),
    hw i 72 24 _ hFi (by omega) h8, hw i 72 32 _ hFi (by omega) h9,
    vecEAt_move h10 (hv i 72 hFi _ ((hT _).2 (.inr (.inr (.inr rfl))))),
    hw i 72 48 _ hFi (by omega) h11, hw i 72 56 _ hFi (by omega) h12⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
