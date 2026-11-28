import Rv64mc.Proof.Transcript.SpongeNewT
import Rv64mc.Proof.Bridge.KeccakFW

namespace Rv64mc.Proof.Transcript.SpongeNewF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.SpongeNewT
open Rv64mc.Gen.Verifier.Transcript.Sponge.New (Link tmpl)

/-- `Digest::words`' postcondition at the digest its bytes hold. -/
def WordsPostB (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  WordsAt m' (regs .x10) (Model.digestWordsRust (bytesOf m (regs .x11) 32))

/-- **`Digest::words`' functional total contract** at the digest its bytes hold. -/
theorem wordsF {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Hash.DigestWordsT.specT env p i need) :
    HoldsT env p i need (WordsPreS env) WordsPostB Spec.Hash.DigestWords.Out :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨ho, ha, hap, hw, hi, hoff⟩, hal⟩, hW⟩ hstop hk =>
    h (bytesOf m (regs .x11) 32) Q ret top rest regs m
      ⟨⟨he, hs, hst, hn, ⟨⟨⟨by simp [bytesOf], ⟨by
        simp only [bytesOf, List.length_ofFn]; have := (inWindow_iff.1 hi); omega,
        fun k _ => by simp only [bytesOf, List.getElem_ofFn]⟩⟩, ho, ha, hap⟩, hw, hi, hoff⟩, hal⟩, hW⟩ hstop
      hk

/-- The functional total precondition: the total one and the partial one. -/
def PreF (env : Env) (iv pi : List (BitVec 8)) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ SpongeNew.Pre env iv pi regs m

/-- **The functional total contract of `Sponge::new`**, for every pair of digests. -/
def specF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ iv pi, HoldsT env p i need (PreF env iv pi) (SpongeNew.Post iv pi) (Spec.Whir.SretOut Layouts.Sponge.byteSize)

set_option rv_sym.heap true in
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needW needS needK needC : Nat} (hnW : 224 + needW ≤ need) (hnS : 224 + needS ≤ need)
    (hnK : 224 + needK ≤ need) (hnC : 224 + needC ≤ need)
    (hw : Hash.DigestWordsT.specT env p L.words.idx needW)
    (hset : Runtime.MemsetBytesT.MemsetSpecT env p L.memset.idx needS)
    (hkf : Bridge.KeccakFW.specT env p L.keccakF.idx needK)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC) : specF env p i need := by
  intro iv pi
  rv_autoT hp stop [42] with [hL, (by omega : env.stackLimit.toNat + 224 ≤ top.toNat), hpre_23.top_le,
    (by decide : (200#64).toNat = 200), (by decide : (136#64).toNat = 136), (by decide : (104#64).toNat = 104),
    (by decide : (32#64).toNat = 32)] using [wordsF hw, hset, hkf (Model.newLanes iv pi), hcp]
  all_goals (trace_state; sorry)

end Rv64mc.Proof.Transcript.SpongeNewF
