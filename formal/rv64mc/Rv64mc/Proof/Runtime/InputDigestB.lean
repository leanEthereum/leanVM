/-
  Rv64mc.Proof.Runtime.InputDigestB

  `Input::digest`'s second contract toward `MainSpecB`: with at least four words left in the reader's slice it does
  not abort (`InputDigestSpecB`). The proof is `InputDigestT.totalB`'s over `Input::word`'s no-abort contract
  (`InputWordB.InputWordSpecB`), whose nonempty slice at each of the four calls comes from the length carried down
  by one per call (`lenNe`, `len_next`). It does not allocate: with its partial contract (`InputDigestSpecS`, which
  keeps every byte apart from the result, the reader and the stack, so `NEXT`'s doubleword) it returns with `NEXT`
  as at entry (`keepsNext`), budget `0`. For `main`, which calls it whether or not four words are left, `shortStop`
  joins this contract and the total one: the run ends at the abort only if fewer than four words were left
  (`DigestStop`), where `readDigest` fails too.

  ## Main definitions

  * `DigestPreB`, `InputDigestSpecB`, `PostW`, `DigestStop`

  ## Main results

  * `noAbort`, `withNext`, `keepsNext`, `shortStop`
-/

import Rv64mc.Proof.Runtime.InputDigestBT
import Rv64mc.Proof.Runtime.InputWordB
import Rv64mc.Proof.Runtime.MemcpyNextB
import Rv64mc.Spec.Runtime.InputStack

namespace Rv64mc.Proof.Runtime.InputDigestB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime
open Rv64mc.Proof.Runtime.InputDigestT
open Rv64mc.Proof.Runtime.InputWordB (WordPreB InputWordSpecB)
open Rv64mc.Gen.VerifierRv64.Input.Digest (Link tmpl)

/-- `Input::digest`'s no-abort precondition: `InputDigestBSpecT`'s, and at least four words in the reader's slice. -/
def DigestPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  (DigestPreT env regs m ∧ ReaderB env (regs .x11) m) ∧ 4 ≤ (m.getMem (inputLenAt (regs .x11))).toNat

/-- **`Input::digest` with no abort**: `InputDigestBSpecT`'s contract with no stopping set, under `DigestPreB`. -/
def InputDigestSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (DigestPreB env) (fun regs _ _ m' => ReaderB env (regs .x11) m') DigestOut

variable {env : Env}

/-- A slice of at least `k + 1` words is not empty. -/
theorem lenNe {a : Word} {m : MachineState} {k : Nat} (h : k + 1 ≤ (m.getMem (inputLenAt a)).toNat) :
    m.getMem (inputLenAt a) ≠ 0 :=
  fun h0 => by rw [h0] at h; simp at h

/-- **A word read takes one word off the slice.** -/
theorem len_next {a : Word} {m m' : MachineState} {r' : Reg → Word} {k : Nat}
    (h : k + 1 ≤ (m.getMem (inputLenAt a)).toNat) (hp : WordPost (fun _ => a) m r' m') :
    k ≤ (m'.getMem (inputLenAt a)).toNat := by
  obtain ⟨-, -, -, hn⟩ := hp
  change m'.getMem (inputLenAt a) = m.getMem (inputLenAt a) - 1 at hn
  rw [hn, BitVec.toNat_sub]
  have := (m.getMem (inputLenAt a)).isLt
  norm_num
  omega

/-- The slice's length bound in a memory that agrees on the length word. -/
theorem len_of_eq {a : Word} {m M : MachineState} {k : Nat} (h : k ≤ (m.getMem (inputLenAt a)).toNat)
    (hl : M.getMem (inputLenAt a) = m.getMem (inputLenAt a)) : k ≤ (M.getMem (inputLenAt a)).toNat :=
  hl ▸ h

set_option rv_sym.heap true in
/-- **`Input::digest` does not abort with four words left**: `totalB`'s proof over `Input::word`'s no-abort
    contract, the slice's length carried across each call by `len_next`. -/
theorem noAbort (L : Link) (p : Lprog (Op Reg) Reg) (i : Nat) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needW : Nat} (hnW : 48 + needW ≤ need) (hw : InputWordSpecB env p L.word.idx needW) :
    InputDigestSpecB env p i need := by
  rv_autoT hp stop [48] with [hL] using [hw]
  all_goals
    have hR : ReaderB env (regs .x11) m :=
      ⟨⟨⟨hpre_19, hpre_20⟩, hpre_21, hpre_22, hpre_23⟩, hpre_24, hpre_25, hpre_26⟩
    have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
    rw [hpre_2] at hpre_13
    have hib : Layouts.Input.byteSize = 16 := rfl
    have hP := fun (M' : MachineState) (v1 v2 v3 v4 v5 v6 : Word) =>
      rd6 (M := M') (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := v6)
        (o := Layouts.Input.f0 + Layouts.SliceE.ptr) hpre_13 (by omega) (by omega) (by decide)
    have hL' := fun (M' : MachineState) (v1 v2 v3 v4 v5 v6 : Word) =>
      rd6 (M := M') (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := v6)
        (o := Layouts.Input.f0 + Layouts.SliceE.len) hpre_13 (by omega) (by omega) (by decide)
  -- `Input::word`'s precondition at each call: the reader and its length through the prologue and each call
  · exact (hR.of_eq (hP _ _ _ _ _ _ _) (hL' _ _ _ _ _ _ _)).1.2.2.2
  · exact lenNe (len_of_eq (k := 3 + 1) hpre_27 (hL' _ _ _ _ _ _ _))
  · exact (ReaderB.next (hR.of_eq (hP _ _ _ _ _ _ _) (hL' _ _ _ _ _ _ _)) hret1_16).1.2.2.2
  · exact lenNe (k := 2) (len_next (len_of_eq (k := 3 + 1) hpre_27 (hL' _ _ _ _ _ _ _)) hret1_16)
  · exact (ReaderB.next (ReaderB.next (hR.of_eq (hP _ _ _ _ _ _ _) (hL' _ _ _ _ _ _ _)) hret1_16)
      hret2_16).1.2.2.2
  · exact lenNe (k := 1) (len_next (len_next (len_of_eq (k := 3 + 1) hpre_27 (hL' _ _ _ _ _ _ _)) hret1_16)
      hret2_16)
  · exact (ReaderB.next (ReaderB.next (ReaderB.next (hR.of_eq (hP _ _ _ _ _ _ _) (hL' _ _ _ _ _ _ _)) hret1_16)
      hret2_16) hret3_16).1.2.2.2
  · exact lenNe (k := 0) (len_next (len_next (len_next (len_of_eq (k := 3 + 1) hpre_27 (hL' _ _ _ _ _ _ _)) hret1_16)
      hret2_16) hret3_16)
  -- the stores
  · rw [hpre_2] at hpre_8
    have hx : top.toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 16 < 2 ^ 64 := ⟨hpre_13, by omega⟩
    refine storesB L p i hp hk hpre_29 ⟨hpre_12, hpre_8, hpre_10, hpre_28, hlim⟩ _ _ rfl (by rv_closeT)
      ⟨by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT, by rv_closeT⟩
      ⟨call_ok (call_ok (call_ok (call_ok ?m0 hlim hx rfl hret1_14 keep1_1 hret1_17 hret1_15) hlim hx rfl hret2_14
        keep2_1 hret2_17 hret2_15) hlim hx rfl hret3_14 keep3_1 hret3_17 hret3_15) hlim hx rfl hret4_14 keep4_1
        hret4_17 hret4_15,
       ReaderB.next (ReaderB.next (ReaderB.next (ReaderB.next (hR.of_eq (hP _ _ _ _ _ _ _) (hL' _ _ _ _ _ _ _))
        hret1_16) hret2_16) hret3_16) hret4_16⟩
    case m0 => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT

/-- `Input::digest`'s postcondition with its partial one and `NEXT` kept (budget `0`). -/
def PostW (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  (ReaderB env (regs .x11) m' ∧ InputDigestPostS env regs m r' m') ∧ (env.next m').toNat ≤ (env.next m).toNat + 0

/-- Where `Input::digest` may end the run: `a0 = 2`, and fewer than four words were left in the reader's slice. -/
def DigestStop (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (_m' : MachineState) : Prop :=
  r' .x10 = 2 ∧ (m.getMem (inputLenAt (regs .x11))).toNat < 4

variable {p : Lprog (Op Reg) Reg} {i need : Nat}

/-- **A contract of `Input::digest` keeps `NEXT`**, with its partial postcondition: `InputDigestPostS` keeps every
    byte apart from the result, the reader and the stack, and `NEXT`'s eight bytes lie below the stack's limit. -/
theorem withNext {Pre : (Reg → Word) → MachineState → Prop}
    {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (h : HoldsT env p i need Pre (fun regs _ _ m' => ReaderB env (regs .x11) m') DigestOut Stop)
    (hs : InputDigestSpecS env p i need) (hpre : ∀ regs m, Pre regs m → DigestPreT env regs m) :
    HoldsT env p i need Pre (PostW env) DigestOut Stop := by
  have h1 : HoldsT env p i need Pre
      (fun regs m r' m' => ReaderB env (regs .x11) m' ∧ InputDigestPostS env regs m r' m') DigestOut Stop :=
    Isa.TContract.mono (h.of_holds hs)
      (fun _ _ regs m ⟨⟨he, hst, hS, hnx, hp, hal⟩, hw⟩ =>
        ⟨⟨he, hst, hS, hnx, ⟨hp, (hpre regs m hp).1, (hpre regs m hp).2.2.1⟩, hal⟩, hw⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  refine Isa.TContract.mono h1.with_pre (fun _ _ _ _ h => h)
    (fun _ _ regs m _ _ _ ⟨⟨ha, hf, hS, ⟨⟨_, top, ⟨⟨⟨_, ht⟩, hst, _, _, hp, _⟩, hw⟩⟩, hq⟩⟩, hc⟩ =>
      ⟨⟨ha, hf, hS, hq, Nat.le_of_eq ?_⟩, hc⟩) fun _ _ _ _ _ _ _ h => h
  have hlay := env.layout
  have hd := hpre regs m hp
  have hsp := hd.1.2.2.1
  have hx11 := hd.1.1
  rw [ht] at hsp
  rw [Nat.add_zero]
  refine congrArg BitVec.toNat (getMem_eq_of_bytes hw.nextAddr_aligned fun k hk => ?_)
  have e : (env.nextAddr + BitVec.ofNat 64 k).toNat = env.nextAddr.toNat + k := toNat_add_ofNat (by omega)
  refine hq.2.2.2.2.2 _ (fun hr => ?_) (fun hr => ?_) (.inl (by omega)) <;> (unfold InRange at hr; omega)

/-- **`Input::digest` aborts only short of four words**: its total contract (`InputDigestBSpecT`) where fewer are
    left, `noAbort`'s where four are, both with `NEXT` kept and the partial postcondition. -/
theorem shortStop (ht : InputDigestBSpecT env p i need) (hb : InputDigestSpecB env p i need)
    (hs : InputDigestSpecS env p i need) :
    HoldsT env p i need (fun regs m => DigestPreT env regs m ∧ ReaderB env (regs .x11) m) (PostW env) DigestOut
      DigestStop := by
  intro Q ret top rest regs m ⟨⟨he, hst, hS, hnx, hp, hal⟩, hw⟩ hstop hk
  by_cases h4 : 4 ≤ (m.getMem (inputLenAt (regs .x11))).toNat
  · exact withNext hb hs (fun _ _ h => h.1.1) Q ret top rest regs m ⟨⟨he, hst, hS, hnx, ⟨hp, h4⟩, hal⟩, hw⟩
      (fun _ _ _ _ h => h.elim) hk
  · exact withNext ht hs (fun _ _ h => h.1) Q ret top rest regs m ⟨⟨he, hst, hS, hnx, hp, hal⟩, hw⟩
      (fun fr st r' m' ha hacc => hstop fr st r' m' ⟨ha, by omega⟩ hacc) hk

/-- **`Input::digest` keeps `NEXT`** (budget `0`) with no abort, with its partial postcondition. -/
theorem keepsNext (h : InputDigestSpecB env p i need) (hs : InputDigestSpecS env p i need) :
    HoldsT env p i need (DigestPreB env) (PostW env) DigestOut :=
  withNext h hs fun _ _ h => h.1.1

end Rv64mc.Proof.Runtime.InputDigestB

/-- info: 'Rv64mc.Proof.Runtime.InputDigestB.noAbort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.InputDigestB.noAbort

/-- info: 'Rv64mc.Proof.Runtime.InputDigestB.keepsNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.InputDigestB.keepsNext

/-- info: 'Rv64mc.Proof.Runtime.InputDigestB.shortStop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.InputDigestB.shortStop
