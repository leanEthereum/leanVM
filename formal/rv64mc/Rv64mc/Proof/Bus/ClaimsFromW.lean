/-
  Rv64mc.Proof.Bus.ClaimsFromW

  `<Vec<ColumnClaim> as From<[ColumnClaim; 2]>>::from` makes a vector of the array's two claims (`FnT`): from
  `ClaimsFromT.FromPreT`, the slot in the caller's frame, the array 8-byte aligned and holding the claims `c0`, `c1`
  (`Spec.Bus.ColumnClaimAt`), it ends with `ClaimsFromT.FromPostT` and a live `Vec` of `[c0, c1]`, or the run ends
  with `a0 = 2`; and so its windowed partial contract (`specW`, by `holds_abort_code`).

  No new steps: `ClaimsFromT.total`'s postcondition already states the copied bytes. A claim copied byte by byte, with
  the heap below `NEXT` kept, is the same claim at its new address (`claim_copy`): its column, its point's header and
  its value are copied words, and its point's elements are in the heap, which the call keeps (`HeapKept.of_frame`:
  the call writes only the slot, in the caller's frame, besides its stack and the fresh buffer).

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`

  ## Main results

  * `word_copy`, `claim_copy`, `post_of`, `total`, `ofT`
-/

import Rv64mc.Proof.Bus.ClaimsFromT
import Rv64mc.Core.HoldsOfHoldsTStop
import Rv64mc.Spec.Bus.Repr
import Rv64mc.Proof.Transcript.Bytes

namespace Rv64mc.Proof.Bus.ClaimsFromW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Spec.Transcript (HeapKept LiveVecAt ArrayAt)
open Rv64mc.Spec.Bus (ColumnClaimAt)
open Rv64mc.Proof.Bus.ClaimsFromT

/-- The precondition: `FromPreT`, the slot in the caller's frame, the array aligned and holding `c0`, `c1`. -/
def PreF (env : Env) (c0 c1 : ColumnClaim) (regs : Reg → Word) (m : MachineState) : Prop :=
  FromPreT env regs m ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x11).toNat % 8 = 0 ∧
    ArrayAt Layouts.ColumnClaim.byteSize (ColumnClaimAt env) m (regs .x11) [c0, c1]

/-- The postcondition: `FromPostT` and a live `Vec` of `[c0, c1]` at the slot. -/
def PostF (env : Env) (c0 c1 : ColumnClaim) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  FromPostT env regs m r' m' ∧
    LiveVecAt env Layouts.ColumnClaim.byteSize (ArrayAt Layouts.ColumnClaim.byteSize (ColumnClaimAt env)) m'
      (regs .x10) [c0, c1]

/-- **`from`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ c0 c1, HoldsT env p i need (PreF env c0 c1) (PostF env c0 c1) SretVecOut AbortStop

/-- **`from`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ c0 c1, HoldsW env p i need (PreF env c0 c1) (PostF env c0 c1) SretVecOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun c0 c1 => (h c0 c1).holds_abort_code

/-- A word of a block copied byte by byte, both ends aligned. -/
theorem word_copy {m m' : MachineState} {dst src : Word} {n : Nat}
    (hc : ∀ k, k < n → m'.getByte (dst + BitVec.ofNat 64 k) = m.getByte (src + BitVec.ofNat 64 k))
    (hd : dst.toNat % 8 = 0) (hs : src.toNat % 8 = 0) (hdn : dst.toNat + n < 2 ^ 64) (hsn : src.toNat + n < 2 ^ 64)
    {o : Nat} (ho : o + 8 ≤ n) (ho8 : o % 8 = 0) :
    m'.getMem (dst + BitVec.ofNat 64 o) = m.getMem (src + BitVec.ofNat 64 o) := by
  refine Proof.Transcript.getMem_of_bytes (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega) fun k hk => ?_
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hc _ (by omega)

/-- **A column claim copied byte by byte** to an aligned address, the heap below `NEXT` kept, is the same claim. -/
theorem claim_copy {env : Env} {m m' : MachineState} {dst src : Word} {c : ColumnClaim}
    (h : ColumnClaimAt env m src c) (hk : HeapKept env m m')
    (hc : ∀ k, k < 48 → m'.getByte (dst + BitVec.ofNat 64 k) = m.getByte (src + BitVec.ofNat 64 k))
    (hd : dst.toNat % 8 = 0) (hs : src.toNat % 8 = 0) (hdn : dst.toNat + 48 < 2 ^ 64) (hsn : src.toNat + 48 < 2 ^ 64) :
    ColumnClaimAt env m' dst c := by
  obtain ⟨hcol, hlt, ⟨cap, hv⟩, hlv, hv0, hv1⟩ := h
  have w : ∀ o, o + 8 ≤ 48 → o % 8 = 0 →
      m'.getMem (dst + BitVec.ofNat 64 o) = m.getMem (src + BitVec.ofNat 64 o) :=
    fun o ho ho8 => word_copy hc hd hs hdn hsn ho ho8
  have hp : vecPtr m' dst = vecPtr m src := by
    simpa only [vecPtr, Layouts.Vec.ptr] using w 8 (by decide) (by decide)
  have hcp : vecCap m' dst = vecCap m src := by
    simpa only [vecCap, Layouts.Vec.cap] using w 0 (by decide) (by decide)
  have hln : vecLen m' dst = vecLen m src := by
    simpa only [vecLen, Layouts.Vec.len] using w 16 (by decide) (by decide)
  unfold ColumnClaimAt
  simp only [Layouts.ColumnClaim.point, BitVec.add_zero] at hv hlv ⊢
  refine ⟨by rw [← hcol]; exact w 24 (by decide) (by decide), hlt, ⟨cap, ?_⟩, ?_, ?_, ?_⟩
  · rw [hp]
    exact ⟨hp, by rw [hcp]; exact hv.cap_eq, by rw [hln]; exact hv.len_eq, hv.len_le, hv.cap_lt,
      Spec.Transcript.keepEList hk hv.elems (by simpa using hlv)⟩
  · rw [hp]; unfold Env.Live at hlv ⊢; have := hk.1; omega
  · rw [← hv0]
    simpa only [Layouts.E.c0, Layouts.ColumnClaim.value, BitVec.add_zero] using w 32 (by decide) (by decide)
  · rw [← hv1]
    simp only [Layouts.E.c1, Layouts.ColumnClaim.value, BitVec.add_assoc]
    exact w 40 (by decide) (by decide)

/-- **The vector of the two claims**, from the call's frame and `FromPostT`'s bytes. -/
theorem post_of {env : Env} {top : Word} {regs r' : Reg → Word} {m m' : MachineState} {c0 c1 : ColumnClaim}
    (hpre : PreF env c0 c1 regs m) (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hF : env.Frame top (SretVecOut regs m) m m')
    (h : FromPostT env regs m r' m') :
    LiveVecAt env Layouts.ColumnClaim.byteSize (ArrayAt Layouts.ColumnClaim.byteSize (ColumnClaimAt env)) m'
      (regs .x10) [c0, c1] := by
  obtain ⟨⟨-, -, -, hw11, -⟩, hsp, hs8, hA⟩ := hpre
  obtain ⟨⟨-, ⟨-, -, hB, hc63⟩, hle⟩, hlen, hfr, hb⟩ := h
  have hlay := env.layout
  have hk : HeapKept env m m' := Spec.Transcript.HeapKept.of_frame hF hnx fun b hb => by
    unfold SretVecOut InRange at hb; rw [h2] at hsp; omega
  have hcap : vecCap m' (regs .x10) = m'.getMem (rvCapAt (regs .x10)) := by
    simp only [vecCap, rvCapAt, Layouts.Vec.cap, Layouts.RawVecInner.cap]
  have hptr : vecPtr m' (regs .x10) = m'.getMem (rvPtrAt (regs .x10)) := by
    simp only [vecPtr, rvPtrAt, Layouts.Vec.ptr, Layouts.RawVecInner.ptr]
  rw [← hcap, ← hptr] at hB
  rw [← hcap] at hc63
  rw [hlen] at hle
  simp only [show (2#64 : Word).toNat = 2 from rfl] at hle
  obtain ⟨-, hfr⟩ := hfr
  rcases hB with hB | ⟨-, -, hal⟩
  · omega
  have hw := hw11
  unfold MemsetT.InWin at hw
  refine ⟨vecPtr m' (regs .x10), (vecCap m' (regs .x10)).toNat,
    ⟨rfl, by simp, by rw [hlen]; rfl, by simp only [List.length_cons, List.length_nil]; omega, by omega, ?_⟩, ?_⟩
  · intro k hk'
    simp only [List.length_cons, List.length_nil] at hk'
    have hsrc := hA k (by simpa using hk')
    have hd : (vecPtr m' (regs .x10) + BitVec.ofNat 64 (48 * k)).toNat = (vecPtr m' (regs .x10)).toNat + 48 * k :=
      toNat_add_ofNat (by have := (env.next m').isLt; omega)
    have hs : (regs .x11 + BitVec.ofNat 64 (48 * k)).toNat = (regs .x11).toNat + 48 * k :=
      toNat_add_ofNat (by omega)
    refine claim_copy hsrc hk (fun j hj => ?_) (by rw [hd]; omega) (by rw [hs]; omega)
      (by rw [hd]; have := (env.next m').isLt; omega) (by rw [hs]; omega)
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb _ (by simp only [Layouts.ColumnClaim.byteSize] at hj ⊢; omega)
  · unfold Env.Live; simp only [List.length_cons, List.length_nil]; omega

/-- **`from` makes a vector of the array's claims**, from `ClaimsFromT.total` and `post_of`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From.Link)
    (hp : p[i]? = some (Gen.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From.tmpl L)) (hL : L.WF p)
    {need needA needM needP : Nat} (hnA : 32 + needA ≤ need) (hnM : 32 + needM ≤ need) (hnP : 32 + needP ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hpa : Aborts env p L.panicNounwindFmt.idx needP) : FnT env p i need := fun _ _ =>
  Isa.TContract.mono (ClaimsFromT.total env p i L hp hL hnA hnM hnP hal hcp hpa)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, h5.1, h6⟩, hw⟩)
    (fun _ _ _ _ _ _ ⟨⟨he, hst, _, hnx, hP, _⟩, _⟩ ⟨⟨ha, hf, hs, hq⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, hq, post_of hP he.2 (by omega) hnx hf hq⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Bus.ClaimsFromW

/-- info: 'Rv64mc.Proof.Bus.ClaimsFromW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.ClaimsFromW.total
