/-
  Rv64mc.Proof.Bus.ColumnClaimW

  `verify_bus_balance`'s closure `|column, point, value| ColumnClaim { column, point: point.to_vec(), value }`
  builds the column claim `⟨column, point, value⟩` (`FnT`): from `ColumnClaimT.ClaimPreT` and the point's elements
  (`SliceArgs` of `pt`), it ends with `ColumnClaimT.ClaimPostT` and `Spec.Bus.ColumnClaimAt` of the claim whose
  column is `a1`, whose point is `pt` and whose value is the one with limbs `(a4, a5)`, or the run ends with `a0 = 2`;
  and so its windowed partial contract (`specW`, by `holds_abort_code`).

  The steps are `ColumnClaimT.total`'s, to a postcondition (`PostR`) that adds the copy's bytes (`memcpy`'s, kept by
  the five header stores) and the point's buffer below `NEXT` when it is empty; `post_of` turns them into
  `ColumnClaimAt` (`EBufW.of_copy`).

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`, `PostR`

  ## Main results

  * `total_raw`, `post_of`, `total`, `ofT`
-/

import Rv64mc.Proof.Bus.ColumnClaimT
import Rv64mc.Proof.Runtime.TryAllocateInZT
import Rv64mc.Proof.Runtime.EBufW
import Rv64mc.Core.HoldsOfHoldsTStop
import Rv64mc.Spec.Bus.Repr
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.Proof.Bus.ColumnClaimW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.TryAllocateInZT (getByte_setMem_apart)
open Rv64mc.Proof.Runtime.CloneT (toNat_add_neg next_setMem_win next_setMem_win0)
open Rv64mc.Proof.Bus.ColumnClaimT

/-- The claim the closure builds from its registers and the point `pt`. -/
def claimOf (pt : List E) (regs : Reg → Word) : ColumnClaim :=
  ⟨(regs .x11).toNat, pt, Model.ofLimbsW (regs .x14, regs .x15)⟩

/-- The precondition: `ClaimPreT` and the point's elements. -/
def PreF (env : Env) (pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  ClaimPreT env regs m ∧ SliceArgs EListAt m (regs .x12) (regs .x13) (pt.map Model.limbs)

/-- The postcondition: `ClaimPostT` and the claim `claimOf pt regs` at the slot. -/
def PostF (env : Env) (pt : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  ClaimPostT env regs m r' m' ∧ Spec.Bus.ColumnClaimAt env m' (regs .x10) (claimOf pt regs)

/-- **The closure's functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt, HoldsT env p i need (PreF env pt) (PostF env pt)
    (fun regs _ => InRange (regs .x10) Layouts.ColumnClaim.byteSize) AbortStop

/-- **The closure's windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt, HoldsW env p i need (PreF env pt) (PostF env pt)
    (fun regs _ => InRange (regs .x10) Layouts.ColumnClaim.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun pt => (h pt).holds_abort_code

/-- What the steps give: `ClaimPostT`, the point's buffer below `NEXT` when it is empty, and the point's bytes
    copied. -/
def PostR (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  ClaimPostT env regs m r' m' ∧ ((regs .x13).toNat = 0 → (vecPtr m' (regs .x10)).toNat ≤ (env.next m').toNat) ∧
    ∀ k, k < (regs .x13).toNat * 16 →
      m'.getByte (vecPtr m' (regs .x10) + BitVec.ofNat 64 k) = m.getByte (regs .x12 + BitVec.ofNat 64 k)

set_option rv_sym.heap true in
/-- The steps, `ColumnClaimT.total`'s, to `PostR`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Verifier.Bus.VerifyBusBalance.Closure0.Link)
    (hp : p[i]? = some (Gen.Verifier.Bus.VerifyBusBalance.Closure0.tmpl L)) (hL : L.WF p)
    {need needA needM needH : Nat} (hnA : 80 + needA ≤ need) (hnM : 80 + needM ≤ need) (hnH : 80 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) :
    HoldsT env p i need (ClaimPreT env) (PostR env)
      (fun regs _ => InRange (regs .x10) Layouts.ColumnClaim.byteSize) AbortStop := by
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp with [hL] using [hal', hcp, hhe]
  all_goals simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr,
    Layouts.ColumnClaim.byteSize, Layouts.ColumnClaim.value, Nat.reduceAdd] at *
  all_goals try rv_closeT
  all_goals
    have hl := env.layout
    have hEnd := hpre_12.heapEnd_le
    have hge := hpre_12.next_ge
    have hn0 : (regs .x13).toNat ≠ 0 := fun h => by
      first | exact hc_1 (BitVec.eq_of_toNat_eq h) | exact hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hq1, hq2, hq3⟩ := hpre_10.resolve_left hn0
    unfold Env.Live at hq2
    have hsh : (regs .x13 <<< 4).toNat = (regs .x13).toNat * 16 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by have := env.heapEnd.isLt; omega)]
    try rw [hsh] at hret1_18
    try rw [hsh] at hret3_17
    try rw [hsh]
  · omega
  · omega
  · intro _ b h1 h2
    unfold InRange at h1 h2
    omega
  · have hn2 := hret1_14.2.1
    exact .inr ⟨.inl ⟨by omega, by omega⟩, by unfold OffStack; omega,
      inWindow_iff.2 (.inl ⟨by omega, by omega⟩),
      by unfold OffStack; omega⟩
  pick_goal 3
  -- the bytes copied: the header's six stores apart, `memcpy`'s copy, the source kept by the prologue and `alloc`
  · intro k hk
    have hn2 := hret1_14.2.1
    have hx : (r1 .x10 + BitVec.ofNat 64 k).toNat = (r1 .x10).toNat + k := toNat_add_ofNat (by omega)
    have h8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have h16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have h24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
    have h32 : (regs .x10 + 32#64).toNat = (regs .x10).toNat + 32 := toNat_add_ofNat (by omega)
    have h40 : (regs .x10 + 40#64).toNat = (regs .x10).toNat + 40 := toNat_add_ofNat (by omega)
    have hslot : (regs .x10).toNat + 48 ≤ (r1 .x10).toNat ∨ (r1 .x10).toNat + k + 1 ≤ (regs .x10).toNat := by
      rcases hpre_6 with h | h
      · exact .inl (by omega)
      · exact .inr (by rw [hpre_2] at h; omega)
    rw [getByte_setMem_apart (by omega), getByte_setMem_apart (by omega), getByte_setMem_apart (by omega),
      getByte_setMem_apart (by omega), getByte_setMem_apart (by omega), getByte_setMem_apart (by omega),
      hret3_17 k (by omega)]
    have hs : (regs .x12 + BitVec.ofNat 64 k).toNat = (regs .x12).toNat + k := toNat_add_ofNat (by omega)
    have ha := toNat_alignToDword (regs .x12 + BitVec.ofNat 64 k)
    have hsv : ∀ c : Word, (top + c).toNat + 8 ≤ top.toNat → top.toNat ≤ (top + c).toNat + 80 →
        top + c ≠ alignToDword (regs .x12 + BitVec.ofNat 64 k) := fun c h1 h2 he => by
      have := congrArg BitVec.toNat he
      omega
    have ht8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_add_neg rfl (by omega)
    have ht16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_add_neg rfl (by omega)
    have ht24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_add_neg rfl (by omega)
    have ht32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_add_neg rfl (by omega)
    have ht40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_add_neg rfl (by omega)
    have ht48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_add_neg rfl (by omega)
    have ht56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_add_neg rfl (by omega)
    have ht64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_add_neg rfl (by omega)
    have ht72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_add_neg rfl (by omega)
    have ht80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_add_neg rfl (by omega)
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega),
      Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega),
      Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]
      at keep1_2
    refine (getByte_congr (keep1_2 _ (by omega))).trans ?_
    rw [getByte_setMem_ne (hsv 18446744073709551544#64 (by rw [ht72]; omega) (by rw [ht72]; omega)),
      getByte_setMem_ne (hsv 18446744073709551552#64 (by rw [ht64]; omega) (by rw [ht64]; omega)),
      getByte_setMem_ne (hsv 18446744073709551560#64 (by rw [ht56]; omega) (by rw [ht56]; omega)),
      getByte_setMem_ne (hsv 18446744073709551568#64 (by rw [ht48]; omega) (by rw [ht48]; omega)),
      getByte_setMem_ne (hsv 18446744073709551576#64 (by rw [ht40]; omega) (by rw [ht40]; omega)),
      getByte_setMem_ne (hsv 18446744073709551584#64 (by rw [ht32]; omega) (by rw [ht32]; omega)),
      getByte_setMem_ne (hsv 18446744073709551592#64 (by rw [ht24]; omega) (by rw [ht24]; omega)),
      getByte_setMem_ne (hsv 18446744073709551600#64 (by rw [ht16]; omega) (by rw [ht16]; omega)),
      getByte_setMem_ne (hsv 18446744073709551608#64 (by rw [ht8]; omega) (by rw [ht8]; omega))]
  all_goals
    have hW : InWin env (regs .x10) 48 := hpre_8
    try unfold Env.Live
    try unfold Env.Fresh
    rw [next_setMem_win hW (o := 40) (by decide), next_setMem_win hW (o := 32) (by decide),
      next_setMem_win hW (o := 24) (by decide), next_setMem_win hW (o := 16) (by decide),
      next_setMem_win hW (o := 8) (by decide), next_setMem_win0 hW (by decide)]
    have hn3 := hret3_14.1
  · exact .inr ⟨by omega, by omega, hret1_17⟩
  · exact .inr ⟨by omega, by omega⟩

/-- **The claim at the slot**, from what the steps give and the point's elements. -/
theorem post_of {env : Env} {regs r' : Reg → Word} {m m' : MachineState} {pt : List E}
    (hpre : ClaimPreT env regs m) (hs : SliceArgs EListAt m (regs .x12) (regs .x13) (pt.map Model.limbs))
    (h : PostR env regs m r' m') : Spec.Bus.ColumnClaimAt env m' (regs .x10) (claimOf pt regs) := by
  obtain ⟨⟨hV, hlen, hfr, hcol, hv0, hv1⟩, h0, hb⟩ := h
  obtain ⟨-, -, -, hbuf⟩ := hpre
  obtain ⟨hn, he⟩ := hs
  have hel := he.1
  simp only [List.length_map, Layouts.E.byteSize] at hel
  have hpl : (regs .x13).toNat = pt.length := by
    rw [hn, List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨-, ⟨-, -, hB, hc63⟩, hle⟩ := hV
  have e0 : regs .x10 + BitVec.ofNat 64 Layouts.ColumnClaim.point = regs .x10 := by
    simp only [Layouts.ColumnClaim.point, BitVec.add_zero]
  have hcap : vecCap m' (regs .x10) = m'.getMem (rvCapAt (regs .x10)) := by
    simp only [vecCap, rvCapAt, Layouts.Vec.cap, Layouts.RawVecInner.cap]
  have hptr : vecPtr m' (regs .x10) = m'.getMem (rvPtrAt (regs .x10)) := by
    simp only [vecPtr, rvPtrAt, Layouts.Vec.ptr, Layouts.RawVecInner.ptr]
  rw [← hcap, ← hptr] at hB
  rw [← hcap] at hc63
  rw [hlen, hpl] at hle
  refine ⟨by rw [hcol]; simp [claimOf], BitVec.isLt _, ⟨(vecCap m' (regs .x10)).toNat, ?_⟩, ?_, ?_⟩
  · rw [e0]
    simp only [claimOf]
    refine ⟨rfl, by simp, by rw [hlen, hn], by simp; omega, by omega, ?_⟩
    rcases Nat.eq_zero_or_pos pt.length with hz | hz
    · rw [List.eq_nil_of_length_eq_zero hz]
      exact EBufW.nil (BitVec.isLt _)
    · rcases hB with hB | ⟨-, hlv, hal⟩
      · omega
      · unfold Env.Live at hlv
        have hs8 := (hbuf.resolve_left (by omega)).2.2
        refine EBufW.of_copy he hal hs8 (by simp only [List.length_map]; omega) fun k hk => hb k ?_
        simp only [List.length_map] at hk
        omega
  · rw [e0]
    unfold Env.Live
    rcases Nat.eq_zero_or_pos pt.length with hz | hz
    · simp only [claimOf, hz, Nat.mul_zero, Nat.add_zero]
      exact h0 (by omega)
    · rcases hfr with hf | ⟨-, hf⟩
      · omega
      · simp only [claimOf, Layouts.E.byteSize]; rw [← hpl]; omega
  · simp only [claimOf, Model.limbs_ofLimbsW]
    refine ⟨?_, ?_⟩
    · simpa only [Layouts.E.c0, Layouts.ColumnClaim.value, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hv0
    · rw [BitVec.add_assoc]
      simpa only [Layouts.E.c1, Layouts.ColumnClaim.value, Nat.reduceAdd, BitVec.ofNat_eq_ofNat,
        BitVec.reduceAdd] using hv1

/-- **The closure builds the column claim**, from `total_raw` and `post_of`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Verifier.Bus.VerifyBusBalance.Closure0.Link)
    (hp : p[i]? = some (Gen.Verifier.Bus.VerifyBusBalance.Closure0.tmpl L)) (hL : L.WF p)
    {need needA needM needH : Nat} (hnA : 80 + needA ≤ need) (hnM : 80 + needM ≤ need) (hnH : 80 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hhe : Aborts env p L.handleError.idx needH) : FnT env p i need := fun _ =>
  Isa.TContract.mono (total_raw env p i L hp hL hnA hnM hnH hal hcp hhe)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, h5, h6⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, h5.1, h6⟩, hw⟩)
    (fun _ _ _ _ _ _ ⟨⟨_, _, _, _, hP, _⟩, _⟩ ⟨⟨ha, hf, hs, hq⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, hq.1, post_of hP.1 hP.2 hq⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Bus.ColumnClaimW

/-- info: 'Rv64mc.Proof.Bus.ColumnClaimW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.ColumnClaimW.total
