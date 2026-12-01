/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.InpVals

  What `verify_keccak`'s functional proof of the inputs (`InpSc` to `Inp`) carries and how it ends: the frame's
  words below `sp + 0x160` kept by a call writing at or above it (`Lo`, `lo_fk`), the claim and the committed outputs
  kept (`claimLo`, `outsK`), the committed outputs once their capacity is saved at `sp + 0x38` (`OutsAt2`), the
  contract's `Post` where the run fails and the result's first word holds `Err`'s `-1` (`post_none`, `finErr3`,
  `finErrLast`), and the segment count the code computes from the depth (`segW`).

  ## Main definitions

  * `Lo`, `OutsAt2`, `SlcW`

  ## Main results

  * `lo_fk`, `lo_set`, `muW_k3`, `claimLo`, `outsK`, `outs2K`, `outs2_of`, `post_none`, `finErr3`, `finErrLast`
  * `segW`, `hkT`, `storeK`, `fkW`, `elistK`, `SlcW.keep`, `slc_of_muW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.InpCalls

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **The frame's words below `sp + 0x160` kept.** -/
def Lo (top : Word) (M X : MachineState) : Prop :=
  ∀ b : Word, top.toNat ≤ b.toNat + 2544 → b.toNat + 2200 ≤ top.toNat → X.getMem b = M.getMem b

theorem Lo.refl {X : MachineState} : Lo top X X := fun _ _ _ => rfl

theorem Lo.trans {X Y : MachineState} (h1 : Lo top M X) (h2 : Lo top X Y) : Lo top M Y :=
  fun b hb1 hb2 => (h2 b hb1 hb2).trans (h1 b hb1 hb2)

/-- `Lo` from a call's `FK` for a slot at or above `sp + 0x160`. -/
theorem lo_fk {s : Word} {n : Nat} {X : MachineState} (hk : FK top s n M X)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hs : 18446744073709549424 ≤ s.toNat) : Lo top M X :=
  fun b h1 h2 => hk b (by omega) (by omega) (.inl (by omega))

/-- **A vector of `E`s at `a` kept** by the heap and its header's three words. -/
theorem muW_k3 {X : MachineState} {a : Word} {xs : List E} (h : MuW env M a xs) (hh : HeapKept env M X)
    (h0 : X.getMem a = M.getMem a) (h8 : X.getMem (a + 8#64) = M.getMem (a + 8#64))
    (h16 : X.getMem (a + 16#64) = M.getMem (a + 16#64)) : MuW env X a xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  refine ⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, hv.elems.keep fun b hb => hh.2 b ?_⟩, hh.live hl⟩
  · rw [Runtime.VecHdrT.vecPtr_eq, h8, ← Runtime.VecHdrT.vecPtr_eq]; exact hv.ptr_eq
  · rw [Runtime.VecHdrT.vecCap_eq, h0, ← Runtime.VecHdrT.vecCap_eq]; exact hv.cap_eq
  · rw [Runtime.VecHdrT.vecLen_eq, h16, ← Runtime.VecHdrT.vecLen_eq]; exact hv.len_eq
  · unfold Env.Live at hl; unfold InRange at hb
    simp only [List.length_map, Layouts.E.byteSize] at hl hb; omega

/-- `Lo` across a store at a frame word at or above `sp + 0x160`, or at or above `top`. -/
theorem lo_set {a v : Word} (ha : top.toNat ≤ a.toNat + 2192) : Lo top M (M.setMem a v) :=
  fun b _ h2 => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **The claim at `sp + 0xf0` kept** by the heap and `Lo`. -/
theorem claimLo {X : MachineState} {c : KeccakClaim} (h : ClaimAt env M (top + 18446744073709549312#64) c)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hh : HeapKept env M X) (hk : Lo top M X) :
    ClaimAt env X (top + 18446744073709549312#64) c := by
  have e : (top + 18446744073709549312#64).toNat = top.toNat - 2544 + 240 := by tn
  exact claimAtK h (by omega) hh fun b h1 h2 => hk b (by omega) (by omega)

/-- **The committed outputs kept** by the heap and `Lo`, `s0` and `s9` kept. -/
theorem outsK {X : MachineState} {o : Option (List E × E)} {R R' : Reg → Word} (h : OutsAt env top o R M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hh : HeapKept env M X) (hk : Lo top M X)
    (h8 : R' .x8 = R .x8) (h25 : R' .x25 = R .x25) : OutsAt env top o R' X := by
  have e1 : (top + 18446744073709549400#64).toNat = top.toNat - 2544 + 328 := by tn
  have e2 : (top + 18446744073709549144#64).toNat = top.toNat - 2544 + 72 := by tn
  unfold OutsAt at h ⊢
  rcases o with _ | ⟨pt, w⟩
  · exact h8.trans h
  · obtain ⟨hm, hc, hw1, hw2⟩ := h
    refine ⟨muW_k3 hm hh (hk _ (by omega) (by omega)) (hk _ (by tn) (by tn)) (hk _ (by tn) (by tn)), ?_,
      h25.trans hw1, ?_⟩
    · rw [h8, hc, hk _ (by omega) (by omega)]
    · rw [hk _ (by omega) (by omega)]; exact hw2

/-- The committed outputs from label 493 on: as `OutsAt`, the capacity (or the niche) saved at `sp + 0x38`. -/
def OutsAt2 (env : Env) (top : Word) (outputs : Option (List E × E)) (R : Reg → Word) (M : MachineState) : Prop :=
  match outputs with
  | none => M.getMem (top + 18446744073709549128#64) = 18446744073709551615#64
  | some (pt, w) => MuW env M (top + 18446744073709549400#64) pt ∧
      M.getMem (top + 18446744073709549128#64) = M.getMem (top + 18446744073709549400#64) ∧
      R .x25 = (Model.limbs w).1 ∧ M.getMem (top + 18446744073709549144#64) = (Model.limbs w).2

/-- **`OutsAt2` kept** by the heap and the frame's words from `sp + 0x38` to `sp + 0x160`, `s9` kept. -/
theorem outs2K {X : MachineState} {o : Option (List E × E)} {R R' : Reg → Word} (h : OutsAt2 env top o R M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hh : HeapKept env M X)
    (hk : ∀ b : Word, top.toNat ≤ b.toNat + 2488 → b.toNat + 2200 ≤ top.toNat → X.getMem b = M.getMem b)
    (h25 : R' .x25 = R .x25) : OutsAt2 env top o R' X := by
  have e1 : (top + 18446744073709549400#64).toNat = top.toNat - 2544 + 328 := by tn
  have e2 : (top + 18446744073709549144#64).toNat = top.toNat - 2544 + 72 := by tn
  have e3 : (top + 18446744073709549128#64).toNat = top.toNat - 2544 + 56 := by tn
  unfold OutsAt2 at h ⊢
  rcases o with _ | ⟨pt, w⟩
  · rw [hk _ (by omega) (by omega)]; exact h
  · obtain ⟨hm, hc, hw1, hw2⟩ := h
    refine ⟨muW_k3 hm hh (hk _ (by omega) (by omega)) (hk _ (by tn) (by tn)) (hk _ (by tn) (by tn)), ?_,
      h25.trans hw1, ?_⟩
    · rw [hk _ (by omega) (by omega), hk _ (by omega) (by omega)]; exact hc
    · rw [hk _ (by omega) (by omega)]; exact hw2

/-- **`OutsAt2` from `OutsAt`**: `s0` saved at `sp + 0x38`, the heap and the frame's words from `sp + 0x40` to
    `sp + 0x160` kept, `s9` kept. -/
theorem outs2_of {X : MachineState} {o : Option (List E × E)} {R R' : Reg → Word} (h : OutsAt env top o R M)
    (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hh : HeapKept env M X)
    (hk : ∀ b : Word, top.toNat ≤ b.toNat + 2480 → b.toNat + 2200 ≤ top.toNat → X.getMem b = M.getMem b)
    (h38 : X.getMem (top + 18446744073709549128#64) = R .x8) (h25 : R' .x25 = R .x25) :
    OutsAt2 env top o R' X := by
  have e1 : (top + 18446744073709549400#64).toNat = top.toNat - 2544 + 328 := by tn
  have e2 : (top + 18446744073709549144#64).toNat = top.toNat - 2544 + 72 := by tn
  unfold OutsAt at h; unfold OutsAt2
  rcases o with _ | ⟨pt, w⟩
  · rw [h38]; exact h
  · obtain ⟨hm, hc, hw1, hw2⟩ := h
    refine ⟨muW_k3 hm hh (hk _ (by omega) (by omega)) (hk _ (by tn) (by tn)) (hk _ (by tn) (by tn)), ?_,
      h25.trans hw1, ?_⟩
    · rw [h38, hc, hk _ (by omega) (by omega)]
    · rw [hk _ (by omega) (by omega)]; exact hw2

/-- **The contract's `Post` where the run fails**: the result's first word holds `Err`'s `-1`. -/
theorem post_none {t : Model.TState} {inst output : List E} {R : Reg → Word} {X : MachineState}
    (hr : (Model.verifyKeccakRust (shOf regs) inst output).run t = none)
    (h : X.getMem (regs .x10) = 18446744073709551615#64) :
    Spec.Keccak.VerifyKeccak.Post env t inst output regs m R X := by
  simp only [Spec.Keccak.VerifyKeccak.Post, hr, Layouts.ResultKeccakOpenings.tagOffset,
    Layouts.ResultKeccakOpenings.Err.tag, BitVec.add_zero]
  exact h

/-- **`Err`'s three words into the result** (`-1` first), where the run fails: `FInvW`. -/
theorem finErr3 {a : Word} {t : Model.TState} {inst output : List E} {R : Reg → Word} (ha : a = regs .x10)
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (h2 : R .x2 = top + 18446744073709549072#64)
    (hr : (Model.verifyKeccakRust (shOf regs) inst output).run t = none) (u v : Word) :
    FInvW env ret top regs m t inst output R
      (((M.setMem a 18446744073709551615#64).setMem (a + 8#64) u).setMem (a + 16#64) v) := by
  refine ⟨⟨h2, errA ha hB hC hlim u v⟩, post_none hr ?_⟩
  subst ha
  have hl := hC.wS.lt
  rw [rd_set (by rw [toNat_add_ofNat (by omega)]; omega), rd_set (by rw [toNat_add_ofNat (by omega)]; omega),
    MachineState.getMem_setMem_eq]

/-- **`-1` stored last into the result's first word**, where the run fails: `FInvW`. -/
theorem finErrLast {t : Model.TState} {inst output : List E} {R : Reg → Word}
    (hB : BaseM env ret top regs m M) (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (h2 : R .x2 = top + 18446744073709549072#64)
    (hr : (Model.verifyKeccakRust (shOf regs) inst output).run t = none) :
    FInvW env ret top regs m t inst output R (M.setMem (regs .x10) 18446744073709551615#64) :=
  ⟨⟨h2, VerifyKeccakT.tag_fin hB hC hlim⟩, post_none hr MachineState.getMem_setMem_eq⟩

/-- **The segment count the code computes from the depth**, a table of comparisons, as a word. -/
theorem segW {d : Word} (hd : d.toNat ≤ 12) (l : Nat) :
    BitVec.ofNat 64 (Model.KeccakShape.segments ⟨l, d.toNat⟩) = BitVec.ofNat 64 (segmentsT.getD d.toNat 0) := by
  rw [segments_table l d.toNat (by omega)]


theorem hkT {X Y : MachineState} (h1 : HeapKept env M X) (h2 : HeapKept env X Y) : HeapKept env M Y :=
  ⟨Nat.le_trans h1.1 h2.1, fun b hb => (h2.2 b (by have := h1.1; omega)).trans (h1.2 b hb)⟩

/-- **A store into the frame** keeps the heap and every word from `top` on. -/
theorem storeK {c v : Word} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat) (hc : 18446744073709549072 ≤ c.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    HeapKept env M (M.setMem (top + c) v) ∧
      ∀ b : Word, top.toNat ≤ b.toNat → (M.setMem (top + c) v).getMem b = M.getMem b := by
  have hlay := env.layout
  have := c.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
  refine ⟨⟨by rw [next_slot hlim hc], fun b hb => rd_set (by omega)⟩, fun b hb => rd_set (by omega)⟩

/-- **A word of the frame kept by `FK`** below the slot, its distance `d` from the top given. -/
theorem fkW {s : Word} {n d : Nat} {X : MachineState} (hk : FK top s n M X) (hs : s.toNat + d = 18446744073709551616)
    {b : Word} (h1 : top.toNat ≤ b.toNat + 2544) (h2 : b.toNat + 8 + d ≤ top.toNat) : X.getMem b = M.getMem b :=
  hk b (by omega) (by omega) (.inl (by omega))

/-- **A list of `E`s kept** by a memory agreeing on its words. -/
theorem elistK {X Y : MachineState} {a : Word} {es : List (Word × Word)} (h : EListAt X a es)
    (hk : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat + 8 ≤ a.toNat + 16 * es.length → Y.getMem b = X.getMem b) :
    EListAt Y a es := by
  have h1 := h.1
  simp only [Layouts.E.byteSize] at h1
  refine ⟨h.1, fun k hk' => ?_⟩
  have he := h.2 k hk'
  unfold EAt at he ⊢
  simp only [Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1] at he ⊢
  have e0 : (a + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0).toNat = a.toNat + 16 * k := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]; omega
  have e8 : (a + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8).toNat = a.toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  rw [hk _ (by omega) (by omega), hk _ (by omega) (by omega)]
  exact he

/-- **The slices** at `q`, `l` long, their vector's capacity `c`. -/
def SlcW (env : Env) (M : MachineState) (c q l : Word) (xs : List E) : Prop :=
  ∃ cap : Nat, c = BitVec.ofNat 64 cap ∧ xs.length ≤ cap ∧ cap < 2 ^ 63 ∧ SlW env M q l xs

theorem SlcW.keep {X : MachineState} {c q l : Word} {xs : List E} (h : SlcW env M c q l xs) (hh : HeapKept env M X) :
    SlcW env X c q l xs :=
  let ⟨cap, h1, h2, h3, h4⟩ := h
  ⟨cap, h1, h2, h3, h4.keep hh⟩

/-- **A vector's header words as `SlcW`.** -/
theorem slc_of_muW {a : Word} {xs : List E} (h : MuW env M a xs) :
    SlcW env M (M.getMem a) (M.getMem (a + 8#64)) (M.getMem (a + 16#64)) xs := by
  have hs := slW_of_muW h
  obtain ⟨q, cap, hv, -⟩ := h
  have h1 := hv.cap_eq
  rw [Runtime.VecHdrT.vecCap_eq] at h1
  exact ⟨cap, h1, by simpa only [List.length_map] using hv.len_le, hv.cap_lt, hs⟩

end Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.Lo.refl' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.Lo.refl

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.Lo.trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.Lo.trans

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.lo_fk' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.lo_fk

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.muW_k3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.muW_k3

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.lo_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.lo_set

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.claimLo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.claimLo

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.outsK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.outsK

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.outs2K' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.outs2K

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.outs2_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.outs2_of

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.post_none' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.post_none

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.finErr3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.finErr3

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.finErrLast' depends on axioms:
  [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.finErrLast

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.segW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.segW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.hkT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.hkT

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.storeK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.storeK

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.fkW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.fkW

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.elistK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.elistK

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.SlcW.keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.SlcW.keep

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.slc_of_muW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.slc_of_muW
