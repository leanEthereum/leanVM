/-
  Rv64mc.Proof.Keccak.VerifyLayerW.Loop

  The loop over the segments of `verify_layer`'s functional proof (`Proof/Keccak/VerifyLayerW`), `VerifyLayerT/Iota`'s
  parts re-run with values: the segment count from the depth (`p112W`, `Model.KeccakShape.segments` by `segments_val`
  and `seg_zero`), the loop's registers (`p174W`), its head (`l200W`), one segment's sum of round-constant bits
  through `ESumRcBitsW.SumFnT` (`l206W`) and its product with the segment's weight through `E::mul` (`l236W`), and
  the loop (`loopW`): at its exit `iota`, `Model.iotaRust`, in `s8`, `s7`.

  ## Main definitions

  * `shOf`, `eqsOf`, `G0W`, `J87W`, `LV`, `LVB`

  ## Main results

  * `p112W`, `p174W`, `l200W`, `l206W`, `l236W`, `loopW`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.Segs

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Model (KeccakShape)
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word read as before a call (`rd`, from `top - 720`) with no store since. -/
local macro "kept0 " rd:term : tactic =>
  `(tactic| (
    try simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact $rd:term _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)))

/-- The shape at the entry's registers. -/
abbrev shOf (regs : Reg → Word) : KeccakShape := ⟨(regs .x12).toNat, (regs .x13).toNat⟩

/-- The segments' weights at the entry's registers. -/
abbrev eqsOf (regs : Reg → Word) (c : KeccakClaim) : List E :=
  Model.eqKernelRust (c.point.drop (shOf regs).packBits)

/-- After the loop (instruction 130): `G0`, the values, `iota` in `s8`, `s7`. -/
def G0W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) (M : MachineState) : Prop :=
  G0 env ret top regs m R M ∧ (∃ pr t1, VI env top regs m M t c pr t1) ∧
    R .x24 = (Model.limbs (Model.iotaRust (shOf regs) (regs .x14).toNat c)).1 ∧
    R .x23 = (Model.limbs (Model.iotaRust (shOf regs) (regs .x14).toNat c)).2

/-- At the segment count's join (instruction 87): `J87`, the values, the count `s11` the shape's, the depth up to
    `24`. -/
def J87W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (c : KeccakClaim)
    (R : Reg → Word) (M : MachineState) : Prop :=
  J87 env ret top regs m R M ∧ (∃ pr t1, VI env top regs m M t c pr t1) ∧
    (R .x27).toNat = (shOf regs).segments ∧ (regs .x13).toNat ≤ 24

theorem iota_zero {regs : Reg → Word} {c : KeccakClaim} (h : (shOf regs).segments = 0) :
    Model.limbs (Model.iotaRust (shOf regs) (regs .x14).toNat c) = (0#64, 0#64) := by
  rw [← iotaAt_full _ _ _ (w := 0) (.inl (by omega)), iotaAt_zero, Model.limbs_zero]; rfl

/-- **A store into the frame apart from the value words keeps them**, `NEXT` below the heap's end. -/
theorem keepV_frame {env : Env} {top c v : Word} {M : MachineState} (hlim : env.stackLimit.toNat + 720 ≤ top.toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) (hc : 18446744073709550896 ≤ c.toNat)
    (h1 : c.toNat ≠ 2 ^ 64 - 704 ∧ c.toNat ≠ 2 ^ 64 - 696 ∧ c.toNat ≠ 2 ^ 64 - 672 ∧ c.toNat ≠ 2 ^ 64 - 664 ∧
      (c.toNat < 2 ^ 64 - 136 ∨ 2 ^ 64 - 112 ≤ c.toNat)) :
    KeepV top (env.next M).toNat M (M.setMem (top + c) v) := by
  have hlay := env.layout
  have := c.isLt
  have e : (top + c).toNat = top.toNat + c.toNat - 2 ^ 64 := by rw [BitVec.toNat_add]; omega
  exact keepV_store (by omega) (by omega) (by omega)

set_option rv_sym.heap true in
/-- **The segment count from the depth, with values** (instructions 56 to 86): to its join (87), the count the
    shape's, or past the loop (130) when the depth exceeds `24`, no segment and `iota` zero. -/
theorem p112W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hj : ∀ R M, J87W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ R M, G0W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (Kp top regs R ∧ BaseM env ret top regs m M ∧ ProdV env top M ∧ SegV env top M) ∧
      (∃ pr t1, VI env top regs m M t c pr t1) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hV, hS⟩, pr, t1, hVI⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hd64 := (regs .x13).isLt
  have b2 := base_slot' (a := top + 18446744073709550904#64) (v := regs .x11)
    (base_slot' (a := top + 18446744073709550928#64) (v := regs .x10) hB hC.tO hlim hnx (by tn) (by tn))
    hC.tO hlim hnx (by tn) (by tn)
  have hn2 : (env.next M).toNat ≤ (env.next ((M.setMem (top + 18446744073709550928#64) (regs .x10)).setMem
      (top + 18446744073709550904#64) (regs .x11))).toNat := by
    simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
  have hk : ∀ c : Word, c ≠ 18446744073709550928#64 → c ≠ 18446744073709550904#64 →
      ((M.setMem (top + 18446744073709550928#64) (regs .x10)).setMem (top + 18446744073709550904#64)
        (regs .x11)).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    rw [Transcript.getMem_setMem_off h2, Transcript.getMem_setMem_off h1]
  have hS1 : Saved1 top regs ((M.setMem (top + 18446744073709550928#64) (regs .x10)).setMem
      (top + 18446744073709550904#64) (regs .x11)) := by
    simp (disch := decide) only [Saved1, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_self]
  have hV' := vec_keep3 hV hn2 (hk _ (by decide) (by decide))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
  have hS' := vec_keep3 hS hn2 (hk _ (by decide) (by decide))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
  have hVI' := hVI.keep hB hV hC hlim hT hn2 (keepV_trans (keepV_frame hlim hnM (by decide) (by decide))
    (keepV_frame hlim (by rw [next_setMem_frame (by decide) hlim]; exact hnM) (by decide) (by decide))
    (by rw [next_setMem_frame (by decide) hlim]))
  have h21 := (hk 18446744073709551496#64 (by decide) (by decide)).symm
  rv_introT hR
  have hX := PLift.up (And.intro b2 (And.intro hV' (And.intro hS' (And.intro hS1 (And.intro hVI' h21)))))
  clear hB hV hS hVI b2 hn2 hk hS1 hV' hS' hVI' h21
  rv_symT hp stop [174, 260] with [hlim]
  all_goals obtain ⟨b2, hV', hS', hS1, hVI', h21⟩ := hX.down
  · refine hout _ _ ⟨⟨rfl, rfl, b2, hV', hS1⟩, ⟨pr, t1, hVI'⟩, ?_, ?_⟩ <;> simp only [Tactic.rf] <;>
      rw [iota_zero (seg_zero _ (by have := BitVec.lt_def.1 hc; simpa using this) hd64)]
  all_goals
    have hd24 : (regs .x13).toNat ≤ 24 := by have := BitVec.le_def.1 ‹regs .x13 ≤ 24#64›; simpa using this
    refine hj _ _ ⟨⟨rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; decide, h21, b2, hV', hS', hS1⟩, ⟨pr, t1, hVI'⟩,
      ?_, hd24⟩
    clear hj hout hX b2 hS1 hV' hS' hVI' hW hC hp hR_1 hR_2 hR_3 hR_4 hR_5 hR_6 hR_7 hc0 hs0 hT hal hlim
    simp only [BitVec.lt_def, BitVec.le_def, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
      Tactic.rf] at *
    rw [segments_val _ hd24]
    dsimp only [segTab, shOf]
    split_ifs <;> omega

/-- **The values at the loop's head** (instruction 100), `w` segments taken: the values, the depth up to `24`, the
    count of segments left `s11` with `w` the shape's, the cursor `s4` at weight `w`, the bytes left `s5`, the round
    constant's index `s6` for segment `w` (wrapping), `iota` after `w` segments in `s8`, `s7`. -/
def LV (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (c : KeccakClaim)
    (w : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (∃ pr t1, VI env top regs m M t c pr t1) ∧ (regs .x13).toNat ≤ 24 ∧ w ≤ (eqsOf regs c).length ∧
    w + (R .x27).toNat = (shOf regs).segments ∧
    R .x20 = M.getMem (top + 18446744073709551488#64) + BitVec.ofNat 64 (16 * w) ∧
    R .x21 = BitVec.ofNat 64 (16 * ((eqsOf regs c).length - w)) ∧
    R .x22 = BitVec.ofNat 64 ((regs .x13).toNat * (w + 1)) - regs .x14 - 1#64 ∧
    R .x24 = (Model.limbs (iotaAt (shOf regs) (regs .x14).toNat c w)).1 ∧
    R .x23 = (Model.limbs (iotaAt (shOf regs) (regs .x14).toNat c w)).2

/-- `SegW`'s length word and buffer: the length of the weights, `16` bytes each below `2 ^ 64`. -/
theorem segW_len {env : Env} {top : Word} {m M : MachineState} {c : KeccakClaim} {k : Nat}
    (h : SegW env top m M c k) :
    M.getMem (top + 18446744073709551496#64) = BitVec.ofNat 64 (Model.eqKernelRust (c.point.drop k)).length ∧
      (M.getMem (top + 18446744073709551488#64)).toNat + 16 * (Model.eqKernelRust (c.point.drop k)).length <
        2 ^ 64 ∧
      EListAt M (M.getMem (top + 18446744073709551488#64))
        ((Model.eqKernelRust (c.point.drop k)).map Model.limbs) := by
  obtain ⟨ptr, cap, hv, -⟩ := h
  have hp := hv.ptr_eq
  have hl := hv.len_eq
  rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at hp
  rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hl
  simp only [BitVec.reduceAdd, List.length_map] at hp hl
  have hb := hv.elems.1
  simp only [Layouts.E.byteSize, List.length_map] at hb
  rw [hp]
  exact ⟨hl, hb, hv.elems⟩

set_option rv_sym.heap true in
/-- **The loop's registers with values** (instructions 87 to 99): no segment taken, `iota` zero. -/
theorem p174W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hlim : env.stackLimit.toNat + 720 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hloop : ∀ R M, LInv env L ret top regs m (R .x27).toNat R M ∧ LV env top regs m t c 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J87W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h9, h22, hk, h21, hB, hV, hS, hS1⟩, ⟨pr, t1, hVI⟩, h27, hd24⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hsl := segSl_of_vec hS hB.1.1.2.1
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsl
  rw [← h21] at hsl
  obtain ⟨hlen, hlt, -⟩ := segW_len hVI.2.2.2.2.2
  rw [← h21] at hlen
  have hR := And.intro h2 (And.intro h18 (And.intro h9 h22))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hsl (And.intro hS1 hVI))))
  clear hB hV hS hsl hS1 hVI
  rv_symT hp stop [200] with [hlim]
  obtain ⟨hB, hV, hsl, hS1, hVI⟩ := hX.down
  refine hloop _ _ ⟨⟨rfl, rfl, rfl, rfl, rc_addr _ _ _, rfl, hk, hsl, hB, hV, hS1⟩, ⟨pr, t1, hVI⟩, hd24,
    Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Tactic.rf]
  · rw [Nat.zero_add]; exact h27
  · simp
  · dsimp only [eqsOf, shOf, KeccakShape.packBits]
    rw [hlen, Nat.sub_zero]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    omega
  · exact idx_init _ _
  · rw [iotaAt_zero, Model.limbs_zero]; rfl
  · rw [iotaAt_zero, Model.limbs_zero]; rfl

/-- The weights' bytes, `16` each, below `2 ^ 64`. -/
theorem lv_len {env : Env} {top : Word} {regs : Reg → Word} {m M : MachineState} {t : Model.TState}
    {c : KeccakClaim} (h : ∃ pr t1, VI env top regs m M t c pr t1) : 16 * (eqsOf regs c).length < 2 ^ 64 := by
  obtain ⟨pr, t1, hVI⟩ := h
  have := (segW_len hVI.2.2.2.2.2).2.1
  dsimp only [eqsOf, shOf, KeccakShape.packBits]
  omega

set_option rv_sym.heap true in
/-- **The loop's head with values** (instruction 100): no bytes left (130, every weight taken, so `iota` is
    `Model.iotaRust`), the round constant's index out of range (`panic_bounds_check`), or on (103). -/
theorem l200W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 720 + needP ≤ need)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {k w : Nat}
    (hout : ∀ R M, G0W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, LInvA env L ret top regs m k R M ∧ LV env top regs m t c w R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInv env L ret top regs m k R M ∧ LV env top regs m t c w R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hLV⟩
  obtain ⟨h2, h18, h9, h8, h19, hk, hk1, hsl, hB, hV, hS1⟩ := hI
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hR := And.intro h2 h18
  rv_introT hR
  have hX := PLift.up (And.intro hsl (And.intro hB (And.intro hV (And.intro hS1 hLV))))
  clear hsl hB hV hS1 hLV
  rv_symT hp stop [260, 206] with [hL, hlim] using [hpb]
  all_goals obtain ⟨hsl, hB, hV, hS1, hLV⟩ := hX.down
  · obtain ⟨hVI, -, hw, -, -, h21, -, h24, h23⟩ := hLV
    have h16 := lv_len hVI
    have hwl : (eqsOf regs c).length ≤ w := by
      rw [h21] at hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      omega
    refine hout _ _ ⟨⟨rfl, rfl, hB, hV, hS1⟩, hVI, ?_, ?_⟩ <;> simp only [Tactic.rf] <;>
      rw [← iotaAt_full _ _ _ (.inr hwl)]
    · exact h24
    · exact h23
  · exact hB.1.1.2.1
  · exact hok _ _ ⟨⟨⟨rfl, rfl, h9, h8, h19, hk, hk1, hsl, hB, hV, hS1⟩, hc_1, BitVec.le_def.1 hc⟩, hLV⟩

/-- Segment `w`'s sum of the claim's weights at the round constant's set bits. -/
def rcSum (shape : KeccakShape) (step : ℕ) (claim : KeccakClaim) (w : ℕ) : E :=
  Model.sumRust (((List.range 64).filter fun z ↦
    Model.bit64 (Model.keccakRCRust.getD (shape.depth * (w + 1) - step - 1) 0#64) z).map fun z ↦
      claim.weights.getD z 0)

/-- `E::sum` over a constant's set bits is the model's sum. -/
theorem bsum_eq (k : Word) (ws : List E) :
    Field.ESumRcBitsW.bsum k (ws.map Model.limbs) 0 64 =
      Model.limbs (Model.sumRust (((List.range 64).filter fun z ↦ Model.bit64 k z).map fun z ↦ ws.getD z 0)) := by
  simp only [Field.ESumRcBitsW.bsum, Field.ESumFilterW.fsum, limbs_sumRust, List.map_map, Nat.sub_zero,
    ← List.range_eq_range']
  congr 1
  refine List.map_congr_left fun z _ => ?_
  simp only [Function.comp_apply, getD_limbs]

/-- **The values after one segment's sum** (instruction 118), segment `w`: as `LV`'s, the cursor on, segment `w`'s
    weight in `s9`, `s10`, its sum `rcSum` in `a0`, `a1`. -/
def LVB (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (c : KeccakClaim)
    (w : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (∃ pr t1, VI env top regs m M t c pr t1) ∧ (regs .x13).toNat ≤ 24 ∧ w < (eqsOf regs c).length ∧
    w + 1 + (R .x27).toNat = (shOf regs).segments ∧
    R .x20 = M.getMem (top + 18446744073709551488#64) + BitVec.ofNat 64 (16 * (w + 1)) ∧
    R .x21 = BitVec.ofNat 64 (16 * ((eqsOf regs c).length - w)) ∧
    R .x22 = BitVec.ofNat 64 ((regs .x13).toNat * (w + 1)) - regs .x14 - 1#64 ∧
    R .x24 = (Model.limbs (iotaAt (shOf regs) (regs .x14).toNat c w)).1 ∧
    R .x23 = (Model.limbs (iotaAt (shOf regs) (regs .x14).toNat c w)).2 ∧
    R .x25 = (Model.limbs ((eqsOf regs c).getD w 0)).1 ∧ R .x26 = (Model.limbs ((eqsOf regs c).getD w 0)).2 ∧
    R .x10 = (Model.limbs (rcSum (shOf regs) (regs .x14).toNat c w)).1 ∧
    R .x11 = (Model.limbs (rcSum (shOf regs) (regs .x14).toNat c w)).2

set_option rv_sym.heap true in
/-- **One segment's sum with values** (instructions 103 to 117): the round constant, `KECCAK_RC` at the model's
    index (`idx_toNat`, `step < 2 ^ 63`), into the frame, segment `w`'s weight, and `E::sum` over the constant's bits
    of `claim.weights` through `ESumRcBitsW.SumFnT`. -/
theorem l206W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 720 + needR ≤ need)
    (hrs : Field.ESumRcBitsW.SumFnT env p L.sumMapFilterRangeUsizeVeHdfe1ff21.idx needR) (hd : RcTab env L)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x15) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hstep : (regs .x14).toNat < 2 ^ 63) {k w : Nat}
    (hok : ∀ R M, LInvB env L ret top regs m k R M ∧ LVB env top regs m t c w R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 236, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInvA env L ret top regs m k R M ∧ LV env top regs m t c w R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h18, h9, h8, h19, hk, hk1, hsl, hB, hV, hS1⟩, h21, h22⟩, hLV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  obtain ⟨wr, ar⟩ := rc_win hW hd (j := R .x22) (by omega)
  rw [← h19] at wr ar
  obtain ⟨⟨w0, a0⟩, ⟨w8, a8⟩⟩ := seg_dw hW hsl h21
  have hsl' := seg_step hsl h21
  have hCl := claim_keep hB hC (by omega)
  have hwt := tabW_of_vec hCl.2.2.2.2 hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hwt
  have hcw : InWin env (regs .x15) 72 := hC.cC.1.sub (Nat.le_refl _) (by omega)
  have hca := hC.cC.2.1
  -- the values read before the stores
  obtain ⟨⟨pr, t1, hVI⟩, hd24, hw, hwk, h20v, h21v, h22v, h24v, h23v⟩ := hLV
  have h16 := lv_len ⟨pr, t1, hVI⟩
  obtain ⟨-, hlt, hEq⟩ := segW_len hVI.2.2.2.2.2
  have hwl : w < (eqsOf regs c).length := by
    rcases Nat.lt_or_ge w (eqsOf regs c).length with h | h
    · exact h
    · exact absurd (by rw [h21v]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega) h21
  have hws : w < (shOf regs).segments := by omega
  have hw24 : w < 24 := lt_of_lt_of_le hws (segments_le _)
  have hidx := idx_toNat hd24 hw24 hstep h22v h22
  have hrc : M.getMem (R .x19) = Model.keccakRCRust.getD ((regs .x13).toNat * (w + 1) - (regs .x14).toNat - 1) 0 :=
    by rw [h19, rc_val hd hs0 h22, hidx]
  have he := Multilinear.EqKernelW.elist_get hEq (t := w) (a := R .x20) (by rw [List.length_map]; exact hwl)
    (by rw [h20v, toNat_add_ofNat (by dsimp only [eqsOf, shOf, KeccakShape.packBits] at hwl; omega)])
  simp only [List.getElem_map] at he
  obtain ⟨-, -, ⟨qw, cw, hvw, hlw⟩, -⟩ := claimAt_keep hCA hB hC (by omega) hS hT
  have hqw : M.getMem (regs .x15 + 56#64) = qw := by
    have := hvw.ptr_eq
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at this
    simpa only [Layouts.KeccakClaim.weights, BitVec.reduceAdd] using this
  have hlw' : M.getMem (regs .x15 + 64#64) = BitVec.ofNat 64 (c.weights.map Model.limbs).length := by
    have := hvw.len_eq
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
    simpa only [Layouts.KeccakClaim.weights, BitVec.reduceAdd] using this
  have hEw := hvw.elems
  unfold Env.Live at hlw
  simp only [Layouts.E.byteSize, List.length_map] at hlw
  have hs := hrs (M.getMem (R .x19)) 0 64 (c.weights.map Model.limbs)
  have hlay := env.layout
  have e1 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
  have e2 : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have e3 : (top + 18446744073709551064#64).toNat = top.toNat - 552 := by tn
  have e4 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := by tn
  have e5 : (top + 18446744073709551080#64).toNat = top.toNat - 536 := by tn
  have hK5 : KeepV top (env.next M).toNat M (((((M.setMem (top + 18446744073709551456#64) (M.getMem (R .x19))).setMem
      (top + 18446744073709551056#64) (top + 18446744073709551456#64)).setMem (top + 18446744073709551064#64)
      0#64).setMem (top + 18446744073709551072#64) 64#64).setMem (top + 18446744073709551080#64) (regs .x15)) :=
    fun b hb => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hEw5 := hEw.keep fun b hb => hK5 b (.inl (by
    unfold InRange at hb; simp only [Layouts.E.byteSize, List.length_map] at hb; omega))
  have hR := And.intro h2 (And.intro h18 (And.intro h9 h8))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hS1 (And.intro hsl' (And.intro hwt (And.intro h19
    (And.intro hVI (And.intro hK5 hEw5))))))))
  have hAr := fun (_ : True) => And.intro hqw (And.intro hlw' (And.intro he (And.intro hrc (And.intro h20v
    (And.intro h21v (And.intro h22v (And.intro h24v (And.intro h23v (And.intro hwl hwk)))))))))
  clear hB hV hS1 hsl hsl' hCl hwt h19 hVI hK5 hEw5 hEw hvw hqw hlw' he hrc h20v h21v h22v h24v h23v hidx
  rv_symT hp stop [236] with [hL, hlim] using [hs]
  · exact wr
  · exact w0
  · exact w8
  all_goals obtain ⟨hB, hV, hS1, hsl', hwt, h19, hVI, hK5, hEw5⟩ := hX.down
  all_goals obtain ⟨hqw, hlw', he, hrc, h20v, h21v, h22v, h24v, h23v, hwl, hwk⟩ := hAr trivial
  all_goals
    try simp (disch := first | decide | omega | (apply claim_out hC hlim hnx; decide)) only [Lprog.updReg_apply,
      Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
      getMem_setMem_frame, Transcript.getMem_setMem_off]
  · exact hwt
  · rw [hqw]; exact hEw5
  · exact hlw'
  have hB5 := base_slot' (a := top + 18446744073709551080#64) (v := regs .x15)
    (base_slot' (a := top + 18446744073709551072#64) (v := 64#64)
    (base_slot' (a := top + 18446744073709551064#64) (v := 0#64)
    (base_slot' (a := top + 18446744073709551056#64) (v := top + 18446744073709551456#64)
    (base_slot' (a := top + 18446744073709551456#64) (v := M.getMem (R .x19)) hB hC.tO hlim hnx (by tn) (by tn))
    hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn))
    hC.tO hlim hnx (by tn) (by tn)
  obtain ⟨hB1, rd⟩ := base_none hB5 hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1
    simp (disch := first | exact hlim | decide) only [next_setMem_frame] at this
    exact this
  have hK1 : KeepV top (env.next M).toNat M m1 := keepV_trans hK5 (keepV_rd (fun b hb => keep1_2 b (.inl hb))
    rd) (by simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _)
  have h488 : m1.getMem (top + 18446744073709551488#64) = M.getMem (top + 18446744073709551488#64) :=
    hK1 _ (.inr (.inr (.inr (.inr (.inr (.inr (by tn)))))))
  refine hok _ _ ⟨⟨rfl, rfl, rfl, rfl, h19, dec_toNat hk hk1, hsl', hB1,
    vec_keep3 hV hn1 (by kept rd) (by kept rd) (by kept rd), Eq.trans (by kept rd) hS1.1,
    Eq.trans (by kept rd) hS1.2⟩, ⟨pr, t1, hVI.keep hB hV hC hlim hT hn1 hK1⟩, hd24, hwl, ?_, ?_, h21v, h22v, h24v,
    h23v, ?_, ?_, ?_, ?_⟩ <;> simp only [Tactic.rf]
  · have := dec_toNat hk hk1; omega
  · rw [h488, h20v, BitVec.add_assoc, show BitVec.ofNat 64 (16 * w) + 16#64 = BitVec.ofNat 64 (16 * (w + 1)) from
      BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
  · rw [List.getD_eq_getElem _ _ hwl]; exact he.1
  · rw [List.getD_eq_getElem _ _ hwl]; exact he.2
  · rw [bsum_eq, hrc]; rfl
  · rw [bsum_eq, hrc]; rfl

/-- **`iota` one segment on**, in the code's terms: the weight times the segment's sum, added to `iota`. -/
theorem iota_step {regs : Reg → Word} {c : KeccakClaim} {w : Nat} (hw : w < (eqsOf regs c).length)
    (hs : w < (shOf regs).segments) :
    Model.limbs (iotaAt (shOf regs) (regs .x14).toNat c (w + 1)) =
      ((Model.eMul (Model.limbs ((eqsOf regs c).getD w 0)) (Model.limbs (rcSum (shOf regs) (regs .x14).toNat c w))).1
          ^^^ (Model.limbs (iotaAt (shOf regs) (regs .x14).toNat c w)).1,
        (Model.eMul (Model.limbs ((eqsOf regs c).getD w 0))
          (Model.limbs (rcSum (shOf regs) (regs .x14).toNat c w))).2 ^^^
          (Model.limbs (iotaAt (shOf regs) (regs .x14).toNat c w)).2) := by
  rw [iotaAt_succ _ _ _ hw hs, Model.eMul_eq, List.getD_eq_getElem _ _ hw, iotaF, ← Model.eAdd_eq]
  simp only [Model.eAdd, BitVec.xor_comm]
  rfl

set_option rv_sym.heap true in
/-- **The segment's weight times its sum, with values** (instructions 118 to 129): `iota` one segment on
    (`iota_step`), the cursors on; back to the loop's head with `w + 1` taken, or past the loop (130) once the
    shape's count is taken, `iota` then `Model.iotaRust`. -/
theorem l236W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 720 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat) {k w : Nat}
    (hloop : ∀ R M, LInv env L ret top regs m (k - 1) R M ∧ LV env top regs m t c (w + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ R M, G0W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInvB env L ret top regs m k R M ∧ LVB env top regs m t c w R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 236, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h18, h9, h8, h19, hk, hsl, hB, hV, hS1⟩, ⟨pr, t1, hVI⟩, hd24, hwl, hwk, h20v, h21v, h22v, h24v,
    h23v, h25v, h26v, h10v, h11v⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have h16 := lv_len ⟨pr, t1, hVI⟩
  have hws : w < (shOf regs).segments := by omega
  have hst : Model.limbs (iotaAt (shOf regs) (regs .x14).toNat c (w + 1)) =
      ((Model.eMul (R .x25, R .x26) (R .x10, R .x11)).1 ^^^ R .x24,
        (Model.eMul (R .x25, R .x26) (R .x10, R .x11)).2 ^^^ R .x23) := by
    rw [h25v, h26v, h10v, h11v, h24v, h23v]; exact iota_step hwl hws
  have hR := And.intro h2 (And.intro h18 (And.intro h9 h8))
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hV (And.intro hS1 (And.intro hsl (And.intro h19 hVI)))))
  have hAr := fun (_ : True) => And.intro hst (And.intro h20v (And.intro h21v h22v))
  clear hB hV hS1 hsl h19 hVI hst h20v h21v h22v h24v h23v h25v h26v h10v h11v
  rv_symT hp stop [200, 260] with [hL, hlim] using [hmul]
  all_goals
    obtain ⟨hB, hV, hS1, hsl, h19, hVI⟩ := hX.down
    obtain ⟨hst, h20v, h21v, h22v⟩ := hAr trivial
    obtain ⟨hB1, rd⟩ := base_none hB hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
    have hV1 := vec_keep3 hV hret1_14.1 (by kept0 rd) (by kept0 rd) (by kept0 rd)
    have hS2 : Saved1 top regs m1 := ⟨Eq.trans (by kept0 rd) hS1.1, Eq.trans (by kept0 rd) hS1.2⟩
    have hK1 : KeepV top (env.next M).toNat M m1 := keepV_rd (fun b hb => keep1_2 b (.inl hb)) rd
    have hVI1 := hVI.keep hB hV hC hlim hT hret1_14.1 hK1
    have h488 : m1.getMem (top + 18446744073709551488#64) = M.getMem (top + 18446744073709551488#64) :=
      hK1 _ (.inr (.inr (.inr (.inr (.inr (.inr (by tn)))))))
  · have h27 : (R .x27).toNat = k - 1 := by omega
    have hk1 : 1 ≤ k - 1 := by
      have : (R .x27).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    refine hloop _ _ ⟨⟨rfl, rfl, rfl, rfl, ?_, h27, hk1, by rw [sub16]; exact hsl, hB1, hV1, hS2⟩,
      ⟨pr, t1, hVI1⟩, hd24, hwl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Tactic.rf]
    · rw [h19]; exact rc_step _ _ _
    · omega
    · rw [h488]; exact h20v
    · rw [h21v, sub16]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_ofNat]
      omega
    · rw [h22v]; exact idx_step _ _ _
    · simp only [hst]
    · simp only [hst]
  · have hwe : w + 1 = (shOf regs).segments := by
      have : (R .x27).toNat = 0 := by rw [hc]; rfl
      omega
    refine hout _ _ ⟨⟨rfl, rfl, hB1, hV1, hS2⟩, ⟨pr, t1, hVI1⟩, ?_, ?_⟩ <;> simp only [Tactic.rf] <;>
      rw [← iotaAt_full _ _ _ (w := w + 1) (.inl (by omega)), hst]

set_option rv_sym.heap true in
/-- **The loop over the segments with values**, `k` left (`Total.loop` on `k`): at its exit `iota` is
    `Model.iotaRust`. -/
theorem loopW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP needR needM : Nat} (hnP : 720 + needP ≤ need) (hnR : 720 + needR ≤ need)
    (hnM : 720 + needM ≤ need) (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needP)
    (hrs : Field.ESumRcBitsW.SumFnT env p L.sumMapFilterRangeUsizeVeHdfe1ff21.idx needR) (hd : RcTab env L)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {c : KeccakClaim}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x15) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hstep : (regs .x14).toNat < 2 ^ 63)
    (hout : ∀ R M, G0W env ret top regs m t c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv env L ret top regs m k R M ∧ (∃ w, LV env top regs m t c w R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => LInv env L ret top regs m k R M ∧ ∃ w, LV env top regs m t c w R M)
    fun k R M ⟨hI, w, hLV⟩ ih => ?_
  have hk1 := hI.2.2.2.2.2.2.1
  exact l200W env p i L hp hL hnP hpb hstop hstk hal hW hout
    (l206W env p i L hp hL hnR hrs hd hstop hstk hal hW hC hCA hS hT hstep
      (l236W env p i L hp hL hnM hmul hstk hal hW hC hT
        (fun R' M' h => ih (k - 1) R' M' (by omega) ⟨h.1, w + 1, h.2⟩) hout)) R M ⟨hI, hLV⟩

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p112W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p112W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.p174W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.p174W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.l200W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.l200W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.l206W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.l206W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.l236W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.l236W

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.loopW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.loopW
