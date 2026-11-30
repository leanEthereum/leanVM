/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.InpTC

  `verify_keccak`'s `Ok` with values (label 543), `VerifyKeccakT.pC` re-run: the claim's point at least `pack_bits`
  long (else `slice_index_fail`, which ends the run), then `[low, &claim.point[..pack_bits], slot].concat()` into the
  result through `ConcatSliceEW.FnT` (`ccK`): the state `T558W`, the result's point the inputs' point of the openings
  the run returns.

  ## Main definitions

  * `T558W`

  ## Main results

  * `elist_take`, `slice_of`, `al_of`, `pb_len`, `slw_take`, `arr6K`, `pCW`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.InpTD

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **A prefix of a list of `E`s** at the same address. -/
theorem elist_take {M : MachineState} {q : Word} {xs : List E} (n : Nat) (h : EListAt M q (xs.map Model.limbs)) :
    EListAt M q ((xs.take n).map Model.limbs) := by
  refine ⟨?_, fun k hk => ?_⟩
  · have := h.1
    simp only [List.length_map, List.length_take, Layouts.E.byteSize] at this ⊢
    have : min n xs.length ≤ xs.length := Nat.min_le_right _ _
    omega
  · simp only [List.length_map, List.length_take] at hk
    have := h.2 k (by simp only [List.length_map]; omega)
    simpa only [List.getElem_map, List.getElem_take] using this

/-- **Slice `k` of `concat`'s array** from its two words, the slice `SlW`, aligned unless empty. -/
theorem slice_of {env : Env} {X : MachineState} {sp a q l : Word} {k : Nat} {xs : List E}
    (hq : X.getMem (a + BitVec.ofNat 64 (16 * k)) = q) (hl : X.getMem (a + BitVec.ofNat 64 (16 * k + 8)) = l)
    (hs : SlW env X q l xs) (hal : xs = [] ∨ q.toNat % 8 = 0) : ConcatSlice.Slice env X sp a k xs := by
  obtain ⟨he, hl', hL⟩ := hs
  refine ⟨⟨by rw [hl, hl', List.length_map], by rw [hq]; exact he⟩,
    hal.imp id fun h8 => ⟨by rw [hq]; exact h8, ?_⟩⟩
  rw [hq]
  exact Multilinear.DotOwnT.owned_of_live hL

/-- **A slice of a vector `VecOk` is aligned unless empty.** -/
theorem al_of {env : Env} {M : MachineState} {c q l : Word} {xs : List E} (h : VecOk env M c q l)
    (hs : SlW env M q l xs) : xs = [] ∨ q.toNat % 8 = 0 := by
  obtain ⟨hb, hlc, -⟩ := h
  rcases hb with hb | ⟨-, -, hal⟩
  · left
    have := hs.2.1
    rw [this, BitVec.toNat_ofNat] at hlc
    have h1 := hs.1.1
    simp only [List.length_map, Layouts.E.byteSize] at h1
    rw [Nat.mod_eq_of_lt (by omega)] at hlc
    exact List.eq_nil_of_length_eq_zero (by omega)
  · exact .inr hal

/-- **`pack_bits` as the code computes it** where the point is long enough: `log_steps - 4`. -/
theorem pb_len {x P : Word} (hc : x - 4#64 ≤ P) (hP : P.toNat < 2 ^ 60) :
    x - 4#64 = BitVec.ofNat 64 (x.toNat - 4) ∧ x.toNat - 4 ≤ P.toNat := by
  have e4 : (4#64 : Word).toNat = 4 := rfl
  have h := hc
  rw [BitVec.le_def, BitVec.toNat_sub, e4] at h
  have hx := x.isLt
  by_cases h4 : 4 ≤ x.toNat
  · refine ⟨BitVec.eq_of_toNat_eq ?_, by omega⟩
    rw [BitVec.toNat_sub, e4, BitVec.toNat_ofNat]; omega
  · omega

/-- **The point's first `pack_bits` coordinates as a slice**, the length word `log_steps - 4`. -/
theorem slw_take {env : Env} {M : MachineState} {q P x : Word} {xs : List E} (h : SlW env M q P xs)
    (hc : x - 4#64 ≤ P) : SlW env M q (x - 4#64) (xs.take (x.toNat - 4)) := by
  obtain ⟨he, hl, hL⟩ := h
  have h1 := he.1
  simp only [List.length_map, Layouts.E.byteSize] at h1
  have hP : P.toNat = xs.length := by rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨e1, e2⟩ := pb_len hc (by omega)
  have hlt : (xs.take (x.toNat - 4)).length = x.toNat - 4 := by rw [List.length_take]; omega
  refine ⟨elist_take _ he, by rw [e1, hlt], ?_⟩
  unfold Env.Live at hL ⊢
  rw [hlt]; omega

/-- **After `concat` into the result** (label 558): `T558`, the run returning the openings, the result's point
    `low ++ claim.point[..pack_bits] ++ slot`, `VT`. -/
def T558W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  T558 env ret top regs m R M ∧ ∃ (claim : KeccakClaim) (outs : Option (List E × E)) (low slot slices : List E)
    (t3 : Model.TState),
    (Model.verifyKeccakRust (shOf regs) inst output).run t =
      some (opsOf (shOf regs) claim outs low slot slices, t3) ∧
    MuW env M (regs .x10) (low ++ claim.point.take (shOf regs).packBits ++ slot) ∧
    VT env top regs R M claim outs low slot slices t3

/-- **The six stores of `concat`'s array** at `sp + 0x560` keep the heap, every word from `top` on, and `Lo`. -/
theorem arr6K {env : Env} {top : Word} {M : MachineState} (hlim : env.stackLimit.toNat + 2544 ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (a b c d e f : Word) :
    HeapKept env M (Arr6 M top a b c d e f) ∧
      (∀ x : Word, top.toNat ≤ x.toNat → (Arr6 M top a b c d e f).getMem x = M.getMem x) ∧
      Lo top M (Arr6 M top a b c d e f) := by
  have st := fun (X : MachineState) (c v : Word) (hc : 18446744073709549072 ≤ c.toNat)
    (hX : (env.next X).toNat ≤ env.heapEnd.toNat) => storeK (top := top) (M := X) (c := c) (v := v) hlim hc hX
  have lo := fun (X : MachineState) (c v : Word) (hc : 18446744073709550448 ≤ c.toNat) =>
    lo_set (M := X) (a := top + c) (v := v) (top := top) (by
      have := c.isLt; rw [BitVec.toNat_add]; omega)
  have n := fun (X : MachineState) (c v : Word) (hc : 18446744073709549072 ≤ c.toNat)
    (hX : (env.next X).toNat ≤ env.heapEnd.toNat) =>
    (show (env.next (X.setMem (top + c) v)).toNat ≤ env.heapEnd.toNat by rw [next_slot hlim hc]; exact hX)
  have n1 := n M (18446744073709550448#64) a (by decide) hnx
  have n2 := n _ (18446744073709550456#64) b (by decide) n1
  have n3 := n _ (18446744073709550464#64) c (by decide) n2
  have n4 := n _ (18446744073709550472#64) d (by decide) n3
  have n5 := n _ (18446744073709550480#64) e (by decide) n4
  obtain ⟨h1, k1⟩ := st M (18446744073709550448#64) a (by decide) hnx
  obtain ⟨h2, k2⟩ := st _ (18446744073709550456#64) b (by decide) n1
  obtain ⟨h3, k3⟩ := st _ (18446744073709550464#64) c (by decide) n2
  obtain ⟨h4, k4⟩ := st _ (18446744073709550472#64) d (by decide) n3
  obtain ⟨h5, k5⟩ := st _ (18446744073709550480#64) e (by decide) n4
  obtain ⟨h6, k6⟩ := st _ (18446744073709550488#64) f (by decide) n5
  refine ⟨hkT (hkT (hkT (hkT (hkT h1 h2) h3) h4) h5) h6, fun x hx => ?_, ?_⟩
  · rw [k6 x hx, k5 x hx, k4 x hx, k3 x hx, k2 x hx, k1 x hx]
  · exact (((((lo _ (18446744073709550448#64) a (by decide)).trans (lo _ (18446744073709550456#64) b
      (by decide))).trans (lo _ (18446744073709550464#64) c (by decide))).trans (lo _ (18446744073709550472#64) d
      (by decide))).trans (lo _ (18446744073709550480#64) e (by decide))).trans
      (lo _ (18446744073709550488#64) f (by decide))

set_option rv_sym.heap true in
/-- **The `Ok` with values** (label 543): the claim's point at least `pack_bits` long (else `slice_index_fail`),
    the inputs' point `[low, &claim.point[..pack_bits], slot].concat()` into the result through `ConcatSliceEW.FnT`. -/
theorem pCW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needF : Nat} (hnC : 2544 + needC ≤ need) (hnF : 2544 + needF ≤ need)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC) (hsf : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hls : regs .x15 = regs .x12)
    (h558 : ∀ R M, T558W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1116, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TOkW env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1086, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hTB, h8⟩, claim, outs, low, slot, slices, t3, hrun, hVT⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT := hT_of hP h2
  have hS : top.toNat ≤ (regs .x10).toNat := h2 ▸ hP.2.1.2.1.1
  have hcc' := ccK (ret := ret) hcc hC hlim hW.top_le h16 hT hS
    [low, claim.point.take (shOf regs).packBits, slot] t3
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 := ⟨hTB.1, h8⟩
  have hB := hTB.2.2.2.2.2.2.2.2
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hX := PLift.up (And.intro hTB (And.intro hVT hrun))
  clear hTB hB h8 hVT hrun
  rv_introT hR
  rv_symT hp stop [1116] with [hL, hlim] using [hcc', hsf]
  all_goals obtain ⟨⟨h2', h40, h10, hcl, hout, hlo, hsl, hv, hB⟩, hVT, hrun⟩ := hX.down
  all_goals
    obtain ⟨hhX, hkX, hloX⟩ := arr6K (M := M) hlim hnM (R .x26) (R .x21) (M.getMem (top + 18446744073709549344#64))
      (M.getMem (top + 18446744073709549088#64)) (R .x18) (R .x24)
  · unfold CcK CrPre
    have hn6 : env.next (Arr6 M top (R .x26) (R .x21) (M.getMem (top + 18446744073709549344#64))
        (M.getMem (top + 18446744073709549088#64)) (R .x18) (R .x24)) = env.next M := by nxf
    have hpt := vecOk_of hcl.2.2.2.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt
    have hpS := slW_of_muW hVT.2.1.2.1
    simp only [Layouts.KeccakClaim.point, BitVec.add_assoc, BitVec.reduceAdd] at hpS
    obtain ⟨c1, hc1⟩ := hlo
    obtain ⟨c2, hc2⟩ := hsl
    have ha := arr6 M top (R .x26) (R .x21) (M.getMem (top + 18446744073709549344#64))
      (M.getMem (top + 18446744073709549088#64)) (R .x18) (R .x24)
    simp only [Arr6] at ha
    refine ⟨⟨rfl, rfl, rfl, rfl, fun k hk => ?_, ?_⟩, ⟨rfl, fun k hk => ?_⟩,
      trK hB hC hT hVT.1 hhX fun b h1 _ => hkX b h1⟩
    · interval_cases k
      · rw [ha.1.1, ha.1.2]; exact sliceT_of (hc1.mono (by rw [hn6])) (Nat.le_refl _) (by rw [hn6]; exact hnM) hW
      · rw [ha.2.1.1, ha.2.1.2]
        exact sliceT_of (hpt.mono (by rw [hn6])) (BitVec.le_def.1 hc) (by rw [hn6]; exact hnM) hW
      · rw [ha.2.2.1, ha.2.2.2]; exact sliceT_of (hc2.mono (by rw [hn6])) (Nat.le_refl _) (by rw [hn6]; exact hnM) hW
    · iterate 6 refine bs_slot hC.tO hlim (by decide) (by decide) ?_
      exact hB
    · simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      · exact slice_of ha.1.1 ha.1.2 (hVT.2.2.2.1.keep hhX) (al_of hc1 hVT.2.2.2.1)
      · have hcx : regs .x15 - 4#64 ≤ M.getMem (top + 18446744073709549352#64) := h10 ▸ hc
        have ht := slw_take hpS hcx
        rw [← h10] at ht
        have hpb : (shOf regs).packBits = (regs .x15).toNat - 4 := by
          simp only [Model.KeccakShape.packBits, hls]
        rw [hpb]
        exact slice_of ha.2.1.1 ha.2.1.2 (ht.keep hhX) ((al_of hpt hpS).imp (fun h => by simp [h]) id)
      · exact slice_of ha.2.2.1 ha.2.2.2 (hVT.2.2.2.2.1.keep hhX) (al_of hc2 hVT.2.2.2.2.1)
  · unfold CcKQ at hret2_16
    obtain ⟨hcp, hh2, htr2, hfv⟩ := hret2_16
    unfold CrPost at hcp
    obtain ⟨b2, f2, hv2⟩ := hcp
    have hn : (env.next M).toNat ≤ (env.next m2).toNat := by
      have := hret2_14.1; simp (disch := decide) only [next_slot hlim] at this; exact this
    have rd : ∀ e : Word, 18446744073709549072 ≤ e.toNat → e.toNat ≤ 18446744073709549416 →
        m2.getMem (top + e) = M.getMem (top + e) := fun e h1 h2 => by
      have := e.isLt
      have ee : (top + e).toNat = top.toNat + e.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
      rw [f2 _ (by omega) (by omega) (.inr (Nat.zero_le _))]
      iterate 6 rw [Transcript.getMem_setMem_off (fun he => by subst he; exact absurd h2 (by decide))]
    have hfl : [low, claim.point.take (shOf regs).packBits, slot].flatten =
        low ++ claim.point.take (shOf regs).packBits ++ slot := by simp
    rw [hfl] at hfv
    refine h558 _ _ ⟨⟨rfl, rfl, b2, hv2, ?_, ?_⟩, claim, outs, low, slot, slices, t3, hrun,
      fresh_muW hfv (by simp [hVT.2.2.2.2.2.2]),
      hVT.keep hlim (hkT hhX hh2) (hloX.trans fun b h1 h2 => f2 b (by omega) (by omega) (.inr (Nat.zero_le _)))
        htr2 rfl rfl rfl rfl rfl rfl rfl⟩
    · rw [rd _ (by decide) (by decide)]; exact hv.mono hn
    · rw [rd _ (by decide) (by decide), rd _ (by decide) (by decide), rd _ (by decide) (by decide)]
      exact hout.imp id fun h => h.mono hn

end Rv64mc.Proof.Keccak.VerifyKeccakW.Inp

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.elist_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.elist_take

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.slice_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.slice_of

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.al_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.al_of

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.pb_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.pb_len

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.slw_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.slw_take

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.arr6K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.arr6K

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.pCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Inp.pCW
