/-
  Rv64mc.Proof.Bus.BusBalW.Side.TailC

  The side loop's tail with values, its end (template labels 827 to 842): the total's xors (`BusBalT.ed_ok`'s run,
  the mirror's total by `total_limbs`), the push (`BusBalT.ee_ok`'s run: the totals with the total pushed,
  `tot_push`; `Agr` kept, the push's words lying in the totals' buffer, at or above `W` and apart from every piece of
  the forms, `agr_push`), and the next side's head (`LInvH (k + 1)`) or the loop's exit (`OInvF`); and the whole
  tail from `TlInvH` (`stail_okH`, `STailH`).

  ## Main definitions

  * `EQInvG`

  ## Main results

  * `td_ok`, `tot_push`, `agr_push`, `te_ok`, `stail_okH`
-/

import Rv64mc.Proof.Bus.BusBalW.Side.TailB

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- At label 836 with values: `EQInv`; `TV`, `Agr`, the totals at `M` (their buffer, unless it has none, at or above
    `W`), the total's limbs in `x10`, `x11`. -/
def EQInvG (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (M1 : MachineState) (t1 t2 t3 : Word) (x : TA) (MT : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  EQInv env ret top regs m k M1 t1 t2 t3 R M ∧ TV env a regs top k M1 MT x ∧ Agr env top x.W MT M ∧
    EVecAt env M (top + 18446744073709551104#64) x.totals ∧
    ((vecCap M (top + 18446744073709551104#64)).toNat = 0 ∨
      x.W.toNat ≤ (vecPtr M (top + 18446744073709551104#64)).toNat) ∧
    R .x10 = (Model.limbs (x.tot a k)).1 ∧ R .x11 = (Model.limbs (x.tot a k)).2

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

set_option rv_sym.heap true in
/-- **The total and the push's address with values** (labels 827 to 836). -/
theorem td_ok (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 1152 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word) (x : TA) (MT : MachineState)
    (hnext : ∀ R M, EQInvG env a ret top regs m k M1 t1 t2 t3 x MT R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1672, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EPInvG env a ret top regs m k M1 t1 t2 t3 x MT R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1654, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, hk, hD, hS, hX⟩, hTV, hAg, hTot, hTW, h22, h21, h19, h18, h20, h9⟩
  have hlim := hstk
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x22 = (Model.limbs (x.known + (x.acc a k).2)).1 ∧ R .x21 = (Model.limbs (x.known + (x.acc a k).2)).2 ∧
      R .x19 = (Model.limbs x.sel).1 ∧ R .x18 = (Model.limbs x.sel).2 ∧
      R .x20 = (Model.limbs (x.v.treeValues.getD k 0)).1 ∧ R .x9 = (Model.limbs (x.v.treeValues.getD k 0)).2 :=
    ⟨h2, h8, h23, h22, h21, h19, h18, h20, h9⟩
  have h68 : M.getMem (top + 18446744073709550568#64) = vecPtr M (top + 18446744073709551104#64) := by
    obtain ⟨M0, -, -, -, -, -, -, hT⟩ := hD.2.2.2.2.2.2.2
    exact hT.2.2.1
  have hf8 : M.getMem (top + 18446744073709550712#64) = BitVec.ofNat 64 k <<< 4 := hS.2.2.2.2.2.2.2
  have htop := hW.top_le
  have hc0 := hD.1.1.2.1
  have hn0 := hD.1.1.1.1
  have hs0 := hD.1.1.2.2.1
  have hnM := hD.1.1.1.2.1
  have hY := PLift.up (And.intro hD (And.intro hS hX))
  have hVl := PLift.up (And.intro hTV (And.intro hAg (And.intro hTot hTW)))
  clear h2 h8 h23 hD hS hX h22 h21 h19 h18 h20 h9 hTV hAg hTot hTW
  rv_introT hR
  rv_symT hp stop [1672] with [hlim, h16]
  obtain ⟨hD, hS, hX⟩ := hY.down
  obtain ⟨hTV, hAg, hTot, hTW⟩ := hVl.down
  have ht := total_limbs (x.v.treeValues.getD k 0) x.known (x.acc a k).2 x.sel
  refine hnext _ _ ⟨⟨rfl, rfl, ?_, hk3, ?_, hk, hD, hS, hX⟩, hTV, hAg, hTot, hTW, ht.1, ht.2⟩
  · show BitVec.ofNat 64 k + 1#64 = _
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  · show M.getMem _ + M.getMem _ = _
    rw [h68, hf8]

/-- A word outside the push's two words and the length's slot, read through the push's stores. -/
theorem stP_ne {X : MachineState} {u v0 v1 v2 c : Word} (hu : u.toNat + 16 < 2 ^ 64)
    (hc : c.toNat < u.toNat ∨ u.toNat + 16 ≤ c.toNat) (h2 : c ≠ top + 18446744073709551120#64) :
    (StP top X u v0 v1 v2).getMem c = X.getMem c := by
  have e8 : (u + 8#64).toNat = u.toNat + 8 := toNat_add_ofNat (by omega)
  rw [StP, MachineState.getMem_setMem_ne h2, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- **The totals with one pushed**: the two words at the end of the elements, the length `k + 1`, room for it. -/
theorem tot_push {M : MachineState} {u : Word} {xs : List E} {e : E}
    (hE : EVecAt env M (top + 18446744073709551104#64) xs)
    (hk : xs.length < (vecCap M (top + 18446744073709551104#64)).toNat)
    (hu : u = vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 xs.length <<< 4)
    (hcl : env.Live M (vecPtr M (top + 18446744073709551104#64))
      (16 * (vecCap M (top + 18446744073709551104#64)).toNat))
    (hnx : (env.next M).toNat + 1152 ≤ top.toNat)
    (hN : env.next (StP top M u (Model.limbs e).1 (Model.limbs e).2 (BitVec.ofNat 64 (xs.length + 1))) =
      env.next M) :
    EVecAt env (StP top M u (Model.limbs e).1 (Model.limbs e).2 (BitVec.ofNat 64 (xs.length + 1)))
      (top + 18446744073709551104#64) (xs ++ [e]) := by
  obtain ⟨ptr, cap, hv, hl⟩ := hE
  have hP := hv.ptr_eq
  have hcl' := hv.cap_lt
  have eC : (vecCap M (top + 18446744073709551104#64)).toNat = cap := by
    rw [hv.cap_eq, BitVec.toNat_ofNat]; omega
  rw [hP, eC] at hcl
  rw [eC] at hk
  rw [hP] at hu
  unfold Env.Live at hcl
  have hnx' := (env.next M).isLt
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  have e120 : (top + 18446744073709551120#64).toNat = top.toNat - 496 := by tn
  have hs : BitVec.ofNat 64 xs.length <<< 4 = BitVec.ofNat 64 (16 * (xs.map Model.limbs).length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, List.length_map]
    omega
  have eu : u.toNat = ptr.toNat + 16 * xs.length := by
    rw [hu, hs, toNat_add_ofNat (by simp only [List.length_map]; omega), List.length_map]
  have eu8 : u + 8#64 = ptr + BitVec.ofNat 64 (16 * (xs.map Model.limbs).length + 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by simp only [List.length_map]; omega), eu, List.length_map]
    omega
  have hsn := Walk.Main.EListAt.snoc (e := Model.limbs e) (v0 := (Model.limbs e).1) (v1 := (Model.limbs e).2)
    hv.elems (by simp only [List.length_map]; omega) rfl rfl
  rw [← eu8, ← hs, ← hu] at hsn
  have hne : ∀ c : Word, c.toNat < (env.next M).toNat → c ≠ top + 18446744073709551120#64 := fun c hc h => by
    rw [h, e120] at hc; omega
  refine ⟨ptr, cap, ⟨?_, ?_, ?_, by simp only [List.length_map, List.length_append, List.length_singleton]; omega,
    hcl', ?_⟩, ?_⟩
  · rw [vecPtr_eq, stP_ne (by omega) (.inr (by rw [toNat_add_ofNat (by omega), eT]; omega))
      (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega), eT, e120]; omega)), ← vecPtr_eq]
    exact hP
  · rw [vecCap_eq, stP_ne (by omega) (.inr (by rw [eT]; omega)) (Tactic.ne_of_toNat (by rw [eT, e120]; omega)),
      ← vecCap_eq]
    exact hv.cap_eq
  · rw [vecLen_eq, show top + 18446744073709551104#64 + 16#64 = top + 18446744073709551120#64 by
      rw [BitVec.add_assoc]; rfl, StP, MachineState.getMem_setMem_eq]
    simp
  · rw [List.map_append, List.map_singleton]
    refine hsn.keep fun b hb => ?_
    unfold InRange at hb
    simp only [List.length_append, List.length_map, List.length_singleton, Layouts.E.byteSize] at hb
    exact MachineState.getMem_setMem_ne (hne b (by omega))
  · unfold Env.Live
    rw [hN]
    simp only [List.length_map, List.length_append, List.length_singleton, Layouts.E.byteSize]
    omega

/-- **`Agr` across the push**: its two words in the heap, at or above `W`, apart from every piece of the forms; the
    length's slot outside `BKeep`'s ranges. -/
theorem agr_push {a : Arg} {k : Nat} {M1 MT M : MachineState} {x : TA} {u v0 v1 v2 : Word}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hV : TV env a regs top k M1 MT x)
    (hA : Agr env top x.W MT M) (hW : x.W.toNat ≤ u.toNat) (hu : u.toNat + 16 ≤ (env.next M).toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hnp : ∀ c, FPiece MT (vecPtr MT (top + 18446744073709551128#64))
      (vecLen MT (top + 18446744073709551128#64)).toNat c → c.toNat < u.toNat ∨ u.toNat + 16 ≤ c.toNat)
    (hN : env.next (StP top M u v0 v1 v2) = env.next M) :
    Agr env top x.W MT (StP top M u v0 v1 v2) := by
  have hlay := env.layout
  have e120 : (top + 18446744073709551120#64).toNat = top.toNat - 496 := by tn
  have hnx := (env.next M).isLt
  obtain ⟨-, -, -, -, ⟨W0, hP⟩, -⟩ := hV
  obtain ⟨a1, a2, a3, a4, a5⟩ := hA
  have r : ∀ c : Word, (c.toNat < u.toNat ∨ u.toNat + 16 ≤ c.toNat) → c.toNat ≠ top.toNat - 496 →
      (StP top M u v0 v1 v2).getMem c = M.getMem c := fun c h1 h2 =>
    stP_ne (by omega) h1 (Tactic.ne_of_toNat (by rw [e120]; exact h2))
  have fr : ∀ {lo hi : Nat}, top.toNat - 1152 ≤ lo → (hi ≤ top.toNat - 496 ∨ top.toNat - 488 ≤ lo) →
      FR lo hi M (StP top M u v0 v1 v2) := fun h1 h2 c hc1 hc2 => r c (.inr (by omega)) (by omega)
  refine ⟨by rw [hN]; exact a1, fun c hc => (r c (.inl (by omega)) (by omega)).trans (a2 c hc),
    a3.trans ⟨fr (by omega) (.inl (by omega)), fr (by omega) (.inl (by omega)), fr (by omega) (.inl (by omega)),
      fr (by omega) (.inr (by omega))⟩, fun c hc => (r c (.inr (by omega)) (by omega)).trans (a4 c hc),
    fun c hc => (r c (hnp c hc) (by have := (hP.1.1 c hc).2; omega)).trans (a5 c hc)⟩

set_option rv_sym.heap true in
/-- **The push and the next side with values** (labels 836 to 842): `LInvH (k + 1)` at label 477, or `OInvF` at
    843. -/
theorem te_ok (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 1152 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word) (x : TA) (MT : MachineState)
    (hhead : ∀ R M, LInvH env a ret top regs m (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩)
    (hexit : ∀ R M, OInvF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EQInvG env a ret top regs m k M1 t1 t2 t3 x MT R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1672, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, h26, hk, hD, hS, hX⟩, hTV, hAg, hTot, hTW, h10, h11⟩
  have hlim := hstk
  obtain ⟨hu1, hu2, hu8⟩ := push_at hW hk3 hD hk
  generalize hu : vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 k <<< 4 = u at h26 hu1 hu2 hu8
  have htop := hW.top_le
  have hc0 := hD.1.1.2.1
  have hn0 := hD.1.1.1.1
  have hs0 := hD.1.1.2.2.1
  have hnM := hD.1.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 (k + 1) ∧
      R .x26 = u ∧ R .x10 = (Model.limbs (x.tot a k)).1 ∧ R .x11 = (Model.limbs (x.tot a k)).2 :=
    ⟨h2, h8, h23, h26, h10, h11⟩
  have hY := PLift.up (And.intro hD (And.intro hS (And.intro hX (And.intro hk hu))))
  have hVl := PLift.up (And.intro hTV (And.intro hAg (And.intro hTot hTW)))
  clear h2 h8 h23 h26 hD hS hX hk hu h10 h11 hTV hAg hTot hTW
  rv_introT hR
  rv_symT hp stop [954, 1686] with [hlim, h16, hu1, hu2, hu8]
  all_goals
    obtain ⟨hD, hS, hX, hk, hu⟩ := hY.down
    obtain ⟨hTV, hAg, hTot, hTW⟩ := hVl.down
    obtain ⟨b, hF, hH, hCl, -, hv⟩ := push_mem (a := (Model.limbs (x.tot a k)).1) (b := (Model.limbs (x.tot a k)).2)
      hC hlim hk3 hD hS hX hk hu.symm
    have hlay := env.layout
    obtain ⟨M0, -, hS0, -, -, hP⟩ := hD.2.2.2.2.2.2.2
    have hT := hP.2.2
    have hcz : (vecCap M (top + 18446744073709551104#64)).toNat ≠ 0 := by omega
    obtain ⟨-, ⟨-, -, h3, -⟩, -⟩ := id hT.1
    rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at h3
    obtain ⟨-, hpl, -⟩ := h3.resolve_left hcz
    unfold Env.Live at hpl
    have hs : (BitVec.ofNat 64 k <<< 4).toNat = 16 * k := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have eu : u.toNat = (vecPtr M (top + 18446744073709551104#64)).toNat + 16 * k := by
      rw [← hu, BitVec.toNat_add, hs]; omega
    have hp0 := (hT.2.2.2.resolve_left hcz).1
    have hW0 := hX.1.resolve_left hcz
    obtain ⟨b1, n1⟩ := base_fresh hC.tO hD.1 hlim (a := u) (v := (Model.limbs (x.tot a k)).1) (by omega)
      (by omega)
    have eu8 : (u + 8#64).toNat = u.toNat + 8 := toNat_add_ofNat (by omega)
    obtain ⟨b2, n2⟩ := base_fresh hC.tO b1 hlim (a := u + 8#64) (v := (Model.limbs (x.tot a k)).2)
      (by rw [eu8]; omega) (by rw [n1, eu8]; omega)
    have e120 : (top + 18446744073709551120#64).toNat = top.toNat - 496 := by tn
    obtain ⟨-, n3⟩ := base_slot hC.tO b2 hlim (a := top + 18446744073709551120#64) (v := BitVec.ofNat 64 (k + 1))
      (by omega) (by omega)
    have hN : env.next (StP top M u (Model.limbs (x.tot a k)).1 (Model.limbs (x.tot a k)).2
        (BitVec.ofNat 64 (k + 1))) = env.next M := by rw [StP, n3, n2, n1]
    have hlen : x.totals.length = k := hTV.1.2.2.1
    have hk' : x.totals.length < (vecCap M (top + 18446744073709551104#64)).toNat := by rw [hlen]; exact hk
    have hu' : u = vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 x.totals.length <<< 4 := by
      rw [hlen, hu]
    have hN' : env.next (StP top M u (Model.limbs (x.tot a k)).1 (Model.limbs (x.tot a k)).2
        (BitVec.ofNat 64 (x.totals.length + 1))) = env.next M := by rw [hlen]; exact hN
    have hE' := tot_push (u := u) (e := x.tot a k) hTot hk' hu' (by unfold Env.Live; omega) (by omega) hN'
    rw [hlen] at hE'
    have hWu : x.W.toNat ≤ u.toNat := by have := hTW.resolve_left hcz; omega
    have hnp : ∀ c, FPiece MT (vecPtr MT (top + 18446744073709551128#64))
        (vecLen MT (top + 18446744073709551128#64)).toNat c → c.toNat < u.toNat ∨ u.toNat + 16 ≤ c.toNat := by
      intro c hc
      obtain ⟨-, -, -, -, ⟨W1, hP1⟩, -⟩ := hTV
      have hiff := (fsep_congr hP1.1 hP1.2.1 hAg.1 hAg.2.2.2.2).2.2 c
      obtain ⟨eP, eL⟩ := forms_hdr (env := env) hAg.2.2.1 hlim
      have h1 := hiff.2 hc
      rw [← eP, ← eL] at h1
      by_contra hin
      exact tot_np hT hcz (b := c) (by unfold InRange; omega) h1
    have hAg' := agr_push hlim hTV hAg hWu (by omega) hnM hnp hN
    have hTW' : (vecCap (StP top M u (Model.limbs (x.tot a k)).1 (Model.limbs (x.tot a k)).2
          (BitVec.ofNat 64 (k + 1))) (top + 18446744073709551104#64)).toNat = 0 ∨
        x.W.toNat ≤ (vecPtr (StP top M u (Model.limbs (x.tot a k)).1 (Model.limbs (x.tot a k)).2
          (BitVec.ofNat 64 (k + 1))) (top + 18446744073709551104#64)).toNat := by
      right
      have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
      rw [vecPtr_eq, stP_ne (by omega) (.inr (by rw [toNat_add_ofNat (by omega), eT]; omega))
        (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega), eT, e120]; omega)), ← vecPtr_eq]
      omega
  · have hk1 : k + 1 < 3 := by
      have : k + 1 ≠ 3 := fun h => hc (by rw [h])
      omega
    refine hhead _ _ ⟨linv_of rfl rfl rfl rfl hS.2.2.2.2.2.2.1 hk1 b hF (by rw [hv]; exact hX.2.2) hH,
      x.v, x.bcp, x.pushF, x.pullF, (x.acc a k).1, x.totals ++ [x.tot a k], x.tc, x.W, ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := tv_next hlim hk3 hTV hAg' hTW' hE' b.1.2.2.1
    exact ⟨h1, h2, h3, h4, trivial, h5⟩
  · refine hexit _ _ ⟨?_, ?_⟩
    · obtain ⟨M0, -, -, hCl0, hFc, hP⟩ := hH
      exact ⟨rfl, rfl, b, hCl, hF.2.2.2.1, hF.2.1.1, hF.2.2.2.2.2.2.2.1, hP.2.1, hP.2.2.1,
        csep_of hlim hF.2.2.2.2.2.2.2.2.2.2.2 hCl0 hFc hP⟩
    · have hk2 : k = 2 := by
        have := congrArg BitVec.toNat hc
        simp only [BitVec.toNat_ofNat] at this
        omega
      subst hk2
      exact tv_last hlim hTV hAg' hTW' hE' b.1.2.2.1

/-- **The side loop's tail with values** (`STailH`): from `TlInvH` (label 794) to the next side's head
    (`LInvH (k + 1)`, label 477) or the loop's exit (`OInvF`, label 843), or the guest's abort. -/
theorem stail_okH (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nU nB nG : Nat} (hnU : 1152 + nU ≤ need) (hnB : 1152 + nB ≤ need)
    (hnG : 1152 + nG ≤ need) (hsum : SumAnyFT env p L.sumChainIntoIterEIntoIterE.idx nU)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx nG) :
    STailH env p i need := by
  intro a Q ret top rest regs m hc k M1 t1 t2 t3 hhead hexit
  obtain ⟨hstop, hstk, h16, hW, hC, -⟩ := hc
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hpush := fun x MT => td_ok env a p i L hp hlim h16 hW k M1 t1 t2 t3 x MT
    (te_ok env a p i L hp hlim h16 hW hC k M1 t1 t2 t3 x MT hhead hexit)
  exact ta_ok env a p i L hp hL hnU hnB hsum hpb hstop hstk h16 hW hC k M1 t1 t2 t3 fun x MT =>
    tb_ok env a p i L hp hlim hW k M1 t1 t2 t3 x MT
      (tc_ok env a p i L hp hL hnG hgo hstop hstk h16 hW hC k M1 t1 t2 t3 x MT (hpush x MT)) (hpush x MT)

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.td_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.td_ok

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.te_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.te_ok

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.stail_okH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.stail_okH
