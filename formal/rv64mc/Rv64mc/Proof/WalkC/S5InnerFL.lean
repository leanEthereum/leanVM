/-
  Rv64mc.Proof.WalkC.S5InnerFL

  The column claims' functional fact (`FLw`) across one pass of the inner loop of `walk`'s combined part `S5C`
  (template labels 353 to 366): `clone`'s call, then the nine stores (`WalkB.chain9`: three into the frame, six
  into the claim at the claims' length). The claims before it are kept (`Keep5` outside the spare capacity, so
  `CCsS.keep`), and the new claim, of column `GLOBAL_COLUMN_BASES[k] + t`, row `k`'s point (the clone, `DstT`) and
  value `t`, is robust to the smaller spare capacity (`CCsS.push`): its words lie below the spare capacity, its
  point's buffer is allocated by the clone, above the claims' buffer, or empty at the dangling `8`.

  ## Main results

  * `chain9_words`, `keep5_chain`, `ccAt_chain`, `fl_push`
-/

import Rv64mc.Proof.WalkC.S5InnerCl

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.WalkW (Gh GhOk BusOk Rest Sep5 kPub)
open Rv64mc.Proof.WalkW.S5P (PW)
open Rv64mc.Proof.WalkB (chain9 chain9_get cb5)
open Rv64mc.Spec.Bus (ColumnClaimAt)
open Rv64mc.Proof.Runtime.ExtendDesugaredWT (add_add add0)

variable {env : Env}

/-- **The claim's six words after the nine stores.** -/
theorem chain9_words {m1 : MachineState} {top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word}
    (h25 : x25.toNat + 48 < 2 ^ 64) :
    let X := chain9 m1 top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9
    X.getMem x25 = v9 ∧ X.getMem (x25 + 8#64) = v8 ∧ X.getMem (x25 + 16#64) = v7 ∧
      X.getMem (x25 + 24#64) = v4 ∧ X.getMem (x25 + 32#64) = v5 ∧ X.getMem (x25 + 40#64) = v6 := by
  intro X
  have f : ∀ o : Nat, o + 8 ≤ 48 → (x25 + BitVec.ofNat 64 o).toNat = x25.toNat + o :=
    fun o ho => toNat_add_ofNat (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b h => Tactic.ne_of_toNat h
  have f8 := f 8 (by omega)
  have f16 := f 16 (by omega)
  have f24 := f 24 (by omega)
  have f32 := f 32 (by omega)
  have f40 := f 40 (by omega)
  simp only [X, chain9]
  refine ⟨MachineState.getMem_setMem_eq .., ?_, ?_, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [f8]; omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [f16]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f16, f8]; omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [f24]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f24, f8]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f24, f16]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f24, f40]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f24, f32]; omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [f32]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f32, f8]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f32, f16]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f32, f40]; omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by rw [f40]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f40, f8]; omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by rw [f40, f16]; omega)), MachineState.getMem_setMem_eq]

/-- **`Keep5` across the clone and the nine stores**, outside the claims' spare capacity, the claim at the length. -/
theorem keep5_chain {top q c l x25 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word} {M m1 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hl : l.toNat < c.toNat) (hqc : q.toNat + 48 * c.toNat ≤ (env.next M).toNat)
    (e25 : x25.toNat = q.toNat + 48 * l.toNat)
    (hnm1 : (env.next M).toNat ≤ (env.next m1).toNat)
    (hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat)
    (hbel : ∀ a : Word, a.toNat < (env.next M).toNat → m1.getMem a = M.getMem a)
    (hfr : ∀ a : Word, top.toNat - 1264 ≤ a.toNat → ¬ InRange (top + 18446744073709551464#64) 24 a →
      m1.getMem a = M.getMem a) :
    Keep5 env top M (chain9 m1 top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9) (q.toNat + 48 * l.toNat)
      (q.toNat + 48 * c.toNat) := by
  have hlay := env.layout
  have ehs : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have nH : ∀ a : Word, a.toNat < top.toNat - 152 ∨ top.toNat - 128 ≤ a.toNat →
      ¬ InRange (top + 18446744073709551464#64) 24 a := fun a h h' => by unfold InRange at h'; rw [ehs] at h'; omega
  have hg : ∀ b : Word, (b.toNat < top.toNat - 128 ∨ top.toNat - 104 ≤ b.toNat) →
      (b.toNat < x25.toNat ∨ x25.toNat + 48 ≤ b.toNat) →
      (chain9 m1 top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem b = m1.getMem b :=
    fun b hb hc => chain9_get (by omega) (by have := (env.next M).isLt; omega) hb hc
  have hnX : env.next (chain9 m1 top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9) = env.next m1 := by
    unfold Env.next; exact hg _ (.inl (by omega)) (.inr (by omega))
  refine ⟨by rw [hnX]; exact hnm1, fun b hb ho => ?_, fun b hb => ?_, fun b hb => ?_⟩
  · rw [hg b (.inl (by omega)) (by omega)]; exact hbel b hb
  · rw [hg b (.inr (by omega)) (.inr (by omega))]; exact hfr b (by omega) (nH b (.inr (by omega)))
  · unfold PW at hb
    rw [hg b (.inl (by omega)) (.inr (by omega))]; exact hfr b (by omega) (nH b (.inl (by omega)))

/-- **The new claim at the length**, kept by every memory `Keep5` to the stores' outside the smaller spare
    capacity: its words the stores', its point the clone's (fresh, or empty at `8`). -/
theorem ccAt_chain {top q c l x25 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word} {M m1 X' : MachineState}
    {pt : List E} {col : Nat} {val : E}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hl : l.toNat < c.toNat) (hqc : q.toNat + 48 * c.toNat ≤ (env.next M).toNat)
    (hx25 : x25 = q + BitVec.ofNat 64 (48 * l.toNat))
    (hnm1 : (env.next M).toNat ≤ (env.next m1).toNat) (hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat)
    (hV1 : VecT env m1 (top + 18446744073709551464#64) 16)
    (hlen1 : (vecLen m1 (top + 18446744073709551464#64)).toNat = pt.length)
    (hD : DstT env (pt.map Model.limbs) top M m1)
    (hv4 : v4 = BitVec.ofNat 64 col) (hcol : col < 2 ^ 64) (hv5 : v5 = (Model.limbs val).1)
    (hv6 : v6 = (Model.limbs val).2) (hv7 : v7 = vecLen m1 (top + 18446744073709551464#64))
    (hv8 : v8 = vecPtr m1 (top + 18446744073709551464#64)) (hv9 : v9 = vecCap m1 (top + 18446744073709551464#64))
    (hK : Keep5 env top (chain9 m1 top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9) X' (q.toNat + 48 * (l.toNat + 1))
      (q.toNat + 48 * c.toNat)) :
    ColumnClaimAt env X' (q + BitVec.ofNat 64 (48 * l.toNat)) ⟨col, pt, val⟩ := by
  have hlay := env.layout
  have hnl := (env.next M).isLt
  have e25 : x25.toNat = q.toNat + 48 * l.toNat := by rw [hx25, toNat_add_ofNat (by omega)]
  set X := chain9 m1 top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9 with hX
  have hg : ∀ b : Word, (b.toNat < top.toNat - 128 ∨ top.toNat - 104 ≤ b.toNat) →
      (b.toNat < x25.toNat ∨ x25.toNat + 48 ≤ b.toNat) → X.getMem b = m1.getMem b :=
    fun b hb hc => chain9_get (by omega) (by omega) hb hc
  have hnX : env.next X = env.next m1 := by
    unfold Env.next; exact hg _ (.inl (by omega)) (.inr (by omega))
  obtain ⟨w0, w8, w16, w24, w32, w40⟩ := chain9_words (m1 := m1) (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4)
    (v5 := v5) (v6 := v6) (v7 := v7) (v8 := v8) (v9 := v9) (top := top) (x25 := x25) (by omega)
  have f : ∀ o : Nat, o + 8 ≤ 48 → (x25 + BitVec.ofNat 64 o).toNat = x25.toNat + o :=
    fun o ho => toNat_add_ofNat (by omega)
  have kw : ∀ o : Nat, o + 8 ≤ 48 → X'.getMem (x25 + BitVec.ofNat 64 o) = X.getMem (x25 + BitVec.ofNat 64 o) :=
    fun o ho => hK.2.1 _ (by rw [f o ho, hnX]; omega) (.inl (by rw [f o ho]; omega))
  have k0 : X'.getMem x25 = X.getMem x25 := by have := kw 0 (by omega); rwa [BitVec.add_zero] at this
  -- the clone's buffer kept
  obtain ⟨hE, hfr, h0⟩ := hD
  set P := vecPtr m1 (top + 18446744073709551464#64) with hP
  rw [List.length_map] at hfr h0
  rw [← hx25]
  have hkP : Keeps m1 X' P (Layouts.E.byteSize * (pt.map Model.limbs).length) := by
    intro b hb
    unfold InRange at hb
    simp only [Layouts.E.byteSize, List.length_map] at hb
    rcases hfr with h | ⟨f1, f2⟩
    · omega
    · rw [hK.2.1 b (by rw [hnX]; omega) (.inr (by omega)), hg b (.inl (by omega)) (.inr (by omega))]
  have hlive : env.Live X' P (16 * pt.length) := by
    have := hK.1
    rw [hnX] at this
    unfold Env.Live
    rcases Nat.eq_zero_or_pos pt.length with h | h
    · have := (h0 h).2; unfold Env.Live at this; omega
    · rcases hfr with h' | ⟨-, f2⟩
      · omega
      · omega
  have ep : vecPtr X' x25 = P := by
    unfold vecPtr; rw [show Layouts.Vec.ptr = 8 from rfl, kw 8 (by omega)]; exact w8.trans hv8
  have ec : vecCap X' x25 = vecCap m1 (top + 18446744073709551464#64) := by
    unfold vecCap; rw [show Layouts.Vec.cap = 0 from rfl, BitVec.add_zero, k0]; exact w0.trans hv9
  have el : vecLen X' x25 = BitVec.ofNat 64 pt.length := by
    unfold vecLen; rw [show Layouts.Vec.len = 16 from rfl, kw 16 (by omega), w16, hv7]
    apply BitVec.eq_of_toNat_eq; rw [hlen1, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by have := (vecLen m1 (top + 18446744073709551464#64)).isLt; omega)).symm
  obtain ⟨-, ⟨-, -, -, hcl⟩, hlc⟩ := hV1
  rw [Runtime.GrowOne.rvCapAt_eq, ← Runtime.VecHdrT.vecCap_eq] at hcl
  refine ⟨?_, hcol, ⟨(vecCap m1 (top + 18446744073709551464#64)).toNat, ?_⟩, ?_, ?_⟩
  · show X'.getMem (x25 + BitVec.ofNat 64 24) = _
    rw [kw 24 (by omega)]; exact w24.trans hv4
  · rw [BitVec.add_zero, ep]
    exact ⟨ep, by rw [ec, BitVec.ofNat_toNat, BitVec.setWidth_eq], by rw [el, List.length_map],
      by show (pt.map Model.limbs).length ≤ _; rw [List.length_map]; omega, by omega, hE.keep hkP⟩
  · rw [BitVec.add_zero, ep]; simpa only [Layouts.E.byteSize] using hlive
  · simp only [EAt, Layouts.ColumnClaim.value, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨?_, ?_⟩
    · rw [kw 32 (by omega)]; exact w32.trans hv5
    · rw [kw 40 (by omega)]; exact w40.trans hv6

/-- **`FLw`'s memory facts across one pass**: the clone of row `k`'s point and the nine stores keep the words `PW`
    and push row `k`'s claim `t` onto the claims robust to the spare capacity. -/
theorem fl_push {top : Word} {Ms M m1 : MachineState}
    {c q l x25 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word} {k t : Nat} {bus : Model.BusResultRust}
    {evs : List (List E × List E)}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hl : l.toNat < c.toNat) (hqc : q.toNat + 48 * c.toNat ≤ (env.next M).toNat)
    (hx25 : x25 = q + BitVec.ofNat 64 (48 * l.toNat))
    (hnm1 : (env.next M).toNat ≤ (env.next m1).toNat) (hnx1 : (env.next m1).toNat ≤ env.heapEnd.toNat)
    (hbel : ∀ a : Word, a.toNat < (env.next M).toNat → m1.getMem a = M.getMem a)
    (hfr : ∀ a : Word, top.toNat - 1264 ≤ a.toNat → ¬ InRange (top + 18446744073709551464#64) 24 a →
      m1.getMem a = M.getMem a)
    (hV1 : VecT env m1 (top + 18446744073709551464#64) 16)
    (hlen1 : (vecLen m1 (top + 18446744073709551464#64)).toNat = (evs.getD k ([], [])).1.length)
    (hD : DstT env ((evs.getD k ([], [])).1.map Model.limbs) top M m1)
    (hk : k < 6) (ht : t < (evs.getD k ([], [])).2.length) (hcol : cb5 k + t < 2 ^ 64)
    (hv4 : v4 = BitVec.ofNat 64 (cb5 k + t)) (hv5 : v5 = (Model.limbs (evs.getD k ([], [])).2[t]).1)
    (hv6 : v6 = (Model.limbs (evs.getD k ([], [])).2[t]).2) (hv7 : v7 = vecLen m1 (top + 18446744073709551464#64))
    (hv8 : v8 = vecPtr m1 (top + 18446744073709551464#64)) (hv9 : v9 = vecCap m1 (top + 18446744073709551464#64))
    (hpm : ∀ b, PW top b → M.getMem b = Ms.getMem b)
    (hcc : CCsS env top M c q l (bus.claims ++ (Model.tableClaimsRust (evs.take k) ++ (rowC k evs).take t))) :
    (∀ b, PW top b → (chain9 m1 top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem b = Ms.getMem b) ∧
      CCsS env top (chain9 m1 top x25 v1 v2 v3 v4 v5 v6 v7 v8 v9) c q (l + 1#64)
        (bus.claims ++ (Model.tableClaimsRust (evs.take k) ++ (rowC k evs).take (t + 1))) := by
  have hnl := (env.next M).isLt
  have e25 : x25.toNat = q.toNat + 48 * l.toNat := by rw [hx25, toNat_add_ofNat (by omega)]
  have hK := keep5_chain (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := v6) (v7 := v7) (v8 := v8)
    (v9 := v9) hlim hl hqc e25 hnm1 hnx1 hbel hfr
  have hcc' := hcc.keep hK
  have htr : t < (rowC k evs).length := by rw [rowC_len]; exact ht
  have hlist : bus.claims ++ (Model.tableClaimsRust (evs.take k) ++ (rowC k evs).take (t + 1)) =
      (bus.claims ++ (Model.tableClaimsRust (evs.take k) ++ (rowC k evs).take t)) ++
        [⟨cb5 k + t, (evs.getD k ([], [])).1, (evs.getD k ([], [])).2[t]⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem htr, rowC_get hk ht]
    simp
  refine ⟨fun b hb => (hK.2.2.2 b hb).trans (hpm b hb), ?_⟩
  rw [hlist]
  refine CCsS.push hcc' hl (by unfold Env.Live; have := hK.1; omega) fun X' hX' => ?_
  exact ccAt_chain hlim hl hqc hx25 hnm1 hnx1 hV1 hlen1 hD hv4 hcol hv5 hv6 hv7 hv8 hv9 hX'

/-! ## Row `k` at the pass's memory -/

/-- **Row `k` of the rows at a memory `Rl` to `Ms`** keeping `PW`, from `Sep5` at `Ms`. -/
theorem row_at {bc : Model.BytecodeRust} {top : Word} {Ms M : MachineState} {c0 q0 rq rn : Word} {g : Gh}
    {bus : Model.BusResultRust} {evs : List (List E × List E)} {k : Nat}
    (hsep : Sep5 env bc top Ms c0 q0 rq rn g bus evs)
    (hrl : WalkT.Rl env top Ms M q0.toNat (q0.toNat + 48 * c0.toNat))
    (hpm : ∀ b, PW top b → M.getMem b = Ms.getMem b) (hk : k < rn.toNat) :
    k < evs.length ∧ Spec.Bus.EvaluationsAt env M (rq + BitVec.ofNat 64 (48 * k)) (evs.getD k ([], [])) := by
  obtain ⟨-, ⟨hrn, hA⟩, -⟩ := hsep M hrl fun b hb => hpm b (pw_of_w5f hb)
  have hke : k < evs.length := by
    rw [hrn, BitVec.toNat_ofNat] at hk; exact lt_of_lt_of_le hk (Nat.mod_le _ _)
  refine ⟨hke, ?_⟩
  rw [List.getD_eq_getElem _ _ hke]
  exact hA k hke

/-- **A row's two vectors as words** at `a`: the point's buffer (the word at `a + 8`) holding it, its length (at
    `a + 16`); the values' buffer (at `a + 32`) holding them, their length (at `a + 40`). -/
theorem row_words {M : MachineState} {a : Word} {e : List E × List E} (h : Spec.Bus.EvaluationsAt env M a e) :
    EListAt M (M.getMem (a + BitVec.ofNat 64 8)) (e.1.map Model.limbs) ∧
      M.getMem (a + BitVec.ofNat 64 16) = BitVec.ofNat 64 e.1.length ∧
      env.Live M (M.getMem (a + BitVec.ofNat 64 8)) (16 * e.1.length) ∧
      EListAt M (M.getMem (a + BitVec.ofNat 64 32)) (e.2.map Model.limbs) ∧
      M.getMem (a + BitVec.ofNat 64 40) = BitVec.ofNat 64 e.2.length := by
  obtain ⟨⟨p1, c1, v1, l1⟩, ⟨p2, c2, v2, l2⟩⟩ := h
  have e1 := v1.ptr_eq
  have n1 := v1.len_eq
  have e2 := v2.ptr_eq
  have n2 := v2.len_eq
  unfold vecPtr at e1 e2
  unfold vecLen at n1 n2
  simp only [Layouts.VecEVecE.f0, Layouts.VecEVecE.f1, Layouts.Vec.ptr, Layouts.Vec.len, add_add,
    List.length_map] at e1 e2 n1 n2
  refine ⟨by rw [e1]; exact v1.elems, n1, by rw [e1]; simpa only [Layouts.E.byteSize, List.length_map] using l1,
    by rw [e2]; exact v2.elems, n2⟩

/-- **Value `t` of a buffer holding `vs`**: its two limbs at `p + 16 t` and `p + 16 t + 8`. -/
theorem val_words {M : MachineState} {p : Word} {vs : List E} {t : Nat} (h : EListAt M p (vs.map Model.limbs))
    (ht : t < vs.length) :
    M.getMem (p + BitVec.ofNat 64 (16 * t)) = (Model.limbs vs[t]).1 ∧
      M.getMem (p + BitVec.ofNat 64 (16 * t + 8)) = (Model.limbs vs[t]).2 := by
  have h2 := h.2 t (by rw [List.length_map]; exact ht)
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, List.getElem_map, add_add, Nat.add_zero] at h2
  exact h2

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.fl_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.fl_push
