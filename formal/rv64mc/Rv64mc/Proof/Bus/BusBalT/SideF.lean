/-
  Rv64mc.Proof.Bus.BusBalT.SideF

  The side loop's forms kept apart across `add_scaled` into one of them (template label 740): from `FSep` before
  the call, `add_scaled`'s frame (every word below `NEXT` outside its `OutT` kept) and `AddScaledFreshT`'s
  postcondition (the `Form` again, its terms' buffer kept or fresh, its monomials' buffers its own at the entry or
  fresh: `AddScaledFreshT.foot_of_post`), `FSep` holds after it (`fsep_add`). The written `Form`'s heap is its heap
  before and fresh blocks (`self_foot`); every other piece is read through words outside `OutT` (`FSep`'s fourth
  and fifth conjuncts), so it is unchanged (`hdr3`, `foot_congr`).

  ## Main results

  * `self_foot`, `hdr3`, `foot_congr`, `fsep_add` (also `BusFormsT` after the call, and every piece one before or
    fresh)
-/

import Rv64mc.Proof.Bus.BusBalT.SideStmt
import Rv64mc.Proof.Layout.AddScaledFreshT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.PairT (Apart KeptOrFresh)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)

variable {env : Env}

/-- **The written `Form`'s heap after `add_scaled`**: its heap before, or between `NEXT` before and after. -/
theorem self_foot {M M' : MachineState} {A : Word} (hF' : FormT env M' A) (hkf : KeptOrFresh env M M' A)
    (hg : Layout.AddScaledFreshT.Ghost env M A M') :
    ∀ b, FormFoot M' A b → FormFoot M A b ∨ ((env.next M).toNat ≤ b.toNat ∧ b.toNat < (env.next M').toNat) := by
  intro b hb
  rcases hb with hb | hb
  · rcases hkf with ⟨hp, hc⟩ | hfr
    · left; left; rwa [hp, hc] at hb
    · right
      obtain ⟨-, ⟨-, -, h3, -⟩, -⟩ := hF'.1
      rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at h3
      unfold InRange at hb
      rcases h3 with h3 | ⟨-, h3, -⟩
      · omega
      · unfold Env.Live at h3; omega
  · rcases Layout.AddScaledFreshT.foot_of_post hF' hg b hb with h | h
    · exact .inl (.inr h)
    · exact .inr h

/-- A header's three words kept: its pointer, length and capacity. -/
theorem hdr3 {M M' : MachineState} {x : Word} (hx : x.toNat + 24 < 2 ^ 64)
    (hk : ∀ c : Word, x.toNat ≤ c.toNat → c.toNat < x.toNat + 24 → M'.getMem c = M.getMem c) :
    vecPtr M' x = vecPtr M x ∧ vecLen M' x = vecLen M x ∧ vecCap M' x = vecCap M x := by
  have e8 : (x + 8#64).toNat = x.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (x + 16#64).toNat = x.toNat + 16 := toNat_add_ofNat (by omega)
  rw [vecPtr_eq, vecPtr_eq, vecLen_eq, vecLen_eq, vecCap_eq, vecCap_eq]
  exact ⟨hk _ (by omega) (by omega), hk _ (by omega) (by omega), hk _ (by omega) (by omega)⟩

/-- **A `Form`'s heap read alike** by a memory agreeing on its header and its terms' buffer. -/
theorem foot_congr {M M' : MachineState} {h : Word} (hlc : (vecLen M h).toNat ≤ (vecCap M h).toNat)
    (hh : vecPtr M' h = vecPtr M h ∧ vecLen M' h = vecLen M h ∧ vecCap M' h = vecCap M h)
    (hq : (vecPtr M h).toNat + 40 * (vecCap M h).toNat < 2 ^ 64)
    (hbuf : ∀ c : Word, InRange (vecPtr M h) (40 * (vecCap M h).toNat) c → M'.getMem c = M.getMem c) :
    ∀ b, FormFoot M' h b ↔ FormFoot M h b := by
  intro b
  obtain ⟨hp, hl, hc⟩ := hh
  unfold FormFoot
  rw [hp, hl, hc]
  refine or_congr Iff.rfl (exists_congr fun t => and_congr_right fun ht => ?_)
  have et : (vecPtr M h + BitVec.ofNat 64 (40 * t)).toNat = (vecPtr M h).toNat + 40 * t := toNat_add_ofNat (by omega)
  have e8 : (vecPtr M h + BitVec.ofNat 64 (40 * t) + 8#64).toNat = (vecPtr M h).toNat + 40 * t + 8 := by
    rw [toNat_add_ofNat (by omega), et]
  have k0 := hbuf (vecPtr M h + BitVec.ofNat 64 (40 * t)) ⟨by omega, by omega⟩
  have k8 := hbuf (vecPtr M h + BitVec.ofNat 64 (40 * t) + 8#64) ⟨by omega, by omega⟩
  simp only [vecPtr_eq, vecCap_eq] at k0 k8 ⊢
  rw [k0, k8]

/-- **`FSep` and `BusFormsT` across `add_scaled` into the `Form` `s0` of the `Vec<Form>` `o`**, from the frame
    (`hk`: every word below `NEXT` outside `AddScaledT.OutT` kept) and `AddScaledFreshT`'s postcondition; every
    piece after is one before or fresh. -/
theorem fsep_add {W P : Word} {n o s0 : Nat} {M M' : MachineState}
    (hF : FSep env W M P n) (hBF : BusFormsT env M P n) (hW : W.toNat ≤ (env.next M).toNat)
    (ho : o < n) (hs : s0 < (vecLen M (P + BitVec.ofNat 64 (24 * o))).toNat)
    (hN : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ c : Word, c.toNat < (env.next M).toNat →
      ¬ InRange (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0)) 24 c →
      ¬ InRange (vecPtr M (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0)))
        (40 * (vecCap M (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0))).toNat) c →
      M'.getMem c = M.getMem c)
    (hF' : FormT env M' (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0)))
    (hkf : KeptOrFresh env M M' (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0)))
    (hg : Layout.AddScaledFreshT.Ghost env M (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0))
      M') :
    FSep env W M' P n ∧ BusFormsT env M' P n ∧
      ∀ b, FPiece M' P n b → FPiece M P n b ∨ ((env.next M).toNat ≤ b.toNat ∧ b.toNat < (env.next M').toNat) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hF
  have hNx := (env.next M).isLt
  have hP : n ≠ 0 → P.toNat + 24 * n ≤ (env.next M).toNat := fun hn => by
    rcases hBF.1 with h | ⟨-, -, h⟩
    · omega
    · exact h
  have eE : ∀ i, i < n → (P + BitVec.ofNat 64 (24 * i)).toNat = P.toNat + 24 * i := fun i hi =>
    toNat_add_ofNat (by have := hP (by omega); omega)
  have hB : ∀ i, i < n → (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat = 0 ∨
      (vecPtr M (P + BitVec.ofNat 64 (24 * i))).toNat + 24 * (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat ≤
        (env.next M).toNat := fun i hi => by
    rcases (vecT_buf (hBF.2 i hi).1).1 with h | ⟨-, h, -⟩
    · exact .inl h
    · unfold Env.Live at h; exact .inr (by omega)
  have eH : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)).toNat =
        (vecPtr M (P + BitVec.ofNat 64 (24 * i))).toNat + 24 * s := fun i s hi hs' =>
    toNat_add_ofNat (by rcases hB i hi with h | h <;> omega)
  have hT : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      (vecLen M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s))).toNat ≤
        (vecCap M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s))).toNat ∧
      (vecPtr M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s))).toNat +
        40 * (vecCap M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s))).toNat < 2 ^ 64 :=
    fun i s hi hs' => by
      obtain ⟨-, ⟨-, -, b3, -⟩, b5⟩ := ((hBF.2 i hi).2 s hs').1
      rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at b3
      refine ⟨b5, ?_⟩
      rcases b3 with b | ⟨-, b, -⟩
      · omega
      · unfold Env.Live at b; omega
  -- the written `Form`'s header lies in its `Vec<Form>`'s buffer
  have hsub : ∀ c : Word, InRange (vecPtr M (P + BitVec.ofNat 64 (24 * o)) + BitVec.ofNat 64 (24 * s0)) 24 c →
      InRange (vecPtr M (P + BitVec.ofNat 64 (24 * o))) (24 * (vecLen M (P + BitVec.ofNat 64 (24 * o))).toNat) c :=
    fun c hc => by
      have e := eH o s0 ho hs
      unfold InRange at hc ⊢
      omega
  -- the headers of the `Vec<Form>`s kept
  have hAw : ∀ i, i < n → ∀ c : Word, (P + BitVec.ofNat 64 (24 * i)).toNat ≤ c.toNat →
      c.toNat < (P + BitVec.ofNat 64 (24 * i)).toNat + 24 → M'.getMem c = M.getMem c := fun i hi c hc1 hc2 => by
    have e := eE i hi
    have hPn := hP (by omega)
    refine hk c (by omega) (fun hc => ?_) (fun hc => ?_)
    · rcases h2 o ho with h | h
      · omega
      · have := hsub c hc; unfold InRange at this; unfold Spec.Transcript.Apart at h; omega
    · exact (h4 o s0 c ho hs (.inl hc)).1 ⟨by omega, by omega⟩
  have hA : ∀ i, i < n → vecPtr M' (P + BitVec.ofNat 64 (24 * i)) = vecPtr M (P + BitVec.ofNat 64 (24 * i)) ∧
      vecLen M' (P + BitVec.ofNat 64 (24 * i)) = vecLen M (P + BitVec.ofNat 64 (24 * i)) ∧
      vecCap M' (P + BitVec.ofNat 64 (24 * i)) = vecCap M (P + BitVec.ofNat 64 (24 * i)) := fun i hi => by
    have e := eE i hi
    have hPn := hP (by omega)
    exact hdr3 (by omega) (hAw i hi)
  -- the other `Form`s' headers kept
  have hH : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat → (i ≠ o ∨ s ≠ s0) →
      ∀ c : Word, (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)).toNat ≤ c.toNat →
        c.toNat < (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)).toNat + 24 →
        M'.getMem c = M.getMem c := fun i s hi hs' hne c hc1 hc2 => by
    have e := eH i s hi hs'
    have eo := eH o s0 ho hs
    have hBi := (hB i hi).resolve_left (by omega)
    refine hk c (by omega) (fun hc => ?_) (fun hc => ?_)
    · unfold InRange at hc
      by_cases hio : i = o
      · subst hio
        rcases hne with h | h
        · exact h rfl
        · rcases Nat.lt_or_ge s s0 with h' | h' <;> omega
      · have hB' : ∀ a b, a < b → b < n → Layout.FromElemVecFormT.BufApart M (P + BitVec.ofNat 64 (24 * a))
            (P + BitVec.ofNat 64 (24 * b)) := h3
        have hBo := (hB o ho).resolve_left (by omega)
        rcases Nat.lt_or_ge i o with h' | h'
        · rcases hB' i o h' ho with h | h | h
          · omega
          · omega
          · unfold Apart at h; omega
        · rcases hB' o i (by omega) hi with h | h | h
          · omega
          · omega
          · unfold Apart at h; omega
    · exact (h4 o s0 c ho hs (.inl hc)).2 i hi ⟨by omega, by omega⟩
  -- the other `Form`s' terms' buffers kept
  have hBw : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat → (i ≠ o ∨ s ≠ s0) →
      ∀ c : Word, InRange (vecPtr M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)))
        (40 * (vecCap M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s))).toNat) c →
        M'.getMem c = M.getMem c := fun i s hi hs' hne c hc => by
    have hfc : FormFoot M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) c := .inl hc
    refine hk c ((h1 c (.inr (.inr ⟨i, s, hi, hs', hfc⟩))).2) (fun hc' => ?_) (fun hc' => ?_)
    · exact (h4 i s c hi hs' hfc).2 o ho (hsub c hc')
    · exact h5 o s0 i s c ho hi hs hs' (by rcases hne with h | h <;> [exact .inl (Ne.symm h); exact .inr (Ne.symm h)])
        (.inl hc') hfc
  -- the other `Form`s' heaps read alike
  have hFF : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat → (i ≠ o ∨ s ≠ s0) →
      ∀ b, FormFoot M' (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) b ↔
        FormFoot M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) b :=
    fun i s hi hs' hne => by
      have e := eH i s hi hs'
      have hBi := (hB i hi).resolve_left (by omega)
      obtain ⟨hlc, hq⟩ := hT i s hi hs'
      exact foot_congr hlc (hdr3 (by omega) (hH i s hi hs' hne)) hq (hBw i s hi hs' hne)
  -- every `Form`'s heap after: its heap before, or (the written one) fresh
  have foot' : ∀ i s b, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      FormFoot M' (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) b →
      FormFoot M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) b ∨
        (i = o ∧ s = s0 ∧ (env.next M).toNat ≤ b.toNat ∧ b.toNat < (env.next M').toNat) :=
    fun i s b hi hs' hb => by
      by_cases hne : i ≠ o ∨ s ≠ s0
      · exact .inl ((hFF i s hi hs' hne b).1 hb)
      · obtain ⟨rfl, rfl⟩ : i = o ∧ s = s0 := by omega
        rcases self_foot hF' hkf hg b hb with h | h
        · exact .inl h
        · exact .inr ⟨rfl, rfl, h⟩
  have piece' : ∀ b, FPiece M' P n b → FPiece M P n b ∨
      ((env.next M).toNat ≤ b.toNat ∧ b.toNat < (env.next M').toNat) := by
    intro b hb
    rcases hb with hb | ⟨i, hi, hb⟩ | ⟨i, s, hi, hs', hb⟩
    · exact .inl (.inl hb)
    · rw [(hA i hi).1, (hA i hi).2.1] at hb
      exact .inl (.inr (.inl ⟨i, hi, hb⟩))
    · rw [(hA i hi).1] at hb
      rw [(hA i hi).2.1] at hs'
      rcases foot' i s b hi hs' hb with h | ⟨-, -, h⟩
      · exact .inl (.inr (.inr ⟨i, s, hi, hs', h⟩))
      · exact .inr h
  refine ⟨⟨fun b hb => ?_, fun i hi => ?_, fun i i' hii hi' => ?_, fun i s b hi hs' hb => ?_,
    fun i s i' s' b hi hi' hs' hs'' hne hb hb' => ?_⟩, ⟨?_, fun i hi => ?_⟩, piece'⟩
  · rcases piece' b hb with h | h
    · have := h1 b h; omega
    · omega
  · rw [(hA i hi).1, (hA i hi).2.1]; exact h2 i hi
  · unfold Layout.FromElemVecFormT.BufApart
    rw [(hA i (by omega)).1, (hA i (by omega)).2.1, (hA i' hi').1, (hA i' hi').2.1]
    exact h3 i i' hii hi'
  · rw [(hA i hi).1] at hb
    rw [(hA i hi).2.1] at hs'
    rcases foot' i s b hi hs' hb with h | ⟨-, -, h⟩
    · refine ⟨(h4 i s b hi hs' h).1, fun i' hi'' => ?_⟩
      rw [(hA i' hi'').1, (hA i' hi'').2.1]
      exact (h4 i s b hi hs' h).2 i' hi''
    · refine ⟨fun hb' => ?_, fun i' hi'' hb' => ?_⟩
      · have := hP (by omega); unfold InRange at hb'; omega
      · rw [(hA i' hi'').1, (hA i' hi'').2.1] at hb'
        rcases hB i' hi'' with h' | h'
        · unfold InRange at hb'; omega
        · unfold InRange at hb'; omega
  · rw [(hA i hi).1] at hb
    rw [(hA i' hi').1] at hb'
    rw [(hA i hi).2.1] at hs'
    rw [(hA i' hi').2.1] at hs''
    rcases foot' i s b hi hs' hb with h | ⟨e1, e2, h⟩ <;> rcases foot' i' s' b hi' hs'' hb' with h' | ⟨e1', e2', h'⟩
    · exact h5 i s i' s' b hi hi' hs' hs'' hne h h'
    · have := (h1 b (.inr (.inr ⟨i, s, hi, hs', h⟩))).2; omega
    · have := (h1 b (.inr (.inr ⟨i', s', hi', hs'', h'⟩))).2; omega
    · subst e1 e2 e1' e2'; rcases hne with h | h <;> exact h rfl
  · rcases hBF.1 with h | ⟨h, h', h''⟩
    · exact .inl h
    · exact .inr ⟨h, h', by omega⟩
  · refine ⟨vecT_keep (hBF.2 i hi).1 hN (hAw i hi), fun s hs' => ?_⟩
    rw [(hA i hi).1]
    rw [(hA i hi).2.1] at hs'
    by_cases hne : i ≠ o ∨ s ≠ s0
    · have e := eH i s hi hs'
      have hBi := (hB i hi).resolve_left (by omega)
      have hlc := (hT i s hi hs').1
      exact ((hBF.2 i hi).2 s hs').keep hN (fun c h1' h2' => hH i s hi hs' hne c h1' h2')
        fun c h1' h2' => hBw i s hi hs' hne c ⟨h1', by omega⟩
    · obtain ⟨rfl, rfl⟩ : i = o ∧ s = s0 := by omega
      exact hF'

end Rv64mc.Proof.Bus.BusBalT

/-- info: 'Rv64mc.Proof.Bus.BusBalT.fsep_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalT.fsep_add
