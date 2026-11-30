/-
  Rv64mc.Proof.Bus.BusBalW.Side.FormsK

  **The forms' values read only their pieces**: the `Vec<Vec<Form>>` at a frame header holds the same forms at any
  later memory that keeps the header, every piece of the forms (`BusBalT.FPiece`: the buffer, each element's buffer,
  each `Form`'s terms and monomials) and `NEXT` no lower (`formsV_congr`). The side loop's tail writes the totals'
  buffer, apart from every piece (`TotOk`), so the forms' values survive the push. The term and `Form` steps
  (`termIn_keepF`, `formIn_keepF`) are `Layout.FormInKeep`'s, over each buffer instead of a whole region.

  ## Main results

  * `termIn_keepF`, `formIn_keepF`, `formsV_congr`
-/

import Rv64mc.Proof.Bus.BusBalT.Fin
import Rv64mc.Spec.Bus.Repr

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Layout
open Rv64mc.Proof.Bus.BusBalT (FPiece FormFoot)
open Rv64mc.Spec.Bus

variable {m m' : MachineState}

/-- **A vector header kept**, its elements read by another predicate. -/
theorem vecAt_keepE {α : Type} {E E' : MachineState → Word → List α → Prop} {a ptr : Word} {cap : Nat}
    {xs : List α} (h : VecAt E m a ptr cap xs) (ha : a.toNat + Layouts.Vec.byteSize < 2 ^ 64)
    (hk : Keeps m m' a Layouts.Vec.byteSize) (he : E m ptr xs → E' m' ptr xs) : VecAt E' m' a ptr cap xs :=
  have h' := (⟨h.ptr_eq, h.cap_eq, h.len_eq, h.len_le, h.cap_lt, trivial⟩ :
    VecAt (fun _ _ _ => True) m a ptr cap xs).keep ha hk fun _ => trivial
  ⟨h'.ptr_eq, h'.cap_eq, h'.len_eq, h'.len_le, h'.cap_lt, he h.elems⟩

/-- **A term kept** by its 40 bytes and its monomial's buffer, its region's top raised. -/
theorem termIn_keepF {lo hi hi' a : Word} {t : List Nat × E} (h : TermIn lo hi m a t) (hh : hi.toNat ≤ hi'.toNat)
    (ha : a.toNat + 40 < 2 ^ 64) (hk : Keeps m m' a 40)
    (hb : ∀ b, InRange (vecPtr m a) (8 * (vecCap m a).toNat) b → m'.getMem b = m.getMem b) :
    TermIn lo hi' m' a t := by
  obtain ⟨q, cap, hv, hbuf, he⟩ := h
  have hq := hv.ptr_eq
  have hc := hv.cap_eq
  have hcl := hv.cap_lt
  have hll := hv.len_le
  have ec : (vecCap m a).toNat = cap := by rw [hc, BitVec.toNat_ofNat]; omega
  refine ⟨q, cap, hv.keep (by simp only [Layouts.Vec.byteSize]; omega)
    (fun b hb' => hk b ⟨hb'.1, by have := hb'.2; simp only [Layouts.Vec.byteSize] at this; omega⟩)
    (fun hw => hw.keep fun b hb' => hb b ?_), ?_, he.keep ?_ ?_⟩
  · rw [hq, ec]; unfold InRange at hb' ⊢; simp only [List.length_map] at hb'
    exact ⟨hb'.1, by have := Nat.mul_le_mul_left 8 hll; omega⟩
  · exact hbuf.imp_right fun ⟨h1, h2⟩ => ⟨h1, by omega⟩
  · simp only [Layouts.VecUsizeE.f1, Layouts.E.byteSize]; rw [toNat_add_ofNat (by omega)]; omega
  · intro b hb'
    unfold InRange at hb'
    simp only [Layouts.VecUsizeE.f1, Layouts.E.byteSize] at hb'
    rw [toNat_add_ofNat (by omega)] at hb'
    exact hk b ⟨by omega, by omega⟩

/-- **A `Form` kept** by its header and its footprint (`FormFoot`), its region's top raised. -/
theorem formIn_keepF {lo hi hi' a : Word} {f : Form} (h : FormIn lo hi m a f) (hh : hi.toNat ≤ hi'.toNat)
    (ha : a.toNat + 24 < 2 ^ 64) (hk : Keeps m m' a 24) (hf : ∀ b, FormFoot m a b → m'.getMem b = m.getMem b) :
    FormIn lo hi' m' a f := by
  obtain ⟨q, cap, hv, hbuf⟩ := h
  have hq := hv.ptr_eq
  have hc := hv.cap_eq
  have hcl := hv.cap_lt
  have hll := hv.len_le
  have ec : (vecCap m a).toNat = cap := by rw [hc, BitVec.toNat_ofNat]; omega
  have el : (vecLen m a).toNat = f.terms.length := by rw [hv.len_eq, BitVec.toNat_ofNat]; omega
  refine ⟨q, cap, vecAt_keepE hv (by simp only [Layouts.Vec.byteSize]; omega)
    (by simpa [Layouts.Vec.byteSize] using hk) (fun he => ⟨he.1, fun j hj => ?_⟩),
    hbuf.imp_right fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
  have hb1 := he.1
  simp only [Layouts.VecUsizeE.byteSize] at hb1 ⊢
  have hjl : 40 * j + 40 ≤ 40 * f.terms.length := by
    have := Nat.mul_le_mul_left 40 (show j + 1 ≤ f.terms.length by omega); rw [Nat.mul_succ] at this; exact this
  have ej : (q + BitVec.ofNat 64 (40 * j)).toNat = q.toNat + 40 * j := toNat_add_ofNat (by omega)
  refine termIn_keepF (he.2 j hj) hh (by rw [ej]; omega) (fun b hb' => hf b (.inl ?_)) (fun b hb' => hf b (.inr ?_))
  · rw [hq, ec]; unfold InRange at hb' ⊢; rw [ej] at hb'
    exact ⟨by omega, by have := Nat.mul_le_mul_left 40 hll; omega⟩
  · exact ⟨j, by omega, by rw [hq]; exact hb'⟩

/-- **The forms kept by their pieces**: the `Vec<Vec<Form>>` at `H` holds `fss` at `M'` when `M'` keeps its header,
    every piece of the forms and `NEXT` no lower. -/
theorem formsV_congr {env : Env} {H : Word} {M M' : MachineState} {fss : List (List Form)}
    (h : LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M H fss)
    (hH : H.toNat + 24 < 2 ^ 64) (hkH : Keeps M M' H 24) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hp : ∀ c, FPiece M (vecPtr M H) (vecLen M H).toNat c → M'.getMem c = M.getMem c) :
    LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M' H fss := by
  obtain ⟨P, cap, hv, hl⟩ := h
  have hnx := (env.next M).isLt
  unfold Env.Live at hl
  simp only [Layouts.Vec.byteSize] at hl ⊢
  have hP := hv.ptr_eq
  have eL : (vecLen M H).toNat = fss.length := by
    rw [hv.len_eq, BitVec.toNat_ofNat]; have := hv.len_le; have := hv.cap_lt; omega
  refine ⟨P, cap, hv.keep (by simp only [Layouts.Vec.byteSize]; omega) (by simpa [Layouts.Vec.byteSize] using hkH)
    (fun hA i hi => ?_), by unfold Env.Live; omega⟩
  have hi24 : 24 * i + 24 ≤ 24 * fss.length := by
    have := Nat.mul_le_mul_left 24 (show i + 1 ≤ fss.length by omega); rw [Nat.mul_succ] at this; exact this
  have ei : (P + BitVec.ofNat 64 (24 * i)).toNat = P.toNat + 24 * i := toNat_add_ofNat (by omega)
  rw [hP, eL] at hp
  obtain ⟨Qp, c2, hv2, hl2⟩ := hA i hi
  unfold Env.Live at hl2
  rw [show Layouts.Form.byteSize = 24 from rfl] at hl2
  change VecAt (ArrayAt 24 (LiveFormAt env)) M (P + BitVec.ofNat 64 (24 * i)) Qp c2 fss[i] at hv2
  show LiveVecAt env 24 (ArrayAt 24 (LiveFormAt env)) M' (P + BitVec.ofNat 64 (24 * i)) fss[i]
  have hQ := hv2.ptr_eq
  have eL2 : (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat = fss[i].length := by
    rw [hv2.len_eq, BitVec.toNat_ofNat]; have := hv2.len_le; have := hv2.cap_lt; omega
  rw [← eL2] at hl2
  refine ⟨Qp, c2, hv2.keep (by simp only [Layouts.Vec.byteSize]; omega) (fun b hb => hp b (.inl ?_))
    (fun hB s hs => ?_), by unfold Env.Live; rw [← eL2]; omega⟩
  · unfold InRange at hb ⊢; simp only [Layouts.Vec.byteSize] at hb; rw [ei] at hb; omega
  rw [← eL2] at hs
  have hs24 : 24 * s + 24 ≤ 24 * (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat := by
    have := Nat.mul_le_mul_left 24 (show s + 1 ≤ (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat by omega)
    rw [Nat.mul_succ] at this; exact this
  have es : (Qp + BitVec.ofNat 64 (24 * s)).toNat = Qp.toNat + 24 * s := toNat_add_ofNat (by omega)
  refine formIn_keepF (hB s (by omega)) hn (by rw [es]; omega)
    (fun b hb => hp b (.inr (.inl ⟨i, hi, ?_⟩))) (fun b hb => hp b (.inr (.inr ⟨i, s, hi, hs, ?_⟩)))
  · rw [hQ]; unfold InRange at hb ⊢; rw [es] at hb; omega
  · rw [hQ]; exact hb

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.formsV_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.formsV_congr
