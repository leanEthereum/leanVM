/-
  Rv64mc.Proof.Bus.BusBalW.Block.Keep

  What keeps the block loop's values (`VB`): a `Form`'s value is read through its header and its heap
  (`formIn_foot`), so the forms' values, and `FormsSep`, through the pieces of the forms and their header in the
  frame (`formsV_congr`, `formsSep_congr`); a buffer of `E`s through its words (`dataAt_congr`). `vb_congr` bundles
  them: a memory agreeing on every piece, on the frame's words `VB` reads and on the four buffers keeps `VB`, and
  `vb_low` the same for a memory agreeing below a bound over all of them and on the frame below the constant form.

  ## Main definitions

  * `Low`, `SB`, `KO`

  ## Main results

  * `formIn_foot`, `formsV_congr`, `formsSep_congr`, `dataAt_congr`, `vb_congr`, `frame_static`, `vb_low`
-/

import Rv64mc.Proof.Bus.BusBalW.Joins

namespace Rv64mc.Proof.Bus.BusBalW.Block

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Bus.BusBalT (FH FPiece FormFoot FSep BusFormsT)
open Rv64mc.Spec.Bus
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq vecCap_eq)

variable {env : Env}

/-- **A `Form` kept** by a memory agreeing on its header's three words and on its heap (`FormFoot`). -/
theorem formIn_foot {lo hi h : Word} {M M' : MachineState} {f : Form} (hF : FormIn lo hi M h f)
    (hhd : ∀ j, j < 3 → M'.getMem (h + BitVec.ofNat 64 (8 * j)) = M.getMem (h + BitVec.ofNat 64 (8 * j)))
    (hft : ∀ b, FormFoot M h b → M'.getMem b = M.getMem b) : FormIn lo hi M' h f := by
  obtain ⟨q, cap, hv, hb⟩ := hF
  have hp : vecPtr M h = q := hv.ptr_eq
  have hc : vecCap M h = BitVec.ofNat 64 cap := hv.cap_eq
  have hcl := hv.cap_lt
  have hle := hv.len_le
  have hl : vecLen M h = BitVec.ofNat 64 f.terms.length := hv.len_eq
  refine ⟨q, cap, Layout.FormInKeep.vecAt_move hv hhd fun he => ⟨he.1, fun k hk => ?_⟩, hb⟩
  have hq : q.toNat + 40 * cap < 2 ^ 64 := by
    rcases hb with h0 | ⟨-, h2⟩
    · omega
    · have := hi.isLt; simp only [Layouts.VecUsizeE.byteSize] at h2; omega
  have hkc : k < cap := by omega
  have eT : (q + BitVec.ofNat 64 (40 * k)).toNat = q.toNat + 40 * k := toNat_add_ofNat (by omega)
  have hT := he.2 k hk
  simp only [Layouts.VecUsizeE.byteSize] at hT ⊢
  obtain ⟨q', cap', hv', -, -⟩ := hT
  have hw' := hv'.elems.1
  have hle' := hv'.len_le
  have hcl' := hv'.cap_lt
  simp only [List.length_map] at hw'
  refine Layout.AddScaledVals.termIn_keep' (he.2 k hk) (fun o ho _ => hft _ (.inl ?_)) fun kk hkk => ?_
  · rw [hp, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    constructor <;> rw [toNat_add_ofNat (by omega), eT] <;> omega
  · refine hft _ (.inr ⟨k, ?_, ?_⟩)
    · rw [hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk
    · have e8 : M.getMem (q + BitVec.ofNat 64 (40 * k) + 8#64) = q' := hv'.ptr_eq
      have ec : vecCap M (q + BitVec.ofNat 64 (40 * k)) = BitVec.ofNat 64 cap' := hv'.cap_eq
      rw [hp, ec, vecPtr_eq, e8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      constructor <;> rw [toNat_add_ofNat (by omega)] <;> omega

/-- **The forms' values kept** by a memory agreeing on their header (in the frame) and on every piece, `NEXT` no
    lower. -/
theorem formsV_congr {H : Word} {M M' : MachineState} {fs : List (List Form)}
    (hV : LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M H fs)
    (hBF : BusFormsT env M (vecPtr M H) (vecLen M H).toNat)
    (hN : (env.next M).toNat ≤ (env.next M').toNat)
    (hH : ∀ j, j < 3 → M'.getMem (H + BitVec.ofNat 64 (8 * j)) = M.getMem (H + BitVec.ofNat 64 (8 * j)))
    (hk : ∀ c, FPiece M (vecPtr M H) (vecLen M H).toNat c → M'.getMem c = M.getMem c) :
    LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M' H fs := by
  obtain ⟨ptr, cap, hv, hl⟩ := hV
  have ep : vecPtr M H = ptr := hv.ptr_eq
  have hcl := hv.cap_lt
  have hle := hv.len_le
  have en : (vecLen M H).toNat = fs.length := by
    rw [hv.len_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ep, en] at hBF hk
  refine ⟨ptr, cap, Layout.FormInKeep.vecAt_move hv hH fun he i hi => ?_, ?_⟩
  · have hn : ptr.toNat + 24 * fs.length ≤ (env.next M).toNat := by
      rcases hBF.1 with h0 | ⟨-, -, h0⟩
      · omega
      · exact h0
    have hnx := (env.next M).isLt
    have eI : (ptr + BitVec.ofNat 64 (24 * i)).toNat = ptr.toNat + 24 * i := toNat_add_ofNat (by omega)
    obtain ⟨p2, c2, hv2, hl2⟩ := he i hi
    have hcl2 := hv2.cap_lt
    have hle2 := hv2.len_le
    have ep2 : vecPtr M (ptr + BitVec.ofNat 64 (24 * i)) = p2 := hv2.ptr_eq
    have en2 : (vecLen M (ptr + BitVec.ofNat 64 (24 * i))).toNat = fs[i].length := by
      rw [hv2.len_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hhd : ∀ jj, jj < 3 → M'.getMem (ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * jj)) =
        M.getMem (ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (8 * jj)) := fun jj hj =>
      hk _ (.inl (by constructor <;> rw [toNat_add_ofNat (by omega), eI] <;> omega))
    refine ⟨p2, c2, Layout.FormInKeep.vecAt_move hv2 hhd fun he2 s hs => ?_, ?_⟩
    · unfold Env.Live at hl2
      simp only [Layouts.Form.byteSize] at hl2 ⊢
      have eS : (p2 + BitVec.ofNat 64 (24 * s)).toNat = p2.toNat + 24 * s := toNat_add_ofNat (by omega)
      refine Layout.AddScaledVals.formIn_mono (formIn_foot (he2 s hs) (fun jj hj => hk _ (.inr (.inl ⟨i, hi, ?_⟩)))
        fun b hb => hk b (.inr (.inr ⟨i, s, hi, by rw [en2]; exact hs, by rw [ep2]; exact hb⟩))) hN
      rw [ep2, en2]
      constructor <;> rw [toNat_add_ofNat (by omega), eS] <;> omega
    · unfold Env.Live at hl2 ⊢; omega
  · unfold Env.Live at hl ⊢; omega

/-- **The forms' parts**: their count and buffer, the `Vec<Form>` `i`'s length and buffer, its `Form` `s`. -/
theorem forms_get {H : Word} {M : MachineState} {fs : List (List Form)}
    (hV : LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M H fs) {i s : Nat}
    (hi : i < fs.length) (hs : s < fs[i].length) :
    (vecLen M H).toNat = fs.length ∧ (vecPtr M H).toNat + 24 * fs.length ≤ (env.next M).toNat ∧
      (vecLen M (vecPtr M H + BitVec.ofNat 64 (24 * i))).toNat = fs[i].length ∧
      (vecPtr M (vecPtr M H + BitVec.ofNat 64 (24 * i))).toNat + 24 * fs[i].length ≤ (env.next M).toNat ∧
      LiveFormAt env M (FHd M (vecPtr M H) i s) fs[i][s] := by
  obtain ⟨ptr, cap, hv, hl⟩ := hV
  have ep : vecPtr M H = ptr := hv.ptr_eq
  have hcl := hv.cap_lt
  have hle := hv.len_le
  obtain ⟨p2, c2, hv2, hl2⟩ := hv.elems i hi
  have hcl2 := hv2.cap_lt
  have hle2 := hv2.len_le
  have ep2 : vecPtr M (ptr + BitVec.ofNat 64 (24 * i)) = p2 := hv2.ptr_eq
  unfold Env.Live at hl hl2
  simp only [Layouts.Vec.byteSize, Layouts.Form.byteSize] at hl hl2
  refine ⟨by rw [hv.len_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], by rw [ep]; exact hl,
    by rw [ep, hv2.len_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], by rw [ep, ep2]; exact hl2, ?_⟩
  have := hv2.elems s hs
  simp only [FHd, ep, ep2]
  exact this

/-- **A `Form`'s header**: its length, at most its capacity, its terms' buffer within its region. -/
theorem form_parts {lo hi h : Word} {M : MachineState} {f : Form} (hF : FormIn lo hi M h f) :
    (vecLen M h).toNat = f.terms.length ∧ f.terms.length ≤ (vecCap M h).toNat ∧
      ((vecCap M h).toNat = 0 ∨ (lo.toNat ≤ (vecPtr M h).toNat ∧
        (vecPtr M h).toNat + 40 * (vecCap M h).toNat ≤ hi.toNat)) := by
  obtain ⟨q, cap, hv, hb⟩ := hF
  have hcl := hv.cap_lt
  have hle := hv.len_le
  rw [hv.len_eq, hv.cap_eq, hv.ptr_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  refine ⟨rfl, hle, ?_⟩
  rcases hb with h0 | ⟨h1, h2⟩
  · exact .inl h0
  · exact .inr ⟨h1, by simpa using h2⟩

/-- **`FormsSep` kept** by a memory agreeing on the forms' header and on every piece. -/
theorem formsSep_congr {H : Word} {M M' : MachineState} {fs : List (List Form)}
    (hS : FormsSep M (vecPtr M H) fs)
    (hV : LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M H fs)
    (hH : ∀ j, j < 3 → M'.getMem (H + BitVec.ofNat 64 (8 * j)) = M.getMem (H + BitVec.ofNat 64 (8 * j)))
    (hk : ∀ c, FPiece M (vecPtr M H) (vecLen M H).toNat c → M'.getMem c = M.getMem c) :
    FormsSep M' (vecPtr M' H) fs := by
  have eP : vecPtr M' H = vecPtr M H := by have := hH 1 (by omega); simpa [vecPtr] using this
  rw [eP]
  intro i hi s hs t ht
  obtain ⟨en, hn, en2, hn2, hF⟩ := forms_get hV hi hs
  obtain ⟨el, hle, hcb⟩ := form_parts hF
  have hnx := (env.next M).isLt
  generalize hP : vecPtr M H = P at hn hn2 hF hk hS en2 el hle hcb
  have eI : (P + BitVec.ofNat 64 (24 * i)).toNat = P.toNat + 24 * i := toNat_add_ofNat (by omega)
  have kI : ∀ o, o < 24 → M'.getMem (P + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) =
      M.getMem (P + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) := fun o ho =>
    hk _ (.inl (by rw [en]; constructor <;> rw [toNat_add_ofNat (by omega), eI] <;> omega))
  have e1 : vecPtr M' (P + BitVec.ofNat 64 (24 * i)) = vecPtr M (P + BitVec.ofNat 64 (24 * i)) := kI 8 (by omega)
  have eH : FHd M' P i s = FHd M P i s := by simp only [FHd, e1]
  rw [eH]
  generalize hh : FHd M P i s = h at hF el hle hcb
  have eh : h.toNat = (vecPtr M (P + BitVec.ofNat 64 (24 * i))).toNat + 24 * s := by
    rw [← hh]; exact toNat_add_ofNat (by omega)
  have kH : ∀ o, o < 24 → M'.getMem (h + BitVec.ofNat 64 o) = M.getMem (h + BitVec.ofNat 64 o) := fun o ho =>
    hk _ (.inr (.inl ⟨i, by omega, by rw [en2]; constructor <;> rw [toNat_add_ofNat (by omega), eh] <;> omega⟩))
  have ep : vecPtr M' h = vecPtr M h := kH 8 (by omega)
  have ec : vecCap M' h = vecCap M h := by
    have := kH 0 (by omega); simpa [vecCap, Layouts.Vec.cap] using this
  rw [ep, ec]
  have hq : (vecPtr M h).toNat + 40 * (vecCap M h).toNat < 2 ^ 64 := by
    rcases hcb with h0 | ⟨-, h2⟩
    · omega
    · omega
  have eT : (vecPtr M h + BitVec.ofNat 64 (40 * t) + 8#64).toNat = (vecPtr M h).toNat + 40 * t + 8 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have k8 : M'.getMem (vecPtr M h + BitVec.ofNat 64 (40 * t) + 8#64) =
      M.getMem (vecPtr M h + BitVec.ofNat 64 (40 * t) + 8#64) :=
    hk _ (.inr (.inr ⟨i, s, by omega, by rw [en2]; exact hs, by
      have hh' := hh; unfold FHd at hh'; rw [hh']; left; constructor <;> rw [eT] <;> omega⟩))
  have := hS i hi s hs t ht
  rw [hh] at this
  unfold Layout.AddScaledVals.Sep at this ⊢
  rw [k8]
  exact this

/-- **A buffer of `E`s kept** by a memory agreeing on its words, `NEXT` no lower, the pieces after among the pieces
    before. -/
theorem dataAt_congr {top q : Word} {M M' : MachineState} {xs : List E} (h : DataAt env top M q xs)
    (hk : ∀ b, InRange q (16 * xs.length) b → M'.getMem b = M.getMem b)
    (hN : (env.next M).toNat ≤ (env.next M').toNat)
    (hp : ∀ b, FPiece M' (vecPtr M' (FH top)) (vecLen M' (FH top)).toNat b →
      FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat b) : DataAt env top M' q xs := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.keep (by simp only [List.length_map, Layouts.E.byteSize]; exact hk),
    h2.imp_left fun h => by unfold Env.Live at h ⊢; omega, fun b hb hb' => h3 b hb (hp b hb')⟩

/-- **`VB` kept** by a memory agreeing on the forms' header, `known`'s words, every piece and the four buffers,
    `NEXT` no lower. -/
theorem vb_congr {a : Arg} {top : Word} {k : Nat} {M1 : MachineState} {t1 t2 : Word} {x : Fix}
    {fs : List (List Form)} {W : Word} {M M' : MachineState} (hV : VB env a top k M1 t1 t2 x fs M)
    (hF : FSep env W M (vecPtr M (FH top)) (vecLen M (FH top)).toNat)
    (hBF : BusFormsT env M (vecPtr M (FH top)) (vecLen M (FH top)).toNat)
    (hN : (env.next M).toNat ≤ (env.next M').toNat)
    (hH : ∀ j, j < 3 → M'.getMem (FH top + BitVec.ofNat 64 (8 * j)) = M.getMem (FH top + BitVec.ofNat 64 (8 * j)))
    (hk0 : M'.getMem (top + 18446744073709550480#64) = M.getMem (top + 18446744073709550480#64))
    (hk1 : M'.getMem (top + 18446744073709550488#64) = M.getMem (top + 18446744073709550488#64))
    (hk : ∀ c, FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat c → M'.getMem c = M.getMem c)
    (hd : ∀ b, InRange t1 (16 * x.fwSel.length) b ∨ InRange t2 (16 * x.tabSel.length) b ∨
      InRange (ptP top M1) (16 * x.v.point.length) b ∨ InRange (ptW top k M1) (16 * (x.s a k).weights.length) b →
      M'.getMem b = M.getMem b) :
    VB env a top k M1 t1 t2 x fs M' := by
  obtain ⟨d1, d2, d3, d4, e0, e1, hf, hs⟩ := hV
  have eP : vecPtr M' (FH top) = vecPtr M (FH top) := by have := hH 1 (by omega); simpa [vecPtr] using this
  have eL : vecLen M' (FH top) = vecLen M (FH top) := by have := hH 2 (by omega); simpa [vecLen] using this
  have hp : ∀ b, FPiece M' (vecPtr M' (FH top)) (vecLen M' (FH top)).toNat b →
      FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat b := fun b hb => by
    rw [eP, eL] at hb; exact ((BusBalT.fsep_congr hF hBF hN hk).2.2 b).1 hb
  exact ⟨dataAt_congr d1 (fun b hb => hd b (.inl hb)) hN hp,
    dataAt_congr d2 (fun b hb => hd b (.inr (.inl hb))) hN hp,
    dataAt_congr d3 (fun b hb => hd b (.inr (.inr (.inl hb)))) hN hp,
    dataAt_congr d4 (fun b hb => hd b (.inr (.inr (.inr hb)))) hN hp, by rw [hk0]; exact e0, by rw [hk1]; exact e1,
    formsV_congr hf hBF hN hH hk, formsSep_congr hs hf hH hk⟩

/-- **`Ms` and `M` agree below `W`, on the frame words `VB` reads** (`[sp, sp + 0x20)`, the forms' header), **the
    totals' header, at or above `top` and on the static words** (at or above the heap's end, below the stack, not
    `NEXT`'s word). -/
def Low (env : Env) (W : Nat) (top : Word) (Ms M : MachineState) : Prop :=
  ∀ c : Word, (c.toNat < W ∨ (top.toNat - 1152 ≤ c.toNat ∧ c.toNat < top.toNat - 1120) ∨
    (top.toNat - 512 ≤ c.toNat ∧ c.toNat < top.toNat - 464) ∨ top.toNat ≤ c.toNat ∨
    (env.heapEnd.toNat ≤ c.toNat ∧ c.toNat < env.stackLimit.toNat ∧ c ≠ env.nextAddr)) → M.getMem c = Ms.getMem c

/-- **A static word is kept by a call** whose outputs are below the heap's end or in the stack. -/
theorem frame_static {sp : Word} {out' : Word → Prop} {M X : MachineState} (hf : env.Frame sp out' M X)
    (hout : ∀ c, out' c → c.toNat < env.heapEnd.toNat ∨ env.stackLimit.toNat ≤ c.toNat) {c : Word}
    (h1 : env.heapEnd.toNat ≤ c.toNat) (h2 : c.toNat < env.stackLimit.toNat) (h3 : c ≠ env.nextAddr) :
    X.getMem c = M.getMem c := by
  refine hf.2.2 c fun h => ?_
  rcases h with h | h | h | h
  · omega
  · have := hf.2.1; omega
  · exact h3 h
  · rcases hout c h with h' | h' <;> omega

/-- **`VB`'s four buffers' static words** below the stack and not `NEXT`'s word (`BExt`'s conjunct). -/
def SB (env : Env) (a : Arg) (top : Word) (k : Nat) (M1 : MachineState) (t1 t2 : Word) (x : Fix) : Prop :=
  ∀ b : Word, (InRange t1 (16 * x.fwSel.length) b ∨ InRange t2 (16 * x.tabSel.length) b ∨
    InRange (ptP top M1) (16 * x.v.point.length) b ∨
    InRange (ptW top k M1) (16 * (x.s a k).weights.length) b) →
    env.heapEnd.toNat ≤ b.toNat → b.toNat < env.stackLimit.toNat ∧ b ≠ env.nextAddr

theorem Low.refl {W : Nat} {top : Word} {M : MachineState} : Low env W top M M := fun _ _ => rfl

theorem Low.trans {W : Nat} {top : Word} {M M' M'' : MachineState} (h1 : Low env W top M M')
    (h2 : Low env W top M' M'') : Low env W top M M'' := fun c hc => (h2 c hc).trans (h1 c hc)

theorem Low.mono {W W' : Nat} {top : Word} {M M' : MachineState} (h : Low env W top M M') (hw : W' ≤ W) :
    Low env W' top M M' := fun c hc => h c (hc.imp_left fun h => by omega)

/-- **What a part of the block keeps from `M` to `X`**: `NEXT` no lower; every word below `NEXT` but the pieces of
    the forms, the totals' header and every word at or above `top`; the pieces after among the pieces before or at or
    above `NEXT`. -/
def KO (env : Env) (top : Word) (M X : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next X).toNat ∧
    (∀ c : Word, c.toNat < (env.next M).toNat → ¬ FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat c →
      X.getMem c = M.getMem c) ∧
    (∀ c : Word, (top.toNat - 512 ≤ c.toNat ∧ c.toNat < top.toNat - 488) ∨ top.toNat ≤ c.toNat →
      X.getMem c = M.getMem c) ∧
    (∀ b, FPiece X (vecPtr X (FH top)) (vecLen X (FH top)).toNat b →
      FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat b ∨ (env.next M).toNat ≤ b.toNat) ∧
    ∀ c : Word, env.heapEnd.toNat ≤ c.toNat → c.toNat < env.stackLimit.toNat → c ≠ env.nextAddr →
      X.getMem c = M.getMem c

theorem KO.trans {top : Word} {M X Y : MachineState} (h1 : KO env top M X) (h2 : KO env top X Y) :
    KO env top M Y := by
  obtain ⟨n1, k1, f1, p1, s1⟩ := h1
  obtain ⟨n2, k2, f2, p2, s2⟩ := h2
  refine ⟨by omega, fun c hc hp => ?_, fun c hc => (f2 c hc).trans (f1 c hc), fun b hb => ?_,
    fun c h1 h2 h3 => (s2 c h1 h2 h3).trans (s1 c h1 h2 h3)⟩
  · refine (k2 c (by omega) fun h => ?_).trans (k1 c hc hp)
    rcases p1 c h with h | h
    · exact hp h
    · omega
  · rcases p2 b hb with h | h
    · exact p1 b h
    · exact .inr (by omega)

/-- **`VB` kept by `Low`** at a bound no lower than `NEXT`. -/
theorem vb_low {a : Arg} {top : Word} {k : Nat} {M1 : MachineState} {t1 t2 : Word} {x : Fix}
    {fs : List (List Form)} {W : Word} {N : Nat} {M M' : MachineState} (hV : VB env a top k M1 t1 t2 x fs M)
    (hF : FSep env W M (vecPtr M (FH top)) (vecLen M (FH top)).toNat)
    (hBF : BusFormsT env M (vecPtr M (FH top)) (vecLen M (FH top)).toNat)
    (hN : (env.next M).toNat ≤ (env.next M').toNat) (hNN : (env.next M).toNat ≤ N) (hlim : 1152 ≤ top.toNat)
    (hL : Low env N top M M') (hSB : SB env a top k M1 t1 t2 x) : VB env a top k M1 t1 t2 x fs M' := by
  have htop := top.isLt
  have dl : ∀ q n (xs : List E), DataAt env top M q xs → InRange q (16 * xs.length) n →
      ¬ env.heapEnd.toNat ≤ n.toNat → n.toNat < N := fun q n xs h hb hh => by
    unfold InRange at hb
    rcases h.2.1 with h | h
    · unfold Env.Live at h; omega
    · omega
  have d1 := hV.1
  have d2 := hV.2.1
  have d3 := hV.2.2.1
  have d4 := hV.2.2.2.1
  refine vb_congr hV hF hBF hN (fun j hj => hL _ (.inr (.inr (.inl ?_)))) (hL _ (.inr (.inl ?_)))
    (hL _ (.inr (.inl ?_)))
    (fun c hc => hL c (.inl (by have := (hF.1 c hc).2; omega))) fun b hb => ?_
  · simp only [FH]; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · by_cases hh : env.heapEnd.toNat ≤ b.toNat
    · exact hL b (.inr (.inr (.inr (.inr ⟨hh, hSB b hb hh⟩))))
    refine hL b (.inl ?_)
    rcases hb with hb | hb | hb | hb
    · exact dl _ _ _ d1 hb hh
    · exact dl _ _ _ d2 hb hh
    · exact dl _ _ _ d3 hb hh
    · exact dl _ _ _ d4 hb hh

end Rv64mc.Proof.Bus.BusBalW.Block

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Block.vb_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Block.vb_low
