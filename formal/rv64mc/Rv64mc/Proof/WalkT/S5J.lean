/-
  Rv64mc.Proof.WalkT.S5J

  The cuts of `walk`'s part `S5` after the column claims' loop (template labels 382 to 524): the public input's two
  claims. Along them the state is `T5`: `St5` and the frame words the part reads back (the rows' count and pointer,
  the claims' length before the two claims, the claims' header). `J416` follows `committed`'s `Ok`, `J440` the first
  `multilinear_eval::<K>`, `J473` the first claim's push. The end `I524a` is `I524` with the claims' length nonzero and
  the separation `H5` of the claims' buffer at the end (the first one or one grown since), which `S7` asks.

  ## Main definitions

  * `T5`, `J416`, `J440`, `J473`, `I524a`, `S5sa`

  ## Main results

  * `St5.h5`, `rowsV_of`, `St5.fresh`, `St5.sample`, `T5.callK`, `T5.sample`
-/

import Rv64mc.Proof.WalkT.S5L
import Rv64mc.Proof.WalkT.S5Call

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_keep)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SpongeReprT (SpongeT)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The state of `S5` after the column claims' loop**: `St5` with the claims (capacity `c`, pointer `q`, length
    `l`), the rows' count `rn` and pointer `rq` at `sp + 0x28`, `0x30`, the length `l0` before the public input's
    claims at `sp + 0x70`, the claims' header at `sp + 0x3c8`, `0x3d0`, `0x3d8`. -/
structure T5 (env : Env) (ret top : Word) (regs : Reg → Word) (m Ms : MachineState) (c0 q0 rq rn : Word)
    (M : MachineState) (c q l l0 : Word) : Prop where
  st : St5 env ret top regs m Ms c0 q0 M c q l
  w28 : M.getMem (top + 18446744073709550392#64) = rn
  w30 : M.getMem (top + 18446744073709550400#64) = rq
  w70 : M.getMem (top + 18446744073709550464#64) = l0
  wc : M.getMem (top + 18446744073709551320#64) = c
  wq : M.getMem (top + 18446744073709551328#64) = q
  wl : M.getMem (top + 18446744073709551336#64) = l

/-- **After `committed`'s `Ok`** (label 416, pc 832): the stack pointer, the result in `s0`, the claims' pointer in
    `s2`, `T5` with the claims' length at `sp + 0x70`. -/
def J416 (Ms : MachineState) (c0 q0 rq rn : Word) : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x8 = regs .x10 ∧ ∃ c q l, T5 env ret top regs m Ms c0 q0 rq rn M c q l l ∧ R .x18 = q

/-- **After the first `multilinear_eval::<K>`** (label 440, pc 880): as `J416`, and the point's buffer (length in
    `s11`, pointer in `s6`), its clone at `sp + 0x458`. -/
def J440 (Ms : MachineState) (c0 q0 rq rn : Word) : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x8 = regs .x10 ∧ BufT env M (R .x27) (R .x22) 16 ∧
    VecT env M (top + 18446744073709551464#64) 16 ∧
    ∃ c q l, T5 env ret top regs m Ms c0 q0 rq rn M c q l l ∧ R .x18 = q

/-- **After the first claim's push** (label 473, pc 946): the point's buffer, `T5` with one claim more than at
    `sp + 0x70`, that length in `s4`, the claims' pointer in `s2`. -/
def J473 (Ms : MachineState) (c0 q0 rq rn : Word) : Inv := fun env ret top regs m R M =>
  R .x2 = sp top ∧ R .x8 = regs .x10 ∧ BufT env M (R .x27) (R .x22) 16 ∧
    ∃ c q l, T5 env ret top regs m Ms c0 q0 rq rn M c q (l + 1#64) l ∧ R .x20 = l + 1#64 ∧ R .x18 = q

/-- **`I524` for `S7`**: the claims' length nonzero, and the separation `H5` of the claims' buffer at the end. -/
def I524a : Inv := fun env ret top regs m R M =>
  I524 env ret top regs m R M ∧ M.getMem (top + 18446744073709551336#64) ≠ 0#64 ∧
    H5 env top regs m M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))

/-- **`S5` from `I285s` to `I524a`** or `X192`. -/
def S5sa (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 570 I285s [(1048, I524a), (384, X192)]

/-- **`H5` at a later state** of `St5`, for its claims' buffer. -/
theorem St5.h5 {Ms : MachineState} {c0 q0 c q l : Word} (h : St5 env ret top regs m Ms c0 q0 M c q l)
    (hH : H5 env top regs m Ms c0 q0) : H5 env top regs m M c q := by
  refine ⟨h.ent, fun X hX => hH.2 X ?_⟩
  obtain ⟨n1, k1, t1, w1⟩ := h.rel
  obtain ⟨n2, k2, t2, w2⟩ := hX
  refine ⟨by omega, fun b hb ho => ?_, fun b hb => (t2 b hb).trans (t1 b hb),
    fun b hb => (w2 b hb).trans (w1 b hb)⟩
  rw [← k1 b hb ho]
  refine k2 b (by omega) ?_
  rcases h.buf with h0 | ⟨rfl, rfl⟩ | h0
  · omega
  · exact ho
  · left; omega

/-- **The rows at a state `Rl` to the first.** -/
theorem rowsV_of {Ms : MachineState} {c0 q0 rq rn : Word} (h : RowsS env Ms c0 q0 rq rn)
    (hr : Rl env top Ms X q0.toNat (q0.toNat + 48 * c0.toNat)) : RowsV env X rq rn := by
  intro j hj
  obtain ⟨v1, v2⟩ := h.1 j hj
  have hnl := (env.next Ms).isLt
  rcases h.2 with h0 | ⟨h1, h2, h3, h4⟩
  · omega
  have e0 : (rq + BitVec.ofNat 64 (48 * j)).toNat = rq.toNat + 48 * j := toNat_add_ofNat (by omega)
  have e24 : (rq + BitVec.ofNat 64 (48 * j + 24)).toNat = rq.toNat + 48 * j + 24 := by
    rw [toNat_add_ofNat (by omega)]; omega
  refine ⟨vecT_keep v1 hr.1 fun b b1 b2 => hr.2.1 b (by omega) ?_,
    vecT_keep v2 hr.1 fun b b1 b2 => hr.2.1 b (by omega) ?_⟩
  · rcases h2 with h2 | h2
    · rw [h2]; omega
    · omega
  · rcases h2 with h2 | h2
    · rw [h2]; omega
    · omega

/-- **`St5` across a store into the heap** above the claims' buffer, the first state's `NEXT` and the entry's,
    below `NEXT`. -/
theorem St5.fresh {Ms : MachineState} {c0 q0 c q l a v : Word} (h : St5 env ret top regs m Ms c0 q0 M c q l)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hq : c.toNat = 0 ∨ q.toNat + 48 * c.toNat ≤ a.toNat) (hms : (env.next Ms).toNat ≤ a.toNat)
    (hm : (env.next m).toNat ≤ a.toNat) (hhi : a.toNat + 8 ≤ (env.next M).toNat) :
    St5 env ret top regs m Ms c0 q0 (M.setMem a v) c q l := by
  have hlay := env.layout
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := h.base.1.1.2.1
  have htl := top.isLt
  obtain ⟨hB', hn⟩ := base_heap h.base hC hlim hm hhi
  have ne : ∀ b : Word, b.toNat ≠ a.toNat → (M.setMem a v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hb)
  refine ⟨hB', h.rel.step (by rw [hn]) fun b hb => ne b ?_, ?_, h.buf, h.ent⟩
  · rcases hb with ⟨hb, -⟩ | hb | hb
    · omega
    · omega
    · unfold W5 at hb; omega
  · obtain ⟨cb, cl, cc, ce⟩ := h.cl
    refine ⟨cb.mono (by rw [hn]), cl, cc, fun i hi => vecT_keep (ce i hi) (by rw [hn]) fun b b1 b2 => ne b ?_⟩
    rcases cb with c00 | ⟨q1, q2, q3⟩
    · omega
    unfold Env.Live at q2
    have e : (q + BitVec.ofNat 64 (48 * i)).toNat = q.toNat + 48 * i := toNat_add_ofNat (by omega)
    rw [e] at b1 b2
    omega

/-- **`St5` across `Sponge::sample`** of the transcript's sponge, from `walk`'s stack pointer. -/
theorem St5.sample {Ms : MachineState} {c0 q0 c q l : Word} {out' : Word → Prop}
    (h : St5 env ret top regs m Ms c0 q0 M c q l) (hC : Ctx env top regs m) (hH : H5 env top regs m Ms c0 q0)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hf : env.Frame (sp top) out' M X) (hc : X.code = M.code)
    (hs : env.Static X) (hout : ∀ a, out' a → InRange (tr top) Layouts.Sponge.byteSize a)
    (hsp : SpongeT env X (tr top)) :
    St5 env ret top regs m Ms c0 q0 X c q l ∧
      (∀ a : Word, top.toNat - 1264 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a) ∧
      ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a := by
  have hlay := env.layout
  have htl := top.isLt
  have hspn : (sp top).toNat = top.toNat - 1264 := by tn
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := h.base.1.1.2.1
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := h.base.1.1.1
  have ho : ∀ a, out' a → top.toNat - 1112 ≤ a.toNat ∧ a.toNat < top.toNat - 784 := fun a ha => by
    have := hout a ha; unfold InRange at this; simp only [Layouts.Sponge.byteSize] at this; omega
  have hP1 := hC.pO.1
  have hP2 := hC.pO.2
  simp only [Layouts.Proof.byteSize] at hP1 hP2
  have h328 := h.base.2.2.2
  have e328 : (tr top + BitVec.ofNat 64 328).toNat = top.toNat - 784 := by
    rw [toNat_add_ofNat (by rw [etr]; omega), etr]; omega
  obtain ⟨hT, -, hP⟩ := h.base.2.1.frameS hsp h.base.2.2.1 hf hnM (by omega)
    (fun hx => by have := ho _ hx; rw [e328] at this; omega)
    (fun k hk hx => by
      have := ho _ hx
      rw [h328, toNat_add_ofNat (by rcases hk with rfl | rfl <;> omega)] at this
      rcases hk with rfl | rfl <;> rcases hP1 with h1 | h1 <;> omega)
  have hk : ∀ a : Word, sp top ≤ a → ¬ out' a → X.getMem a = M.getMem a := fun a h1 h2 =>
    hf.getMem_above (by rw [hspn]; omega) (BitVec.le_def.1 h1) h2
  exact h.call hC hH hlim hf hc hs
    (fun a ha => ⟨(Nat.sub_le_sub_left (by decide) _).trans (ho a ha).1, by have := ho a ha; omega⟩) hk hT hP
    fun b hb hx => by have := ho b hx; unfold W5 at hb; omega

/-- **`T5` across a call** from `walk`'s stack pointer writing at most `out'`, words of the frame above the
    transcript and below the saved slots, apart from `W5` and the claims' header. -/
theorem T5.callK {Ms : MachineState} {c0 q0 rq rn c q l l0 : Word} {out' : Word → Prop}
    (h : T5 env ret top regs m Ms c0 q0 rq rn M c q l l0) (hC : Ctx env top regs m)
    (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hf : env.Frame (sp top) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → top.toNat - 752 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)
    (hw : ∀ b, W5 top b → ¬ out' b)
    (hx : ∀ a, out' a → a.toNat ≠ top.toNat - 296 ∧ a.toNat ≠ top.toNat - 288 ∧ a.toNat ≠ top.toNat - 280) :
    T5 env ret top regs m Ms c0 q0 rq rn X c q l l0 ∧
      (∀ a : Word, top.toNat - 1264 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a) ∧
      ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a := by
  have htl := top.isLt
  obtain ⟨hS, rd, hb⟩ := h.st.callK hC hH hlim hf hc hs hout hw
  have k1 : ∀ c : Word, top.toNat - 1264 ≤ (top + c).toNat → (top + c).toNat < top.toNat - 752 →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 =>
    rd _ h1 fun ho => by have := hout _ ho; omega
  have k2 : ∀ c : Word, top.toNat - 1264 ≤ (top + c).toNat →
      ((top + c).toNat = top.toNat - 296 ∨ (top + c).toNat = top.toNat - 288 ∨
        (top + c).toNat = top.toNat - 280) → X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 =>
    rd _ h1 fun ho => by have := hx _ ho; omega
  exact ⟨⟨hS, by rw [k1 _ (by tn) (by tn)]; exact h.w28, by rw [k1 _ (by tn) (by tn)]; exact h.w30,
    by rw [k1 _ (by tn) (by tn)]; exact h.w70, by rw [k2 _ (by tn) (.inl (by tn))]; exact h.wc,
    by rw [k2 _ (by tn) (.inr (.inl (by tn)))]; exact h.wq, by rw [k2 _ (by tn) (.inr (.inr (by tn)))]; exact h.wl⟩,
    rd, hb⟩

/-- **`T5` across `Sponge::sample`** of the transcript's sponge. -/
theorem T5.sample {Ms : MachineState} {c0 q0 rq rn c q l l0 : Word} {out' : Word → Prop}
    (h : T5 env ret top regs m Ms c0 q0 rq rn M c q l l0) (hC : Ctx env top regs m)
    (hH : H5 env top regs m Ms c0 q0) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hf : env.Frame (sp top) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → InRange (tr top) Layouts.Sponge.byteSize a) (hsp : SpongeT env X (tr top)) :
    T5 env ret top regs m Ms c0 q0 rq rn X c q l l0 := by
  have htl := top.isLt
  have etr : (tr top).toNat = top.toNat - 1112 := by tn
  have ho : ∀ a, out' a → top.toNat - 1112 ≤ a.toNat ∧ a.toNat < top.toNat - 784 := fun a ha => by
    have := hout a ha; unfold InRange at this; simp only [Layouts.Sponge.byteSize] at this; omega
  obtain ⟨hS, rd, -⟩ := h.st.sample hC hH hlim hf hc hs hout hsp
  have k : ∀ c : Word, top.toNat - 1264 ≤ (top + c).toNat →
      ((top + c).toNat < top.toNat - 1112 ∨ top.toNat - 784 ≤ (top + c).toNat) →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 =>
    rd _ h1 fun hx => by have := ho _ hx; omega
  exact ⟨hS, by rw [k _ (by tn) (.inl (by tn))]; exact h.w28, by rw [k _ (by tn) (.inl (by tn))]; exact h.w30,
    by rw [k _ (by tn) (.inl (by tn))]; exact h.w70, by rw [k _ (by tn) (.inr (by tn))]; exact h.wc,
    by rw [k _ (by tn) (.inr (by tn))]; exact h.wq, by rw [k _ (by tn) (.inr (by tn))]; exact h.wl⟩

end Rv64mc.Proof.WalkT
