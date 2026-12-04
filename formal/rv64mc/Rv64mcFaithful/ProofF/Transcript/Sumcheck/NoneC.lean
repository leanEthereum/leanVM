/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.NoneC

  **The `None` round's sum loop and head** (labels 274 to 296): from `N274`, the tail's limbs XORed (the loop 280 to
  285, `L280`, by induction on the elements left), the claim added, the head `(c0, claim + Σ tail)` stored into its
  32 bytes, to the cut `N297`. A store into the head keeps the round's state (`nb_keep`).

  ## Main definitions

  * `L280`: the loop's head after `j` of `n` elements; `H293`: the sum computed; `N297`: the head filled

  ## Main results

  * `limbs_sum_succ`, `nb_keep`, `nb_buf`, `nc_enter`, `nc_body`, `nc_store`, `nc_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.NoneB

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-! ## The sum -/

theorem limbs_sum_nil : Model.limbs (Model.sumRust []) = (0#64, 0#64) := by
  simp [Model.sumRust, Model.eSum, Model.limbs_ofLimbsW, Model.eZero]

/-- **A prefix's sum, one more element**: the limbs XORed. -/
theorem limbs_sum_succ (xs : List E) {j : Nat} (hj : j < xs.length) :
    Model.limbs (Model.sumRust (xs.take (j + 1))) =
      ((Model.limbs xs[j]).1 ^^^ (Model.limbs (Model.sumRust (xs.take j))).1,
        (Model.limbs xs[j]).2 ^^^ (Model.limbs (Model.sumRust (xs.take j))).2) := by
  rw [List.take_succ_eq_append_getElem hj]
  simp only [Model.sumRust, Model.eSum, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
    List.foldl_cons, List.foldl_nil, Model.limbs_ofLimbsW, Model.eAdd]
  exact Prod.ext (BitVec.xor_comm _ _) (BitVec.xor_comm _ _)

theorem limbs_add_xor' (b f : E) :
    Model.limbs (b + f) = ((Model.limbs b).1 ^^^ (Model.limbs f).1, (Model.limbs b).2 ^^^ (Model.limbs f).2) := by
  rw [← Model.eAdd_eq]; rfl

/-! ## A store into the head -/

/-- Two blocks in use do not share a byte. -/
theorem blk_disj {ae : AllocEnv} {g : LHeap} {lv : List Hole} (hg : GhostOk ae g lv) {b d : Hole} (hb : b ∈ lv)
    (hd : d ∈ lv) (hne : b ≠ d) {x : Nat} (h1 : b.Mem x) : ¬ d.Mem x := fun h2 =>
  hne (hg.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ hd) h1 h2)

/-- **`Nb` through stores into the head's 32 bytes**, at registers agreeing on the ones it names. -/
theorem nb_keep (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat} {pt : List E} {c : E}
    {tk : Model.TState} {Q : Word} {c0 : E} {t1 : Model.TState} {tail : List E} {t2 : Model.TState}
    {bt : List Hole} {cap : Nat} {r r' : Reg → Word} {M M' : MachineState}
    (h : Nb X k pt c tk Q c0 t1 tail t2 bt cap r M)
    (hf : FrameW (fun y => (r .x20).toNat ≤ y.toNat ∧ y.toNat < (r .x20).toNat + 32) M M')
    (hc : M'.code = M.code) (h2 : r' .x2 = r .x2) (h8 : r' .x8 = r .x8) (h9 : r' .x9 = r .x9)
    (h18 : r' .x18 = r .x18) (h19 : r' .x19 = r .x19) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21)
    (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25)
    (h26 : r' .x26 = r .x26) (h27 : r' .x27 = r .x27) :
    Nb X k pt c tk Q c0 t1 tail t2 bt cap r' M' := by
  obtain ⟨⟨F, hE, hX, ⟨y19, y21, y22, y24, y26, y27⟩, hk, hAc, hP⟩, ⟨g, hA, hfr, hold, hhi⟩, T, s78, s80, s70, he,
    hns, hns2, x8, x9, a8, alo, ahi, x18, x25, hTB⟩ := h
  have hg := hA.1
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have := O.sp_toNat; have := O.room'
  set hb : Hole := ⟨(r .x20).toNat, alignSize 32⟩ with hhb
  have hbm : hb ∈ (hb :: bt) ++ X.pb Q :: X.live := List.mem_cons_self ..
  have hbl : hb ∉ X.live := fun h => hfr hb (List.mem_cons_self ..) (List.mem_cons_of_mem _ h)
  have hl : ∀ b ∈ X.live, b ∈ (hb :: bt) ++ X.pb Q :: X.live := fun b hb' =>
    List.mem_append_right _ (List.mem_cons_of_mem _ hb')
  have hW : ∀ y : Word, ((r .x20).toNat ≤ y.toNat ∧ y.toNat < (r .x20).toNat + 32) → WrU X y := fun y hy =>
    heapW_of_mem hg hbm hbl hl (by simp only [hhb]; omega) (by simp only [hhb, alignSize_32]; omega)
  have hmem : ∀ y : Word, ((r .x20).toNat ≤ y.toNat ∧ y.toNat < (r .x20).toNat + 32) → hb.Mem y.toNat :=
    fun y hy => by simp only [hhb, Hole.Mem, Hole.stop, alignSize_32]; omega
  have hs : ∀ y : Word, ((r .x20).toNat ≤ y.toNat ∧ y.toNat < (r .x20).toNat + 32) →
      y.toNat < X.top.toNat - 0x68 ∨ X.top.toNat ≤ y.toNat := fun y hy => by left; omega
  have hst : X.env.Static M' := X.env.static_frameW F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hf fun a ha => by
    have := X.env.layout; omega
  have hsl : ∀ o, o < 0x150 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hf _ fun hy => by have := O.at_toNat ho; omega
  have hoff : ∀ d ∈ (hb :: bt) ++ X.pb Q :: X.live, d ≠ hb → ∀ y : Word, d.addr ≤ y.toNat →
      y.toNat < d.addr + d.size → M'.getMem y = M.getMem y := fun d hd hne y h1 h2 =>
    hf y fun hy => blk_disj hg hd hbm hne (by simp only [Hole.Mem, Hole.stop]; omega) (hmem y hy)
  obtain ⟨p60, p90, p88, hlen, hel, hin, hnl⟩ := hP
  have hQm : X.pb Q ∈ (hb :: bt) ++ X.pb Q :: X.live := List.mem_append_right _ (List.mem_cons_self ..)
  have hQb : X.pb Q ≠ hb := fun e => hfr hb (List.mem_cons_self ..) (e ▸ List.mem_cons_self ..)
  have hbk := hg.2.2.1.block _ hQm
  rw [hg.1, hg.2.1] at hbk
  simp only [Ctx.pb, Hole.stop] at hbk
  have hal := le_alignSize (GenF.Layouts.E.byteSize * X.n)
  simp only [GenF.Layouts.E.byteSize] at hal hbk
  unfold Nb
  rw [h20]
  refine ⟨⟨Fr.keepU O F hf hW hs hst hc (h2.trans F.2.2.1),
    eqs_keep F.1 (fun y h1 h2 => hf y fun h => eqsU_lv F hg hl y h1 h2 (hW y h)) hE, ?_,
    ⟨h19.trans y19, h21.trans y21, h22.trans y22, h24.trans y24, h26.trans y26, h27.trans y27⟩, hk, hAc,
    ⟨(hsl _ (by decide)).trans p60, (hsl _ (by decide)).trans p90, (hsl _ (by decide)).trans p88, hlen,
      fun j hj => ?_, hin, hnl⟩⟩, ⟨g, ?_, hfr, hold, hhi⟩, Tr.keepU C T hf hW, (hsl _ (by decide)).trans s78,
    (hsl _ (by decide)).trans s80, (hsl _ (by decide)).trans s70, he, hns, hns2, h8.trans x8, h9.trans x9,
    a8, alo, ahi, h18.trans x18, h25.trans x25, ?_⟩
  · obtain ⟨z0, z8, z10, z18, z20, z28, z30, z38, z58, z68⟩ := hX
    exact ⟨(hsl _ (by decide)).trans z0, (hsl _ (by decide)).trans z8, (hsl _ (by decide)).trans z10,
      (hsl _ (by decide)).trans z18, (hsl _ (by decide)).trans z20, (hsl _ (by decide)).trans z28,
      (hsl _ (by decide)).trans z30, (hsl _ (by decide)).trans z38, (hsl _ (by decide)).trans z58,
      (hsl _ (by decide)).trans z68⟩
  · have hx : (Q + BitVec.ofNat 64 (16 * j)).toNat = Q.toNat + 16 * j := toNat_add_ofNat (by omega)
    exact EAtH.keep (fun y h1 h2 => hoff _ hQm hQb y (by simp only [Ctx.pb]; omega)
      (by simp only [Ctx.pb, GenF.Layouts.E.byteSize]; omega)) (hel j hj) (by omega)
  · exact Auto.allocAt_frame hA hf fun a ha => Auto.keepA_live hg (by omega) hbm (hmem a ha)
  · rw [h23]
    exact hTB.keep fun d hd y h1 h2 => hoff d (List.mem_append_left _ (List.mem_cons_of_mem _ hd))
      (fun e => (List.nodup_cons.1 (canon_nodup hg.2.2.1)).1 (e ▸ List.mem_append_left _ hd)) y h1 h2

/-! ## The loop -/

/-- **The loop's head after `j` of the tail's elements** (label 280): the cursor at element `j`'s high limb in `a2`,
the end in `a3`, the low and high limbs' XOR so far in `a1`, `a0`. -/
def L280 (X : Ctx) (k n j : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q c0 t1 tail t2 bt cap, Nb X k pt c tk Q c0 t1 tail t2 bt cap r M ∧ tail.length = n ∧ j < n ∧
    r .x12 = r .x23 + BitVec.ofNat 64 (8 + 16 * j) ∧ r .x13 = r .x23 + BitVec.ofNat 64 (8 + 16 * tail.length) ∧
    r .x11 = (Model.limbs (Model.sumRust (tail.take j))).1 ∧ r .x10 = (Model.limbs (Model.sumRust (tail.take j))).2

/-- **The head filled** (label 297): `c0` and `claim + Σ tail` at the head. -/
def N297 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q c0 t1 tail t2 bt cap, Nb X k pt c tk Q c0 t1 tail t2 bt cap r M ∧
    EAtH M (r .x20) (Model.limbs c0) ∧ EAtH M (r .x20 + 16#64) (Model.limbs (c + Model.sumRust tail))

/-- **The head's second half computed** (label 293): `claim + Σ tail`'s limbs in `a2`, `a1`. -/
def H293 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q c0 t1 tail t2 bt cap, Nb X k pt c tk Q c0 t1 tail t2 bt cap r M ∧
    r .x12 = (Model.limbs (c + Model.sumRust tail)).1 ∧ r .x11 = (Model.limbs (c + Model.sumRust tail)).2

set_option rv_sym.heap true in
/-- **The loop's entry** (labels 274 to 279, 291 and 292): no element, the claim itself, to `H293`; else
`L280 0`. -/
theorem nc_enter {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hL0 : ∀ n R M, L280 X k n 0 R M → At X p i Q rest 560 R M) (hH : ∀ R M, H293 X k R M → At X p i Q rest 586 R M)
    {R : Reg → Word} {M : MachineState} (h : N274 X k R M) : At X p i Q rest 548 R M := by
  obtain ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, hNb⟩ := h
  have F := hNb.1.1
  obtain ⟨-, -, -, s78, s80, -, -, -, -, -, -, -, -, -, -, x25, hTB⟩ := id hNb
  have hlt : tail.length < 2 ^ 64 := by have := hTB.2.1; have := hTB.2.2.1; omega
  have hRr : R .x2 = X.top + 0xfffffffffffffeb0#64 ∧ R .x25 = BitVec.ofNat 64 tail.length := ⟨F.2.2.1, x25⟩
  have K : Unit → Nb X k pt c tk Qp c0 t1 tail t2 bt cap R M := fun _ => hNb
  clear hNb hTB
  unfold At
  rv_introT hRr
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have hsp := O.sp_toNat
  rv_symTH hp stop [560, 586]
  · have h0 : tail = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this)
    subst h0
    refine hH _ _ ⟨pt, c, tk, Qp, c0, t1, [], t2, bt, cap, nb_keep O C (K ()) (FrameW.refl _ _) rfl
      (by simp only [Tactic.rf]; exact F.2.2.1.symm) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp only [Tactic.rf]; exact x25.symm) rfl rfl, ?_, ?_⟩ <;>
      simp only [Tactic.rf, limbs_add_xor', limbs_sum_nil, BitVec.xor_zero,
        at_lit X (o := 0x78) (k := 18446744073709551400) rfl, at_lit X (o := 0x80) (k := 18446744073709551408) rfl,
        s78, s80]
  · have hl0 : tail.length ≠ 0 := fun e => hc (by rw [e])
    refine hL0 _ _ _ ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, nb_keep O C (K ()) (FrameW.refl _ _) rfl
      (by simp only [Tactic.rf]; exact F.2.2.1.symm) rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp only [Tactic.rf]; exact x25.symm) rfl rfl,
      rfl, Nat.pos_of_ne_zero hl0, rfl, ?_, ?_, ?_⟩
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    · simp only [Tactic.rf, List.take_zero, limbs_sum_nil]
    · simp only [Tactic.rf, List.take_zero, limbs_sum_nil]

/-- **The tail's buffer lies in the heap** once it holds an element. -/
theorem nb_buf {k : Nat} {pt : List E} {c : E} {tk : Model.TState} {Q : Word} {c0 : E} {t1 : Model.TState}
    {tail : List E} {t2 : Model.TState} {bt : List Hole} {cap : Nat} {r : Reg → Word} {M : MachineState}
    (h : Nb X k pt c tk Q c0 t1 tail t2 bt cap r M) (hl : 0 < tail.length) :
    X.env.alloc.bottom ≤ (r .x23).toNat ∧ (r .x23).toNat + 16 * cap ≤ X.env.alloc.top ∧ (r .x23).toNat % 8 = 0 := by
  obtain ⟨-, ⟨g, hA, -, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hB, hlen, -⟩⟩ := h
  rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  · omega
  · have hg := hA.1
    obtain ⟨-, h8, -, hbk⟩ :=
      hg.2.2.1.block b (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    rw [hg.1, hg.2.1] at hbk
    have := le_alignSize (16 * cap)
    simp only [Hole.stop] at hbk
    omega

set_option rv_sym.heap true in
/-- **One pass of the loop** (labels 280 to 290): element `j`'s limbs XORed in; to `L280 (j+1)`, or past the last
element the claim added, to `H293`. -/
theorem nc_body {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k j : Nat}
    {n : Nat} {Q : State rvIsa → Prop} {rest : List Frame}
    (hL : ∀ R M, L280 X k n (j + 1) R M → At X p i Q rest 560 R M)
    (hH : ∀ R M, H293 X k R M → At X p i Q rest 586 R M)
    {R : Reg → Word} {M : MachineState} (h : L280 X k n j R M) : At X p i Q rest 560 R M := by
  obtain ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, hNb, rfl, hj, x12, x13, x11, x10⟩ := h
  have F := hNb.1.1
  have hbuf := nb_buf hNb (by omega)
  obtain ⟨-, -, -, s78, s80, -, -, -, -, -, -, -, -, -, -, -, hTB⟩ := id hNb
  obtain ⟨-, hlen, hcap, hpc, hel⟩ := hTB
  have hRr : R .x2 = X.top + 0xfffffffffffffeb0#64 ∧ R .x12 = R .x23 + BitVec.ofNat 64 (8 + 16 * j) ∧
      R .x13 = R .x23 + BitVec.ofNat 64 (8 + 16 * tail.length) := ⟨F.2.2.1, x12, x13⟩
  have K : Unit → Nb X k pt c tk Qp c0 t1 tail t2 bt cap R M := fun _ => hNb
  clear hNb
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have hsp := O.sp_toNat
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  unfold At
  rv_introT hRr
  have hlt : X.env.alloc.top < 2 ^ 64 - 16 := by have := X.env.stackLimit.isLt; omega
  have hA8 : (R .x23 + BitVec.ofNat 64 (8 + 16 * j)).toNat = (R .x23).toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hA : (R .x23 + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64).toNat = (R .x23).toNat + 16 * j := by
    rw [BitVec.toNat_add, hA8, show (18446744073709551608#64 : Word).toNat = 18446744073709551608 from rfl]; omega
  have hA16 : (R .x23 + BitVec.ofNat 64 (8 + 16 * j) + 16#64).toNat = (R .x23).toNat + 16 * j + 24 := by
    rw [toNat_add_ofNat (by rw [hA8]; omega), hA8]
  have hlo : M.getMem (R .x23 + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64) = (Model.limbs tail[j]).1 := by
    have e : R .x23 + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64 = R .x23 + BitVec.ofNat 64 (16 * j) +
        BitVec.ofNat 64 GenF.Layouts.E.c0 := by
      apply BitVec.eq_of_toNat_eq
      rw [hA]; simp only [GenF.Layouts.E.c0, BitVec.add_zero]; rw [toNat_add_ofNat (by omega)]
    rw [e]; exact (hel j hj).1
  have hhi : M.getMem (R .x23 + BitVec.ofNat 64 (8 + 16 * j)) = (Model.limbs tail[j]).2 := by
    have e : R .x23 + BitVec.ofNat 64 (8 + 16 * j) = R .x23 + BitVec.ofNat 64 (16 * j) +
        BitVec.ofNat 64 GenF.Layouts.E.c1 := by
      apply BitVec.eq_of_toNat_eq
      rw [hA8]; simp only [GenF.Layouts.E.c1]
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    rw [e]; exact (hel j hj).2
  have hE : (R .x23 + BitVec.ofNat 64 (8 + 16 * j) + 16#64 = R .x23 + BitVec.ofNat 64 (8 + 16 * tail.length)) ↔
      j + 1 = tail.length := by
    constructor
    · intro e; have := congrArg BitVec.toNat e
      rw [hA16, toNat_add_ofNat (by omega)] at this; omega
    · intro e; apply BitVec.eq_of_toNat_eq; rw [hA16, toNat_add_ofNat (by omega)]; omega
  rv_symTH hp stop [560, 586]
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  · have hj1 : j + 1 < tail.length := by have := hE.not.1 hc; omega
    refine hL _ _ ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, nb_keep O C (K ()) (FrameW.refl _ _) rfl
      (by simp only [Tactic.rf]; exact F.2.2.1.symm) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, hj1, ?_,
        rfl, ?_,
      ?_⟩
    · simp only [Tactic.rf]; apply BitVec.eq_of_toNat_eq; rw [hA16, toNat_add_ofNat (by omega)]; omega
    · simp only [Tactic.rf, hlo, x11, limbs_sum_succ tail hj]
    · simp only [Tactic.rf, hhi, x10, limbs_sum_succ tail hj]
  · have hj1 := hE.1 hc
    have ht : tail.take (j + 1) = tail := by rw [hj1, List.take_length]
    refine hH _ _ ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, nb_keep O C (K ()) (FrameW.refl _ _) rfl
      (by simp only [Tactic.rf]; exact F.2.2.1.symm) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_⟩
    · have := limbs_sum_succ tail hj
      rw [ht] at this
      simp only [Tactic.rf, hlo, x11, limbs_add_xor', this, at_lit X (o := 0x78) (k := 18446744073709551400) rfl, s78]
      exact BitVec.xor_comm _ _
    · have := limbs_sum_succ tail hj
      rw [ht] at this
      simp only [Tactic.rf, hhi, x10, limbs_add_xor', this, at_lit X (o := 0x80) (k := 18446744073709551408) rfl, s80]
      exact BitVec.xor_comm _ _

theorem gs_eq {M : MachineState} {a v : Word} : (M.setMem a v).getMem a = v := by
  simp [MachineState.getMem, MachineState.setMem]

theorem gs_ne {M : MachineState} {a b v : Word} (h : a ≠ b) : (M.setMem b v).getMem a = M.getMem a := by
  simp [MachineState.getMem, MachineState.setMem, h]

set_option rv_sym.heap true in
/-- **The head stored** (labels 293 to 296): `c0`, then `claim + Σ tail`, into the head's 32 bytes; to `N297`. -/
theorem nc_store {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hN : ∀ R M, N297 X k R M → At X p i Q rest 594 R M)
    {R : Reg → Word} {M : MachineState} (h : H293 X k R M) : At X p i Q rest 586 R M := by
  obtain ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, hNb, x12, x11⟩ := h
  have F := hNb.1.1
  obtain ⟨-, -, -, -, -, -, -, -, -, x8, x9, a8, alo, ahi, -, -, -⟩ := id hNb
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have hsp := O.sp_toNat
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hlt : X.env.alloc.top < 2 ^ 64 - 16 := by have := X.env.stackLimit.isLt; omega
  have t8 : (R .x20 + 8#64).toNat = (R .x20).toNat + 8 := toNat_add_ofNat (by omega)
  have t16 : (R .x20 + 16#64).toNat = (R .x20).toNat + 16 := toNat_add_ofNat (by omega)
  have t24 : (R .x20 + 24#64).toNat = (R .x20).toNat + 24 := toNat_add_ofNat (by omega)
  have e24 : R .x20 + 16#64 + BitVec.ofNat 64 8 = R .x20 + 24#64 := by rw [BitVec.add_assoc]; rfl
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b h e => h (congrArg BitVec.toNat e)
  have n1 : R .x20 ≠ R .x20 + 8#64 := hne _ _ (by omega)
  have n2 : R .x20 ≠ R .x20 + 16#64 := hne _ _ (by omega)
  have n3 : R .x20 ≠ R .x20 + 24#64 := hne _ _ (by omega)
  have n4 : R .x20 + 8#64 ≠ R .x20 + 16#64 := hne _ _ (by omega)
  have n5 : R .x20 + 8#64 ≠ R .x20 + 24#64 := hne _ _ (by omega)
  have n6 : R .x20 + 16#64 ≠ R .x20 + 24#64 := hne _ _ (by omega)
  have hRr : R .x2 = X.top + 0xfffffffffffffeb0#64 ∧ R .x8 = (Model.limbs c0).1 ∧ R .x9 = (Model.limbs c0).2 ∧
      R .x12 = (Model.limbs (c + Model.sumRust tail)).1 ∧ R .x11 = (Model.limbs (c + Model.sumRust tail)).2 :=
    ⟨F.2.2.1, x8, x9, x12, x11⟩
  have K : Unit → Nb X k pt c tk Qp c0 t1 tail t2 bt cap R M := fun _ => hNb
  clear hNb
  unfold At
  rv_introT hRr
  rv_symTH hp stop [594]
  have hf : FrameW (fun y => (R .x20).toNat ≤ y.toNat ∧ y.toNat < (R .x20).toNat + 32) M
      ((((M.setMem (R .x20) (Model.limbs c0).1).setMem (R .x20 + 8#64) (Model.limbs c0).2).setMem (R .x20 + 16#64)
        (Model.limbs (c + Model.sumRust tail)).1).setMem (R .x20 + 24#64) (Model.limbs (c + Model.sumRust tail)).2) :=
    ((((FrameW.refl _ _).setMem ⟨le_refl _, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
      ⟨by omega, by omega⟩
  refine hN _ _ ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, nb_keep O C (K ()) hf (by
      simp only [MachineState.code_setMem]) (by simp only [Tactic.rf]; exact F.2.2.1.symm)
      (by simp only [Tactic.rf]; exact x8.symm)
      (by simp only [Tactic.rf]; exact x9.symm) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_⟩ <;>
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero, e24, Tactic.rf, gs_eq, gs_ne n1, gs_ne n2,
      gs_ne n3, gs_ne n4, gs_ne n5, gs_ne n6] <;> trivial

/-- **The loop and the head** (labels 274 to 296): from `N274` to `N297`. -/
theorem nc_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hN : ∀ R M, N297 X k R M → At X p i Q rest 594 R M)
    {R : Reg → Word} {M : MachineState} (h : N274 X k R M) : At X p i Q rest 548 R M := by
  have hH : ∀ R M, H293 X k R M → At X p i Q rest 586 R M := fun _ _ => nc_store hp O C hN
  have hL : ∀ d n j R M, n - j = d → L280 X k n j R M → At X p i Q rest 560 R M := by
    intro d
    induction d with
    | zero => intro n j R M hd h; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hj, -⟩ := h; omega
    | succ d ih => intro n j R M hd h; exact nc_body hp O C (fun R M => ih n (j + 1) R M (by omega)) hH h
  exact nc_enter hp O C (fun n R M => hL n n 0 R M rfl) hH h

end Rv64mc.ProofF.Transcript.Sumcheck
