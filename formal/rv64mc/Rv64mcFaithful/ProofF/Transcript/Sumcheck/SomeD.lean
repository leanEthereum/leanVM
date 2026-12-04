/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.SomeD

  **The `Some f` round's head element** (labels 114 to 171): `f * Σ tail` by three `clmul` calls and the inlined
  reduction, plus the claim (`sd_mul`, to the cut `S170`), then its two limbs stored into the head (`sd_store`, to
  `S172`).

  The three calls clobber `s2`, `s5`, `s6`, `s8`, so from label 118 on the cuts keep only the transcript in `s3` of the
  round's registers (`Lw`, `Nw`), until `SomeF` reloads them from the frame.

  ## Main definitions

  * `Lw`, `Nw`: `Ls`, `Ns` without the clobbered registers; `S170`: the head element's limbs in `a2`, `a0`; `S172`:
    stored

  ## Main results

  * `lw_of`, `nw_of`, `nw_stk`, `nw_keep`, `sd_mul`, `sd_store`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.SomeC
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (ClmulC)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-- **`Ls` past the `clmul` calls**: the transcript in `s3`, the rest of `Ls` but its registers. -/
def Lw (X : Ctx) (k : Nat) (f : E) (pt : List E) (c : E) (tk : Model.TState) (Q : Word) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Fr X r M ∧ Eqs X M ∧ Fx X M ∧ r .x19 = X.regs .x11 ∧ k < X.n ∧ Acc X k pt c tk ∧ Pt X k pt Q M ∧
    X.e k = some f ∧ M.getMem (X.at_ 0x48) = BitVec.ofNat 64 k ∧ M.getMem (X.at_ 0x50) = X.eqAt k

/-- **`Ns` past the `clmul` calls**: `Lw`, the heap, the transcript, the tag, the head's block, the tail. -/
def Nw (X : Ctx) (k : Nat) (f : E) (pt : List E) (c : E) (tk : Model.TState) (Q : Word) (tail : List E)
    (t2 : Model.TState) (bt : List Hole) (cap : Nat) (hd : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  Lw X k f pt c tk Q r M ∧
    HpR X Q (⟨hd.toNat, alignSize 16⟩ :: bt) (X.τ + X.D + collectP X.cs1 + 16) M ∧ Tr X t2 M ∧
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧ (Model.TM.nextScalars X.cs1).run tk = some (tail, t2) ∧
    M.getMem (X.at_ 0x40) = hd ∧ hd.toNat % 8 = 0 ∧ X.env.alloc.bottom ≤ hd.toNat ∧
    hd.toNat + 16 ≤ X.env.alloc.top ∧
    r .x26 = BitVec.ofNat 64 cap ∧ r .x25 = BitVec.ofNat 64 tail.length ∧ TB M (r .x23) cap tail bt

theorem lw_of {k : Nat} {f : E} {pt : List E} {c : E} {tk : Model.TState} {Q : Word} {r : Reg → Word}
    {M : MachineState} (h : Ls X k f pt c tk Q r M) : Lw X k f pt c tk Q r M := by
  obtain ⟨F, hE, hX, ⟨-, y19, -⟩, hrest⟩ := h
  exact ⟨F, hE, hX, y19, hrest⟩

theorem nw_of {k : Nat} {f : E} {pt : List E} {c : E} {tk : Model.TState} {Q : Word} {tail : List E}
    {t2 : Model.TState} {bt : List Hole} {cap : Nat} {hd : Word} {r : Reg → Word} {M : MachineState}
    (h : Ns X k f pt c tk Q tail t2 bt cap hd r M) : Nw X k f pt c tk Q tail t2 bt cap hd r M := by
  obtain ⟨hL, hH, T, -, -, s70, hns2, s40, a8, alo, ahi, x26, x25, hTB⟩ := h
  exact ⟨lw_of hL, hH, T, s70, hns2, s40, a8, alo, ahi, x26, x25, hTB⟩

/-- **`Nw` through a run writing only the stack below `sp`** (the `clmul` calls), at registers agreeing on the ones
it names. -/
theorem nw_stk (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat} {f : E} {pt : List E} {c : E}
    {tk : Model.TState} {Q : Word} {tail : List E} {t2 : Model.TState} {bt : List Hole} {cap : Nat} {hd : Word}
    {r r' : Reg → Word} {M M' : MachineState} (h : Nw X k f pt c tk Q tail t2 bt cap hd r M)
    (hf : FrameW (fun y => X.env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < X.sp.toNat) M M')
    (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) (h19 : r' .x19 = r .x19) (h23 : r' .x23 = r .x23)
    (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26) : Nw X k f pt c tk Q tail t2 bt cap hd r' M' := by
  obtain ⟨⟨F, hE, hX, y19, hk, hAc, hP, he, h48, h50⟩, ⟨g, hA, hfr, hold, hhi⟩, T, s70, hns2, s40, a8, alo, ahi,
    x26, x25, hTB⟩ := h
  have hsp := O.sp_toNat
  have hroom := O.room'
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  set lv := (⟨hd.toNat, alignSize 16⟩ :: bt) ++ X.pb Q :: X.live
  have hl : ∀ b ∈ X.live, b ∈ lv := fun b hb => List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  have hQ : X.pb Q ∈ lv := List.mem_append_right _ (List.mem_cons_self ..)
  have hfs : FrameW (SW X lv 0xa0 0xa0) M M' := hf.mono fun y h => .inl (StepW.stack h.1 h.2)
  have hst : X.env.Static M' := X.env.static_frameW F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hfs
    fun a h => sw_static O C h
  have hs : ∀ o, o < 0x150 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hf _ fun h => by have := O.at_toNat ho; omega
  have hTB' : TB M' (r .x23) cap tail bt := hTB.keep fun d hd y h1 h2 => blk_sw' O C hfs hA.1 hl
    (List.mem_append_left _ (List.mem_cons_of_mem _ hd))
    (fun h => hfr d (List.mem_cons_of_mem _ hd) (List.mem_cons_of_mem _ h)) h1 h2
  refine ⟨⟨Fr.sw O C hfs (by decide) F hl hst hc h2, Eqs.sw O hfs (by decide) F hA.1 hl hE,
    Fx.sw O C hfs (by decide) hX, h19.trans y19, hk, hAc, Pt.sw O C hfs hA hl hQ (by omega) (by decide) hP, he,
    (hs _ (by decide)).trans h48, (hs _ (by decide)).trans h50⟩,
    ⟨g, Auto.allocAt_frame hA hf fun y hy => Auto.keepA_out hA.1 (by omega), hfr, hold, hhi⟩,
    Tr.keepU C T hf fun y hy => (StepW.stack (lv := X.live) hy.1 hy.2).heapW (fun b hb _ => hb)
      (by rw [F.2.1]; omega),
    (hs _ (by decide)).trans s70, hns2, (hs _ (by decide)).trans s40, a8, alo, ahi, h26.trans x26, h25.trans x25,
    by rw [h23]; exact hTB'⟩

/-- **The head element computed** (label 170): `claim + f * Σ tail`'s limbs in `a2`, `a0`, the head in `s0`. -/
def S170 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q f tail t2 bt cap hd, Nw X k f pt c tk Q tail t2 bt cap hd r M ∧ r .x8 = hd ∧
    r .x12 = (Model.limbs (c + f * Model.sumRust tail)).1 ∧ r .x10 = (Model.limbs (c + f * Model.sumRust tail)).2

set_option rv_sym.heap true in
/-- **The product and the claim** (labels 114 to 169): three `clmul` calls and the reduction, the head loaded; to
`S170`. -/
theorem sd_mul {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {nC : Nat}
    (hC : ClmulC X.env p L.clmul.idx nC) (hnC : 0x150 + nC ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hN : ∀ R M, S170 X k R M → At X p i Q rest 340 R M)
    {R : Reg → Word} {M : MachineState} (h : S114 X k R M) : At X p i Q rest 228 R M := by
  obtain ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, hd, hNs, x9, x8⟩ := h
  have F := hNs.1.1
  obtain ⟨-, -, x20, -, -, -, x27⟩ := id hNs.1.2.2.2.1
  have s78 := hNs.2.2.2.1
  have s80 := hNs.2.2.2.2.1
  have s40 := hNs.2.2.2.2.2.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hng := O.need_ge
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have K : Unit → Nw X k f pt c tk Qp tail t2 bt cap hd R M := fun _ => nw_of hNs
  clear hNs
  unfold At
  rv_introT hx2
  rv_symTH hp stop [340] with [hL, hnC] using [hC]
  · exact F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf : FrameW (fun y => X.env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < X.sp.toNat) M m3 := fun a ha => by
    have hs : ¬ StackW X.env (X.top + 18446744073709551280#64) (fun _ => False) a := fun h => h.elim ha id
    rw [hret3_14 a hs, hret2_14 a hs, hret1_14 a hs]
  have hm : ∀ o, o < 0x150 → m3.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hf _ fun h => by have := O.at_toNat ho; omega
  have m78 : m3.getMem (X.top + 18446744073709551400#64) = (Model.limbs c).1 := by
    rw [at_lit X (o := 0x78) (k := 18446744073709551400) rfl, hm _ (by decide), s78]
  have m80 : m3.getMem (X.top + 18446744073709551408#64) = (Model.limbs c).2 := by
    rw [at_lit X (o := 0x80) (k := 18446744073709551408) rfl, hm _ (by decide), s80]
  have m40 : m3.getMem (X.top + 18446744073709551344#64) = hd := by
    rw [at_lit X (o := 0x40) (k := 18446744073709551344) rfl, hm _ (by decide), s40]
  refine hN _ _ ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, hd,
    nw_stk O C (K ()) hf (hret3_18.trans (hret2_18.trans hret1_18)) rfl rfl rfl rfl rfl, m40, ?_, ?_⟩ <;>
    simp only [Tactic.rf, m78, m80, x20, x27, x9, x8] <;>
    rw [limbs_add_xor', ← Model.eMul_eq, eMul_eq_halves]
  · field_norm
    ac_rfl
  · rw [BitVec.xor_comm (Model.limbs f).2 (Model.limbs f).1]
    field_norm
    ac_rfl

/-- **`Nw` through stores into the head's 16 bytes**, at registers agreeing on the ones it names. -/
theorem nw_keep (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat} {f : E} {pt : List E} {c : E}
    {tk : Model.TState} {Q : Word} {tail : List E} {t2 : Model.TState} {bt : List Hole} {cap : Nat} {hd : Word}
    {r r' : Reg → Word} {M M' : MachineState} (h : Nw X k f pt c tk Q tail t2 bt cap hd r M)
    (hf : FrameW (fun y => hd.toNat ≤ y.toNat ∧ y.toNat < hd.toNat + 16) M M')
    (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) (h19 : r' .x19 = r .x19) (h23 : r' .x23 = r .x23)
    (h25 : r' .x25 = r .x25) (h26 : r' .x26 = r .x26) : Nw X k f pt c tk Q tail t2 bt cap hd r' M' := by
  obtain ⟨⟨F, hE, hX, y19, hk, hAc, hP, he, h48, h50⟩, ⟨g, hA, hfr, hold, hhi⟩, T, s70, hns2, s40, a8, alo, ahi,
    x26, x25, hTB⟩ := h
  have hg := hA.1
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have := O.sp_toNat; have := O.room'
  set hb : Hole := ⟨hd.toNat, alignSize 16⟩ with hhb
  have hbm : hb ∈ (hb :: bt) ++ X.pb Q :: X.live := List.mem_cons_self ..
  have hbl : hb ∉ X.live := fun h => hfr hb (List.mem_cons_self ..) (List.mem_cons_of_mem _ h)
  have hl : ∀ b ∈ X.live, b ∈ (hb :: bt) ++ X.pb Q :: X.live := fun b hb' =>
    List.mem_append_right _ (List.mem_cons_of_mem _ hb')
  have hW : ∀ y : Word, (hd.toNat ≤ y.toNat ∧ y.toNat < hd.toNat + 16) → WrU X y := fun y hy =>
    heapW_of_mem hg hbm hbl hl (by simp only [hhb]; omega) (by simp only [hhb, alignSize_16]; omega)
  have hmem : ∀ y : Word, (hd.toNat ≤ y.toNat ∧ y.toNat < hd.toNat + 16) → hb.Mem y.toNat :=
    fun y hy => by simp only [hhb, Hole.Mem, Hole.stop, alignSize_16]; omega
  have hs : ∀ y : Word, (hd.toNat ≤ y.toNat ∧ y.toNat < hd.toNat + 16) →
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
  refine ⟨⟨Fr.keepU O F hf hW hs hst hc h2,
    eqs_keep F.1 (fun y h1 h2 => hf y fun h => eqsU_lv F hg hl y h1 h2 (hW y h)) hE, ?_, h19.trans y19, hk, hAc,
    ⟨(hsl _ (by decide)).trans p60, (hsl _ (by decide)).trans p90, (hsl _ (by decide)).trans p88, hlen,
      fun j hj => ?_, hin, hnl⟩, he, (hsl _ (by decide)).trans h48, (hsl _ (by decide)).trans h50⟩,
    ⟨g, ?_, hfr, hold, hhi⟩, Tr.keepU C T hf hW, (hsl _ (by decide)).trans s70, hns2, (hsl _ (by decide)).trans s40,
    a8, alo, ahi, h26.trans x26, h25.trans x25, ?_⟩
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

/-- **The head stored** (label 172): the head element at `hd`, in `s0`. -/
def S172 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q f tail t2 bt cap hd, Nw X k f pt c tk Q tail t2 bt cap hd r M ∧ r .x8 = hd ∧
    EAtH M hd (Model.limbs (c + f * Model.sumRust tail))

set_option rv_sym.heap true in
/-- **The head element stored** (labels 170, 171); to `S172`. -/
theorem sd_store {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hN : ∀ R M, S172 X k R M → At X p i Q rest 344 R M)
    {R : Reg → Word} {M : MachineState} (h : S170 X k R M) : At X p i Q rest 340 R M := by
  obtain ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, hd, hNw, x8, x12, x10⟩ := h
  have F := hNw.1.1
  obtain ⟨-, -, -, -, -, -, a8, alo, ahi, -, -, -⟩ := id hNw
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have hsp := O.sp_toNat
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hlt : X.env.alloc.top < 2 ^ 64 - 16 := by have := X.env.stackLimit.isLt; omega
  subst x8
  have t8 : (R .x8 + 8#64).toNat = (R .x8).toNat + 8 := toNat_add_ofNat (by omega)
  have n1 : R .x8 ≠ R .x8 + 8#64 := fun e => by have := congrArg BitVec.toNat e; omega
  have hRr : R .x2 = X.top + 0xfffffffffffffeb0#64 ∧
      R .x12 = (Model.limbs (c + f * Model.sumRust tail)).1 ∧ R .x10 = (Model.limbs (c + f * Model.sumRust tail)).2 :=
    ⟨F.2.2.1, x12, x10⟩
  have K : Unit → Nw X k f pt c tk Qp tail t2 bt cap (R .x8) R M := fun _ => hNw
  clear hNw
  unfold At
  rv_introT hRr
  rv_symTH hp stop [344]
  have hf : FrameW (fun y => (R .x8).toNat ≤ y.toNat ∧ y.toNat < (R .x8).toNat + 16) M
      ((M.setMem (R .x8) (Model.limbs (c + f * Model.sumRust tail)).1).setMem (R .x8 + 8#64)
        (Model.limbs (c + f * Model.sumRust tail)).2) :=
    ((FrameW.refl _ _).setMem ⟨le_refl _, by omega⟩).setMem ⟨by omega, by omega⟩
  refine hN _ _ ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, R .x8, nw_keep O C (K ()) hf (by
      simp only [MachineState.code_setMem]) rfl rfl rfl rfl rfl, rfl, ?_⟩
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero, gs_eq, gs_ne n1]
  trivial

end Rv64mc.ProofF.Transcript.Sumcheck
