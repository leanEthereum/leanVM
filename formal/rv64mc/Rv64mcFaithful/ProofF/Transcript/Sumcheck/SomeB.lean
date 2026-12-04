/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.SomeB

  **The `Some f` round's head** (labels 84 to 101, 535, 536): `next_scalars`' `Err` to `Er`; else 16 bytes by
  `allocate_first_fit` (`halt` without room), the head spilled at `0x40`, `used` raised, to the cut `S102`.

  ## Main results

  * `sb_alloc`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.SomeA

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

set_option rv_sym.heap true in
/-- **`next_scalars`' result and the head** (labels 84 to 101, 535, 536): `Err` to `Er`; else 16 bytes by
`allocate_first_fit` (`halt` without room), the head spilled at `0x40`, `used` raised, to `S102`. -/
theorem sb_alloc {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m)
    (hF : AffSpecT X.env p L.allocateFirstFit.idx) (hH : HaltH X.env p L.halt.idx) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hE : ∀ R M, Er X R M → At X p i Q rest 994 R M) (hN : ∀ R M, S102 X k R M → At X p i Q rest 204 R M)
    {R : Reg → Word} {M : MachineState} (h : S84 X k R M) : At X p i Q rest 168 R M := by
  obtain ⟨pt, c, tk, Qp, f, hLp, h78, h80, h70, hres⟩ := h
  have F := hLp.1
  obtain ⟨r18, r19, r20, r21, r22, r24, r27⟩ := id hLp.2.2.2.1
  obtain ⟨x0, -, -, -, -, -, -, -, -, -⟩ := id hLp.2.2.1
  obtain ⟨p60, p90, p88, -, -, hin, hnl⟩ := id hLp.2.2.2.2.2.2.1
  have hAc := hLp.2.2.2.2.2.1
  have hk := hLp.2.2.2.2.1
  have he := hLp.2.2.2.2.2.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hae := O.alloc
  have hAd : allocA.toNat = X.env.alloc.heap := by rw [hae]; rfl
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have eb8 : X.top + 18446744073709551464#64 = X.at_ 0xb8 := at_lit X rfl
  unfold At
  rcases hres with ⟨tail, t2, bt, hns2, ⟨g, hA, hfr, hold, hhi⟩, T, hEV⟩ | ⟨hns2, hnf, hHp, hb8, hc0⟩
  swap
  · -- `Err`: to `Er`
    have hRr : R .x2 = X.top + 0xfffffffffffffeb0#64 ∧ R .x18 = 0xffffffffffffffff#64 := ⟨hx2, r18⟩
    rv_introT hRr
    rv_symTH hp stop [994]
    · exact hE _ _ ⟨Fr.loc O F (FrameW.refl _ M) rfl rfl, ⟨Qp, hHp, p88, p90, hin, hnl⟩, x0, r22, r24,
        sa_none hAc hk he hns2, sa_notFail hAc hk he hns2 hnf,
        by rw [at_lit X (o := 0xc0) (k := 18446744073709551472) rfl]; exact hc0⟩
    · exact absurd (by rw [eb8]; exact hb8) hc
  · obtain ⟨cap, hcap, -, hlen, hTB⟩ := evec_tb hEV
    rw [at_b8_8] at hTB
    rw [at_b8_16] at hlen
    have hcl := hTB.2.2.1
    have hcap' : M.getMem (X.top + 18446744073709551464#64) ≠ 0xffffffffffffffff#64 := by
      rw [eb8, hcap]; intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl] at this
      have := hTB.2.2.2.1; simp at *; omega
    have hs := hF.site hae (g := g) (lv := bt ++ X.pb Qp :: X.live) (τ := g.list.hi) le_rfl hAd
    have hAS : AllocAtS X.env M g (bt ++ X.pb Qp :: X.live) := ⟨hA⟩
    have hRr : R .x2 = X.top + 0xfffffffffffffeb0#64 ∧ R .x18 = 0xffffffffffffffff#64 ∧ R .x22 = allocA ∧
        R .x24 = allocA + 8#64 := ⟨hx2, r18, r22, r24⟩
    have hn : X.n ≠ 0 := by omega
    have ec0 : X.top + 18446744073709551472#64 = X.at_ 0xc0 := at_lit X rfl
    have ec8 : X.top + 18446744073709551480#64 = X.at_ 0xc8 := at_lit X rfl
    have e40 : X.top + 18446744073709551344#64 = X.at_ 0x40 := at_lit X rfl
    have tb8 := O.at_toNat (o := 0xb8) (by decide)
    have tc0 := O.at_toNat (o := 0xc0) (by decide)
    have tc8 := O.at_toNat (o := 0xc8) (by decide)
    have t40 := O.at_toNat (o := 0x40) (by decide)
    rv_introT hRr
    rv_symTH hp stop [994, 204] with [hL] using [hs, hH]
    · exact absurd hc hcap'
    · intro fr st r' m' h2 hacc
      refine hstop fr st r' m' ⟨h2, .inl fun hr => ?_⟩ hacc
      rw [eb8] at hret1_16
      rw [ec0] at hc
      have hgn := AffErr.of_eq hret1_16 (w := X.at_ 0xc0) (by omega) hc
      exact galloc_none_not_room hA.1 hhi (by decide) hgn (room_round1 F hn hr).1
    · rw [eb8] at hret1_14 hret1_16
      rw [ec0] at hc
      rw [ec8, eb8, e40, ec0]
      obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, -⟩ := hwf
      obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := X.at_ 0xc0) (by omega) hc
      have hq := hNw.ptr (X.at_ 0xb8) rfl
      have hD := (hNw.done (X.at_ 0xc8) (by omega)).under (s' := X.at_ 0x40) (w := m1.getMem (X.at_ 0xb8))
        (.inr (by omega)) (.inr (by omega))
      have hlo := hD.lo
      have hhi' := hD.hi
      have h8' := hD.al8
      have htop := hD.top
      have hfr' := hD.fresh
      have e16 : (16#64 : Word).toNat = 16 := rfl
      have e8 : (8#64 : Word).toNat = 8 := rfl
      simp only [e16, e8, alignSize_16] at hlo hhi' h8' htop hfr' hD
      have hAm := hD.mem
      have hstA : StepW X.env (bt ++ X.pb Qp :: X.live) X.sp allocA :=
        StepW.static (by rw [hAd]) (by rw [hAd]; omega)
      have n40 : X.at_ 0x40 ≠ allocA := at_ne_A O (by decide)
      have hf0 : FrameW (fun y => (StepW X.env (bt ++ X.pb Qp :: X.live) X.sp y ∨
          (X.sp.toNat + 0xb8 ≤ y.toNat ∧ y.toNat < X.sp.toNat + 0xd0)) ∨ y = X.at_ 0x40) M
          ((m1.setMem (X.at_ 0x40) (m1.getMem (X.at_ 0xb8))).setMem allocA
            (m1.getMem allocA + m1.getMem (X.at_ 0xc8))) := fun y hy => by
        simp only [not_or] at hy
        rw [MachineState.getMem_setMem_ne (fun e => hy.1.1 (by rw [e]; exact hstA)),
          MachineState.getMem_setMem_ne (fun e => hy.2 e)]
        refine hret1_14 y ?_
        rintro (h | rfl | rfl | rfl)
        · exact hy.1.1 h
        · exact hy.1.2 ⟨by omega, by omega⟩
        · rw [show X.at_ 0xb8 + 8 = X.at_ 0xc0 from at_b8_8 X] at hy; exact hy.1.2 ⟨by omega, by omega⟩
        · rw [show X.at_ 0xb8 + 16 = X.at_ 0xc8 from at_b8_16 X] at hy; exact hy.1.2 ⟨by omega, by omega⟩
      have hf : FrameW (fun y => SW X (bt ++ X.pb Qp :: X.live) 0xb8 0xd0 y ∨ y = X.at_ 0x40) M
          ((m1.setMem (X.at_ 0x40) (m1.getMem (X.at_ 0xb8))).setMem allocA
            (m1.getMem allocA + m1.getMem (X.at_ 0xc8))) := hf0.mono fun y h => by
        rcases h with (h | h) | h
        · exact .inl (.inl h)
        · exact .inl (.inr (.inl h))
        · exact .inr h
      have hl : ∀ b ∈ X.live, b ∈ bt ++ X.pb Qp :: X.live := fun b hb =>
        List.mem_append_right _ (List.mem_cons_of_mem _ hb)
      have hsl : ∀ o, o < 0x150 → o + 8 ≤ 0xb8 → o ≠ 0x40 → ((m1.setMem (X.at_ 0x40) (m1.getMem (X.at_ 0xb8))).setMem
          allocA (m1.getMem allocA + m1.getMem (X.at_ 0xc8))).getMem (X.at_ o) = M.getMem (X.at_ o) :=
        fun o ho h8 h4 => hf _ fun h => h.elim (slot_sw O C ho (.inl h8)) (at_ne O ho (by decide) h4)
      have hst' : X.env.Static ((m1.setMem (X.at_ 0x40) (m1.getMem (X.at_ 0xb8))).setMem allocA
          (m1.getMem allocA + m1.getMem (X.at_ 0xc8))) :=
        X.env.static_frameW hSt hf fun a ha => ha.elim (sw_static O C) fun e => by rw [e]; right; omega
      have hblk : ∀ d ∈ bt, ∀ y : Word, d.addr ≤ y.toNat → y.toNat < d.addr + d.size →
          ((m1.setMem (X.at_ 0x40) (m1.getMem (X.at_ 0xb8))).setMem allocA
            (m1.getMem allocA + m1.getMem (X.at_ 0xc8))).getMem y = M.getMem y := fun d hd y h1 h2 => by
        have hbk := hA.1.2.2.1.block d (List.mem_append_left _ hd)
        rw [hA.1.1, hA.1.2.1] at hbk
        simp only [Hole.stop] at hbk
        refine hf _ fun h => h.elim (blk_sw O C hA.1 hl (List.mem_append_left _ hd)
          (fun h => hfr d hd (List.mem_cons_of_mem _ h)) h1 h2) fun e => ?_
        rw [e] at h1 h2; omega
      apply hN
      refine ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, m1.getMem (X.at_ 0xb8),
        ls_sw40 O C hf hA hl (List.mem_append_right _ (List.mem_cons_self ..)) hLp hst'
          (by simp only [MachineState.code_setMem]; exact hret1_17) ⟨rfl, r19, r20, r21, rfl, rfl, r27⟩ rfl,
        ⟨g', by rw [hq]; exact hAm, ?_, hold, by omega⟩, Tr.keepU C T hf0 fun y h => ?_,
        (hsl _ (by decide) (by decide) (by decide)).trans h78, (hsl _ (by decide) (by decide) (by decide)).trans h80,
        (hsl _ (by decide) (by decide) (by decide)).trans h70, hns2,
        by rw [gs_ne n40, gs_eq], by rw [hq]; exact h8', by rw [hq]; exact hlo, by rw [hq]; exact hhi', hcap, hlen,
        hTB.keep hblk⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · rw [hq]; exact fun h => hfr' (List.mem_append_right _ h)
        · exact hfr b hb
      · rcases h with (h | h) | rfl
        · exact h.heapW (fun b hb _ => hl b hb) (by rw [F.2.1]; unfold Ctx.sp at hsp ⊢; omega)
        · exact loc_wrU O F (by unfold Loc; omega)
        · exact loc_wrU O F (loc_at O (by decide))

end Rv64mc.ProofF.Transcript.Sumcheck
