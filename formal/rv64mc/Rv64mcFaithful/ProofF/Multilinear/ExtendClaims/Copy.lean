/-
  Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Copy

  **The claim pushed** (labels 66 to 78): `memcpy(ptr + 80 len, sp, 80)` (`MemcpyGH`), the length stored one more,
  then to the next claim (label 17, `I17`) or the exit (label 86, `Iexit`).
-/

import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Push

namespace Rv64mc.ProofF.Multilinear.ExtendClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (ClaimArrH capTo growsP claimCost extendP ExtendClaimsPre ExtendClaimsFail)
open Rv64mc.GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {R0 : Reg → Word} {m0 : MachineState} {cs : List (Model.StackWeightRust × E)} {claims : List ColumnClaim}
  {l : Model.LayoutRust} {cbs : List (List Hole)} {bc : Word} {lbs live own : List Hole} {τ : Nat}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

theorem shl80 (n : Nat) : BitVec.ofNat 64 n <<< 6 + BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (80 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **After the copy and the length's store**: the claim pushed, the loop's state at claim `j + 1`. -/
theorem Fx.pushed (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {j : Nat}
    {c : ColumnClaim} {pl : Model.PlacementRust} {R R1 : Reg → Word} {M m1 : MachineState} {d : Word}
    (hI : I66 env top R0 m0 cs claims l live own τ j c pl R M)
    (hd : d = M.getMem (R .x8 + 8#64) + (R .x18 <<< 6 + R .x18 <<< 4))
    (h2 : R1 .x2 = top + 0xffffffffffffff60#64) (h8 : R1 .x8 = R .x8) (h9 : R1 .x9 = R .x9)
    (h19 : R1 .x19 = R .x19) (h20 : R1 .x20 = R .x20) (h21 : R1 .x21 = R .x21) (hsv : Sv R0 R1)
    (hfr : ∀ a, ¬ StackW env (top + 0xffffffffffffff60#64)
      (fun a => d.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < d.toNat + (80#64 : Word).toNat) a → m1.getMem a = M.getMem a)
    (hS1 : env.Static m1)
    (hby : ∀ k < (80#64 : Word).toNat,
      m1.getByte (d + BitVec.ofNat 64 k) = M.getByte (top + 0xffffffffffffff60#64 + BitVec.ofNat 64 k))
    (hcd1 : m1.code = M.code) :
    claims[j]? = some c ∧ NF l claims (j + 1) ∧
      St env top R0 m0 live own R1 (m1.setMem (R .x8 + 16#64) (R .x18 + 1#64)) ∧
      Hs env R0 m0 cs claims l live own τ (spent l claims (memNat m0 (R0 .x10).toNat) cs.length (j + 1)) (j + 1)
        (m1.setMem (R .x8 + 16#64) (R .x18 + 1#64)) := by
  obtain ⟨hcj, hpl, hnf, hst, -, h18, g, lv, bufs, spb, hA, hperm, hSC, hbufs, hspb, hhi, hcap, hroom, hvec, h160,
    h96, h88⟩ := hI
  obtain ⟨r2, r8, r9, r19, r20, r21, -, hK, hF, hS, hcd⟩ := hst
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have ht := F.room
  have hal := F.al
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  have e160 : (top + 0xffffffffffffff60#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  obtain ⟨cap, ptr, buf, ebs, hcw, hcm, hpw, hlw, hle, hlt, hov, hbuf, hbs⟩ := sc_hdr hSC
  rw [len_preC] at hlw hle
  obtain ⟨sw, -, -, se8, se16⟩ := F.selfWin
  have sal := F.self.1
  have hsend := win_end sw
  have hlv : ∀ b ∈ live, b ∉ own → b ∈ lv := fun b hb ho =>
    hperm.mem_iff.2 (List.mem_append_right _ (List.mem_append_right _ (List.mem_diff_of_mem hb ho)))
  have hbl : ∀ b ∈ bufs, b ∈ lv := fun b hb =>
    hperm.mem_iff.2 (List.mem_append_right _ (List.mem_append_left _ hb))
  have hsb : ∀ b ∈ spb, b ∈ lv := fun b hb => hperm.mem_iff.2 (List.mem_append_left _ hb)
  have hnd := Rv64mc.ProofF.Heap.canon_nodup hA.1.2.2.1
  have hndb : (spb ++ bufs).Nodup := by
    have := (hperm.nodup_iff.1 hnd)
    rw [← List.append_assoc] at this
    exact this.of_append_left
  rw [hcm] at hroom
  obtain ⟨b, rfl, hb1, hb2⟩ : ∃ b, buf = [b] ∧ b.addr = ptr.toNat ∧ b.size = alignSize (80 * cap) := by
    rcases hbuf with ⟨h, -⟩ | ⟨-, b, h1, h2, h3⟩
    · omega
    · exact ⟨b, h1, h2, h3⟩
  subst hbs
  have hbm : b ∈ lv := hbl b (by simp)
  obtain ⟨bb1, bb2, bb3⟩ := allocAt_block hA hbm
  have hasz := le_alignSize (80 * cap)
  have hbn : b ∉ live ∨ b ∈ own := (hbufs b (by simp)).1
  have hap := F.hdr_apart hA hlv hbm hbn
  have hpw' : M.getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr := hpw
  have hdw : d = ptr + BitVec.ofNat 64 (80 * lenC l claims cs.length j) := by rw [hd, r8, hpw, h18, shl80]
  have hdn : d.toNat = ptr.toNat + 80 * lenC l claims cs.length j := by rw [hdw, toNat_add_ofNat (by omega)]
  have hdal : d.toNat % 8 = 0 := by rw [hdn]; omega
  have e80 : (80#64 : Word).toNat = 80 := rfl
  -- the copy's and the store's write set
  have hF' : FrameW (fun y => (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 160) ∨
      (d.toNat ≤ y.toNat ∧ y.toNat < d.toNat + 80) ∨ y = R0 .x10 + 16#64) M
      (m1.setMem (R .x8 + 16#64) (R .x18 + 1#64)) := by
    refine FrameW.setMem (fun a ha => hfr a fun h => ha ?_) (.inr (.inr (by rw [r8])))
    rcases h with h | h
    · exact .inl (by rw [e160] at h; exact h)
    · exact .inr (.inl (by rw [e80] at h; omega))
  -- the words the write set misses
  have kb : ∀ e ∈ lv, e ≠ b → (e ∉ live ∨ e ∈ own) → ∀ y : Word, e.Mem y.toNat →
      (m1.setMem (R .x8 + 16#64) (R .x18 + 1#64)).getMem y = M.getMem y := fun e he hne hn y hm => by
    obtain ⟨c1, c2, -⟩ := allocAt_block hA he
    have hdj := Layout.live_disj hA he hbm hne
    have hap' := F.hdr_apart hA hlv he hn
    simp only [Disj, Hole.Mem, Hole.stop] at hm hdj hap'
    refine hF' y ?_
    rintro (h | h | rfl)
    · omega
    · omega
    · rw [se16] at hm; omega
  have kh : ∀ y : Word, (R0 .x10).toNat ≤ y.toNat → y.toNat < (R0 .x10).toNat + 16 →
      (m1.setMem (R .x8 + 16#64) (R .x18 + 1#64)).getMem y = M.getMem y := fun y h1 h2 => by
    refine hF' y ?_
    obtain ⟨-, hs⟩ := F.self
    rintro (h | h | rfl)
    · rcases hs with ⟨hs, -⟩ | ⟨e, he, -, -, he2⟩
      · omega
      · obtain ⟨-, c2, -⟩ := F.blk he; simp only [Hole.stop] at he2; omega
    · simp only [Hole.stop] at hap; omega
    · rw [se16] at h2; omega
  have kd : ∀ y : Word, ptr.toNat ≤ y.toNat → y.toNat < d.toNat →
      (m1.setMem (R .x8 + 16#64) (R .x18 + 1#64)).getMem y = M.getMem y := fun y h1 h2 => by
    refine hF' y ?_
    simp only [Hole.stop] at hap
    rintro (h | h | rfl)
    · omega
    · omega
    · rw [se16] at h1 h2; omega
  have hsd : ∀ e ∈ spb, e ≠ b := fun e he h =>
    List.disjoint_of_nodup_append hndb he (by rw [h]; simp)
  have hed : ∀ e ∈ ebs.flatten, e ≠ b := fun e he h => by
    have := hndb.of_append_right
    rw [List.singleton_append, List.nodup_cons] at this
    exact this.1 (h ▸ he)
  -- the element at `sp`
  have hx0 : ScEl M (top + 0xffffffffffffff60#64) (.eq (pl.stackPoint c.point l.stackLog), c.value) spb := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [GenF.Layouts.StackClaim.f0, GenF.Layouts.StackWeight.tagOffset, BitVec.add_zero]
      exact h160
    · simp only [GenF.Layouts.StackClaim.f0, GenF.Layouts.StackWeight.Eq.f0, BitVec.add_zero]
      rw [BitVec.add_assoc]; exact hvec
    · simp only [GenF.Layouts.StackClaim.f1, GenF.Layouts.E.c0, BitVec.add_zero]
      rw [BitVec.add_assoc]; exact h96
    · simp only [GenF.Layouts.StackClaim.f1, GenF.Layouts.E.c1]
      rw [BitVec.add_assoc, BitVec.add_assoc]; exact h88
  have hx1 := scEl_move (q := d) hx0 (fun o ho h8 => by
      have hy : (d + BitVec.ofNat 64 o).toNat = d.toNat + o := toNat_add_ofNat (by omega)
      have hne : d + BitVec.ofNat 64 o ≠ R .x8 + 16#64 := fun h => by
        have := congrArg BitVec.toNat h
        rw [hy, r8, se16] at this
        simp only [Hole.stop] at hap
        omega
      rw [show (m1.setMem (R .x8 + 16#64) (R .x18 + 1#64)).getMem (d + BitVec.ofNat 64 o) =
        m1.getMem (d + BitVec.ofNat 64 o) by simp [MachineState.getMem, MachineState.setMem, hne]]
      exact word_of_bytes (n := 80) hdal (by rw [e160]; omega) (by omega) (by rw [e160]; omega) h8 (by omega)
        (fun k hk => hby k (by rw [e80]; exact hk)))
    (fun y ⟨e, he, hm⟩ => kb e (hsb e he) (hsd e he) (hspb e he).1 y hm)
  have hlen1 : lenC l claims cs.length (j + 1) = lenC l claims cs.length j + 1 :=
    (spent_succ_some (cap := memNat m0 (R0 .x10).toNat) (len := cs.length) hcj (getD_some hpl)).2.1
  have hSC' := StackClaimsAtH.push (x := (.eq (pl.stackPoint c.point l.stackLog), c.value)) (eb := spb) hSC
    (fun o ho _ => kh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega))
    (by
      rw [len_preC]
      show (m1.setMem (R .x8 + 16#64) (R .x18 + 1#64)).getMem (R0 .x10 + 16#64) = _
      rw [r8, MachineState.getMem_setMem_eq, h18]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega)
    (by
      rw [show R0 .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = R0 .x10 from BitVec.add_zero _, hcw,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, len_preC]
      exact hroom)
    (fun k hk o ho h8 => by
      rw [len_preC] at hk
      rw [hpw']
      have hy : (ptr + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 o).toNat = ptr.toNat + 80 * k + o := by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      exact kd _ (by rw [hy]; omega) (by rw [hy, hdn]; omega))
    (by rw [hpw', len_preC, ← hdw]; exact hx1)
    (fun y ⟨e, he, hm⟩ => kb e (hbl e (List.mem_append_right _ he)) (hed e he)
      (hbufs e (List.mem_append_right _ he)).1 y hm)
  have hpre : cs ++ preC l claims (j + 1) =
      cs ++ preC l claims j ++ [(.eq (pl.stackPoint c.point l.stackLog), c.value)] := by
    rw [preC_succ hcj, Model.onStackRust, getD_some hpl]; simp
  -- the header word written is `self`'s
  have hhw : ∀ a, a = R0 .x10 + 16#64 → a.toNat < top.toNat - 64 ∨ top.toNat ≤ a.toNat := fun a ha => by
    obtain ⟨-, hs⟩ := F.self
    rw [ha, se16]
    rcases hs with ⟨hs, -⟩ | ⟨e, he, -, -, he2⟩
    · omega
    · obtain ⟨-, c2, -⟩ := F.blk he; simp only [Hole.stop] at he2; omega
  refine ⟨hcj, hnf, ⟨h2, h8.trans r8, h9.trans r9, h19.trans r19, h20.trans r20, h21.trans r21, hsv,
    keep_frame hK hF' (by omega) fun a h => ?_, FrameW.trans hF hF' fun a h => ?_, ?_, ?_⟩,
    g, lv, [b] ++ ebs.flatten ++ spb, ?_, ?_, by rw [hpre]; exact hSC', fun e he => ?_, hhi, ?_⟩
  · rcases h with h | h | h
    · exact .inl (by omega)
    · exact .inl (by omega)
    · exact hhw a h
  · rcases h with h | h | rfl
    · exact .inl ⟨h.1, by rw [F.h2]; omega⟩
    · refine .inr (.inr (.inr ⟨by omega, by omega, fun ⟨e, he, ho, hm⟩ => ?_⟩))
      have hne : e ≠ b := fun h => by subst h; exact hbn.elim (· he) (ho ·)
      have hdj := Layout.live_disj hA (hlv e he ho) hbm hne
      simp only [Disj, Hole.Mem, Hole.stop] at hm hdj
      omega
    · refine .inr (.inl ?_)
      show (R0 .x10).toNat ≤ _ ∧ _ < (R0 .x10).toNat + 24
      rw [se16]; omega
  · refine EnvH.static_setMem hS1 ?_
    obtain ⟨-, hs⟩ := F.self
    rw [r8, se16]
    rcases hs with ⟨hs, -⟩ | ⟨e, he, -, -, he2⟩
    · exact .inr (by omega)
    · obtain ⟨-, c2, -⟩ := F.blk he; simp only [Hole.stop] at he2; exact .inl (by omega)
  · rw [MachineState.code_setMem, hcd1, hcd]
  · refine allocAt_keep' hA hF' fun a h => ?_
    rcases h with h | h | rfl
    · exact ⟨by omega, fun h' hh hm => by have := hole_free hA.1 hh hm; omega⟩
    · refine ⟨by omega, fun h' hh hm => (hole_free hA.1 hh hm).2.2 b hbm ?_⟩
      simp only [Hole.Mem, Hole.stop]; omega
    · obtain ⟨-, hs⟩ := F.self
      rw [se16]
      rcases hs with ⟨hs, -⟩ | ⟨e, he, ho, he1, he2⟩
      · exact ⟨by omega, fun h' hh hm => by have := hole_free hA.1 hh hm; omega⟩
      · obtain ⟨-, c2, -⟩ := F.blk he
        simp only [Hole.stop] at he2
        refine ⟨by omega, fun h' hh hm => (hole_free hA.1 hh hm).2.2 e (hlv e he ho) ?_⟩
        simp only [Hole.Mem, Hole.stop]; omega
  · refine hperm.trans ?_
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _
  · rcases List.mem_append.1 he with he | he
    · exact hbufs e he
    · exact hspb e he
  · have : memNat (m1.setMem (R .x8 + 16#64) (R .x18 + 1#64)) (R0 .x10).toNat = memNat M (R0 .x10).toNat := by
      unfold memNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, kh _ le_rfl (by omega)]
    rw [this, hcm, ← hcap, hcm]

set_option rv_sym.heap true in
theorem copy66 (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {j : Nat}
    {c : ColumnClaim} {pl : Model.PlacementRust} {R : Reg → Word} {M : MachineState}
    (hI : I66 env top R0 m0 cs claims l live own τ j c pl R M)
    (h17 : ∀ R M, I17 env top R0 m0 cs claims l live own τ (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩)
    (hx : ∀ R M, Iexit env top R0 m0 cs claims l live own τ R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hM := F.hM
  have hI' := hI
  obtain ⟨hcj, -, -, hst, h22, h18, g, lv, bufs, spb, hA, hperm, hSC, -, -, -, -, hroom, -⟩ := hI
  obtain ⟨h2, h8, -, h19, -, -, hsv, -, -, hS, hcd⟩ := id hst
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have ht := F.room
  have hal := F.al
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hW
  obtain ⟨s0, s8, s16, se8, se16⟩ := F.selfWin
  have sal := F.self.1
  have e160 : (top + 0xffffffffffffff60#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have e80 : (80#64 : Word).toNat = 80 := rfl
  obtain ⟨cap, ptr, buf, ebs, hcw, hcm, hpw, hlw, hle, hlt, hov, hbuf, hbs⟩ := sc_hdr hSC
  rw [hcm] at hroom
  obtain ⟨b, rfl, hb1, hb2⟩ : ∃ b, buf = [b] ∧ b.addr = ptr.toNat ∧ b.size = alignSize (80 * cap) := by
    rcases hbuf with ⟨h, -⟩ | ⟨-, b, h1, h2, h3⟩
    · omega
    · exact ⟨b, h1, h2, h3⟩
  have hbm : b ∈ lv := hperm.mem_iff.2 (List.mem_append_right _ (List.mem_append_left _ (by rw [hbs]; simp)))
  obtain ⟨bb1, bb2, bb3⟩ := allocAt_block hA hbm
  have hasz := le_alignSize (80 * cap)
  have hdn : (M.getMem (R .x8 + 8#64) + (R .x18 <<< 6 + R .x18 <<< 4)).toNat =
      ptr.toNat + 80 * lenC l claims cs.length j := by
    rw [h8, hpw, h18, shl80, toNat_add_ofNat (by omega)]
  have hj : j < claims.length := (List.getElem?_eq_some_iff.1 hcj).1
  obtain ⟨hend, hb, -⟩ := F.arr
  have hlast : R .x22 = R .x19 ↔ j + 1 = claims.length := by
    rw [h22, h19, hend]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
      omega
    · intro h; rw [h]
  rv_introT h2
  rv_symTH hp stop [34, 172] with [hL] using [hM]
  · rw [h8]; exact s8
  · exact readOk_of (sp := top + 0xffffffffffffff60#64) (a := top + 0xffffffffffffff60#64) (n := (80#64 : Word).toNat)
      (by rw [e160]; omega) (by decide) (hW.stack (by rw [e160]; omega) (by rw [e160, e80]; omega)) (.inr le_rfl)
  · refine .inr (.inr ?_)
    rw [hdn, e80]; omega
  · rw [hdn, e160, e80]; omega
  · rw [h8]; exact s16
  · exact WindowsH.noCodeAt_of_code hW (by rw [hret1_18, hcd]) (by rw [h8]; exact s16) (by decide)
  · obtain ⟨-, hnf', hst', hs'⟩ := F.pushed (R1 := Tactic.rf (r1 .x0) (r1 .x1) (top + 0xffffffffffffff60#64)
      (r1 .x3) (r1 .x4) (r1 .x5) (r1 .x6) (r1 .x7) (R .x8) (R .x9) (r1 .x10) (r1 .x11) (r1 .x12) (r1 .x13) (r1 .x14)
      (r1 .x15) (r1 .x16) (r1 .x17) (R .x18 + 1#64) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25)
      (R .x26) (R .x27) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31))
      hI' rfl rfl rfl rfl rfl rfl rfl hsv hret1_14 hret1_15 hret1_16 hret1_18
    exact h17 _ _ ⟨by have := mt hlast.2 hc; omega, hnf', hst', hs', h22⟩
  · obtain ⟨-, hnf', hst', hs'⟩ := F.pushed (R1 := Tactic.rf (r1 .x0) (r1 .x1) (top + 0xffffffffffffff60#64)
      (r1 .x3) (r1 .x4) (r1 .x5) (r1 .x6) (r1 .x7) (R .x8) (R .x9) (r1 .x10) (r1 .x11) (r1 .x12) (r1 .x13) (r1 .x14)
      (r1 .x15) (r1 .x16) (r1 .x17) (R .x18 + 1#64) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25)
      (R .x26) (R .x27) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31))
      hI' rfl rfl rfl rfl rfl rfl rfl hsv hret1_14 hret1_15 hret1_16 hret1_18
    have hn := hlast.1 hc
    rw [hn] at hnf' hs'
    exact hx _ _ ⟨hnf', hst'.sx, hs'⟩

end Rv64mc.ProofF.Multilinear.ExtendClaims
