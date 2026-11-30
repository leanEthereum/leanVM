/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidO4

  Level `0`'s copy loop and what follows it in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional
  proof (template steps 472 to 494), the twins of `VerifyWhirB.cl_loopB` and `ex_okB`: from `LLF` to `A5F` through
  `LEF`. The copy loop pushes the row's words from the last, each with high word `0` (`lw_succ`), read from the row
  at the query's start, which lies below its `NEXT`. The header moved to `sp + 0x228`, of the row's `n` words, is a
  vector of `Model.lanesOfRust 0 ws` (`lanes_lw`), its buffer the one the copy filled; the weight and the
  correction's first limb are reloaded, the claim's first limb copied to `x25`.

  ## Main results

  * `cl_loopF`, `ex_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.MidO3

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.VerifyWhirB (LEB A5B RB rb_it glen_it LOf FOf)
open Rv64mc.Proof.Whir.VerifyWhirT (QW IT QD)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word of the spilled memory, read through the stores. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.reduceAdd, Transcript.getMem_setMem_off,
    MachineState.getMem_setMem_eq])

set_option rv_sym.heap true in
/-- **The copy loop with values** (steps 472 to 477): `cl_loopB`, word `k - 1` of the row pushed onto the buffer as
    an `E` with high word `0`, then back to the head or past the loop. -/
theorem cl_loopF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word}
    {N0 lv j nw : Nat} {wp : Word} {X0 : MachineState} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hfin : ∀ R X, LEF env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      R .x23 = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 956, ret, top⟩ :: rest, R, X⟩) :
    ∀ k R X, LLF env ret top regs m fp N0 lv j nw wp X0 G cfg basis k R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 944, ret, top⟩ :: rest, R, X⟩ := by
  refine Total.loop (I := rvIsa) (LLF env ret top regs m fp N0 lv j nw wp X0 G cfg basis) fun k R M hLB ih => ?_
  obtain ⟨⟨hL, hRB, hg, hVF, hRW, hGL⟩, ws, hLZ, sb0, h1121, hwsX0, hwl, hbuf⟩ := hLB
  have hL0 := PLift.up hL
  obtain ⟨h2, h9, h18, h27, h26, h22, h12, h23, h10, h25, h15, h14, hk1, hkn, hrw, hra, hjw, hjg, hD, hI, h63, hV,
    hcap, hlen, hfr⟩ := hL
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have hrl := hrw.lt
  have hr0 : 0x10000000 ≤ (X0.getMem (wp + BitVec.ofNat 64 (16 * j))).toNat := by
    have := hW.nextAddr_ge; unfold InWin at hrw; omega
  have hn0' : (R .x23).toNat ≠ 0 := by omega
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := id hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
    ← Runtime.VecHdrT.vecPtr_eq, hcap] at hb
  obtain ⟨hp0, hbl, hpa⟩ := hb.resolve_left hn0'
  unfold Env.Live at hbl
  have hpw : InWin env (vecPtr M (top + 18446744073709551400#64)) (16 * (R .x23).toNat) :=
    .inl ⟨hp0, by omega⟩
  have hfr' : (env.next X0).toNat ≤ (vecPtr M (top + 18446744073709551400#64)).toNat := by
    rcases hfr with h | h
    · rw [hcap] at h; exact absurd (by rw [h]; rfl) hn0'
    · exact h
  have es : (R .x15).toNat = (X0.getMem (wp + BitVec.ofNat 64 (16 * j))).toNat + 8 * (k - 1) := by omega
  have ed : (R .x14 + 18446744073709551608#64).toNat =
      (vecPtr M (top + 18446744073709551400#64)).toNat + 16 * ((R .x23).toNat - k) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have Ls := (hrw.sub (x := R .x15) (w := 8) (by omega) (by omega)).inWindow hW
  have Ld := (hpw.sub (x := R .x14 + 18446744073709551608#64) (w := 8) (by omega) (by omega)).inWindow hW
  have Ld8 := (hpw.sub (x := R .x14) (w := 8) (by omega) (by omega)).inWindow hW
  -- the word read: the row's word `k - 1`, kept below the query's start's `NEXT`
  have hrlv : (X0.getMem (wp + BitVec.ofNat 64 (16 * j))).toNat + 8 * (R .x23).toNat ≤ (env.next X0).toNat := by
    obtain ⟨-, -, -, -, -, -, ⟨-, w2⟩, -⟩ := id hD
    have := (w2 j hjw).resolve_left (by rw [← h23]; exact hn0')
    rw [← h23] at this
    exact this.1
  have hv : M.getMem (R .x15) = ws[k - 1]'(by omega) := by
    rw [hI.2.2.2.1 _ (by omega)]
    exact Runtime.WBufW.get hwsX0 (by omega) es
  have hlw := length_lw (ws := ws) (t := (R .x23).toNat - k) (by omega)
  have hC : EListAt (((M.setMem (R .x14 + 18446744073709551608#64) (M.getMem (R .x15))).setMem (R .x14) 0#64))
      (vecPtr M (top + 18446744073709551400#64)) (lw ws ((R .x23).toNat - k + 1)) := by
    rw [lw_succ (by omega), hv]
    simp only [show ws.length - 1 - ((R .x23).toNat - k) = k - 1 by omega]
    exact Runtime.EBufW.push hbuf (ws[k - 1], 0#64) (by rw [ed, hlw]) (by rw [hlw]; omega) (by rw [hlw]; omega)
  have hfw : ∀ a : Word, top.toNat ≤ a.toNat + 704 →
      ((M.setMem (R .x14 + 18446744073709551608#64) (M.getMem (R .x15))).setMem (R .x14) 0#64).getMem a =
        M.getMem a := fun a ha => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have hLZ' : LZ env top regs lv j nw wp X0 G cfg basis ws R
      ((M.setMem (R .x14 + 18446744073709551608#64) (M.getMem (R .x15))).setMem (R .x14) 0#64) :=
    lz_keep hLZ (fun a ha => hfw a (by omega))
      (fun c hc => hfw (top + c) (by have := sp_le_spill (top := top) (by omega) hc; omega)) rfl rfl rfl
  have sb0' := (hfw (top + 18446744073709551088#64) (by tn)).trans sb0
  have hX1 : True → _ := fun _ => And.intro hC (And.intro hfw (And.intro hLZ' sb0'))
  clear hC hv hfw hLZ' sb0' hLZ sb0
  have hR := And.intro h2 (And.intro h25 h12)
  rv_introT hR
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro h63 (And.intro hV (And.intro hcap (And.intro hlen (And.intro hfr (And.intro hRB
    (And.intro hg (And.intro hVF (And.intro hRW (And.intro hGL (And.intro h1121 (And.intro hwsX0 (And.intro hwl
    hbuf))))))))))))))))))))
  clear hD hI h26 h22 h9 h18 h27 h63 hV hcap hlen hfr hRB hg hVF hRW hGL h1121 hwsX0 hwl hbuf
  rv_symT hp stop [944, 956] with [hlim]
  all_goals
    obtain ⟨hD, hI, h26, h22, h9, h18, h27, h63, hV, hcap, hlen, hfr, hRB, hg, hVF, hRW, hGL, h1121, hwsX0, hwl,
      hbuf⟩ := hX.down
    obtain ⟨hC, hfw, hLZ', sb0'⟩ := hX1 trivial
    gen_mem
    obtain ⟨LM', ep⟩ := VerifyWhirT.cl_step hL0.down hO0 hlim hXe.symm
    rw [hXe] at hC hfw hLZ' sb0'
    rw [← ep] at hC
    have hnx : env.next X = env.next M := by
      rw [← hXe, Tactic.next_setMem (Tactic.ne_of_toNat (by omega)),
        Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]
    have R' := rb_it hRB hD hI LM'.2.2.2.1 (by rw [hnx]) (by rw [hnx])
    have gr : Ground X (regs .x10) false := by
      unfold Ground at hg ⊢
      rw [hfw _ (by omega)]
      exact hg
  · have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (by
      rw [show R .x15 = X0.getMem (wp + BitVec.ofNat 64 (16 * j)) from BitVec.eq_of_toNat_eq (by omega)])
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, h9, h18, h27, h26, h22, rfl, h23, h10, rfl, ?_, ?_, ?_, ?_, hrw, hra,
      LM'⟩, R', gr, hVF, hRW, glen_it hGL hI LM'.2.2.2.1⟩, ws, hLZ', sb0', h1121, hwsX0, hwl, ?_⟩
    all_goals try simp only [Tactic.rf]
    · exact VerifyWhirT.x15_step h15 (by omega) hk2
    · rw [ep]; exact VerifyWhirT.x14_step h14 (by omega) hk1
    · omega
    · omega
    · rw [show (R .x23).toNat - (k - 1) = (R .x23).toNat - k + 1 by omega]; exact hC
  · refine hfin _ _ ⟨⟨⟨rfl, h9, h18, h27, h26, h22, rfl, h10, LM'⟩, R', gr, hVF, hRW,
      glen_it hGL hI LM'.2.2.2.1⟩, ws, hLZ', sb0', h1121, hwl, ?_⟩ h23
    have hk : k = 1 := by
      have := congrArg BitVec.toNat ((BitVec.add_left_inj _).mp hc)
      omega
    rw [hk, ← hwl] at hC
    rwa [show ws.length - 1 + 1 = ws.length by omega] at hC

set_option rv_sym.heap true in
/-- **Past the copy loop with values** (steps 478 to 494) at level `0`: `ex_okB`, the lanes
    `Model.lanesOfRust 0 ws` at `sp + 0x228`. -/
theorem ex_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word}
    {N0 lv j nw : Nat} {wp : Word} {X0 : MachineState} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {basis : List E → Option E} (hlv0 : lv = 0)
    (hok : ∀ R X, A5F env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 990, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, LEF env ret top regs m fp N0 lv j nw wp X0 G cfg basis R X →
      R .x23 = X0.getMem (wp + BitVec.ofNat 64 (16 * j) + 8#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 956, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h9, h18, h27, h26, h22, h12, h10, hjw, hjg, hD, hI, h63, hV, hcap, hlen, hfr⟩, hRB, hg, hVF,
    hRW, hGL⟩, ws, ⟨c, b, w, cr, q, hQZ, ⟨s1, s2, s3, s4⟩, se, h24, h21, h8⟩, sb0, h1121, hwl, hbuf⟩ h23
  have hB := hI.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hW0 := hRW.2 j hjw
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := hstk
  have h704 : 704 ≤ top.toNat := by omega
  have hR := And.intro h2 (And.intro h12 h10)
  rv_introT hR
  have hX := PLift.up (And.intro hD (And.intro hI (And.intro h26 (And.intro h22 (And.intro h9 (And.intro h18
    (And.intro h27 (And.intro hV (And.intro hcap (And.intro hfr (And.intro hRB (And.intro hg (And.intro hVF
    (And.intro hRW (And.intro hGL h23)))))))))))))))
  have hF := PLift.up (And.intro hQZ (And.intro s1 (And.intro s2 (And.intro s3 (And.intro s4 (And.intro se
    (And.intro h24 (And.intro h21 (And.intro h8 (And.intro sb0 (And.intro h1121 (And.intro hwl (And.intro hbuf
    h63)))))))))))))
  clear hD hI h26 h22 h9 h18 h27 hV hcap hfr hRB hg hVF hRW hGL h23 hQZ s1 s2 s3 s4 se h24 h21 h8 sb0 h1121 hwl
    hbuf h63
  rv_symT hp stop [990] with [hlim]
  obtain ⟨hD, hI, h26, h22, h9, h18, h27, hV, hcap, hfr, hRB, hg, hVF, hRW, hGL, h23⟩ := hX.down
  obtain ⟨hQZ, s1, s2, s3, s4, se, h24, h21, h8, sb0, h1121, hwl, hbuf, h63⟩ := hF.down
  gen_mem
  obtain ⟨I4, V4, F4⟩ := VerifyWhirT.hdr_copy hI hO0 hlim hW.top_le h16 hV hfr (l := R .x23) (by rw [hcap]) rfl rfl
    hXe.symm
  have hlay := env.layout
  have hnx : env.next X = env.next M := by
    rw [← hXe]
    repeat (rw [Env.next_setMem_stack]; rotate_left; tn)
  have R4 := rb_it hRB hD hI I4 (by rw [hnx]) (by rw [hnx])
  have hhi : ∀ a : Word, top.toNat ≤ a.toNat → X.getMem a = M.getMem a := fun a ha => by
    rw [← hXe]
    simp (disch := first | decide | assumption) only [VerifyWhirB.get_slot_hi]
  have gr : Ground X (regs .x10) false := by
    unfold Ground at hg ⊢
    rw [hhi _ htr]
    exact hg
  have hl : (vecLen X (top + 18446744073709551464#64)).toNat = 2 ^ FOf (LOf regs) lv := by
    obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551464#64 X
    simp only [BitVec.reduceAdd] at lX
    rw [lX, ← hXe]
    rd
    rw [h23, hW0, hlv0]
    rfl
  -- the lanes: the header copied, the buffer the copy filled
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551464#64 X
  simp only [BitVec.reduceAdd] at cM pM lM cX pX lX
  have ec : vecCap X (top + 18446744073709551464#64) = vecCap M (top + 18446744073709551400#64) := by
    rw [cX, cM, ← hXe]; rd
  have ep : vecPtr X (top + 18446744073709551464#64) = vecPtr M (top + 18446744073709551400#64) := by
    rw [pX, pM, ← hXe]; rd
  have el : vecLen X (top + 18446744073709551464#64) = R .x23 := by rw [lX, ← hXe]; rd
  have hn23 : (R .x23).toNat ≠ 0 := by
    rw [h23, hW0]; exact Nat.pos_iff_ne_zero.1 VerifyWhirB.leaf_pos
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := id hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
    ← Runtime.VecHdrT.vecPtr_eq, hcap] at hb
  obtain ⟨-, hbl, -⟩ := hb.resolve_left hn23
  unfold Env.Live at hbl
  have hlen0 : (Model.lanesOfRust lv ws).length = ws.length := by
    simp [Model.lanesOfRust, hlv0]
  have hlanes : RingWeight.EVecAt env X (top + 18446744073709551464#64) (Model.lanesOfRust lv ws) := by
    refine ⟨vecPtr M (top + 18446744073709551400#64), (R .x23).toNat, ⟨ep, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [ec, hcap]; simp
    · rw [el, List.length_map, hlen0, hwl]; simp
    · rw [List.length_map, hlen0, hwl]
    · omega
    · rw [hlv0, lanes_lw]
      refine hbuf.keep fun a ha => ?_
      unfold InRange at ha
      rw [length_lw (Nat.le_refl _), hwl] at ha
      simp only [Layouts.E.byteSize] at ha
      rw [← hXe]
      have e464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
      have e472 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by tn
      have e480 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := by tn
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · unfold Env.Live; rw [hnx, hlen0, hwl]; simp only [Layouts.E.byteSize]; omega
  obtain ⟨s, rate, rest', al, rs, sub, nb, nr, high, op, ov, qs, lam, words, nev, hq1, hq2, hq3, hq4, hq5, hHi,
    hq6⟩ := hQZ
  exact hok _ _ ⟨⟨⟨rfl, rfl, h9, h18, h27, h26, h22, rfl, hjw, hjg, hD, I4, V4, F4⟩, ⟨R4, gr, hVF, hRW,
    glen_it hGL hI I4⟩, hl⟩, ws, c, b, w, cr, q, ⟨s, rate, rest', al, rs, sub, nb, nr, high, op, ov, qs, lam,
    words, nev, hq1, hq2, hq3, hq4, hq5, hi_trans hHi hhi, hq6⟩,
    ⟨by rw [← hXe]; rd; exact s1, by rw [← hXe]; rd; exact s2,
    by rw [← hXe]; rd; exact s3, by rw [← hXe]; rd; exact s4⟩, h24, h24, h1121.trans h21, s3, s4, se,
    by rw [← hXe]; rd; exact sb0.trans h8, hlanes⟩

end Rv64mc.Proof.Whir.VerifyWhirW
