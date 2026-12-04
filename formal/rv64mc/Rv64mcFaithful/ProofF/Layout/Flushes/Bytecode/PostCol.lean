/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.PostCol

  **The `col(0, 0)` dropped** (labels 289 to 315): each term's monomial freed where its capacity is not zero (the
  loop at labels 289 to 302, the cursor `s4` the term's address plus 8, `s5` the end, the terms' buffer's pointer in
  `s3`), then the terms' buffer, read at `sp + 56`, where its capacity is not zero.

  ## Main results

  * `colFree`, `colNext`, `colLoop`, `colBuf`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.Post

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (seqB usizeB formB formsB vecB hcap hptr hlen)
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}
  {Ms : MachineState} {Ls own2 : List Hole} {k9 k18 w19 : Word}

set_option rv_sym.heap true in
/-- **One term of the `col`** (pc 582 to pc 578): its monomial's buffer freed where its capacity is not zero. -/
theorem colFree (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hH : HP env top m0 Ms Ls own2 k9 k18 T later fin w19 c cnt r M)
    (hk : ∀ r' M', NP env top m0 Ms Ls own2 k9 k18 T later fin w19 c cnt r' M' → r' .x21 = r .x21 →
      AtD p i Q ret top rest 578 r' M') :
    AtD p i Q ret top rest 582 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hfr, hF, hS, hcode⟩, ⟨h20, h21, hc8, hT, hTa, hTs, h19⟩, hcnt, hHS⟩ := hH
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hTb := hat.1.2.2.1.block T (hin T (by simp [hT])).1
  have hbot := hat.1.1
  have htp := hat.1.2.1
  have hae := F.hae
  rw [hae] at hbot htp
  simp only [AllocEnv.image, Hole.stop] at hbot htp hTb hTs
  obtain ⟨-, -, -, hTlo, hThi⟩ := hTb
  rw [hbot] at hTlo
  rw [htp] at hThi
  have hL := F.hL
  have hw := F.win
  have hlim := hw.stackLimit_ge
  have hstk := F.stkD
  have hp := F.hp
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hWs : WindowsH env top M := hw.after hcode
  have he0 : True → r .x20 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 c := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h20, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have he8 : True → r .x20 = BitVec.ofNat 64 (c + 8) := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [h20, BitVec.toNat_ofNat]; omega
  have hkp' : True → M.getMem (BitVec.ofNat 64 c) = Ms.getMem (BitVec.ofNat 64 c) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hkp8 : True → M.getMem (BitVec.ofNat 64 (c + 8)) = Ms.getMem (BitVec.ofNat 64 (c + 8)) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hR := And.intro h2 (And.intro h8 h24)
  unfold spOf at hR
  unfold AtD
  rv_introT hR
  rv_symTH hp stop [578] with [hL] using [free_contract F.hae F.hdea h lv
    ⟨(Ms.getMem (BitVec.ofNat 64 (c + 8))).toNat, alignSize (8 * (Ms.getMem (BitVec.ofNat 64 c)).toNat)⟩]
  · rw [he0 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  · -- no buffer: nothing freed
    have hz : Ms.getMem (BitVec.ofNat 64 c) = 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB Ms c = [] := by simp [usizeB, oldBlocks, hcap, memNat, hz]
    rw [Memory.seqB_pos hcnt, hu, List.nil_append] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩, ⟨h20, h21, hc8, hT, hTa, hTs, h19⟩, hcnt, hHS⟩ rfl
  · rw [he8 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  all_goals
    have hz : Ms.getMem (BitVec.ofNat 64 c) ≠ 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB Ms c = [⟨(Ms.getMem (BitVec.ofNat 64 (c + 8))).toNat,
        alignSize (8 * (Ms.getMem (BitVec.ofNat 64 c)).toNat)⟩] := by
      have : (Ms.getMem (BitVec.ofNat 64 c)).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
      simp only [usizeB, oldBlocks, hcap, hptr, memNat, this, ite_false]
    rw [Memory.seqB_pos hcnt, hu, List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hsh : (Ms.getMem (BitVec.ofNat 64 c) <<< 3).toNat = 8 * (Ms.getMem (BitVec.ofNat 64 c)).toNat := by
      have hbk := hat.1.2.2.1.block _ hbl
      have hbt := hat.1.2.1
      rw [F.hae] at hbt
      simp only [AllocEnv.image, Hole.stop] at hbk hbt
      have hsz := le_alignSize (8 * (Ms.getMem (BitVec.ofNat 64 c)).toNat)
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have h11 : (M.getMem (r .x20)).toNat = (Ms.getMem (BitVec.ofNat 64 (c + 8))).toNat := by
      rw [he8 trivial, hkp8 trivial]
    have h13 : alignSize (M.getMem (r .x20 + 0xfffffffffffffff8#64) <<< 3).toNat =
        alignSize (8 * (Ms.getMem (BitVec.ofNat 64 c)).toNat) := by
      rw [he0 trivial, hkp' trivial, hsh]
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · obtain ⟨hSt, hHS', -⟩ := site_step F hfr hF hcode hat hn hin hd hlo hkp (hf := hret1_14) (hpost := hret1_16)
      (hS1 := hret1_15) (hc1 := hret1_17) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2, spOf])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl h9 h18, ⟨h20, h21, hc8, hT, hTa, hTs, h19⟩, hcnt, hHS'⟩ rfl

set_option rv_sym.heap true in
/-- **The `col`'s terms' cursor** (pc 578): to the next term (pc 582) or out (pc 606). -/
theorem colNext (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hN : NP env top m0 Ms Ls own2 k9 k18 T later fin w19 c cnt r M)
    (hb : ∀ r' M', HP env top m0 Ms Ls own2 k9 k18 T later fin w19 (c + 40) (cnt - 1) r' M' →
      AtD p i Q ret top rest 582 r' M')
    (hx : ∀ r' M', XP env top m0 Ms Ls own2 k9 k18 later fin w19 r' M' → AtD p i Q ret top rest 606 r' M') :
    AtD p i Q ret top rest 578 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hN
  have hp := F.hp
  have hR := And.intro h2 (And.intro h8 h24)
  have hC' : True → CurP T later w19 c cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  have he : True → (r .x20 + 40#64).toNat = c + 40 + 8 := fun _ => by
    obtain ⟨h20, h21, -⟩ := hC
    have := (r .x21).isLt
    rw [BitVec.toNat_add, h20, BitVec.toNat_ofNat]; omega
  clear hC hcnt
  unfold AtD
  rv_introT hR
  rv_symTH hp stop [582, 606]
  · -- the last term: out
    obtain ⟨h20, h21, hc8, hT, hTa, hTs, h19⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := congrArg BitVec.toNat hc
    rw [he trivial, h21] at e
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact hx _ _ ⟨⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩, hHS⟩, h19⟩
  · -- the next term
    obtain ⟨h20, h21, hc8, hT, hTa, hTs, h19⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [e, h21, h1]))
    clear hc
    exact hb _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩,
      ⟨e, by show (r .x21).toNat = _; rw [h21]; omega, by omega, hT, by omega, by omega, h19⟩, by omega, hHS⟩

/-- **The `col`'s terms' loop**: from pc 582 with `cnt` terms left, every monomial freed, out at pc 606. -/
theorem colLoop (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {T : Hole} {later fin : List Hole} :
    ∀ (cnt c : Nat) (r : Reg → Word) (M : MachineState), HP env top m0 Ms Ls own2 k9 k18 T later fin w19 c cnt r M →
      (∀ r' M', XP env top m0 Ms Ls own2 k9 k18 later fin w19 r' M' → AtD p i Q ret top rest 606 r' M') →
      AtD p i Q ret top rest 582 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.1 (by omega)
  | cnt + 1, c, r, M, hH, hx =>
    colFree F hH fun r₁ M₁ hN _ => colNext F hN (fun r₂ M₂ hH₂ => colLoop F cnt (c + 40) r₂ M₂ hH₂ hx) hx

set_option rv_sym.heap true in
/-- **The `col`'s terms' buffer** (pc 606 to pc 632): read at `sp + 56`, freed where its capacity is not zero. -/
theorem colBuf (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {L2 fin : List Hole} {r : Reg → Word} {M : MachineState}
    (hX : XP env top m0 Ms Ls own2 k9 k18
      (oldBlocks (hcap Ms (colOf top).toNat) (hptr Ms (colOf top).toNat) 40 ++ L2) fin
      (Ms.getMem (top + 18446744073709551472#64)) r M)
    (hk : ∀ r' M', X env top m0 Ms Ls own2 k9 k18 L2 fin r' M' → AtD p i Q ret top rest 632 r' M') :
    AtD p i Q ret top rest 606 r M := by
  obtain ⟨⟨⟨h2, h8, h24, h9, h18, hge, hF, hS', hcode⟩, hHS⟩, h19⟩ := hX
  obtain ⟨h, lv', hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hstk := F.stkD
  have hw := F.win
  have hlim := hw.stackLimit_ge
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have eS : (spOf top).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have g0 : M.getMem (colOf top) = Ms.getMem (colOf top) := by
    have e1 : (colOf top).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
    exact hge _ (BitVec.le_def.2 (by rw [e1, eS]; omega))
  obtain ⟨ec, ep, -⟩ := hdrW Ms (colOf top)
  rw [show colOf top + 8#64 = top + 18446744073709551472#64 by rw [BitVec.add_assoc]; rfl] at ep
  have hWs : WindowsH env top M := hw.after hcode
  have hR := And.intro h2 (And.intro h8 (And.intro h24 h19))
  unfold spOf at hR
  unfold AtD
  rv_introT hR
  rv_symTH hp stop [632] with [hL] using [free_contract F.hae F.hdea h lv'
    ⟨hptr Ms (colOf top).toNat, alignSize (40 * hcap Ms (colOf top).toNat)⟩]
  · have h0 : hcap Ms (colOf top).toNat = 0 := by rw [ec, hc]; rfl
    have e : oldBlocks (hcap Ms (colOf top).toNat) (hptr Ms (colOf top).toNat) 40 ++ L2 = L2 := by rw [h0]; rfl
    exact hk _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hge, hF, hS', hcode⟩, Memory.hs_rem e hHS⟩
  all_goals
    have hc0 : hcap Ms (colOf top).toNat ≠ 0 := by rw [ec]; exact fun h => hc (BitVec.eq_of_toNat_eq h)
    have eO : oldBlocks (hcap Ms (colOf top).toNat) (hptr Ms (colOf top).toNat) 40 =
        [⟨hptr Ms (colOf top).toNat, alignSize (40 * hcap Ms (colOf top).toNat)⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    obtain ⟨hTa, hTe, -, -⟩ := hs_block hae hHS (by rw [eO]; exact List.mem_cons_self ..)
    simp only at hTa hTe
    rw [eO, List.singleton_append] at hn hin hd
    have hsz := le_alignSize (40 * hcap Ms (colOf top).toNat)
    have h11 : (Ms.getMem (top + 18446744073709551472#64)).toNat = hptr Ms (colOf top).toNat := ep.symm
    have h13 : alignSize (Ms.getMem (colOf top) <<< 5 + Ms.getMem (colOf top) <<< 3).toNat =
        alignSize (40 * hcap Ms (colOf top).toNat) := by
      rw [Memory.sh53 (by rw [← ec]; omega), ← ec]
  · exact freePre_intro hat (hin _ (List.mem_cons_self ..)).1 rfl h11 rfl h13
  · obtain ⟨hSt, hHS', -⟩ := site_step F hge hF hcode hat hn hin hd hlo hkp (hf := hret1_14) (hpost := hret1_16)
      (hS1 := hret1_15) (hc1 := hret1_17) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2, spOf])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl h9 h18, hHS'⟩

end Rv64mc.ProofF.Layout.Flushes.Bytecode

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.colLoop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.colLoop

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.colBuf' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.colBuf
