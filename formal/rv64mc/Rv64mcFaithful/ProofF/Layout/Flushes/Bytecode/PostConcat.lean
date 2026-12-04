/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.PostConcat

  **The concatenation's `Form`s dropped** (labels 316 to 361): the outer loop over its `n + 1` `Form`s (index `s4`,
  the `Form`'s address `s5`, labels 319 to 361), each `Form`'s terms' monomials freed where their capacity is not
  zero (the inner loop at labels 334 to 347, the cursor `s6`, the end `s7`, the terms' buffer's pointer `s3`), then
  its terms' buffer where its capacity is not zero; out at label 362 with only the concatenation's buffer left.

  ## Main definitions

  * `wOf`, `CurI`, `HI`, `NI`, `XI`, `OH`

  ## Main results

  * `innFree`, `innNext`, `innLoop` (generated from `PostCol`'s loop), `formBufC`, `outHead`, `outNext`, `outBody`,
    `outLoop`, `concatStart`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.PostCol

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (seqB usizeB formB formsB vecB hcap hptr hlen formOk)
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

/-- The address of the concatenation's `Form` `j`, as the code computes it from `cp`. -/
abbrev wOf (cp : Word) (j : Nat) : Word := cp + (BitVec.ofNat 64 j <<< 4 + BitVec.ofNat 64 j <<< 3)

/-- **A concatenated `Form`'s terms' cursor** (labels 334 to 347): `cnt` terms left from `c` inside the terms' buffer
`T` (freed later), the cursor in `s6`, the end in `s7`, the buffer's pointer `w19` in `s3`, the outer index `j` in
`s4`, the `Form`'s address `w21` in `s5`. -/
def CurI (T : Hole) (later : List Hole) (w19 : Word) (j : Nat) (w21 : Word) (c cnt : Nat) (r : Reg → Word) : Prop :=
  (r .x22).toNat = c + 8 ∧ (r .x23).toNat = c + 8 + 40 * cnt ∧ c % 8 = 0 ∧ T ∈ later ∧ T.addr ≤ c ∧
    c + 40 * cnt ≤ T.stop ∧ r .x19 = w19 ∧ r .x20 = BitVec.ofNat 64 j ∧ r .x21 = w21

/-- The inner loop at label 336: the term at `c` and `cnt - 1` after it left. -/
def HI (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls own : List Hole) (k9 k18 : Word) (T : Hole)
    (later fin : List Hole) (w19 : Word) (j : Nat) (w21 : Word) (c cnt : Nat) (r : Reg → Word) (M : MachineState) :
    Prop :=
  St env top m0 Ms Ls own k9 k18 r M ∧ CurI T later w19 j w21 c cnt r ∧ 0 < cnt ∧
    HS env Ls own Ms M (seqB (usizeB Ms) c 40 cnt ++ later) fin

/-- The term at `c` freed, label 334. -/
def NI (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls own : List Hole) (k9 k18 : Word) (T : Hole)
    (later fin : List Hole) (w19 : Word) (j : Nat) (w21 : Word) (c cnt : Nat) (r : Reg → Word) (M : MachineState) :
    Prop :=
  St env top m0 Ms Ls own k9 k18 r M ∧ CurI T later w19 j w21 c cnt r ∧ 0 < cnt ∧
    HS env Ls own Ms M (seqB (usizeB Ms) (c + 40) 40 (cnt - 1) ++ later) fin

/-- Every term of the `Form` freed, label 348. -/
def XI (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls own : List Hole) (k9 k18 : Word)
    (later fin : List Hole) (w19 : Word) (j : Nat) (w21 : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  X env top m0 Ms Ls own k9 k18 later fin r M ∧ r .x19 = w19 ∧ r .x20 = BitVec.ofNat 64 j ∧ r .x21 = w21

/-- **The outer loop at label 321**: the `Form` `j` of `N` and those after it left, then the buffer at `cp`. -/
def OH (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls own : List Hole) (cp : Word) (N : Nat)
    (fin : List Hole) (j : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top m0 Ms Ls own cp (BitVec.ofNat 64 N) r M ∧ r .x20 = BitVec.ofNat 64 j ∧ j < N ∧
    HS env Ls own Ms M (seqB (formB Ms) (cp.toNat + 24 * j) 24 (N - j) ++ [⟨cp.toNat, alignSize (24 * N)⟩]) fin

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}
  {Ms : MachineState} {Ls own2 : List Hole} {k9 k18 w19 : Word}

set_option rv_sym.heap true in
/-- **One term of a concatenated `Form`** (pc 672 to pc 668): its monomial's buffer freed where its capacity is not
    zero. -/
theorem innFree (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {j : Nat} {w21 : Word} {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hH : HI env top m0 Ms Ls own2 k9 k18 T later fin w19 j w21 c cnt r M)
    (hk : ∀ r' M', NI env top m0 Ms Ls own2 k9 k18 T later fin w19 j w21 c cnt r' M' → r' .x23 = r .x23 →
      AtD p i Q ret top rest 668 r' M') :
    AtD p i Q ret top rest 672 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hfr, hF, hS, hcode⟩, ⟨h22, h23, hc8, hT, hTa, hTs, h19, h20, h21⟩, hcnt, hHS⟩ := hH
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
  have he0 : True → r .x22 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 c := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h22, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have he8 : True → r .x22 = BitVec.ofNat 64 (c + 8) := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [h22, BitVec.toNat_ofNat]; omega
  have hkp' : True → M.getMem (BitVec.ofNat 64 c) = Ms.getMem (BitVec.ofNat 64 c) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hkp8 : True → M.getMem (BitVec.ofNat 64 (c + 8)) = Ms.getMem (BitVec.ofNat 64 (c + 8)) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hR := And.intro h2 (And.intro h8 h24)
  unfold spOf at hR
  unfold AtD
  rv_introT hR
  rv_symTH hp stop [668] with [hL] using [free_contract F.hae F.hdea h lv
    ⟨(Ms.getMem (BitVec.ofNat 64 (c + 8))).toNat, alignSize (8 * (Ms.getMem (BitVec.ofNat 64 c)).toNat)⟩]
  · rw [he0 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  · -- no buffer: nothing freed
    have hz : Ms.getMem (BitVec.ofNat 64 c) = 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : usizeB Ms c = [] := by simp [usizeB, oldBlocks, hcap, memNat, hz]
    rw [Memory.seqB_pos hcnt, hu, List.nil_append] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩, ⟨h22, h23, hc8, hT, hTa, hTs, h19, h20, h21⟩, hcnt,
        hHS⟩ rfl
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
    have h11 : (M.getMem (r .x22)).toNat = (Ms.getMem (BitVec.ofNat 64 (c + 8))).toNat := by
      rw [he8 trivial, hkp8 trivial]
    have h13 : alignSize (M.getMem (r .x22 + 0xfffffffffffffff8#64) <<< 3).toNat =
        alignSize (8 * (Ms.getMem (BitVec.ofNat 64 c)).toNat) := by
      rw [he0 trivial, hkp' trivial, hsh]
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · obtain ⟨hSt, hHS', -⟩ := site_step F hfr hF hcode hat hn hin hd hlo hkp (hf := hret1_14) (hpost := hret1_16)
      (hS1 := hret1_15) (hc1 := hret1_17) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2, spOf])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl h9 h18, ⟨h22, h23, hc8, hT, hTa, hTs, h19, h20, h21⟩, hcnt, hHS'⟩ rfl

set_option rv_sym.heap true in
/-- **A concatenated `Form`'s terms' cursor** (pc 668): to the next term (pc 672) or out (pc 696). -/
theorem innNext (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {j : Nat} {w21 : Word} {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hN : NI env top m0 Ms Ls own2 k9 k18 T later fin w19 j w21 c cnt r M)
    (hb : ∀ r' M', HI env top m0 Ms Ls own2 k9 k18 T later fin w19 j w21 (c + 40) (cnt - 1) r' M' →
      AtD p i Q ret top rest 672 r' M')
    (hx : ∀ r' M', XI env top m0 Ms Ls own2 k9 k18 later fin w19 j w21 r' M' → AtD p i Q ret top rest 696 r' M') :
    AtD p i Q ret top rest 668 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hN
  have hp := F.hp
  have hR := And.intro h2 (And.intro h8 h24)
  have hC' : True → CurI T later w19 j w21 c cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  have he : True → (r .x22 + 40#64).toNat = c + 40 + 8 := fun _ => by
    obtain ⟨h22, h23, -⟩ := hC
    have := (r .x23).isLt
    rw [BitVec.toNat_add, h22, BitVec.toNat_ofNat]; omega
  clear hC hcnt
  unfold AtD
  rv_introT hR
  rv_symTH hp stop [672, 696]
  · -- the last term: out
    obtain ⟨h22, h23, hc8, hT, hTa, hTs, h19, h20, h21⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := congrArg BitVec.toNat hc
    rw [he trivial, h23] at e
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact hx _ _ ⟨⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩, hHS⟩, h19, h20, h21⟩
  · -- the next term
    obtain ⟨h22, h23, hc8, hT, hTa, hTs, h19, h20, h21⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [e, h23, h1]))
    clear hc
    exact hb _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩,
      ⟨e, by show (r .x23).toNat = _; rw [h23]; omega, by omega, hT, by omega, by omega, h19, h20, h21⟩, by omega, hHS⟩

/-- **A concatenated `Form`'s terms' loop**: from pc 672 with `cnt` terms left, every monomial freed, out at pc 696. -/
theorem innLoop (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {j : Nat} {w21 : Word} {T : Hole} {later fin : List Hole} :
    ∀ (cnt c : Nat) (r : Reg → Word) (M : MachineState),
        HI env top m0 Ms Ls own2 k9 k18 T later fin w19 j w21 c cnt r M →
      (∀ r' M', XI env top m0 Ms Ls own2 k9 k18 later fin w19 j w21 r' M' → AtD p i Q ret top rest 696 r' M') →
      AtD p i Q ret top rest 672 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.1 (by omega)
  | cnt + 1, c, r, M, hH, hx =>
    innFree F hH fun r₁ M₁ hN _ => innNext F hN (fun r₂ M₂ hH₂ => innLoop F cnt (c + 40) r₂ M₂ hH₂ hx) hx

set_option rv_sym.heap true in

theorem wOf_toNat {cp : Word} {N j : Nat} (hcp : cp.toNat + 24 * N ≤ 0x78000000) (hj : j < N) :
    (wOf cp j).toNat = cp.toNat + 24 * j := by
  rw [BitVec.toNat_add, sh43 (by omega)]; omega

set_option rv_sym.heap true in
/-- **A concatenated `Form`'s terms' buffer** (pc 696 to pc 638): read at its header `w21` (inside the
concatenation's buffer, not yet freed), freed where its capacity is not zero. -/
theorem formBufC (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {cp : Word} {N a j : Nat} {w21 : Word} {L2 fin : List Hole} {r : Reg → Word} {M : MachineState}
    (hwa : w21.toNat = a) (ha8 : a % 8 = 0) (hbuf : (⟨cp.toNat, alignSize (24 * N)⟩ : Hole) ∈ L2) (ha1 : cp.toNat ≤ a)
    (ha2 : a + 24 ≤ cp.toNat + alignSize (24 * N))
    (hX : XI env top m0 Ms Ls own2 k9 k18 (oldBlocks (hcap Ms a) (hptr Ms a) 40 ++ L2) fin (Ms.getMem (w21 + 8#64))
      j w21 r M)
    (hk : ∀ r' M', X env top m0 Ms Ls own2 k9 k18 L2 fin r' M' → r' .x20 = BitVec.ofNat 64 j →
      AtD p i Q ret top rest 638 r' M') :
    AtD p i Q ret top rest 696 r M := by
  obtain ⟨⟨⟨h2, h8, h24, h9, h18, hge, hF, hS', hcode⟩, hHS⟩, h19, h20, h21⟩ := hX
  obtain ⟨h, lv', hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hstk := F.stkD
  have hw := F.win
  have hlim := hw.stackLimit_ge
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  obtain ⟨ec, ep, -⟩ := hdrW Ms w21
  rw [hwa] at ec ep
  obtain ⟨hba, hbb, -, -⟩ := hs_block hae hHS (List.mem_append_right _ hbuf)
  simp only at hba hbb
  have g0 : M.getMem w21 = Ms.getMem w21 :=
    hs_read hHS (c := ⟨cp.toNat, alignSize (24 * N)⟩) (List.mem_append_right _ hbuf)
      (by simp only [Hole.Mem, Hole.stop]; omega)
  have hWs : WindowsH env top M := hw.after hcode
  have hR := And.intro h2 (And.intro h8 (And.intro h24 (And.intro h19 h21)))
  unfold spOf at hR
  unfold AtD
  rv_introT hR
  rv_symTH hp stop [638] with [hL] using [free_contract F.hae F.hdea h lv'
    ⟨hptr Ms a, alignSize (40 * hcap Ms a)⟩]
  · have h0 : hcap Ms a = 0 := by rw [ec, ← g0, hc]; rfl
    have e : oldBlocks (hcap Ms a) (hptr Ms a) 40 ++ L2 = L2 := by rw [h0]; rfl
    exact hk _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hge, hF, hS', hcode⟩, Memory.hs_rem e hHS⟩ h20
  all_goals
    have hc0 : hcap Ms a ≠ 0 := by rw [ec, ← g0]; exact fun h => hc (BitVec.eq_of_toNat_eq h)
    have eO : oldBlocks (hcap Ms a) (hptr Ms a) 40 = [⟨hptr Ms a, alignSize (40 * hcap Ms a)⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    obtain ⟨hTa, hTe, -, -⟩ := hs_block hae hHS (by rw [eO]; exact List.mem_cons_self ..)
    simp only at hTa hTe
    rw [eO, List.singleton_append] at hn hin hd
    have hsz := le_alignSize (40 * hcap Ms a)
    have h11 : (Ms.getMem (w21 + 8#64)).toNat = hptr Ms a := ep.symm
    have h13 : alignSize (M.getMem w21 <<< 5 + M.getMem w21 <<< 3).toNat = alignSize (40 * hcap Ms a) := by
      rw [g0, Memory.sh53 (by rw [← ec]; omega), ← ec]
  · exact freePre_intro hat (hin _ (List.mem_cons_self ..)).1 rfl h11 rfl h13
  · obtain ⟨hSt, hHS', -⟩ := site_step F hge hF hcode hat hn hin hd hlo hkp (hf := hret1_14) (hpost := hret1_16)
      (hS1 := hret1_15) (hc1 := hret1_17) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2, spOf])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl h9 h18, hHS'⟩ h20

set_option rv_sym.heap true in
/-- **The outer loop's next index** (pc 638): to the next `Form` (pc 642) or out (pc 724). -/
theorem outNext (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {cp : Word} {N j : Nat} {fin : List Hole} {r : Reg → Word} {M : MachineState}
    (hcp : cp.toNat + 24 * N ≤ 0x78000000) (hj : j < N)
    (hX : X env top m0 Ms Ls own2 cp (BitVec.ofNat 64 N)
      (seqB (formB Ms) (cp.toNat + 24 * (j + 1)) 24 (N - (j + 1)) ++ [⟨cp.toNat, alignSize (24 * N)⟩]) fin r M)
    (h20 : r .x20 = BitVec.ofNat 64 j)
    (hb : ∀ r' M', OH env top m0 Ms Ls own2 cp N fin (j + 1) r' M' → AtD p i Q ret top rest 642 r' M')
    (hx : ∀ r' M', X env top m0 Ms Ls own2 cp (BitVec.ofNat 64 N) [⟨cp.toNat, alignSize (24 * N)⟩] fin r' M' →
      AtD p i Q ret top rest 724 r' M') :
    AtD p i Q ret top rest 638 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hge, hF, hS', hcode⟩, hHS⟩ := hX
  have hp := F.hp
  have hR := And.intro h2 (And.intro h8 (And.intro h24 (And.intro h18 h20)))
  unfold AtD
  rv_introT hR
  rv_symTH hp stop [642, 724]
  · -- out
    have hN := hcp
    have e : j + 1 = N := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      omega
    rw [show N - (j + 1) = 0 by omega] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact hx _ _ ⟨⟨rfl, rfl, rfl, h9, rfl, hge, hF, hS', hcode⟩, hHS⟩
  · -- the next `Form`
    have hj1 : j + 1 < N := by
      refine Nat.lt_of_le_of_ne hj fun e => hc ?_
      rw [← e, BitVec.ofNat_add]
    exact hb _ _ ⟨⟨rfl, rfl, rfl, h9, rfl, hge, hF, hS', hcode⟩, (BitVec.ofNat_add j 1).symm, hj1, hHS⟩

set_option rv_sym.heap true in
/-- **The outer loop's head** (pc 642): the `Form` `j`'s header read at `wOf cp j`; no terms (pc 696) or the inner
loop's head (pc 672). -/
theorem outHead (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {cp : Word} {N j : Nat} {fin : List Hole} {r : Reg → Word} {M : MachineState}
    (hcp : cp.toNat + 24 * N ≤ 0x78000000) (hok : formOk Ms (cp.toNat + 24 * j))
    (hH : OH env top m0 Ms Ls own2 cp N fin j r M)
    (hb : ∀ T r' M', HI env top m0 Ms Ls own2 cp (BitVec.ofNat 64 N) T
      (oldBlocks (hcap Ms (cp.toNat + 24 * j)) (hptr Ms (cp.toNat + 24 * j)) 40 ++
        (seqB (formB Ms) (cp.toNat + 24 * (j + 1)) 24 (N - (j + 1)) ++ [⟨cp.toNat, alignSize (24 * N)⟩])) fin
      (Ms.getMem (wOf cp j + 8#64)) j (wOf cp j) (hptr Ms (cp.toNat + 24 * j)) (hlen Ms (cp.toNat + 24 * j)) r' M' →
      AtD p i Q ret top rest 672 r' M')
    (hx : ∀ r' M', XI env top m0 Ms Ls own2 cp (BitVec.ofNat 64 N)
      (oldBlocks (hcap Ms (cp.toNat + 24 * j)) (hptr Ms (cp.toNat + 24 * j)) 40 ++
        (seqB (formB Ms) (cp.toNat + 24 * (j + 1)) 24 (N - (j + 1)) ++ [⟨cp.toNat, alignSize (24 * N)⟩])) fin
      (Ms.getMem (wOf cp j + 8#64)) j (wOf cp j) r' M' → AtD p i Q ret top rest 696 r' M') :
    AtD p i Q ret top rest 642 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hge, hF, hS', hcode⟩, h20, hj, hHS⟩ := hH
  have hp := F.hp
  have hae := F.hae
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hwj := wOf_toNat hcp hj
  have hbm : (⟨cp.toNat, alignSize (24 * N)⟩ : Hole) ∈
      seqB (formB Ms) (cp.toNat + 24 * j) 24 (N - j) ++ [⟨cp.toNat, alignSize (24 * N)⟩] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hba, hbb, -, hb8⟩ := hs_block hae hHS hbm
  simp only at hba hbb hb8
  have hsz := le_alignSize (24 * N)
  have ew : ∀ o : Nat, o < 24 → (cp + (BitVec.ofNat 64 j <<< 4 + BitVec.ofNat 64 j <<< 3) +
      BitVec.ofNat 64 o).toNat = cp.toNat + 24 * j + o := fun o ho => by
    rw [BitVec.toNat_add, hwj, BitVec.toNat_ofNat]; omega
  have g8 : M.getMem (wOf cp j + 8#64) = Ms.getMem (wOf cp j + 8#64) :=
    hs_read hHS hbm (by simp only [Hole.Mem, Hole.stop, wOf]; rw [ew 8 (by decide)]; omega)
  have g16 : M.getMem (wOf cp j + 16#64) = Ms.getMem (wOf cp j + 16#64) :=
    hs_read hHS hbm (by simp only [Hole.Mem, Hole.stop, wOf]; rw [ew 16 (by decide)]; omega)
  obtain ⟨-, ep, el⟩ := hdrW Ms (wOf cp j)
  rw [hwj] at ep el
  unfold formOk at hok
  have eQ : seqB (formB Ms) (cp.toNat + 24 * j) 24 (N - j) =
      formB Ms (cp.toNat + 24 * j) ++ seqB (formB Ms) (cp.toNat + 24 * (j + 1)) 24 (N - (j + 1)) := by
    rw [Memory.seqB_pos (by omega), show cp.toNat + 24 * j + 24 = cp.toNat + 24 * (j + 1) by omega,
      show N - j - 1 = N - (j + 1) by omega]
  have hWs : WindowsH env top M := hw.after hcode
  have hR := And.intro h2 (And.intro h8 (And.intro h24 (And.intro h9 h20)))
  unfold AtD
  rv_introT hR
  rv_symTH hp stop [672, 696]
  · rw [inWindow_iff, ew 16 (by decide)]; omega
  · rw [ew 16 (by decide)]; omega
  · rw [inWindow_iff, ew 8 (by decide)]; omega
  · rw [ew 8 (by decide)]; omega
  · -- no terms
    have e0 : hlen Ms (cp.toNat + 24 * j) = 0 := by rw [el, ← g16, hc]; rfl
    have eB : seqB (formB Ms) (cp.toNat + 24 * j) 24 (N - j) ++ [⟨cp.toNat, alignSize (24 * N)⟩] =
        oldBlocks (hcap Ms (cp.toNat + 24 * j)) (hptr Ms (cp.toNat + 24 * j)) 40 ++
          (seqB (formB Ms) (cp.toNat + 24 * (j + 1)) 24 (N - (j + 1)) ++ [⟨cp.toNat, alignSize (24 * N)⟩]) := by
      rw [eQ, show formB Ms (cp.toNat + 24 * j) = seqB (usizeB Ms) (hptr Ms (cp.toNat + 24 * j)) 40
        (hlen Ms (cp.toNat + 24 * j)) ++ oldBlocks (hcap Ms (cp.toNat + 24 * j)) (hptr Ms (cp.toNat + 24 * j)) 40
        from rfl, e0]
      simp only [seqB, List.nil_append, List.append_assoc]
    exact hx _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, h18, hge, hF, hS', hcode⟩, Memory.hs_rem eB hHS⟩, g8, rfl, rfl⟩
  · -- the inner loop
    have hl0 : hlen Ms (cp.toNat + 24 * j) ≠ 0 := by
      rw [el, ← g16]; exact fun h => hc (BitVec.eq_of_toNat_eq h)
    have hc0 : hcap Ms (cp.toNat + 24 * j) ≠ 0 := by omega
    have eO : oldBlocks (hcap Ms (cp.toNat + 24 * j)) (hptr Ms (cp.toNat + 24 * j)) 40 =
        [⟨hptr Ms (cp.toNat + 24 * j), alignSize (40 * hcap Ms (cp.toNat + 24 * j))⟩] := by
      rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    have eB : seqB (formB Ms) (cp.toNat + 24 * j) 24 (N - j) ++ [⟨cp.toNat, alignSize (24 * N)⟩] =
        seqB (usizeB Ms) (hptr Ms (cp.toNat + 24 * j)) 40 (hlen Ms (cp.toNat + 24 * j)) ++
          (oldBlocks (hcap Ms (cp.toNat + 24 * j)) (hptr Ms (cp.toNat + 24 * j)) 40 ++
          (seqB (formB Ms) (cp.toNat + 24 * (j + 1)) 24 (N - (j + 1)) ++ [⟨cp.toNat, alignSize (24 * N)⟩])) := by
      rw [eQ, show formB Ms (cp.toNat + 24 * j) = seqB (usizeB Ms) (hptr Ms (cp.toNat + 24 * j)) 40
        (hlen Ms (cp.toNat + 24 * j)) ++ oldBlocks (hcap Ms (cp.toNat + 24 * j)) (hptr Ms (cp.toNat + 24 * j)) 40
        from rfl]
      simp only [List.append_assoc]
    have hTm : (⟨hptr Ms (cp.toNat + 24 * j), alignSize (40 * hcap Ms (cp.toNat + 24 * j))⟩ : Hole) ∈
        seqB (formB Ms) (cp.toNat + 24 * j) 24 (N - j) ++ [⟨cp.toNat, alignSize (24 * N)⟩] := by
      rw [eB, eO]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
    obtain ⟨hTa, hTb, -, hT8⟩ := hs_block hae hHS hTm
    simp only at hTa hTb hT8
    have hsz' := le_alignSize (40 * hcap Ms (cp.toNat + 24 * j))
    refine hb _ _ _ ⟨⟨rfl, rfl, rfl, rfl, h18, hge, hF, hS', hcode⟩, ⟨?_, ?_, hT8,
      by rw [eO]; exact List.mem_append_left _ (List.mem_singleton_self _), le_refl _,
      by simp only [Hole.stop]; omega, g8, rfl, rfl⟩, by omega, Memory.hs_rem eB hHS⟩
    · show (M.getMem (wOf cp j + 8#64) + 8#64).toNat = _
      rw [g8, BitVec.toNat_add, ← ep, BitVec.toNat_ofNat]; omega
    · show (M.getMem (wOf cp j + 8#64) + 8#64 + (M.getMem (wOf cp j + 16#64) <<< 5 +
        M.getMem (wOf cp j + 16#64) <<< 3)).toNat = _
      rw [g8, g16, BitVec.toNat_add, BitVec.toNat_add, Memory.sh53 (by rw [← el]; omega), ← ep, ← el,
        BitVec.toNat_ofNat]
      omega

/-- **One `Form` of the concatenation** (pc 642 to pc 638): its terms' monomials, then its terms' buffer. -/
theorem outBody (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {cp : Word} {N j : Nat} {fin : List Hole} {r : Reg → Word} {M : MachineState}
    (hcp : cp.toNat + 24 * N ≤ 0x78000000) (hok : formOk Ms (cp.toNat + 24 * j))
    (hH : OH env top m0 Ms Ls own2 cp N fin j r M)
    (hk : ∀ r' M', X env top m0 Ms Ls own2 cp (BitVec.ofNat 64 N)
      (seqB (formB Ms) (cp.toNat + 24 * (j + 1)) 24 (N - (j + 1)) ++ [⟨cp.toNat, alignSize (24 * N)⟩]) fin r' M' →
      r' .x20 = BitVec.ofNat 64 j → AtD p i Q ret top rest 638 r' M') :
    AtD p i Q ret top rest 642 r M := by
  have hj := hH.2.2.1
  have hwj := wOf_toNat hcp hj
  have hbuf : (⟨cp.toNat, alignSize (24 * N)⟩ : Hole) ∈
      seqB (formB Ms) (cp.toNat + 24 * (j + 1)) 24 (N - (j + 1)) ++ [⟨cp.toNat, alignSize (24 * N)⟩] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨-, -, -, hb8⟩ := hs_block F.hae hH.2.2.2 (List.mem_append_right _ (List.mem_singleton_self _))
  simp only at hb8
  have hsz := le_alignSize (24 * N)
  exact outHead F hcp hok hH
    (fun T r' M' hI => innLoop F _ _ r' M' hI fun r'' M'' hXI =>
      formBufC F hwj (by omega) hbuf (by omega) (by omega) hXI hk)
    fun r' M' hXI => formBufC F hwj (by omega) hbuf (by omega) (by omega) hXI hk

/-- **The concatenation's outer loop**: from pc 642 at index `j`, every `Form` dropped, out at pc 724. -/
theorem outLoop (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {cp : Word} {N : Nat} {fin : List Hole} (hcp : cp.toNat + 24 * N ≤ 0x78000000)
    (hok : ∀ k, k < N → formOk Ms (cp.toNat + 24 * k))
    (hx : ∀ r' M', X env top m0 Ms Ls own2 cp (BitVec.ofNat 64 N) [⟨cp.toNat, alignSize (24 * N)⟩] fin r' M' →
      AtD p i Q ret top rest 724 r' M') :
    ∀ (k j : Nat) (r : Reg → Word) (M : MachineState), N - j = k → OH env top m0 Ms Ls own2 cp N fin j r M →
      AtD p i Q ret top rest 642 r M
  | 0, _, _, _, e, hH => absurd hH.2.2.1 (by omega)
  | k + 1, j, r, M, e, hH => outBody F hcp (hok j hH.2.2.1) hH fun r' M' hX h20 =>
    outNext F hcp hH.2.2.1 hX h20 (fun r'' M'' hH' => outLoop F hcp hok hx k (j + 1) r'' M'' (by omega) hH') hx

set_option rv_sym.heap true in
/-- **The concatenation's drop starts** (pc 632): its length `n + 1` is not zero, so to the outer loop's head
(pc 642) at index zero. -/
theorem concatStart (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {cp : Word} {n : Nat} {fin : List Hole} {r : Reg → Word} {M : MachineState} (hn : n < 2 ^ 28)
    (hX : X env top m0 Ms Ls own2 cp (BitVec.ofNat 64 (n + 1)) (restC Ms cp n) fin r M)
    (hk : ∀ r' M', OH env top m0 Ms Ls own2 cp (n + 1) fin 0 r' M' → AtD p i Q ret top rest 642 r' M') :
    AtD p i Q ret top rest 632 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hge, hF, hS', hcode⟩, hHS⟩ := hX
  have hp := F.hp
  have hR := And.intro h2 (And.intro h8 (And.intro h24 h18))
  unfold AtD
  rv_introT hR
  rv_symTH hp stop [642, 724]
  · exact absurd (congrArg BitVec.toNat hc) (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
  · exact hk _ _ ⟨⟨rfl, rfl, rfl, h9, rfl, hge, hF, hS', hcode⟩, rfl, by omega,
      Memory.hs_rem (by rw [Nat.mul_zero, Nat.add_zero, Nat.sub_zero]) hHS⟩
end Rv64mc.ProofF.Layout.Flushes.Bytecode

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.outLoop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.outLoop

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.concatStart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.concatStart
