/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecColumnClaim.Loop

  The loop of `drop_glue::<Vec<ColumnClaim>>` (labels 21 to 34): each 48-byte claim's point buffer (`16` bytes an
  `E`, its `Vec` at the claim's offset `0`) is freed where its capacity is not zero; the cursor `s4` is the claim's
  address plus 8, `s5` the end. `cc_free` steps one claim from label 23 to label 21, `cc_next` the cursor from label
  21 to label 23 or out to label 35, and `cc_loop` is the loop by induction on the claims left. The claims lie in the
  claims' buffer `T`, which is freed after the loop, so their words read as at the entry.

  ## Main definitions

  * `Fx`, `St`, `ptB`, `Cur`, `H`, `N`, `X`, `At`

  ## Main results

  * `cc_free`, `cc_next`, `cc_loop`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueBusDefs
import Rv64mcFaithful.ProofF.Drop.DropGlueClaim
import Rv64mc.GenF.Tmpl.Core.Ptr.DropGlueVecColumnClaim

namespace Rv64mc.ProofF.Drop.ColumnClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.GenF.Core.Ptr.DropGlueVecColumnClaim (Link tmpl)
open Rv64mc.ProofF.Drop.VecVecForm (hcap hptr seqB seqB_pos)
open Rv64mc.ProofF.Drop.Claim (site_gen)
open Rv64mc.ProofF.Shared (Wr HS hs_read freePre_intro free_contract le_alignSize)

/-- The drop's fixed facts: the template, its links, `deallocate`'s contract, the image's allocator, the stack. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needD : Nat) (top : Word)
    (m0 : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hD : DeallocSpecTC env p L.deallocate.idx needD
  hae : env.alloc = AllocEnv.image
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  room : env.stackLimit.toNat + 64 + needD ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0

/-- The state after the prologue: `sp`, the claims' pointer in `s0`, the header's address in `s1`, the allocator's
static in `s3`, the callee-saved registers the drop does not touch as at the entry, the frame's words as after the
prologue (`M1`), the memory outside the write set as at the entry, the static data, the code. -/
def St (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (R0 : Reg → Word) (r : Reg → Word)
    (M : MachineState) : Prop :=
  (r .x2 = top + 0xffffffffffffffc0#64 ∧ r .x8 = m0.getMem (R0 .x10 + 8#64) ∧ r .x9 = R0 .x10 ∧
    r .x19 = 0xa0002008#64 ∧ r .x22 = R0 .x22 ∧ r .x23 = R0 .x23 ∧ r .x24 = R0 .x24 ∧ r .x25 = R0 .x25 ∧
    r .x26 = R0 .x26 ∧ r .x27 = R0 .x27) ∧
    (∀ w : Word, top.toNat - 64 ≤ w.toNat → w.toNat < top.toNat → M.getMem w = M1.getMem w) ∧
    FrameW (Wr env top live own) m0 M ∧ env.Static M ∧ M.code = m0.code

/-- A claim's point buffer. -/
def ptB (m : MachineState) (c : Nat) : List Hole := oldBlocks (hcap m c) (hptr m c) 16

/-- The claims' cursor: `cnt` claims left from `c`, inside the claims' buffer `T`, which is freed later. -/
def Cur (T : Hole) (later : List Hole) (c cnt : Nat) (r : Reg → Word) : Prop :=
  (r .x20).toNat = c + 8 ∧ (r .x21).toNat = c + 8 + 48 * cnt ∧ c % 8 = 0 ∧ T ∈ later ∧ T.addr ≤ c ∧
    c + 48 * cnt ≤ T.stop

/-- The loop at label 23: the claim at `c` and `cnt - 1` after it left. -/
def H (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (R0 : Reg → Word) (T : Hole)
    (later fin : List Hole) (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 R0 r M ∧ r .x18 = 0xa0002010#64 ∧ Cur T later c cnt r ∧ 0 < cnt ∧
    HS env live own m0 M (seqB (ptB m0) c 48 cnt ++ later) fin

/-- The claim at `c` freed, label 21. -/
def N (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (R0 : Reg → Word) (T : Hole)
    (later fin : List Hole) (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 R0 r M ∧ r .x18 = 0xa0002010#64 ∧ Cur T later c cnt r ∧ 0 < cnt ∧
    HS env live own m0 M (seqB (ptB m0) (c + 48) 48 (cnt - 1) ++ later) fin

/-- Every claim freed, label 35. -/
def X (env : EnvH) (top : Word) (live own : List Hole) (m0 M1 : MachineState) (R0 : Reg → Word)
    (later fin : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top live own m0 M1 R0 r M ∧ HS env live own m0 M later fin

/-- The state at `pc` of the drop, with registers `r` and memory `M`. -/
abbrev At (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {top : Word}
  {m0 M1 : MachineState} {live own : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
  {R0 : Reg → Word}

set_option rv_sym.heap true in
/-- **One claim** (label 23 to 21): its point buffer freed where its capacity is not zero. -/
theorem cc_free (F : Fx env p i L needD top m0) {T : Hole} {later fin : List Hole} {c cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hH : H env top live own m0 M1 R0 T later fin c cnt r M)
    (hk : ∀ r' M', N env top live own m0 M1 R0 T later fin c cnt r' M' → At p i Q ret top rest 42 r' M') :
    At p i Q ret top rest 46 r M := by
  obtain ⟨⟨hRs, hfr, hF, hS, hcode⟩, h18, ⟨h20, h21, hc8, hT, hTa, hTs⟩, hcnt, hHS⟩ := hH
  obtain ⟨h2, h8, h9, h19, h22, h23, h24, h25, h26, h27⟩ := hRs
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hTb := hat.1.2.2.1.block T (hin T (by simp [hT])).1
  have hbot := hat.1.1
  have htp := hat.1.2.1
  rw [F.hae] at hbot htp
  simp only [AllocEnv.image, Hole.stop] at hbot htp hTb hTs
  obtain ⟨-, -, -, hTlo, hThi⟩ := hTb
  rw [hbot] at hTlo
  rw [htp] at hThi
  have hL := F.hL
  have hlim := F.win.stackLimit_ge
  have hroom := F.room
  have hal := F.al
  have hp := F.hp
  have he0 : True → r .x20 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 c := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h20, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have he8 : True → r .x20 = BitVec.ofNat 64 (c + 8) := fun _ => by
    apply BitVec.eq_of_toNat_eq; rw [h20, BitVec.toNat_ofNat]; omega
  have hkp' : True → M.getMem (BitVec.ofNat 64 c) = m0.getMem (BitVec.ofNat 64 c) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hkp8 : True → M.getMem (BitVec.ofNat 64 (c + 8)) = m0.getMem (BitVec.ofNat 64 (c + 8)) := fun _ =>
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h19 (And.intro h22 (And.intro h23 (And.intro h24
    (And.intro h25 (And.intro h26 (And.intro h27 h18)))))))))
  unfold At
  rv_introT hR
  rv_symT hp stop [42] with [hL] using [free_contract F.hae F.hD h lv
    ⟨(m0.getMem (BitVec.ofNat 64 (c + 8))).toNat, alignSize (16 * (m0.getMem (BitVec.ofNat 64 c)).toNat)⟩]
  · rw [he0 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  · -- no buffer: nothing freed
    have hz : m0.getMem (BitVec.ofNat 64 c) = 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : ptB m0 c = [] := by simp [ptB, oldBlocks, hcap, memNat, hz]
    rw [seqB_pos hcnt, hu, List.nil_append] at hHS
    refine hk _ _ ?_
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hS, hcode⟩, rfl,
      ⟨h20, h21, hc8, hT, hTa, hTs⟩, hcnt, hHS⟩
  · rw [he8 trivial, inWindow_iff, BitVec.toNat_ofNat]; omega
  · exact hS
  all_goals
    have hz : m0.getMem (BitVec.ofNat 64 c) ≠ 0#64 := by rw [← hkp' trivial, ← he0 trivial]; exact hc
    have hu : ptB m0 c = [⟨(m0.getMem (BitVec.ofNat 64 (c + 8))).toNat,
        alignSize (16 * (m0.getMem (BitVec.ofNat 64 c)).toNat)⟩] := by
      have : (m0.getMem (BitVec.ofNat 64 c)).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
      simp only [ptB, oldBlocks, hcap, hptr, memNat, this, ite_false]
    rw [seqB_pos hcnt, hu, List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hbk := hat.1.2.2.1.block _ hbl
    have hbt := hat.1.2.1
    rw [F.hae] at hbt
    simp only [AllocEnv.image, Hole.stop] at hbk hbt
    have hsz := le_alignSize (16 * (m0.getMem (BitVec.ofNat 64 c)).toNat)
    have hsh : (m0.getMem (BitVec.ofNat 64 c) <<< 4).toNat = 16 * (m0.getMem (BitVec.ofNat 64 c)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have h11 : (M.getMem (r .x20)).toNat = (m0.getMem (BitVec.ofNat 64 (c + 8))).toNat := by
      rw [he8 trivial, hkp8 trivial]
    have h13 : alignSize (M.getMem (r .x20 + 0xfffffffffffffff8#64) <<< 4).toNat =
        alignSize (16 * (m0.getMem (BitVec.ofNat 64 c)).toNat) := by
      rw [he0 trivial, hkp' trivial, hsh]
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · exact (F.win.callee (top' := top + 0xffffffffffffffc0#64)
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).after hcode
  · exact (F.win.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
  · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen (k := 64) F.hae hroom hfr hF hcode hat hn hin hd hlo hkp
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    refine hk _ _ ?_
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩, rfl,
      ⟨h20, h21, hc8, hT, hTa, hTs⟩, hcnt, hHS'⟩

/-- **The claims' cursor** (label 21): to the next claim (label 23) or out (label 35). -/
theorem cc_next (F : Fx env p i L needD top m0) {T : Hole} {later fin : List Hole} {c cnt : Nat}
    {r : Reg → Word} {M : MachineState} (hN : N env top live own m0 M1 R0 T later fin c cnt r M)
    (hb : ∀ r' M', H env top live own m0 M1 R0 T later fin (c + 48) (cnt - 1) r' M' →
      At p i Q ret top rest 46 r' M')
    (hx : ∀ r' M', X env top live own m0 M1 R0 later fin r' M' → At p i Q ret top rest 70 r' M') :
    At p i Q ret top rest 42 r M := by
  obtain ⟨⟨hRs, hfr, hF, hS, hcode⟩, h18, hC, hcnt, hHS⟩ := hN
  obtain ⟨h2, h8, h9, h19, h22, h23, h24, h25, h26, h27⟩ := hRs
  have hp := F.hp
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h19 (And.intro h22 (And.intro h23 (And.intro h24
    (And.intro h25 (And.intro h26 (And.intro h27 h18)))))))))
  have hC' : True → Cur T later c cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  have he : True → (r .x20 + 48#64).toNat = c + 48 + 8 := fun _ => by
    obtain ⟨h20, h21, -⟩ := hC
    have := (r .x21).isLt
    rw [BitVec.toNat_add, h20, BitVec.toNat_ofNat]; omega
  clear hC hcnt
  unfold At
  rv_introT hR
  rv_symT hp stop [46, 70]
  · -- the last claim: out
    obtain ⟨h20, h21, hc8, hT, hTa, hTs⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := congrArg BitVec.toNat hc
    rw [he trivial, h21] at e
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB, List.nil_append] at hHS
    refine hx _ _ ?_
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hS, hcode⟩, hHS⟩
  · -- the next claim
    obtain ⟨h20, h21, hc8, hT, hTa, hTs⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [e, h21, h1]))
    clear hc
    refine hb _ _ ?_
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hS, hcode⟩, rfl,
      ⟨e, by show (r .x21).toNat = _; rw [h21]; omega, by omega, hT, by omega, by omega⟩, by omega, hHS⟩

/-- **The loop**: from label 23 with `cnt` claims left, every point buffer freed, out at label 35. -/
theorem cc_loop (F : Fx env p i L needD top m0) {T : Hole} {later fin : List Hole} :
    ∀ (cnt c : Nat) (r : Reg → Word) (M : MachineState), H env top live own m0 M1 R0 T later fin c cnt r M →
      (∀ r' M', X env top live own m0 M1 R0 later fin r' M' → At p i Q ret top rest 70 r' M') →
      At p i Q ret top rest 46 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.2.1 (by omega)
  | cnt + 1, c, r, M, hH, hx =>
    cc_free F hH fun r₁ M₁ hN => cc_next F hN
      (fun r₂ M₂ hH₂ => cc_loop F cnt (c + 48) r₂ M₂ hH₂ hx) hx

end Rv64mc.ProofF.Drop.ColumnClaims

/-- info: 'Rv64mc.ProofF.Drop.ColumnClaims.cc_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Drop.ColumnClaims.cc_loop
