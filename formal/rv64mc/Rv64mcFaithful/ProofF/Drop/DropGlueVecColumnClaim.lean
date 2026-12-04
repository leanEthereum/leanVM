/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecColumnClaim

  **`drop_glue::<Vec<ColumnClaim>>` is total** (`DropVecColumnClaimC`, `DropGlueBusDefs.lean`) over any program
  holding its template, from `HoleList::deallocate`'s contract (`DeallocSpecTC`) as a hypothesis.

  The proof: the prologue (labels 0 to 20) into the loop over the claims (`cc_loop`, `DropGlueVecColumnClaim/Loop.lean`)
  or, for an empty vector, straight to the claims' buffer's free (label 35, `hfin`); then the epilogue (label 48,
  `hepi`), whose return gives `HeapPost` by `hs_post`. The prologue's stores lie in the frame, above every block in
  use, so the heap's state at the entry is `hs_init`'s; the header's capacity, read after the loop, is kept by the
  frees (`Claim.hdr_keptN`).

  ## Main definitions

  * `pro`, `Slots`

  ## Main results

  * `sh54`, `total`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecColumnClaim.Loop

namespace Rv64mc.ProofF.Drop.ColumnClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.GenF.Core.Ptr.DropGlueVecColumnClaim (Link tmpl)
open Rv64mc.ProofF.Drop.VecVecForm (hcap hptr hlen seqB hs_init toNat_addc word_eq ne_of_toNat_ne getMem_setMem_lt)
open Rv64mc.ProofF.Drop.Bus (claimsB DropVecColumnClaimC)
open Rv64mc.ProofF.Drop.Claim (site_gen hdr_keptN)
open Rv64mc.ProofF.Shared (Wr HS hs_post hs_block freePre_intro free_contract le_alignSize)

theorem sh54 {w : Word} (h : w.toNat < 2 ^ 40) : (w <<< 5 + w <<< 4).toNat = 48 * w.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

/-- The memory after the prologue: the return address and the six saved registers. -/
def pro (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)

/-- The frame's words after the prologue. -/
def Slots (top ret : Word) (regs : Reg → Word) (M1 : MachineState) : Prop :=
  M1.getMem (top + 18446744073709551608#64) = ret ∧ M1.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M1.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M1.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M1.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M1.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    M1.getMem (top + 18446744073709551560#64) = regs .x21

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat}

set_option rv_sym.heap true in
/-- **`drop_glue::<Vec<ColumnClaim>>` is total**, over any program holding its template, on the image's allocator,
from `deallocate`'s contract with `needD` bytes of stack. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64) (hD : DeallocSpecTC env p L.deallocate.idx needD) :
    DropVecColumnClaimC env p i (64 + needD) := by
  intro live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  have F : Fx env p i L needD top m := ⟨hp, hL, hD, hae, hA, by omega, hal, hW⟩
  have hlive : live.Nodup := by obtain ⟨_, hat, -⟩ := hH; exact canon_nodup hat.1.2.2.1
  have hlim := hW.stackLimit_ge
  have hlay := env.layout
  have hsst := env.stat_le_stack
  have hroom : env.stackLimit.toNat + 64 + needD ≤ top.toNat := by omega
  have hsp64 : (top + 0xffffffffffffffc0#64).toNat = top.toNat - 64 := toNat_neg (by decide) (by omega)
  obtain ⟨hhdr, hle, hnd, hown⟩ := hP
  rw [hsp] at hhdr
  replace hhdr : Claim.HdrAtN live (claimsB m (regs .x10).toNat) top (regs .x10).toNat 24 := hhdr
  have hloc : top.toNat ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ 0x78000000 := by
    rcases hhdr.2 with h | ⟨b, hb, -, h1, h2⟩
    · exact .inl h.1
    · obtain ⟨_, hat, -⟩ := hH
      have hk := hat.1.2.2.1.block b hb
      have e2 := hat.1.2.1
      rw [hae] at e2
      simp only [AllocEnv.image, Hole.stop] at e2 hk h2
      exact .inr (by omega)
  have hHd : (0x10000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000) := by
    rcases hhdr.2 with h | ⟨b, hb, -, h1, h2⟩
    · exact .inr ⟨by omega, h.2⟩
    · obtain ⟨_, hat, -⟩ := hH
      have hk := hat.1.2.2.1.block b hb
      have e1 := hat.1.1
      have e2 := hat.1.2.1
      rw [hae] at e1 e2
      simp only [AllocEnv.image, Hole.stop] at e1 e2 hk h2
      exact .inl ⟨by omega, by omega⟩
  have hwin : ∀ o, o + 8 ≤ 24 → inWindow (regs .x10 + BitVec.ofNat 64 o) 8 = true := fun o ho => by
    rw [inWindow_iff, toNat_addc rfl (by omega)]; omega
  have hcapw : hcap m (regs .x10).toNat = (m.getMem (regs .x10)).toNat := by
    show (m.getMem (BitVec.ofNat 64 _)).toNat = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hptrw : hptr m (regs .x10).toNat = (m.getMem (regs .x10 + 8#64)).toNat := by
    show (m.getMem (BitVec.ofNat 64 (_ + 8))).toNat = _; rw [← word_eq (toNat_addc rfl (by omega))]
  have hlenw : hlen m (regs .x10).toNat = (m.getMem (regs .x10 + 16#64)).toNat := by
    show (m.getMem (BitVec.ofNat 64 (_ + 16))).toNat = _; rw [← word_eq (toNat_addc rfl (by omega))]
  have hepi : ∀ M1 r M, Slots top ret regs M1 → St env top live own m M1 regs r M →
      HS env live own m M [] (live.diff (claimsB m (regs .x10).toNat)) → At p i Q ret top rest 96 r M := by
    intro M1 r M hsl hX hHS
    obtain ⟨hR, hfr, hF, hS, hcode⟩ := hX
    unfold At
    rv_introT hR
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hsl
    rv_symT hp
    exact ⟨⟨⟨rfl, s2, s3, s4, s5, s6, s7, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun a ha => hF a (by unfold HeapW at ha; rw [hsp] at ha; exact ha), hS, hs_post hlive hHS⟩, hcode⟩
  have hfin : ∀ M1 r M, Slots top ret regs M1 →
      X env top live own m M1 regs (oldBlocks (hcap m (regs .x10).toNat) (hptr m (regs .x10).toNat) 48)
        (live.diff (claimsB m (regs .x10).toNat)) r M → At p i Q ret top rest 70 r M := by
    intro M1 r M hsl hX
    obtain ⟨⟨hR, hfr, hF, hS, hcode⟩, hHS⟩ := hX
    obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
    have hkeep : M.getMem (regs .x10) = m.getMem (regs .x10) :=
      hdr_keptN hlive hhdr hF hd hkp (by rw [hae] at hlay ⊢; simp only [AllocEnv.image]; omega) (by omega)
        (le_refl _) (by omega)
    unfold At
    rv_introT hR
    rv_symT hp stop [96] with [hL] using [free_contract hae hD h lv
      ⟨hptr m (regs .x10).toNat, alignSize (48 * hcap m (regs .x10).toNat)⟩]
    · -- no buffer
      have hz : hcap m (regs .x10).toNat = 0 := by rw [hcapw, ← hkeep, hc]; rfl
      rw [show oldBlocks (hcap m (regs .x10).toNat) (hptr m (regs .x10).toNat) 48 = [] by simp [oldBlocks, hz]]
        at hHS
      exact hepi M1 _ _ hsl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hS, hcode⟩ hHS
    · exact hS
    all_goals
      have hz : hcap m (regs .x10).toNat ≠ 0 := fun h => hc (by
        rw [hkeep]; apply BitVec.eq_of_toNat_eq; rw [← hcapw, h]; rfl)
      rw [show oldBlocks (hcap m (regs .x10).toNat) (hptr m (regs .x10).toNat) 48 =
        [⟨hptr m (regs .x10).toNat, alignSize (48 * hcap m (regs .x10).toNat)⟩] by simp [oldBlocks, hz]]
        at hn hin hd
      have hbl := (hin _ (List.mem_cons_self ..)).1
      have hbk := hat.1.2.2.1.block _ hbl
      have hbt := hat.1.2.1
      rw [hae] at hbt
      simp only [AllocEnv.image, Hole.stop] at hbk hbt
      have hsz := le_alignSize (48 * hcap m (regs .x10).toNat)
      have h13 : alignSize (M.getMem (regs .x10) <<< 5 + M.getMem (regs .x10) <<< 4).toNat =
          alignSize (48 * hcap m (regs .x10).toNat) := by
        rw [hkeep, sh54 (by rw [← hcapw]; omega), ← hcapw]
      have h11 : (m.getMem (regs .x10 + 8#64)).toNat = hptr m (regs .x10).toNat := hptrw.symm
    · exact freePre_intro hat hbl rfl h11 rfl h13
    · exact (hW.callee (top' := top + 0xffffffffffffffc0#64) (by rw [hsp64]; omega)).after hcode
    · exact (hW.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
    · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen (k := 64) hae hroom hfr hF hcode hat hn hin hd hlo hkp
        (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp64)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
      exact hepi M1 _ _ hsl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩ hHS'
  -- the prologue's memory
  have hpro : ∀ w : Word, (top.toNat ≤ w.toNat ∨ w.toNat < top.toNat - 64) →
      (pro m top ret regs).getMem w = m.getMem w := fun w hw => by
    unfold pro
    simp (disch := (apply ne_of_toNat_ne; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only
      [MachineState.getMem_setMem_ne]
  have hm8 : (pro m top ret regs).getMem (regs .x10 + 8#64) = m.getMem (regs .x10 + 8#64) :=
    hpro _ (by rw [toNat_addc rfl (by omega)]; omega)
  have hm16 : (pro m top ret regs).getMem (regs .x10 + 16#64) = m.getMem (regs .x10 + 16#64) :=
    hpro _ (by rw [toNat_addc rfl (by omega)]; omega)
  simp only [pro] at hm8 hm16
  have hSl : True → Slots top ret regs (pro m top ret regs) := fun _ => by
    unfold pro
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := (apply ne_of_toNat_ne; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat]; omega)) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]
  have hFr : True → FrameW (Wr env top live own) m (pro m top ret regs) := fun _ a ha => by
    have hs : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun h => ha (Or.inl h)
    exact hpro a (by omega)
  have hcd : True → (pro m top ret regs).code = m.code := fun _ => by simp only [pro, MachineState.code_setMem]
  have hbelow : True → ∀ a : Word, a.toNat < env.stackLimit.toNat → (pro m top ret regs).getMem a = m.getMem a :=
    fun _ a ha => hpro a (.inr (by omega))
  have hSt : True → env.Static (pro m top ret regs) := fun _ =>
    env.static_frame m _ (fun a _ h2 => hbelow trivial a (by omega)) hst
  have hR := And.intro hsp hra
  have hH' : True → HeapPre env.alloc live own τ m := fun _ => hH
  clear hH
  unfold At at hfin
  rv_introT hR
  rv_symT hp stop [46, 70] with [hL, hA]
  repeat (on_goal 1 => dg_nc hW)
  all_goals obtain ⟨h0, hat, hown', -⟩ := hH' trivial
  · -- an empty vector: its buffer, then the epilogue
    have hl0 : hlen m (regs .x10).toNat = 0 := by rw [hlenw, hc]; rfl
    have hB0 : claimsB m (regs .x10).toNat =
        oldBlocks (hcap m (regs .x10).toNat) (hptr m (regs .x10).toNat) 48 := by
      simp only [claimsB, VecVecForm.vecB, hl0, seqB, List.nil_append]
    exact hfin (pro m top ret regs) _ _ (hSl trivial) ⟨⟨⟨rfl, rfl, rfl, hA, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ _ _ => rfl, hFr trivial, hSt trivial, hcd trivial⟩,
      hs_init hat hown' hB0.symm hnd hown (hbelow trivial)⟩
  · -- the loop
    have hn0 : 0 < hlen m (regs .x10).toNat := by
      rw [hlenw]; exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h)
    clear hc
    have eOB : oldBlocks (hcap m (regs .x10).toNat) (hptr m (regs .x10).toNat) 48 =
        [⟨hptr m (regs .x10).toNat, alignSize (48 * hcap m (regs .x10).toNat)⟩] := by
      simp [oldBlocks, show hcap m (regs .x10).toNat ≠ 0 by omega]
    have hBe : claimsB m (regs .x10).toNat =
        seqB (ptB m) (hptr m (regs .x10).toNat) 48 (hlen m (regs .x10).toNat) ++
        [⟨hptr m (regs .x10).toNat, alignSize (48 * hcap m (regs .x10).toNat)⟩] := by
      rw [← eOB]; rfl
    have hHS := hs_init (M := pro m top ret regs) hat hown' hBe.symm hnd hown (hbelow trivial)
    have hOB := hs_block hae hHS (b := ⟨hptr m (regs .x10).toNat, alignSize (48 * hcap m (regs .x10).toNat)⟩)
      (by simp)
    simp only at hOB
    have hal := le_alignSize (48 * hcap m (regs .x10).toNat)
    have hmono : 48 * hlen m (regs .x10).toNat ≤ 48 * hcap m (regs .x10).toNat := Nat.mul_le_mul_left _ hle
    refine cc_loop F (M1 := pro m top ret regs) (R0 := regs)
      (T := ⟨hptr m (regs .x10).toNat, alignSize (48 * hcap m (regs .x10).toNat)⟩) _ _ _ _
      ⟨⟨⟨rfl, rfl, rfl, hA, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, hFr trivial, hSt trivial,
        hcd trivial⟩, by rw [hA]; rfl,
        ⟨?_, ?_, by show hptr m (regs .x10).toNat % 8 = 0; omega, List.mem_singleton_self _, le_refl _,
          by simp only [Hole.stop]; omega⟩, hn0, hHS⟩
      fun r' M' hX => hfin _ r' M' (hSl trivial) (by rw [eOB]; exact hX)
    · simp only [Tactic.rf_get_x20]
      rw [toNat_addc (n := hptr m (regs .x10).toNat) hptrw.symm (by omega)]
    · simp only [Tactic.rf_get_x21]
      rw [BitVec.toNat_add, toNat_addc (n := hptr m (regs .x10).toNat) hptrw.symm (by omega),
        sh54 (by rw [← hlenw]; omega), ← hlenw]
      omega

end Rv64mc.ProofF.Drop.ColumnClaims

/-- info: 'Rv64mc.ProofF.Drop.ColumnClaims.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Drop.ColumnClaims.total
