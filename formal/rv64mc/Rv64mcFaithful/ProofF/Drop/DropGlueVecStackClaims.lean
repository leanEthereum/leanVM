/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecStackClaims

  **`drop_glue::<Vec<(StackWeight, E)>>` is total** (`StackClaimsDropT`, `DropGlueVecStackClaimsDefs.lean`) over any
  program holding its template, from `HoleList::deallocate`'s contract (`DeallocSpecTC`) as a hypothesis.

  The parts (`DropGlueVecStackClaims/`): one claim's body (`elem`) is the variant test (`tag`) into `Eq`'s, `Ring`'s
  or `PlacedRing`'s frees (`tail`, `ringHead`, `placedHead`, `freeSh`); the loop (`loop`) runs it for each claim then
  steps the cursor (`next`); the outer buffer's free (`outer`) and the epilogue end the drop. The heap's state between
  the parts is `Shared.HS`, the blocks still to free being the claims' left, then the outer buffer; each claim is read
  from the outer buffer, still in use until the end, and the vector's header from where `HdrAtN` puts it.

  ## Main results

  * `elem`, `loop`, `total`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecStackClaims.Branch

namespace Rv64mc.ProofF.Drop.StackClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap LeanVM.Parameters
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Drop.VecVecForm (allocAt_above toNat_addc word_eq ne_of_toNat_ne rd At)
open Rv64mc.ProofF.Shared (Wr HS hs_post hs_block le_alignSize StackClaimsAtH VecAtH BufH)
open Rv64mc.ProofF.Drop.Claim (HdrAtN hdr_keptN)
open Rv64mc.ProofF.BytecodeNew.Front (toNat_ofNat_lt)
open Rv64mc.ProofF.Drop.VecPairs (VecOk)
open Rv64mc.GenF.Core.Ptr.DropGlueVecTStackWeightEE (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {top : Word}
  {m0 M1 : MachineState} {live own : List Hole} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
  {regs : Reg → Word} {PW : Word}

/-- **One claim** (label 38 to 36): its weight's buffers `bk` freed, by its variant. -/
theorem elem (F : Fx env p i L needD top m0) {P len k : Nat} {B : Hole} {bk later fin : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : St env top live own m0 M1 regs PW r M) (hl : Lp P len k r)
    (hel : ElOk m0 (P + 80 * k) bk) (hP8 : P % 8 = 0) (hB : B ∈ later) (hBa : B.addr ≤ P + 80 * k)
    (hBs : P + 80 * k + 80 ≤ B.addr + B.size) (hHS : HS env live own m0 M (bk ++ later) fin)
    (hk : ∀ r' M', St env top live own m0 M1 regs PW r' M' → Lp P len k r' → HS env live own m0 M' later fin →
      At p i Q ret top rest 72 r' M') :
    At p i Q ret top rest 76 r M := by
  refine tag F hS hl hP8 (List.mem_append_right _ hB) hBa hBs hHS (fun ht r' hS' hl' => ?_)
    (fun ht r' hS' hl' h10 => ?_) (fun h0 h1 r' hS' hl' h10 h13 => ?_)
  · rcases hel with ⟨-, hv⟩ | ⟨h1, -⟩ | ⟨h0, -, -⟩
    · exact tail F (.inl ⟨rfl, rfl⟩) hS' hl' hv hP8 hB hBa hBs hHS hk
    · rw [ht] at h1; exact absurd h1 (by decide)
    · exact absurd ht h0
  · rcases hel with ⟨h0, -⟩ | ⟨-, bp, bc, rfl, hvp, hvc⟩ | ⟨-, h1, -⟩
    · rw [ht] at h0; exact absurd h0 (by decide)
    · rw [List.append_assoc] at hHS
      exact ringHead F hS' hl' h10 hvp hP8 (List.mem_append_right _ hB) hBa hBs hHS fun r₁ M₁ hS₁ hl₁ hHS₁ =>
        tail F (.inr (.inl ⟨rfl, rfl⟩)) hS₁ hl₁ hvc hP8 hB hBa hBs hHS₁ hk
    · exact absurd ht h1
  · rcases hel with ⟨h0', -⟩ | ⟨h1', -⟩ | ⟨-, -, bp, bc, rfl, hvp, hvc⟩
    · exact absurd h0' h0
    · exact absurd h1' h1
    · rw [List.append_assoc] at hHS
      exact placedHead F hS' hl' h10 h13 hvp hP8 (List.mem_append_right _ hB) hBa hBs hHS
        fun r₁ M₁ hS₁ hl₁ hHS₁ => tail F (.inr (.inr ⟨rfl, rfl⟩)) hS₁ hl₁ hvc hP8 hB hBa hBs hHS₁ hk

/-- **The loop**: from label 38 at claim `k` with `cnt` claims left, every claim's buffers freed, out at label 78
with only the outer buffer `B` left to free. -/
theorem loop (F : Fx env p i L needD top m0) {P len : Nat} {B : Hole} {ebs : List (List Hole)} {fin : List Hole}
    (hel : ∀ j (hj : j < ebs.length), ElOk m0 (P + 80 * j) ebs[j]) (hlen : ebs.length = len) (hP8 : P % 8 = 0)
    (hBa : B.addr ≤ P) (hBs : P + 80 * len ≤ B.addr + B.size) (hov : P + 80 * len < 2 ^ 64)
    (hx : ∀ r' M', St env top live own m0 M1 regs PW r' M' → HS env live own m0 M' [B] fin →
      At p i Q ret top rest 156 r' M') :
    ∀ cnt k (r : Reg → Word) (M : MachineState), k + cnt = len → 0 < cnt → St env top live own m0 M1 regs PW r M →
      Lp P len k r → HS env live own m0 M ((ebs.drop k).flatten ++ [B]) fin → At p i Q ret top rest 76 r M
  | 0, _, _, _, _, h0, _, _, _ => absurd h0 (by omega)
  | cnt + 1, k, r, M, hkc, _, hS, hl, hHS => by
    have hk : k < ebs.length := by omega
    rw [List.drop_eq_getElem_cons hk, List.flatten_cons] at hHS
    simp only [List.append_assoc] at hHS
    have hB : B ∈ (ebs.drop (k + 1)).flatten ++ [B] := by simp
    exact elem F hS hl (hel k hk) hP8 hB (by omega) (by omega) hHS fun r₂ M₂ hS₂ hl₂ hHS₂ =>
      next F hS₂ hl₂ (by omega) hov
        (fun r₃ _ hS₃ hl₃ => loop F hel hlen hP8 hBa hBs hov hx cnt (k + 1) r₃ M₂ (by omega) (by omega) hS₃ hl₃
          hHS₂)
        fun r₃ _ hS₃ => hx r₃ M₂ hS₃ (by rw [List.drop_eq_nil_of_le (by omega)] at hHS₂; simpa using hHS₂)

set_option rv_sym.heap true in
/-- **`drop_glue::<Vec<(StackWeight, E)>>` is total**, over any program holding its template, on the image's
allocator, from `deallocate`'s contract with `needD` bytes of stack. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64) (hD : DeallocSpecTC env p L.deallocate.idx needD) :
    StackClaimsDropT env p i (80 + needD) := by
  intro cs bs live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  have F : Fx env p i L needD top m := ⟨hp, hL, hA, hD, hae, by omega, hal, hW⟩
  have hlive : live.Nodup := by obtain ⟨_, hat, -⟩ := hH; exact canon_nodup hat.1.2.2.1
  have hlim := hW.stackLimit_ge
  have hlay := env.layout
  have hsst := env.stat_le_stack
  obtain ⟨hR0, hhdr, hnd, hown⟩ := hP
  rw [hsp] at hhdr
  replace hhdr : HdrAtN live bs top (regs .x10).toNat 24 := hhdr
  -- the header's 24 bytes: on the caller's stack, or in the heap
  have hloc : top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000 ∨
      0x20000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0x78000000 := by
    rcases hhdr.2 with h | ⟨b, hb, -, h1, h2⟩
    · exact .inl h
    · obtain ⟨_, hat, -⟩ := hH
      have hk := hat.1.2.2.1.block b hb
      have e1 := hat.1.1
      have e2 := hat.1.2.1
      rw [hae] at e1 e2
      simp only [AllocEnv.image, Hole.stop] at e1 e2 hk h2
      exact .inr ⟨by omega, by omega⟩
  -- the epilogue
  have hepi : ∀ M1 PW r M, Slots top ret regs M1 → St env top live own m M1 regs PW r M →
      HS env live own m M [] (live.diff bs) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 182, ret, top⟩ :: rest, r, M⟩ := by
    intro M1 PW r M hsl hX hHS
    obtain ⟨hR, hfr, hF, hS, hcode⟩ := hX
    rv_introT hR
    rv_symT hp
    · exact fun a ha => hF a (by unfold HeapW at ha; rw [hsp] at ha; exact ha)
    · exact hS
    · exact hs_post hlive hHS
  -- the vector
  obtain ⟨cap, PW, buf, ebs, hcapW, hptrW, hlenW, hle, hcl, hov, hbuf, hebs, hel, rfl⟩ := hR0
  simp only [GenF.Layouts.StackClaim.byteSize] at hov hbuf
  have hc0 : m.getMem (regs .x10) = BitVec.ofNat 64 cap := by rw [← hcapW]; simp
  have hp0 : m.getMem (regs .x10 + 8#64) = PW := by rw [← hptrW]
  have hl0 : m.getMem (regs .x10 + 16#64) = BitVec.ofNat 64 cs.length := by rw [← hlenW]
  -- the prologue's memory
  have hsp80 : (top + 0xffffffffffffffb0#64).toNat = top.toNat - 80 := toNat_neg (by decide) (by omega)
  have ht80 : 80 ≤ top.toNat := by omega
  have hbelow : ∀ w : Word, w.toNat < env.stackLimit.toNat → (pro m top regs).getMem w = m.getMem w :=
    fun w hw => pro_keep ht80 (.inr (by omega))
  have hFr : FrameW (Wr env top live own) m (pro m top regs) := fun w hw => pro_keep ht80 (by
    by_contra hc
    exact hw (Or.inl ⟨by omega, by omega⟩))
  have hSt : env.Static (pro m top regs) := env.static_frame m _ (fun w _ h2 => hbelow w (by omega)) hst
  have hcd : (pro m top regs).code = m.code := by simp only [pro, MachineState.code_setMem]
  obtain ⟨h, hat, hown', -⟩ := hH
  have hat' := allocAt_above hat hbelow
  have hkp0 : ∀ c ∈ live, ∀ a : Word, c.Mem a.toNat → (pro m top regs).getMem a = m.getMem a := fun c hc a ha => by
    have hk := hat.1.2.2.1.block c hc
    have := hat.1.2.1
    simp only [Hole.Mem, Hole.stop] at ha hk
    exact hbelow a (by omega)
  have hperm : (buf ++ ebs.flatten).Perm (ebs.flatten ++ buf) := List.perm_append_comm
  have hHS0 : HS env live own m (pro m top regs) (ebs.flatten ++ buf) (live.diff (buf ++ ebs.flatten)) :=
    ⟨h, live, hat', hperm.nodup_iff.1 hnd, fun c hc => ⟨hown' c (hown c (hperm.mem_iff.2 hc)),
      hown c (hperm.mem_iff.2 hc)⟩, (List.Perm.diff_left live hperm).symm, fun c hc _ => hc, hkp0⟩
  -- the vector's header, kept by the frees
  have hcapM : ∀ (M : MachineState) (lv rem : List Hole), FrameW (Wr env top live own) m M →
      lv.diff rem = live.diff (buf ++ ebs.flatten) →
      (∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m.getMem a) →
      M.getMem (regs .x10) = BitVec.ofNat 64 cap := fun M lv rem hF hd hkp => by
    rw [hdr_keptN hlive hhdr hF hd hkp (by omega) (by omega) le_rfl (by omega), hc0]
  have hw0 : inWindow (regs .x10) 8 = true := by rw [inWindow_iff]; omega
  have hov80 : 80 * cap < 2 ^ 64 := by omega
  have hbB : (cap = 0 ∧ buf = []) ∨ (cap ≠ 0 ∧ buf = [⟨PW.toNat, alignSize (80 * cap)⟩]) := by
    rcases hbuf with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, ha, hs⟩
    · exact .inl ⟨by omega, rfl⟩
    · refine .inr ⟨by omega, ?_⟩
      cases b; simp only at ha hs; subst ha hs; rfl
  have hout : ∀ r M, St env top live own m (pro m top regs) regs PW r M →
      HS env live own m M buf (live.diff (buf ++ ebs.flatten)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 156, ret, top⟩ :: rest, r, M⟩ := fun r M hS hHS => by
    obtain ⟨_, lv, -, -, -, hd, -, hkp⟩ := id hHS
    exact outer F hS (hcapM M lv buf hS.2.2.1 hd hkp) hw0 hhdr.1 hcl hov80 hbB hHS
      fun r' M' hS' hHS' => hepi _ PW r' M' (hra ▸ pro_slots) hS' hHS'
  rv_introT hsp
  rv_symT hp stop [76, 156] with [hL, hA]
  repeat (on_goal 1 => dg_nc hW)
  · -- no claims: the outer buffer
    have hl : cs = [] := by
      rw [hl0] at hc
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact List.eq_nil_of_length_eq_zero (by simpa using this)
    subst hl
    have he : ebs = [] := List.eq_nil_of_length_eq_zero (by simpa using hebs)
    subst he
    rw [hp0, hA]
    simp only [List.flatten_nil, List.append_nil, List.nil_append] at hHS0
    exact hout _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, hFr, hSt, hcd⟩
      (by simp only [List.flatten_nil, List.append_nil]; exact hHS0)
  · -- the claims
    have hn : cs.length ≠ 0 := fun h0 => hc (by rw [hl0, h0])
    have hc0' : cap ≠ 0 := by omega
    have hbuf1 : buf = [⟨PW.toNat, alignSize (80 * cap)⟩] := by
      rcases hbB with ⟨h, -⟩ | ⟨-, h⟩; exact absurd h hc0'; exact h
    subst hbuf1
    have hBb := hs_block hae hHS0 (b := ⟨PW.toNat, alignSize (80 * cap)⟩) (by simp)
    simp only at hBb
    have hal80 := le_alignSize (80 * cap)
    have hel' : ∀ j (hj : j < ebs.length), ElOk m (PW.toNat + 80 * j) ebs[j] := fun j hj => by
      have hPj : PW.toNat + 80 * j + 80 ≤ 0x78000000 := by have := hBb.2.1; omega
      have hx : (PW + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * j)).toNat = PW.toNat + 80 * j :=
        toNat_addc (n := PW.toNat) (o := 80 * j) rfl (by omega)
      have h0 : (PW + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * j) + BitVec.ofNat 64 0).toNat =
          PW.toNat + 80 * j := by rw [toNat_addc hx (o := 0) (by omega)]; rfl
      exact elOk_of (hel j (by omega) hj).1 h0 (by omega)
    rw [hp0, hA, hl0]
    have hP8 : PW.toNat % 8 = 0 := hBb.2.2.2
    have hBs : PW.toNat + 80 * cs.length ≤ PW.toNat + alignSize (80 * cap) := by omega
    have hov' : PW.toNat + 80 * cs.length < 2 ^ 64 := by omega
    have hHS1 : HS env live own m (pro m top regs) ((ebs.drop 0).flatten ++ [⟨PW.toNat, alignSize (80 * cap)⟩])
        (live.diff ([⟨PW.toNat, alignSize (80 * cap)⟩] ++ ebs.flatten)) := by
      simp only [List.drop_zero]; exact hHS0
    refine loop F hel' hebs hP8 le_rfl hBs hov' (fun r' M' hS' hHS' => hout r' M' hS' hHS') cs.length 0 _ _
      (Nat.zero_add _) (Nat.pos_of_ne_zero hn) ?_ ⟨rfl, rfl, rfl, ?_, ?_⟩ hHS1
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, hFr, hSt, hcd⟩
    · simp only [Tactic.rf_get_x23]; omega
    · simp only [Tactic.rf_get_x21]
      rw [BitVec.toNat_add, sh64 (n := cs.length) (toNat_ofNat_lt (by omega)) (by omega)]
      omega

end Rv64mc.ProofF.Drop.StackClaims

/-- info: 'Rv64mc.ProofF.Drop.StackClaims.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Drop.StackClaims.total
