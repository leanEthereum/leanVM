/-
  Rv64mcFaithful.ProofF.Runtime.DropGlueRingWeight.DropGlueRingWeight

  **`drop_glue::<RingWeight>` meets `RingWeightDropC`** (wave T4), over any program holding its template, on the
  image's allocator, from `HoleList::deallocate`'s contract (`DeallocSpecTC`) as a hypothesis.

  The template is `drop_glue::<keccak::Claim>`'s up to its second free site (`Drop/DropGlueClaim.lean`): a prologue,
  then two free sites, one per `Vec<E>` of the weight (`point` at offset 0, label 5; `coefficients` at offset 24,
  label 18), each skipping a zero capacity and otherwise calling `deallocate(ALLOCATOR + 8, ptr, 8, cap << 4)` and
  subtracting the size returned from `used`; then the epilogue (label 29). The proof is the claim's, its site lemmas
  (`Claim.site_gen`, `Claim.hdr_keptN`, `Claim.vec_site`) and its state between the sites (`Claim.St`,
  `Claim.Slots`, `Shared.HS`) imported, with the third site dropped. The run never stops (`run`); `total` is its
  `ContractTH` form.

  ## Main results

  * `run`: the drop never stops and frees `bp ++ bc`
  * `total`: `RingWeightDropC`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.VecRuntime
import Rv64mcFaithful.ProofF.Drop.DropGlueClaim
import Rv64mc.GenF.Tmpl.Core.Ptr.DropGlueRingWeight

namespace Rv64mc.ProofF.Runtime.DropGlueRingWeight

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.BytecodeNew.Front (toNat_ofNat_lt)
open Rv64mc.ProofF.Drop.VecVecForm (DropPost allocAt_above toNat_addc ne_of_toNat_ne)
open Rv64mc.ProofF.Drop.Claim (HdrAtN site_gen hdr_keptN vec_site shl4 St Slots)
open Rv64mc.ProofF.Shared (Wr HS hs_post free_contract freePre_intro EVecAtH RingWeightAtH RingWeightDropC)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Core.Ptr.DropGlueRingWeight.Link} {needD : Nat}

set_option rv_sym.heap true in
/-- **`drop_glue::<RingWeight>` never stops**, over any program holding its template, on the image's allocator, from
`deallocate`'s contract with `needD` bytes of stack: it returns with `bp ++ bc` freed. -/
theorem run (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (GenF.Core.Ptr.DropGlueRingWeight.tmpl L))
    (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hD : DeallocSpecTC env p L.deallocate.idx needD) (pt cs : List (Word × Word)) (bp bc live own : List Hole)
    (τ : Nat) :
    HoldsTH env p i (32 + needD)
      (fun regs m => (RingWeightAtH m (regs .x10) pt cs bp bc ∧
        HdrAtN live (bp ++ bc) (regs .x2) (regs .x10).toNat GenF.Layouts.RingWeight.byteSize ∧
        (bp ++ bc).Nodup ∧ ∀ b ∈ bp ++ bc, b ∈ own) ∧ HeapPre env.alloc live own τ m)
      (fun _ _ _ m' => HeapPost env.alloc live own τ 0 (DropPost live (bp ++ bc)) m')
      (HeapW env live own fun _ _ _ => False) := by
  intro Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  have hlive : live.Nodup := by obtain ⟨_, hat, -⟩ := hH; exact canon_nodup hat.1.2.2.1
  have hlim := hW.stackLimit_ge
  have hlay := env.layout
  have hsst := env.stat_le_stack
  have hepi : ∀ M1 r M, Slots top ret regs M1 → St env top live own m M1 regs r M →
      HS env live own m M [] (live.diff (bp ++ bc)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, r, M⟩ := by
    intro M1 r M hsl hX hHS
    obtain ⟨hR, hfr, hF, hS, hcode⟩ := hX
    rv_introT hR
    rv_symT hp
    · exact fun a ha => hF a (by unfold HeapW at ha; rw [hsp] at ha; exact ha)
    · exact hS
    · exact hs_post hlive hHS
  obtain ⟨⟨hvm, hvc⟩, hhdr, hnd, hown⟩ := hP
  have hroom : env.stackLimit.toNat + 32 + needD ≤ top.toNat := by omega
  have hsp32 : (top + 0xffffffffffffffe0#64).toNat = top.toNat - 32 := toNat_neg (by decide) (by omega)
  rw [hsp] at hhdr
  replace hhdr : HdrAtN live (bp ++ bc) top (regs .x10).toNat 48 := hhdr
  have hloc : top.toNat ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 48 ≤ 0x78000000 := by
    rcases hhdr.2 with h | ⟨b, hb, -, h1, h2⟩
    · exact .inl h.1
    · obtain ⟨_, hat, -⟩ := hH
      have hk := hat.1.2.2.1.block b hb
      have e2 := hat.1.2.1
      rw [hae] at e2
      simp only [AllocEnv.image, Hole.stop] at e2 hk h2
      exact .inr (by omega)
  have hHd : (0x10000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 48 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 48 ≤ 0xc0000000) := by
    rcases hhdr.2 with h | ⟨b, hb, -, h1, h2⟩
    · exact .inr ⟨by omega, h.2⟩
    · obtain ⟨_, hat, -⟩ := hH
      have hk := hat.1.2.2.1.block b hb
      have e1 := hat.1.1
      have e2 := hat.1.2.1
      rw [hae] at e1 e2
      simp only [AllocEnv.image, Hole.stop] at e1 e2 hk h2
      exact .inl ⟨by omega, by omega⟩
  have hwin : ∀ o, o + 8 ≤ 48 → inWindow (regs .x10 + BitVec.ofNat 64 o) 8 = true := fun o ho => by
    rw [inWindow_iff, toNat_addc rfl (by omega)]; omega
  -- the weight's words are kept by the frees
  have hkept : ∀ (M : MachineState) (lv rem : List Hole), FrameW (Wr env top live own) m M →
      lv.diff rem = live.diff (bp ++ bc) → (∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m.getMem a) →
      ∀ o, o + 8 ≤ 48 → M.getMem (regs .x10 + BitVec.ofNat 64 o) = m.getMem (regs .x10 + BitVec.ofNat 64 o) :=
    fun M lv rem hF hd hkp o ho => by
      have hlim' : env.alloc.top ≤ top.toNat := by omega
      exact hdr_keptN hlive hhdr hF hd hkp hlim' (by omega) (by rw [toNat_addc rfl (by omega)]; omega)
        (by rw [toNat_addc rfl (by omega)]; omega)
  -- the second site: the coefficients
  have hs2 : ∀ M1 r M, Slots top ret regs M1 → St env top live own m M1 regs r M →
      HS env live own m M bc (live.diff (bp ++ bc)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, r, M⟩ := by
    intro M1 r M hsl hX hHS
    obtain ⟨hR, hfr, hF, hS, hcode⟩ := hX
    obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
    obtain ⟨cp, pq, hcp, hpq, hcpl, hovp, hbp⟩ := vec_site hvc
    have hc24 : M.getMem (regs .x10 + 24#64) = BitVec.ofNat 64 cp := by
      rw [hkept M lv bc hF hd hkp 24 (by omega), ← hcp, BitVec.add_zero]
    have hp32 : M.getMem (regs .x10 + 32#64) = pq := by
      rw [hkept M lv bc hF hd hkp 32 (by omega)]
      rw [← hpq, BitVec.add_assoc]; rfl
    rv_introT hR
    rv_symT hp stop [58] with [hL, hA] using [free_contract hae hD h lv ⟨pq.toNat, alignSize (16 * cp)⟩]
    · -- no buffer
      have h0 : cp = 0 := by
        rw [hc24] at hc
        have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcpl] at this
        simpa using this
      have hb0 : bc = [] := by rcases hbp with ⟨-, h⟩ | ⟨h, -⟩; exact h; omega
      subst hb0
      exact hepi M1 _ M hsl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hS, hcode⟩
        hHS
    · exact hS
    all_goals
      have hne : cp ≠ 0 := fun h0 => hc (by rw [hc24, h0])
      have hb1 : bc = [⟨pq.toNat, alignSize (16 * cp)⟩] := by
        rcases hbp with ⟨h, -⟩ | ⟨-, h⟩; exact absurd h hne; exact h
      subst hb1
      have hbl := (hin _ (List.mem_cons_self ..)).1
      have h13 : alignSize (M.getMem (regs .x10 + 24#64) <<< 4).toNat = alignSize (16 * cp) := by
        rw [shl4 (n := cp) (by rw [hc24, toNat_ofNat_lt hcpl]) (by omega)]
      have h11 : (M.getMem (regs .x10 + 32#64)).toNat = pq.toNat := by rw [hp32]
    · exact freePre_intro hat hbl rfl h11 rfl h13
    · exact (hW.callee (top' := top + 0xffffffffffffffe0#64)
        (by rw [hsp32]; omega)).after hcode
    · exact (hW.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
    · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen hae hroom hfr hF hcode hat hn hin hd hlo hkp
        (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp32)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
      exact hepi M1 _ _ hsl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩
        hHS'
  -- the prologue and the first site: the point
  obtain ⟨h, hat, hown', -⟩ := hH
  obtain ⟨cm, pm, hcm, hpm, hcml, hovm, hbm⟩ := vec_site hvm
  have hsp8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg (by decide) (by omega)
  have hsp16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg (by decide) (by omega)
  have hsp24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg (by decide) (by omega)
  have hpro : ∀ w : Word, (top.toNat ≤ w.toNat ∨ w.toNat < top.toNat - 32) →
      (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).getMem w = m.getMem w := fun w hw => by
    rw [MachineState.getMem_setMem_ne (ne_of_toNat_ne (by rw [hsp24]; omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat_ne (by rw [hsp16]; omega)),
      MachineState.getMem_setMem_ne (ne_of_toNat_ne (by rw [hsp8]; omega))]
  have hsl : Slots top ret regs (((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) := by
    refine ⟨?_, ?_, ?_⟩ <;>
    simp (disch := (apply ne_of_toNat_ne; simp only [hsp8, hsp16, hsp24]; omega)) only
      [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]
  have hFr : FrameW (Wr env top live own) m (((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) :=
    fun w hw => hpro w (by
      by_contra hc
      exact hw (Or.inl ⟨by omega, by omega⟩))
  have hbelow : ∀ w : Word, w.toNat < env.stackLimit.toNat →
      (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).getMem w = m.getMem w :=
    fun w hw => hpro w (.inr (by omega))
  have hSt : env.Static (((m.setMem (top + 18446744073709551608#64) ret).setMem
      (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)) :=
    env.static_frame m _ (fun w _ h2 => hbelow w (by omega)) hst
  have hat' := allocAt_above hat hbelow
  have hcd : (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
      (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).code = m.code := by
    simp only [MachineState.code_setMem]
  have hkp0 : ∀ c ∈ live, ∀ a : Word, c.Mem a.toNat →
      (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).getMem a = m.getMem a := fun c hc a ha => by
    have hk := hat.1.2.2.1.block c hc
    have := hat.1.2.1
    simp only [Hole.Mem, Hole.stop] at ha hk
    exact hbelow a (by omega)
  have hin0 : ∀ c ∈ bp ++ bc, c ∈ live ∧ c ∈ own := fun c hc => ⟨hown' c (hown c hc), hown c hc⟩
  have hcm' : m.getMem (regs .x10) = BitVec.ofNat 64 cm := by rw [← hcm]; simp
  have hpm' : m.getMem (regs .x10 + 8#64) = pm := by rw [← hpm]; simp
  have hR := And.intro hsp hra
  rv_introT hR
  rv_symT hp stop [36] with [hL, hA] using [free_contract hae hD h live ⟨pm.toNat, alignSize (16 * cm)⟩]
  repeat (on_goal 1 => dg_nc hW)
  · -- no buffer
    have h0 : cm = 0 := by
      rw [hcm'] at hc
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcml] at this
      simpa using this
    have hb0 : bp = [] := by rcases hbm with ⟨-, h⟩ | ⟨h, -⟩; exact h; omega
    subst hb0
    exact hs2 _ _ _ hsl ⟨⟨rfl, rfl, hA, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, hFr,
      hSt, hcd⟩ ⟨h, live, hat', by simpa using hnd, by simpa using hin0, by simp, fun c hc _ => hc, hkp0⟩
  · exact hSt
  all_goals
    have hne : cm ≠ 0 := fun h0 => hc (by rw [hcm', h0])
    have hb1 : bp = [⟨pm.toNat, alignSize (16 * cm)⟩] := by
      rcases hbm with ⟨h, -⟩ | ⟨-, h⟩; exact absurd h hne; exact h
    subst hb1
    have hbl : (⟨pm.toNat, alignSize (16 * cm)⟩ : Hole) ∈ live := hown' _ (hown _ (by simp))
    have h13 : alignSize (m.getMem (regs .x10) <<< 4).toNat = alignSize (16 * cm) := by
      rw [shl4 (n := cm) (by rw [hcm', toNat_ofNat_lt hcml]) (by omega)]
    have h11 : (m.getMem (regs .x10 + 8#64)).toNat = pm.toNat := by rw [hpm']
  · exact freePre_intro hat' hbl (by rw [hA]; rfl) h11 rfl h13
  · exact (hW.callee (top' := top + 0xffffffffffffffe0#64) (by rw [hsp32]; omega)).after hcd
  · rw [hA]; exact (hW.after (by rw [‹m1.code = _›, hcd])).noCodeAt (by decide) (by decide)
  · simp only [List.singleton_append] at hin0 hnd
    obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen hae hroom (M1 := (((m.setMem (top + 18446744073709551608#64)
        ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)))
        (fun _ _ _ => rfl) hFr hcd hat' hnd hin0 rfl (fun c hc _ => hc) hkp0
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp32)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [hA]; rfl)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    rw [hA]
    exact hs2 _ _ _ hsl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩ hHS'

/-- **`drop_glue::<RingWeight>` meets `RingWeightDropC`**, with its 32 bytes of frame above `deallocate`'s
`needD`: `run` never stops, so the contract's stop is never taken. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (GenF.Core.Ptr.DropGlueRingWeight.tmpl L))
    (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hD : DeallocSpecTC env p L.deallocate.idx needD) : RingWeightDropC env p i (32 + needD) :=
  fun pt cs bp bc live own τ => (run hae hp hL hA hD pt cs bp bc live own τ).mono_stop fun _ _ _ _ _ hs => hs.elim

end Rv64mc.ProofF.Runtime.DropGlueRingWeight

/-- info: 'Rv64mc.ProofF.Runtime.DropGlueRingWeight.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Runtime.DropGlueRingWeight.total
