/-
  Rv64mcFaithful.ProofF.Drop.DropGlueBusLayout

  **`drop_glue::<BusLayout>` is total** (`DropBusLayoutC`, `DropGlueBusDefs.lean`) over any program holding its
  template, from `HoleList::deallocate`'s contract (`DeallocSpecTC`) as a hypothesis.

  The template has no loop: `drop_glue::<keccak::Claim>`'s prologue and its first two free sites, at the same
  offsets (`framework` at label 5, `tables` at label 18), then the epilogue (label 29). It reuses that drop's frame
  state (`Claim.St`, `Claim.Slots`), its free step (`Claim.site_gen`) and its header-keeping lemma
  (`Claim.hdr_keptN`); the blocks are read from the header words (`busLayoutB`), not from a representation.

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueBusDefs
import Rv64mcFaithful.ProofF.Drop.DropGlueClaim
import Rv64mc.GenF.Tmpl.Core.Ptr.DropGlueBusLayout

namespace Rv64mc.ProofF.Drop.Bus

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.BytecodeNew.Front (toNat_ofNat_lt)
open Rv64mc.ProofF.Drop.VecVecForm (allocAt_above toNat_addc word_eq ne_of_toNat_ne hcap hptr)
open Rv64mc.ProofF.Drop.Claim (St Slots site_gen hdr_keptN shl4)
open Rv64mc.ProofF.Shared (Wr HS hs_post freePre_intro free_contract le_alignSize)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Core.Ptr.DropGlueBusLayout.Link} {needD : Nat}

set_option rv_sym.heap true in
/-- **`drop_glue::<BusLayout>` is total**, over any program holding its template, on the image's allocator, from
`deallocate`'s contract with `needD` bytes of stack. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (GenF.Core.Ptr.DropGlueBusLayout.tmpl L))
    (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hD : DeallocSpecTC env p L.deallocate.idx needD) : DropBusLayoutC env p i (32 + needD) := by
  intro live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  have hlive : live.Nodup := by obtain ⟨_, hat, -⟩ := hH; exact canon_nodup hat.1.2.2.1
  have hlim := hW.stackLimit_ge
  have hlay := env.layout
  have hsst := env.stat_le_stack
  obtain ⟨hhdr, hnd, hown⟩ := hP
  have hepi : ∀ M1 r M, Slots top ret regs M1 → St env top live own m M1 regs r M →
      HS env live own m M [] (live.diff (busLayoutB m (regs .x10).toNat)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, r, M⟩ := by
    intro M1 r M hsl hX hHS
    obtain ⟨hR, hfr, hF, hS, hcode⟩ := hX
    rv_introT hR
    rv_symT hp
    · exact fun a ha => hF a (by unfold HeapW at ha; rw [hsp] at ha; exact ha)
    · exact hS
    · exact hs_post hlive hHS
  have hroom : env.stackLimit.toNat + 32 + needD ≤ top.toNat := by omega
  have hsp32 : (top + 0xffffffffffffffe0#64).toNat = top.toNat - 32 := toNat_neg (by decide) (by omega)
  rw [hsp] at hhdr
  replace hhdr : Claim.HdrAtN live (busLayoutB m (regs .x10).toNat) top (regs .x10).toNat 56 := hhdr
  have hHd : (0x10000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 56 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 56 ≤ 0xc0000000) := by
    rcases hhdr.2 with h | ⟨b, hb, -, h1, h2⟩
    · exact .inr ⟨by omega, h.2⟩
    · obtain ⟨_, hat, -⟩ := hH
      have hk := hat.1.2.2.1.block b hb
      have e1 := hat.1.1
      have e2 := hat.1.2.1
      rw [hae] at e1 e2
      simp only [AllocEnv.image, Hole.stop] at e1 e2 hk h2
      exact .inl ⟨by omega, by omega⟩
  have hwin : ∀ o, o + 8 ≤ 56 → inWindow (regs .x10 + BitVec.ofNat 64 o) 8 = true := fun o ho => by
    rw [inWindow_iff, toNat_addc rfl (by omega)]; omega
  have hkept : ∀ (M : MachineState) (lv rem : List Hole), FrameW (Wr env top live own) m M →
      lv.diff rem = live.diff (busLayoutB m (regs .x10).toNat) →
      (∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m.getMem a) →
      ∀ o, o + 8 ≤ 56 → M.getMem (regs .x10 + BitVec.ofNat 64 o) = m.getMem (regs .x10 + BitVec.ofNat 64 o) :=
    fun M lv rem hF hd hkp o ho => by
      have hlim' : env.alloc.top ≤ top.toNat := by omega
      exact hdr_keptN hlive hhdr hF hd hkp hlim' (by omega) (by rw [toNat_addc rfl (by omega)]; omega)
        (by rw [toNat_addc rfl (by omega)]; omega)
  -- the two buffers, as the words the code reads
  have hcFw : (m.getMem (regs .x10)).toNat = hcap m (regs .x10).toNat := by
    show _ = (m.getMem (BitVec.ofNat 64 _)).toNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpFw : (m.getMem (regs .x10 + 8#64)).toNat = hptr m (regs .x10).toNat := by
    show _ = (m.getMem (BitVec.ofNat 64 (_ + 8))).toNat; rw [← word_eq (toNat_addc rfl (by omega))]
  have hcTw : (m.getMem (regs .x10 + 24#64)).toNat = hcap m ((regs .x10).toNat + 24) := by
    show _ = (m.getMem (BitVec.ofNat 64 (_ + 24))).toNat; rw [← word_eq (toNat_addc rfl (by omega))]
  have hpTw : (m.getMem (regs .x10 + 32#64)).toNat = hptr m ((regs .x10).toNat + 24) := by
    show _ = (m.getMem (BitVec.ofNat 64 ((regs .x10).toNat + 32))).toNat
    rw [← word_eq (toNat_addc rfl (by omega))]
  obtain ⟨cF, hcF⟩ : ∃ c, hcap m (regs .x10).toNat = c := ⟨_, rfl⟩
  obtain ⟨pF, hpF⟩ : ∃ c, hptr m (regs .x10).toNat = c := ⟨_, rfl⟩
  obtain ⟨cT, hcT⟩ : ∃ c, hcap m ((regs .x10).toNat + 24) = c := ⟨_, rfl⟩
  obtain ⟨pT, hpT⟩ : ∃ c, hptr m ((regs .x10).toNat + 24) = c := ⟨_, rfl⟩
  rw [hcF] at hcFw; rw [hpF] at hpFw; rw [hcT] at hcTw; rw [hpT] at hpTw
  have hBe : busLayoutB m (regs .x10).toNat = oldBlocks cF pF 16 ++ oldBlocks cT pT 16 := by
    rw [← hcF, ← hpF, ← hcT, ← hpT]; rfl
  rw [hBe] at hnd hown
  have hs2 : ∀ M1 r M, Slots top ret regs M1 → St env top live own m M1 regs r M →
      HS env live own m M (oldBlocks cT pT 16) (live.diff (busLayoutB m (regs .x10).toNat)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, ret, top⟩ :: rest, r, M⟩ := by
    intro M1 r M hsl hX hHS
    obtain ⟨hR, hfr, hF, hS, hcode⟩ := hX
    obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
    have hc24 : (M.getMem (regs .x10 + 24#64)).toNat = cT := by
      rw [hkept M lv (oldBlocks cT pT 16) hF hd hkp 24 (by omega)]; exact hcTw
    have hp32 : (M.getMem (regs .x10 + 32#64)).toNat = pT := by
      rw [hkept M lv (oldBlocks cT pT 16) hF hd hkp 32 (by omega)]; exact hpTw
    rv_introT hR
    rv_symT hp stop [58] with [hL, hA] using [free_contract hae hD h lv ⟨pT, alignSize (16 * cT)⟩]
    · -- no buffer
      have h0 : cT = 0 := by rw [← hc24, hc]; rfl
      rw [show oldBlocks cT pT 16 = [] by simp [oldBlocks, h0]] at hHS
      exact hepi M1 _ M hsl
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr, hF, hS, hcode⟩
        hHS
    · exact hS
    all_goals
      have hne : cT ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hc24, h0]; rfl))
      rw [show oldBlocks cT pT 16 = [⟨pT, alignSize (16 * cT)⟩] by simp [oldBlocks, hne]] at hn hin hd
      have hbl := (hin _ (List.mem_cons_self ..)).1
      have hbk := hat.1.2.2.1.block _ hbl
      have hbt := hat.1.2.1
      rw [hae] at hbt
      simp only [AllocEnv.image, Hole.stop] at hbk hbt
      have hsz := le_alignSize (16 * cT)
      have h13 : alignSize (M.getMem (regs .x10 + 24#64) <<< 4).toNat = alignSize (16 * cT) := by
        rw [shl4 hc24 (by omega)]
    · exact freePre_intro hat hbl rfl hp32 rfl h13
    · exact (hW.callee (top' := top + 0xffffffffffffffe0#64)
        (by rw [hsp32]; omega)).after hcode
    · exact (hW.after (by rw [‹m1.code = M.code›, hcode])).noCodeAt (by decide) (by decide)
    · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen hae hroom hfr hF hcode hat hn hin hd hlo hkp
        (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp32)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hp32)
        (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
      exact hepi M1 _ _ hsl
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩
        hHS'
  -- the prologue and the first site
  obtain ⟨h, hat, hown', -⟩ := hH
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
  have hin0 : ∀ c ∈ oldBlocks cF pF 16 ++ oldBlocks cT pT 16, c ∈ live ∧ c ∈ own := fun c hc =>
    ⟨hown' c (hown c hc), hown c hc⟩
  have hloc : top.toNat ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 56 ≤ 0x78000000 := by
    rcases hhdr.2 with h | ⟨b, hb, -, h1, h2⟩
    · exact .inl h.1
    · have hk := hat.1.2.2.1.block b hb
      have e2 := hat.1.2.1
      rw [hae] at e2
      simp only [AllocEnv.image, Hole.stop] at e2 hk h2
      exact .inr (by omega)
  have hm0 : ∀ o, o + 8 ≤ 56 → (((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).getMem (regs .x10 + BitVec.ofNat 64 o) =
      m.getMem (regs .x10 + BitVec.ofNat 64 o) := fun o ho =>
    hpro _ (by rw [toNat_addc rfl (by omega)]; omega)
  have hr0 : (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).getMem (regs .x10) =
      m.getMem (regs .x10) := by simpa using hm0 0 (by omega)
  have hr8 : (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).getMem (regs .x10 + 8#64) =
      m.getMem (regs .x10 + 8#64) := hm0 8 (by omega)
  have hR := And.intro hsp hra
  rv_introT hR
  rv_symT hp stop [36] with [hL, hA] using [free_contract hae hD h live ⟨pF, alignSize (16 * cF)⟩]
  repeat (on_goal 1 => dg_nc hW)
  · -- no buffer
    have h0 : cF = 0 := by rw [← hcFw, hc]; rfl
    rw [show oldBlocks cF pF 16 = [] by simp [oldBlocks, h0], List.nil_append] at hnd hin0
    exact hs2 _ _ _ hsl ⟨⟨rfl, rfl, hA, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, hFr,
      hSt, hcd⟩ ⟨h, live, hat', hnd, hin0,
      by rw [hBe, show oldBlocks cF pF 16 = [] by simp [oldBlocks, h0], List.nil_append], fun c hc _ => hc, hkp0⟩
  · exact hSt
  all_goals
    have hne : cF ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hcFw, h0]; rfl))
    have hF1 : oldBlocks cF pF 16 = [⟨pF, alignSize (16 * cF)⟩] := by simp [oldBlocks, hne]
    have hd0 : live.diff (⟨pF, alignSize (16 * cF)⟩ :: oldBlocks cT pT 16) =
        live.diff (busLayoutB m (regs .x10).toNat) := by rw [hBe, hF1]; rfl
    rw [hF1, List.singleton_append] at hnd hin0
    have hbl : (⟨pF, alignSize (16 * cF)⟩ : Hole) ∈ live := (hin0 _ (List.mem_cons_self ..)).1
    have hbk := hat.1.2.2.1.block _ hbl
    have hbt := hat.1.2.1
    rw [hae] at hbt
    simp only [AllocEnv.image, Hole.stop] at hbk hbt
    have hsz := le_alignSize (16 * cF)
    have h13 : alignSize (m.getMem (regs .x10) <<< 4).toNat = alignSize (16 * cF) := by
      rw [shl4 hcFw (by omega)]
    have h11 : (m.getMem (regs .x10 + 8#64)).toNat = pF := hpFw
  · exact freePre_intro hat' hbl (by rw [hA]; rfl) h11 rfl h13
  · exact (hW.callee (top' := top + 0xffffffffffffffe0#64) (by rw [hsp32]; omega)).after hcd
  · rw [hA]; exact (hW.after (by rw [‹m1.code = _›, hcd])).noCodeAt (by decide) (by decide)
  · obtain ⟨hfr', hF', hS', hc', hHS'⟩ := site_gen hae hroom
        (M1 := (((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
        (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)))
        (fun _ _ _ => rfl) hFr hcd hat' hnd hin0 hd0 (fun c hc _ => hc) hkp0
      (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15) (hc1 := hret1_17)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2]; exact hsp32)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10]; rw [hA]; rfl)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    rw [hA]
    exact hs2 _ _ _ hsl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hfr', hF', hS', hc'⟩
      hHS'

end Rv64mc.ProofF.Drop.Bus

/-- info: 'Rv64mc.ProofF.Drop.Bus.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Drop.Bus.total
