/-
  Rv64mcFaithful.ProofF.Drop.DropGlueLayout

  **`drop_glue::<Layout>` is total** (`DropLayoutSpecT`, `DropGlueLayoutDefs.lean`) over any program holding its
  template, from the contracts of `HoleList::deallocate` (`DeallocSpecTC`), `drop_glue::<Vec<Vec<Form>>>`
  (`DropSpecT`) and `drop_glue::<Vec<BusBlock>>` (`DropBBSpecT`) as hypotheses, at one stack need `needC`.

  The proof: the prologue (labels 0 to 20) into the tables' loop (`lt_loop`, `DropGlueLayout/Loop.lean`) or, with no
  table, straight to the tail; the tail (`DropGlueLayout/Tail.lean`: the tables' buffer, the three bus sides, the
  placements' and the heights' buffers); the epilogue (label 87), whose return gives `HeapPost` by `hs_post`. The
  prologue's stores lie in the frame, above every block in use, so the heap's state at the entry is `hs_init`'s.

  ## Main definitions

  * `lpro`

  ## Main results

  * `layout_total`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueLayout.Tail

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared (Wr hs_post hs_block le_alignSize)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Core.Ptr.DropGlueLayout.Link} {needC : Nat}

/-- The memory after the prologue: the saved registers. -/
def lpro (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).setMem
    (top + 18446744073709551560#64) (regs .x21)

/-- **The prologue's slots** read back the saved registers. -/
theorem lpro_slots {m : MachineState} {top ret : Word} {regs : Reg → Word} :
    (lpro m top ret regs).getMem (top + 18446744073709551608#64) = ret ∧
      (lpro m top ret regs).getMem (top + 18446744073709551600#64) = regs .x8 ∧
      (lpro m top ret regs).getMem (top + 18446744073709551592#64) = regs .x9 ∧
      (lpro m top ret regs).getMem (top + 18446744073709551584#64) = regs .x18 ∧
      (lpro m top ret regs).getMem (top + 18446744073709551576#64) = regs .x19 ∧
      (lpro m top ret regs).getMem (top + 18446744073709551568#64) = regs .x20 ∧
      (lpro m top ret regs).getMem (top + 18446744073709551560#64) = regs .x21 := by
  unfold lpro
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp (disch := (apply ne_of_toNat_ne; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]; omega)) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne]

/-- info: 'Rv64mc.ProofF.Drop.VecVecForm.lpro_slots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lpro_slots

set_option rv_sym.heap true in
/-- **The epilogue** (label 87): with every block freed, the return gives `DropLayoutSpecT`'s post, the frame's
slots `M1` holding the saved registers. -/
theorem layout_epi {top : Word} {m : MachineState} (F : LFx env p i L needC top m) {live own : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {regs : Reg → Word} (hlive : live.Nodup)
    (hsp : regs .x2 = top)
    (hk : ∀ r' m', HoldsTH.post env
      (fun regs m _ m' => HeapPost env.alloc live own τ 0 (DropPost live (layoutB m (regs .x10).toNat)) m')
      (HeapW env live own fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) {Pw : Word} {M1 : MachineState}
    (hsl : M1.getMem (top + 18446744073709551608#64) = ret ∧
      M1.getMem (top + 18446744073709551600#64) = regs .x8 ∧ M1.getMem (top + 18446744073709551592#64) = regs .x9 ∧
      M1.getMem (top + 18446744073709551584#64) = regs .x18 ∧
      M1.getMem (top + 18446744073709551576#64) = regs .x19 ∧
      M1.getMem (top + 18446744073709551568#64) = regs .x20 ∧
      M1.getMem (top + 18446744073709551560#64) = regs .x21) :
    ∀ r M, LT env top live own m M1 (regs .x10) Pw regs [] r M → LAt p i Q ret top rest 174 r M := by
  have hp := F.hp
  intro r M hX
  obtain ⟨⟨h2, h20, -, -, ⟨k22, k23, k24, k25, k26, k27⟩, hfr, hF, hS, hcode⟩, hHS⟩ := hX
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hsl
  have hR := And.intro h2 h20
  have hroom := F.room
  have hlim := F.win.stackLimit_ge
  unfold LAt
  rv_introT hR
  rv_symT hp
  · exact fun a ha => hF a (by unfold HeapW at ha; rw [hsp] at ha; exact ha)
  · exact hS
  · exact hs_post hlive hHS

set_option rv_sym.heap true in
/-- **`drop_glue::<Layout>` is total**, over any program holding its template, on the image's allocator, from its
callees' contracts with `needC` bytes of stack. -/
theorem layout_total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (GenF.Core.Ptr.DropGlueLayout.tmpl L))
    (hL : L.WF p) (hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64)
    (hD : DeallocSpecTC env p L.deallocate.idx needC) (hVV : DropSpecT env p L.dropGlueVecVecForm.idx needC)
    (hBB : DropBBSpecT env p L.dropGlueVecBusBlock.idx needC) :
    DropLayoutSpecT env p i (64 + needC) := by
  intro live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  have F : LFx env p i L needC top m := ⟨hp, hL, hD, hVV, hBB, hae, by omega, hal, hW⟩
  have hlive : live.Nodup := by obtain ⟨_, hat, -⟩ := hH; exact canon_nodup hat.1.2.2.1
  have hlim := hW.stackLimit_ge
  have hlay := env.layout
  have hsst := env.stat_le_stack
  have hHd : (top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 192 ≤ 0xc0000000) ∨
      (0x20000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 192 ≤ 0x78000000) := by
    rcases hP.1.2 with h | ⟨b, hb, -, h1, h2⟩
    · rw [hsp] at h; exact .inl h
    · obtain ⟨_, hat, -⟩ := hH
      have hk := hat.1.2.2.1.block b hb
      have e1 := hat.1.1
      have e2 := hat.1.2.1
      rw [hae] at e1 e2
      simp only [AllocEnv.image, Hole.stop] at e1 e2 hk h2
      exact .inr ⟨by omega, by omega⟩
  have h8 : regs .x10 + 8#64 = BitVec.ofNat 64 ((regs .x10).toNat + 8) := word_eq (toNat_addc rfl (by omega))
  have h16 : regs .x10 + 16#64 = BitVec.ofNat 64 ((regs .x10).toNat + 16) := word_eq (toNat_addc rfl (by omega))
  have G : LG live top m (regs .x10) (m.getMem (regs .x10 + 8#64)) :=
    ⟨hlive, hsp ▸ hP.1, hP.2.1, by rw [h8],
      by rcases hHd with h | h <;> [exact .inr ⟨by omega, h.2⟩; exact .inl h]⟩
  have hFr : True → FrameW (Wr env top live own) m (lpro m top ret regs) := fun _ a ha => by
    have hs : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun h => ha (Or.inl h)
    unfold lpro
    simp (disch := (apply ne_of_toNat_ne; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only
      [MachineState.getMem_setMem_ne]
  have hcd : True → (lpro m top ret regs).code = m.code := fun _ => by simp only [lpro, MachineState.code_setMem]
  have hbelow : True → ∀ a : Word, a.toNat < env.stackLimit.toNat → (lpro m top ret regs).getMem a = m.getMem a :=
    fun _ a ha => by
      unfold lpro
      simp (disch := (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only [getMem_setMem_lt]
  have hSt : True → env.Static (lpro m top ret regs) := fun _ =>
    env.static_frame m _ (fun a _ h2 => hbelow trivial a (by omega)) hst
  have hepi := layout_epi F hlive hsp (Q := Q) (rest := rest) (τ := τ) hk (Pw := m.getMem (regs .x10 + 8#64))
    (lpro_slots (m := m))
  -- the tail
  have htail : ∀ r M, LX env top live own m (lpro m top ret regs) (regs .x10) (m.getMem (regs .x10 + 8#64)) regs
      (oldBlocks (hcap m (regs .x10).toNat) (hptr m (regs .x10).toNat) 80 ++ restB m (regs .x10).toNat)
      (live.diff (layoutB m (regs .x10).toNat)) r M → LAt p i Q ret top rest 82 r M := fun r M hX =>
    lt_tab F G hX fun _ _ h1 => lt_bus1 F G h1 fun _ _ h2 => lt_bus2 F G h2 fun _ _ h3 => lt_bus3 F G h3
      fun _ _ h4 => lt_place F G h4 fun _ _ h5 => lt_heights F G h5 hepi
  have hR := And.intro hsp hra
  have hH' : True → HeapPre env.alloc live own τ m := fun _ => hH
  clear hH
  rv_introT hR
  rv_symT hp stop [58, 82] with [hL, hA]
  repeat (on_goal 1 => dg_nc hW)
  all_goals obtain ⟨h0, hat, hown, -⟩ := hH' trivial
  · -- no table: the tail
    have hl0 : hlen m (regs .x10).toNat = 0 := by
      show (m.getMem (BitVec.ofNat 64 ((regs .x10).toNat + 16))).toNat = 0; rw [← h16, hc]; rfl
    have hB0 : layoutB m (regs .x10).toNat =
        oldBlocks (hcap m (regs .x10).toNat) (hptr m (regs .x10).toNat) 80 ++ restB m (regs .x10).toNat := by
      rw [layoutB_eq]; simp [vecB, hl0, seqB]
    exact htail _ _ ⟨⟨rfl, hA, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, hFr trivial,
      hSt trivial,
      hcd trivial⟩, hs_init hat hown hB0.symm hP.2.2.1 hP.2.2.2 (hbelow trivial)⟩
  · -- the tables' loop
    have hn0 : 0 < hlen m (regs .x10).toNat := by
      have : m.getMem (BitVec.ofNat 64 ((regs .x10).toNat + 16)) ≠ 0#64 := by rw [← h16]; exact hc
      exact Nat.pos_of_ne_zero fun h => this (BitVec.eq_of_toNat_eq h)
    clear hc
    have hok := hP.2.1
    have hok1 := hok.1
    have eOB : oldBlocks (hcap m (regs .x10).toNat) (hptr m (regs .x10).toNat) 80 =
        [⟨hptr m (regs .x10).toNat, alignSize (80 * hcap m (regs .x10).toNat)⟩] := by
      simp [oldBlocks, show hcap m (regs .x10).toNat ≠ 0 by omega]
    have hHS := hs_init (rem := seqB (tableB m) (hptr m (regs .x10).toNat) 80 (hlen m (regs .x10).toNat) ++
        ([⟨hptr m (regs .x10).toNat, alignSize (80 * hcap m (regs .x10).toNat)⟩] ++ restB m (regs .x10).toNat))
      hat hown (by rw [layoutB_eq, vecB, eOB, List.append_assoc]) hP.2.2.1 hP.2.2.2 (hbelow trivial)
    have hOB := hs_block hae hHS (b := ⟨hptr m (regs .x10).toNat, alignSize (80 * hcap m (regs .x10).toNat)⟩)
      (by simp)
    simp only at hOB
    have hal := le_alignSize (80 * hcap m (regs .x10).toNat)
    have hP8 : (m.getMem (regs .x10 + 8#64)).toNat = hptr m (regs .x10).toNat := by rw [h8]; rfl
    have hL16 : (m.getMem (regs .x10 + 16#64)).toNat = hlen m (regs .x10).toNat := by rw [h16]; rfl
    have hlt : hlen m (regs .x10).toNat < 2 ^ 40 := by omega
    refine lt_loop F (M1 := lpro m top ret regs) (hlen m (regs .x10).toNat) (hptr m (regs .x10).toNat) _ _
      ⟨⟨rfl, hA, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl, hFr trivial, hSt trivial,
        hcd trivial⟩,
        by rw [hA]; rfl, ⟨?_, ?_, ?_, List.mem_cons_self .., le_refl _, ?_, hok.2.1⟩, hn0, hHS⟩
      fun r M hX => htail r M (by rw [eOB]; exact hX)
    · show (m.getMem (regs .x10 + 8#64) + 24#64).toNat = _
      rw [BitVec.toNat_add, hP8, BitVec.toNat_ofNat]; omega
    · show (m.getMem (regs .x10 + 8#64) + 24#64 +
        (m.getMem (regs .x10 + 16#64) <<< 6 + m.getMem (regs .x10 + 16#64) <<< 4)).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_add, hP8, BitVec.toNat_ofNat, sh64 (by rw [hL16]; exact hlt), hL16]
      omega
    · omega
    · simp only [Hole.stop]; omega

end Rv64mc.ProofF.Drop.VecVecForm

/--
info: 'Rv64mc.ProofF.Drop.VecVecForm.layout_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.VecVecForm.layout_total
