/-
  Rv64mcFaithful.ProofF.Keccak.Open.PFill

  **The equalities' fill loop of `keccak::open`** (`FillGoal`, labels 65 to 68): one `None` tag stored into the
  equalities' block, then the next tag or, at the last, the last tag and `sumcheck`'s set-up (`SumAt`). A store into
  the new block keeps the frame, the transcript and the allocator (`store_tag`).

  ## Main results

  * `store_tag`, `fill_proof`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Keep
import Rv64mcFaithful.ProofF.Keccak.Open.ModelA
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)
open Rv64mc.ProofF.Auto (allocAt_setMem keepA_live)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}

/-- The tag `j`'s address, inside the equalities' block. -/
theorem tag_toNat {X : Ctx} {r : Reg → Word} {M : MachineState} {eqb : Hole} (hEq : EqB X r M eqb) {j : Nat}
    (hj : j < X.sb) : (r .x27 + BitVec.ofNat 64 (24 * j)).toNat = (r .x27).toNat + 24 * j :=
  Rv64mc.toNat_add_ofNat (by
    have := hEq.2.2.2.2.2.2.2.2.2; have := X.env.layout; have := X.env.staticLo.isLt; omega)

/-- **A tag stored into the equalities' block** keeps the frame, the allocator's slots, the transcript and the
block's facts. -/
theorem store_tag (hTK : TrKeepT) {X : Ctx} (G : Geo X) (hae : X.env.alloc = AllocEnv.image) {r r' : Reg → Word}
    {M : MachineState} {eqb : Hole} {j : Nat} {v : Word} (hFr : Fr X r M) (hAl : Al X M) (hTr : Tr0 X M)
    (hEq : EqB X r M eqb) (hj : j < X.sb) (h2 : r' .x2 = X.sp) (h27 : r' .x27 = r .x27) (h26 : r' .x26 = r .x26)
    (h25 : r' .x25 = r .x25) :
    Fr X r' (M.setMem (r .x27 + BitVec.ofNat 64 (24 * j)) v) ∧ Al X (M.setMem (r .x27 + BitVec.ofNat 64 (24 * j)) v) ∧
      Tr0 X (M.setMem (r .x27 + BitVec.ofNat 64 (24 * j)) v) ∧
      EqB X r' (M.setMem (r .x27 + BitVec.ofNat 64 (24 * j)) v) eqb := by
  have e := tag_toNat hEq hj
  obtain ⟨ha, hs, hnl, hH, hapT, hapP, e26, e25, hb1, hb2⟩ := hEq
  have hsize : 24 * X.sb ≤ X.a24 := le_alignSize _
  have hin : HeapNew X (r .x27 + BitVec.ofNat 64 (24 * j)) := heapNew_of hH (by omega) (by rw [e]; omega)
  have hk : FrameW (HeapNew X) M (M.setMem (r .x27 + BitVec.ofNat 64 (24 * j)) v) :=
    (FrameW.refl _ M).setMem hin
  have hlo := G.lo
  have hsp := G.sp
  have hl := X.env.layout
  have hne : ∀ o, o < 0x770 → X.at_ o ≠ r .x27 + BitVec.ofNat 64 (24 * j) := fun o ho h => by
    have := G.at ho; rw [h, e] at this; omega
  refine ⟨Fr.keep_heap G hFr hk (by simp only [MachineState.code_setMem]) h2,
    ⟨by rw [MachineState.getMem_setMem_ne (hne _ (by norm_num))]; exact hAl.1,
      by rw [MachineState.getMem_setMem_ne (hne _ (by norm_num))]; exact hAl.2⟩,
    tr_heapNew hTK G hae hTr.1 hTr.2 hk, ?_⟩
  obtain ⟨g, hat, hhi⟩ := hH
  refine ⟨by rw [h27]; exact ha, hs, hnl, ⟨g, allocAt_setMem hat (keepA_live hat.1 ?_ (List.mem_cons_self ..)
    ⟨by omega, by simp only [Hole.stop]; rw [e]; omega⟩), hhi⟩, hapT, hapP, by rw [h26]; exact e26,
    by rw [h25]; exact e25, by rw [h27]; exact hb1, by rw [h27]; exact hb2⟩
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have := hb2
  rw [hae] at this hb1 ⊢; simp only [AllocEnv.image] at this hb1 ⊢; omega

set_option rv_sym.heap true in
/-- **`FillGoal`.** -/
theorem fill_proof (hTK : TrKeepT) : FillGoal env p i L nS nE nC need := by
  intro X Q ret rest k r M he F hE hF kNext kSum
  have G := Geo.of he F hE
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  obtain ⟨hFr, hAl, hKp, h8, hTr, ⟨eqb, hEq⟩, hk1, h10, h11, hz⟩ := hF
  subst he
  have hp := F.hp
  have hL := F.hL
  have hsb := slotBits_le (shapeOf X.regs)
  have e0 := tag_toNat hEq (j := k) (by omega)
  have e1 := tag_toNat hEq (j := k + 1) (by omega)
  have hb1 := hEq.2.2.2.2.2.2.2.2.1
  have hb2 := hEq.2.2.2.2.2.2.2.2.2
  have h27a : (r .x27).toNat % 8 = 0 := by
    obtain ⟨ha, -, -, hH, -⟩ := hEq
    have := (block_heap hH (List.mem_cons_self ..)).2.2; omega
  have hwin : WindowsH X.env X.top X.m := F.win
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hR := And.intro hFr.1 (And.intro h10 h11)
  replace G : True → Geo X := fun _ => G
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hTr : True → Tr0 X M := fun _ => hTr
  replace hEq : True → EqB X r M eqb := fun _ => hEq
  clear hE
  unfold AtO
  rv_introT hR
  have e24 : r .x27 + BitVec.ofNat 64 (24 * k) + 24#64 = r .x27 + BitVec.ofNat 64 (24 * (k + 1)) := by
    rw [BitVec.add_assoc, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, BitVec.ofNat_add_ofNat,
      show 24 * k + 24 = 24 * (k + 1) by ring]
  have hsl : 24 * (X.sb - 1) = 24 * (k + 1) ↔ X.sb - 1 = k + 1 := by omega
  have eL := tag_toNat (hEq trivial) (j := X.sb - 1) (by omega)
  rv_symTH hp stop [130, 138] with [hL]
  · -- the next tag
    have hk2 : k + 1 + 1 < X.sb := by
      by_contra hn
      apply hc
      rw [e24, show X.sb - 1 = k + 1 by omega]
    rw [e24] at hc
    obtain ⟨a1, a2, a3, a4⟩ := store_tag (v := 0#64) hTK (G trivial) hae (hFr trivial) hAl (hTr trivial) (hEq trivial)
      (r' := r) (j := k) (by omega) hR_1 rfl rfl rfl
    refine kNext _ _ ⟨Fr.keep_heap (G trivial) a1 (FrameW.refl _ _) rfl rfl, a2, hKp, h8, a3, ⟨eqb, a4⟩, hk2,
      by rv_mem; exact e24, rfl, fun j hj => ?_⟩
    rv_mem
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have ej := tag_toNat (hEq trivial) (j := j) (by omega)
      rw [MachineState.getMem_setMem_ne (ne_toNat (by rw [ej, e0]; omega))]
      exact hz j hj
    · exact MachineState.getMem_setMem_eq
  · -- the last tag: `sumcheck`'s set-up
    have hk2 : X.sb - 1 = k + 1 := by
      rw [e24] at hc
      have := congrArg BitVec.toNat hc
      rw [e1, eL] at this
      omega
    rw [e24]
    obtain ⟨a1, a2, a3, a4⟩ := store_tag (v := 0#64) hTK (G trivial) hae (hFr trivial) hAl (hTr trivial) (hEq trivial)
      (r' := r) (j := k) (by omega) hR_1 rfl rfl rfl
    obtain ⟨b1, b2, b3, b4⟩ := store_tag (v := 0#64) hTK (G trivial) hae a1 a2 a3 a4 (r' := r) (j := k + 1) (by omega)
      hR_1 rfl rfl rfl
    refine kSum _ _ ⟨Fr.keep_heap (G trivial) b1 (FrameW.refl _ _) rfl rfl, b2, hKp, b3, ⟨eqb, b4⟩, ?_,
      claim_fr (G trivial) b1⟩
    refine ⟨by rv_mem; simp only [List.length_replicate, GenF.Layouts.OptionE.byteSize]; unfold Ctx.sb at hb2 ⊢; omega,
      fun j hj => ?_⟩
    simp only [List.length_replicate] at hj
    simp only [List.getElem_replicate, Spec.Transcript.OptionEAt, Layouts.OptionE.tagOffset,
      Layouts.OptionE.None.tag, GenF.Layouts.OptionE.byteSize]
    rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl, BitVec.add_zero]
    rv_mem
    have ej := tag_toNat (hEq trivial) (j := j) hj
    rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
    · rw [MachineState.getMem_setMem_ne (ne_toNat (by rw [ej, e1]; omega))]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
      · rw [MachineState.getMem_setMem_ne (ne_toNat (by rw [ej, e0]; omega))]
        exact hz j hj'
      · exact MachineState.getMem_setMem_eq
    · rw [show j = k + 1 by omega]
      exact MachineState.getMem_setMem_eq

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.fill_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.fill_proof
