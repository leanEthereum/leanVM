import Rv64mcFaithful.ProofF.Whir.StackedOpening.PA17d
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Keep

/-!
# A17, closure 1 and the rotated point's free (labels 1879 to 1898)

`a17_cl` runs from label 1879 (`S1879`) through closure 1 (`evaluate_basis`) to label 1886 (`S1886`); `a17_frp` from
there through the rotated point's free and the store of the queries' pointer to C15 (label 1899).
-/

namespace Rv64mc.ProofF.Whir.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap Rv64mc.ProofF.Whir
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open LeanVM.Protocol.Verifier (FoldRound)

/-! ## The claims and a callee's frame -/

/-- **The claims kept** from the entry: the entry's write set misses their slice and their blocks. -/
theorem claims_keep {X : Ctx} {M : MachineState} {g0 : LHeap}
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) (hA0 : AllocAt X.env.alloc X.m g0 X.live)
    (hf : FrameW X.Wr X.m M) : StackClaimsSliceH M (X.regs .x14) X.cs X.cb := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hSC, hOk, hcb, -⟩ := hP
  have hl := X.env.layout
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  obtain ⟨hlt, ebs, hlen, hcbe, hel⟩ := hSC
  -- a word of a claim's block, or of the slice, is outside the entry's write set
  have nb : ∀ b ∈ ebs.flatten, ∀ x : Word, b.Mem x.toNat → M.getMem x = X.m.getMem x := fun b hb x hm => by
    obtain ⟨hbl, ⟨i1, i2, -⟩, a1, a2⟩ := hcb b (hcbe ▸ hb)
    have hb64 : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    unfold Rv64mc.Spec.Transcript.Apart at a1 a2
    rw [hb64] at a1 a2
    simp only [Hole.Mem, Hole.stop] at hm
    refine hf x fun hw => ?_
    unfold Ctx.Wr HeapW MayWriteH VsoOut at hw
    rcases hw with h | h | h | ⟨-, -, h⟩
    · omega
    · simp only [GenF.Layouts.Digest.byteSize] at h a2; omega
    · omega
    · exact h ⟨b, hbl, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  have ns : X.cs ≠ [] → ∀ x : Word, (X.regs .x14).toNat ≤ x.toNat →
      x.toNat < (X.regs .x14).toNat + GenF.Layouts.StackClaim.byteSize * X.cs.length → M.getMem x = X.m.getMem x := by
    intro hne x h1 h2
    rcases hOk with h0 | ⟨ha, hR, hO, a1, a2⟩
    · exact absurd h0 hne
    unfold Rv64mc.Spec.Transcript.Apart at a1 a2
    unfold ReadOk at hR
    unfold OffFree at hO
    refine hf x fun hw => ?_
    unfold Ctx.Wr HeapW MayWriteH VsoOut at hw
    simp only [GenF.Layouts.Digest.byteSize] at hw a2
    rcases hR with h0 | ⟨-, hr⟩
    · omega
    rcases hO with h0 | ⟨o1, o2⟩ | ⟨b, hb, b1, b2⟩
    · omega
    · rcases hw with h | h | h | ⟨h, h', -⟩ <;> omega
    · obtain ⟨c1, c2, -⟩ := allocAt_block hA0 hb
      rcases hw with h | h | h | ⟨-, -, h⟩
      · omega
      · omega
      · omega
      · exact h ⟨b, hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  refine ⟨hlt, ebs, hlen, hcbe, fun k h h' => ?_⟩
  have hne : X.cs ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hw, ⟨e0, e1⟩⟩ := hel k h h'
  simp only [GenF.Layouts.StackClaim.byteSize, GenF.Layouts.StackClaim.f0, GenF.Layouts.StackClaim.f1,
    GenF.Layouts.E.c0, GenF.Layouts.E.c1] at hw e0 e1 hlt ns ⊢
  have ad : ∀ o, o ≤ 80 → (X.regs .x14 + BitVec.ofNat 64 (80 * k + o)).toNat = (X.regs .x14).toNat + 80 * k + o :=
    fun o ho => by rw [toNat_add_ofNat (by nlinarith)]; omega
  refine ⟨Multilinear.ExtendClaims.stackWeight_move hw (fun o ho _ => ?_) fun y ⟨b, hb, hm⟩ => nb b ?_ y hm,
    ?_, ?_⟩
  · rw [Nat.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ns hne _ (by rw [ad o (by omega)]; omega) (by rw [ad o (by omega)]; nlinarith)
  · exact List.mem_flatten.2 ⟨_, List.getElem_mem h', hb⟩
  · rw [← e0, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [GenF.Layouts.E.c0, Nat.add_zero]
    exact ns hne _ (by rw [ad 64 (by omega)]; omega) (by rw [ad 64 (by omega)]; nlinarith)
  · rw [← e1, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [GenF.Layouts.E.c1, Nat.add_assoc, Nat.reduceAdd]
    exact ns hne _ (by rw [ad 72 (by omega)]; omega) (by rw [ad 72 (by omega)]; nlinarith)

/-- **A callee writing no slot of its own** writes within a step's set. -/
theorem noOut_step {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M : MachineState} {a : Word}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (h2 : regs .x2 = X.sp)
    (hw : HeapW X.env lv [] (fun _ _ _ => False) regs M a) : StepW X.env lv (X.regs .x2) a := by
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  unfold HeapW MayWriteH at hw
  rw [h2] at hw
  rcases hw with h | h | h | h
  · exact .inl ⟨h.1, by omega⟩
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **A callee writing no slot of its own keeps every frame slot.** -/
theorem noOut_keep {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M M' : MachineState}
    (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat) (hhi : (X.regs .x2).toNat ≤ 0xc0000000)
    (h2 : regs .x2 = X.sp) (hk : FrameW (HeapW X.env lv [] (fun _ _ _ => False) regs M) M M') {o : Nat}
    (ho : o + 8 ≤ 0x380) : M'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  refine hk _ fun hw => ?_
  have e := Ctx.at_toNat hlo hhi (o := o) (by omega)
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hss := X.env.stat_le_stack
  have hl := X.env.layout
  unfold HeapW MayWriteH at hw
  rw [h2] at hw
  rcases hw with h | h | h | ⟨h1, h3, -⟩
  · omega
  · exact h
  · omega
  · omega

/-- **At label 1886** (closure 1 returned): `S1879`'s state at the budget with closure 1's peak, its value `w0`
(`basisRust` at the rotated point) in `x19`, `x11`; the rotated point's pointer in `x21`. -/
def S1886 (X : Ctx) (cfg : Model.WhirConfigRust) (sc : List E) (ℓ : Nat) (s : Model.WhirLocals) (al : List E)
    (rs : List FoldRound) (sub : Model.SubspaceRust) (F : FReads) (tail : List E) (c' w0 : E) (t2 : Model.TState)
    (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ g lv bTl bPt bRt, K17 X cfg sc ℓ s al rs sub F false (bTl ++ bPt ++ bRt) (c15P X cfg ℓ al) g lv r M ∧
    Tr X M t2 ∧ t2.checked = true ∧ r .x22 = BitVec.ofNat 64 tail.length ∧
    BodyAtH GenF.Layouts.E.byteSize EEl M tail.length (M.getMem (X.at_ 0xc8)) tail bTl ∧
    M.getMem (X.at_ 0x68) = BitVec.ofNat 64 tail.length ∧ tail.length = X.logN - al.length ∧
    EVecAtH M (X.at_ 0x2a8) ((al ++ tail).map Model.limbs) bPt ∧
    EVecAtH M (X.at_ 0x300) ((rot cfg (al ++ tail)).map Model.limbs) bRt ∧
    M.getMem (X.at_ 0x300) = BitVec.ofNat 64 (al ++ tail).length ∧
    r .x9 = M.getMem (X.at_ 0x2b0) ∧ r .x18 = BitVec.ofNat 64 (al ++ tail).length ∧
    ESl X M 0x1c8 0x1d8 c' ∧ M.getMem (X.at_ 0x1b8) = 1#64 ∧
    r .x23 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x25 = X.regs .x10 ∧
    r .x19 = (Model.limbs w0).1 ∧ r .x11 = (Model.limbs w0).2 ∧ r .x21 = M.getMem (X.at_ 0x308) ∧
    basisRust X.cs sc (rot cfg (al ++ tail)) = some w0 ∧
    X.run = (afterSumcheck cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded tail c').run t2 ∧
    (vsoFail X.t X.d X.cs X.regs ↔ afterSumcheckFail cfg (basisRust X.cs sc) s.glued al tail t2)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **Labels 1879 to 1885**: closure 1 at the rotated point. -/
theorem a17_cl {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {tail : List E} {c' : E} {t2 : Model.TState} {r : Reg → Word} {M : MachineState}
    (hP7 : P17 X cfg ℓ s al rs sub F)
    (k : ∀ w0 r M, S1886 X cfg sc ℓ s al rs sub F tail c' w0 t2 r M → AtV p i Q ret top rest 3772 r M)
    (hS1 : S1879 X cfg sc ℓ s al rs sub F tail c' t2 r M) :
    AtV p i Q ret top rest 3758 r M := by
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨g, lv, bTl, bPt, bRt, hK, hTr, hc, r22, hTl, w68, htl, hPt, hRt, w300, r9, r18, hE, w1b8, r23, r25, hRun,
    hFail⟩ := hS1
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, hV, hLc, hAt, hpm, hfr, hhi, hRd, hSb, hFo, r27,
    hQ, hWd, w1e0, hRp, hJ, hLl⟩ := id hK
  have hFr := hV.1
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hal8 : (X.regs .x2).toNat % 8 = 0 := by have := Fx.al; rw [hx2]; omega
  have htop : X.env.alloc.top ≤ X.env.stackLimit.toNat := by have := hwf; omega
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hpm.symm.subset (List.mem_append_right _ hb)
  have hp := Fx.hp
  have hL := Fx.hL
  have hC1 := Fx.hC1 X.cs sc (rot cfg (al ++ tail)) lv []
    (X.τ + (scP X cfg ℓ al + 2 * allocP (GenF.Layouts.E.byteSize * (al.length + (X.logN - al.length))) +
      grownP al.length s.glued.length))
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFW : FrameW X.Wr X.m M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwin : 0x10000000 ≤ X.env.alloc.bottom ∧ X.env.alloc.top ≤ 0x78000000 := ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hsp2 : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hkey : ∀ o ∈ k17Slots, o + 8 ≤ 0x380 := by decide
  have hab : al.length ≤ X.logN := by
    have := aBefore_le_sum cfg (ℓ + 1); rw [aBefore_succ hP7.1.2.2.2] at this
    have := foldsSum_le hP7.1; have := hP7.2.2.2.2.2.2.1; omega
  have hrl : (rot cfg (al ++ tail)).length = (al ++ tail).length := by
    simp only [rot, List.length_append, List.length_drop, List.length_take]; omega
  have hrn : (rot cfg (al ++ tail)).length = (X.regs .x12).toNat := by
    rw [hrl, List.length_append, htl]; unfold Ctx.logN at hab ⊢; omega
  obtain ⟨g0, hA0, -⟩ := hEn.1.2.2.2.1.2
  have hTr' := fun (m1 : MachineState) (hf : FrameW (StepW X.env lv (X.regs .x2)) M m1) =>
    tr_keep hlo' Fx.hae hP hA0 (hf.mono fun a h => StepW.mono h hlvX le_rfl) hTr
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h15, -, hOk, hcb, hPF⟩ := id hP
  obtain ⟨hSv, w208, w210, w218⟩ := hV.2.2.2.1
  -- closure 1's environment at `0x208`
  have hG2 := slot_rd hlo hhi2 hal8 hwf.1 (o := 0x208) (w := 24) (by norm_num) (by norm_num)
  have e208 := Ctx.at_toNat hlo hhi2 (o := 0x208) (by norm_num)
  have e1f0 := Ctx.at_toNat hlo hhi2 (o := 0x1f0) (by norm_num)
  have hG3 : KeptH X.env lv [] X.sp (X.at_ 0x208) 24 := KeptH.of_stack (by omega) (by omega)
  have hG4 : M.getMem (X.at_ 0x208 + 8#64) = BitVec.ofNat 64 X.cs.length := by
    rw [X.at_add]; exact w210.trans h15
  have hG5 : X.cs = [] ∨ ((M.getMem (X.at_ 0x208)).toNat % 8 = 0 ∧
      ReadOk X.env X.sp (M.getMem (X.at_ 0x208)) (GenF.Layouts.StackClaim.byteSize * X.cs.length) ∧
      KeptH X.env lv [] X.sp (M.getMem (X.at_ 0x208)) (GenF.Layouts.StackClaim.byteSize * X.cs.length) ∧
      ∃ cb, StackClaimsSliceH M (M.getMem (X.at_ 0x208)) X.cs cb ∧ ∀ b ∈ cb, b ∈ lv ∧ InHeapB X.env b) := by
    rw [w208]
    rcases hOk with h0 | ⟨ha, hR, hO, -, -⟩
    · exact .inl h0
    refine .inr ⟨ha, ?_, ?_, X.cb, claims_keep hP hA0 hFW, fun b hb => ⟨hlvX b (hcb b hb).1, (hcb b hb).2.1⟩⟩
    · unfold ReadOk at hR ⊢
      rcases hR with h | ⟨h1, h2⟩
      · exact .inl h
      · exact .inr ⟨h1, by omega⟩
    · unfold ReadOk at hR
      rcases hR with h | ⟨-, h2⟩
      · intro x h1 h2; omega
      · exact Multilinear.ExtendClaims.kept_of_offFree hWM hAt (hO.mono hlvX) (by omega)
  have e218 : M.getMem (X.at_ 0x208 + 16#64) = X.at_ 0x1f0 := by rw [X.at_add]; exact w218
  have hG6 : (M.getMem (X.at_ 0x208 + 16#64)).toNat % 8 = 0 := by rw [e218, e1f0]; omega
  have hG7 : 24 = 0 ∨ inWindow (BitVec.ofNat 64 ((M.getMem (X.at_ 0x218)).toNat / 8 * 8))
      (((M.getMem (X.at_ 0x218)).toNat + 24 + 7) / 8 * 8 - (M.getMem (X.at_ 0x218)).toNat / 8 * 8) = true ∧
      (((M.getMem (X.at_ 0x218)).toNat + 24 + 7) / 8 * 8 ≤ X.env.stackLimit.toNat ∨
        X.sp.toNat ≤ (M.getMem (X.at_ 0x218)).toNat / 8 * 8) := by
    rw [w218]; exact slot_rd hlo hhi2 hal8 hwf.1 (o := 0x1f0) (w := 24) (by norm_num) (by norm_num)
  have hG8 : KeptH X.env lv [] X.sp (M.getMem (X.at_ 0x218)) 24 := by
    rw [w218]; exact KeptH.of_stack (by omega) (by omega)
  -- `scales`
  have hsubS : ∀ b ∈ bS, b ∈ lv := fun b hb => hpm.symm.subset (by simp [hb])
  obtain ⟨capS, hBS⟩ := body_of_evec' hSv
  have hES := eslice_take_of_body (sp := X.sp) hBS hAt hsubS hwin (le_refl sc.length)
  rw [List.take_of_length_le (le_refl _)] at hES
  have hGS : ESliceH X.env X.sp (M.getMem (M.getMem (X.at_ 0x208 + 16#64) + 8#64))
      (M.getMem (M.getMem (X.at_ 0x208 + 16#64) + 16#64)) sc M ∧
      KeptH X.env lv [] X.sp (M.getMem (M.getMem (X.at_ 0x208 + 16#64) + 8#64))
        (GenF.Layouts.E.byteSize * sc.length) := by
    obtain ⟨-, -, -, -, -, -, hl, -⟩ := id hSv
    rw [X.at_add] at hl hES
    simp only [List.length_map] at hl
    rw [e218, X.at_add, X.at_add]
    exact ⟨⟨hl, hES.1.2.1, hES.1.2.2⟩, hES.2.1⟩
  -- the rotated point
  have hsubR : ∀ b ∈ bRt, b ∈ lv := fun b hb => hpm.symm.subset (by simp [hb])
  have hBR := body_of_evec17 hRt (by rw [X.at_add, hrl]; exact w300)
  have hER := eslice_take_of_body (sp := X.sp) hBR hAt hsubR hwin (le_refl _)
  rw [List.take_of_length_le (le_refl _)] at hER
  rw [X.at_add] at hER
  have hG14 : M.getMem (X.at_ 0x310) = BitVec.ofNat 64 (rot cfg (al ++ tail)).length := by
    obtain ⟨-, -, -, -, -, -, hl, -⟩ := id hRt
    rw [X.at_add] at hl; simp only [List.length_map] at hl; exact hl
  have hG19 : PlacedFits (rot cfg (al ++ tail)).length X.cs := by rw [hrn]; exact hPF
  have hcmp : scP X cfg ℓ al + 2 * allocP (GenF.Layouts.E.byteSize * (al.length + (X.logN - al.length))) ≤
      c15P X cfg ℓ al := by unfold c15P scP c14P; omega
  have hB := a17_budget (δ := scP X cfg ℓ al + 2 * allocP (GenF.Layouts.E.byteSize *
    (al.length + (X.logN - al.length))) + closure1P (al.length + (X.logN - al.length)) X.cs) hP7
    (by unfold c15P scP c14P; omega)
  have hB' : scP X cfg ℓ al + 2 * allocP (GenF.Layouts.E.byteSize * (al.length + (X.logN - al.length))) +
      grownP al.length s.glued.length + closure1P (rot cfg (al ++ tail)).length X.cs ≤ vsoP X.logN X.rate X.cs := by
    rw [hrl, List.length_append, htl]; omega
  have stash := Stash.mk (And.intro hK <| And.intro hTr' <| And.intro hc <| And.intro hTl <| And.intro w68 <|
    And.intro htl <| And.intro hPt <| And.intro hRt <| And.intro w300 <| And.intro hE <| And.intro w1b8 <|
    And.intro hRun <| And.intro hFail <| And.intro hS <| And.intro hP <| And.intro hAt <| And.intro hpm <|
    And.intro hfr <| And.intro hhi <| And.intro hSt <| And.intro hok <| And.intro hkey <| And.intro hG2 <|
    And.intro hG3 <| And.intro hG4 <| And.intro hG5 <| And.intro hG6 <| And.intro hG7 <| And.intro hG8 <|
    And.intro hGS <| And.intro hER <| And.intro hG14 <| And.intro hG19 <| And.intro hcmp <| And.intro hB' <| k)
  clear hK hTr hc hTl w68 htl hPt hRt w300 hE w1b8 hRun hFail hEn hS hP7 hP hlvX hAt hpm hfr hhi hLc hLl k hV hRd
    hSb hFo r27 hQ hWd w1e0 hRp hJ hFr hSt hFW hok hkey hab hrl hrn hA0 hTr' h15 hOk hcb hPF hSv w208 w210 w218 hG2
    e208 e1f0 hG3 hG4 hG5 e218 hG6 hG7 hG8 hsubS hBS hES hGS hsubR hBR hER hG14 hG19 hcmp hB hB'
  have hR := And.intro h2 (And.intro r9 (And.intro r18 (And.intro r22 (And.intro r23 r25))))
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [3772] with [hL] using [hC1]
  all_goals obtain ⟨hK, hTr', hc', hTl, w68, htl, hPt, hRt, w300, hE, w1b8, hRun, hFail, hS, hP, hAt, hpm, hfr, hhi,
    hSt, hok, hkey, hG2, hG3, hG4, hG5, hG6, hG7, hG8, hGS, hER, hG14, hG19, hcmp, hB', k⟩ := stash.out
  · exact hSt
  · exact hG2
  · exact hG3
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact hG4
  · exact hG5
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact hG6
  · exact hG7
  · exact hG8
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact hGS.1.1
  · exact hGS.1.2.1.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact hGS.1.2.1.2
  · exact hGS.1.2.2
  · exact hGS.2
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact hG14
  · exact hER.1.2.1.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact hER.1.2.1.2
  · exact hER.1.2.2
  · exact hER.2.1
  · exact hG19
  · exact ⟨g, hAt, by simp, hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    rcases hs with hr | hb
    · exact stop17 hS hB' (regs := r) (m := M) fr st r' m' ⟨h10, hr⟩ ha
    · exact hS fr st r' m' ⟨h10, .inr (fail_c1 hFail hc' hb)⟩ ha
  · obtain ⟨h', live', hA1, hpr, hlv, w0, hb, h10, h11⟩ := hret1_16
    rw [hlv] at hA1 hpr
    have hfw : FrameW (StepW X.env lv (X.regs .x2)) M m1 :=
      fun a ha => hret1_14 a fun hw => ha (noOut_step hlo rfl hw)
    have hsl : ∀ o, o + 8 ≤ 0x380 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
      noOut_keep hlo hhi2 rfl hret1_14 ho
    have hhi' := hi_post hAt.1 hhi hA1.1 hpr hok.2.1
    have ag : ∀ b ∈ lv, Agree M m1 (b.addr / 8 * 8) (b.addr + b.size) := fun b hb => blk_agree hAt hlo' hfw hb
    refine k w0 _ _ ⟨h', _, bTl, bPt, bRt, k17_keep (ex' := bTl ++ bPt ++ bRt) (δ' := c15P X cfg ℓ al)
      hlo hP hK hAt.1 (fun b hb _ => hb) (hfw.mono fun a h => .inl h) (fun o ho => hsl o (hkey o ho)) hA1
      (fun L h => h) (fun b hb hl => hfr b (List.mem_append_right _ hb) hl) (by omega) (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (fun _ => Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..) hret1_17, hTr' m1 hfw, hc', Tactic.rf_get_x22 .., ?_, (hsl 0x68 (by norm_num)).trans w68,
      htl, ?_, ?_, (hsl 0x300 (by norm_num)).trans w300,
      (Tactic.rf_get_x9 ..).trans (hsl 0x2b0 (by norm_num)).symm, Tactic.rf_get_x18 ..,
      ⟨(hsl 0x1c8 (by norm_num)).trans hE.1, (hsl 0x1d8 (by norm_num)).trans hE.2⟩,
      (hsl 0x1b8 (by norm_num)).trans w1b8, Tactic.rf_get_x23 .., Tactic.rf_get_x25 ..,
      (Tactic.rf_get_x19 ..).trans h10, (Tactic.rf_get_x11 ..).trans h11,
      (Tactic.rf_get_x21 ..).trans (hsl 0x308 (by norm_num)).symm, hb, hRun, hFail⟩
    · rw [hsl 0xc8 (by norm_num)]
      exact ebody_agree hTl fun b hb => ag b (hpm.symm.subset (by simp [hb]))
    · refine EVecAtH.agree hPt ?_ ?_ ?_ fun b hb => ag b (hpm.symm.subset (by simp [hb])) <;> rw [X.at_add] <;>
        exact hsl _ (by norm_num)
    · refine EVecAtH.agree hRt ?_ ?_ ?_ fun b hb => ag b (hpm.symm.subset (by simp [hb])) <;> rw [X.at_add] <;>
        exact hsl _ (by norm_num)

/-- **C15 after the store of the queries' pointer** (label 1898): from `K17` at the budget `c15P` with the blocks
`ex` the part allocated, of which the point's and `tail`'s are left, and `S1886`'s facts. -/
theorem c15_store {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {tail : List E} {c' w0 : E}
    {t2 : Model.TState} {ex bPt bTl : List Hole} {g : LHeap} {lv : List Hole} {r r' : Reg → Word}
    {M : MachineState} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) {g0 : LHeap}
    (hA0 : AllocAt X.env.alloc X.m g0 X.live) (hP7 : P17 X cfg ℓ s al rs sub F)
    (hK : K17 X cfg sc ℓ s al rs sub F false ex (c15P X cfg ℓ al) g lv r M)
    (hex : ∀ L, lv.Perm (L ++ ex ++ X.live) → lv.Perm (L ++ (bPt ++ bTl) ++ X.live))
    (hexs : ∀ b ∈ bPt ++ bTl, b ∈ ex) (hTr : Tr X M t2) (hc : t2.checked = true)
    (hPt : EVecAtH M (X.at_ 0x2a8) ((al ++ tail).map Model.limbs) bPt) (r22 : r .x22 = BitVec.ofNat 64 tail.length)
    (hTl : BodyAtH GenF.Layouts.E.byteSize EEl M tail.length (M.getMem (X.at_ 0xc8)) tail bTl)
    (r9 : r .x9 = M.getMem (X.at_ 0x2b0)) (r18 : r .x18 = BitVec.ofNat 64 (al ++ tail).length)
    (w68 : M.getMem (X.at_ 0x68) = BitVec.ofNat 64 tail.length) (htl : tail.length = X.logN - al.length)
    (hE : ESl X M 0x1c8 0x1d8 c') (w1b8 : M.getMem (X.at_ 0x1b8) = 1#64)
    (hb0 : basisRust X.cs sc (rot cfg (al ++ tail)) = some w0)
    (hRun : X.run = (afterSumcheck cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded tail c').run t2)
    (hFail : vsoFail X.t X.d X.cs X.regs ↔ afterSumcheckFail cfg (basisRust X.cs sc) s.glued al tail t2)
    (h2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9) (e18 : r' .x18 = r .x18)
    (e22 : r' .x22 = r .x22) (e24 : r' .x24 = r .x24) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27)
    (h19 : r' .x19 = (Model.limbs w0).1) (h20 : r' .x20 = (Model.limbs w0).2) :
    C15At X cfg sc ℓ s al rs sub F tail c' w0 t2 r' (M.setMem (X.at_ 0x1d0) (r .x26)) := by
  rw [show M.setMem (X.at_ 0x1d0) (r .x26) = stores X M [(0x1d0, r .x26)] from rfl]
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, hV, -, hAt, hpm, hfr, hhi, -⟩ := id hK
  have hSt : X.env.Static M := hV.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hlvX : ∀ b ∈ X.live, b ∈ lv := fun b hb => hpm.symm.subset (List.mem_append_right _ hb)
  have hl1 : ∀ e ∈ [(0x1d0, r .x26)], e.1 < 0x380 := by simp
  obtain ⟨hA', -, hF⟩ := slw_keep (lv' := lv) hlo hhi2 hAt hSt (stores_fw hlo hhi2 (M := M) _ hl1)
  have hk1 : ∀ o, o < 0x380 → o ≠ 0x1d0 → (stores X M [(0x1d0, r .x26)]).getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho hn => by rw [stores_get hlo hhi2 ho _ hl1, lookup_none (by simpa using hn)]; rfl
  have w1d0 : (stores X M [(0x1d0, r .x26)]).getMem (X.at_ 0x1d0) = r .x26 := by
    rw [stores_get hlo hhi2 (by norm_num) _ hl1]; rfl
  have hkey : ∀ o ∈ k17Slots, o + 8 ≤ 0x380 ∧ o ≠ 0x1d0 := by decide
  have ag : ∀ b ∈ lv, Agree M (stores X M [(0x1d0, r .x26)]) (b.addr / 8 * 8) (b.addr + b.size) := fun b hb =>
    blk_agree hAt hlo' hF hb
  have hsub : ∀ b ∈ bPt ++ bTl, b ∈ lv := fun b hb =>
    hpm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (hexs b hb)))
  have hK' := k17_keep (ex' := bPt ++ bTl) (δ' := c15P X cfg ℓ al) (r' := r') hlo hP hK hAt.1 (fun b hb _ => hb)
    (hF.mono fun a h => .inl h) (fun o ho => hk1 o (by have := (hkey o ho).1; omega) (hkey o ho).2) hA' hex
    (fun b hb hl => hfr b (List.mem_append_right _ (hexs b hb)) hl) hhi h2 e8 (fun h => absurd h (by decide)) e24
    e26 e27 (by simp only [stores, MachineState.code_setMem])
  have hTr' := tr_keep hlo' hae hP hA0 (hF.mono fun a h => StepW.mono h hlvX le_rfl) hTr
  refine ⟨term_of_k17 (tc := tail.length) hK' hP7 hTr' hc ?_ (e22.trans r22) ?_ (w1d0.trans e26.symm)
    (e9.trans (r9.trans (hk1 0x2b0 (by norm_num) (by decide)).symm)) (e18.trans r18)
    ((hk1 0x68 (by norm_num) (by decide)).trans w68) htl
    ⟨(hk1 0x1c8 (by norm_num) (by decide)).trans hE.1, (hk1 0x1d8 (by norm_num) (by decide)).trans hE.2⟩
    ((hk1 0x1b8 (by norm_num) (by decide)).trans w1b8), ⟨h19, h20⟩, rest_c15 hRun hc hb0, prest_c15 hFail hc hb0⟩
  · refine EVecAtH.agree hPt ?_ ?_ ?_ fun b hb => ag b (hsub b (by simp [hb])) <;> rw [X.at_add] <;>
      exact hk1 _ (by norm_num) (by decide)
  · rw [hk1 0xc8 (by norm_num) (by decide)]
    exact ebody_agree hTl fun b hb => ag b (hsub b (by simp [hb]))

/-- **C15 after the rotated point's free** of its block `b` (`deallocate`'s post: the frame of the blocks still in
use, the allocator without `b` after `used -= size`) and the store of the queries' pointer. -/
theorem c15_free {X : Ctx} {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat} {s : Model.WhirLocals}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads} {tail : List E} {c' w0 : E}
    {t2 : Model.TState} {bPt bTl : List Hole} {b : Hole} {g g' : LHeap} {lv : List Hole} {r r' : Reg → Word}
    {M m1 : MachineState} {w : Word} (hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat)
    (hhi2 : (X.regs .x2).toNat ≤ 0xc0000000) (hae : X.env.alloc = AllocEnv.image)
    (hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m) {g0 : LHeap}
    (hA0 : AllocAt X.env.alloc X.m g0 X.live) (hP7 : P17 X cfg ℓ s al rs sub F)
    (hK : K17 X cfg sc ℓ s al rs sub F false (bTl ++ bPt ++ [b]) (c15P X cfg ℓ al) g lv r M)
    (hTr : Tr X M t2) (hc : t2.checked = true)
    (hPt : EVecAtH M (X.at_ 0x2a8) ((al ++ tail).map Model.limbs) bPt) (r22 : r .x22 = BitVec.ofNat 64 tail.length)
    (hTl : BodyAtH GenF.Layouts.E.byteSize EEl M tail.length (M.getMem (X.at_ 0xc8)) tail bTl)
    (r9 : r .x9 = M.getMem (X.at_ 0x2b0)) (r18 : r .x18 = BitVec.ofNat 64 (al ++ tail).length)
    (w68 : M.getMem (X.at_ 0x68) = BitVec.ofNat 64 tail.length) (htl : tail.length = X.logN - al.length)
    (hE : ESl X M 0x1c8 0x1d8 c') (w1b8 : M.getMem (X.at_ 0x1b8) = 1#64)
    (hb0 : basisRust X.cs sc (rot cfg (al ++ tail)) = some w0)
    (hRun : X.run = (afterSumcheck cfg (basisRust X.cs sc) s.glued al (X.logN - al.length) F.folded tail c').run t2)
    (hFail : vsoFail X.t X.d X.cs X.regs ↔ afterSumcheckFail cfg (basisRust X.cs sc) s.glued al tail t2)
    (hk : ∀ a, ¬ StepW X.env (lv.erase b) X.sp a → m1.getMem a = M.getMem a)
    (hA2 : AllocAt X.env.alloc (m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w) g' (lv.erase b))
    (hcd : m1.code = M.code)
    (h2 : r' .x2 = X.sp) (e8 : r' .x8 = r .x8) (e9 : r' .x9 = r .x9) (e18 : r' .x18 = r .x18)
    (e22 : r' .x22 = r .x22) (e24 : r' .x24 = r .x24) (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27)
    (h19 : r' .x19 = (Model.limbs w0).1) (h20 : r' .x20 = (Model.limbs w0).2) :
    C15At X cfg sc ℓ s al rs sub F tail c' w0 t2 r'
      ((m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w).setMem (X.at_ 0x1d0) (r .x26)) := by
  set M2 := m1.setMem (BitVec.ofNat 64 X.env.alloc.heap) w with hM2
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, -, -, hAt, hpm, hfr, hhi, -⟩ := id hK
  have hsp : X.sp.toNat = (X.regs .x2).toNat - 0x380 := toNat_neg (k := 0x380) rfl (by omega)
  have hlo' : X.env.stackLimit.toNat ≤ (X.regs .x2).toNat := by omega
  have hl := X.env.layout
  have hss := X.env.stat_le_stack
  have hsl0 := X.env.stackLimit.isLt
  have hs0 : 0 < X.env.alloc.statSize := by rw [hae]; decide
  have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hbl : b ∈ lv := hpm.symm.subset (by simp)
  have hbX : b ∉ X.live := hfr b (by simp)
  have hlvE : ∀ c ∈ X.live, c ∈ lv.erase b := fun c hc =>
    (List.mem_erase_of_ne (fun e => hbX (by rw [← e]; exact hc))).2 (hpm.symm.subset (List.mem_append_right _ hc))
  have hstat : StepW X.env (lv.erase b) (X.regs .x2) (BitVec.ofNat 64 X.env.alloc.heap) :=
    StepW.static (by rw [hAd]) (by rw [hAd]; omega)
  have hfw : FrameW (StepW X.env (lv.erase b) (X.regs .x2)) M M2 := fun a ha => by
    rw [hM2, MachineState.getMem_setMem_ne (fun e => ha (by rw [e]; exact hstat))]
    exact hk a fun h => ha (StepW.mono h (fun c hc => hc) (by omega))
  have hk' : ∀ x, ¬ StepW X.env lv (X.regs .x2) x → (∀ c ∈ [b], ¬ c.Mem x.toNat) → M2.getMem x = M.getMem x :=
    fun x hx hb => hfw x fun h => (stepW_erase h le_rfl).elim hx (hb b (by simp))
  have hsl2 : ∀ o, o < 0x380 → M2.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => by
    have e := Ctx.at_toNat hlo hhi2 ho
    rw [hM2, MachineState.getMem_setMem_ne (ne_tn' (by rw [e, hAd]; omega))]
    exact hk _ (slot_nW hlo hhi2 ho)
  have hnd := hpm.nodup_iff.1 (canon_nodup hAt.1.2.2.1)
  have hbo : ∀ c ∈ bTl ++ bPt, c ≠ b := fun c hc e => by
    subst e
    have hc' := List.nodup_iff_count_le_one.1 hnd c
    have h3 := List.count_pos_iff.2 hc
    simp only [List.count_append, List.count_cons_self, List.count_nil] at hc' h3
    omega
  have ag : ∀ c ∈ bTl ++ bPt, Agree M M2 (c.addr / 8 * 8) (c.addr + c.size) := fun c hc =>
    have hcl : c ∈ lv := hpm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hc)))
    have hown : ∀ d ∈ [b], d ∈ lv := fun d hd => by rw [List.mem_singleton.1 hd]; exact hbl
    have h8 := (hAt.1.2.2.1.block c hcl).2.1
    fun x h1 h2 => by
      have hm : c.Mem x.toNat := by simp only [Hole.Mem, Hole.stop]; omega
      exact hk' x (nW_of hAt hlo' (.inr (.inl ⟨c, hcl, hm⟩))) (not_own hAt hown hcl (by simpa using hbo c hc) hm)
  have hbt : X.env.alloc.bottom ≤ X.env.alloc.top := by rw [hae]; decide
  have hhi2' : g'.list.hi ≤ g.list.hi := by
    have e1 := hAt.1.1
    have e2 := hAt.1.2.1
    have e3 := hA2.1.1
    have e4 := hA2.1.2.1
    have := GhostOk.bottom_le_hi hAt.1 hbt
    have := hAt.1.2.2.1.hi_le_top
    exact hA2.1.2.2.1.hi_le (by omega) (by omega) fun c hc => hAt.1.2.2.1.stop_le_hi (List.mem_of_mem_erase hc)
  have hpe : ∀ L, lv.Perm (L ++ (bTl ++ bPt ++ [b]) ++ X.live) → (lv.erase b).Perm (L ++ (bTl ++ bPt) ++ X.live) :=
    fun L h => by
      have h3 : (L ++ (bTl ++ bPt ++ [b]) ++ X.live).Perm (b :: (L ++ (bTl ++ bPt) ++ X.live)) := by
        simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using
          (List.perm_middle (l₁ := L ++ (bTl ++ bPt)) (a := b) (l₂ := X.live))
      have h4 := h3.erase b
      rw [List.erase_cons_head] at h4
      exact (h.erase b).trans h4
  have hkey : ∀ o ∈ k17Slots, o < 0x380 := by decide
  have hK2 := k17_keep (ex' := bTl ++ bPt) (δ' := c15P X cfg ℓ al) (r' := r') hlo hP hK hA2.1
    (fun c hc hce => (List.mem_erase_of_ne (fun e => hce (by rw [e]; simp))).2 hc) (hfw.mono fun a h => .inl h)
    (fun o ho => hsl2 o (hkey o ho)) hA2 hpe (fun c hc hl => hfr c (List.mem_append_right _ (by simp_all)) hl)
    (by omega) h2 e8 (fun h => absurd h (by decide)) e24 e26 e27 (by rw [hM2, MachineState.code_setMem, hcd])
  have hTr2 := tr_keep hlo' hae hP hA0 (hfw.mono fun a h => StepW.mono h hlvE le_rfl) hTr
  have hPt2 : EVecAtH M2 (X.at_ 0x2a8) ((al ++ tail).map Model.limbs) bPt := by
    refine EVecAtH.agree hPt ?_ ?_ ?_ fun c hc => ag c (by simp [hc]) <;> rw [X.at_add] <;> exact hsl2 _ (by norm_num)
  have hTl2 : BodyAtH GenF.Layouts.E.byteSize EEl M2 tail.length (M2.getMem (X.at_ 0xc8)) tail bTl := by
    rw [hsl2 0xc8 (by norm_num)]
    exact ebody_agree hTl fun c hc => ag c (by simp [hc])
  have := c15_store (r := r') (r' := r') (ex := bTl ++ bPt) hlo hhi2 hae hP hA0 hP7 hK2
    (fun L h => h.trans (List.perm_iff_count.2 fun a => by simp only [List.count_append]; omega))
    (fun c hc => by simp only [List.mem_append] at hc ⊢; exact hc.symm) hTr2 hc hPt2 (e22.trans r22) hTl2
    (e9.trans (r9.trans (hsl2 0x2b0 (by norm_num)).symm)) (e18.trans r18) ((hsl2 0x68 (by norm_num)).trans w68) htl
    ⟨(hsl2 0x1c8 (by norm_num)).trans hE.1, (hsl2 0x1d8 (by norm_num)).trans hE.2⟩
    ((hsl2 0x1b8 (by norm_num)).trans w1b8) hb0 hRun hFail h2 rfl rfl rfl rfl rfl rfl rfl h19 h20
  rwa [e26] at this

set_option rv_sym.heap true in
/-- **Labels 1886 to 1898**: the rotated point's free, the queries' pointer into `0x1d0`. -/
theorem a17_frp {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {tail : List E} {c' w0 : E} {t2 : Model.TState} {r : Reg → Word} {M : MachineState}
    (hP7 : P17 X cfg ℓ s al rs sub F)
    (k : ∀ r M, C15At X cfg sc ℓ s al rs sub F tail c' w0 t2 r M → AtV p i Q ret top rest 3798 r M)
    (hS1 : S1886 X cfg sc ℓ s al rs sub F tail c' w0 t2 r M) :
    AtV p i Q ret top rest 3772 r M := by
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hroom := Fx.room
  have hae := Fx.hae
  have hx2 : X.regs .x2 = top := hEn.1.1.2
  have hlo : X.env.stackLimit.toNat + 0x380 ≤ (X.regs .x2).toNat := by have := Fx.al; rw [hx2]; omega
  have hhi2 : (X.regs .x2).toNat ≤ 0xc0000000 := by rw [hx2]; omega
  have hP : VsoPre X.env X.t X.bs X.d X.cs X.cb X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨g, lv, bTl, bPt, bRt, hK, hTr, hc, r22, hTl, w68, htl, hPt, hRt, w300, r9, r18, hE, w1b8, r23, r25, r19,
    r11, r21, hb0, hRun, hFail⟩ := hS1
  obtain ⟨bRd, bSub, bFo, bQ, bWd, qc, bV, bS, bR, bF, bA, bG, hV, hLc, hAt, hpm, hfr, hhi, hRd, hSb, hFo, r27,
    hQ, hWd, w1e0, hRp, hJ, hLl⟩ := id hK
  have hFr := hV.1
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsp : X.sp.toNat = top.toNat - 896 := by
    unfold Ctx.sp; rw [hx2]; exact toNat_neg (k := 896) rfl (by omega)
  have hWM : WindowsH X.env top M := hW.after hcode
  have hal8 : (X.regs .x2).toNat % 8 = 0 := by have := Fx.al; rw [hx2]; omega
  obtain ⟨g0, hA0, -⟩ := hEn.1.2.2.2.1.2
  have hp := Fx.hp
  have hL := Fx.hL
  have hrl : (rot cfg (al ++ tail)).length = (al ++ tail).length := by
    simp only [rot, List.length_append, List.length_drop, List.length_take]; omega
  have hBR := body_of_evec17 hRt (by rw [X.at_add, hrl]; exact w300)
  have hn64 : (al ++ tail).length < 2 ^ 64 := by have := hBR.2.1; omega
  have w300' : M.getMem (X.sp + 768#64) = BitVec.ofNat 64 (al ++ tail).length := w300
  rcases hBR.2.2.2.1 with ⟨h0, rfl⟩ | ⟨hpos, b, rfl, hba, hbs⟩
  · have hz : (al ++ tail).length = 0 := by simp only [GenF.Layouts.E.byteSize] at h0; omega
    have hex : ∀ L, lv.Perm (L ++ (bTl ++ bPt ++ []) ++ X.live) → lv.Perm (L ++ (bPt ++ bTl) ++ X.live) :=
      fun L h => h.trans (List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_nil]; omega)
    have hexs : ∀ b ∈ bPt ++ bTl, b ∈ bTl ++ bPt ++ [] := fun b hb => by
      simp only [List.mem_append, List.not_mem_nil, or_false] at hb ⊢; exact hb.symm
    have hfin := fun (r' : Reg → Word) => c15_store (r' := r') hlo hhi2 hae hP hA0 hP7 hK hex hexs hTr hc hPt r22
      hTl r9 r18 w68 htl hE w1b8 hb0 hRun hFail
    have stash := Stash.mk (And.intro hfin <| And.intro w300' <| And.intro hz <| k)
    clear hK hTr hc hTl w68 htl hPt hRt w300 hE w1b8 hRun hFail hEn hS hP7 hP hAt hpm hfr hhi hLc hLl k hV hRd
      hSb hFo r27 hQ hWd w1e0 hRp hJ hFr hBR w300' hfin hz hA0 hex hexs
    have hR := And.intro h2 (And.intro r19 (And.intro r11 r23))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [3798, 3788] with [hL]
    all_goals obtain ⟨hfin, w300', hz, k⟩ := stash.out
    · exact k _ _ (hfin _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..)
        (Tactic.rf_get_x22 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
        (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..))
    · exact absurd (by rw [w300', hz]) hc
  · have hbm : b ∈ lv := hpm.symm.subset (by simp)
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hAt.1.2.2.1 hbm
    have hAd : (BitVec.ofNat 64 X.env.alloc.heap).toNat = X.env.alloc.heap := by
      have := X.env.stat_le_stack
      have := X.env.stackLimit.isLt
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hgD := Fx.hD.site hae (b := b) (lv := lv) hbm rfl hd' hAd
    have hfin := fun (m1 : MachineState) (w : Word) (g' : LHeap) (r' : Reg → Word) => c15_free (m1 := m1) (w := w)
      (g' := g') (r' := r') hlo hhi2 hae hP hA0 hP7 hK hTr hc hPt r22 hTl r9 r18 w68 htl hE w1b8 hb0 hRun hFail
    have hptr : b.addr = (M.getMem (X.at_ 0x308)).toNat := by rw [X.at_add] at hba; exact hba
    have hne : (al ++ tail).length ≠ 0 := by rw [hrl] at hpos; simp only [GenF.Layouts.E.byteSize] at hpos; omega
    have h16 : 16 * (al ++ tail).length < 2 ^ 64 := by
      have := hBR.2.2.1; rw [hrl] at this; simp only [GenF.Layouts.E.byteSize] at this; omega
    have hbs' : b.size = alignSize (2 ^ 4 * (al ++ tail).length) := by rw [hbs, hrl]; rfl
    have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have stash := Stash.mk (And.intro hfin <| And.intro w300' <| And.intro hn64 <| And.intro hne <|
      And.intro h16 <| And.intro hbs' <| And.intro hptr <| And.intro hAt <| And.intro hSt <| k)
    clear hK hTr hc hTl w68 htl hPt hRt w300 hE w1b8 hRun hFail hEn hS hP7 hP hAt hpm hfr hhi hLc hLl k hV hRd
      hSb hFo r27 hQ hWd w1e0 hRp hJ hFr hBR w300' hfin hA0 hd' hbm hba hptr hbs hpos hn64 hne h16 hbs' hSt
    have hR := And.intro h2 (And.intro r19 (And.intro r11 (And.intro r21 r23)))
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [3798] with [hL] using [hgD]
    all_goals obtain ⟨hfin, w300', hn64, hne, h16, hbs', hptr, hAt, hSt, k⟩ := stash.out
    · have := congrArg BitVec.toNat (w300'.symm.trans hc)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at this
      exact absurd this hne
    · exact hSt
    · exact ⟨hAt⟩
    · exact hptr.symm
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [w300', shlN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hbs']
    · exact k _ _ (hfin m1 _ _ _ hret1_14 hret1_18.get hret1_19 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..)
        (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..))

/-- **A17 from label 1846 to C15** (label 1899): the concatenations, closure 1 and the rotated point's free. -/
theorem a17_d {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {cfg : Model.WhirConfigRust} {sc : List E} {ℓ : Nat}
    {s : Model.WhirLocals} {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {F : FReads}
    {tail : List E} {c' : E} {t2 : Model.TState} {r : Reg → Word} {M : MachineState}
    (hP7 : P17 X cfg ℓ s al rs sub F)
    (k : ∀ w0 r M, C15At X cfg sc ℓ s al rs sub F tail c' w0 t2 r M → AtV p i Q ret top rest 3798 r M)
    (hS1 : S1846 X cfg sc ℓ s al rs sub F tail c' t2 r M) :
    AtV p i Q ret top rest 3692 r M :=
  a17_c1 hH hP7 (fun _ _ h => a17_c2 hH hP7 (fun _ _ h => a17_cl hH hP7 (fun w0 _ _ h => a17_frp hH hP7 (k w0) h) h)
    h) hS1

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a17_cl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a17_cl

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a17_frp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a17_frp

/-- info: 'Rv64mc.ProofF.Whir.StackedOpening.a17_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms a17_d

end Rv64mc.ProofF.Whir.StackedOpening
