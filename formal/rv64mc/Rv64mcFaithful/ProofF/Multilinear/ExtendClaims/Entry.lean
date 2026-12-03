/-
  Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Entry

  **The loop's entry** (labels 0 to 16): the prologue, the iterator's `ptr` and `end` read; no claim to the exit
  (`Iexit`), else the layout and the constants read, to label 17 (`I17` at `j = 0`).

  ## Main results

  * `pro_frame`, `Fx.st0`, `Fx.hs0`, `entry`
-/

import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Facts

namespace Rv64mc.ProofF.Multilinear.ExtendClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (ClaimArrH capTo growsP claimCost extendP ExtendClaimsPre StackPointC
  capTo_le_eq)
open Rv64mc.GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {R0 : Reg → Word} {m0 : MachineState} {cs : List (Model.StackWeightRust × E)} {claims : List ColumnClaim}
  {l : Model.LayoutRust} {cbs : List (List Hole)} {bc : Word} {lbs live own : List Hole} {τ : Nat}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

/-- **The prologue writes the frame's top `64` bytes.** -/
theorem pro_frame (ht : 64 ≤ top.toNat) :
    FrameW (fun a => top.toNat - 64 ≤ a.toNat ∧ a.toNat < top.toNat) m0 (pro m0 top R0) := by
  have hc : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → 1 ≤ k → k ≤ 64 →
      top.toNat - 64 ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat :=
    fun c k hc h1 h2 => by rw [toNat_neg hc (by omega)]; omega
  exact ((((((((FrameW.refl _ _).setMem (hc _ 8 rfl (by omega) (by omega))).setMem
    (hc _ 16 rfl (by omega) (by omega))).setMem (hc _ 24 rfl (by omega) (by omega))).setMem
    (hc _ 32 rfl (by omega) (by omega))).setMem (hc _ 40 rfl (by omega) (by omega))).setMem
    (hc _ 48 rfl (by omega) (by omega))).setMem (hc _ 56 rfl (by omega) (by omega))).setMem
    (hc _ 64 rfl (by omega) (by omega))

/-- **`St` after the prologue**, in any memory that differs from the entry's only in the frame below `top`. -/
theorem Fx.st0 (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {R : Reg → Word}
    {M : MachineState} (hF : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 M)
    (hK : Saved top R0 m0 M) (hc : M.code = m0.code) (h2 : R .x2 = top + 0xffffffffffffff60#64)
    (h8 : R .x8 = R0 .x10) (h9 : R .x9 = top + 0xffffffffffffff68#64) (h19 : R .x19 = m0.getMem (R0 .x11 + 8#64))
    (h20 : R .x20 = m0.getMem (R0 .x11 + 16#64)) (h21 : R .x21 = 0x8000000000000000#64) (hsv : Sv R0 R) :
    St env top R0 m0 live own R M := by
  have hss := env.layout
  refine ⟨h2, h8, h9, h19, h20, h21, hsv, hK, hF.mono fun a h => HeapW.stack h.1 (by rw [F.h2]; exact h.2),
    env.static_frameW F.st hF fun a h => .inr (by omega), hc⟩

/-- **The vector before the first claim**, in any memory that differs from the entry's only in the frame. -/
theorem Fx.hs0 (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {M : MachineState}
    (hF : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 M) :
    Hs env R0 m0 cs claims l live own τ (spent l claims (memNat m0 (R0 .x10).toNat) cs.length 0) 0 M := by
  obtain ⟨g, hA, hown, hτ⟩ := F.heap
  obtain ⟨-, hv, hnd, -⟩ := F.pre
  obtain ⟨h8, hs⟩ := F.self
  obtain ⟨w0, -, -, e8, e16⟩ := F.selfWin
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  have hss := env.layout
  have hsl := F.win.stackLimit_ge
  have ht := F.room
  have hx : top.toNat ≤ (R0 .x10).toNat ∨ (R0 .x10).toNat + 24 ≤ env.alloc.top := by
    rcases hs with ⟨h, -⟩ | ⟨b, hb, -, -, h2⟩
    · exact .inl h
    · have := (F.blk hb).2.1; simp only [Hole.stop] at h2; exact .inr (by omega)
  have hkh : ∀ o, o < 24 → M.getMem (R0 .x10 + BitVec.ofNat 64 o) = m0.getMem (R0 .x10 + BitVec.ofNat 64 o) :=
    fun o ho => hF _ fun ⟨a1, a2⟩ => by
      rw [toNat_add_ofNat (by omega)] at a1 a2
      rcases hx with h | h <;> omega
  have hcap : ∃ cap, m0.getMem (R0 .x10) = BitVec.ofNat 64 cap ∧ cs.length ≤ cap ∧ cap < 2 ^ 64 := by
    obtain ⟨cap, -, -, hc, -, hle, hlt, -⟩ := Layout.VecAtH.arr hv
    exact ⟨cap, by simpa using hc, hle, hlt⟩
  obtain ⟨cap, hc, hle, hlt⟩ := hcap
  have hm : memNat m0 (R0 .x10).toNat = cap := by
    unfold memNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hm' : memNat M (R0 .x10).toNat = cap := by
    unfold memNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have := hkh 0 (by omega); simp only [BitVec.add_zero] at this
    rw [this, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hl0 : lenC l claims cs.length 0 = cs.length := by simp [lenC, preC]
  have hsp : spent l claims cap cs.length 0 = 0 := by
    simp only [spent, hl0, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]
    exact Contracts.growsP_zero hle
  refine ⟨g, live, own, ?_, ?_, ?_, fun b hb => ⟨.inr hb, fun h => absurd (hown b hb) h⟩, ?_, ?_⟩
  · exact allocAt_keep hA hF fun a h => ⟨by omega, by omega⟩
  · exact (List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.1 (hnd.subperm hown))).symm
  · simp only [preC, List.take_zero, List.filterMap_nil, List.append_nil]
    refine StackClaimsAtH.keep hv (fun o ho _ => hkh o ho) fun y ⟨b, hb, hm1, hm2⟩ => hF y fun ⟨a1, a2⟩ => ?_
    have := (F.blk (hown b hb)).2.1
    simp only [Hole.stop] at hm2
    omega
  · rw [hm, hsp]; omega
  · rw [hm', hm, hl0, capTo_le_eq hle]

set_option rv_sym.heap true in
/-- **Labels 0 to 16**: no claim to the exit, else label 17 at `j = 0`. -/
theorem entry (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ)
    (h17 : ∀ R M, I17 env top R0 m0 cs claims l live own τ 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩)
    (hx : ∀ R M, Iexit env top R0 m0 cs claims l live own τ R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, R0, m0⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have ht := F.room
  have hsl := hW.stackLimit_ge
  obtain ⟨w0, w8, w16, hio, e8, e16⟩ := F.it
  obtain ⟨hend, hb, -⟩ := F.arr
  have hpf : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m0 (pro m0 top R0) :=
    (pro_frame (by omega)).mono fun a h => ⟨by omega, h.2⟩
  have g0 : (pro m0 top R0).getMem (R0 .x11) = m0.getMem (R0 .x11) := hpf _ fun ⟨a1, a2⟩ => by omega
  have g8 : (pro m0 top R0).getMem (R0 .x11 + 8#64) = m0.getMem (R0 .x11 + 8#64) :=
    hpf _ fun ⟨a1, a2⟩ => by omega
  have g16 : (pro m0 top R0).getMem (R0 .x11 + 16#64) = m0.getMem (R0 .x11 + 16#64) :=
    hpf _ fun ⟨a1, a2⟩ => by omega
  have hcd : (pro m0 top R0).code = m0.code := by simp only [pro, MachineState.code_setMem]
  have hR := F.h2
  rv_introT hR
  rv_symTH hp stop [34, 172] with [hL]
  · exact w0
  · exact w8
  · rw [hend] at hc
    have hn0 : claims.length = 0 := by
      have h1 := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega)] at h1
      omega
    refine hx _ (pro m0 top R0) ⟨fun c hc => by rw [hn0, List.take_zero] at *; simp at hc, ?_, ?_⟩
    · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl,
        hpf.mono fun a h => HeapW.stack h.1 (by rw [F.h2]; exact h.2),
        env.static_frameW F.st hpf fun a h => .inr (by have := env.layout; omega), hcd⟩
    · rw [hn0]; exact F.hs0 hpf
  · exact w16
  · refine h17 _ (pro m0 top R0) ⟨?_, ?_, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos claims.length with h0 | h0
      · exact absurd (by rw [hend, h0]; simp) hc
      · exact h0
    · intro c hc; simp at hc
    · exact F.st0 hpf (fun _ _ _ => rfl) hcd (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
        ⟨by rfl, by rfl, by rfl, by rfl, by rfl⟩
    · exact F.hs0 hpf
    · change m0.getMem (R0 .x11) = _; simp

end Rv64mc.ProofF.Multilinear.ExtendClaims
