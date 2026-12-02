/-
  Rv64mcFaithful.ProofF.Keccak.SumLocal

  **`E::sum` over `verify_layer`'s closure 3 meets `SumLocalC`** (`SumLocal/Defs.lean`) over any program holding its
  template, from `dot`'s `DotC` and `clmul`'s `ClmulC` as hypotheses.

  The proof: the prologue (labels 0 to 42) reads the `Map` and returns zero for an empty zip, else saves the
  registers, the chunk size and `eq_z`'s slice in the frame and reaches the loop's head (label 114) with every pair
  left (`LInv`); the loop is `Total.loop` over `head` (label 114 to the inner head, label 43, choosing the chunk's
  length) and `inner` (`SumLocal/Inner.lean`, one pair). The executor reads the `Map` through `Obj`'s
  bounds, `MapAt` held whole (`Hold`) until the loop.

  ## Main definitions

  * `Obj`, `Hold`

  ## Main results

  * `MapAt.obj`, `head`, `loop`, `total`
-/

import Rv64mcFaithful.ProofF.Keccak.SumLocal.Inner

namespace Rv64mc.ProofF.Keccak.SumLocal

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Field
open Rv64mc.ProofF.Keccak.Callees (ESliceH DotC ClmulC)
open Rv64mc.GenF.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 (Link tmpl)

/-- An 8-aligned object of `n` bytes at `a`, in a window and outside a callee's stack at `sp`, as linear bounds. -/
def Obj (env : EnvH) (sp a : Word) (n : Nat) : Prop :=
  a.toNat % 8 = 0 ∧
    ((0x10000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x78000000) ∨ (0xa0000000 ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000)) ∧
    (a.toNat + n ≤ env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat)

/-- A fact the executor keeps whole. -/
@[irreducible] def Hold (P : Prop) : Prop := P

theorem Hold.intro {P : Prop} (h : P) : Hold P := by unfold Hold; exact h

theorem Hold.elim {P : Prop} (h : Hold P) : P := by unfold Hold at h; exact h

/-- The `Map` and `eq_z`'s header as `Obj`s. -/
theorem MapAt.obj {env : EnvH} {sp a : Word} {ws zs ls : List E} {m : MachineState}
    (h : MapAt env sp a ws zs ls m) : Obj env sp a 64 ∧ Obj env sp (m.getMem (a + 56#64)) 24 := by
  obtain ⟨h0, h1, h2, -, -, -, -, -, h5, h3, h4, -⟩ := h
  exact ⟨⟨h0, inWindow_iff.1 h1, h2⟩, ⟨h5, inWindow_iff.1 h3, h4⟩⟩

/-- A slice of the precondition, its length the list's, at the entry's stack pointer. -/
theorem ESliceH.norm {env : EnvH} {sp top a len : Word} {xs : List E} {m : MachineState}
    (h : ESliceH env sp a len xs m) (hs : sp = top) : ESliceH env top a (BitVec.ofNat 64 xs.length) xs m := by
  subst hs; obtain ⟨⟨-, he⟩, ha, hw⟩ := h; exact ⟨⟨by simp, he⟩, ha, hw⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needD needC : Nat} {L : Link}

set_option rv_sym.heap true in
/-- **The loop's head** (label 114): the running sum stored, the chunk's length, to the inner head. -/
theorem head (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hnD : 160 + needD ≤ need) (hnC : 160 + needC ≤ need)
    (hD : DotC env p L.dot.idx needD) (hC : ClmulC env p L.clmul.idx needC)
    {ws zs ls : List E} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsTH.post env (SumLocalPost ws zs ls) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)
      ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', SumLocalStop ws zs ls regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (h2r : regs .x2 = top)
    {P Qp Z : Word} (hWs : ESliceH env top P (BitVec.ofNat 64 ws.length) ws m)
    (hLs : ESliceH env top Qp (BitVec.ofNat 64 ls.length) ls m)
    (hZs : ESliceH env top Z (BitVec.ofNat 64 zs.length) zs m)
    (k : Nat) (R : Reg → Word) (M : MachineState) (hI : LInv env top ret regs m P Qp Z ws zs ls k R M)
    (ih : ∀ k' R' M', k' < k → LInv env top ret regs m P Qp Z ws zs ls k' R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨h2, h17, h19, hk0, hkN, h20, h8, h9, hacc, hS, hfr, hst, hcode⟩ := hI
  have hn64 : ws.length < 2 ^ 64 := by
    have := hWs.1.2.1; simp only [List.length_map, Layouts.E.byteSize] at this; omega
  have hR := And.intro h2 (And.intro h17 (And.intro h19 (And.intro h20 (And.intro h8 h9))))
  rv_introT hR
  rv_symTH hp stop [86] with [hL, hstk]
  · exact inner hp hL hnD hnC hD hC hk hstop hstk hal hW h2r hWs hLs hZs k ih _ rfl hk0 hkN _ hacc M hS hfr
      hst hcode _ rfl rfl rfl rfl rfl rfl (len_lt hn64 hc)
  · exact inner hp hL hnD hnC hD hC hk hstop hstk hal hW h2r hWs hLs hZs k ih _ rfl hk0 hkN _ hacc M hS hfr
      hst hcode _ rfl rfl rfl rfl rfl rfl (len_ge hn64 (BitVec.not_lt.2 hc))

/-- **The loop**, from its head with `k` pairs left: `Total.loop` over `head`. -/
theorem loop (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hnD : 160 + needD ≤ need) (hnC : 160 + needC ≤ need)
    (hD : DotC env p L.dot.idx needD) (hC : ClmulC env p L.clmul.idx needC)
    {ws zs ls : List E} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsTH.post env (SumLocalPost ws zs ls) (fun regs _ a => StackW env (regs .x2) (fun _ => False) a)
      ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', SumLocalStop ws zs ls regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (h2r : regs .x2 = top)
    {P Qp Z : Word} (hWs : ESliceH env top P (BitVec.ofNat 64 ws.length) ws m)
    (hLs : ESliceH env top Qp (BitVec.ofNat 64 ls.length) ls m)
    (hZs : ESliceH env top Z (BitVec.ofNat 64 zs.length) zs m) :
    ∀ k R M, LInv env top ret regs m P Qp Z ws zs ls k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ :=
  Total.loop (I := rvIsa) (LInv env top ret regs m P Qp Z ws zs ls) fun k R M hI ih =>
    head hp hL hnD hnC hD hC hk hstop hstk hal hW h2r hWs hLs hZs k R M hI ih

set_option maxHeartbeats 650000 in -- the prologue's executor run, the entry to the loop closed by `rv_closeTH`
set_option rv_sym.heap true in
/-- **`E::sum` over `verify_layer`'s closure 3 meets `SumLocalC`**, with its 160 bytes of frame above `dot`'s and
`clmul`'s needs. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hnD : 160 + needD ≤ need) (hnC : 160 + needC ≤ need)
    (hD : DotC env p L.dot.idx needD) (hC : ClmulC env p L.clmul.idx needC) : SumLocalC env p i need := by
  intro ws zs ls
  refine HoldsTH.mono_pre (Pre := fun regs m => (Obj env (regs .x2) (regs .x10) 64 ∧
    Obj env (regs .x2) (m.getMem (regs .x10 + 56#64)) 24) ∧ Hold (MapAt env (regs .x2) (regs .x10) ws zs ls m)) ?_
    fun regs m h => ⟨h.obj, .intro h⟩
  unfold Obj
  rv_autoTH hp stop [228] with [hL, hnD]
  all_goals
    obtain ⟨-, -, -, hWs, h16, hLs, h40, h48, -, -, -, hZs⟩ := hpre_11.elim
    have hl64 : (pairs ws ls).length < 2 ^ 64 := by
      have := hLs.1.2.1; have := pairs_length ws ls
      simp only [List.length_map, Layouts.E.byteSize] at *; omega
    rw [h48, h40, ← pairs_length] at hc
  · -- the loop, every pair left
    have hN : 0 < (pairs ws ls).length := Nat.pos_of_ne_zero fun h => hc (by rw [h])
    refine loop hp hL hnD hnC hD hC hk hstop hpre_3 hpre_12 hpre_13 hpre_2 (ESliceH.norm hWs hpre_2)
      (ESliceH.norm hLs hpre_2) (ESliceH.norm hZs hpre_2) (pairs ws ls).length _ _
      ⟨rfl, h16, ?_, hN, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (show m.getMem (regs .x10 + 48#64) - m.getMem (regs .x10 + 40#64) =
        BitVec.ofNat 64 (pairs ws ls).length by rw [h48, h40, ← pairs_length, BitVec.sub_zero])
    · exact (show m.getMem (regs .x10) + (m.getMem (regs .x10 + 40#64) * m.getMem (regs .x10 + 16#64)) <<< 4 =
        m.getMem (regs .x10) + BitVec.ofNat 64 (1024 * ((pairs ws ls).length - (pairs ws ls).length)) by
          rw [h40, Nat.sub_self]; simp)
    · exact (show m.getMem (regs .x10 + 40#64) <<< 4 + m.getMem (regs .x10 + 24#64) + 8#64 =
        m.getMem (regs .x10 + 24#64) + BitVec.ofNat 64 (16 * ((pairs ws ls).length - (pairs ws ls).length) + 8) by
          rw [h40, Nat.sub_self]; simp)
    · exact (show m.getMem (regs .x10 + 8#64) - m.getMem (regs .x10 + 40#64) * m.getMem (regs .x10 + 16#64) =
        BitVec.ofNat 64 (ws.length - 64 * ((pairs ws ls).length - (pairs ws ls).length)) by
          rw [h40, hWs.1.1]; simp)
    · rw [Nat.sub_self]; exact Acc.zero ws zs ls
    all_goals rv_closeTH
    · rw [hZs.1.1, List.length_map]
    · rw [h16]; rfl
  · -- an empty zip: zero
    have hN : (pairs ws ls).length = 0 := by
      have := congrArg BitVec.toNat hc; simp only [BitVec.toNat_ofNat] at this; omega
    obtain ⟨v, hv, e⟩ := atLocal_some (hN ▸ Acc.zero ws zs ls)
    exact ⟨v, hv, by rw [← e]; rfl, by rw [← e]; rfl⟩

end Rv64mc.ProofF.Keccak.SumLocal

/-- info: 'Rv64mc.ProofF.Keccak.SumLocal.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.SumLocal.total
