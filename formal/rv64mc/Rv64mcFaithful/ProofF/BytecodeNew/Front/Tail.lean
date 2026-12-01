/-
  Rv64mcFaithful.ProofF.BytecodeNew.Front.Tail

  **The ends of `Bytecode::new`**: the epilogue (labels 240 to 254, `epi_ok`: the callee-saved registers restored
  from `Saved`, the frame popped, the return), `Err(BytecodeShape)` (labels 236 to 239, `err_ok`: word 0 `2^64 - 1`,
  word 1 `30` at `res`), and `Ok(Self { len, fiat_shamir_iv, blocks })` (labels 804 to 817, `end_ok`: the IV copied
  from the frame to `res + 32` by `memcpy` (`MemcpyGH`), then `nb`, the outer vector's pointer, `nb`, `len`).

  ## Main results

  * `bytesKeep`, `epi_ok`, `err_ok`, `end_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Front.Pro

namespace Rv64mc.ProofF.BytecodeNew.Front

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.BytecodeNew
open Rv64mc.Model
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **Bytes kept** by a memory keeping their doublewords. -/
theorem bytesKeep {M X : MachineState} {a : Word} {d : List (BitVec 8)} (h : BytesAt M a d)
    (hk : ∀ b : Word, a.toNat - a.toNat % 8 ≤ b.toNat → b.toNat < a.toNat + d.length →
      X.getMem b = M.getMem b) :
    BytesAt X a d := by
  refine ⟨h.1, fun k hk' => ?_⟩
  have ek : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := toNat_add_ofNat (by have := h.1; omega)
  have hal := toNat_alignToDword (a + BitVec.ofNat 64 k)
  rw [ek] at hal
  simp only [MachineState.getByte]
  rw [hk _ (by omega) (by omega)]
  exact h.2 k hk'

/-- **The callee-saved slots are kept** by a frame writing outside `[sp + 0xc8, sp + 0x130)`. -/
theorem Saved.frame {sp : Word} {R0 : Reg → Word} {M M' : MachineState} {W : Word → Prop} (h : Saved sp R0 M)
    (hf : FrameW W M M') (hW : ∀ a, W a → a.toNat < sp.toNat + 0xc8 ∨ sp.toNat + 0x130 ≤ a.toNat)
    (hsp : sp.toNat + 0x130 < 2 ^ 64) : Saved sp R0 M' := by
  have hk : ∀ o : Nat, 0xc8 ≤ o → o < 0x130 →
      M'.getMem (sp + BitVec.ofNat 64 o) = M.getMem (sp + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf _ fun hw => by
      have e : (sp + BitVec.ofNat 64 o).toNat = sp.toNat + o := toNat_add_ofNat (by omega)
      have := hW _ hw; rw [e] at this; omega
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨(hk 0x128 (by norm_num) (by norm_num)).trans h1, (hk 0x120 (by norm_num) (by norm_num)).trans h2,
    (hk 0x118 (by norm_num) (by norm_num)).trans h3, (hk 0x110 (by norm_num) (by norm_num)).trans h4,
    (hk 0x108 (by norm_num) (by norm_num)).trans h5, (hk 0x100 (by norm_num) (by norm_num)).trans h6,
    (hk 0xf8 (by norm_num) (by norm_num)).trans h7, (hk 0xf0 (by norm_num) (by norm_num)).trans h8,
    (hk 0xe8 (by norm_num) (by norm_num)).trans h9, (hk 0xe0 (by norm_num) (by norm_num)).trans h10,
    (hk 0xd8 (by norm_num) (by norm_num)).trans h11, (hk 0xd0 (by norm_num) (by norm_num)).trans h12,
    (hk 0xc8 (by norm_num) (by norm_num)).trans h13⟩

set_option rv_sym.heap true in
/-- **The epilogue** (labels 240 to 254): the callee-saved registers restored, the frame popped, the return. -/
theorem epi_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {sp : Word} {regs R : Reg → Word}
    {M : MachineState} (h2 : R .x2 = sp) (hS : Saved sp regs M) (hret : regs .x1 = ret)
    (htop : sp + 304#64 = top) (hw : WindowsH env sp M) (hsl : env.stackLimit.toNat ≤ sp.toNat)
    (hsp : sp.toNat + 0x130 ≤ 0xc0000000) (hsp16 : sp.toNat % 16 = 0)
    (hk : ∀ r', AbiRegs top regs r' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 480, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27⟩ := hS
  have hR : R .x2 = sp := h2
  rv_introT hR
  rv_symTH hp stop [] with []
  exact hk _ ⟨htop, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27⟩

set_option rv_sym.heap true in
/-- **`Err(BytecodeShape)`** (labels 236 to 239) then the epilogue: word 0 `2^64 - 1`, word 1 `30` at `res`. -/
theorem err_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {sp res : Word} {regs R : Reg → Word}
    {M : MachineState} (h2 : R .x2 = sp) (h10 : R .x10 = res) (hS : Saved sp regs M) (hret : regs .x1 = ret)
    (htop : sp + 304#64 = top) (hw : WindowsH env sp M) (hsl : env.stackLimit.toNat ≤ sp.toNat)
    (hsp : sp.toNat + 0x130 ≤ 0xc0000000) (hsp16 : sp.toNat % 16 = 0) (hres : sp.toNat + 0x130 ≤ res.toNat)
    (hres2 : res.toNat + 64 ≤ 0xc0000000) (hres8 : res.toNat % 8 = 0)
    (hk : ∀ r', AbiRegs top regs r' → rvIsa.Total p stmtCtx (WinOk p) Q
      ⟨rest, r', (M.setMem res 18446744073709551615#64).setMem (res + 8#64) 30#64⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 472, ret, top⟩ :: rest, R, M⟩ := by
  have hR : R .x2 = sp ∧ R .x10 = res := ⟨h2, h10⟩
  have e8 : (res + 8#64).toNat = res.toNat + 8 := toNat_off (by omega)
  have hS' : Saved sp regs ((M.setMem res 18446744073709551615#64).setMem (res + 8#64) 30#64) :=
    Saved.frame (W := fun a => res.toNat ≤ a.toNat) hS (((FrameW.refl _ _).setMem (a := res) (Nat.le_refl _)).setMem
      (a := res + 8#64) (show res.toNat ≤ (res + 8#64).toNat by rw [e8]; omega)) (fun a ha => Or.inr (by omega))
      (by omega)
  rv_introT hR
  rv_symTH hp stop [480] with []
  exact epi_ok hp rfl hS' hret htop (hw.after (by simp only [MachineState.code_setMem])) hsl hsp hsp16 hk

set_option rv_sym.heap true in
/-- **`Ok(Self { len, fiat_shamir_iv, blocks })`** (labels 804 to 817) then the epilogue: the IV copied from the
frame to `res + 32` (`memcpy`), then `nb`, the outer vector's pointer `bp`, `nb`, `len` at `res`. -/
theorem end_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needC : Nat} (hcpy : MemcpyGH env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {sp res bp nb len : Word} {d : List (BitVec 8)}
    {regs R : Reg → Word} {M : MachineState} (h2 : R .x2 = sp) (h23 : R .x23 = nb) (h12 : R .x12 = len)
    (f8 : M.getMem (sp + 8#64) = nb) (f16 : M.getMem (sp + 16#64) = res) (f24 : M.getMem (sp + 24#64) = bp)
    (hiv : DigestAt M (sp + 96#64) d) (hS : Saved sp regs M) (hret : regs .x1 = ret) (htop : sp + 304#64 = top)
    (hw : WindowsH env sp M) (hst : env.Static M) (hsl : env.stackLimit.toNat + needC ≤ sp.toNat)
    (hsp : sp.toNat + 0x130 ≤ 0xc0000000) (hsp16 : sp.toNat % 16 = 0) (hres : sp.toNat + 0x130 ≤ res.toNat)
    (hres2 : res.toNat + 64 ≤ 0xc0000000) (hres8 : res.toNat % 8 = 0)
    (hk : ∀ r' m', AbiRegs top regs r' →
      FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
        (res.toNat ≤ a.toNat ∧ a.toNat < res.toNat + 64)) M m' →
      m'.getMem res = nb → m'.getMem (res + 8#64) = bp → m'.getMem (res + 16#64) = nb →
      m'.getMem (res + 24#64) = len → DigestAt m' (res + 32#64) d → env.Static m' → m'.code = M.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1608, ret, top⟩ :: rest, R, M⟩ := by
  have hR : R .x2 = sp ∧ R .x23 = nb ∧ R .x12 = len := ⟨h2, h23, h12⟩
  have e96 : (sp + 96#64).toNat = sp.toNat + 96 := toNat_off (by omega)
  have e8 : (res + 8#64).toNat = res.toNat + 8 := toNat_off (by omega)
  have e16 : (res + 16#64).toNat = res.toNat + 16 := toNat_off (by omega)
  have e24 : (res + 24#64).toNat = res.toNat + 24 := toNat_off (by omega)
  have e32 : (res + 32#64).toNat = res.toNat + 32 := toNat_off (by omega)
  have hsl0 : env.stackLimit.toNat ≤ sp.toNat := by omega
  rv_introT hR
  rv_symTH hp stop [480] with [hL] using [hcpy]
  all_goals try (
    refine Or.inr ⟨?_, Or.inr (by rw [e96]; omega)⟩
    rw [e96, show (32#64 : Word).toNat = 32 from rfl]
    exact hw.stackObj (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
  simp only [f16, f8, f24] at *
  have t32 : (32#64 : Word).toNat = 32 := rfl
  rw [t32] at hret1_16 hret1_17
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ => Tactic.ne_of_toNat
  have hF : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
      (res.toNat ≤ a.toNat ∧ a.toNat < res.toNat + 64)) M
      ((((m1.setMem res nb).setMem (res + 8#64) bp).setMem (res + 16#64) nb).setMem (res + 24#64) len) := by
    have h1 : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
        (res.toNat ≤ a.toNat ∧ a.toNat < res.toNat + 64)) M m1 := fun a ha => hret1_14 a fun hw' => ha (by
      rcases hw' with h | h
      · exact .inl h
      · rw [e32] at h; exact .inr ⟨by omega, by omega⟩)
    exact (((h1.setMem (.inr ⟨by omega, by omega⟩)).setMem (.inr ⟨by omega, by omega⟩)).setMem
      (.inr ⟨by omega, by omega⟩)).setMem (.inr ⟨by omega, by omega⟩)
  have hSv := Saved.frame hS hF (fun a ha => by rcases ha with h | h <;> omega) (by omega)
  refine epi_ok hp rfl hSv hret htop
    (hw.after (by simp only [MachineState.code_setMem, hret1_18])) hsl0 hsp hsp16 fun r' hr => hk r' _ hr hF ?_ ?_ ?_
      ?_ ?_ ?_ (by simp only [MachineState.code_setMem, hret1_18])
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]
  · have h32 : d.length = 32 := hiv.1
    refine ⟨hiv.1, bytesKeep (M := m1) ⟨by rw [e32]; omega, fun k hk' => ?_⟩ fun b hb1 hb2 => ?_⟩
    · rw [hret1_16 k (by omega)]
      exact hiv.2.2 k hk'
    · rw [e32, h32] at *
      rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
        MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega))]
  · rv_staticTH

end Rv64mc.ProofF.BytecodeNew.Front
