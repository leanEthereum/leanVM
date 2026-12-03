/-
  Rv64mcFaithful.ProofF.Bus.FromElemForms.Inner

  **`from_elem::<Vec<Form>>`'s inner loop** (wave B2), labels 101 to 57: row `r`'s buffer `C` filled with `k` empty
  forms, the element's form `t` read for its length (`0`: no term), by `Total.loop` on the forms left.

  ## Main results

  * `elemFacts`: the element's buffer, a block it owns, and its forms' lengths.
  * `inner`: from `C101 r C t` to `C57 r C`.
-/

import Rv64mcFaithful.ProofF.Bus.FromElemForms.Cuts
import Rv64mcFaithful.ProofF.Bus.BusLayout.Loop1

namespace Rv64mc.ProofF.Bus.FromElemForms

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending
open LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- **The element's buffer**, for `k ≠ 0` a block it owns of at least `24 k` bytes, every form's length `0`. -/
theorem elemFacts {m : MachineState} {a : Word} {fs : List Form} {be : List Hole} (h : FormsAtH m a fs be)
    (hnt : ∀ f ∈ fs, f.terms = []) (hk : fs.length ≠ 0) :
    ∃ b ∈ be, b.addr = (m.getMem (a + 8#64)).toNat ∧ 24 * fs.length ≤ b.size ∧
      ∀ t < fs.length, m.getMem (m.getMem (a + 8#64) + BitVec.ofNat 64 (24 * t) + 16#64) = 0#64 := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hclt, hpw, hbuf, hel, hebs, hbs⟩ := h
  have hp' : m.getMem (a + 8#64) = ptr := hp
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs'⟩
  · simp only [GenF.Layouts.Form.byteSize] at h0; omega
  refine ⟨b, by rw [hbs]; simp, by rw [hp', hba], ?_, fun t ht => ?_⟩
  · rw [hbs']; have := le_alignSize (GenF.Layouts.Form.byteSize * cap)
    simp only [GenF.Layouts.Form.byteSize] at this ⊢
    have := Nat.mul_le_mul_left 24 hle; omega
  · obtain ⟨-, -, -, -, -, -, hl', -⟩ := hebs t ht (by omega)
    rw [hnt _ (List.getElem_mem ht)] at hl'
    rw [hp']
    simpa [GenF.Layouts.Form.terms, GenF.Layouts.Vec.len, GenF.Layouts.Form.byteSize] using hl'

set_option maxHeartbeats 220000 in -- one executor run over one iteration, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 101 to 57**, by `Total.loop` on the forms left. -/
theorem inner {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fs : List Form} {be : List Hole}
    (F : Fx env p i L need Q ret top rest regs m live τ fs be) {B : Word} {cs : List Nat} {r C : Nat}
    (h57 : ∀ R M, C57 env live τ top ret regs m fs.length B cs r C R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩) :
    ∀ t R M, C101 env live τ top ret regs m fs.length B cs r C t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hx2 := F.x2
  have hlim := F.lim
  obtain ⟨-, -, h10a, h10b, h10c, h11a, h11b, h11c, -, hfa, hnt, hn24, hk24⟩ := F.pre
  simp only [GenF.Layouts.Vec.byteSize, GenF.Layouts.Form.byteSize] at hn24 hk24
  intro t0 R0 M0 hC0
  refine Total.loop (I := rvIsa) (fun j R M => ∃ t, j = fs.length - t ∧
    C101 env live τ top ret regs m fs.length B cs r C t R M) (fun j R M hI ih => ?_) _ R0 M0 ⟨t0, rfl, hC0⟩
  obtain ⟨t, rfl, hR, ht, hr, hcs, hS, h440, h448, h464, hMm, hRows, hFe⟩ := hI
  obtain ⟨b, hbe, hba, hbs, hl0⟩ := elemFacts hfa hnt (by omega)
  have hWS := hMm.2.2.2.2.1
  have hbl : b ∈ (cblk fs.length C :: (cs.map (cblk fs.length)).reverse) ++
      ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live :=
    List.mem_append_right _ (List.mem_cons_of_mem _ (F.sub b hbe))
  obtain ⟨hb1, hb2, hb3⟩ := hMm.blk8 hbl
  have hlay := env.layout
  have ey : ∀ o, o < 24 →
      (m.getMem (regs .x11 + 8#64) + BitVec.ofNat 64 (24 * t) + BitVec.ofNat 64 o).toNat =
        (m.getMem (regs .x11 + 8#64)).toNat + 24 * t + o := fun o ho => by
    rw [toNat_add_lt (by rw [toNat_add_lt (by omega)]; omega), toNat_add_lt (by omega)]
  have hv : M.getMem (m.getMem (regs .x11 + 8#64) + BitVec.ofNat 64 (24 * t) + 16#64) = 0#64 :=
    (hMm.inLive (F.sub b hbe) hbl (by simp only [Hole.Mem, Hole.stop]; rw [ey 16 (by omega)]; omega)).trans
      (hl0 t ht)
  -- row `r`'s buffer and the three words of form `t` in it
  have hlv : ∀ b ∈ (cs.map (cblk fs.length)).reverse ++ ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live,
      b ∈ (cblk fs.length C :: (cs.map (cblk fs.length)).reverse) ++
        ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live := fun b hb => by
    rw [List.cons_append]; exact List.mem_cons_of_mem _ hb
  have hCl : cblk fs.length C ∈ (cblk fs.length C :: (cs.map (cblk fs.length)).reverse) ++
      ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live := List.mem_append_left _ (List.mem_cons_self ..)
  have hnd := hMm.nodup
  rw [List.cons_append, List.nodup_cons] at hnd
  have hCn : cblk fs.length C ∉ live := fun h => hnd.1 (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have hl : ∀ b ∈ live, b ∈ (cblk fs.length C :: (cs.map (cblk fs.length)).reverse) ++
      ⟨B.toNat, alignSize (24 * (regs .x12).toNat)⟩ :: live := fun b hb =>
    hlv b (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
  obtain ⟨hC1, hC2, hC3⟩ := hMm.blk8 hCl
  have hCa := le_alignSize (24 * fs.length)
  simp only [GenF.Layouts.Form.byteSize] at hC1 hC2 hC3
  have eC : (BitVec.ofNat 64 C).toNat = C := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e0 : ∀ u, u < fs.length → (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * u)).toNat = C + 24 * u :=
    fun u hu => by rw [toNat_add_lt (by rw [eC]; omega), eC]
  have eW : ∀ u o, u < fs.length → o < 24 →
      (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * u) + BitVec.ofNat 64 o).toNat = C + 24 * u + o :=
    fun u o hu ho => by rw [toNat_add_lt (by rw [e0 u hu]; omega), e0 u hu]
  have et0 := e0 t ht
  have et8 := eW t 8 ht (by omega)
  have et16 := eW t 16 ht (by omega)
  have hadr : M.getMem (top + 18446744073709551464#64) + (BitVec.ofNat 64 t <<< 4 + BitVec.ofNat 64 t <<< 3) =
      BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t) := by
    rw [h464, mul24 (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (a := t) (by omega)]
  have hm3 : ∀ y : Word, (y.toNat < C ∨ C + alignSize (24 * fs.length) ≤ y.toNat) →
      (((M.setMem (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t)) 0#64).setMem
        (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t) + 8#64) 8#64).setMem
        (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t) + 16#64) 0#64).getMem y = M.getMem y := fun y hy => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [et16]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [et8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [et0]; omega))]
  have kS : ∀ (c : Word) (j : Nat), c.toNat + j = 2 ^ 64 → 104 < j → j ≤ 240 →
      (((M.setMem (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t)) 0#64).setMem
        (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t) + 8#64) 8#64).setMem
        (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t) + 16#64) 0#64).getMem (top + c) = M.getMem (top + c) :=
    fun c j hc h1 h2 => hm3 _ (.inr (by rw [toNat_neg hc (by omega)]; omega))
  have cm : ∀ o, o < 24 → (cblk fs.length C).Mem (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t) +
      BitVec.ofNat 64 o).toNat := fun o ho => by
    simp only [Hole.Mem, Hole.stop, GenF.Layouts.Form.byteSize]; rw [eW t o ht ho]; omega
  have cm0 : (cblk fs.length C).Mem (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t)).toNat := by
    simp only [Hole.Mem, Hole.stop, GenF.Layouts.Form.byteSize]; rw [et0]; omega
  have hM3 := ((hMm.store hx2 (by omega) hl hCl hCn (v := 0#64) cm0).store hx2 (by omega) hl hCl hCn (v := 8#64)
    (cm 8 (by omega))).store hx2 (by omega) hl hCl hCn (v := 0#64) (cm 16 (by omega))
  have hS3 := hS.keep kS
  have h440' := (kS _ 176 rfl (by omega) (by omega)).trans h440
  have h448' := (kS _ 168 rfl (by omega) (by omega)).trans h448
  have h464' := (kS _ 152 rfl (by omega) (by omega)).trans h464
  have hsl := env.stackLimit.isLt
  have hR3 : RowsAt (((M.setMem (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t)) 0#64).setMem
      (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t) + 8#64) 8#64).setMem
      (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t) + 16#64) 0#64) B fs.length cs r :=
    hRows.keep (n := (regs .x12).toNat) (by omega) (List.mem_append_right _ (List.mem_cons_self ..))
    (fun _ j hj => cblk_mem (by omega)) (fun b hb => by have := hMm.blk (hlv b hb); omega) fun b hb y hy => by
      have hbC : b ≠ cblk fs.length C := fun e => hnd.1 (e ▸ hb)
      rw [MachineState.getMem_setMem_ne (hMm.ne_of_blk (hlv b hb) hCl hbC hy (cm 16 (by omega))),
        MachineState.getMem_setMem_ne (hMm.ne_of_blk (hlv b hb) hCl hbC hy (cm 8 (by omega))),
        MachineState.getMem_setMem_ne (hMm.ne_of_blk (hlv b hb) hCl hbC hy cm0)]
  have hF3 : ∀ u < t + 1, FormEmpty (((M.setMem (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t)) 0#64).setMem
      (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t) + 8#64) 8#64).setMem
      (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * t) + 16#64) 0#64) (BitVec.ofNat 64 C + BitVec.ofNat 64 (24 * u)) := by
    intro u hu
    by_cases hut : u = t
    · subst hut
      refine ⟨?_, ?_, MachineState.getMem_setMem_eq⟩
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [et0, et16]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [et0, et8]; omega)), MachineState.getMem_setMem_eq]
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [et8, et16]; omega)),
          MachineState.getMem_setMem_eq]
    · obtain ⟨g1, g2, g3⟩ := hFe u (by omega)
      have eu0 := e0 u (by omega)
      have eu8 := eW u 8 (by omega) (by omega)
      have eu16 := eW u 16 (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eu0, et16]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eu0, et8]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eu0, et0]; omega))]; exact g1
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eu8, et16]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eu8, et8]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eu8, et0]; omega))]; exact g2
      · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eu16, et16]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eu16, et8]; omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eu16, et0]; omega))]; exact g3
  have dec : ∀ a : Nat, 1 ≤ a → a < 2 ^ 64 →
      BitVec.ofNat 64 a + 18446744073709551615#64 = BitVec.ofNat 64 (a - 1) := fun a h1 h2 => by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_neg (k := 1) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]; omega), BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]
  rv_introT hR
  rv_symTH hp stop [114, 210] with [hL] using []
  -- the element's end: not before its `k` forms
  · exfalso
    exact absurd (BusLayout.off_eq (by omega) (by omega) (hc.trans hS.2.2.2.2.2)) (by omega)
  · exact hWS.heap (by rw [ey 16 (by omega)]; omega) (by rw [ey 16 (by omega)]; omega)
  · rw [ey 16 (by omega)]; omega
  -- a form with no term
  · rv_symTH hp stop [114, 202] with [hL] using []
    all_goals rw [hadr]; (try rw [hv])
    all_goals try first
      | exact hWS.heap (by simp only [et0, et8, et16]; omega) (by simp only [et0, et8, et16]; omega)
      | ((try simp only [Lprog.RiscV.noCodeAt_setMem]); exact hWS.noCodeAt
          (hWS.heap (by simp only [et0, et8, et16]; omega) (by simp only [et0, et8, et16]; omega)) (by omega))
    -- the row's last form
    · rw [dec _ (by omega) (by omega)] at hc
      have hk1 : fs.length - t - 1 = 0 := by
        have := congrArg BitVec.toNat hc; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact h57 _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x26 ..⟩, by omega, hr, hcs, hS3, h440', h448', h464', hM3,
        hR3, fun u hu => hF3 u (by omega)⟩
    -- the next form
    · rw [dec _ (by omega) (by omega)] at hc
      have hk1 : fs.length - t - 1 ≠ 0 := fun h0 => hc (by rw [h0])
      refine ih _ _ _ (show fs.length - (t + 1) < fs.length - t by omega) ⟨t + 1, rfl, ⟨Tactic.rf_get_x2 .., ?_, ?_, ?_,
        Tactic.rf_get_x26 ..⟩, by omega, hr, hcs, hS3, h440', h448', h464', hM3, hR3, hF3⟩
      · rw [Tactic.rf_get_x8, dec _ (by omega) (by omega), Nat.sub_sub]
      · rw [Tactic.rf_get_x13]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · rw [Tactic.rf_get_x25]; exact BusLayout.addC (by omega) (by omega)
  -- a form with a term: none
  · exact absurd hv hc

end Rv64mc.ProofF.Bus.FromElemForms
