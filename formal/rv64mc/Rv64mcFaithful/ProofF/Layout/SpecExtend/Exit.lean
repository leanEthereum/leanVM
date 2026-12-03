/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Exit

  **`spec_extend`'s exit** (labels 127 to 143): from the outer loop's state with every source form cloned (`Ou` at
  `k = n`), the new length stored in `self`, the registers restored, the return; the contract's postcondition.

  ## Main results

  * `exit_ok`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Basic

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

/-- **The exit's memory and heap**: the length stored at `self + 16`, the contract's frame, the static data, and
`HeapPost` with `SpecExtendPost`. -/
theorem exit_post {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top : Word}
    {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {fs src : List Form}
    {ebsL : List (List Hole)} {sbs : List Hole}
    (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs)
    (hsw : (top.toNat ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ 0xc0000000) ∨
      (env.alloc.bottom ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ env.alloc.top ∧
        ∃ b ∈ live, b ∉ own ∧ b.addr ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ b.stop))
    (e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16)
    {M : MachineState} {Cp : Nat} {Pd : Word} {bufB : List Hole} {C : List (List Hole)} {g : LHeap}
    {lv : List Hole} (hc : M.getMem (R0 .x10) = BitVec.ofNat 64 Cp) (hpt : M.getMem (R0 .x10 + 8#64) = Pd)
    (hle : fs.length + src.length ≤ Cp)
    (hCp : Cp < 2 ^ 64) (hPd : Pd.toNat + 24 * Cp < 2 ^ 64) (hbuf : BufH Pd (24 * Cp) bufB)
    (hCl : C.length = src.length) (harr : ArrH 24 FormAtH M Pd (fs ++ src.take src.length) (ebsL ++ C))
    (hA : AllocAt env.alloc M g lv) (hperm : lv.Perm (C.flatten ++ bufB ++ live.diff own))
    (hfresh : ∀ b ∈ C.flatten ++ bufB, (b ∉ live ∨ b ∈ own) ∧
      (b ∉ live → b.stop ≤ τ + spent (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) src src.length))
    (happ : ∀ b ∈ C.flatten ++ bufB, (R0 .x10).toNat + 24 ≤ b.addr ∨ b.stop ≤ (R0 .x10).toNat)
    (hF : FrameW (HeapW env live own FormOut R0 m0) m0 M) (hS : env.Static M)
    (hcap : Cp = specExtendCap (memNat m0 (R0 .x10).toNat) fs.length src.length) {r' : Reg → Word} :
    FrameW (HeapW env live own FormOut R0 m0) m0
      (M.setMem (R0 .x10 + 16#64) (BitVec.ofNat 64 (fs.length + src.length))) ∧
    env.Static (M.setMem (R0 .x10 + 16#64) (BitVec.ofNat 64 (fs.length + src.length))) ∧
    HeapPost env.alloc live own τ (specExtendP fs src (memNat m0 (R0 .x10).toNat))
      (SpecExtendPost fs src ebsL.flatten live own τ R0 m0 r'
        (M.setMem (R0 .x10 + 16#64) (BitVec.ofNat 64 (fs.length + src.length))))
      (M.setMem (R0 .x10 + 16#64) (BitVec.ofNat 64 (fs.length + src.length))) := by
  have hnd := F.nodup
  have hsl := F.win.stackLimit_ge
  have hlay := env.layout
  have htp := F.win.top_le
  have hstk := F.stk
  have hcan := hA.1.2.2.1
  have hgt := hA.1.2.1
  have hss := env.stat_le_stack
  have hag := F.win.alloc_ge
  have hhe := F.win.heapEnd_le
  have hout : FormOut R0 m0 (R0 .x10 + 16#64) := by
    unfold FormOut; rw [e16]; simp only [GenF.Layouts.Form.byteSize]; omega
  have hlvb : ∀ b ∈ live, b ∉ own → b ∈ lv := fun b hb hbo =>
    hperm.mem_iff.2 (List.mem_append_right _ ((hnd.mem_sdiff_iff).2 ⟨hb, hbo⟩))
  have hD : specExtendP fs src (memNat m0 (R0 .x10).toNat) =
      spent (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) src src.length := by
    simp only [specExtendP, spent, List.take_of_length_le (le_refl _)]
  refine ⟨hF.setMem (HeapW.out hout), EnvH.static_setMem hS ?_, g, lv, ?_, ⟨hlvb, ?_⟩, ?_⟩
  · rw [e16]; rcases hsw with ⟨h1, -⟩ | ⟨-, h1, -⟩ <;> omega
  · refine allocAt_keep' hA (FrameW.setMem (FrameW.refl (fun x => x = R0 .x10 + 16#64) M) rfl) fun a ha => ?_
    subst ha
    rw [e16]
    rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2, b, hb, hbo, hb1, hb2⟩
    · refine ⟨by omega, fun g' hg' hm => ?_⟩
      have := hcan.hole g' hg'
      simp only [Hole.Mem, Hole.stop] at hm this
      omega
    · refine ⟨by omega, fun g' hg' hm => ?_⟩
      exact (hcan.hole_live hg' (hlvb b hb hbo)).not_mem hm ⟨by omega, by simp only [Hole.stop] at hb2 ⊢; omega⟩
  · intro b hb hbl
    rcases List.mem_append.1 (hperm.mem_iff.1 hb) with hb' | hb'
    · rw [hD]; exact (hfresh b hb').2 hbl
    · exact absurd ((hnd.mem_sdiff_iff).1 hb').1 hbl
  · have hout' : ∀ b ∈ bufB ++ (ebsL ++ C).flatten,
        (R0 .x10 + 16#64).toNat + 8 ≤ b.addr ∨ b.stop ≤ (R0 .x10 + 16#64).toNat := by
      intro b hb
      rw [e16]
      simp only [List.flatten_append, List.mem_append] at hb
      rcases hb with hb | hb | hb
      · have := happ b (List.mem_append_right _ hb); omega
      · have := (F.hebs b hb).2.2; omega
      · have := happ b (List.mem_append_left _ hb); omega
    have harr' := arr_keep_store (v := BitVec.ofNat 64 (fs.length + src.length)) harr
      (by simp only [List.length_append, List.length_take]; omega) hPd hbuf hout'
    rw [List.take_of_length_le (le_refl _)] at harr'
    refine ⟨C.flatten ++ bufB, bufB ++ (ebsL ++ C).flatten,
      VecAtH.of_arr (ptr := Pd) (cap := Cp) ?_ ?_ ?_ (by simp only [List.length_append]; omega) hCp hPd hbuf harr',
      ?_, hperm, fun b hb => (hfresh b hb).1, ?_⟩
    · rw [show R0 .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = R0 .x10 from BitVec.add_zero _,
        getMem_setMem_far (by rw [e16]; omega)]
      exact hc
    · rw [show R0 .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = R0 .x10 + 8#64 from rfl,
        getMem_setMem_far (by rw [e16, toNat_add_ofNat (by omega)]; omega)]
      exact hpt
    · rw [show R0 .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.len = R0 .x10 + 16#64 from rfl,
        MachineState.getMem_setMem_eq, List.length_append]
    · exact List.perm_iff_count.2 fun a => by simp only [List.flatten_append, List.count_append]; omega
    · rw [← hcap]
      unfold memNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, getMem_setMem_far (by rw [e16]; omega), hc]
      exact Nat.mod_eq_of_lt hCp

set_option rv_sym.heap true in
/-- **The exit**: the length stored, the registers restored, the contract's postcondition. -/
theorem exit_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top ret : Word}
    {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {fs src : List Form}
    {ebsL : List (List Hole)} {sbs : List Hole}
    (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {Q : State rvIsa → Prop}
    {rest : List Frame}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live own τ
        (specExtendP fs src (memNat m (regs .x10).toNat))
        (SpecExtendPost fs src ebsL.flatten live own τ regs m r' m') m')
        (HeapW env live own FormOut) ret top R0 m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (R : Reg → Word) (M : MachineState)
    (hO : OuE env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src ebsL
      sbs src.length R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨Cp, Pd, bufB, C, g, lv, h2, h19, s8, -, -, hsv, hc, hpt, hln, hle, hCp, hPd, hbuf, -,
    hCl, harr, -, hA, hperm, hhi, hfresh, happ, hF, hS, hcode, hcap⟩ := hO
  have hp := F.hp
  have hL := F.hL
  have hw := F.win
  have hstk := F.stk
  obtain ⟨hs8, hsw⟩ := F.self_where
  have hlay := env.layout
  have hsl := hw.stackLimit_ge
  have htp := hw.top_le
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (by omega)
  -- the store at `self + 16` and the words it keeps
  have hfar : ∀ x : Word, (x.toNat + 8 ≤ (R0 .x10).toNat + 16 ∨ (R0 .x10).toNat + 24 ≤ x.toNat) →
      (M.setMem (R0 .x10 + 16#64) (BitVec.ofNat 64 (fs.length + src.length))).getMem x = M.getMem x :=
    fun x hx => getMem_setMem_far (by rw [e16]; omega)
  have hsv' := hsv
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := hsv'
  have hslot : ∀ c : Word, ∀ k, (top + c).toNat = top.toNat - k → 8 ≤ k → k ≤ 176 →
      (M.setMem (R0 .x10 + 16#64) (BitVec.ofNat 64 (fs.length + src.length))).getMem (top + c) = M.getMem (top + c) :=
    fun c k hc h1 h2 => hfar _ (by
      rw [hc]
      rcases hsw with ⟨h1', -⟩ | ⟨-, h1', -⟩ <;> omega)
  have hwin : inWindow (R0 .x10 + 16#64) 8 = true := by
    rcases hsw with ⟨h1, h2'⟩ | ⟨h1, h2', -⟩
    · exact hw.stackObj (by rw [e16]; omega) (by rw [e16]; omega)
    · exact hw.heap (by rw [e16]; omega) (by rw [e16]; omega)
  have e1 := (hslot 18446744073709551608#64 8 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans v1
  have e2 := (hslot 18446744073709551600#64 16 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans v2
  have e3 := (hslot 18446744073709551592#64 24 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans v3
  have e4 := (hslot 18446744073709551584#64 32 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans v4
  have e5 := (hslot 18446744073709551576#64 40 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans v5
  have e6 := (hslot 18446744073709551568#64 48 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans v6
  have e7 := (hslot 18446744073709551560#64 56 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans v7
  have e8 := (hslot 18446744073709551552#64 64 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans v8
  have e9 := (hslot 18446744073709551544#64 72 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans v9
  have e10 := (hslot 18446744073709551536#64 80 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans v10
  have e11 := (hslot 18446744073709551528#64 88 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans v11
  have e12 := (hslot 18446744073709551520#64 96 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans v12
  have e13 := (hslot 18446744073709551512#64 104 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans v13
  have hpost := fun r' => exit_post (r' := r') F hsw e16 hc hpt hle hCp hPd hbuf hCl harr hA hperm hfresh happ hF hS
    hcap
  have hR := And.intro h2 h19
  rv_introT hR
  rv_symTH hp stop [258] with [hL]
  all_goals simp only [s8]
  · exact hwin
  · exact (hw.after hcode).noCodeAt hwin (by decide)
  have hsv2 : Saved top ret R0 (M.setMem (R0 .x10 + 16#64) (BitVec.ofNat 64 (fs.length + src.length))) :=
    ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩
  have hfr2 := (hpost fun _ => 0).1
  have hst2 := (hpost fun _ => 0).2.1
  have hpo2 := fun r' => (hpost r').2.2
  have hcd2 : (M.setMem (R0 .x10 + 16#64) (BitVec.ofNat 64 (fs.length + src.length))).code = m0.code := by
    simp only [MachineState.code_setMem, hcode]
  clear e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 hpost hslot hfar v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  generalize M.setMem (R0 .x10 + 16#64) (BitVec.ofNat 64 (fs.length + src.length)) = M' at *
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩ := hsv2
  rv_symTH hp with [hL]
  · exact abiRegs_rf w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
  · exact hpo2 _

end Rv64mc.ProofF.Layout.SpecExtend

/--
info: 'Rv64mc.ProofF.Layout.SpecExtend.exit_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.SpecExtend.exit_ok
