/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Head

  **A source form's clone begins** (labels 50 to 78): source form `k` read at `begin + 24 k`; an empty one goes to
  the store (`Sf`, the dangling pointer `8`); else its terms' buffer of `40 len` bytes is allocated (`site_ok`; on
  `Err` the run halts, without `Room` for the peak, `site_err`), `q` kept at `sp + 40`, to the inner loop's head
  with no term cloned (`Cl k 0`).

  ## Main results

  * `src_form`: source form `k`'s header and terms as read in memory
  * `head_ok`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Site

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

/-- **Source form `k`** in memory: its header at `B = begin + 24 k` (length `len`, terms' pointer `fp`, capacity
`cf`, the buffer's block `bf`, its terms' monomial blocks `ebf`), the header's words where the slice lies. -/
theorem src_form {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top : Word}
    {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {fs src : List Form}
    {ebsL : List (List Hole)} {sbs : List Hole}
    (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {M : MachineState}
    (hsl : FormSliceAtH M (R0 .x11) src sbs) {k : Nat} (hk : k < src.length) :
    ∃ cf bf ebf, (R0 .x11 + BitVec.ofNat 64 (24 * k)).toNat = (R0 .x11).toNat + 24 * k ∧
      (R0 .x11).toNat + 24 * src.length < 2 ^ 64 ∧ (R0 .x11).toNat % 8 = 0 ∧
      ((top.toNat ≤ (R0 .x11).toNat ∧ (R0 .x11).toNat + 24 * src.length ≤ 0xc0000000) ∨
        ∃ b ∈ live, b ∉ own ∧ b.addr ≤ (R0 .x11).toNat ∧ (R0 .x11).toNat + 24 * src.length ≤ b.stop) ∧
      M.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k)) = BitVec.ofNat 64 cf ∧
      M.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k) + 16#64) = BitVec.ofNat 64 src[k].terms.length ∧
      src[k].terms.length ≤ cf ∧ cf < 2 ^ 64 ∧
      (M.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k) + 8#64)).toNat + 40 * cf < 2 ^ 64 ∧
      BufH (M.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k) + 8#64)) (40 * cf) bf ∧
      ArrH 40 TermAtH M (M.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k) + 8#64)) src[k].terms ebf ∧
      (∀ b ∈ bf ++ ebf.flatten, b ∈ sbs) := by
  obtain ⟨ebsS, hsn, harrS, hsbsE⟩ := formSliceAtH_arr hsl
  have hfS := harrS.2 k hk (by rw [harrS.1]; exact hk)
  unfold FormAtH at hfS
  rw [show R0 .x11 + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 GenF.Layouts.Form.terms =
    R0 .x11 + BitVec.ofNat 64 (24 * k) from BitVec.add_zero _] at hfS
  obtain ⟨cf, bf, ebf, hc, hl, hle, hlt, hov, hbuf, harr, hbs⟩ := VecAtH.arr hfS
  have hsrc := F.hsrc
  have hne : 24 * src.length ≠ 0 := by omega
  obtain ⟨h8, hwh⟩ := hsrc.resolve_left hne
  refine ⟨cf, bf, ebf, toNat_add_ofNat (by omega), hsn, h8, ?_, by simpa using hc, hl, hle, hlt, hov, hbuf,
    harr, fun b hb => ?_⟩
  · rcases hwh with h | ⟨b, hb, hbo, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨b, hb, hbo, h1, h2⟩
  · rw [hsbsE]
    exact List.mem_flatten.2 ⟨_, List.getElem_mem _, hbs ▸ hb⟩

set_option rv_sym.heap true in
/-- **A source form's clone begins** (label 50): to the store for an empty form, else to the inner loop's head with
the terms' buffer allocated; the run stops only without `Room` for the peak. -/
theorem head_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top ret : Word}
    {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {fs src : List Form}
    {ebsL : List (List Hole)} {sbs : List Hole}
    (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {Q : State rvIsa → Prop}
    {rest : List Frame} {k : Nat}
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (specExtendP fs src (memNat m0 (R0 .x10).toNat)) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hsf : ∀ R M, Sf env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src
      ebsL sbs k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩)
    (hcl : ∀ R M, Cl env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src
      ebsL sbs k 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M : MachineState)
    (hO : Ou env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src ebsL sbs
      k R M) (h25 : R .x25 = BitVec.ofNat 64 k) (hk : k < src.length) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨Cp, Pd, bufB, C, g, lv, h2, h19, h27, hOM⟩ := hO
  have hOM' := hOM
  obtain ⟨s8, s16, s24, s32, hsv, hc0, hpt, hln, hle, hCp, hPd, hbuf, hkn, hCl, harr, hsl, hA, hperm, hhi, hfresh,
    happ, hF, hS, hcode, -⟩ := hOM'
  have hp := F.hp
  have hL := F.hL
  have hw := F.win
  have hstk := F.stk
  have htp := hw.top_le
  have hsl' : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have ha := F.haff g.list.holes
  have hh := F.hhalt
  have I := imgFacts F.hae
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, -, -⟩ := I
  obtain ⟨cf, bf, ebf, eB, hsn, hb8, hwh, hcf, hlenw, hlecf, hcflt, hfpn, hbf, harrf, hbfs⟩ := src_form F hsl hk
  have h24 : 24 * k < 2 ^ 64 := by omega
  have hnd := F.nodup
  have hcan := hA.1.2.2.1
  have hgb := hA.1.1
  have hgt := hA.1.2.1
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hheL := hw.heapEnd_le
  have hsg := hw.stackLimit_ge
  have hlvS : ∀ b ∈ live, b ∉ own → b ∈ lv := fun b hb hbo =>
    hperm.mem_iff.2 (List.mem_append_right _ ((hnd.mem_sdiff_iff).2 ⟨hb, hbo⟩))
  have e8 : (R0 .x11 + BitVec.ofNat 64 (24 * k) + 8#64).toNat = (R0 .x11).toNat + 24 * k + 8 := by
    rw [toNat_add_ofNat (by rw [eB]; omega), eB]
  have e16 : (R0 .x11 + BitVec.ofNat 64 (24 * k) + 16#64).toNat = (R0 .x11).toNat + 24 * k + 16 := by
    rw [toNat_add_ofNat (by rw [eB]; omega), eB]
  have hwin : ∀ y : Word, (R0 .x11).toNat ≤ y.toNat → y.toNat + 8 ≤ (R0 .x11).toNat + 24 * src.length →
      inWindow y 8 = true := fun y h1 h2 => by
    rcases hwh with ⟨h3, h4⟩ | ⟨b, hb, hbo, h3, h4⟩
    · exact hw.stackObj (by omega) (by omega)
    · have hk' := hcan.block b (hlvS b hb hbo)
      simp only [Hole.stop] at hk' h4
      exact hw.heap (by omega) (by omega)
  have hf : src[k]? = some src[k] := List.getElem?_eq_getElem hk
  generalize src[k] = f at hf hlenw hlecf harrf
  have hlen64 : f.terms.length < 2 ^ 64 := by omega
  -- the source terms' buffer lies in the heap when the form is not empty
  have hcfb : 0 < f.terms.length → 40 * cf + 8 ≤ 2 ^ 63 := fun h => by
    rcases hbf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    · have hb := hbfs b (by simp)
      have hk' := hcan.block b (hlvS b (F.hsbs b hb).1 (F.hsbs b hb).2.1)
      have := le_alignSize' (40 * cf)
      simp only [Hole.stop] at hk'
      omega
  have hR := And.intro h2 (And.intro h19 (And.intro h27 h25))
  rv_introT hR
  rv_symTH hp stop [184, 76] with [hL] using [ha, hh]
  all_goals simp only [s32, sh43_ofNat h24] at *
  · exact hwin _ (by rw [e16]; omega) (by rw [e16]; omega)
  · rw [e16]; omega
  · -- an empty form
    have hl0 : f.terms.length = 0 := by
      have := congrArg BitVec.toNat (hlenw.symm.trans hc)
      rwa [toNat_ofNat_lt' hlen64] at this
    have hnil : f.terms = [] := List.eq_nil_of_length_eq_zero hl0
    refine hsf _ _ ⟨Cp, Pd, bufB, C, g, lv, M, f, 8#64, [], [], g, lv, hOM, hf, FrameW.refl _ _, hS, hcode,
      rfl, rfl, rfl, rfl, hlenw, rfl, by rw [hl0]; exact BufH.nil _, by rw [hl0]; decide, by rw [hl0]; rfl,
      by rw [hnil]; exact ArrH.nil, hA, by simp, ?_, fun b hb => by simp at hb⟩
    have hmn := spent_mono (res := reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) (src := src)
      (show k ≤ k + 1 by omega)
    omega
  · exact hwin _ (by rw [e8]; omega) (by rw [e8]; omega)
  · rw [e8]; omega
  · have hH := hA.2.2.2.2.2.2
    rw [i3, i4, i1, i6] at hH
    exact hH
  · have := (holesOk_of_canon hcan).1; rw [hgb, hgt] at this; exact this
  · exact (holesOk_of_canon hcan).2
  · rw [i1]; decide
  · rw [i1, i2]; decide
  · exact ⟨1, rfl⟩
  · rw [hlenw, sh53' (by rw [toNat_ofNat_lt' hlen64]; omega), toNat_ofNat_lt' hlen64]
    have hl0 : f.terms.length ≠ 0 := fun h => hc (by rw [hlenw, h])
    have := hcfb (by omega)
    show _ + 8 ≤ _
    omega
  · -- the halt: no room for the terms' buffer
    have hl0 : f.terms.length ≠ 0 := fun h => hc_1 (by rw [hlenw, h])
    have hsz : (M.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k) + 16#64) <<< 5 +
        M.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k) + 16#64) <<< 3).toNat = 40 * f.terms.length := by
      rw [hlenw, sh53' (by rw [toNat_ofNat_lt' hlen64]; omega), toNat_ofNat_lt' hlen64]
    have hnr := site_err (r' := r1) (sz := 40 * f.terms.length) hA hret1_14 hret1_16 hhi htp (by omega) rfl
      rfl hsz hc
    intro hr
    apply hnr
    have h1 := bufCost_le_clone (f := f) (by omega)
    have h2 := spent_succ (res := reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) hf
    have h3 := spent_mono (res := reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) (src := src)
      (show k + 1 ≤ src.length by omega)
    rw [specExtendP_eq] at hr
    unfold Room at hr ⊢
    omega
  · -- a nonempty form: its terms' buffer allocated, `q` kept at `sp + 40`
    have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
    have hw136 : Wf env top lv (top + 18446744073709551480#64) := by
      refine .inr (.inl ⟨?_, ?_⟩) <;> rw [e136] <;> omega
    have hs136 : env.stackLimit.toNat ≤ (top + 18446744073709551480#64).toNat := by rw [e136]; omega
    have hl0 : f.terms.length ≠ 0 := fun h => hc_1 (by rw [hlenw, h])
    have hsz : (M.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k) + 16#64) <<< 5 +
        M.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k) + 16#64) <<< 3).toNat = 40 * f.terms.length := by
      rw [hlenw, sh53' (by rw [toNat_ofNat_lt' hlen64]; omega), toNat_ofNat_lt' hlen64]
    obtain ⟨qn, g', -, hq, hA', hn, hhi', ⟨hqb, hqt, -⟩, hfrW⟩ := site_ok (r' := r1)
      (sz := 40 * f.terms.length) F.hae hA hret1_14 hret1_16 hhi (fun b hb => hb) hsl' htp rfl
      (by rw [i1]; rfl) rfl hsz hc
    have hcan' := hA'.1.2.2.1
    have hb'k := hcan'.block _ (List.mem_cons_self ..)
    have hstop' := hcan'.stop_le_hi (List.mem_cons_self ..)
    have hmn := spent_succ (res := reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) hf
    have hbc := bufCost_le_clone (f := f) (by omega)
    have hbuf40 : bufCost 40 f.terms.length = alignSize (40 * f.terms.length) := by
      simp only [bufCost, hl0, ite_false]
    obtain ⟨-, hsw⟩ := F.self_where
    have hstA : (2684362760#64 : Word).toNat < env.staticLo.toNat ∨
        env.staticHi.toNat ≤ (2684362760#64 : Word).toNat := by
      have h5 := env.alloc_ok.2.2.2.2
      rw [i1, i2] at h5
      show 2684362760 < _ ∨ _ ≤ 2684362760
      omega
    refine hcl _ _ ⟨Cp, Pd, bufB, C, g, lv, M, f, M.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k) + 8#64),
      m1.getMem (top + 18446744073709551488#64), [⟨qn, alignSize (40 * f.terms.length)⟩], [], g',
      ⟨qn, alignSize (40 * f.terms.length)⟩ :: lv, hOM, hf, hfrW.setMem hw136,
      EnvH.static_setMem_stack (EnvH.static_setMem hret1_15 hstA) hs136,
      by simp only [MachineState.code_setMem, hret1_17, hcode], rfl, rfl, rfl, rfl, rfl, hlenw, ?_, ?_, ?_, rfl,
      MachineState.getMem_setMem_eq, ?_, ?_, ?_, ?_, rfl,
      by rw [List.take_zero]; exact ArrH.nil, ?_, by simp, ?_, ?_⟩
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [hsz, Nat.sub_zero, toNat_ofNat_lt' (by omega)]
    · simp only [Tactic.rf]; rw [hlenw, Nat.sub_zero]
    · simp only [Tactic.rf, Nat.mul_zero]; exact (BitVec.add_zero _).symm
    · exact Nat.pos_of_ne_zero hl0
    · exact .inr ⟨Nat.mul_pos (by decide) (Nat.pos_of_ne_zero hl0), _, rfl, hq.symm, rfl⟩
    · have h1 := le_alignSize' (40 * f.terms.length)
      have h2 := hw.heapEnd_le
      rw [hq]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left h1 qn) hqt) (by omega)
    · exact Nat.pos_of_ne_zero hl0
    · refine allocAt_keep (W := fun y => y = top + 18446744073709551480#64) hA'
        (FrameW.setMem (FrameW.refl _ _) rfl) fun y hy => ?_
      subst hy; rw [e136]; exact ⟨by rw [i1]; omega, by omega⟩
    · simp only [List.take_zero, mcost, List.map_nil, List.sum_nil, Nat.add_zero, hbuf40]
      omega
    · intro b hb
      simp only [List.flatten_nil, List.append_nil, List.mem_singleton] at hb
      subst hb
      refine ⟨hn, ?_, fun _ => by simp only [Hole.stop] at hstop' ⊢; omega, ?_⟩
      · by_cases h1 : (⟨qn, alignSize (40 * f.terms.length)⟩ : Hole) ∈ live
        · by_cases h2 : (⟨qn, alignSize (40 * f.terms.length)⟩ : Hole) ∈ own
          · exact .inr h2
          · exact absurd (hlvS _ h1 h2) hn
        · exact .inl h1
      · rcases hsw with ⟨h1, -⟩ | ⟨-, -, bh, hbh, hbho, hb1, hb2⟩
        · simp only [Hole.stop] at hb'k ⊢; omega
        · have hne : (⟨qn, alignSize (40 * f.terms.length)⟩ : Hole) ≠ bh :=
            fun e => hn (e ▸ hlvS bh hbh hbho)
          have hd := canon_disj hcan' (List.mem_cons_self ..) (List.mem_cons_of_mem _ (hlvS bh hbh hbho)) hne
          simp only [Disj, Hole.stop] at hd hb2 ⊢
          omega

end Rv64mc.ProofF.Layout.SpecExtend

/--
info: 'Rv64mc.ProofF.Layout.SpecExtend.head_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.SpecExtend.head_ok
