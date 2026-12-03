/-
  Rv64mcFaithful.ProofF.Layout.Concat.Call

  **A `spec_extend` call of `concat`** (pcs 105, 121, 137): from the state after `k` calls (`Stg … k`), the vector
  in the frame's slot and the `k`-th slice as the arguments, through `SpecExtendFormC` (`ContractTH.call`), to the
  state after `k + 1` calls. The vector's buffer is `own` (`oldBlocks` of its header), its elements' blocks `ebs`;
  the capacity is the total, so the reserve allocates nothing and the call's peak is the slice's clones
  (`spent_succ`); the callee's stop is `concat`'s, at the higher peak `concatP`.

  ## Main results

  * `call_ok`
-/

import Rv64mcFaithful.ProofF.Layout.Concat.Defs

namespace Rv64mc.ProofF.Layout.Concat

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat (Link tmpl)

/-- **The `k`-th `spec_extend` call**: the vector at `top - 88`, the `k`-th slice from the array, to the state after
`k + 1` calls; the callee's stop is `concat`'s. -/
theorem call_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS : Nat} {top ret : Word}
    {m0 : MachineState} {R0 : Reg → Word} {live : List Hole} {τ : Nat} {ss : List (List Form)}
    (F : Fx env p i L needS top m0 R0 live τ ss) {k pc : Nat} (hk : k < ss.length) {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) {Q : State rvIsa → Prop} {rest : List Frame}
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (concatP ss) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : Stg env top ret R0 m0 live τ ss k M g lv) (hc : rvIsa.callee p R tgt = some L.specExtend.idx)
    (h2 : R .x2 = top + 18446744073709551520#64) (h10 : R .x10 = vOf top)
    (h11 : R .x11 =
      m0.getMem (R0 .x11 + BitVec.ofNat 64 (GenF.Layouts.SliceE.byteSize * k + GenF.Layouts.SliceE.ptr)))
    (h12 : (R .x12).toNat = (R .x11).toNat + 24 * ss[k].length)
    (hk' : ∀ r' M' g' lv', Stg env top ret R0 m0 live τ ss (k + 1) M' g' lv' → AbiRegs (R .x2) R r' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc + 1, ret, top⟩ :: rest, r', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hcap, ⟨B, hB, hperm, hBl⟩, hA, hhi, hfr, hsv, hst, hcode⟩ := hS
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  have hstk := F.stk
  have hal := F.al
  have hsl := F.win.stackLimit_ge
  have hhe := F.win.heapEnd_le
  have hNlt := F.total_lt
  have hlen := len_pre hk
  have eV : (vOf top).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have eS : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have hcapN : memNat M (vOf top).toNat = ss.flatten.length := memNat_of_getMem hcap (by omega)
  obtain ⟨ebs, rfl⟩ := forms_own hB
  generalize hown : oldBlocks (memNat M (vOf top).toNat) (memNat M ((vOf top).toNat + 8)) 24 = own at hB hperm hBl
  have hnd : (own ++ ebs ++ live).Nodup := hperm.nodup_iff.1 (canon_nodup hA.1.2.2.1)
  have hlvb : ∀ b ∈ lv, b.stop ≤ env.alloc.top := fun b hb => by
    have hk := hA.1.2.2.1.block b hb
    have := hA.1.2.1
    omega
  have hownB : ∀ b ∈ own, b ∈ lv := fun b hb =>
    hperm.mem_iff.2 (List.mem_append_left _ (List.mem_append_left _ hb))
  have hliveL : ∀ b ∈ live, b ∈ lv := fun b hb => hperm.mem_iff.2 (List.mem_append_right _ hb)
  have hlnown : ∀ b ∈ live, b ∉ own := fun b hb ho => (hBl b (List.mem_append_left _ ho)).1 hb
  -- the call's arguments
  have u2 : updReg R .x1 rv .x2 = top + 18446744073709551520#64 := (upd_ne (by decide)).trans h2
  have u10 : updReg R .x1 rv .x10 = vOf top := (upd_ne (by decide)).trans h10
  have u11 : updReg R .x1 rv .x11 = R .x11 := upd_ne (by decide)
  have u12 : updReg R .x1 rv .x12 = R .x12 := upd_ne (by decide)
  obtain ⟨sbs, hsl', hsbs⟩ := F.slice_kept hfr hk
  obtain ⟨-, -, -, -, hall⟩ := F.pre
  obtain ⟨-, hsrc, -⟩ := hall k hk
  rw [F.hsp] at hsrc
  simp only [GenF.Layouts.Form.byteSize] at hsrc
  rw [← h11] at hsrc hsl'
  refine ContractTH.call (F.hse (ss.take k).flatten ss[k] ebs) (live := lv) (own := own)
    (τ := τ + spentC ss k) F.hp hi hc (by rw [h2, eS]; omega) hst (by rw [h2, eS]; omega)
    ((F.win.after hcode).callee (by rw [h2, eS]; omega)) hA hownB hhi ?_ ?_ ?_
  · -- `SpecExtendPre`
    rw [SpecExtendPre, u2, u10, u11, u12]
    refine ⟨⟨by rw [eV]; omega, .inl ⟨by rw [eS, eV]; omega, by rw [eV]; simp only [GenF.Layouts.Vec.byteSize]; omega⟩⟩,
      hown.symm, hB, fun b hb => ⟨hperm.mem_iff.2 (List.mem_append_left _ (List.mem_append_right _ hb)),
        fun ho => ?_,
        .inr (by
          have := hlvb b (hperm.mem_iff.2 (List.mem_append_left _ (List.mem_append_right _ hb)))
          rw [eV]; omega)⟩,
      h12, ?_, ?_, sbs, hsl', fun b hb => ⟨hliveL b (hsbs b hb), hlnown b (hsbs b hb),
        .inr (by have := hlvb b (hliveL b (hsbs b hb)); rw [eV]; omega)⟩⟩
    · exact (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 b ho b hb rfl
    · rcases hsrc with h0 | ⟨h8, ⟨h3, h4⟩ | ⟨b, hbl, -, h3, h4⟩⟩
      · exact .inl (by simp only [GenF.Layouts.Form.byteSize]; omega)
      · exact .inr ⟨h8, .inl ⟨by rw [eS]; omega, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
      · exact .inr ⟨h8, .inr ⟨b, hliveL b hbl, hlnown b hbl, h3, by simp only [GenF.Layouts.Form.byteSize]; omega⟩⟩
    · rcases hsrc with h0 | ⟨-, ⟨h3, -⟩ | ⟨b, hbl, -, -, h4⟩⟩
      · exact .inl (List.eq_nil_of_length_eq_zero (by omega))
      · exact .inr (.inl (by rw [eV]; simp only [GenF.Layouts.Vec.byteSize]; omega))
      · have := F.live_bound hbl
        exact .inr (.inr (by rw [eV, h12]; omega))
  · -- the callee's stop is `concat`'s
    intro fr st r' m' ⟨h10', hr⟩
    refine hstop fr st r' m' ⟨h10', fun hroom => hr ?_⟩
    have hsp := spent_succ hk
    have hle := spent_le ss (k + 1)
    rw [u10, hcapN] at *
    unfold Room at hroom ⊢
    unfold specExtendP reserveP
    split_ifs <;> omega
  · -- the state after the call
    intro r' m' g' live' hA' hrel ⟨bufs, bs', hB', hbs', hlive', hfresh, hcap'⟩ habi hfr' hst' hcode'
    rw [u10] at hB' hcap'
    rw [hcapN] at hcap'
    unfold specExtendCap at hcap'
    split_ifs at hcap' with hcc
    swap; · omega
    have hD : specExtendP (ss.take k).flatten ss[k] (memNat M (updReg R .x1 rv .x10).toNat) + (τ + spentC ss k) =
        τ + spentC ss (k + 1) := by
      rw [u10, hcapN, ← spent_succ hk]
      unfold specExtendP reserveP
      split_ifs
      omega
    have hperm' : live'.Perm (bs' ++ live) := by
      have h1 : (lv.diff own).Perm (ebs ++ live) := by
        have := hperm.diff_right own
        rwa [List.append_assoc, append_diff_self] at this
      refine hlive'.trans ((List.Perm.append_left bufs h1).trans ?_)
      rw [← List.append_assoc]
      exact List.Perm.append_right live hbs'.symm
    have hB'l : ∀ b ∈ bs', b ∉ live ∧ b.stop ≤ τ + spentC ss (k + 1) := fun b hb => by
      have hsp := spent_le ss (k + 1)
      have hmono : spentC ss k ≤ spentC ss (k + 1) := by rw [← spent_succ hk]; omega
      rcases List.mem_append.1 (hbs'.mem_iff.1 hb) with hb | hb
      · rcases hfresh b hb with hn | ho
        · refine ⟨fun hl => hn (hliveL b hl), ?_⟩
          have := hrel.2 b (hlive'.mem_iff.2 (List.mem_append_left _ hb)) hn
          omega
        · have := hBl b (List.mem_append_left _ ho); exact ⟨this.1, by omega⟩
      · have := hBl b (List.mem_append_right _ hb); exact ⟨this.1, by omega⟩
    have hW : ∀ a, ¬ StepW env live top a →
        ¬ HeapW env lv own FormOut (updReg R .x1 rv) M a := fun a ha hw => ha (by
      rcases hw with ⟨h1, h3⟩ | ⟨h1, h3⟩ | h1 | ⟨h1, h3, hp⟩
      · rw [u2, eS] at h3; exact StepW.stack h1 (by omega)
      · rw [u10, eV] at h1 h3; exact StepW.stack (by omega) (by simp only [GenF.Layouts.Form.byteSize] at h3; omega)
      · exact .inr (.inr (.inl h1))
      · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, _, hm⟩ => hp ⟨b, hliveL b hb, hlnown b hb, hm⟩⟩)))
    have hkeep : ∀ c : Word, ∀ n, (top + c).toNat = top.toNat - n → 8 ≤ n → n ≤ 64 →
        m'.getMem (top + c) = M.getMem (top + c) := fun c n hc h1 h3 =>
      HeapW.keeps hfr' (by rw [u2, eS, hc]; omega)
        (by unfold FormOut; rw [u10, eV, hc]; simp only [GenF.Layouts.Form.byteSize]; omega)
        (by rw [hc]; omega) (by rw [hc]; omega)
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hsv
    refine hk' r' m' g' live' ⟨getMem_of_memNat hcap', ⟨bs', ?_, hperm', hB'l⟩, hA', ?_,
      fun a ha => (hfr' a (hW a ha)).trans (hfr a ha),
      ⟨(hkeep _ 8 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s1,
        (hkeep _ 16 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s2,
        (hkeep _ 24 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s3,
        (hkeep _ 32 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s4,
        (hkeep _ 40 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s5,
        (hkeep _ 48 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s6,
        (hkeep _ 56 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s7,
        (hkeep _ 64 (toNat_neg rfl (by omega)) (by omega) (by omega)).trans s8⟩, hst', hcode'.trans hcode⟩
      (abiRegs_upd habi)
    · rw [flatten_take_succ hk]; exact hB'
    · obtain ⟨h0, hA0, hτ0⟩ := F.hheap
      exact hi_le_new env.alloc_ok.2.1 hA0 hτ0 hA'
        (fun b hb hbl => (hB'l b (by
          rcases List.mem_append.1 (hperm'.mem_iff.1 hb) with h | h
          · exact h
          · exact absurd h hbl)).2)
        fun b _ hbl => (F.live_bound hbl).2.2.1

end Rv64mc.ProofF.Layout.Concat

/--
info: 'Rv64mc.ProofF.Layout.Concat.call_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Concat.call_ok
