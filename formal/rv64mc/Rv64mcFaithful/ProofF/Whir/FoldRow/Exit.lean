/-
  Rv64mcFaithful.ProofF.Whir.FoldRow.Exit

  **`fold_row`'s assert and return** (labels 922 to 969): `assert_eq!(len, 1)` stops through `assert_failed`
  (`AbortsH`) exactly where the Model fails; else `values[0]` is read, the buffer freed (`deallocate` through
  `DeallocSpecTC`, as `Drop.VecVecForm.free_contract`, then `used -= size`), the saves restored and `values[0]`
  returned.

  ## Main results

  * `live_disj`, `exi_facts`, `exit2`, `exit`
-/

import Rv64mcFaithful.ProofF.Whir.FoldRow.Defs
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.Free
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.State

namespace Rv64mc.ProofF.Whir.FoldRow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Whir.FoldRow (Link tmpl)

theorem live_disj {l : List Hole} (h : l.Pairwise Disj) {b c : Hole} (hb : b ∈ l) (hc : c ∈ l) (hne : b ≠ c) :
    Disj b c := by
  induction l with
  | nil => simp at hb
  | cons x t ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 hb with hbx | hbt <;> rcases List.mem_cons.1 hc with hcx | hct
    · exact absurd (hbx.trans hcx.symm) hne
    · subst hbx; exact h.1 c hct
    · subst hcx; exact (h.1 b hbt).symm
    · exact ih h.2 hbt hct

/-- **The assert's frame words**, one by one. -/
theorem exi_facts {M : MachineState} {top ret : Word} {regs : Reg → Word} {n : Nat}
    (h : FrameAt M top (saves top ret regs ++ [(top + 0xfffffffffffffe08#64, regs .x10),
      (top + 0xfffffffffffffe38#64, BitVec.ofNat 64 n)])) (ht : 0x200 ≤ top.toNat) :
    M.getMem (top + 0xfffffffffffffff8#64) = ret ∧ M.getMem (top + 0xfffffffffffffff0#64) = regs .x8 ∧
    M.getMem (top + 0xffffffffffffffe8#64) = regs .x9 ∧ M.getMem (top + 0xffffffffffffffe0#64) = regs .x18 ∧
    M.getMem (top + 0xffffffffffffffd8#64) = regs .x19 ∧ M.getMem (top + 0xffffffffffffffd0#64) = regs .x20 ∧
    M.getMem (top + 0xffffffffffffffc8#64) = regs .x21 ∧ M.getMem (top + 0xffffffffffffffc0#64) = regs .x22 ∧
    M.getMem (top + 0xffffffffffffffb8#64) = regs .x23 ∧ M.getMem (top + 0xffffffffffffffb0#64) = regs .x24 ∧
    M.getMem (top + 0xffffffffffffffa8#64) = regs .x25 ∧ M.getMem (top + 0xffffffffffffffa0#64) = regs .x26 ∧
    M.getMem (top + 0xffffffffffffff98#64) = regs .x27 ∧ M.getMem (top + 0xfffffffffffffe08#64) = regs .x10 ∧
    M.getMem (top + 0xfffffffffffffe38#64) = BitVec.ofNat 64 n := by
  obtain ⟨X, hmem⟩ := h
  simp only [saves, List.cons_append, List.nil_append, wr] at hmem
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rv_mem; rfl)

set_option rv_sym.heap true in
/-- **The epilogue** (labels 942 to 958): the saves restored, `values[0]` returned. -/
theorem exit2 {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    {Wr : (Reg → Word) → MachineState → Word → Prop} (hlim : env.stackLimit.toNat + 0x200 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (hk : ∀ r' m', HoldsTH.post env Post Wr ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {R : Reg → Word} {M : MachineState} {u0 u1 : Word} (h2 : R .x2 = top + 0xfffffffffffffe00#64)
    (h8 : R .x8 = u0) (h9 : R .x9 = u1)
    (hsv : ∀ a : Word, top + 0xffffffffffffff98#64 ≤ a → M.getMem a = (wr M (saves top ret regs)).getMem a)
    (hF : FrameW (Wr regs m) m M) (hS : env.Static M) (hcode : M.code = m.code)
    (hpost : ∀ r' : Reg → Word, r' .x10 = u0 → r' .x11 = u1 → Post regs m r' M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1884, ret, top⟩ :: rest, R, M⟩ := by
  simp only [saves, wr] at hsv
  have hR := And.intro h2 (And.intro h8 h9)
  rv_introT hR
  rv_symTH hp stop [] with [hlim]
  · exact hF
  · exact hpost _ (by simp only [Tactic.rf_get_x10]) (by simp only [Tactic.rf_get_x11])

open Rv64mc.ProofF.Drop.VecVecForm (free_contract free_step allocA freePre_intro) in
set_option rv_sym.heap true in
theorem exit {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hDa : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needD needA need : Nat} (hD : Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx needD)
    (hA : AbortsH env p L.assertFailedUsizeUsize.idx needA) (hnD : 0x200 + needD ≤ need)
    (hnA : 0x200 + needA ≤ need) {Q : State rvIsa → Prop} {ret top P : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} {n0 : Nat} {values : List E} {rs : List FoldRound}
    {live own : List Hole} {τ cap : Nat} {h : LHeap}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : WindowsH env top m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room env.alloc τ 0 ∨ FoldFail values rs live own τ regs m) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env
        (fun regs m r' m' => HeapPost env.alloc live own τ 0 (FoldPost values rs live own τ regs m r' m') m')
        (HeapW env live own fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {R : Reg → Word} {M : MachineState}
    (hE : ExI env top ret P regs m n0 (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values) R M)
    (hhc : M.getMem (regs .x10) = BitVec.ofNat 64 cap) (hhp : M.getMem (regs .x10 + 8#64) = P)
    (hA0 : AllocAt env.alloc M h live) (hvl : values.length < 2 ^ 64) (hcap : values.length ≤ cap)
    (hbo : 0 < values.length →
      (⟨P.toNat, alignSize (16 * cap)⟩ : Hole) ∈ live ∧ own = [⟨P.toNat, alignSize (16 * cap)⟩])
    (hc64 : 16 * cap < 2 ^ 64)
    (hPv : 0 < values.length → P.toNat % 8 = 0 ∧ env.alloc.bottom ≤ P.toNat ∧ P.toNat + 16 * cap ≤ env.alloc.top)
    (hhd : top.toNat ≤ (regs .x10).toNat) (hh24 : (regs .x10).toNat + 24 ≤ 0xc0000000)
    (hh8 : (regs .x10).toNat % 8 = 0) (hsp : regs .x2 = top) (hn0c : n0 ≤ cap) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1844, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨h2, hB, hF, hcode, hS, hFW⟩ := hE
  have hlim : env.stackLimit.toNat + 0x200 ≤ top.toNat := by omega
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, s10, s38⟩ := exi_facts hF (by omega)
  have hR := h2
  rv_introT hR
  have hfl := foldl_len_le (BF64.ofBitVec (regs .x11)) rs values
  rv_symTH hp stop [1854] with [hL, hlim] using [hA]
  · right
    rw [s38] at hc
    have hl1 : (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values).length ≠ 1 := fun h1 =>
      hc (by rw [h1])
    unfold FoldFail Model.foldRowRust
    split
    · rename_i v hv
      rw [hv] at hl1
      exact absurd rfl hl1
    · rfl
  rw [s38] at hc
  have hl1 : (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values).length = 1 := by
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat] at this
    omega
  refine total_upd .x10 (v := regs .x10) ?_ ?_
  · rv_mem
    exact s10
  have hsl := hW.stackLimit_ge
  have hht := hW.heapEnd_le
  have hbot := hW.heap_ge
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have p8 : (P + 8#64).toNat = P.toNat + 8 := toNat_add_ofNat (by omega)
  have t190 : (top + 0xffffffffffffff90#64).toNat = top.toNat - 0x70 := toNat_neg rfl (by omega)
  obtain ⟨hP8, hPb, hPt⟩ := hPv (by have := hfl; omega)
  obtain ⟨hb, hown⟩ := hbo (by have := hfl; omega)
  have hlen1 := hl1
  rw [List.length_eq_one_iff] at hlen1
  obtain ⟨v, hv⟩ := hlen1
  have b0 := hB 0 (by rw [hv]; simp)
  simp only [hv, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero, Nat.mul_zero, List.getElem_singleton]
    at b0
  obtain ⟨b0, b1⟩ := b0
  rv_symTH hp stop [1856] with [hL, hlim]
  refine total_upd .x11 (v := P) ?_ ?_
  · rv_mem
    exact hhp
  rv_symTH hp stop [1858] with [hL, hlim]
  refine total_upd .x13 (v := BitVec.ofNat 64 cap) ?_ ?_
  · rv_mem
    exact hhc
  rv_symTH hp stop [1862] with [hL, hlim]
  all_goals try first | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩) | omega
  refine total_upd .x8 (v := (Model.limbs v).1) ?_ ?_
  · rv_mem
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact b0
  refine total_upd .x9 (v := (Model.limbs v).2) ?_ ?_
  · rv_mem
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact b1
  have hal8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hDa
  have hcap1 : 1 ≤ cap := by have := hfl; rw [hl1] at this; omega
  have hA1 : AllocAt env.alloc (M.setMem (top + 0xffffffffffffff90#64) (M.getMem (top + 0xfffffffffffffe38#64))) h
      live := allocAt_keep hA0 ((FrameW.refl _ _).setMem (W := fun a => a = top + 0xffffffffffffff90#64) rfl)
    fun a ha => by subst ha; have hss := env.stat_le_stack; rw [t190]; omega
  rv_symTH hp stop [1884] with [hL, hlim] using [free_contract hae hD h live ⟨P.toNat, alignSize (16 * cap)⟩]
  · exact absurd hc (by
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat] at this
      omega)
  · refine freePre_intro hA1 hb ?_ ?_ ?_ ?_
    · rv_mem; rw [hal8]; rfl
    · rv_mem; rfl
    · rv_mem; rfl
    · rv_mem
      have : (BitVec.ofNat 64 cap <<< 4).toNat = 16 * cap := by
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
      rw [this]
  have f1 := hret1_14
  obtain ⟨⟨h', hA'⟩, hw⟩ := free_step hae hA1 hb (by rv_mem; rw [hal8]; rfl) (by rv_mem; rfl)
    (by rv_mem
        have : (BitVec.ofNat 64 cap <<< 4).toNat = 16 * cap := by
          rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
        rw [this]) hret1_14 hret1_16
  rw [hal8]
  have hss := env.stat_le_stack
  have esp : (top + 0xfffffffffffffe00#64).toNat = top.toNat - 0x200 := toNat_neg rfl (by omega)
  -- the frame's words read back through the free
  have fk : ∀ a : Word, top.toNat - 0x200 ≤ a.toNat → a.toNat < top.toNat →
      (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem a = (M.setMem (top + 0xffffffffffffff90#64)
        (M.getMem (top + 0xfffffffffffffe38#64))).getMem a := fun a h1 h2 => by
    by_contra hne
    rcases hw a hne with ⟨-, h3⟩ | ⟨h3, h4⟩ | ⟨h3, h4, -⟩
    · simp only [updReg_apply, Tactic.rf_get_x2, reduceCtorEq, ite_false] at h3
      omega
    · omega
    · omega
  have fk' : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → k ≤ 0x68 →
      (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem (top + c) = M.getMem (top + c) := fun c k hc hk => by
    have e : (top + c).toNat = top.toNat - k := toNat_neg hc (by omega)
    have t90 : (top + 0xffffffffffffff90#64).toNat = top.toNat - 0x70 := toNat_neg rfl (by omega)
    have h1 := fk (top + c) (by omega) (by omega)
    rw [h1, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have fk1 : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → k ≤ 0x68 → m1.getMem (top + c) = M.getMem (top + c) :=
      fun c k hc hk => by
    have e : (top + c).toNat = top.toNat - k := toNat_neg hc (by omega)
    have ea : allocA.toNat = 0xa0002008 := rfl
    have hheap : env.alloc.heap = 0xa0002008 := by rw [hae]; rfl
    have := fk' c k hc hk
    rwa [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))] at this
  have hpw : live.Pairwise Disj := (List.pairwise_append.1 hA0.1.2.2.1.disj).2.1
  have hbs := le_alignSize (16 * cap)
  refine exit2 hp hlim hal hW hk (by rv_mem; rfl) (by rv_mem; rfl) (by rv_mem; rfl) ?sv ?fw (by
    have h1 := hret1_15
    have wf := hW.winFacts
    unfold WinFacts at wf
    have hheap : env.alloc.heap = 0xa0002008 := by rw [hae]; rfl
    have hstat : env.alloc.statSize = 48 := by rw [hae]; rfl
    exact env.static_setMem h1 (by have : allocA.toNat = 0xa0002008 := rfl; rw [this]; omega)) ?code ?post
  case sv =>
    refine fun a _ => wr_self (fun _ => rfl) ?_ a
    simp only [saves, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨by rw [fk' _ 8 rfl (by omega)]; exact s1, by rw [fk' _ 16 rfl (by omega)]; exact s8,
      by rw [fk' _ 24 rfl (by omega)]; exact s9, by rw [fk' _ 32 rfl (by omega)]; exact s18,
      by rw [fk' _ 40 rfl (by omega)]; exact s19, by rw [fk' _ 48 rfl (by omega)]; exact s20,
      by rw [fk' _ 56 rfl (by omega)]; exact s21, by rw [fk' _ 64 rfl (by omega)]; exact s22,
      by rw [fk' _ 72 rfl (by omega)]; exact s23, by rw [fk' _ 80 rfl (by omega)]; exact s24,
      by rw [fk' _ 88 rfl (by omega)]; exact s25, by rw [fk' _ 96 rfl (by omega)]; exact s26,
      by rw [fk' _ 104 rfl (by omega)]; exact s27⟩
  case code =>
    rw [MachineState.code_setMem, hret1_17, MachineState.code_setMem]; exact hcode
  case fw =>
    intro a ha
    have hsW : ∀ x : Word, env.stackLimit.toNat ≤ x.toNat → x.toNat < top.toNat →
        HeapW env live own (fun _ _ _ => False) regs m x := fun x h1 h2 =>
      HeapW.stack h1 (by rw [hsp]; exact h2)
    have k1 : (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem a = (M.setMem (top + 0xffffffffffffff90#64)
        (M.getMem (top + 0xfffffffffffffe38#64))).getMem a := by
      by_contra hne
      rcases hw a hne with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
      · simp only [updReg_apply, Tactic.rf_get_x2, reduceCtorEq, ite_false] at h4
        exact ha (hsW a h3 (by omega))
      · exact ha (HeapW.static h3 h4)
      · refine ha (Or.inr (Or.inr (Or.inr ⟨h3, h4, ?_⟩)))
        rintro ⟨c, hc, hco, hcm⟩
        refine h5 c ((List.mem_erase_of_ne ?_).2 hc) hcm
        rintro rfl
        exact hco (by rw [hown]; exact List.mem_singleton_self _)
    have k2 : (M.setMem (top + 0xffffffffffffff90#64) (M.getMem (top + 0xfffffffffffffe38#64))).getMem a =
        M.getMem a := by
      refine MachineState.getMem_setMem_ne fun h0 => ha ?_
      subst h0
      exact hsW _ (by rw [t190]; omega) (by rw [t190]; omega)
    rw [k1, k2]
    refine hFW a fun hb' => ha ?_
    rcases hb' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact hsW a h3 h4
    · refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))
      rintro ⟨c, hc, hco, hcm⟩
      have hne : (⟨P.toNat, alignSize (16 * cap)⟩ : Hole) ≠ c := by
        rintro rfl
        exact hco (by rw [hown]; exact List.mem_singleton_self _)
      exact (live_disj hpw hb hc hne).not_mem (by simp only [Hole.Mem, Hole.stop]; omega) hcm
  case post =>
    intro r' h10 h11
    refine ⟨h', live.erase ⟨P.toNat, alignSize (16 * cap)⟩, hA', ⟨fun c hc hco => ?_, fun c hc hcl => ?_⟩, ?_, ?_⟩
    · refine (List.mem_erase_of_ne ?_).2 hc
      rintro rfl
      exact hco (by rw [hown]; exact List.mem_singleton_self _)
    · exact absurd (List.mem_of_mem_erase hc) hcl
    · refine ⟨v, ?_, h10, h11⟩
      unfold Model.foldRowRust
      rw [hv]
    · rw [(canon_nodup hA0.1.2.2.1).erase_eq_filter]
      refine List.Perm.of_eq (List.filter_congr fun x _ => ?_)
      rw [hown]
      by_cases hx : x = ⟨P.toNat, alignSize (16 * cap)⟩ <;> simp [hx]

end Rv64mc.ProofF.Whir.FoldRow
