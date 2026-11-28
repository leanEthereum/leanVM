/-
  Rv64mc.Proof.Whir.SampleQueriesP.Loop

  `sample_queries`' two loops against the Model's (`Model.sampleQueriesLoop`, `Model.queryChunks`): from
  `Sponge::sample`'s call (instruction 152, `CInv`) to the inner loop's head (instruction 194, `IInv`), `call_ok`;
  the inner loop, each pass pushing the chunk the Model pushes (`inner`), back to its head, or through the outer
  loop's head (instruction 146) to the next sample or the exit; and the two together by the queries left
  (`outer`).

  ## Main definitions

  * `LMem`, `CInv`, `IInv`

  ## Main results

  * `call_ok`, `inner`, `outer`
-/

import Rv64mc.Proof.Whir.SampleQueriesP.Defs

namespace Rv64mc.Proof.Whir.SampleQueriesP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Whir.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Proof.Transcript
open Rv64mc.Proof.Whir.SampleQueriesT (Saved)
open Rv64mc.Gen.Verifier.Whir.SampleQueries (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- The loop's memory with the queries `r` pushed and the sponge `s`: `QBase`, the vector's header (`sp + 0x20`:
    capacity the count, buffer `q`, length), its buffer fresh since the entry with `r` at its head, the sponge. -/
def LMem (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (r : List Word)
    (s : Model.SpongeRust) (M : MachineState) : Prop :=
  QBase env ret top regs m M ∧ M.getMem (top + 18446744073709551488#64) = regs .x13 ∧
    M.getMem (top + 18446744073709551496#64) = q ∧ M.getMem (top + 18446744073709551504#64) = BitVec.ofNat 64 r.length ∧
    env.Fresh m M q (8 * (regs .x13).toNat) ∧ (regs .x13).toNat * 8 < 2 ^ 63 ∧ WordsAt M q r ∧
    SpongeAt M (regs .x11) s ∧ r.length ≤ (regs .x13).toNat

/-- `Sponge::sample`'s call (instruction 152), `k ≥ 1` queries left: the registers, `LMem`, the Model's outer loop
    from `r` with fuel `F` the entry's run. -/
def CInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (d : Nat) (q : Word)
    (k F : Nat) (r : List Word) (s : Model.SpongeRust) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ R .x10 = regs .x11 ∧ R .x18 = regs .x13 ∧ R .x19 = q ∧
    R .x22 = regs .x12 + 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 r.length ∧ R .x24 = BitVec.ofNat 64 d ∧
    R .x25 = 129#64 ∧ LMem env ret top regs m q r s M ∧ r.length + k = (regs .x13).toNat ∧ 1 ≤ k ∧
    (Model.sampleQueriesLoop (regs .x12) d (regs .x13).toNat F r).run { t with sponge := s } =
      (Model.sampleQueriesRust (regs .x12) (regs .x13).toNat).run t ∧
    (regs .x13).toNat ≤ F + r.length ∧ d < 64

/-- A word `top - c` of the frame, `0 < c ≤ 160`, as a number. -/
theorem fslot {top : Word} {c : Nat} (hc0 : 0 < c) (hc : c ≤ top.toNat) :
    (top + BitVec.ofNat 64 (2 ^ 64 - c)).toNat + c = top.toNat := by
  rw [toNat_sub_lit hc hc0]; omega

/-- **`LMem` in a later memory** that keeps the frame's words and the heap below `NEXT`, its frame writing at most
    the sponge, which holds `s'`. -/
theorem lmem_keep {ret top q : Word} {regs : Reg → Word} {m M M' : MachineState} {r : List Word}
    {s s' : Model.SpongeRust} (h : LMem env ret top regs m q r s M) (hlim : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hF : env.Frame top (InRange (regs .x11) Layouts.Sponge.byteSize) m M') (hS : env.Static M')
    (hst : ∀ a : Word, top.toNat ≤ a.toNat + 160 → a.toNat < top.toNat → M'.getMem a = M.getMem a)
    (hheap : ∀ a : Word, a.toNat < (env.next M).toNat → M'.getMem a = M.getMem a)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hsp : SpongeAt M' (regs .x11) s') :
    LMem env ret top regs m q r s' M' := by
  obtain ⟨⟨-, -, hSv, h8, h16, h24⟩, h32, h40, h48, hfr, hc, hW, -, hl⟩ := h
  have e : ∀ c : Nat, 0 < c → c ≤ 160 → M'.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) =
      M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) := fun c h0 h1 => by
    have := fslot (top := top) h0 (by omega); exact hst _ (by omega) (by omega)
  refine ⟨⟨hF, hS, hSv.keep fun c h0 h1 => e c (by omega) (by omega), ?_, ?_, ?_⟩, ?_, ?_, ?_,
    ⟨hfr.1, Nat.le_trans hfr.2 hn⟩, hc, hW.keep fun b hb => hheap b ?_, hsp, hl⟩
  · exact (e 152 (by decide) (by decide)).trans h8
  · exact (e 144 (by decide) (by decide)).trans h16
  · exact (e 136 (by decide) (by decide)).trans h24
  · exact (e 128 (by decide) (by decide)).trans h32
  · exact (e 120 (by decide) (by decide)).trans h40
  · exact (e 112 (by decide) (by decide)).trans h48
  · unfold InRange at hb; unfold Env.Fresh at hfr; omega

/-- **A query pushed**: its word at the buffer's next slot, the length stored. -/
theorem lmem_push {ret top q v : Word} {regs : Reg → Word} {m M : MachineState} {r : List Word}
    {s : Model.SpongeRust} (h : LMem env ret top regs m q r s M) (hlim : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTl : (regs .x11).toNat + 360 < 2 ^ 64)
    (hlt : r.length < (regs .x13).toNat) :
    LMem env ret top regs m q (r ++ [v]) s ((M.setMem (q + BitVec.ofNat 64 (8 * r.length)) v).setMem
      (top + 18446744073709551504#64) (BitVec.ofNat 64 r.length + 1#64)) := by
  have hlay := env.layout
  obtain ⟨⟨hF, hS, hSv, h8, h16, h24⟩, h32, h40, h48, hfr, hc, hW, hsp, hl⟩ := h
  have hnM := hF.2.1
  have hfr1 := hfr.1
  have hfr2 := hfr.2
  have hqs : q.toNat + 8 * r.length + 8 ≤ env.stackLimit.toNat := by unfold Env.Fresh at hfr; omega
  have hqa : (q + BitVec.ofNat 64 (8 * r.length)).toNat = q.toNat + 8 * r.length :=
    toNat_add_ofNat (by omega)
  have e112 : (top + 18446744073709551504#64).toNat + 112 = top.toNat := fslot (c := 112) (by decide) (by omega)
  have hsl : ∀ a : Word, top.toNat ≤ a.toNat + 160 → a.toNat < top.toNat → a ≠ top + 18446744073709551504#64 →
      ((M.setMem (q + BitVec.ofNat 64 (8 * r.length)) v).setMem (top + 18446744073709551504#64)
        (BitVec.ofNat 64 r.length + 1#64)).getMem a = M.getMem a := fun a h1 h2 h3 => by
    rw [MachineState.getMem_setMem_ne h3, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have e : ∀ c : Nat, 0 < c → c ≤ 160 → c ≠ 112 → ((M.setMem (q + BitVec.ofNat 64 (8 * r.length)) v).setMem
      (top + 18446744073709551504#64) (BitVec.ofNat 64 r.length + 1#64)).getMem
        (top + BitVec.ofNat 64 (2 ^ 64 - c)) = M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) := fun c h0 h1 h2 => by
    have := fslot (top := top) h0 (by omega)
    exact hsl (top + BitVec.ofNat 64 (2 ^ 64 - c)) (by omega) (by omega) (Tactic.ne_of_toNat (by omega))
  have hn1 : env.next (M.setMem (q + BitVec.ofNat 64 (8 * r.length)) v) = env.next M :=
    Tactic.next_setMem (Tactic.ne_of_toNat (by omega))
  have hn2 : env.next ((M.setMem (q + BitVec.ofNat 64 (8 * r.length)) v).setMem (top + 18446744073709551504#64)
      (BitVec.ofNat 64 r.length + 1#64)) = env.next M := by
    rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), hn1]
  refine ⟨⟨Tactic.frame_slot (Tactic.frame_fresh hF rfl (by omega) (by unfold Env.Fresh at hfr; omega))
      (by omega) (by omega),
    Tactic.static_store (Tactic.static_store hS (by omega)) (by omega),
    hSv.keep (fun c h0 h1 => e c (by omega) (by omega) (by omega)),
    (e 152 (by decide) (by decide) (by decide)).trans h8,
    (e 144 (by decide) (by decide) (by decide)).trans h16, (e 136 (by decide) (by decide) (by decide)).trans h24⟩,
    (e 128 (by decide) (by decide) (by decide)).trans h32, (e 120 (by decide) (by decide) (by decide)).trans h40,
    by rw [MachineState.getMem_setMem_eq, List.length_append, List.length_singleton, ofNat_succ],
    ⟨hfr1, by rw [hn2]; exact hfr2⟩, hc, ⟨?_, (fun k hk => ?_)⟩,
    hsp.keep (by simp only [Layouts.Sponge.byteSize]; omega) (fun b hb => ?_), ?_⟩
  · simp only [List.length_append, List.length_singleton]; unfold Env.Fresh at hfr; omega
  · have hk' : (q + BitVec.ofNat 64 (8 * k)).toNat = q.toNat + 8 * k := toNat_add_ofNat (by
      simp only [List.length_append, List.length_singleton] at hk; omega)
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      simp only [List.length_append, List.length_singleton] at hk; omega))]
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), List.getElem_append_left hk]
      exact hW.2 k hk
    · subst hk
      rw [MachineState.getMem_setMem_eq, List.getElem_append_right (by omega)]
      simp
  · unfold InRange at hb
    simp only [Layouts.Sponge.byteSize] at hb
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · simp only [List.length_append, List.length_singleton]; omega

/-- The inner loop's head (instruction 194), at shift `sh` in the sample `e`, `r` pushed, of which `len0` before
    this sample: the registers, `LMem`, the Model's inner loop then outer loop the entry's run, with the fuel each
    needs. -/
def IInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (d : Nat) (q : Word)
    (len0 F G sh : Nat) (e : E) (r : List Word) (s : Model.SpongeRust) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ R .x8 = (Model.limbs e).2 ∧ R .x10 = BitVec.ofNat 64 sh ∧
    R .x11 = BitVec.ofNat 64 (sh + d) ∧ R .x19 = q ∧ R .x20 = (Model.limbs e).1 ∧ R .x21 = (Model.limbs e).2 <<< 1 ∧
    R .x22 = regs .x12 + 18446744073709551615#64 ∧ R .x23 = BitVec.ofNat 64 r.length ∧ R .x24 = BitVec.ofNat 64 d ∧
    R .x25 = 129#64 ∧ R .x26 = regs .x13 ∧ R .x27 = BitVec.ofNat 64 (8 * r.length) ∧ LMem env ret top regs m q r s M ∧
    (Model.sampleQueriesLoop (regs .x12) d (regs .x13).toNat F
      (Model.queryChunks (Model.sampleWord e) (regs .x12) d (regs .x13).toNat G sh r)).run { t with sponge := s } =
      (Model.sampleQueriesRust (regs .x12) (regs .x13).toNat).run t ∧
    G + r.length = (regs .x13).toNat + len0 ∧ (regs .x13).toNat ≤ F + len0 + 1 ∧ len0 ≤ r.length ∧
    len0 < (regs .x13).toNat ∧ sh + d ≤ 128 ∧ d < 64

/-- The exit's invariant from the loop's memory, the Model's run done. -/
theorem fin_of_lmem {ret top q : Word} {regs R : Reg → Word} {m M : MachineState} {t : Model.TState}
    {r : List Word} {s : Model.SpongeRust} (h : LMem env ret top regs m q r s M)
    (h2 : R .x2 = top + 18446744073709551456#64)
    (hrun : (Model.sampleQueriesRust (regs .x12) (regs .x13).toNat).run t = some (r, { t with sponge := s })) :
    FinInv env ret top regs m t (regs .x13).toNat q r s R M := by
  obtain ⟨hB, h20, h28, h30, hfr, hc, hW, hsp, hl⟩ := h
  exact ⟨h2, hB.fbase, by rw [h20]; simp, h28, h30, hl, by omega, Or.inr hfr, hW, hsp, hrun⟩

set_option rv_sym.heap true in
/-- **The inner loop**, from its head with `j` queries left: each pass pushes the Model's chunk, then goes back to the
    head, or through the outer loop's head to the next sample (fewer than `k0` queries left, `k0` those left at
    this sample) or to the exit. -/
theorem inner (hp : p[i]? = some (tmpl L)) {need : Nat} {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {d : Nat} {q : Word} {k0 : Nat}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 160 ≤ need)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTl : (regs .x11).toNat + 360 < 2 ^ 64)
    (hfin : ∀ cap q' qs s R M, FinInv env ret top regs m t cap q' qs s R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 234, ret, top⟩ :: rest, R, M⟩)
    (hcall : ∀ k F r s R M, k < k0 → CInv env ret top regs m t d q k F r s R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩) :
    ∀ j len0 F G' sh e r s R M, r.length + j = (regs .x13).toNat → len0 + k0 = (regs .x13).toNat →
      IInv env ret top regs m t d q len0 F G' sh e r s R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩ := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro len0 F G' sh e r s R M hj hk0 hinv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hLM, hrun, hG, hF, hl0, hl0c, hsh, hd⟩ := id hinv
  rv_intro hinv
  rv_sym hp stop [152, 234] through [176, 146] with [(by omega : env.stackLimit.toNat + 160 ≤ top.toNat)]
  all_goals
    have hlay := env.layout
    have hc8 := hLM.2.2.2.2.2.1
    have hll := hLM.2.2.2.2.2.2.2.2
    have hx13 : regs .x13 = BitVec.ofNat 64 (regs .x13).toNat := by simp
    have h18 : M.getMem (top + 18446744073709551480#64) = regs .x13 := hLM.1.2.2.2.2.2
    have h10 : M.getMem (top + 18446744073709551472#64) = regs .x11 := hLM.1.2.2.2.2.1
    have h20 : M.getMem (top + 18446744073709551488#64) = regs .x13 := hLM.2.1
  -- the length reached the count: the exit
  · rw [hx13] at hc_1
    have hlc : r.length = (regs .x13).toNat := ((ofNat_inj (by omega) (by omega)).1 hc_1).symm
    refine hfin _ _ r s _ _ (fin_of_lmem hLM (by rv_close) ?_)
    rw [← hrun, qc_stop (by omega), loop_stop (by omega)]
  · rw [h18, hx13] at hc; rw [hx13] at hc_1; rw [hc_1] at hc; exact absurd hc (BitVec.lt_irrefl _)
  -- `grow_one`: the length is the capacity, the count
  all_goals try (rw [h20] at hc; exact absurd hc.symm hc_1)
  -- a chunk pushed
  all_goals
    rw [hx13] at hc_1
    have hlt : r.length < (regs .x13).toNat := by
      have := (not_congr (ofNat_inj (by omega) (by omega))).1 hc_1; omega
    obtain ⟨G'', rfl⟩ : ∃ G'', G' = G'' + 1 := ⟨G' - 1, by omega⟩
    rw [qc_step ⟨hsh, hlt⟩] at hrun
    simp only [Model.sampleWord] at hrun
    first | rw [← chunk_lo (by omega) hc_2] at hrun | rw [← chunk_hi (by omega) hc_2] at hrun
    have hqs : (q.toNat + 8 * r.length + 8 ≤ env.stackLimit.toNat) := by
      have := hLM.2.2.2.2.1; unfold Env.Fresh at this; have := hLM.1.1.2.1; omega
    have hlo : ∀ a v : Word, top.toNat ≤ a.toNat + 160 →
        (M.setMem (q + BitVec.ofNat 64 (8 * r.length)) v).getMem a = M.getMem a := fun a v ha =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega))
    have e136 : (top + 18446744073709551480#64).toNat + 136 = top.toNat := fslot (c := 136) (by decide) (by omega)
    have e144 : (top + 18446744073709551472#64).toNat + 144 = top.toNat := fslot (c := 144) (by decide) (by omega)
    try simp only [hlo (top + 18446744073709551480#64) _ (by omega), hlo (top + 18446744073709551472#64) _ (by omega)]
      at hc ⊢
  -- the exit, the count reached
  all_goals try (
    rw [h18, hx13, ofNat_succ, ofNat_le_iff (by omega) (by omega)] at hc
    refine hfin _ _ _ s _ _ (fin_of_lmem (lmem_push hLM (by omega) hT hTl hlt) (by rv_close) ?_)
    rw [← hrun, qc_stop (by simp; omega), loop_stop (by simp; omega)])
  -- the next sample: the shift past `128`
  all_goals try (
    rw [h18, hx13, ofNat_succ, ofNat_lt_iff (by omega) (by omega)] at hc
    rw [← BitVec.ofNat_add, show (129#64 : Word) = BitVec.ofNat 64 129 from rfl,
      ofNat_le_iff (by omega) (by omega)] at hc_4
    refine hcall ((regs .x13).toNat - (r.length + 1)) F _ s _ _ (by omega) ⟨by rv_close,
      by simp only [Tactic.rf]; exact h10, by simp only [Tactic.rf]; exact h18, by rv_close, by rv_close,
      by simp only [Tactic.rf, List.length_append, List.length_singleton, ofNat_succ], by rv_close,
      by rv_close, lmem_push hLM (by omega) hT hTl hlt, by simp; omega, by omega, ?_, by simp; omega, hd⟩
    rw [← hrun, qc_stop (by simp; omega)])
  -- back to the head: the shift still within `128`
  all_goals
    rw [← BitVec.ofNat_add, show (129#64 : Word) = BitVec.ofNat 64 129 from rfl,
      ofNat_lt_iff (by omega) (by omega)] at hc
    refine ih ((regs .x13).toNat - (r.length + 1)) (by omega) len0 F G'' (sh + d) e _ s _ _ (by simp; omega) hk0
      ⟨by rv_close, by rv_close, by rv_close, by simp only [Tactic.rf, BitVec.ofNat_add], by rv_close, by rv_close,
        by rv_close, by rv_close, by simp only [Tactic.rf, List.length_append, List.length_singleton, ofNat_succ],
        by rv_close, by rv_close, by rv_close, ?_, lmem_push hLM (by omega) hT hTl hlt, hrun, by simp; omega,
        hF, by simp; omega, hl0c, by omega, hd⟩
    simp only [Tactic.rf, List.length_append, List.length_singleton]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

set_option rv_sym.heap true in
/-- **From `Sponge::sample`'s call to the inner loop's head**: the sample's limbs, the Model's outer step. -/
theorem call_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needS : Nat} (hnS : 160 + needS ≤ need)
    (hsm : Sample.spec env p L.sample.idx needS) {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {d : Nat} {q : Word} {k F : Nat} {r : List Word} {s : Model.SpongeRust}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTl : (regs .x11).toNat + 360 < 2 ^ 64)
    (hin : ∀ F' e s' R M, IInv env ret top regs m t d q r.length F' (regs .x13).toNat 0 e r s' R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, CInv env ret top regs m t d q k F r s R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  obtain ⟨-, -, -, -, -, -, -, -, hLM, hk, hk1, hrun, hF, hd⟩ := id hinv
  rv_intro hinv
  rv_sym hp stop [194] with [hL, (by omega : env.stackLimit.toNat + 160 ≤ top.toNat)] using [hsm s]
  all_goals
    have hlay := env.layout
    have hc8 := hLM.2.2.2.2.2.1
    have hx13 : regs .x13 = BitVec.ofNat 64 (regs .x13).toNat := by simp
    have hlt : r.length < (regs .x13).toNat := by omega
  -- the length below the count
  · rw [hx13] at hc
    exact absurd hc (by rw [ofNat_lt_iff (by omega) (by omega)]; omega)
  · obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hnM := hLM.1.1.2.1
    have hsp80 : (top + 18446744073709551456#64).toNat + 160 = top.toNat := fslot (c := 160) (by decide) (by omega)
    refine hin F' s.sample.1 s.sample.2 _ _ ⟨by rv_close, by rv_close, by rv_close,
      by simp only [Tactic.rf, Nat.zero_add], by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
      by rv_close, by rv_close, by rv_close, ?_, ?_, ?_, by omega, by omega, Nat.le_refl _, by omega, by omega, hd⟩
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · refine lmem_keep hLM (by omega) (Env.Frame.trans hLM.1.1 hret1_14 (by omega) fun b hb => ?_) hret1_15
        (fun a h1 h2 => hret1_14.getMem_above (by omega) (by omega) fun h => ?_)
        (fun a ha => hret1_14.getMem_below_next hnM ha fun h => ?_) hret1_14.1 hret1_18
      · simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hb
        exact Or.inr (Or.inr (Or.inr hb))
      · simp only [Sample.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h; omega
      · simp only [Sample.Out, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h; omega
    · rw [← hrun, loop_step hlt]

/-- **The two loops**, from `Sponge::sample`'s call, by the queries left: each sample pushes at least one. -/
theorem outer (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needS : Nat} (hnS : 160 + needS ≤ need)
    (hsm : Sample.spec env p L.sample.idx needS) {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {d : Nat} {q : Word}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hT : top.toNat ≤ (regs .x11).toNat) (hTl : (regs .x11).toNat + 360 < 2 ^ 64)
    (hfin : ∀ cap q' qs s R M, FinInv env ret top regs m t cap q' qs s R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 234, ret, top⟩ :: rest, R, M⟩) :
    ∀ k F r s R M, CInv env ret top regs m t d q k F r s R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro F r s R M hinv
  have hk := hinv.2.2.2.2.2.2.2.2.2.1
  exact call_ok hp hL hnS hsm hstk hal hT hTl (fun F' e s' R' M' h =>
    inner hp hstk (by omega) hT hTl hfin (fun k' F'' r' s'' R'' M'' hk' h' => ih k' hk' F'' r' s'' R'' M'' h')
      ((regs .x13).toNat - r.length) r.length F' _ 0 e r s' R' M' (by omega) (by omega) h) R M hinv

end Rv64mc.Proof.Whir.SampleQueriesP
