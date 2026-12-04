/-
  Rv64mcFaithful.ProofF.Whir.SampleQueries.Entry

  `sample_queries`' entry (labels 0 to 34): the prologue saves thirteen registers (`pro`, `pro_facts`); the block
  length's power-of-two test (`bl & (bl - 1)`), whose failure is `Err` (labels 18 to 22, then the epilogue: the
  Model's `log2_strict` is `none`, `err_post`); the capacity's overflow check (`count >> 61`, `8 count` against
  `isize::MAX`), whose failure is `capacity_overflow`'s abort, only without `Room` for `8 count` bytes; the slot and the
  transcript saved; to label 35 (`S70`).

  ## Main definitions

  * `pro`, `S70`

  ## Main results

  * `ovf_ok`, `ovf_big`, `sponge_keep`, `pro_facts`, `err_post`, `entry`
-/

import Rv64mcFaithful.ProofF.Whir.SampleQueries.Defs

namespace Rv64mc.ProofF.Whir.SampleQueries

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt)
open Rv64mc.GenF.Verifier.Whir.SampleQueries (Link tmpl)

/-- The capacity check passes exactly below `2^60` elements. -/
theorem ovf_ok {w : Word} (h : (BinOp.ult.eval 0#64 (w >>> 61) ||| BinOp.ult.eval 9223372036854775800#64 (w <<< 3)) =
    0#64) : w.toNat < 2 ^ 60 := by
  by_contra hc
  have hw := w.isLt
  simp only [BinOp.eval] at h
  by_cases h61 : w.toNat < 2 ^ 61
  · have e : (w <<< 3).toNat = w.toNat * 8 := toNat_shl (by omega)
    have : BitVec.ult 9223372036854775800#64 (w <<< 3) = true := by
      simp only [BitVec.ult, decide_eq_true_eq, e]; show 9223372036854775800 < _; omega
    simp [this] at h
  · have : BitVec.ult 0#64 (w >>> 61) = true := by
      simp only [BitVec.ult, decide_eq_true_eq, toNat_shr]; show 0 < _; omega
    simp [this] at h

/-- Past the capacity check there is no room for `8 count` bytes. -/
theorem ovf_big {ae : AllocEnv} {τ : Nat} {w : Word} (hae : ae = AllocEnv.image)
    (h : ¬(BinOp.ult.eval 0#64 (w >>> 61) ||| BinOp.ult.eval 9223372036854775800#64 (w <<< 3)) = 0#64) :
    ¬ Room ae τ (abuf (8 * w.toNat)) := by
  intro hr
  have hlt : w.toNat < 2 ^ 60 := by
    by_contra hc
    unfold Room abuf at hr
    subst hae
    split at hr
    · omega
    · have : 8 * w.toNat ≤ alignSize (8 * w.toNat) := by
        unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
      simp only [AllocEnv.image] at hr; omega
  apply h
  have e : (w <<< 3).toNat = w.toNat * 8 := toNat_shl (by omega)
  have h1 : BitVec.ult 0#64 (w >>> 61) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, toNat_shr]; show ¬ 0 < _; omega
  have h2 : BitVec.ult 9223372036854775800#64 (w <<< 3) = false := by
    simp only [BitVec.ult, decide_eq_false_iff_not, e]; show ¬ 9223372036854775800 < _; omega
  simp [BinOp.eval, h1, h2]

/-- **The sponge is kept** by a frame whose write set misses it. -/
theorem sponge_keep {W : Word → Prop} {m m' : MachineState} {a : Word} {r : Model.SpongeRust}
    (hS : SpongeAt m a r) (hF : FrameW W m m')
    (hW : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 328 → ¬ W x) (ha : a.toNat + 328 < 2 ^ 64) :
    SpongeAt m' a r :=
  hS.keep ha fun b hb => hF b (hW b hb.1 hb.2)

/-- The memory after the prologue: thirteen registers saved below `top`. -/
def pro (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64)
    (regs .x22)).setMem (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551536#64)
    (regs .x24)).setMem (top + 18446744073709551528#64) (regs .x25)).setMem (top + 18446744073709551520#64)
    (regs .x26)).setMem (top + 18446744073709551512#64) (regs .x27)

/-- The sponge lies on the caller's stack at or above `top`, or in the heap (`DstOk`), 8-aligned. -/
theorem sponge_where {env : EnvH} {top : Word} {regs : Reg → Word} {m : MachineState} {s : Model.SpongeRust}
    (hS : SpongeAt m (spg regs) s) (hd : Rv64mc.ProofF.Shared.DstOk env top (spg regs) 328) :
    (top.toNat ≤ (spg regs).toNat ∧ (spg regs).toNat + 328 ≤ 0xc0000000) ∨
      (env.alloc.bottom ≤ (spg regs).toNat ∧ (spg regs).toNat + 328 ≤ env.alloc.top) := by
  have ha := hS.aligned
  simp only [Rv64mc.Layouts.Sponge.byteAlign] at ha
  rcases hd with h | h | h
  · omega
  · exact .inl ⟨by omega, by omega⟩
  · exact .inr ⟨by omega, by omega⟩

/-- **The prologue's effect**: what every part keeps, the heap's state and the sponge kept. -/
theorem pro_facts {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (E : Ent env p i L needD t live τ Q ret top rest regs m) :
    Kp env live top ret regs m (pro m top ret regs) ∧ HeapPre env.alloc live [] τ (pro m top ret regs) ∧
      SpongeAt (pro m top ret regs) (spg regs) t.sponge := by
  have hw := E.win
  have hstk := E.stk
  have hsp := E.sp
  have wf := hw.winFacts
  unfold WinFacts at wf
  obtain ⟨-, -, -, hS, -, hd, -⟩ := E.pre
  have hwh := sponge_where hS (hsp ▸ hd)
  have e : ∀ c q : Nat, c + q = 2 ^ 64 → q ≤ 104 → 0 < q →
      (top + BitVec.ofNat 64 c).toNat = top.toNat - q := fun c q h1 h2 h3 => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hF : FrameW (fun a => top.toNat - 104 ≤ a.toNat ∧ a.toNat < top.toNat) m (pro m top ret regs) := by
    unfold pro
    refine ((((((((((((((FrameW.refl _ _).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem
      ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_).setMem ?_)
    all_goals first
      | (have := e _ 8 rfl (by omega) (by omega); exact ⟨by omega, by omega⟩)
      | (have := e _ 16 rfl (by omega) (by omega); exact ⟨by omega, by omega⟩)
      | (have := e _ 24 rfl (by omega) (by omega); exact ⟨by omega, by omega⟩)
      | (have := e _ 32 rfl (by omega) (by omega); exact ⟨by omega, by omega⟩)
      | (have := e _ 40 rfl (by omega) (by omega); exact ⟨by omega, by omega⟩)
      | (have := e _ 48 rfl (by omega) (by omega); exact ⟨by omega, by omega⟩)
      | (have := e _ 56 rfl (by omega) (by omega); exact ⟨by omega, by omega⟩)
      | (have := e _ 64 rfl (by omega) (by omega); exact ⟨by omega, by omega⟩)
      | (have := e _ 72 rfl (by omega) (by omega); exact ⟨by omega, by omega⟩)
      | (have := e _ 80 rfl (by omega) (by omega); exact ⟨by omega, by omega⟩)
      | (have := e _ 88 rfl (by omega) (by omega); exact ⟨by omega, by omega⟩)
      | (have := e _ 96 rfl (by omega) (by omega); exact ⟨by omega, by omega⟩)
      | (have := e _ 104 rfl (by omega) (by omega); exact ⟨by omega, by omega⟩)
  obtain ⟨h, hA, ho, hτ⟩ := E.heap
  refine ⟨⟨?_, hF.mono fun a ha => HeapW.stack (by omega) (by rw [hsp]; omega),
    env.static_frame m _ (fun a h1 _ => hF a fun h => by omega) E.st, by simp only [pro, MachineState.code_setMem]⟩,
    ⟨h, allocAt_keep hA hF fun a ha => ⟨by omega, by omega⟩, ho, hτ⟩,
    sponge_keep hS hF (fun x h1 h2 h => by omega) (by omega)⟩
  unfold pro Sv
  simp (disch := (apply Tactic.ne_of_toNat; rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]; omega)) only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, and_self]

theorem log2_none {x : Word} (h : ¬x &&& x + 18446744073709551615#64 = 0#64) : Model.log2StrictRust x = none := by
  unfold Model.log2StrictRust
  rw [ite_eq_right_iff]
  intro hc
  exact absurd (by rw [show x + 18446744073709551615#64 = x - 1#64 by bv_omega]; exact hc.2) h

/-- **`Err`'s two words in the slot give the postcondition** where the block length is no power of two. -/
theorem err_post {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs r' : Reg → Word}
    {m : MachineState} (E : Ent env p i L needD t live τ Q ret top rest regs m)
    (hn : ¬regs .x12 &&& regs .x12 + 18446744073709551615#64 = 0#64) :
    let M2 := ((pro m top ret regs).setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) 1#64
    FrameW (HeapW env live [] QueriesOut regs m) m M2 ∧ env.Static M2 ∧
      HeapPost env.alloc live [] τ (queriesP regs m) (QueriesPost t live [] τ regs m r' M2) M2 := by
  intro M2
  have hw := E.win
  have hstk := E.stk
  have hsp := E.sp
  have wf := hw.winFacts
  unfold WinFacts at wf
  obtain ⟨-, ⟨hs8, hs1, hs2⟩, -⟩ := E.pre
  rw [hsp] at hs1
  simp only [GenF.Layouts.ResultVecU64.byteSize] at hs2
  obtain ⟨⟨-, hfr, hst, -⟩, ⟨h, hA, -, -⟩, -⟩ := pro_facts E
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have hF : FrameW (fun a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24) (pro m top ret regs) M2 :=
    ((FrameW.refl _ _).setMem ⟨le_refl _, by omega⟩).setMem ⟨by omega, by omega⟩
  refine ⟨hfr.trans hF fun a ha => HeapW.out (.inl ⟨ha.1, by simp only [GenF.Layouts.ResultVecU64.byteSize]; omega⟩),
    EnvH.static_setMem (EnvH.static_setMem hst (.inr (by omega))) (.inr (by omega)),
    h, live, allocAt_keep hA hF fun a ha => ⟨by omega, by omega⟩, PostRel.refl _ _ _ _, ?_⟩
  simp only [QueriesPost, Rv64mc.Proof.Whir.SampleQueriesP.run_none (log2_none hn)]
  refine ⟨?_, ?_, trivial⟩
  · simp only [GenF.Layouts.ResultVecU64.tagOffset, BitVec.add_zero, M2]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · simp only [ErrWordOk, GenF.Layouts.ResultVecU64.Err.f0, M2, MachineState.getMem_setMem_eq]
    decide

/-- **At label 35**: the frame's `sp`, the block length and its mask, `8 count`, the count, the test passed (a power
of two), `count < 2^60`, the slot and the transcript saved, the heap and the sponge as at the entry. -/
def S70 (env : EnvH) (t : Model.TState) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word)
    (m : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551440#64 ∧ R .x12 = regs .x12 ∧ R .x13 = regs .x13 <<< 3 ∧ R .x18 = regs .x13 ∧
    R .x19 = regs .x12 + 18446744073709551615#64 ∧ regs .x12 &&& regs .x12 + 18446744073709551615#64 = 0#64 ∧
    (regs .x13).toNat < 2 ^ 60 ∧ Kp env live top ret regs m M ∧
    M.getMem (top + 18446744073709551440#64) = regs .x10 ∧ M.getMem (top + 18446744073709551456#64) = regs .x11 ∧
    HeapPre env.alloc live [] τ M ∧ SpongeAt M (spg regs) t.sponge

/-- **A store into the frame's locals** (below the saved words) keeps what the parts keep and the sponge. -/
theorem kp_local {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m M : MachineState} {s : Model.SpongeRust} {a v : Word} (E : Ent env p i L needD t live τ Q ret top rest regs m)
    (hK : Kp env live top ret regs m M) (hS : SpongeAt M (spg regs) s)
    (h1 : top.toNat - 176 ≤ a.toNat) (h2 : a.toNat + 8 ≤ top.toNat - 104) :
    Kp env live top ret regs m (M.setMem a v) ∧ SpongeAt (M.setMem a v) (spg regs) s := by
  have hw := E.win
  have hstk := E.stk
  have hsp := E.sp
  have wf := hw.winFacts
  unfold WinFacts at wf
  obtain ⟨-, -, -, hS0, -, hd, -⟩ := E.pre
  have hwh := sponge_where hS0 (hsp ▸ hd)
  have hF : FrameW (fun x => x = a) M (M.setMem a v) := (FrameW.refl _ _).setMem rfl
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hfr, hst, hcd⟩ := hK
  have e : ∀ c q : Nat, c + q = 2 ^ 64 → q ≤ 104 → 0 < q →
      (M.setMem a v).getMem (top + BitVec.ofNat 64 c) = M.getMem (top + BitVec.ofNat 64 c) := fun c q h1 h2 h3 =>
    hF _ fun h => by
      have : (top + BitVec.ofNat 64 c).toNat = top.toNat - q := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [h] at this; omega
  refine ⟨⟨⟨(e _ 8 rfl (by omega) (by omega)).trans s1, (e _ 16 rfl (by omega) (by omega)).trans s2,
    (e _ 24 rfl (by omega) (by omega)).trans s3, (e _ 32 rfl (by omega) (by omega)).trans s4,
    (e _ 40 rfl (by omega) (by omega)).trans s5, (e _ 48 rfl (by omega) (by omega)).trans s6,
    (e _ 56 rfl (by omega) (by omega)).trans s7, (e _ 64 rfl (by omega) (by omega)).trans s8,
    (e _ 72 rfl (by omega) (by omega)).trans s9, (e _ 80 rfl (by omega) (by omega)).trans s10,
    (e _ 88 rfl (by omega) (by omega)).trans s11, (e _ 96 rfl (by omega) (by omega)).trans s12,
    (e _ 104 rfl (by omega) (by omega)).trans s13⟩,
    hfr.trans hF fun x hx => HeapW.stack (by subst hx; omega) (by subst hx; rw [hsp]; omega),
    EnvH.static_setMem hst (.inr (by omega)), by simp only [MachineState.code_setMem, hcd]⟩,
    sponge_keep hS hF (fun x h1 h2 h => by subst h; omega) (by omega)⟩

/-- **A store into the frame's locals** keeps what the parts keep, the sponge and any allocator in memory. -/
theorem store_local {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m M : MachineState} {s : Model.SpongeRust} {a v : Word} {h : LHeap} {lv : List Hole}
    (E : Ent env p i L needD t live τ Q ret top rest regs m)
    (hK : Kp env live top ret regs m M) (hA : AllocAt env.alloc M h lv) (hS : SpongeAt M (spg regs) s)
    (h1 : top.toNat - 176 ≤ a.toNat) (h2 : a.toNat + 8 ≤ top.toNat - 104) :
    Kp env live top ret regs m (M.setMem a v) ∧ AllocAt env.alloc (M.setMem a v) h lv ∧
      SpongeAt (M.setMem a v) (spg regs) s := by
  obtain ⟨K, S⟩ := kp_local (v := v) E hK hS h1 h2
  have hw := E.win
  have hstk := E.stk
  have wf := hw.winFacts
  unfold WinFacts at wf
  exact ⟨K, allocAt_keep hA ((FrameW.refl _ _).setMem (W := fun x => x = a) rfl)
    fun x hx => by subst hx; exact ⟨by omega, by omega⟩, S⟩

/-- **A store into the frame's locals** keeps what the parts keep, the heap and the sponge. -/
theorem keep_local {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m M : MachineState} {s : Model.SpongeRust} {a v : Word} (E : Ent env p i L needD t live τ Q ret top rest regs m)
    (hK : Kp env live top ret regs m M) (hH : HeapPre env.alloc live [] τ M) (hS : SpongeAt M (spg regs) s)
    (h1 : top.toNat - 176 ≤ a.toNat) (h2 : a.toNat + 8 ≤ top.toNat - 104) :
    Kp env live top ret regs m (M.setMem a v) ∧ HeapPre env.alloc live [] τ (M.setMem a v) ∧
      SpongeAt (M.setMem a v) (spg regs) s := by
  obtain ⟨h, hA, ho, hτ⟩ := hH
  obtain ⟨K, A, S⟩ := store_local (v := v) E hK hA hS h1 h2
  exact ⟨K, ⟨h, A, ho, hτ⟩, S⟩

set_option rv_sym.heap true in
/-- **The entry** (labels 0 to 34), to label 35, the `Err` return, or `capacity_overflow`'s abort. -/
theorem entry {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (E : Ent env p i L needD t live τ Q ret top rest regs m)
    (h70 : ∀ R M, S70 env t live τ top ret regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 70, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  have hp := E.hp
  have hL := E.hL
  have hw := E.win
  have hstop := E.hstop
  have hstk := E.stk
  have hPF : True → _ := fun _ => pro_facts E
  have hR := And.intro E.ra E.sp
  rv_introT hR
  rv_symTH hp stop [70] with [hL] using [E.hcov]
  · obtain ⟨hK, hH, hS⟩ := hPF trivial
    have e1 := keep_local E (a := top + 18446744073709551440#64) (v := regs .x10) hK hH hS
      (by rw [toNat_neg (k := 176) rfl (by omega)]) (by rw [toNat_neg (k := 176) rfl (by omega)]; omega)
    obtain ⟨hK1, hH1, hS1⟩ := e1
    obtain ⟨hK2, hH2, hS2⟩ := keep_local E (a := top + 18446744073709551456#64) (v := regs .x11) hK1 hH1 hS1
      (by rw [toNat_neg (k := 160) rfl (by omega)]; omega) (by rw [toNat_neg (k := 160) rfl (by omega)]; omega)
    refine h70 _ _ ⟨rfl, rfl, rfl, rfl, rfl, hc_1, ovf_ok hc, hK2, ?_, ?_, hH2, hS2⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        rw [toNat_neg (k := 176) rfl (by omega), toNat_neg (k := 160) rfl (by omega)]; omega)),
        MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_eq]
  · exact (hPF trivial).1.2.2.1
  · exact ovf_big E.hae hc
  · obtain ⟨hF, hst, hpost⟩ := err_post (r' := regs) E hc
    exact E.hk _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hF, hst, hpost⟩,
      by simp only [MachineState.code_setMem]⟩

end Rv64mc.ProofF.Whir.SampleQueries
