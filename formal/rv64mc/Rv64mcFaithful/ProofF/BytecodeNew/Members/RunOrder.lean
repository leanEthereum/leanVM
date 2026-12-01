/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.RunOrder

  The machine runs of `order = (0..d).collect()` in `Bytecode::new`'s `block_members` (labels 577 to 602), over
  abstract values: `__rust_alloc(8 d, 8)` (`ord_run`, `Hyps.RustAllocSpecT` exact, stopping only where `galloc`
  fails), the fill loop storing `0 .. d - 1` (`fill_ok`), and the `d = 0` entry (`zero_run`). `Members.Order` reads
  them on the cut predicates.

  ## Main definitions

  * `FillI`, `FillO`

  ## Main results

  * `rust_post`, `ord_run`, `fill_ok`, `zero_run`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Head
import Rv64mcFaithful.ProofF.BytecodeNew.Members.Model
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps (RustAllocSpecT RustAllocPost RustAllocStop)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **`__rust_alloc`'s post, `Ok`** (`RustAllocPost` at size `s`, alignment `al`): the pointer, the allocator in
memory with the new block in use, fresh, inside the heap, 8-aligned. -/
theorem rust_post {env : EnvH} {g g' : LHeap} {lv : List Hole} {r' : Reg → Word} {m m' : MachineState}
    {q s al : Nat} (hA : AllocAt env.alloc m g lv) (hal : al ∣ 8) (hg : galloc g s al = some (q, g'))
    (hpost : match galloc g s al with
      | some (p, h') => (r' .x10).toNat = p ∧ Rv64mc.ProofF.Alloc.Hyps.AllocMem env.alloc m' h'
      | none => False) :
    (r' .x10).toNat = q ∧ AllocAt env.alloc m' g' (⟨q, alignSize s⟩ :: lv) ∧ (⟨q, alignSize s⟩ : Hole) ∉ lv ∧
      env.alloc.bottom ≤ q ∧ q + alignSize s ≤ env.alloc.top ∧ q % 8 = 0 := by
  rw [hg] at hpost
  obtain ⟨hq, hm⟩ := hpost
  obtain ⟨hg', -, hf⟩ := ghost_alloc_fresh (own := []) hA.1 le_rfl hal hg
  have hb := hg'.2.2.1.block _ (List.mem_cons_self ..)
  rw [hg'.1, hg'.2.1] at hb
  exact ⟨hq, ⟨hg', hm⟩, hf, hb.2.2.2.1, hb.2.2.2.2, Nat.mod_eq_zero_of_dvd hb.2.1⟩

theorem shl3_ofNat {d : Nat} (_h : 8 * d < 2 ^ 64) : BitVec.ofNat 64 d <<< 3 = BitVec.ofNat 64 (8 * d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem ofNat_ne_zero {d : Nat} (h0 : 0 < d) (h : d < 2 ^ 64) : ¬ BitVec.ofNat 64 d = 0#64 := fun e => by
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  simp at this; omega

theorem members_in {d c : Nat} (hd : d ≤ c) : 32 * d ≤ alignSize (32 * c) := by
  unfold alignSize alignUp minSize; omega

set_option rv_sym.heap true in
/-- **`order`'s allocation on the machine** (labels 577 to 586): `__rust_alloc(8 d, 8)`, to the fill loop's head;
the call stops only where `galloc` fails. -/
theorem ord_run {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD needA : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp) (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hstkA : env.stackLimit.toNat + needA ≤ sp.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} {d : Nat} (hd0 : 0 < d) (hd : d ≤ 16384)
    (r2 : R .x2 = sp) (r21 : R .x21 = BitVec.ofNat 64 d) (hA : AllocAt env.alloc M g lv) (hSt : env.Static M)
    (hc : M.code = M0.code)
    (hstop : galloc g (8 * d) 8 = none → ∀ fr st r' m', r' .x10 = 2 →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ O g' R' M', galloc g (8 * d) 8 = some (O, g') →
      ((R' .x11).toNat = O ∧ R' .x23 = R' .x11 ∧ R' .x10 = 0#64 ∧ R' .x2 = sp ∧ R' .x8 = R .x8 ∧
        R' .x9 = R .x9 ∧ R' .x19 = R .x19 ∧ R' .x20 = R .x20 ∧ R' .x21 = R .x21 ∧
        R' .x22 = BitVec.ofNat 64 (8 * d) ∧ R' .x18 = M'.getMem (sp + 88#64)) →
      AllocAt env.alloc M' g' (⟨O, alignSize (8 * d)⟩ :: lv) → (⟨O, alignSize (8 * d)⟩ : Hole) ∉ lv →
      env.alloc.bottom ≤ O → O + alignSize (8 * d) ≤ env.alloc.top → O % 8 = 0 →
      FrameW (StepW env lv sp) M M' → env.Static M' → M'.code = M.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1174, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1154, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hal := F.al
  have htop := F.top
  have hsz : (R .x21 <<< 3).toNat = 8 * d := by rw [r21, shl3_ofNat (by omega), BitVec.toNat_ofNat]; omega
  have t8 : (8#64 : Word).toNat = 8 := rfl
  have hg := hra F.hae g lv
  have hne := ofNat_ne_zero hd0 (by omega)
  rv_introT r2
  rv_symTH hp stop [1174] with [hL] using [hg]
  all_goals try first
    | exact hA.1.2.2.1
    | exact hA.2.2.2.2.2.2
    | exact ⟨1, rfl⟩
    | (exfalso; exact hne (r21 ▸ (by assumption)))
  · intro fr st r' m' hs hacc
    have hn := hs.2
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hn
    rw [hsz, t8] at hn
    exact hstop hn fr st r' m' hs.1 hacc
  rw [hsz, t8] at hret2_16
  rcases hga : galloc g (8 * d) 8 with _ | ⟨O, g'⟩
  · rw [hga] at hret2_16; exact hret2_16.elim
  have hF : FrameW (StepW env lv sp) M m2 := fun a ha => hret2_14 a fun hw' => ha (by
    simpa only [HeapW, StepW, updReg_apply, Tactic.rf_get_x2, reduceCtorEq, ite_false] using hw')
  obtain ⟨hq, hA2, hfr, hOb, hOt, hO8⟩ := rust_post hA ⟨1, rfl⟩ hga hret2_16
  exact hk O g' _ m2 hga ⟨hq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; rw [r21,
    shl3_ofNat (by omega)], rfl⟩ hA2 hfr hOb hOt hO8 hF hret2_15 hret2_17

/-- **The fill loop's head** (label 587), `k + 1` of the `d` indices left: `j` stored into `order` at `O`, the memory
since `Me` written only there. -/
def FillI (env : EnvH) (O : Word) (d : Nat) (R0 : Reg → Word) (Me : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = R0 .x2 ∧ R .x8 = R0 .x8 ∧ R .x9 = R0 .x9 ∧ R .x18 = R0 .x18 ∧ R .x19 = R0 .x19 ∧ R .x20 = R0 .x20 ∧
    R .x21 = BitVec.ofNat 64 d ∧ R .x22 = R0 .x22 ∧ R .x23 = O ∧
    ∃ j, j + k + 1 = d ∧ R .x10 = BitVec.ofNat 64 j ∧ (R .x11).toNat = O.toNat + 8 * j ∧
      (∀ t, t < j → M.getMem (O + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t) ∧
      FrameW (blkW O.toNat (8 * d)) Me M ∧ env.Static M ∧ M.code = Me.code

/-- **The fill loop's exit** (label 603): every index stored, the `d = 0` flag clear. -/
def FillO (env : EnvH) (O : Word) (d : Nat) (R0 : Reg → Word) (Me : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = R0 .x2 ∧ R .x8 = R0 .x8 ∧ R .x9 = R0 .x9 ∧ R .x18 = R0 .x18 ∧ R .x19 = R0 .x19 ∧ R .x20 = R0 .x20 ∧
    R .x21 = BitVec.ofNat 64 d ∧ R .x22 = R0 .x22 ∧ R .x23 = O ∧ R .x26 = 0#64 ∧
    (∀ t, t < d → M.getMem (O + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 t) ∧
    FrameW (blkW O.toNat (8 * d)) Me M ∧ env.Static M ∧ M.code = Me.code

theorem ofNat_succ (j : Nat) : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := (BitVec.ofNat_add j 1).symm

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

set_option rv_sym.heap true in
/-- **The fill loop** (labels 587 to 593): `order[j] = j` for every `j < d`, to label 603. -/
theorem fill_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {O : Word} {d : Nat} {R0 : Reg → Word} {Me : MachineState} (hO : InHeap env O.toNat (8 * d))
    (hd : d ≤ 16384) {tw : Word} (hw : WindowsH env tw Me)
    (hx : ∀ R M, FillO env O d R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1206, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, FillI env O d R0 Me k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1174, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (FillI env O d R0 Me) fun k R M hI ih => ?_
  obtain ⟨r2, r8, r9, r18, r19, r20, r21, r22, r23, j, hj, r10, r11, hwd, hF, hSt, hcode⟩ := id hI
  have hO' := hO
  obtain ⟨hOb, hOt, hO8⟩ := hO
  have hlay := env.layout
  have hle := hw.heapEnd_le
  have hst' : env.Static (M.setMem (R .x11) (R .x10)) := static_heap hSt (by omega)
  have hF' : FrameW (blkW O.toNat (8 * d)) Me (M.setMem (R .x11) (R .x10)) :=
    hF.setMem (by unfold blkW; omega)
  have hwd' : ∀ t, t < j + 1 → (M.setMem (R .x11) (R .x10)).getMem (O + BitVec.ofNat 64 (8 * t)) =
      BitVec.ofNat 64 t := fun t ht => by
    have e : (O + BitVec.ofNat 64 (8 * t)).toNat = O.toNat + 8 * t := toNat_add_ofNat (by omega)
    by_cases htj : t = j
    · subst htj
      rw [show O + BitVec.ofNat 64 (8 * t) = R .x11 from BitVec.eq_of_toNat_eq (by rw [e, r11]),
        MachineState.getMem_setMem_eq, r10]
    · have hne : O + BitVec.ofNat 64 (8 * t) ≠ R .x11 := fun h => htj (by
        have := congrArg BitVec.toNat h; rw [e, r11] at this; omega)
      rw [MachineState.getMem_setMem_ne hne, hwd t (by omega)]
  have e8 : (R .x11 + 8#64).toNat = O.toNat + 8 * (j + 1) := by rw [toNat_add_ofNat (by omega), r11]; omega
  rv_introT hI
  rv_symTH hp stop [1174, 1206] with [_hL]
  · have hk0 : k ≠ 0 := fun h0 => hc (by rw [r10, ofNat_succ]; congr 1; omega)
    exact ih (k - 1) _ _ (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, j + 1, by omega,
      by simp only [Tactic.rf]; rw [r10, ofNat_succ], e8, hwd', hF', hst', by simp [hcode]⟩
  · have hjd : j + 1 = d := by
      rw [r10, ofNat_succ] at hc
      exact (ofNat_inj (by omega) (by omega) hc).symm
    exact hx _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hjd ▸ hwd', hF', hst', by simp [hcode]⟩

set_option rv_sym.heap true in
/-- **The entry with no nonzero word** (labels 594 to 602): `s6 = 0`, slot `0x20 = 0`, `s4 = 8`, the `d = 0` flag,
`s7 = 8`, `L` reloaded, to label 603. -/
theorem zero_run {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {sp : Word} {M0 : MachineState}
    (hw : WindowsH env sp M0) (hal : sp.toNat % 16 = 0) (htop : sp.toNat + 0xc8 ≤ 0xc0000000)
    (hsl : env.stackLimit.toNat ≤ sp.toNat) {R : Reg → Word} {M : MachineState} (r2 : R .x2 = sp)
    (hc : M.code = M0.code)
    (hk : ∀ R', R' .x2 = sp → R' .x8 = R .x8 → R' .x9 = R .x9 → R' .x19 = R .x19 → R' .x21 = R .x21 →
      R' .x22 = 0#64 → R' .x20 = 8#64 → R' .x26 = 1#64 → R' .x23 = 8#64 → R' .x18 = M.getMem (sp + 88#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1206, ret, top⟩ :: rest, R', M.setMem (sp + 32#64) 0#64⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1188, ret, top⟩ :: rest, R, M⟩ := by
  rv_introT r2
  rv_symTH hp stop [1206] with [_hL]
  exact hk _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Rv64mc.ProofF.BytecodeNew.Members

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.ord_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.ord_run

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.fill_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.fill_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.zero_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.zero_run
