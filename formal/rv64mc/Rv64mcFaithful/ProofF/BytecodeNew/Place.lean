/-
  Rv64mcFaithful.ProofF.BytecodeNew.Place

  **The placement loop** of a `counting_sort` pass in `Bytecode::new` (labels 460 to 476, `sorted[starts[k]] = item;
  starts[k] += 1` over the old copy `P`, into the new copy `N`): from its head with the first `i` items placed, the
  run reaches label 478 with the new copy holding the Model's `countingSortRust ps 256 (byteKey j)`
  (`CountingSortW.place_all`), writing only `starts` and the new copy. The bounds check `starts[k] < m` always passes
  (`StartsB.place_lt`), so the panic at label 818 is unreachable. The loop is `Total.loop` with the items left.

  ## Main definitions

  * `Wn`, `PlcInv`, `PlcOut`

  ## Main results

  * `arrayAt_keep`, `arr_step'`, `plc_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Prefix

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsB (align_self byteOffset_zero extract_replace0 half_ext)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The pass's write set after the copy is allocated: `starts` and the new copy. -/
def Wn (S N : Nat) (n : Nat) (x : Word) : Prop := blkW S 2056 x ∨ blkW N (16 * n) x

/-- The placement loop's head (label 460) with `k + 1` items left. -/
def PlcInv (env : EnvH) (P S N : Word) (ps : List (Word × BitVec 16)) (j : Nat) (R0 : Reg → Word)
    (Me : MachineState) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = R0 .x2 ∧ R .x8 = R0 .x8 ∧ R .x9 = R0 .x9 ∧ R .x18 = R0 .x18 ∧ R .x19 = R0 .x19 ∧ R .x21 = R0 .x21 ∧
    R .x26 = R0 .x26 + 1#64 ∧ R .x27 = R0 .x27 ∧ R .x22 = P ∧ R .x23 = N ∧ R .x24 = S ∧
    R .x25 = BitVec.ofNat 64 j <<< 3 ∧ (R .x20).toNat = P.toNat + 16 * ps.length ∧
    ∃ i, i + k + 1 = ps.length ∧ (R .x11).toNat = P.toNat + 16 * i ∧
      StartsAt 256 M S (plcG (keyF j ps) ps.length i) ∧
      ArrayAt 16 PairAt M N (place (Model.byteKey j) ps 256 i) ∧
      FrameW (Wn S.toNat N.toNat ps.length) Me M ∧ env.Static M ∧ M.code = Me.code

/-- The placement loop's exit (label 478): the new copy holds the sorted pairs. -/
def PlcOut (env : EnvH) (P S N : Word) (ps : List (Word × BitVec 16)) (j : Nat) (R0 : Reg → Word)
    (Me : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = R0 .x2 ∧ R .x8 = R0 .x8 ∧ R .x9 = R0 .x9 ∧ R .x18 = R0 .x18 ∧ R .x19 = R0 .x19 ∧ R .x21 = R0 .x21 ∧
    R .x26 = R0 .x26 + 1#64 ∧ R .x27 = R0 .x27 ∧ R .x22 = P ∧ R .x23 = N ∧ R .x24 = S ∧
    ArrayAt 16 PairAt M N (Model.countingSortRust ps 256 (Model.byteKey j)) ∧
    FrameW (Wn S.toNat N.toNat ps.length) Me M ∧ env.Static M ∧ M.code = Me.code

theorem setHalfword_al {M : MachineState} {a : Word} {h : BitVec 16} (ha : a.toNat % 8 = 0) :
    M.setHalfword a h = M.setMem a (replaceHalfword (M.getMem a) 0 h) := by
  have e : alignToDword a = a := BitVec.eq_of_toNat_eq (by rw [toNat_alignToDword]; omega)
  have o : byteOffset a = 0 := by rw [byteOffset_eq_toNat_mod]; exact ha
  simp only [MachineState.setHalfword, e, o]

/-- A word outside `starts` and the new copy is kept. -/
theorem wn_keep {M M' : MachineState} {S N n : Nat} {x : Word} (h : FrameW (Wn S N n) M M')
    (h1 : x.toNat + 8 ≤ S ∨ S + 2056 ≤ x.toNat) (h2 : x.toNat + 8 ≤ N ∨ N + 16 * n ≤ x.toNat) :
    M'.getMem x = M.getMem x :=
  h x fun hw => by rcases hw with ⟨a, b⟩ | ⟨a, b⟩ <;> omega

theorem shl4_toNat {v : Nat} (hv : 16 * v < 2 ^ 64) : (BitVec.ofNat 64 v <<< 4).toNat = 16 * v := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

/-- **One placement on the new copy**: element `v` set to `x`, the store into `starts` apart. -/
theorem arr_step' {M : MachineState} {N A Sa it w : Word} {h : BitVec 16} {v : Nat}
    {l : List (Word × BitVec 16)} {x : Word × BitVec 16} (hE : ArrayAt 16 PairAt M N l) (hN8 : N.toNat % 8 = 0)
    (hNn : N.toNat + 16 * l.length < 2 ^ 64) (hv : v < l.length) (eA : A.toNat = N.toNat + 16 * v)
    (hit : it = x.1) (hh : h = x.2) (hSa : Sa.toNat + 8 ≤ N.toNat ∨ N.toNat + 16 * l.length ≤ Sa.toNat) :
    ArrayAt 16 PairAt (((M.setMem A it).setHalfword (A + 8#64) h).setMem Sa w) N (l.set v x) := by
  have eA8 : (A + 8#64).toNat = N.toNat + 16 * v + 8 := by rw [toNat_add_ofNat (by omega), eA]
  rw [setHalfword_al (by rw [eA8]; omega)]
  intro c hc
  rw [List.length_set] at hc
  have ea : (N + BitVec.ofNat 64 (16 * c)).toNat = N.toNat + 16 * c := toNat_add_ofNat (by omega)
  have ea8 : (N + BitVec.ofNat 64 (16 * c) + 8#64).toNat = N.toNat + 16 * c + 8 := by
    rw [toNat_add_ofNat (by omega), ea]
  have a8 : (N + BitVec.ofNat 64 (16 * c) + 8#64).toNat % 8 = 0 := by rw [ea8]; omega
  by_cases e : c = v
  · subst e
    have hA : N + BitVec.ofNat 64 (16 * c) = A := BitVec.eq_of_toNat_eq (by rw [ea, eA])
    rw [List.getElem_set_self]
    refine ⟨?_, ?_⟩
    · rw [hA, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq, hit]
    · rw [← hh, hA]
      rw [hA] at a8
      simp only [MachineState.getHalfword, align_self a8, byteOffset_zero a8]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      exact extract_replace0 _ h
  · rw [List.getElem_set_ne (Ne.symm e)]
    obtain ⟨h1, h2⟩ := hE c hc
    refine ⟨?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact h1
    · rw [← h2]
      simp only [MachineState.getHalfword, align_self a8]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- **One placement step on memory**: `starts`, the new copy, the frame and `Static` after the three stores. -/
theorem plc_step {env : EnvH} {M Me : MachineState} {S N A Sa it w : Word} {h : BitVec 16} {j i : Nat}
    {ps : List (Word × BitVec 16)} (hS : InHeap env S.toNat 2056) (hN : InHeap env N.toNat (16 * ps.length))
    (hSN : N.toNat + 16 * ps.length ≤ S.toNat ∨ S.toNat + 2056 ≤ N.toNat) (hi : i < ps.length)
    (hst : StartsAt 256 M S (plcG (keyF j ps) ps.length i))
    (hE : ArrayAt 16 PairAt M N (place (Model.byteKey j) ps 256 i))
    (hF : FrameW (Wn S.toNat N.toNat ps.length) Me M) (hSt : env.Static M)
    (eA : A.toNat = N.toNat + 16 * plcG (keyF j ps) ps.length i (keyF j ps i))
    (eSa : Sa.toNat = S.toNat + 8 * keyF j ps i)
    (hw : w = BitVec.ofNat 64 (plcG (keyF j ps) ps.length i (keyF j ps i) + 1))
    (hit : it = ps[i].1) (hh : h = ps[i].2) :
    StartsAt 256 (((M.setMem A it).setHalfword (A + 8#64) h).setMem Sa w) S
        (plcG (keyF j ps) ps.length (i + 1)) ∧
      ArrayAt 16 PairAt (((M.setMem A it).setHalfword (A + 8#64) h).setMem Sa w) N
        (place (Model.byteKey j) ps 256 (i + 1)) ∧
      FrameW (Wn S.toNat N.toNat ps.length) Me (((M.setMem A it).setHalfword (A + 8#64) h).setMem Sa w) ∧
      env.Static (((M.setMem A it).setHalfword (A + 8#64) h).setMem Sa w) := by
  have hlay := env.layout
  obtain ⟨hSb, hSt2, hS8⟩ := hS
  obtain ⟨hNb, hNt, hN8⟩ := hN
  have hk : ∀ x ∈ ps, Model.byteKey j x < 256 := fun x _ => Model.byteKey_lt j x
  have hv : plcG (keyF j ps) ps.length i (keyF j ps i) < ps.length := place_lt _ hi
  have hfi : keyF j ps i < 256 := by
    unfold keyF; rw [fk_of_lt _ hi]; exact hk _ (List.getElem_mem hi)
  have eA8 : (A + 8#64).toNat = N.toNat + 16 * plcG (keyF j ps) ps.length i (keyF j ps i) + 8 := by
    rw [toNat_add_ofNat (by omega), eA]
  have hS64 : S.toNat + 8 * (256 + 1) < 2 ^ 64 := by omega
  have eSa' : Sa = S + BitVec.ofNat 64 (8 * keyF j ps i) :=
    BitVec.eq_of_toNat_eq (by rw [eSa, toNat_add_ofNat (by omega)])
  have hlen := place_length (key := Model.byteKey j) hk (K := 256) (Nat.le_of_lt hi)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [setHalfword_al (by rw [eA8]; omega)]
    have h1 := (hst.store_ne hS64 (a := A) (v := it) (by omega)).store_ne hS64 (a := A + 8#64)
      (v := replaceHalfword ((M.setMem A it).getMem (A + 8#64)) 0 h) (by omega)
    rw [eSa', hw]
    exact (h1.store hS64 (by omega)).congr fun c _ => plcG_step _ _ i c
  · rw [place_succ (key := Model.byteKey j) hk hi]
    refine arr_step' hE hN8 (by rw [hlen]; omega) (by rw [hlen]; exact hv) eA hit hh (by rw [hlen]; omega)
  · rw [setHalfword_al (by rw [eA8]; omega)]
    refine ((hF.setMem (Or.inr ⟨by omega, by omega⟩)).setMem (Or.inr ⟨by rw [eA8]; omega, by rw [eA8]; omega⟩)).setMem
      (Or.inl ⟨by omega, by omega⟩)
  · rw [setHalfword_al (by rw [eA8]; omega)]
    exact static_heap (static_heap (static_heap hSt (by omega)) (by omega)) (by omega)

set_option rv_sym.heap true in
/-- **The placement loop** (labels 460 to 476), from its head to label 478. -/
theorem plc_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {P S N : Word} {ps : List (Word × BitVec 16)} {j : Nat} {R0 : Reg → Word} {Me : MachineState}
    (hA : ArrayAt 16 PairAt Me P ps) (hP : InHeap env P.toNat (16 * ps.length))
    (hS : InHeap env S.toNat 2056) (hN : InHeap env N.toNat (16 * ps.length))
    (hPS : P.toNat + 16 * ps.length ≤ S.toNat ∨ S.toNat + 2056 ≤ P.toNat)
    (hPN : P.toNat + 16 * ps.length ≤ N.toNat ∨ N.toNat + 16 * ps.length ≤ P.toNat)
    (hSN : N.toNat + 16 * ps.length ≤ S.toNat ∨ S.toNat + 2056 ≤ N.toNat)
    {tw : Word} (hw : WindowsH env tw Me) (h21 : R0 .x21 = BitVec.ofNat 64 ps.length)
    (hx : ∀ R M, PlcOut env P S N ps j R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 956, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, PlcInv env P S N ps j R0 Me k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 920, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (PlcInv env P S N ps j R0 Me) fun k R M hI ih => ?_
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h20, i', hi, h11, hst, hE, hF, hSt, hcode⟩ := id hI
  have hP' := hP
  have hS' := hS
  have hN' := hN
  obtain ⟨hPb, hPt, hP8⟩ := hP
  obtain ⟨hSb, hSt2, hS8⟩ := hS
  obtain ⟨hNb, hNt, hN8⟩ := hN
  have hS64 : S.toNat + 2056 < 2 ^ 64 := by omega
  have hil : i' < ps.length := by omega
  have hx11 : R .x11 = P + BitVec.ofNat 64 (16 * i') :=
    BitVec.eq_of_toNat_eq (by rw [h11, toNat_add_ofNat (by omega)])
  have e16 : (P + BitVec.ofNat 64 (16 * i')).toNat = P.toNat + 16 * i' := toNat_add_ofNat (by omega)
  have e8 : (P + BitVec.ofNat 64 (16 * i') + 8#64).toNat = P.toNat + 16 * i' + 8 := by
    rw [toNat_add_ofNat (by rw [e16]; omega), e16]
  have hw0 : M.getMem (R .x11) = ps[i'].1 := by
    rw [wn_keep hF (by rw [h11]; omega) (by rw [h11]; omega), hx11]; exact (hA i' hil).1
  have hh0 : M.getHalfword (R .x11 + 8#64) = ps[i'].2 := by
    rw [hx11]
    exact (Rv64mc.Proof.Bytecode.CountingSortPairsB.half_of_dword (by rw [e8]; omega) (by rw [e8]; omega)
      (wn_keep hF (by rw [e8]; omega) (by rw [e8]; omega))).trans (hA i' hil).2
  have hkey : (M.getMem (R .x11) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat &&& 255#64).toNat =
      keyF j ps i' := by
    rw [key_eq j _ ps[i'].2, hw0, keyF, fk_of_lt _ hil]
  have hK := byte_le (M.getMem (R .x11) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat)
  have eS := start_toNat (S := S) hS64 hK
  have hSk : M.getMem (S + (M.getMem (R .x11) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat &&& 255#64) <<< 3) =
      BitVec.ofNat 64 (plcG (keyF j ps) ps.length i' (keyF j ps i')) := by
    rw [Rv64mc.Proof.Bytecode.CountingSortPairsB.addrK, hst _ (by omega), hkey]
  have hv : plcG (keyF j ps) ps.length i' (keyF j ps i') < ps.length := place_lt _ hil
  have eA : (N + M.getMem (S + (M.getMem (R .x11) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat &&&
      255#64) <<< 3) <<< 4).toNat = N.toNat + 16 * plcG (keyF j ps) ps.length i' (keyF j ps i') := by
    have e4 : (M.getMem (S + (M.getMem (R .x11) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat &&&
        255#64) <<< 3) <<< 4).toNat = 16 * plcG (keyF j ps) ps.length i' (keyF j ps i') := by
      rw [hSk, shl4_toNat (by omega)]
    rw [BitVec.toNat_add, e4]; omega
  have eA8 : (N + M.getMem (S + (M.getMem (R .x11) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat &&&
      255#64) <<< 3) <<< 4 + 8#64).toNat = N.toNat + 16 * plcG (keyF j ps) ps.length i' (keyF j ps i') + 8 := by
    rw [toNat_add_ofNat (by rw [eA]; omega), eA]
  have e118 : (R .x11 + 8#64).toNat = P.toNat + 16 * i' + 8 := by rw [toNat_add_ofNat (by omega), h11]
  have eSa : (S + (M.getMem (R .x11) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat &&& 255#64) <<< 3).toNat =
      S.toNat + 8 * keyF j ps i' := by rw [eS, hkey]
  have hkl : keyF j ps i' < 256 := by
    unfold keyF; rw [fk_of_lt _ hil]; exact Model.byteKey_lt j _
  have hwv : M.getMem (S + (M.getMem (R .x11) >>> ((BitVec.ofNat 64 j <<< 3) &&& 63#64).toNat &&& 255#64) <<< 3) +
      1#64 = BitVec.ofNat 64 (plcG (keyF j ps) ps.length i' (keyF j ps i') + 1) := by
    rw [hSk, ← add_ofNat]
  have hhv : BitVec.truncate 16 ((UnOp.sext Width.b2).eval (BitVec.zeroExtend 64
      (M.getHalfword (R .x11 + 8#64)))) = ps[i'].2 := by rw [half_ext, hh0]
  have e16' : (R .x11 + 16#64).toNat = (R .x11).toNat + 16 := toNat_add_ofNat (by omega)
  rv_introT hI
  rv_symT hp stop [920, 956, 1636] with [_hL]
  all_goals try first
    | exact win_blk hw hP' h11 (by omega)
    | exact win_blk hw hP' (o := 16 * i' + 8) (by omega) (by omega)
    | exact win_blk hw hS' eSa (by omega)
    | exact win_blk hw hN' eA (by omega)
    | exact win_blk hw hN' (o := 16 * plcG (keyF j ps) ps.length i' (keyF j ps i') + 8) (by omega) (by omega)
    | exact noCode_blk hw (by simp [hcode]) hS' eSa (by omega) (by omega)
    | exact noCode_blk hw (by simp [hcode]) hN' eA (by omega) (by omega)
    | exact noCode_blk hw (by simp [hcode]) hN' (o := 16 * plcG (keyF j ps) ps.length i' (keyF j ps i') + 8)
        (by omega) (by omega) (by omega)
  · exfalso
    rw [hSk, h21, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hc
    omega
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e16', h20]; omega))
    obtain ⟨s1, s2, s3, s4⟩ := plc_step hS' hN' hSN hil hst hE hF hSt eA eSa hwv hw0 hhv
    exact ih (k - 1) _ _ (by omega) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h20, i' + 1,
      by omega, by simp only [Tactic.rf]; rw [e16']; omega, s1, s2, s3, s4, by simp [hcode]⟩
  · have hjn : i' + 1 = ps.length := by
      have := congrArg BitVec.toNat hc
      rw [e16', h20] at this
      omega
    obtain ⟨-, s2, s3, s4⟩ := plc_step hS' hN' hSN hil hst hE hF hSt eA eSa hwv hw0 hhv
    refine hx _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, s3, s4, by simp [hcode]⟩
    rw [← place_all, ← hjn]
    exact s2

end Rv64mc.ProofF.BytecodeNew

/-- info: 'Rv64mc.ProofF.BytecodeNew.plc_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.plc_ok
