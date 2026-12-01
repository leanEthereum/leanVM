/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.RunMap

  The result's map loop in `Bytecode::new`'s `block_members` (labels 710 to 729, region R15):
  `order.into_iter().map(|index| (members[index].0, mem::take(&mut members[index].1))).collect()` over the sorted
  order `xs` (at `D`, `d` distinct indices below `d`): member `xs[r]`'s four words copied to the result's element `r`
  (at `Rs + 32 r`) and its `Vec<u16>` emptied in place (capacity 0, pointer 2, length 0). The members are given by
  their words in `Me` (`mw0 .. mw3`); after `r` steps the members `xs.take r` are taken and the result holds them in
  order. Writes only `members`' and the result's buffers.

  ## Main definitions

  * `MemT`, `ResT`, `mapW`, `MapI`, `MapO`

  ## Main results

  * `map_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Members.RunDrop
import Rv64mc.Proof.Runtime.CloneT

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **The members** at `q`, those in `tk` taken (`(w, 0, 2, 0)`), the others as in `mw`. -/
def MemT (M : MachineState) (q : Word) (d : Nat) (tk : List Nat) (mw0 mw1 mw2 mw3 : Nat → Word) : Prop :=
  ∀ g, g < d → M.getMem (q + BitVec.ofNat 64 (32 * g)) = mw0 g ∧
    M.getMem (q + BitVec.ofNat 64 (32 * g) + 8#64) = (if g ∈ tk then 0#64 else mw1 g) ∧
    M.getMem (q + BitVec.ofNat 64 (32 * g) + 16#64) = (if g ∈ tk then 2#64 else mw2 g) ∧
    M.getMem (q + BitVec.ofNat 64 (32 * g) + 24#64) = (if g ∈ tk then 0#64 else mw3 g)

/-- **The result's elements** at `Rs`: element `t` member `ys[t]`'s words. -/
def ResT (M : MachineState) (Rs : Word) (ys : List Nat) (mw0 mw1 mw2 mw3 : Nat → Word) : Prop :=
  ∀ t (h : t < ys.length), M.getMem (Rs + BitVec.ofNat 64 (32 * t)) = mw0 ys[t] ∧
    M.getMem (Rs + BitVec.ofNat 64 (32 * t) + 8#64) = mw1 ys[t] ∧
    M.getMem (Rs + BitVec.ofNat 64 (32 * t) + 16#64) = mw2 ys[t] ∧
    M.getMem (Rs + BitVec.ofNat 64 (32 * t) + 24#64) = mw3 ys[t]

/-- The two buffers the map loop writes. -/
def mapW (q Rs d : Nat) (a : Word) : Prop := blkW q (32 * d) a ∨ blkW Rs (32 * d) a

/-- The registers the map loop keeps. -/
def KeepM (R0 R : Reg → Word) : Prop :=
  R .x2 = R0 .x2 ∧ R .x8 = R0 .x8 ∧ R .x9 = R0 .x9 ∧ R .x18 = R0 .x18 ∧ R .x19 = R0 .x19 ∧ R .x20 = R0 .x20 ∧
    R .x21 = R0 .x21 ∧ R .x22 = R0 .x22 ∧ R .x23 = R0 .x23 ∧ R .x25 = R0 .x25 ∧ R .x26 = R0 .x26 ∧ R .x27 = R0 .x27

/-- **The map loop's head** (label 710), `k + 1` of the `d` indices left, `r` mapped. -/
def MapI (env : EnvH) (q Rs D : Word) (d : Nat) (xs : List Nat) (mw0 mw1 mw2 mw3 : Nat → Word) (R0 : Reg → Word)
    (Me : MachineState) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  KeepM R0 R ∧ ∃ r, r + k + 1 = d ∧ R .x24 = BitVec.ofNat 64 r ∧ R .x12 = BitVec.ofNat 64 (8 * (k + 1)) ∧
    (R .x13).toNat = D.toNat + 8 * r ∧ (R .x11).toNat = Rs.toNat + 8 + 32 * r ∧
    MemT M q d (xs.take r) mw0 mw1 mw2 mw3 ∧ ResT M Rs (xs.take r) mw0 mw1 mw2 mw3 ∧
    FrameW (mapW q.toNat Rs.toNat d) Me M ∧ env.Static M ∧ M.code = Me.code

/-- **The map loop's exit** (label 730): every member taken, the result complete. -/
def MapO (env : EnvH) (q Rs : Word) (d : Nat) (xs : List Nat) (mw0 mw1 mw2 mw3 : Nat → Word) (R0 : Reg → Word)
    (Me : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  KeepM R0 R ∧ R .x24 = BitVec.ofNat 64 d ∧ MemT M q d xs mw0 mw1 mw2 mw3 ∧ ResT M Rs xs mw0 mw1 mw2 mw3 ∧
    FrameW (mapW q.toNat Rs.toNat d) Me M ∧ env.Static M ∧ M.code = Me.code

theorem gm (M : MachineState) (a v y : Word) :
    (M.setMem a v).getMem y = if y.toNat = a.toNat then v else M.getMem y := by
  split_ifs with h
  · rw [BitVec.eq_of_toNat_eq h]; exact MachineState.getMem_setMem_eq
  · exact MachineState.getMem_setMem_ne fun e => h (congrArg BitVec.toNat e)

theorem take_succ_mem {xs : List Nat} {r : Nat} (hr : r < xs.length) (g : Nat) :
    g ∈ xs.take (r + 1) ↔ g ∈ xs.take r ∨ g = xs[r] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some, List.mem_append, List.mem_singleton]

-- measured 565k (`#count_heartbeats`, `Elab.async false`): eight reads through seven stores, each split by cases
set_option maxHeartbeats 850000 in
/-- **One step of the map loop on memory**: member `x = xs[r]` (at `B`) copied to element `r` (at `X - 8`) and
taken. -/
theorem map_step {M : MachineState} {q Rs B X v : Word} {d r : Nat} {xs : List Nat}
    {mw0 mw1 mw2 mw3 : Nat → Word} (hrl : r < xs.length) (hxd : xs[r] < d) (hd : d ≤ 16384)
    (hq : q.toNat + 32 * d ≤ 0x78000000) (hR : Rs.toNat + 32 * d ≤ 0x78000000)
    (hqR : q.toNat + 32 * d ≤ Rs.toNat ∨ Rs.toNat + 32 * d ≤ q.toNat) (hrd : r < d)
    (hB : B = q + BitVec.ofNat 64 (32 * xs[r])) (hX : X.toNat = Rs.toNat + 8 + 32 * r)
    (hN : (X + 18446744073709551608#64).toNat = Rs.toNat + 32 * r) (hv : v = 2#64)
    (hnot : xs[r] ∉ xs.take r) (hmt : MemT M q d (xs.take r) mw0 mw1 mw2 mw3)
    (hrt : ResT M Rs (xs.take r) mw0 mw1 mw2 mw3) :
    MemT ((((((((M.setMem (B + 8#64) 0#64).setMem (B + 16#64) v).setMem (B + 24#64) 0#64).setMem
      (X + 18446744073709551608#64) (M.getMem B)).setMem X (M.getMem (B + 8#64))).setMem (X + 8#64)
      (M.getMem (B + 16#64))).setMem (X + 16#64) (M.getMem (B + 24#64)))) q d (xs.take (r + 1)) mw0 mw1 mw2 mw3 ∧
    ResT ((((((((M.setMem (B + 8#64) 0#64).setMem (B + 16#64) v).setMem (B + 24#64) 0#64).setMem
      (X + 18446744073709551608#64) (M.getMem B)).setMem X (M.getMem (B + 8#64))).setMem (X + 8#64)
      (M.getMem (B + 16#64))).setMem (X + 16#64) (M.getMem (B + 24#64)))) Rs (xs.take (r + 1)) mw0 mw1 mw2 mw3 := by
  generalize X + 18446744073709551608#64 = Y at hN ⊢
  have eB : B.toNat = q.toNat + 32 * xs[r] := by rw [hB, toNat_add_ofNat (by omega)]
  have eB8 : (B + 8#64).toNat = q.toNat + 32 * xs[r] + 8 := by rw [toNat_add_ofNat (by omega), eB]
  have eB16 : (B + 16#64).toNat = q.toNat + 32 * xs[r] + 16 := by rw [toNat_add_ofNat (by omega), eB]
  have eB24 : (B + 24#64).toNat = q.toNat + 32 * xs[r] + 24 := by rw [toNat_add_ofNat (by omega), eB]
  have eX8 : (X + 8#64).toNat = Rs.toNat + 32 * r + 16 := by rw [toNat_add_ofNat (by omega), hX]; omega
  have eX16 : (X + 16#64).toNat = Rs.toNat + 32 * r + 24 := by rw [toNat_add_ofNat (by omega), hX]; omega
  obtain ⟨m0, m1, m2, m3⟩ := hmt _ hxd
  simp only [hnot, ite_false] at m1 m2 m3
  rw [← hB] at m0
  have m1' : M.getMem (B + 8#64) = mw1 xs[r] := by rw [hB]; exact m1
  have m2' : M.getMem (B + 16#64) = mw2 xs[r] := by rw [hB]; exact m2
  have m3' : M.getMem (B + 24#64) = mw3 xs[r] := by rw [hB]; exact m3
  refine ⟨fun g hg => ?_, fun t ht => ?_⟩
  · have e0 : (q + BitVec.ofNat 64 (32 * g)).toNat = q.toNat + 32 * g := toNat_add_ofNat (by omega)
    have e8 : (q + BitVec.ofNat 64 (32 * g) + 8#64).toNat = q.toNat + 32 * g + 8 := by
      rw [toNat_add_ofNat (by omega), e0]
    have e16 : (q + BitVec.ofNat 64 (32 * g) + 16#64).toNat = q.toNat + 32 * g + 16 := by
      rw [toNat_add_ofNat (by omega), e0]
    have e24 : (q + BitVec.ofNat 64 (32 * g) + 24#64).toNat = q.toNat + 32 * g + 24 := by
      rw [toNat_add_ofNat (by omega), e0]
    obtain ⟨o0, o1, o2, o3⟩ := hmt g hg
    simp only [gm, take_succ_mem hrl, e0, e8, e16, e24, eB8, eB16, eB24, hX, eX8, eX16, hN]
    clear hmt hrt hB e0 e8 e16 e24 eB8 eB16 eB24 hX eX8 eX16 hN eB
    by_cases hgx : g = xs[r]
    · subst hgx
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | rfl
    · simp only [hgx, or_false]
      rw [o0, o1, o2, o3]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | rfl
  · have hts : t < xs.length := by rw [List.length_take] at ht; omega
    have htd : t < d := by rw [List.length_take] at ht; omega
    have e0 : (Rs + BitVec.ofNat 64 (32 * t)).toNat = Rs.toNat + 32 * t := toNat_add_ofNat (by omega)
    have e8 : (Rs + BitVec.ofNat 64 (32 * t) + 8#64).toNat = Rs.toNat + 32 * t + 8 := by
      rw [toNat_add_ofNat (by omega), e0]
    have e16 : (Rs + BitVec.ofNat 64 (32 * t) + 16#64).toNat = Rs.toNat + 32 * t + 16 := by
      rw [toNat_add_ofNat (by omega), e0]
    have e24 : (Rs + BitVec.ofNat 64 (32 * t) + 24#64).toNat = Rs.toNat + 32 * t + 24 := by
      rw [toNat_add_ofNat (by omega), e0]
    rw [List.getElem_take]
    simp only [gm, e0, e8, e16, e24, eB8, eB16, eB24, hX, eX8, eX16, hN]
    rcases Nat.lt_or_ge t r with htr | htr
    · obtain ⟨o0, o1, o2, o3⟩ := hrt t (by rw [List.length_take]; omega)
      rw [List.getElem_take] at o0 o1 o2 o3
      clear hmt hrt hB e0 e8 e16 e24 eB8 eB16 eB24 hX eX8 eX16 hN eB
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega
    · have htr' : t = r := by rw [List.length_take] at ht; omega
      clear hmt hrt hB e0 e8 e16 e24 eB8 eB16 eB24 hX eX8 eX16 hN eB
      subst htr'
      refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

set_option rv_sym.heap true in
/-- **The map loop** (labels 710 to 729), to label 730. -/
theorem map_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {q Rs D : Word} {d : Nat} {xs : List Nat} {mw0 mw1 mw2 mw3 : Nat → Word} {R0 : Reg → Word} {Me : MachineState}
    (r18 : R0 .x18 = 2#64) (r20 : R0 .x20 = q) (r21 : R0 .x21 = BitVec.ofNat 64 d) (hd : d ≤ 16384)
    (hxl : xs.length = d) (hnd : xs.Nodup) (hxd : ∀ x ∈ xs, x < d)
    (hq : InHeap env q.toNat (32 * d)) (hR : InHeap env Rs.toNat (32 * d)) (hD : InHeap env D.toNat (8 * d))
    (hqR : q.toNat + 32 * d ≤ Rs.toNat ∨ Rs.toNat + 32 * d ≤ q.toNat)
    (hqD : q.toNat + 32 * d ≤ D.toNat ∨ D.toNat + 8 * d ≤ q.toNat)
    (hRD : Rs.toNat + 32 * d ≤ D.toNat ∨ D.toNat + 8 * d ≤ Rs.toNat)
    (hwd : ∀ t (h : t < xs.length), Me.getMem (D + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 xs[t])
    {tw : Word} (hw : WindowsH env tw Me)
    (hx : ∀ R M, MapO env q Rs d xs mw0 mw1 mw2 mw3 R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1460, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, MapI env q Rs D d xs mw0 mw1 mw2 mw3 R0 Me k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1420, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (MapI env q Rs D d xs mw0 mw1 mw2 mw3 R0 Me) fun k R M hI ih => ?_
  obtain ⟨⟨k2, k8, k9, k18, k19, k20, k21, k22, k23, k25, k26, k27⟩, r, hr, r24, r12, r13, r11, hmt, hrt, hF, hSt,
    hcode⟩ := id hI
  have hlay := env.layout
  have hle := hw.heapEnd_le
  obtain ⟨hqb, hqt, hq8⟩ := hq
  obtain ⟨hRb, hRt, hR8⟩ := hR
  obtain ⟨hDb, hDt, hD8⟩ := hD
  have hrd : r < d := by omega
  have hrl : r < xs.length := by omega
  have eD : R .x13 = D + BitVec.ofNat 64 (8 * r) :=
    BitVec.eq_of_toNat_eq (by rw [r13, toNat_add_ofNat (by omega)])
  have hidx : M.getMem (R .x13) = BitVec.ofNat 64 xs[r] := by
    rw [hF _ (fun h => by rcases h with h | h <;> unfold blkW at h <;> omega), eD, hwd r hrl]
  have hxr := hxd _ (List.getElem_mem hrl)
  have hnot : xs[r] ∉ xs.take r := by
    intro hm
    obtain ⟨t, ht, he⟩ := List.getElem_of_mem hm
    rw [List.length_take] at ht
    rw [List.getElem_take] at he
    exact absurd ((List.Nodup.getElem_inj_iff hnd).1 he) (by omega)
  have eA : R0 .x20 + M.getMem (R .x13) <<< 5 = q + BitVec.ofNat 64 (32 * xs[r]) := by
    rw [hidx, r20, shl5_ofNat (by omega)]
  have eAn : (R0 .x20 + M.getMem (R .x13) <<< 5).toNat = q.toNat + 32 * xs[r] := by
    rw [eA, toNat_add_ofNat (by omega)]
  have eN : (R .x11 + 18446744073709551608#64).toNat = Rs.toNat + 32 * r :=
    by rw [Rv64mc.Proof.Runtime.CloneT.toNat_add_neg (k := 8) rfl (by omega), r11]; omega
  have eA8 : (R0 .x20 + M.getMem (R .x13) <<< 5 + 8#64).toNat = q.toNat + 32 * xs[r] + 8 := by
    rw [toNat_add_ofNat (by omega), eAn]
  have eA16 : (R0 .x20 + M.getMem (R .x13) <<< 5 + 16#64).toNat = q.toNat + 32 * xs[r] + 16 := by
    rw [toNat_add_ofNat (by omega), eAn]
  have eA24 : (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64).toNat = q.toNat + 32 * xs[r] + 24 := by
    rw [toNat_add_ofNat (by omega), eAn]
  have eX8 : (R .x11 + 8#64).toNat = Rs.toNat + 32 * r + 16 := by rw [toNat_add_ofNat (by omega), r11]; omega
  have eX16 : (R .x11 + 16#64).toNat = Rs.toNat + 32 * r + 24 := by rw [toNat_add_ofNat (by omega), r11]; omega
  obtain ⟨hmt', hrt'⟩ := map_step (v := R0 .x18) hrl hxr hd (by omega) (by omega) hqR hrd eA r11 eN r18 hnot hmt hrt
  have hF' := (((((((hF.setMem (a := R0 .x20 + M.getMem (R .x13) <<< 5 + 8#64) (v := 0#64)
    (.inl (by unfold blkW; omega))).setMem (a := R0 .x20 + M.getMem (R .x13) <<< 5 + 16#64) (v := R0 .x18)
    (.inl (by unfold blkW; omega))).setMem (a := R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) (v := 0#64)
    (.inl (by unfold blkW; omega))).setMem (a := R .x11 + 18446744073709551608#64)
    (v := M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5)) (.inr (by unfold blkW; omega))).setMem (a := R .x11)
    (v := M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 8#64)) (.inr (by unfold blkW; omega))).setMem
    (a := R .x11 + 8#64) (v := M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 16#64))
    (.inr (by unfold blkW; omega))).setMem (a := R .x11 + 16#64)
    (v := M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64)) (.inr (by unfold blkW; omega)))
  have hSt' := static_heap (static_heap (static_heap (static_heap (static_heap (static_heap (static_heap hSt
    (a := R0 .x20 + M.getMem (R .x13) <<< 5 + 8#64) (v := 0#64) (by omega))
    (a := R0 .x20 + M.getMem (R .x13) <<< 5 + 16#64) (v := R0 .x18) (by omega))
    (a := R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64) (v := 0#64) (by omega))
    (a := R .x11 + 18446744073709551608#64) (v := M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5)) (by omega))
    (a := R .x11) (v := M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 8#64)) (by omega))
    (a := R .x11 + 8#64) (v := M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 16#64)) (by omega))
    (a := R .x11 + 16#64) (v := M.getMem (R0 .x20 + M.getMem (R .x13) <<< 5 + 24#64)) (by omega)
  have e32 : (R .x11 + 32#64).toNat = Rs.toNat + 8 + 32 * (r + 1) := by rw [toNat_add_ofNat (by omega), r11]; omega
  have e13 : (R .x13 + 8#64).toNat = D.toNat + 8 * (r + 1) := by rw [toNat_add_ofNat (by omega), r13]; omega
  clear eN eA8 eA16 eA24 eX8 eX16
  rv_introT hI
  rv_symTH hp stop [1420, 1460] with [_hL]
  · exfalso; rw [hidx, r21, ofNat_le (by omega) (by omega)] at hc; omega
  · have hk0 : k ≠ 0 := fun h0 => hc (by subst h0; rw [r12]; decide)
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ih k' _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, r + 1, by omega,
      by simp only [Tactic.rf]; rw [r24, ofNat_succ], by simp only [Tactic.rf]; rw [r12, sub8 (by omega)], e13, e32,
      hmt', hrt', hF', hSt', by simp [hcode]⟩
  · have hk0 : k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [r12, sub8 (by omega)] at hc
        exact absurd hc (ofNat_ne_zero (by omega) (by omega))
    subst hk0
    have hrd' : r + 1 = d := by omega
    rw [show xs.take (r + 1) = xs by rw [hrd', ← hxl, List.take_length]] at hmt' hrt'
    exact hx _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by simp only [Tactic.rf]; rw [r24, ofNat_succ, hrd'], hmt', hrt', hF', hSt', by simp [hcode]⟩

end Rv64mc.ProofF.BytecodeNew.Members

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.map_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.map_ok
