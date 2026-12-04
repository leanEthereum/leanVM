/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.Front

  **`table_sumcheck` from its entry to the `sumcheck` call's setup** (labels 0 to 84): the frame, `n = maxHeight
  heights`, and `vec![None; n]` (none for `n = 0`), to label 85 with `Mx` from the entry.

  ## Main results

  * `mem1_get`, `front_opts`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Entry
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.MaxLoop
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Alloc
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.NoneFill
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowHead
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmPre

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.ProofF.Bus.FromElemForms (mem0 mem0_frame)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The entry's memory outside the frame** reads as at the entry. -/
theorem mem1_get {m : MachineState} {regs : Reg → Word} (hlim : env.stackLimit.toNat + 576 ≤ top.toNat) {y : Word}
    (hy : ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat)) : (mem1 m top ret regs).getMem y = m.getMem y := by
  have ne : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 8 ≤ k → k ≤ 576 → y ≠ top + c := fun c k hc h1 h2 e => by
    have := toNat_neg (t := top) hc (by omega); rw [← e] at this; omega
  unfold mem1
  rw [MachineState.getMem_setMem_ne (ne _ 424 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 536 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 440 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 512 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 480 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 472 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 464 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 496 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 488 rfl (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne _ 432 rfl (by omega) (by omega))]
  exact mem0_frame (env := env) (by omega) y fun ⟨a, b⟩ => hy ⟨by omega, b⟩

/-- **From the entry to label 85**: the frame and the spills, `n = maxHeight heights` (the heights read at the
entry), and `vec![None; n]`: for `n = 0` none and the dangling `8`, else a new block `q` of `alignSize (24 n)` bytes
in use, its `n` tags `None`'s; `halt` without `Room`. -/
theorem front_opts (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR.addr = 0xa0002008#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) {regs : Reg → Word} {m : MachineState} (hW : WindowsH env top m)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hx2 : regs .x2 = top)
    (hx1 : regs .x1 = ret) {Out : Word → Prop} {live : List Hole} {τ : Nat} {g : LHeap}
    (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ) (hst : env.Static m)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    {heights : List Nat} (hU : UsizeSliceH env top (regs .x13) (regs .x14) heights m)
    (hK : KeptH env live [] top (regs .x13) (usizeBytes * heights.length))
    (hn : maxHeight heights ≤ 0x0555555555555555)
    (hdat : (L.d_c8_d6dfd6bc.hi + L.d_c8_d6dfd6bc.lo, 0x0555555555555555#64) ∈ env.data)
    (hstop : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < maxHeight heights ∧
      ¬ Room env.alloc τ (alignSize (24 * maxHeight heights)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' M' (lv : List Hole) (τ' : Nat) (q : Word), r' .x2 = top + 18446744073709551040#64 →
      r' .x8 = regs .x14 <<< 3 → r' .x21 = regs .x16 → r' .x22 = regs .x14 →
      r' .x16 = BitVec.ofNat 64 (maxHeight heights) → r' .x18 = BitVec.ofNat 64 (maxHeight heights) → r' .x26 = q →
      Mx env Out live lv τ' top ret regs m M' →
      (∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat - 128 →
        M'.getMem y = (mem1 m top ret regs).getMem y) →
      (maxHeight heights = 0 → lv = live ∧ τ' = τ ∧ q = 8#64) →
      (0 < maxHeight heights → lv = ⟨q.toNat, alignSize (24 * maxHeight heights)⟩ :: live ∧
        τ' = τ + alignSize (24 * maxHeight heights) ∧ q.toNat % 8 = 0 ∧ env.alloc.bottom ≤ q.toNat ∧
        q.toNat + alignSize (24 * maxHeight heights) ≤ env.alloc.top ∧ Nones M' q (maxHeight heights)) →
      At p i Q ret top rest 170 r' M') :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, regs, m⟩ := by
  have hlim : env.stackLimit.toNat + 576 ≤ top.toNat := by omega
  have hlim1 : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have hu : usizeBytes = 8 := rfl
  obtain ⟨hlen, hend, hel, hpw⟩ := hU
  rw [hu] at hend hpw hK
  have hM : Mx env Out live live τ top ret regs m (mem1 m top ret regs) := Mx.mem1 hA hτ hx2 hlim hst hW
  have hHs : heights.length < 2 ^ 61 := by omega
  have hw : ∀ k (h : k < heights.length), (regs .x13 + BitVec.ofNat 64 (8 * k)).toNat = (regs .x13).toNat + 8 * k :=
    fun k h => toNat_off (by omega)
  have hrd : ∀ k, k < heights.length → inWindow (regs .x13 + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (regs .x13 + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by
    intro k hk
    rcases hpw with h0 | ⟨ha, hwi, -⟩
    · rw [h0] at hk; exact absurd hk (Nat.not_lt_zero _)
    · have e := hw k hk
      refine ⟨?_, by omega⟩
      rcases inWindow_iff.1 hwi with h | h
      · exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
      · exact inWindow_iff.2 (.inr ⟨by omega, by omega⟩)
  have hval : ∀ k (h : k < heights.length),
      (mem1 m top ret regs).getMem (regs .x13 + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 heights[k] := by
    intro k hk
    have hx := hK (regs .x13 + BitVec.ofNat 64 (8 * k)) (by rw [hw k hk]; omega) (by rw [hw k hk]; omega)
    rw [mem1_get hlim fun h => hx (.inl h)]
    have := (hel k hk).2
    rw [hu] at this
    exact this
  have hlt : ∀ x ∈ heights, x < 2 ^ 64 := fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    exact (hel k hk).1
  refine entry hp hW hroom h16 hx2 hx1 fun r e2 e8 e13 e14 e21 e22 => ?_
  have h8 : r .x8 = BitVec.ofNat 64 (8 * heights.length) := by
    rw [e8, hlen, ofNat_shl, show heights.length * 2 ^ 3 = 8 * heights.length by omega]
  refine mx_all hp hrd hval hlt hHs e13 (e14.trans hlen) (e22.trans hlen) h8
    (fun hnil r' f2 f8 f21 f22 _ => no_height hp fun r'' g2 g8 g21 g22 g16 g18 g26 => ?_)
    fun r' x16 f2 f8 f21 f22 _ => ?_
  · subst hnil
    exact hk r'' _ live τ 8#64 (g2.trans (f2.trans e2)) (g8.trans (f8.trans e8)) (g21.trans (f21.trans e21))
      (g22.trans (f22.trans e22)) g16 (by rw [g18]; rfl) g26 hM (fun _ _ _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
      fun h => absurd h (by decide)
  refine alloc_opts hp hL hae hDA hF hH hroom h16 hM hx2 (fun _ hb => hb) hn hdat (f2.trans e2) x16 hstop
    (fun h0 r'' g2 g8 g21 g22 g16 g18 g26 => ?_) fun qw r'' M' hpos g2 g8 g21 g22 g18 g9 g26 qa qb qt hM' hfA => ?_
  · exact hk r'' _ live τ 8#64 g2 (g8.trans (f8.trans e8)) (g21.trans (f21.trans e21)) (g22.trans (f22.trans e22))
      (by rw [g16, h0]) (by rw [g18, h0]) g26 hM (fun _ _ _ => rfl) (fun _ => ⟨rfl, rfl, rfl⟩)
      fun h => absurd h0 (by omega)
  have hWn := hM'.2.2.2.2.1
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hWn.winFacts
  obtain ⟨f1, f2', f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hle := le_alignSize (24 * maxHeight heights)
  have hD : NfD env qw (maxHeight heights) := by
    refine ⟨fun j hj => ?_, fun a h1 h2 => ?_, by omega, qa⟩
    · have e := toNat_off (q := qw) (n := 24 * j) (by omega)
      exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    · have := env.alloc_ok.2.2.2.2
      omega
  refine nf_all hp hWn hM'.2.2.2.1 hD g18 g9 g26 fun r3 M3 h16'' hregs hN hBK => ?_
  have hnd := hM'.nodup
  rw [List.nodup_cons] at hnd
  have hM3 : Mx env Out live (⟨qw.toNat, alignSize (24 * maxHeight heights)⟩ :: live)
      (τ + alignSize (24 * maxHeight heights)) top ret regs m M3 :=
    hM'.write hx2 hlim1 (fun b hb => List.mem_cons_of_mem _ hb) hOs
      (W := fun y => qw.toNat ≤ y.toNat ∧ y.toNat < qw.toNat + 24 * maxHeight heights)
      (fun y hy => .inr (.inr ⟨_, List.mem_cons_self .., hnd.1, by
        simp only [Hole.Mem, Hole.stop]; omega⟩))
      (fun a ha => hBK.1 a (by omega)) hBK.2.1 hBK.2.2
  refine hk r3 M3 _ _ qw ?_ ?_ ?_ ?_ h16'' ?_ ?_ hM3
    (fun y h1 h2 => (hBK.1 y (.inr (by omega))).trans (hfA y h1 h2)) (fun h => absurd hpos (by omega)) fun _ =>
    ⟨rfl, rfl, qa, qb, qt, hN⟩
  · rw [hregs .x2 (by decide) (by decide) (by decide)]; exact g2
  · rw [hregs .x8 (by decide) (by decide) (by decide)]; exact g8.trans (f8.trans e8)
  · rw [hregs .x21 (by decide) (by decide) (by decide)]; exact g21.trans (f21.trans e21)
  · rw [hregs .x22 (by decide) (by decide) (by decide)]; exact g22.trans (f22.trans e22)
  · rw [hregs .x18 (by decide) (by decide) (by decide)]; exact g18
  · rw [hregs .x26 (by decide) (by decide) (by decide)]; exact g26

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.front_opts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms front_opts

end Rv64mc.ProofF.Bus.TableSumcheck
