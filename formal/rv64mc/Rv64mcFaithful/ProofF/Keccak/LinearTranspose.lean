/-
  Rv64mcFaithful.ProofF.Keccak.LinearTranspose

  **`linear_transpose::<E>` meets `LinearTransposeC`** over any program holding its template
  (`LinearTranspose/Defs.lean`), from its callees' contracts as hypotheses: `memset` (`MemsetGH`, track T's),
  `allocate_first_fit` (`AffSpecT`), `halt` (`HaltH`), the two panic stubs (`AbortsH`), and the tables' words
  (`LtDataAt`). The parts: `entry` (the prologue, the length check, `g` zeroed), `fill` (`g`), `cols_entry` and
  `cols` (the column sums), `alloc` (the result's block), `rstep` (the result, by induction), and the return here.

  ## Main results

  * `rloop`, `total`
-/

import Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Out

namespace Rv64mc.ProofF.Keccak.LinearTranspose

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.Keccak.LinearTransposeE (Link tmpl)
open Rv64mc.ProofF.Keccak.Callees (MemsetGH)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.Proof.Keccak (PairsAt)
open Rv64mc.Proof.Keccak.LinearTranspose (gF colsF outE)

/-- **The result's loop**, from its head at position `j` to label 170 with every position. -/
theorem rloop (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {ws : List E} {live own : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hW : WindowsH env top m)
    (hlim : env.stackLimit.toNat + 30816 ≤ top.toNat) (htal : top.toNat % 16 = 0) {P : Word}
    (k340 : ∀ R' M', RegsB top regs R' → R' .x10 = P → KH env live own τ ret top regs m P M' →
      PairsAt M' P (fun k => Model.limbs (outE ws k)) 1600 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 340, ret, top⟩ :: rest, R', M'⟩) :
    ∀ n j R M, j + n + 1 = 1600 → RegsR top regs R P j → KH env live own τ ret top regs m P M →
      PairsAt M (top + gO) (gF ws) 1600 → PairsAt M (top + cO) (colsF ws 1600) 320 →
      PairsAt M P (fun k => Model.limbs (outE ws k)) j →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 322, ret, top⟩ :: rest, R, M⟩ := by
  intro n
  induction n with
  | zero =>
    intro j R M h hR hK hg hc ho
    exact rstep env p i L hp hW hlim htal (by omega) hR hK hg hc ho (fun h' => absurd h' (by omega))
      fun _ => k340
  | succ n ih =>
    intro j R M h hR hK hg hc ho
    exact rstep env p i L hp hW hlim htal (by omega) hR hK hg hc ho
      (fun _ R' M' hR' hK' hg' hc' ho' => ih (j + 1) R' M' (by omega) hR' hK' hg' hc' ho') fun _ => k340

/-- **The result's `Vec<E>`** from its header's three words and its buffer's elements: a `Vec` of `1600` positions
owning the result's block. -/
theorem evec_of {M : MachineState} {a P : Word} {ws : List E} (hP : P.toNat + 25600 < 2 ^ 64)
    (h0 : M.getMem a = 1600#64) (h8 : M.getMem (a + 8#64) = P) (h16 : M.getMem (a + 16#64) = 1600#64)
    (ho : PairsAt M P (fun k => Model.limbs (outE ws k)) 1600) :
    Shared.EVecAtH M a (((List.range 1600).map (outE ws)).map Model.limbs) [⟨P.toNat, ltP⟩] := by
  refine ⟨1600, P, [⟨P.toNat, ltP⟩], List.replicate 1600 [], ?_, h8, ?_,
    by rw [List.length_map, List.length_map, List.length_range], by decide, by omega,
    .inr ⟨by decide, _, rfl, rfl, rfl⟩,
    by rw [List.length_replicate, List.length_map, List.length_map, List.length_range], fun k hk _ => ?_,
    by rw [List.flatten_replicate_nil, List.append_nil]⟩
  · rw [show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl, BitVec.add_zero]; exact h0
  · rw [List.length_map, List.length_map, List.length_range]; exact h16
  · rw [List.length_map, List.length_map, List.length_range] at hk
    refine ⟨⟨?_, ?_⟩, List.getElem_replicate ..⟩
    · rw [show BitVec.ofNat 64 GenF.Layouts.E.c0 = 0#64 from rfl, BitVec.add_zero]
      simpa [GenF.Layouts.E.byteSize] using (ho k hk).1
    · simpa [GenF.Layouts.E.byteSize] using (ho k hk).2

set_option rv_sym.heap true in
/-- **`linear_transpose::<E>` meets its contract**, from its callees'. -/
theorem total (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hD : LtDataAt env L) (hA : LtAddr L) (hA8 : L.d_c8_e5d50e4a.addr.toNat % 8 = 0)
    (hO : Offs env.alloc) (hDA : L.d_ALLOCATOR.addr.toNat = env.alloc.heap) {needM needA needB : Nat}
    (hms : MemsetGH env p L.memset.idx needM) (haf : AbortsH env p L.assertFailedUsizeUsize.idx needA)
    (hpb : AbortsH env p L.panicBoundsCheck.idx needB) (haff : AffSpecT env p L.allocateFirstFit.idx)
    (hhalt : HaltH env p L.halt.idx) {need : Nat} (hnM : 30816 + needM ≤ need) (hnA : 30816 + needA ≤ need)
    (hnB : 30816 + needB ≤ need) : LinearTransposeC env p i need := by
  intro ws live own τ Q ret top rest regs m hpre hstop hk
  have hpre' := hpre
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨⟨hown, hsl, hslot⟩, hH⟩, hal⟩, hW⟩ := hpre'
  have hlimit := hW.stackLimit_ge
  have hlim : env.stackLimit.toNat + 30816 ≤ top.toNat := by omega
  refine entry env p i L hp hL hnM hnA hms haf ws hpre
    (fun hl fr st r' m' h2 hacc => hstop fr st r' m' ⟨h2, .inr ?_⟩ hacc)
    fun hlen R M hR hK => ?_
  · unfold LtFail Model.linearTransposeRust; simp only [hl, ↓reduceIte]
  have hlim' : env.stackLimit.toNat + 30816 + needB ≤ top.toNat := by omega
  have hlimM : env.stackLimit.toNat + 30816 + needM ≤ top.toNat := by omega
  rw [hsp] at hsl
  refine fill env p i L hp hL hpb hD hA hlen hW hlim' hal hsl (fun R1 M1 hR1 hK1 hg1 => ?_) hR hK
  refine cols_entry env p i L hp hL hms hW hlimM hal hR1 hK1 hg1 fun R2 M2 hR2 hK2 hg2 hc2 => ?_
  refine cols env p i L hp hW hlim hal (fun R3 M3 hR3 hK3 hg3 hc3 => ?_) 1599 0 R2 M2 rfl hR2 hK2 hg2 hc2
  refine alloc env p i L hp hL hD hO hDA hA8 haff hhalt hsp hW hlim hal hH
    (fun fr st r' m' h2 hr hacc => hstop fr st r' m' ⟨h2, .inl hr⟩ hacc)
    hR3 hK3 hg3 hc3 fun P R4 M4 hR4 hK4 hg4 hc4 => ?_
  refine rloop env p i L hp hW hlim hal (fun R5 M5 hR5 h10 hK5 ho5 => ?_) 1599 0 R4 M4 rfl hR4 hK4 hg4 hc4
    (fun k hk => absurd hk (by omega))
  -- the return: the header into the slot, the saved registers back
  obtain ⟨h2, b8, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27⟩ := hR5
  have hR := And.intro h2 (And.intro b8 (And.intro h10 (And.intro b21 (And.intro b22 (And.intro b23 (And.intro b24
    (And.intro b25 (And.intro b26 b27))))))))
  rv_introT hR
  obtain ⟨hs5, hf5, hst5, hc5, ⟨h', hA', hhi'⟩, hfr5, hb5, he5, hp85⟩ := hK5
  obtain ⟨ha8, hta, hac⟩ := hslot
  rw [hsp] at hta
  simp only [GenF.Layouts.Vec.byteSize] at hac
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have htl := hW.top_le
  have hss := env.stat_le_stack
  have hlay := env.layout
  have hwin : ∀ x : Word, (regs .x10).toNat ≤ x.toNat → x.toNat + 8 ≤ (regs .x10).toNat + 24 →
      inWindow x 8 = true := fun x h1 h2 => inWindow_iff.2 (.inr ⟨by omega, by omega⟩)
  have hout : ∀ x : Word, (regs .x10).toNat ≤ x.toNat → x.toNat < (regs .x10).toNat + 24 →
      HeapW env live own LtOut regs m x := fun x h1 h2 => HeapW.out ⟨h1, h2⟩
  have n1 : regs .x10 ≠ regs .x10 + 16#64 := fun e => by have := congrArg BitVec.toNat e; omega
  have n2 : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := fun e => by have := congrArg BitVec.toNat e; omega
  have n3 : regs .x10 + 8#64 ≠ regs .x10 := fun e => by have := congrArg BitVec.toNat e; omega
  have hfS : FrameW (fun x : Word => (regs .x10).toNat ≤ x.toNat ∧ x.toNat < (regs .x10).toNat + 24) M5
      (((M5.setMem (regs .x10 + 8#64) P).setMem (regs .x10) 1600#64).setMem (regs .x10 + 16#64) 1600#64) :=
    (((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
      ⟨by omega, by omega⟩
  have hPt := he5
  rw [ltP_eq] at hPt
  have hPh : P.toNat + 25600 ≤ (regs .x10).toNat := by
    have := env.alloc_ok; unfold AllocEnv.Ok at this; omega
  have ho3 : PairsAt (((M5.setMem (regs .x10 + 8#64) P).setMem (regs .x10) 1600#64).setMem (regs .x10 + 16#64)
      1600#64) P (fun k => Model.limbs (outE ws k)) 1600 :=
    ((ho5.store_out (by omega) (.inr (by omega))).store_out (by omega) (.inr (by omega))).store_out (by omega)
      (.inr (by omega))
  rv_introT hR
  rv_symTH hp with [hL]
  · exact ((hf5.setMem (hout _ (by omega) (by omega))).setMem (hout _ (by omega) (by omega))).setMem
      (hout _ (by omega) (by omega))
  · refine ⟨h', _, allocAt_keep hA' hfS fun x hx => ⟨by omega, by omega⟩,
      ⟨fun b hb _ => List.mem_cons_of_mem _ hb, fun b hb hbl => ?_⟩, _, [⟨P.toNat, ltP⟩],
      Model.linearTransposeRust_some hlen, evec_of (by omega) ?_ ?_ ?_ ho3, rfl,
      fun b hb => by rw [List.mem_singleton.1 hb]; exact hfr5⟩
    · rcases List.mem_cons.1 hb with rfl | h
      · exact le_trans (Canon.stop_le_hi hA'.1.2.2.1 (List.mem_cons_self ..)) hhi'
      · exact absurd h hbl
    · rw [MachineState.getMem_setMem_ne n1, MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne n2, MachineState.getMem_setMem_ne n3, MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_eq]

end Rv64mc.ProofF.Keccak.LinearTranspose
