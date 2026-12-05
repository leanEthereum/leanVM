/-
  Rv64mcFaithful.ProofF.Walk.P9OkA

  **P9's `Ok` path, first segment** (labels 863 to 885): from `S863` on `verify_keccak`'s `some (o, t)`, the result
  slot at `sp + 0x418` loaded (the `Err` niche not taken), the outputs' pointer and length and `inputs.1`'s header
  stored at `sp + 0x3f0` to `0x410` (`ms9a`), then `outputs = None` to label 902 (`S902`), else the claims' capacity
  against their count: full to label 1265 (`S1265`), room to label 886 (`S886`).

  ## Main definitions

  * `ms9a`

  ## Main results

  * `ms9a_keep`, `ms9a_get`, `Fix8.bK9`, `S863.ok9a`, `s886_9a`, `s1265_9a`, `s902_9a`
  * `seg9OkA`
-/

import Rv64mcFaithful.ProofF.Walk.P9OkCommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The five stores 877 to 881** from `sp`: the outputs' pointer and length to `0x3f0`, `0x3f8`, `inputs.1`'s
header from `0x418` to `0x400`. -/
def ms9a (M : MachineState) (sp : Word) : MachineState :=
  ((((M.setMem (sp + 1008#64) (M.getMem (sp + 1104#64))).setMem (sp + 1016#64) (M.getMem (sp + 1112#64))).setMem
    (sp + 1024#64) (M.getMem (sp + 1048#64))).setMem (sp + 1032#64) (M.getMem (sp + 1056#64))).setMem
    (sp + 1040#64) (M.getMem (sp + 1064#64))

/-- The stores write the 40 bytes from `sp + 0x3f0` only. -/
theorem ms9a_keep {M : MachineState} {sp y : Word} (hsp : sp.toNat + 1048 < 2 ^ 64)
    (hy : ¬ (sp.toNat + 1008 ≤ y.toNat ∧ y.toNat < sp.toNat + 1048)) : (ms9a M sp).getMem y = M.getMem y := by
  have ne : ∀ k : Nat, 1008 ≤ k → k < 1048 → y ≠ sp + BitVec.ofNat 64 k := fun k h1 h2 h => by
    have := congrArg BitVec.toNat h; rw [toNat_add_ofNat (by omega)] at this; omega
  unfold ms9a
  rw [MachineState.getMem_setMem_ne (ne 1040 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne 1032 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne 1024 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne 1016 (by omega) (by omega)),
    MachineState.getMem_setMem_ne (ne 1008 (by omega) (by omega))]

/-- The stores' five words. -/
theorem ms9a_get {M : MachineState} {sp : Word} (hsp : sp.toNat + 1048 < 2 ^ 64) :
    (ms9a M sp).getMem (sp + 1008#64) = M.getMem (sp + 1104#64) ∧
    (ms9a M sp).getMem (sp + 1016#64) = M.getMem (sp + 1112#64) ∧
    (ms9a M sp).getMem (sp + 1024#64) = M.getMem (sp + 1048#64) ∧
    (ms9a M sp).getMem (sp + 1032#64) = M.getMem (sp + 1056#64) ∧
    (ms9a M sp).getMem (sp + 1040#64) = M.getMem (sp + 1064#64) := by
  have ne : ∀ j k : Nat, j < 1048 → k < 1048 → j ≠ k → sp + BitVec.ofNat 64 j ≠ sp + BitVec.ofNat 64 k :=
    fun j k hj hk hjk h => by
      have := congrArg BitVec.toNat h; rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this; omega
  unfold ms9a
  simp [MachineState.getMem_setMem_ne, ne]

/-- `Fix8` does not read the slices' blocks `bK`. -/
theorem Fix8.bK9 {v : Cut.V} {k : Cut.Bk} {r : Reg → Word} {M : MachineState} (h : Fix8 V v k r M)
    (bsl : List Hole) : Fix8 V v { k with bK := bsl } r M :=
  let ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c⟩ := h
  ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, b, c⟩

/-- **Labels 863 to 881 on `verify_keccak`'s `some (o, t)`**: the openings at `sp + 0x418` split into `inputs.1`'s
blocks `bp`, the slices' `bsl` and the outputs' `bo`; after the five stores (`ms9a`), `B9` for every register file
holding the loaded words, the claims and their header words, the heap with the slices' blocks before the point's, and
the outputs' capacity word at `sp + 0x448`: the niche where `outputs = None`, else `Out9`. -/
theorem S863.ok9a (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {pv : List E × List E} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : S863 V v k pv lv r M) {o : Model.KeccakOpenings} {t : Model.TState}
    (hk : (Model.verifyKeccakRust v.l.keccak pv.1 (Cut.out9 pv.2)).run v.t6 = some (o, t)) :
    ∃ bp bsl bo : List Hole,
      (∀ r' : Reg → Word, r' .x2 = V.sp → r' .x13 = M.getMem (V.sp + 1088#64) →
        r' .x19 = M.getMem (V.sp + 1072#64) → r' .x22 = M.getMem (V.sp + 1080#64) → r' .x23 = r .x23 →
        r' .x24 = M.getMem (V.sp + 584#64) → r' .x25 = r .x25 → r' .x26 = r .x26 → r' .x27 = r .x27 →
        B9 V (v.k9 o v.t6.streamOffset t.streamOffset t) { k with bK := bsl } bp r' (ms9a M V.sp)) ∧
      ColumnClaimsAtH (ms9a M V.sp) (Cut.sl V.R0 0x328) (cs9 v) k.bC ∧
      (ms9a M V.sp).getMem (Cut.sl V.R0 0x328) = M.getMem (V.sp + 808#64) ∧
      M.getMem (V.sp + 808#64) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len9 v)) ∧
      M.getMem (V.sp + 824#64) = BitVec.ofNat 64 (len9 v) ∧
      capTo (Cut.capT v.bus v.evs) (len9 v) < 2 ^ 60 ∧
      Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv (ms9a M V.sp) (k.toM ++ k.bC ++ k.bP ++ bsl ++ bp ++ bo) 9
        (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2) ∧
      (o.outputs = none → M.getMem (V.sp + 1096#64) = 18446744073709551615#64 ∧ bo = []) ∧
      (∀ pw, o.outputs = some pw → M.getMem (V.sp + 1096#64) ≠ 18446744073709551615#64 ∧
        ∀ r' : Reg → Word, r' .x9 = M.getMem (V.sp + 1120#64) → r' .x18 = M.getMem (V.sp + 1128#64) →
          r' .x20 = M.getMem (V.sp + 1096#64) →
          Out9 V (v.k9 o v.t6.streamOffset t.streamOffset t) pw bo r' (ms9a M V.sp)) := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hres := hS.result
  rw [hk] at hres
  obtain ⟨-, bs, hko, hal, htr, hheap⟩ := hres
  obtain ⟨bp, bsl, bo, hi1, hi2, hout, rfl⟩ := hko
  have e0 : V.sp + 1048#64 + BitVec.ofNat 64 GenF.Layouts.KeccakOpenings.inputs = V.sp + 1048#64 := by
    rw [BitVec.add_assoc]; rfl
  have e24 : V.sp + 1048#64 + BitVec.ofNat 64 (GenF.Layouts.KeccakOpenings.inputs + GenF.Layouts.Vec.byteSize) =
      V.sp + 1072#64 := by rw [BitVec.add_assoc]; rfl
  rw [e0] at hi1
  rw [e24] at hi2
  have esl : ∀ o, o < 0x620 → (V.sp + BitVec.ofNat 64 o).toNat = V.sp.toNat + o := fun o ho => hO.sl_toNat ho
  have hsp : V.sp.toNat + 1048 < 2 ^ 64 := by omega
  have hfr0 : FrameW (fun y => V.sp.toNat + 1008 ≤ y.toNat ∧ y.toNat < V.sp.toNat + 1048) M (ms9a M V.sp) :=
    fun y hy => ms9a_keep hsp hy
  have nW : ∀ o, o + 8 ≤ 0x620 → (o + 8 ≤ 1008 ∨ 1048 ≤ o) →
      ¬ (V.sp.toNat + 1008 ≤ (V.sp + BitVec.ofNat 64 o).toNat ∧
        (V.sp + BitVec.ofNat 64 o).toNat < V.sp.toNat + 1048) := fun o h1 h3 => by
    rw [esl o (by omega)]; omega
  have kw : ∀ o, o + 8 ≤ 0x620 → (o + 8 ≤ 1008 ∨ 1048 ≤ o) →
      (ms9a M V.sp).getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) := fun o h1 h3 =>
    hfr0 _ (nW o h1 h3)
  have nB : ∀ b ∈ k.toM ++ k.bC ++ k.bP ++ (bp ++ bsl ++ bo), ∀ y : Word, b.addr ≤ y.toNat →
      y.toNat < b.addr + b.size → ¬ (V.sp.toNat + 1008 ≤ y.toNat ∧ y.toNat < V.sp.toNat + 1048) :=
    fun b hb y h1 h3 => by
      have hi := (hheap.fresh b hb).2
      unfold InHeapB at hi
      omega
  have bk : ∀ bs' : List Hole, (∀ b ∈ bs', b ∈ k.toM ++ k.bC ++ k.bP ++ (bp ++ bsl ++ bo)) → ∀ b ∈ bs',
      ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.stop → (ms9a M V.sp).getMem y = M.getMem y :=
    fun bs' hs b hb y h1 h3 => hfr0 y (nB b (hs b hb) y h1 h3)
  obtain ⟨g1008, g1016, g1024, g1032, g1040⟩ := ms9a_get (M := M) hsp
  have nrm : ∀ a b : Nat, V.sp + BitVec.ofNat 64 a + BitVec.ofNat 64 b = V.sp + BitVec.ofNat 64 (a + b) :=
    fun a b => by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  -- the claims and their header
  have hm := hS.model
  obtain ⟨c, hc64, hc0, hl, hCB⟩ := Cut.ClaimBuf.of_vec8 hS.claims.1
  have h808 : M.getMem (V.sp + 808#64) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len9 v)) := by
    rw [← hO.sl_eq]; exact hS.claims.2
  have h824 : M.getMem (V.sp + 824#64) = BitVec.ofNat 64 (len9 v) := by
    have e16 : Cut.sl V.R0 0x328 + 16#64 = V.sp + 824#64 := by rw [hO.sl_eq, BitVec.add_assoc]; rfl
    rw [← e16, hl]; exact congrArg _ hm.cs9_length
  have hcl : ColumnClaimsAtH (ms9a M V.sp) (Cut.sl V.R0 0x328) (cs9 v) k.bC := by
    refine claims_keep8 hS.claims.1 ?_ ?_ ?_ fun y ⟨b, hb, hmb⟩ => bk k.bC (fun b hb => by simp [hb]) b hb y
      hmb.1 hmb.2
    · rw [hO.sl_eq]; exact kw 808 (by decide) (by decide)
    · rw [hO.sl_eq, BitVec.add_assoc]; exact kw 816 (by decide) (by decide)
    · rw [hO.sl_eq, BitVec.add_assoc]; exact kw 824 (by decide) (by decide)
  have hsl : (ms9a M V.sp).getMem (Cut.sl V.R0 0x328) = M.getMem (V.sp + 808#64) := by
    rw [hO.sl_eq]; exact kw 808 (by decide) (by decide)
  have hcap := cap9 hm hS.claims.1 (m := len9 v) (Nat.le_succ _)
  -- the heap
  have hperm : (k.toM ++ k.bC ++ k.bP ++ (bp ++ bsl ++ bo)).Perm (k.toM ++ k.bC ++ k.bP ++ bsl ++ bp ++ bo) := by
    have := (List.perm_append_comm (l₁ := bp) (l₂ := bsl)).append_right bo
    simpa only [List.append_assoc] using this.append_left (k.toM ++ k.bC ++ k.bP)
  have hH := heapAt_perm6 (heapAt_stk hheap hfr0 fun a ha => by omega) hperm
  refine ⟨bp, bsl, bo, fun r' h2 h13 h19 h22 h23 h24 h25 h26 h27 => ?_, hcl, hsl, h808, h824, hcap, hH, ?_, ?_⟩
  rotate_left
  -- `outputs = None`: the niche
  · intro ho
    rw [ho] at hout
    obtain ⟨hn, rfl⟩ := hout
    have e48 : V.sp + 1048#64 + BitVec.ofNat 64 GenF.Layouts.KeccakOpenings.outputs = V.sp + 1096#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [e48] at hn
    exact ⟨hn, rfl⟩
  -- `outputs = Some`: `Out9`
  · rintro ⟨pt, w⟩ ho
    rw [ho] at hout
    obtain ⟨hv, he⟩ := hout
    have e48 : V.sp + 1048#64 + BitVec.ofNat 64 GenF.Layouts.KeccakOpenings.outputs = V.sp + 1096#64 := by
      rw [BitVec.add_assoc]; rfl
    have e72 : V.sp + 1048#64 + BitVec.ofNat 64 (GenF.Layouts.KeccakOpenings.outputs + GenF.Layouts.Vec.byteSize) =
        V.sp + 1120#64 := by rw [BitVec.add_assoc]; rfl
    rw [e48] at hv
    rw [e72] at he
    obtain ⟨cap, ptr, hcw, -, -, -, -, hpl, -⟩ := PVecAtH.hdr_blocks hv
    simp only [GenF.Layouts.E.byteSize] at hpl
    rw [nrm] at hcw
    have hcw' : M.getMem (V.sp + 1096#64) = BitVec.ofNat 64 cap := hcw
    refine ⟨fun h => ?_, fun r' h9 h18 h20 => ⟨ho, ?_, ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · have := congrArg BitVec.toNat (hcw'.symm.trans h)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      have h2 : (18446744073709551615#64).toNat = 18446744073709551615 := rfl
      omega
    · refine EVecAtH.keep hv hfr0 ⟨?_, ?_, ?_⟩ fun x hx y h1 h3 => nB x (by simp [hx]) y h1 h3
      all_goals rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact nW _ (by decide) (by decide)
    · rw [h20, kw 1096 (by decide) (by decide)]
    · rw [g1008, kw 1104 (by decide) (by decide)]
    · rw [g1016, kw 1112 (by decide) (by decide)]
    · obtain ⟨w0, w1⟩ := he
      rw [nrm] at w0 w1
      exact Prod.ext (h9.trans w0) (h18.trans w1)
  -- `B9`
  have hown : ∀ b ∈ k.toM, b ∈ k.toM ++ k.bC ++ k.bP ++ (bp ++ bsl ++ bo) := fun b hb =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))
  have hlvp : ∀ b ∈ k.toM ++ V.live, b ∈ lv := fun b hb => by
    rcases List.mem_append.1 hb with hb | hb
    · exact heapAt_mem8 hheap (hown b hb)
    · exact heapAt_sub hheap b hb
  have hfw : FrameW (WS V lv (fun y => V.sp.toNat + 1008 ≤ y.toNat ∧ y.toNat < V.sp.toNat + 1048)) M
      (ms9a M V.sp) := fun y hy => hfr0 y fun h => hy (.inr (.inl h))
  have hst : V.env.Static (ms9a M V.sp) :=
    V.env.static_setMem_stack (V.env.static_setMem_stack (V.env.static_setMem_stack (V.env.static_setMem_stack
      (V.env.static_setMem_stack hS.fix.md.fr.static (hO.sw_sl (o := 1008) (by decide)).1)
      (hO.sw_sl (o := 1016) (by decide)).1) (hO.sw_sl (o := 1024) (by decide)).1)
      (hO.sw_sl (o := 1032) (by decide)).1) (hO.sw_sl (o := 1040) (by decide)).1
  have hcd : (ms9a M V.sp).code = M.code := by simp only [ms9a, MachineState.code_setMem]
  have hF := ((hO.fix9_keep hS.fix hheap hown hfw (fun a ha => by unfold O9; omega) hlvp h2 hst hcd).k9 o
    v.t6.streamOffset t.streamOffset t).bK9 bsl
  obtain ⟨hpe, hp340, hpc0⟩ := hS.point
  obtain ⟨ca, ptr, hca, hpt, hln, hle, -, hpl, hbuf⟩ := PVecAtH.hdr_blocks hi2
  simp only [GenF.Layouts.E.byteSize] at hpl hbuf
  rw [nrm] at hca hpt hln
  have hca' : M.getMem (V.sp + 1072#64) = BitVec.ofNat 64 ca := hca
  have hpt' : M.getMem (V.sp + 1080#64) = ptr := hpt
  have hln' : M.getMem (V.sp + 1088#64) = BitVec.ofNat 64 o.inputs.2.length := by
    rw [← List.length_map (f := Model.limbs)]; exact hln
  have hle' : o.inputs.2.length ≤ ca := by simpa using hle
  have hi2' : EVecAtH (ms9a M V.sp) (V.sp + 1072#64) (o.inputs.2.map Model.limbs) bsl := by
    refine EVecAtH.keep hi2 hfr0 ⟨?_, ?_, ?_⟩ fun x hx y h1 h3 => nB x (by simp [hx]) y h1 h3
    all_goals rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact nW _ (by decide) (by decide)
  have h584 : M.getMem (V.sp + 584#64) = BitVec.ofNat 64 t.streamOffset := by
    have := htr.at_.streamOffset
    rw [show Cut.tA V.R0 = V.sp + 248#64 from hO.sl_eq 248, BitVec.add_assoc] at this
    exact this
  refine ⟨hF, hm.runK9 hS.row.1 hS.row.2 hk, ⟨?_, ?_, ?_⟩, ?_, ⟨ca, ?_, hle', by omega, ?_, ?_,
    fun b hb => hal b (by simp [hb]), ?_⟩, ⟨h23.trans hS.regs.2.1, h24.trans h584⟩,
    ⟨h2, h25.trans hS.regs.2.2.1, ?_, ?_⟩, ?_⟩
  -- the public point
  · refine EVecAtH.keep hpe hfr0 ⟨?_, ?_, ?_⟩ fun x hx y h1 h3 => nB x (by simp [hx]) y h1 h3
    all_goals rw [hO.sl_eq, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; exact nW _ (by decide) (by decide)
  · rw [hO.sl_eq, kw 832 (by decide) (by decide), ← hO.sl_eq]; exact hp340
  · rw [hO.sl_eq, hO.sl_eq, kw 192 (by decide) (by decide), kw 840 (by decide) (by decide), ← hO.sl_eq,
      ← hO.sl_eq]; exact hpc0
  -- `inputs.1` copied to `sp + 0x400`
  · refine EVecAtH.move hi1 (fun o ho => ?_) (bk bp fun b hb => by simp [hb])
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> rw [nrm, nrm]
    · exact g1024
    · exact g1032
    · exact g1040
  -- the slices `inputs.2`
  · exact h19.trans hca'
  · rw [h22]
    have := elist9 hi2'
    rwa [show V.sp + 1072#64 + 8#64 = V.sp + 1080#64 by rw [BitVec.add_assoc]; rfl,
      kw 1080 (by decide) (by decide)] at this
  · rw [h22, hpt']; exact hbuf
  · exact h13.trans hln'
  · rw [h26, hO.sl_eq, kw 80 (by decide) (by decide), ← hO.sl_eq]; exact hS.regs.2.2.2.2.1
  · rw [h27, hO.sl_eq, kw 72 (by decide) (by decide), ← hO.sl_eq]; exact hS.regs.2.2.2.2.2.1
  -- the transcript
  · exact hO.tr_ws (fun a ha => by omega)
      (fun a ha => .inr (by simp only [GenF.Layouts.Transcript.byteSize]; omega)) htr hfw (heapAt_sub hheap)

/-- **Label 886 from the stores**: room in the claims; the push charges nothing (`charge9_room`). -/
theorem s886_9a {v : Cut.V} {k : Cut.Bk} {o : Model.KeccakOpenings} {kS kE : Nat} {t : Model.TState}
    {bp bsl bo lv : List Hole} {pw : List E × E} {r' : Reg → Word} {M' : MachineState}
    (hm : Cut.RunP V.bc V.pi V.pf v) (hB : B9 V (v.k9 o kS kE t) { k with bK := bsl } bp r' M')
    (hout : Out9 V (v.k9 o kS kE t) pw bo r' M') (hcl : ColumnClaimsAtH M' (Cut.sl V.R0 0x328) (cs9 v) k.bC)
    (hw : M'.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len9 v)))
    (hroom : len9 v < capTo (Cut.capT v.bus v.evs) (len9 v)) (h8 : r' .x8 = BitVec.ofNat 64 (len9 v))
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M' (k.toM ++ k.bC ++ k.bP ++ bsl ++ bp ++ bo) 9
      (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2)) :
    S886 V (v.k9 o kS kE t) { k with bK := bsl } bp pw bo k.bC lv r' M' := by
  obtain ⟨e1, -⟩ := capTo_room 48 hroom
  refine ⟨hB, hout, ?_, h8, ?_⟩
  · show ColumnClaimsAtH M' (Cut.sl V.R0 0x328) (cs9 v) k.bC ∧
      M'.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len9 v + 1)) ∧
      len9 v < capTo (Cut.capT v.bus v.evs) (len9 v + 1)
    rw [e1]
    exact ⟨hcl, hw, hroom⟩
  · show Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M' (k.toM ++ k.bC ++ k.bP ++ bsl ++ bp ++ bo) 9
      (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 3)
    -- Budget note: the push with room allocates nothing, so its charge is the one past two pushes
    -- (`charge9_room`).
    rw [charge9_room hm hroom]
    exact hH

/-- **Label 1265 from the stores**: the claims full. -/
theorem s1265_9a {v : Cut.V} {k : Cut.Bk} {o : Model.KeccakOpenings} {kS kE : Nat} {t : Model.TState}
    {bp bsl bo lv : List Hole} {pw : List E × E} {r' : Reg → Word} {M' : MachineState}
    (hB : B9 V (v.k9 o kS kE t) { k with bK := bsl } bp r' M')
    (hout : Out9 V (v.k9 o kS kE t) pw bo r' M') (hcl : ColumnClaimsAtH M' (Cut.sl V.R0 0x328) (cs9 v) k.bC)
    (hw : M'.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len9 v)))
    (hfull : capTo (Cut.capT v.bus v.evs) (len9 v) = len9 v) (h8 : r' .x8 = BitVec.ofNat 64 (len9 v))
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M' (k.toM ++ k.bC ++ k.bP ++ bsl ++ bp ++ bo) 9
      (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2)) :
    S1265 V (v.k9 o kS kE t) { k with bK := bsl } bp pw bo k.bC lv r' M' :=
  ⟨hB, hout, ⟨hcl, by rw [hw, hfull]; rfl, hfull⟩, h8, hH⟩

/-- **Label 902 from the stores** where `outputs = None`: the claims past step 6 are those before it. -/
theorem s902_9a {v : Cut.V} {k : Cut.Bk} {o : Model.KeccakOpenings} {kS kE : Nat} {t : Model.TState}
    {bp bsl lv : List Hole} {r' : Reg → Word} {M' : MachineState}
    (hB : B9 V (v.k9 o kS kE t) { k with bK := bsl } bp r' M') (ho : o.outputs = none)
    (hcl : ColumnClaimsAtH M' (Cut.sl V.R0 0x328) (cs9 v) k.bC)
    (hw : M'.getMem (Cut.sl V.R0 0x328) = BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (len9 v)))
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M' (k.toM ++ k.bC ++ k.bP ++ bsl ++ bp ++ []) 9
      (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2)) :
    S902 V (v.k9 o kS kE t) { k with bK := bsl } bp lv r' M' := by
  have e : cs9 v ++ Cut.kClaims o = cs9 v := by simp [Cut.kClaims, ho]
  have e0 : (Cut.kClaims o).length = 0 := by simp [Cut.kClaims, ho]
  refine ⟨hB, ⟨?_, ?_⟩, ?_⟩
  · show ColumnClaimsAtH M' (Cut.sl V.R0 0x328) (cs9 v ++ Cut.kClaims o) k.bC
    rw [e]; exact hcl
  · show M'.getMem (Cut.sl V.R0 0x328) =
      BitVec.ofNat 64 (capTo (Cut.capT v.bus v.evs) (Cut.lenT v.bus v.evs + 2 + (Cut.kClaims o).length))
    rw [e0]; exact hw
  · show Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M' (k.toM ++ k.bC ++ k.bP ++ bsl ++ bp) 9
      (Cut.ocPub v.bus v.evs v.m0p.variableCount 2 (2 + (Cut.kClaims o).length))
    rw [e0]; rw [List.append_nil] at hH; exact hH

set_option rv_sym.heap true in
/-- **Labels 863 to 885**: from `S863` on `verify_keccak`'s `some (o, t)`, through the stores, to label 902 where
`outputs = None`, else to label 1265 with the claims full or to label 886 with room. -/
theorem seg9OkA (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {pv : List E × List E} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hS : S863 V v k pv lv r M) {o : Model.KeccakOpenings} {t : Model.TState}
    (hk : (Model.verifyKeccakRust v.l.keccak pv.1 (Cut.out9 pv.2)).run v.t6 = some (o, t))
    (k886 : ∀ k' bp pw bo bQ lv' r' M',
      S886 V (v.k9 o v.t6.streamOffset t.streamOffset t) k' bp pw bo bQ lv' r' M' → At V 1772 r' M')
    (k1265 : ∀ k' bp pw bo bQ lv' r' M',
      S1265 V (v.k9 o v.t6.streamOffset t.streamOffset t) k' bp pw bo bQ lv' r' M' → At V 2530 r' M')
    (k902 : ∀ k' bp lv' r' M', S902 V (v.k9 o v.t6.streamOffset t.streamOffset t) k' bp lv' r' M' →
      At V 1804 r' M') : At V 1726 r M := by
  have hres := hS.result
  rw [hk] at hres
  obtain ⟨h1048, -⟩ := hres
  simp only [GenF.Layouts.ResultKeccakOpenings.Err.tag] at h1048
  obtain ⟨bp, bsl, bo, hB, hcl, hsl, h808, h824, hcap, hH, hnone, hsome⟩ := hS.ok9a hO hk
  have hp := hO.fx.ctx.hp
  have hfrn := hO.frn
  have hfr := hS.fix.md.fr
  have h2 : r .x2 = V.sp := hS.regs.1
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  -- the facts only the closers read wait here, out of the executor's context
  have stash : True → _ := fun _ => And.intro k886 (And.intro k1265 (And.intro k902 (And.intro hB (And.intro hcl
    (And.intro hsl (And.intro h808 (And.intro h824 (And.intro hcap (And.intro hH (And.intro hnone hsome))))))))))
  clear k886 k1265 k902 hB hcl hsl h808 h824 hcap hH hnone hsome
  unfold At Layout.Frame.At
  have hR := h2
  rv_introT hR
  rv_symTH hp stop [1772, 2530, 1804, 2006]
  all_goals obtain ⟨k886, k1265, k902, hB, hcl, hsl, h808, h824, hcap, hH, hnone, hsome⟩ := stash trivial
  -- the `Err` niche is not taken: `verify_keccak` returned `Ok`
  · exact absurd hc h1048
  -- 882 taken: `outputs = None`
  · rcases ho : o.outputs with _ | pw
    · obtain ⟨-, rfl⟩ := hnone ho
      exact k902 _ _ _ _ (ms9a M V.sp) (s902_9a (hB _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x13 ..)
        (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)) ho hcl (hsl.trans h808) hH)
    · exact absurd hc (hsome pw ho).1
  -- 885 taken: the claims full
  · rcases ho : o.outputs with _ | pw
    · exact absurd (hnone ho).1 hc_2
    · have hle := le_capTo (Cut.capT v.bus v.evs) (len9 v)
      have e := congrArg BitVec.toNat (h824.symm.trans (hc.trans h808))
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
      exact k1265 _ _ _ _ _ _ _ (ms9a M V.sp) (s1265_9a (hB _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x13 ..)
        (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))
        ((hsome pw ho).2 _ (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..)) hcl
        (hsl.trans h808) e.symm ((Tactic.rf_get_x8 ..).trans h824) hH)
  -- room: on to the push at 886
  · rcases ho : o.outputs with _ | pw
    · exact absurd (hnone ho).1 hc_2
    · have hroom : len9 v < capTo (Cut.capT v.bus v.evs) (len9 v) :=
        lt_of_le_of_ne (le_capTo _ _) fun he => hc (h824.trans ((congrArg _ he).trans h808.symm))
      exact k886 _ _ _ _ _ _ _ (ms9a M V.sp) (s886_9a hS.model (hB _ (Tactic.rf_get_x2 ..)
        (Tactic.rf_get_x13 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))
        ((hsome pw ho).2 _ (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..)) hcl
        (hsl.trans h808) hroom ((Tactic.rf_get_x8 ..).trans h824) hH)

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.ms9a_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ms9a_keep

/-- info: 'Rv64mc.ProofF.Walk.ms9a_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ms9a_get

/-- info: 'Rv64mc.ProofF.Walk.Fix8.bK9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fix8.bK9

/-- info: 'Rv64mc.ProofF.Walk.S863.ok9a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S863.ok9a

/-- info: 'Rv64mc.ProofF.Walk.s886_9a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s886_9a

/-- info: 'Rv64mc.ProofF.Walk.s1265_9a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s1265_9a

/-- info: 'Rv64mc.ProofF.Walk.s902_9a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s902_9a

/-- info: 'Rv64mc.ProofF.Walk.seg9OkA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg9OkA

end Rv64mc.ProofF.Walk
