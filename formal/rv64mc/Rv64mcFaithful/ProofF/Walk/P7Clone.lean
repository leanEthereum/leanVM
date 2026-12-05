/-
  Rv64mcFaithful.ProofF.Walk.P7Clone

  **The values' loop's clone** (labels 674 to 699): from `S674` at value `j`, table `t`'s point cloned into a
  fresh heap block by `allocate_first_fit` and `memcpy` (an empty point keeps its null pointer); to the value's
  store at `C7` (`seg674`). The allocation's `Err` halts only without `Room`, bounded by `Cut.budget_own`.

  ## Main results

  * `S674.row7`: table `t`'s row as the clone reads it
  * `C7.of7`: `C7` from `S674` and the clone's effects
  * `S674.fin7`: `C7` after a nonempty point's clone
  * `seg674`
  * `heapWin7`, `bk7`, `Ok.notStep7`, `elist_copy7`, `readOk7`, `dstOk7`, `S674.m232_7`
-/

import Rv64mcFaithful.ProofF.Walk.P7Store
import Rv64mcFaithful.ProofF.Transcript.Merkle.Phase

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (BK)
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr allocFacts)

variable {V : Ent} {L : Link} {need : Nat}

/-- A doubleword inside a heap block: in a window and aligned. -/
theorem heapWin7 {env : EnvH} {top : Word} {M : MachineState} {b : Hole} {a : Word} (hW : WindowsH env top M)
    (hb : InHeapB env b) (hlo : b.addr ≤ a.toNat) (hhi : a.toNat + 8 ≤ b.addr + b.size) (ha : a.toNat % 8 = 0) :
    inWindow a 8 = true ∧ a.toNat % 8 = 0 := by
  unfold InHeapB at hb
  exact ⟨hW.heap (by omega) (by omega), ha⟩

/-- **Table `t`'s row as the clone reads it** (labels 674 to 678, `s5` its address): the row's words and value
`j`'s limbs (at `s1 - 8` and `s1`) in a window and aligned, the limbs, the point's length word, its limbs at its
pointer, and a nonempty point inside a block of `k.bE`. -/
theorem S674.row7 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t j : Nat} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S674 V v k t j lv r M) :
    (∀ o, o < 48 → o % 8 = 0 →
      inWindow (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o) 8 = true ∧
      (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o).toNat % 8 = 0) ∧
    (inWindow (M.getMem (r .x21 + 32#64) + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64) 8 = true ∧
      (M.getMem (r .x21 + 32#64) + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64).toNat % 8 = 0) ∧
    (inWindow (M.getMem (r .x21 + 32#64) + BitVec.ofNat 64 (16 * j + 8)) 8 = true ∧
      (M.getMem (r .x21 + 32#64) + BitVec.ofNat 64 (16 * j + 8)).toNat % 8 = 0) ∧
    (M.getMem (M.getMem (r .x21 + 32#64) + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64),
      M.getMem (M.getMem (r .x21 + 32#64) + BitVec.ofNat 64 (16 * j + 8))) =
        Model.limbs ((v.evs.getD t ([], [])).2.getD j 0) ∧
    M.getMem (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + 16#64) =
      BitVec.ofNat 64 (v.evs.getD t ([], [])).1.length ∧
    EListAtH M (M.getMem (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + 8#64))
      ((v.evs.getD t ([], [])).1.map Model.limbs) ∧
    ((v.evs.getD t ([], [])).1 ≠ [] → ∃ b ∈ k.bE,
      b.addr = (M.getMem (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + 8#64)).toNat ∧
      (M.getMem (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + 8#64)).toNat +
        16 * (v.evs.getD t ([], [])).1.length ≤ b.addr + b.size) := by
  obtain ⟨ht, -, h21, hj⟩ := hS.idx
  have hev6 := hS.fix.model.evsLen
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hS.fix.md.fr.code
  have hinE : ∀ b ∈ k.bE, InHeapB V.env b := fun b hb =>
    (hS.heap.fresh b (List.mem_append_left _ (List.mem_append_right _ hb))).2
  have hrows := hS.fix.md.evs.1
  have e318 : Cut.sl V.R0 0x310 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = Cut.sl V.R0 792 := by
    rw [Cut.sl, Cut.sl, BitVec.add_assoc]; rfl
  obtain ⟨bR, hbR, eb, heb, hrow, hbRa, hbRs, hlt⟩ := Rv64mc.ProofF.Transcript.Merkle.VecAtH.elemBlk hrows
    (k := t) (by omega) (by decide)
  rw [e318] at hrow hbRa hbRs hlt
  simp only [GenF.Layouts.VecEVecE.byteSize] at hrow hbRs hlt
  rw [hev6] at hlt
  rw [← List.getD_eq_getElem _ ([], []) (by omega)] at hrow
  rw [h21]
  unfold nv at hj
  have hiR := hinE bR hbR
  unfold InHeapB at hiR
  generalize M.getMem (Cut.sl V.R0 792) = P0 at *
  generalize v.evs.getD t ([], []) = row at *
  obtain ⟨pt, vs⟩ := row
  simp only at hj ⊢
  have eX : ∀ o, o < 48 → (P0 + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o).toNat = P0.toNat + 48 * t + o :=
    fun o ho => by rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  refine ⟨fun o ho h8 => heapWin7 hWs (hinE bR hbR) (by rw [eX o ho]; omega) (by rw [eX o ho]; omega)
    (by rw [eX o ho]; omega), ?_⟩
  obtain ⟨b1, b2, hpt, hvs, rfl⟩ := hrow
  simp only [GenF.Layouts.VecEVecE.f0, GenF.Layouts.VecEVecE.f1] at hpt hvs
  rw [show P0 + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 0 = P0 + BitVec.ofNat 64 (48 * t) by simp] at hpt
  obtain ⟨c1, p1, f1, es1, -, hp1, hl1, hle1, -, hpl1, hbf1, hel1, hE1, rfl⟩ := hpt
  obtain ⟨c2, p2, f2, es2, -, hp2, -, hle2, -, hpl2, hbf2, hel2, hE2, rfl⟩ := hvs
  simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, GenF.Layouts.E.byteSize, List.length_map, BitVec.add_assoc,
    BitVec.ofNat_add_ofNat] at hp1 hl1 hp2 hle1 hle2 hpl1 hpl2 hbf1 hbf2
  rw [show 48 * t + 24 + 8 = 48 * t + 32 by omega] at hp2
  have ea : ∀ o : Nat, P0 + BitVec.ofNat 64 (48 * t) + BitVec.ofNat 64 o = P0 + BitVec.ofNat 64 (48 * t + o) :=
    fun o => by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, ea, hp2, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
    ea, hl1, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, ea, hp1]
  -- value `j`'s words
  rcases hbf2 with ⟨h0, -⟩ | ⟨-, b', rfl, hba', hbs'⟩
  · omega
  have hb' : b' ∈ k.bE := heb _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _)))
  have hal2 := le_alignSize (16 * c2)
  have ev : (p2 + BitVec.ofNat 64 (16 * j + 8)).toNat = p2.toNat + 16 * j + 8 := toNat_add_ofNat (by omega)
  have ev0 : (p2 + BitVec.ofNat 64 (16 * j)).toNat = p2.toNat + 16 * j := toNat_add_ofNat (by omega)
  have hiV := hinE b' hb'
  unfold InHeapB at hiV
  obtain ⟨hc0, hc1⟩ := (hE2 j (by simpa using hj) (by rw [hel2]; simpa using hj)).1
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero] at hc0 hc1
  have e8' : p2 + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8 = p2 + BitVec.ofNat 64 (16 * j + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [e8' ] at hc1
  have e8 : p2 + BitVec.ofNat 64 (16 * j + 8) + 18446744073709551608#64 = p2 + BitVec.ofNat 64 (16 * j) := by
    rw [← e8', BitVec.add_assoc, BitVec.add_assoc, show BitVec.ofNat 64 8 + 18446744073709551608#64 = 0#64 by decide,
      BitVec.add_zero]
  have w1 := heapWin7 hWs (hinE b' hb') (a := p2 + BitVec.ofNat 64 (16 * j)) (by rw [ev0]; omega)
    (by rw [ev0]; omega) (by rw [ev0]; omega)
  have w2 := heapWin7 hWs (hinE b' hb') (a := p2 + BitVec.ofNat 64 (16 * j + 8)) (by rw [ev]; omega)
    (by rw [ev]; omega) (by rw [ev]; omega)
  rw [e8]
  refine ⟨w1, w2, ?_, rfl, ?_, ?_⟩
  · rw [hc0, hc1, List.getElem_map, List.getD_eq_getElem _ _ hj]
  · refine ⟨by simp only [GenF.Layouts.E.byteSize, List.length_map]; omega, fun i hi => ?_⟩
    exact (hE1 i hi (by rw [hel1]; exact hi)).1
  · intro hne
    have hl0 : 0 < pt.length := List.length_pos_iff.2 hne
    rcases hbf1 with ⟨h0, -⟩ | ⟨-, b1, rfl, hba1, hbs1⟩
    · omega
    have hal1 := le_alignSize (16 * c1)
    exact ⟨b1, heb _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _))), hba1,
      by omega⟩

/-- **Blocks held at a cut kept** by a run within `WS` over `O7` that protects them. -/
theorem bk7 (hO : Ok V L need) {M M' : MachineState} {lv lvp own bs : List Hole} {j oc : Nat}
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hf : FrameW (WS V lvp (O7 V.sp)) M M')
    (hown : ∀ b ∈ bs, b ∈ own) (hlvp : ∀ b ∈ bs, b ∈ lvp) : BK M M' bs := fun y ⟨b, hb, hm⟩ => by
  have hly := V.env.layout
  have hfrn := hO.frn
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hi := (hH.fresh b (hown b hb)).2
  unfold InHeapB at hi
  simp only [Hole.Mem, Hole.stop] at hm
  refine hf y ?_
  rintro (h | h | h | ⟨-, -, h⟩)
  · omega
  · unfold O7 at h; omega
  · omega
  · exact h ⟨b, hlvp b hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **`C7` from `S674`**: a run within `WS` over `O7` protecting the blocks held, keeping the frame below `0x358`,
the registers `C7` reads stepped as the code steps them, value `j`'s limbs, the clone, the heap. -/
theorem C7.of7 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t j : Nat} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S674 V v k t j lv r M) {bN lv' : List Hole} {r' : Reg → Word} {M' : MachineState}
    (hf : FrameW (WS V (k.toM ++ k.bC ++ V.live) (O7 V.sp)) M M') (hst : V.env.Static M')
    (hcd : M'.code = M.code)
    (hsl : ∀ o, o < 0x358 → M'.getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o))
    (h2 : r' .x2 = V.sp) (h21 : r' .x21 = r .x21) (h24 : r' .x24 = r .x24) (h19 : r' .x19 = r .x19)
    (h18 : r' .x18 = r .x18) (h25 : r' .x25 = r .x25) (h9 : r' .x9 = r .x9)
    (hlimb : (r' .x20, r' .x23) = Model.limbs ((v.evs.getD t ([], [])).2.getD j 0))
    (hcl : r' .x27 = BitVec.ofNat 64 (v.evs.getD t ([], [])).1.length ∧
      EListAtH M' (r' .x22) ((v.evs.getD t ([], [])).1.map Model.limbs) ∧
      BufH (r' .x22) (16 * (v.evs.getD t ([], [])).1.length) bN ∧
      ((v.evs.getD t ([], [])).1 = [] → r' .x22 = 8#64))
    (hH : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv' M' (k.toM ++ k.bC ++ bN) 8
      (Cut.ocTables v.bus v.evs t (j + 1))) :
    V.on Cut.C7 lv' r' M' v k t j bN := by
  obtain ⟨ht, hc0, h21', hj⟩ := hS.idx
  obtain ⟨hcb, hcap⟩ := hS.claims
  obtain ⟨g24, g19, g18, g25, g9⟩ := hS.rg
  have hlvp : ∀ b ∈ k.toM ++ V.live, b ∈ k.toM ++ k.bC ++ V.live := fun b hb => by
    rcases List.mem_append.1 hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_left _ hb)
    · exact List.mem_append_right _ hb
  have hF := hO.fix7_keep hS.fix hS.heap (fun b hb => List.mem_append_left _ hb) hf hlvp h2 hst hcd
  have hBC : BK M M' k.bC := bk7 hO hS.heap hf (fun b hb => List.mem_append_right _ hb)
    (fun b hb => List.mem_append_left _ (List.mem_append_right _ hb))
  have hBE : BK M M' k.bE := bk7 hO hS.heap hf (fun b hb => List.mem_append_left _ (List.mem_append_right _ hb))
    (fun b hb => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)))
  have hk : ∀ o, o < 0x358 → M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o ho => by
    rw [hO.sl_eq]; exact hsl o ho
  have h32 : M'.getMem (r .x21 + 32#64) = M.getMem (r .x21 + 32#64) := by
    obtain ⟨b, hb, hm⟩ := rowIn7 (o := 32) hS.fix.md.evs.1 (t := t) (by rw [hS.fix.model.evsLen]; exact ht)
      (by omega)
    rw [show Cut.sl V.R0 0x310 + 8#64 = Cut.sl V.R0 0x318 by simp [Cut.sl, BitVec.add_assoc]] at hm
    rw [h21']
    exact hBE _ ⟨b, hb, hm⟩
  refine ⟨hF.md, hF.root, hF.model, ⟨ht, by rw [hk _ (by decide)]; exact hc0,
      by rw [h21, hk _ (by decide)]; exact h21', hj⟩, hF.bases, hF.ood,
    ⟨by rw [hk _ (by decide)]; exact hcb.keep7 hBC, by rw [hk _ (by decide)]; exact hcap⟩,
    ⟨by rw [h24]; exact g24, by rw [h19, hk _ (by decide)]; exact g19, by rw [h18]; exact g18,
      by rw [h25]; exact g25, by rw [h9, h21, h32]; exact g9, hlimb⟩, hcl, hF.transcript, hH⟩

/-- **The words `allocate_first_fit` keeps** in the frame: every slot but its result's three words. -/
theorem Ok.notStep7 (hO : Ok V L need) {lv : List Hole} {a : Word} (h1 : V.sp.toNat ≤ a.toNat)
    (h2 : a.toNat < V.sp.toNat + 856 ∨ V.sp.toNat + 880 ≤ a.toNat) :
    ¬(StepW V.env lv V.sp a ∨ a = V.sp + 856#64 ∨ a = V.sp + 856#64 + 8 ∨ a = V.sp + 856#64 + 16) := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have e0 : (V.sp + 856#64).toNat = V.sp.toNat + 856 := hO.sl_toNat (by decide)
  have e8 : (V.sp + 856#64 + 8).toNat = V.sp.toNat + 864 := by bv_omega
  have e16 : (V.sp + 856#64 + 16).toNat = V.sp.toNat + 872 := by bv_omega
  rintro (h | h | h | h)
  · rcases h with h | h | h | ⟨h3, h4, -⟩
    · omega
    · exact h
    · omega
    · omega
  all_goals have := congrArg BitVec.toNat h; omega

/-- **The clone's copy** read back: the point's limbs at the new buffer, from the bytes `memcpy` copied out of the
row's point, which the memory before the allocation held. -/
theorem elist_copy7 {M mU m3 : MachineState} {Q src : Word} {es : List (Word × Word)} (h : EListAtH M src es)
    (hQ : Q.toNat % 8 = 0) (hs : src.toNat % 8 = 0) (hQn : Q.toNat + 16 * es.length < 2 ^ 64)
    (hU : ∀ i, i < 2 * es.length → mU.getMem (src + BitVec.ofNat 64 (8 * i)) = M.getMem (src + BitVec.ofNat 64 (8 * i)))
    (hc : ∀ i, i < 16 * es.length → m3.getByte (Q + BitVec.ofNat 64 i) = mU.getByte (src + BitVec.ofNat 64 i)) :
    EListAtH m3 Q es := by
  have hsn := h.1
  simp only [GenF.Layouts.E.byteSize] at hsn
  refine ⟨by simp only [GenF.Layouts.E.byteSize]; omega, fun i hi => ?_⟩
  have w : ∀ o, o < 2 → m3.getMem (Q + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * i) + BitVec.ofNat 64 (8 * o)) =
      M.getMem (src + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * i) + BitVec.ofNat 64 (8 * o)) := fun o ho => by
    simp only [GenF.Layouts.E.byteSize, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rw [show 16 * i + 8 * o = 8 * (2 * i + o) by omega]
    rw [getMem_copy hQ hs (by omega) (by omega) (show 8 * (2 * i + o) + 8 ≤ 16 * es.length by omega) hc]
    exact hU _ (by omega)
  obtain ⟨h0, h1⟩ := h.2 i hi
  refine ⟨?_, ?_⟩
  · have := w 0 (by decide); simp only [Nat.mul_zero] at this
    simp only [GenF.Layouts.E.c0] at h0 ⊢; rw [this]; exact h0
  · have := w 1 (by decide); simp only [Nat.mul_one] at this
    simp only [GenF.Layouts.E.c1] at h1 ⊢; rw [this]; exact h1

/-- **`C7` after the clone** (labels 686 to 699): the allocation's `Ok` (`AffNew` at `16 n` bytes), the caller's
`used` store, the copy; the new buffer owned by the clone, charged as `ocTables` at `j + 1`. -/
theorem S674.fin7 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t j : Nat} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S674 V v k t j lv r M) {n : Nat} (hn : (v.evs.getD t ([], [])).1.length = n)
    (hn0 : 0 < n) {src : Word} (hsrc : EListAtH M src ((v.evs.getD t ([], [])).1.map Model.limbs)) {bS : Hole}
    (hbS : bS ∈ k.bE) (hbSa : bS.addr = src.toNat) (hbSs : src.toNat + 16 * n ≤ bS.addr + bS.size)
    {g : LHeap} {τc : Nat}
    (hbud : τc + walkOwnP V.bc V.pi V.pf ≤ V.τ + Cut.spentTo V.bc V.pi V.pf 8 + oc7 v t j)
    {m1 : MachineState}
    (hf1 : ∀ a, ¬(StepW V.env lv V.sp a ∨ a = V.sp + 856#64 ∨ a = V.sp + 856#64 + 8 ∨ a = V.sp + 856#64 + 16) →
      m1.getMem a = M.getMem a)
    (hcd1 : m1.code = M.code) {q : Nat} {g' : LHeap}
    (hN : AffNew V.env g lv τc (16 * n) 8 q g' (V.sp + 856#64).toNat 2684362760#64 m1) {m3 : MachineState}
    (hf3 : ∀ a, ¬StackW V.env V.sp (fun a => (m1.getMem (V.sp + 856#64)).toNat / 8 * 8 ≤ a.toNat ∧
        a.toNat < (m1.getMem (V.sp + 856#64)).toNat + 16 * n) a →
      m3.getMem a = (m1.setMem (m1.getMem (V.sp + 232#64))
        (m1.getMem (m1.getMem (V.sp + 232#64)) + m1.getMem (V.sp + 872#64))).getMem a)
    (hst3 : V.env.Static m3)
    (hcd3 : m3.code = (m1.setMem (m1.getMem (V.sp + 232#64))
        (m1.getMem (m1.getMem (V.sp + 232#64)) + m1.getMem (V.sp + 872#64))).code)
    (hcp : ∀ i, i < 16 * n → m3.getByte (m1.getMem (V.sp + 856#64) + BitVec.ofNat 64 i) =
      (m1.setMem (m1.getMem (V.sp + 232#64))
        (m1.getMem (m1.getMem (V.sp + 232#64)) + m1.getMem (V.sp + 872#64))).getByte (src + BitVec.ofNat 64 i))
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (h21 : r' .x21 = r .x21) (h24 : r' .x24 = r .x24)
    (h19 : r' .x19 = r .x19) (h18 : r' .x18 = r .x18) (h25 : r' .x25 = r .x25) (h9 : r' .x9 = r .x9)
    (hlimb : (r' .x20, r' .x23) = Model.limbs ((v.evs.getD t ([], [])).2.getD j 0))
    (h27 : r' .x27 = BitVec.ofNat 64 n) (h22 : r' .x22 = m1.getMem (V.sp + 856#64)) :
    V.on Cut.C7 (⟨q, alignSize (16 * n)⟩ :: lv) r' m3 v k t j [⟨q, alignSize (16 * n)⟩] := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hsl0 := V.env.stat_le_stack
  have hae := hO.fx.ctx.hae
  have hA0 : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have e856 : (V.sp + 856#64).toNat = V.sp.toNat + 856 := hO.sl_toNat (by decide)
  have e872 : (V.sp + 872#64).toNat = V.sp.toNat + 856 + 16 := hO.sl_toNat (by decide)
  have hstep : ∀ o, o < 0x620 → (o < 856 ∨ 880 ≤ o) →
      m1.getMem (V.sp + BitVec.ofNat 64 o) = M.getMem (V.sp + BitVec.ofNat 64 o) := fun o ho h =>
    hf1 _ (hO.notStep7 (by rw [hO.sl_toNat ho]; omega) (by rw [hO.sl_toNat ho]; omega))
  have hm232 : m1.getMem (V.sp + 232#64) = 2684362760#64 := by
    rw [hstep 232 (by decide) (by decide), ← hO.sl_eq, hS.fix.md.alloc.1]
    unfold Cut.allocW; rw [hae]; rfl
  rw [hm232] at hf3 hcd3 hcp
  have hN' := hN.done (V.sp + 872#64) (by rw [e872, e856])
  have hQ : (m1.getMem (V.sp + 856#64)).toNat = q := hN.ptr _ rfl
  have hlo := hN'.lo
  have hhi := hN'.hi
  have hq8 := hN'.al8
  have hfr := hN'.fresh
  have hmem := hN'.mem
  have hal := le_alignSize (16 * n)
  rw [hQ] at hf3
  have hlvO : ∀ b ∈ k.toM ++ k.bC, b ∈ lv := fun b hb => heapAt_mem7 hS.heap hb
  have hlvL : ∀ b ∈ V.live, b ∈ lv := fun b hb => hS.heap.perm.symm.subset (List.mem_append_right _ hb)
  have hapart : ∀ b ∈ lv, ∀ x, (⟨q, alignSize (16 * n)⟩ : Hole).Mem x → b.Mem x → False := fun b hb x h1 h3 =>
    hfr (hmem.1.2.2.1.eq_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
      (List.mem_append_right _ (List.mem_cons_of_mem _ hb)) h1 h3 ▸ hb)
  have hk3 : ∀ a : Word, ¬(V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat) →
      ¬(q ≤ a.toNat ∧ a.toNat < q + 16 * n) → a ≠ 2684362760#64 → m3.getMem a = m1.getMem a :=
    fun a h1 h3 h4 => by
      rw [hf3 a (by rintro (h | h); exacts [h1 h, h3 ⟨by omega, h.2⟩])]
      exact MachineState.getMem_setMem_ne h4
  have hss : 0 < V.env.alloc.statSize := by rw [hae]; decide
  have hnA : ∀ a : Word, ¬(V.env.alloc.heap ≤ a.toNat ∧ a.toNat < V.env.alloc.heap + V.env.alloc.statSize) →
      a ≠ 2684362760#64 := fun a h he => h (by subst he; omega)
  -- the frame since `S674`
  have hf : FrameW (WS V (k.toM ++ k.bC ++ V.live) (O7 V.sp)) M m3 := fun a ha => by
    have hlvp : ∀ b ∈ k.toM ++ k.bC ++ V.live, b ∈ lv := fun b hb => by
      rcases List.mem_append.1 hb with hb | hb
      exacts [hlvO b hb, hlvL b hb]
    by_cases hh : V.env.alloc.bottom ≤ a.toNat ∧ a.toNat < V.env.alloc.top
    · have hin : ∃ b ∈ k.toM ++ k.bC ++ V.live, b.Mem a.toNat := by
        by_contra hc
        exact ha (.inr (.inr (.inr ⟨hh.1, hh.2, fun ⟨b, hb, _, hm⟩ => hc ⟨b, hb, hm⟩⟩)))
      obtain ⟨b, hb, hm⟩ := hin
      rw [hk3 a (by omega) (fun hq => hapart b (hlvp b hb) a.toNat
        (by simp only [Hole.Mem, Hole.stop]; omega) hm) (hnA a (by omega))]
      refine hf1 a ?_
      rintro (h | h | h | h)
      · rcases h with h | h | h | ⟨-, -, h⟩
        · omega
        · exact h
        · omega
        · exact h ⟨b, hlvp b hb, List.not_mem_nil, hm⟩
      all_goals subst h; bv_omega
    · rw [hk3 a (fun h => ha (.inl h)) (by omega) (hnA a fun h => ha (.inr (.inr (.inl h))))]
      refine hf1 a ?_
      rintro (h | h | h | h)
      · rcases h with h | h | h | ⟨h3, h4, -⟩
        · exact ha (.inl h)
        · exact h
        · exact ha (.inr (.inr (.inl h)))
        · exact hh ⟨h3, h4⟩
      all_goals exact ha (.inr (.inl (by subst h; unfold O7; bv_omega)))
  have hown : ∀ c ∈ k.toM ++ k.bC, c ∈ lv := hlvO
  obtain ⟨hp, hfrs, hnd, -, -⟩ := hS.heap
  have hcharge : Cut.ocTables v.bus v.evs t (j + 1) = oc7 v t j + alignSize (16 * n) := by
    rw [ocTables_oc7]; simp only [GenF.Layouts.E.byteSize, hn, allocP, show 16 * n ≠ 0 by omega, ↓reduceIte]
  have hjn : j + 1 ≤ nv v t := hS.idx.2.2.2
  refine C7.of7 hO hS hf hst3 (by rw [hcd3]; simp only [MachineState.code_setMem]; exact hcd1) (fun o ho => ?_)
    h2 h21 h24 h19 h18 h25 h9 hlimb ⟨by rw [h27, hn], ?_, ?_, fun he => by rw [he] at hn; simp at hn; omega⟩ ?_
  · rw [hk3 _ (by rw [hO.sl_toNat (by omega)]; omega) (by rw [hO.sl_toNat (by omega)]; omega)
      (hnA _ (by rw [hO.sl_toNat (by omega)]; omega))]
    exact hstep o (by omega) (by omega)
  · rw [h22]
    refine elist_copy7 hsrc (by rw [hQ]; exact hq8) (by
        have := (hS.heap.fresh bS (List.mem_append_left _ (List.mem_append_right _ hbS))).2
        unfold InHeapB at this; omega) (by rw [hQ, List.length_map, hn]; omega) (fun i hi => ?_)
      (by rw [List.length_map, hn]; exact hcp)
    rw [List.length_map, hn] at hi
    have hiS := (hS.heap.fresh bS (List.mem_append_left _ (List.mem_append_right _ hbS))).2
    unfold InHeapB at hiS
    have ea : (src + BitVec.ofNat 64 (8 * i)).toNat = src.toNat + 8 * i := toNat_add_ofNat (by omega)
    rw [MachineState.getMem_setMem_ne fun he => by
      have := congrArg BitVec.toNat he; rw [ea] at this; omega]
    refine hf1 _ ?_
    rintro (h | h | h | h)
    · rcases h with h | h | h | ⟨-, -, h⟩
      · omega
      · exact h
      · omega
      · exact h ⟨bS, hlvO bS (List.mem_append_left _ (List.mem_append_right _ hbS)), List.not_mem_nil,
          by simp only [Hole.Mem, Hole.stop]; omega⟩
    all_goals have := congrArg BitVec.toNat h; rw [ea] at this; bv_omega
  · rw [h22, hn]; exact .inr ⟨by omega, _, rfl, hQ.symm, rfl⟩
  · refine ⟨?_, fun c hc => ?_, ?_, ⟨τc + alignSize (16 * n), ⟨g', ?_, by simp, hN'.top⟩, by omega⟩,
      Cut.ocTables_le hS.fix.model (by have := hS.idx.1; omega) hjn⟩
    · rw [List.append_assoc, List.singleton_append]
      exact (hp.cons _).trans List.perm_middle.symm
    · rcases List.mem_append.1 hc with hc | hc
      · exact hfrs c hc
      · rw [List.mem_singleton] at hc; subst hc
        exact ⟨fun h => hfr (hlvL _ h), show V.env.alloc.bottom ≤ q ∧ q + alignSize (16 * n) ≤ V.env.alloc.top ∧
          q % 8 = 0 by omega⟩
    · exact List.nodup_append.2 ⟨hnd, List.nodup_singleton _, by
        simpa using fun c hc (he : c = (⟨q, alignSize (16 * n)⟩ : Hole)) => hfr (he ▸ hown c hc)⟩
    · refine Rv64mc.ProofF.Auto.allocAt_frame hmem (W := fun a => (V.env.stackLimit.toNat ≤ a.toNat ∧
        a.toNat < V.sp.toNat) ∨ (q ≤ a.toNat ∧ a.toNat < q + 16 * n)) (fun a ha => ?_) fun a ha => ?_
      · rw [hf3 a (by rintro (h | h); exacts [ha (.inl h), ha (.inr ⟨by omega, h.2⟩)])]
      · rcases ha with h | h
        · exact Rv64mc.ProofF.Auto.keepA_out hmem.1 ⟨by omega, by omega⟩
        · exact Rv64mc.ProofF.Auto.keepA_live hmem.1 (by omega) (List.mem_cons_self ..)
            (by simp only [Hole.Mem, Hole.stop]; omega)

/-- `memcpy`'s source: a nonempty range at the start of a heap block is readable. -/
theorem readOk7 {env : EnvH} {top sp a : Word} {M : MachineState} {n : Nat} {b : Hole} (hW : WindowsH env top M)
    (hb : InHeapB env b) (ha : b.addr = a.toNat) (hn : a.toNat + n ≤ b.addr + b.size) (hn8 : n % 8 = 0)
    (htop : env.alloc.top ≤ env.stackLimit.toNat) : ReadOk env sp a n := by
  unfold InHeapB at hb
  refine .inr ⟨hW.heap (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega), .inl (by omega)⟩

/-- `memcpy`'s destination: the new block. -/
theorem dstOk7 {env : EnvH} {sp a : Word} {n q : Nat} (ha : a.toNat = q) (hlo : env.alloc.bottom ≤ q)
    (hhi : q + n ≤ env.alloc.top) (h8 : q % 8 = 0) (hn8 : n % 8 = 0) : DstOk env sp a n :=
  .inr (.inr ⟨by omega, by omega⟩)

/-- **The allocator's address at `sp + 0xe8`** after `allocate_first_fit`, which keeps that slot. -/
theorem S674.m232_7 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t j : Nat} {lv : List Hole} {r : Reg → Word}
    {M m1 : MachineState} (hS : S674 V v k t j lv r M)
    (hf1 : ∀ a, ¬(StepW V.env lv V.sp a ∨ a = V.sp + 856#64 ∨ a = V.sp + 856#64 + 8 ∨ a = V.sp + 856#64 + 16) →
      m1.getMem a = M.getMem a) :
    m1.getMem (V.sp + 232#64) = 2684362760#64 := by
  have hfrn := hO.frn
  have e := hO.sl_toNat (o := 232) (by decide)
  rw [hf1 _ (hO.notStep7 (by omega) (by omega)), ← hO.sl_eq, hS.fix.md.alloc.1]
  unfold Cut.allocW; rw [hO.fx.ctx.hae]; rfl

-- One executor run over the allocation's and `memcpy`'s calls, and their side goals.
set_option maxHeartbeats 210000 in
set_option rv_sym.heap true in
/-- **Labels 674 to 699**: from `S674` at value `j`, table `t`'s point cloned, to the value's store at `C7`. -/
theorem seg674 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {t j : Nat} {lv : List Hole} {r : Reg → Word}
    {M : MachineState} (hS : S674 V v k t j lv r M)
    (k7 : ∀ bN lv' r' M', V.on Cut.C7 lv' r' M' v k t j bN → At V 1324 r' M') :
    At V 1348 r M := by
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfrn := hO.frn
  have hfr := hS.fix.md.fr
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hCx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := allocFacts V.env hWsp
  obtain ⟨τc, ⟨g, hA, -, hτ⟩, hbud⟩ := hS.heap.budget
  have hae := hCx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hτ eA
  have hH := hO.callees.halt
  obtain ⟨nC, hmc, hnC⟩ := hO.callees.memcpy
  have hA' := AllocAtS.intro hA
  have hst := hfr.static
  obtain ⟨wR, wV1, wV2, hlimb, hlenW, hsrc, hblk⟩ := hS.row7 hO
  have w8 := wR 8 (by decide) (by decide)
  have w16 := wR 16 (by decide) (by decide)
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hss : 8 ≤ V.env.alloc.statSize := by rw [hae]; decide
  have hsrcB := hsrc.1
  simp only [GenF.Layouts.E.byteSize, List.length_map] at hsrcB
  have hlen4 : (M.getMem (M.getMem (Cut.sl V.R0 792) + BitVec.ofNat 64 (48 * t) + 16#64) <<< 4).toNat =
      16 * (v.evs.getD t ([], [])).1.length := by
    rw [hlenW, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hinB : ∀ b ∈ k.bE, b ∈ lv ∧ InHeapB V.env b := fun b hb =>
    ⟨heapAt_mem7 hS.heap (List.mem_append_left _ (List.mem_append_right _ hb)),
      (hS.heap.fresh b (List.mem_append_left _ (List.mem_append_right _ hb))).2⟩
  have hn16 : 16 * (v.evs.getD t ([], [])).1.length ≤ V.env.alloc.top := by
    rcases eq_or_ne (v.evs.getD t ([], [])).1 [] with h | h
    · rw [h]; simp
    · obtain ⟨b, hb, -, hbs⟩ := hblk h
      have := (hinB b hb).2; unfold InHeapB at this; omega
  have e856 : (V.sp + 856#64).toNat = V.sp.toNat + 856 := hO.sl_toNat (by decide)
  have e864 : (V.sp + 864#64).toNat = V.sp.toNat + 856 + 8 := hO.sl_toNat (by decide)
  have hjn := hS.idx.2.2.2
  have hcharge := ocTables_oc7 v t j
  have hle7 := Cut.ocTables_le hS.fix.model (t := t) (j := j + 1) (by have := hS.idx.1; omega) hjn
  obtain ⟨-, -, h21, -⟩ := hS.idx
  obtain ⟨-, -, -, -, h9⟩ := hS.rg
  unfold At Layout.Frame.At
  have hR := And.intro h2 (And.intro h21 h9)
  rv_introT hR
  rv_symTH hp stop [1324] through [1348, 1322] with [hL, hAl, hnC] using [ha, hH, hmc]
  all_goals try (with_reducible exact w8.1)
  all_goals try (with_reducible exact w16.1)
  all_goals try (with_reducible exact wV1.1)
  all_goals try (with_reducible exact wV2.1)
  · -- an empty point: `s6 = 8`, no allocation
    have hn0 : (v.evs.getD t ([], [])).1 = [] := by
      rw [hlenW] at hc
      have : (v.evs.getD t ([], [])).1.length = 0 := by
        have h0 := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0; exact h0
      exact List.eq_nil_of_length_eq_zero this
    refine k7 [] lv _ M (C7.of7 hO hS (FrameW.refl _ M) hst rfl (fun _ _ => rfl) (Tactic.rf_get_x2 ..)
      ((Tactic.rf_get_x21 ..).trans h21.symm) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x25 ..) ((Tactic.rf_get_x9 ..).trans h9.symm)
      (by rw [Tactic.rf_get_x20, Tactic.rf_get_x23]; exact hlimb)
      ⟨(Tactic.rf_get_x27 ..).trans hlenW, by
          rw [hn0]
          exact ⟨by simp only [List.map_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]; exact BitVec.isLt _,
            fun i hi => by simp at hi⟩,
        by rw [hn0]; exact .inl ⟨rfl, rfl⟩, fun _ => Tactic.rf_get_x22 ..⟩ ?_)
    rw [List.append_nil]
    refine heapAt_oc7 hS.heap ?_ hle7
    rw [hcharge]; omega
  · show (M.getMem (V.sp + 240#64)).toNat = _
    rw [← hO.sl_eq, hS.fix.md.alloc.2]; unfold Cut.allocW; rw [hae]; rfl
  · -- the allocation's `Err`: `halt`, only without room
    intro fr st r' m' h10 hacc
    rw [hlen4] at hret1_16
    have hn := AffErr.of_eq hret1_16 (w := V.sp + 864#64) (by rw [e864, e856]) hc
    refine hO.hstop fr st r' m' ⟨h10, .inl fun hR => ?_⟩ hacc
    -- Budget note: `allocate_first_fit`'s `Err` halts only without `Room` for the clone's `alignSize (16 n)` above
    -- `τc`, which `Cut.budget_own` at `j = 8` (own `oc7 v t j`) bounds by `walkP` above the entry's `τ`: the clone
    -- is charged in `ocTables` at `j + 1` (`ocTables_oc7`), within `walkOwnP` (`ocTables_le`).
    have hn0 : 0 < (v.evs.getD t ([], [])).1.length := by
      rw [hlenW] at hc_1
      exact Nat.pos_of_ne_zero fun h => hc_1 (by rw [h])
    have hal : allocP (GenF.Layouts.E.byteSize * (v.evs.getD t ([], [])).1.length) =
        alignSize (16 * (v.evs.getD t ([], [])).1.length) := by
      simp only [allocP, GenF.Layouts.E.byteSize, show 16 * (v.evs.getD t ([], [])).1.length ≠ 0 by omega,
        ↓reduceIte]
    have hb := Cut.budget_own (own := oc7 v t j) (a := alignSize (16 * (v.evs.getD t ([], [])).1.length)) hbud
      (by rw [hcharge, hal] at hle7; exact hle7)
    exact galloc_none_not_room hA.1 hτ (by decide) hn (by unfold Room at hR ⊢; omega)
  · rw [S674.m232_7 hO hS hret1_14]
    exact hWs.alloc (by omega) (by rw [eA]) (by rw [eA]; omega)
  · rw [S674.m232_7 hO hS hret1_14, eA]; rw [hae]; decide
  · rw [S674.m232_7 hO hS hret1_14]
    exact hWs.alloc (by omega) (by rw [eA]) (by rw [eA]; omega)
  · rw [S674.m232_7 hO hS hret1_14, eA]; rw [hae]; decide
  · rw [S674.m232_7 hO hS hret1_14]
    exact (hWs.after hret1_17).noCodeAt (hWs.alloc (by omega) (by rw [eA]) (by rw [eA]; omega)) (by decide)
  · rw [S674.m232_7 hO hS hret1_14, eA]; omega
  · -- `memcpy`'s source: the row's point
    rw [hlen4]
    have hne : (v.evs.getD t ([], [])).1 ≠ [] := fun h => hc_1 (by rw [hlenW, h]; rfl)
    obtain ⟨b, hb, hba, hbs⟩ := hblk hne
    exact readOk7 hWs (hinB b hb).2 hba hbs (by omega) a3
  · -- `memcpy`'s destination: the new block
    rw [hlen4]
    rw [hlen4] at hret1_16
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := V.sp + 864#64) (by rw [e864, e856]) hc
    have hN' := hN.done (V.sp + 872#64) (by rw [hO.sl_toNat (by decide), e856])
    have := hN'.hi
    have := le_alignSize (16 * (v.evs.getD t ([], [])).1.length)
    exact dstOk7 (hN.ptr _ rfl) hN'.lo (by omega) hN'.al8 (by omega)
  · -- the two ranges apart: the new block is fresh
    rw [hlen4]
    rw [hlen4] at hret1_16
    have hne : (v.evs.getD t ([], [])).1 ≠ [] := fun h => hc_1 (by rw [hlenW, h]; rfl)
    have hn0 : 0 < (v.evs.getD t ([], [])).1.length := List.length_pos_iff.2 hne
    obtain ⟨b, hb, hba, hbs⟩ := hblk hne
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := V.sp + 864#64) (by rw [e864, e856]) hc
    have hN' := hN.done (V.sp + 872#64) (by rw [hO.sl_toNat (by decide), e856])
    have hQ : (m1.getMem (V.sp + 856#64)).toNat = q := hN.ptr _ rfl
    have := le_alignSize (16 * (v.evs.getD t ([], [])).1.length)
    rw [hQ]
    by_contra hx
    have hbl := (hinB b hb).1
    have := hN'.mem.1.2.2.1.eq_of_mem (d := ⟨q, alignSize (16 * (v.evs.getD t ([], [])).1.length)⟩) (e := b)
      (List.mem_append_right _ (List.mem_cons_self ..)) (List.mem_append_right _ (List.mem_cons_of_mem _ hbl))
      (x := max q b.addr) (by simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega)
    exact hN'.fresh (this ▸ hbl)
  · -- the clone done: `C7` at value `j`
    rw [hlen4] at hret1_16 hret3_14 hret3_16
    have hne : (v.evs.getD t ([], [])).1 ≠ [] := fun h => hc_1 (by rw [hlenW, h]; rfl)
    obtain ⟨b, hb, hba, hbs⟩ := hblk hne
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := V.sp + 864#64) (by rw [e864, e856]) hc
    exact k7 _ _ _ _ (hS.fin7 hO rfl (List.length_pos_iff.2 hne) hsrc hb hba hbs hbud hret1_14 hret1_17 hN
      hret3_14 hret3_15 hret3_18 hret3_16 (Tactic.rf_get_x2 ..) ((Tactic.rf_get_x21 ..).trans h21.symm)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x25 ..)
      ((Tactic.rf_get_x9 ..).trans h9.symm) (by rw [Tactic.rf_get_x20, Tactic.rf_get_x23]; exact hlimb)
      ((Tactic.rf_get_x27 ..).trans hlenW) (Tactic.rf_get_x22 ..))

/-- info: 'Rv64mc.ProofF.Walk.heapWin7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.heapWin7

/-- info: 'Rv64mc.ProofF.Walk.S674.row7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.S674.row7

/-- info: 'Rv64mc.ProofF.Walk.bk7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.bk7

/-- info: 'Rv64mc.ProofF.Walk.C7.of7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.C7.of7

/-- info: 'Rv64mc.ProofF.Walk.Ok.notStep7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Ok.notStep7

/-- info: 'Rv64mc.ProofF.Walk.elist_copy7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.elist_copy7

/-- info: 'Rv64mc.ProofF.Walk.S674.fin7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.S674.fin7

/-- info: 'Rv64mc.ProofF.Walk.readOk7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.readOk7

/-- info: 'Rv64mc.ProofF.Walk.dstOk7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.dstOk7

/-- info: 'Rv64mc.ProofF.Walk.S674.m232_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.S674.m232_7

/-- info: 'Rv64mc.ProofF.Walk.seg674' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.seg674

end Rv64mc.ProofF.Walk
