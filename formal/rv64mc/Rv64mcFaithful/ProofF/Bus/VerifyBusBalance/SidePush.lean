/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SidePush

  **Part B37's push of side `k`'s total** (wave B2), labels 3350 to 3364: the total's two limbs stored at the end of
  the totals' buffer (capacity four, its length below it), the length raised at `sp + 0x3a0`. The two paths into 3350
  (the totals already grown, or grown at 3391 on side `0`) share it.

  ## Main definitions

  * `Wt`: the totals' header, the frame words the growth and the push write

  ## Main results

  * `shl4_ofNat`, `tot_push`: a shift by four of a length, a `Vec`'s push
  * `Vx.push_tl`: `Tl` after the push, from `Tl` before the growth and the totals' facts at the push, and the frame
    words the push keeps
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideTot

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance

/-- The totals' header at `sp + 0x390`: the frame words the growth (3391) and the push (3364) write. -/
def Wt (c : Nat) : Prop := 0x390 ≤ c ∧ c < 0x3a8

instance : DecidablePred Wt := fun _ => by unfold Wt; infer_instance

theorem shl4_ofNat (n : Nat) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

/-- **A `Vec`'s push** within its capacity: the length raised, the new element after the old ones. -/
theorem tot_push {α : Type} {sz : Nat} {El : MachineState → Word → α → Prop} {M M' : MachineState} {a : Word}
    {xs : List α} {x : α} {bs : List Hole} {C : Nat} (h : PVecAtH sz El M a xs bs)
    (hC : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 C) (hlt : xs.length < C)
    (hC64 : C < 2 ^ 64)
    (hc : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap))
    (hp : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr))
    (hl : M'.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 (xs.length + 1))
    (hold : ∀ k (hk : k < xs.length),
      El M (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) + BitVec.ofNat 64 (sz * k)) xs[k] →
      El M' (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) + BitVec.ofNat 64 (sz * k)) xs[k])
    (hnew : El M' (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) + BitVec.ofNat 64 (sz * xs.length)) x) :
    PVecAtH sz El M' a (xs ++ [x]) bs := by
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt', hw, hbuf, hebl, he, rfl⟩ := h
  have hC' : cap = C := by
    have := congrArg BitVec.toNat (hcap.symm.trans hC)
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt', Nat.mod_eq_of_lt hC64] at this
  subst hC' hptr
  refine ⟨cap, M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr), buf, ebs ++ [[]], hc.trans hcap, hp,
    by rw [hl, List.length_append, List.length_singleton],
    by simp only [List.length_append, List.length_singleton]; omega,
    hlt', hw, hbuf, by simp [hebl], fun k hk hk' => ?_, by simp⟩
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_ge k xs.length with h1 | h1
  · rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
    exact ⟨hold k h1 (he k h1 (by omega)).1, (he k h1 (by omega)).2⟩
  · have hk0 : k = xs.length := by omega
    subst hk0
    rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hnew, by simp [hebl]⟩

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

set_option maxRecDepth 4000 in
/-- **`Tl` after the push** (labels 3350 to 3364): from `Tl` at `m`, a run to `M1` (the growth, or none) writing a
step's words over `lv` (the kept blocks, apart from the totals' new ones `bt1`) and the totals' header, the totals
at `M1` of capacity four owning `bt1`, the heap at `M1`; side `k`'s total stored after them. -/
theorem Vx.push_tl (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fn : List (List Form)} {ts : List E} {bt own : List Hole} {spent : Nat}
    {S : SideVals} {pr : E}
    (h : Tl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn ts bt own spent S pr
      ts)
    {lv : List Hole} (hlv : ∀ x ∈ sideOwn bL wb bp bm bk bb bfs bfm [] R0 m, x ∈ lv)
    (h0 : ∀ x ∈ live0, x ∈ lv)
    (hsub : ∀ x ∈ lv, x ∈ live) {M1 : MachineState}
    (hf1 : FrameW (fun x => StepW env lv (spOf R0) x ∨ FSb R0 Wt x) m M1) {live1 bt1 : List Hole} {spent1 : Nat}
    (hlv1 : ∀ x ∈ lv, x ∈ live1) (hdis : ∀ x ∈ lv, x ∉ bt1)
    (hT1 : EVecAtH M1 (spOf R0 + 0x390#64) (ts.map Model.limbs) bt1) (hc1 : M1.getMem (spOf R0 + 0x390#64) = 4#64)
    (hH1 : HeapAt env live0 τ0 live1 M1 (sideOwn bL wb bp bm bk bb bfs bfm bt1 R0 M1 ++ own) spent1)
    {v0 v1 : Word} (hv : (v0, v1) = Model.limbs (sideTot B.mid.tv k S pr)) {regs' : Reg → Word}
    (r2 : regs' .x2 = spOf R0) (r24 : regs' .x24 = regs .x24) (r26 : regs' .x26 = regs .x26)
    (r27 : regs' .x27 = regs .x27) :
    Tl env l t bs live0 R0 m0 τ0 live1 regs'
      (((M1.setMem (M1.getMem (spOf R0 + 0x398#64) + M1.getMem (spOf R0 + 0x3a0#64) <<< 4) v0).setMem
        (M1.getMem (spOf R0 + 0x398#64) + M1.getMem (spOf R0 + 0x3a0#64) <<< 4 + 8#64) v1).setMem
        (spOf R0 + 0x3a0#64) (M1.getMem (spOf R0 + 0x3a0#64) + 1#64))
      bc bL wb bp bm bk bb bfs bfm B tb fp0 fp1 k fn (ts ++ [sideTot B.mid.tv k S pr]) bt1 own spent1 S pr ts ∧
    ∀ c, c < 0x5d0 → c ≠ 0x3a0 →
      (((M1.setMem (M1.getMem (spOf R0 + 0x398#64) + M1.getMem (spOf R0 + 0x3a0#64) <<< 4) v0).setMem
        (M1.getMem (spOf R0 + 0x398#64) + M1.getMem (spOf R0 + 0x3a0#64) <<< 4 + 8#64) v1).setMem
        (spOf R0 + 0x3a0#64) (M1.getMem (spOf R0 + 0x3a0#64) + 1#64)).getMem (spOf R0 + BitVec.ofNat 64 c) =
        M1.getMem (spOf R0 + BitVec.ofNat 64 c) := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hk3 := h.model.2.1
  have htl := h.model.2.2
  obtain ⟨τ1, ⟨g1, hA1, -, -⟩, -⟩ := hH1.budget
  have hT1' := hT1
  obtain ⟨cap, ptr, buf, ebs, hcap, hptr, hlen, hle, hlt, hw, hbuf, hebl, he, hbt⟩ := hT1'
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero, BitVec.add_assoc,
    BitVec.reduceAdd, List.length_map, GenF.Layouts.E.byteSize] at hcap hptr hlen hle hw hbuf
  have ec : cap = 4 := by
    have := congrArg BitVec.toNat (hcap.symm.trans hc1)
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  subst ec
  rcases hbuf with ⟨h0', -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · omega
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact (he j (hebl ▸ hj) hj).2
  rw [hfl, List.append_nil] at hbt
  subst hbt
  have hb1 : b ∈ live1 := hH1.perm.symm.subset (by simp [sideOwn])
  obtain ⟨c1, c2, -⟩ := allocAt_block hA1 hb1
  have hal := le_alignSize (16 * 4)
  rw [hbs] at c2
  have hlen4 : ts.length < 4 := by omega
  have hpt : ptr.toNat + 64 ≤ env.alloc.top := by rw [← hba]; omega
  have e3a0 : M1.getMem (spOf R0 + 0x3a0#64) = BitVec.ofNat 64 ts.length := hlen
  have eA : (ptr + BitVec.ofNat 64 ts.length <<< 4).toNat = ptr.toNat + 16 * ts.length := shl4 (by omega)
  have eA8 : (ptr + BitVec.ofNat 64 ts.length <<< 4 + 8#64).toNat = ptr.toNat + 16 * ts.length + 8 := by
    rw [BitVec.toNat_add, eA]; simp only [BitVec.toNat_ofNat]; omega
  have t3a0 : (spOf R0 + 0x3a0#64).toNat = (spOf R0).toNat + 0x3a0 := V.frame_toNat (c := 0x3a0) (by decide)
  rw [hptr, e3a0]
  -- the two heap words are a step's over `lv`, outside its blocks
  have stb : ∀ y : Word, ptr.toNat ≤ y.toNat → y.toNat < ptr.toNat + 64 → StepW env lv (spOf R0) y := by
    intro y y1 y2
    refine StepW.free (by omega) (by omega) fun c hc hm => hdis c hc ?_
    have := hA1.1.2.2.1.eq_of_mem (List.mem_append_right _ (hlv1 c hc)) (List.mem_append_right _ hb1) hm
      (x := y.toNat) (by simp only [Hole.Mem, Hole.stop]; omega)
    rw [this]; exact List.mem_singleton_self _
  have hf : FrameW (fun x => StepW env lv (spOf R0) x ∨ FSb R0 Wt x) m
      (((M1.setMem (ptr + BitVec.ofNat 64 ts.length <<< 4) v0).setMem
        (ptr + BitVec.ofNat 64 ts.length <<< 4 + 8#64) v1).setMem (spOf R0 + 0x3a0#64)
        (BitVec.ofNat 64 ts.length + 1#64)) :=
    ((hf1.setMem (.inl (stb _ (by omega) (by omega)))).setMem (.inl (stb _ (by omega) (by omega)))).setMem
      (.inr (Vx.blk_fsw V (c := 0x3a0) (by decide) (by decide)))
  -- reads off the three stores
  have rd : ∀ y : Word, y.toNat ≠ ptr.toNat + 16 * ts.length → y.toNat ≠ ptr.toNat + 16 * ts.length + 8 →
      y.toNat ≠ (spOf R0).toNat + 0x3a0 →
      (((M1.setMem (ptr + BitVec.ofNat 64 ts.length <<< 4) v0).setMem
        (ptr + BitVec.ofNat 64 ts.length <<< 4 + 8#64) v1).setMem (spOf R0 + 0x3a0#64)
        (BitVec.ofNat 64 ts.length + 1#64)).getMem y = M1.getMem y := by
    intro y y1 y2 y3
    rw [MachineState.getMem_setMem_ne (fun e => y3 (by rw [e, t3a0])),
      MachineState.getMem_setMem_ne (fun e => y2 (by rw [e, eA8])),
      MachineState.getMem_setMem_ne (fun e => y1 (by rw [e, eA]))]
  have fr : ∀ c, c < 0x5d0 → (spOf R0 + BitVec.ofNat 64 c).toNat = (spOf R0).toNat + c := fun c hc =>
    V.frame_toNat hc
  have rdF : ∀ c, c < 0x5d0 → c ≠ 0x3a0 →
      (((M1.setMem (ptr + BitVec.ofNat 64 ts.length <<< 4) v0).setMem
        (ptr + BitVec.ofNat 64 ts.length <<< 4 + 8#64) v1).setMem (spOf R0 + 0x3a0#64)
        (BitVec.ofNat 64 ts.length + 1#64)).getMem (spOf R0 + BitVec.ofNat 64 c) =
        M1.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hc' =>
    rd _ (by rw [fr c hc]; omega) (by rw [fr c hc]; omega) (by rw [fr c hc]; omega)
  have ep : M1.getMem (spOf R0 + 0x390#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr := by
    simpa only [GenF.Layouts.Vec.ptr, BitVec.add_assoc, BitVec.reduceAdd] using hptr
  have hT2 : TotalsAt R0 (((M1.setMem (ptr + BitVec.ofNat 64 ts.length <<< 4) v0).setMem
      (ptr + BitVec.ofNat 64 ts.length <<< 4 + 8#64) v1).setMem (spOf R0 + 0x3a0#64)
      (BitVec.ofNat 64 ts.length + 1#64)) (ts ++ [sideTot B.mid.tv k S pr]) [b] := by
    refine ⟨?_, ?_⟩
    · rw [List.map_append, List.map_singleton]
      refine tot_push (C := 4) hT1 (by simpa [GenF.Layouts.Vec.cap] using hcap) (by simpa using hlen4) (by decide)
        ?_ ?_ ?_ (fun j hj hE => ?_) ?_
      · simp only [GenF.Layouts.Vec.cap, BitVec.add_zero]
        exact rdF 0x390 (by decide) (by decide)
      · rw [ep, show spOf R0 + 0x390#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = spOf R0 + BitVec.ofNat 64 0x398 by
          rw [BitVec.add_assoc]; rfl]
        exact (rdF 0x398 (by decide) (by decide)).trans hptr
      · simp only [GenF.Layouts.Vec.len, List.length_map, BitVec.add_assoc, BitVec.reduceAdd,
          MachineState.getMem_setMem_eq]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rw [ep] at hE ⊢
        simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero,
          List.length_map] at hE hj ⊢
        obtain ⟨e0, e1⟩ := hE
        have ej : (ptr + BitVec.ofNat 64 (16 * j)).toNat = ptr.toNat + 16 * j := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have ej8 : (ptr + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8).toNat = ptr.toNat + 16 * j + 8 := by
          rw [BitVec.toNat_add, ej, BitVec.toNat_ofNat]; omega
        exact ⟨by rw [rd _ (by omega) (by omega) (by omega)]; exact e0,
          by rw [rd _ (by omega) (by omega) (by omega)]; exact e1⟩
      · rw [ep]
        simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero,
          List.length_map, ← shl4_ofNat, ← hv]
        have n3 : ∀ y : Word, y.toNat = ptr.toNat + 16 * ts.length ∨ y.toNat = ptr.toNat + 16 * ts.length + 8 →
            ¬ y = spOf R0 + 0x3a0#64 := fun y hy e => by
          have := congrArg BitVec.toNat e; rw [t3a0] at this; omega
        refine ⟨?_, ?_⟩
        · rw [MachineState.getMem_setMem_ne (n3 _ (.inl eA)), MachineState.getMem_setMem_ne (fun e => by
            have := congrArg BitVec.toNat e; rw [eA, eA8] at this; omega), MachineState.getMem_setMem_eq]
        · rw [MachineState.getMem_setMem_ne (n3 _ (.inr eA8)), MachineState.getMem_setMem_eq]
    · simp only [List.append_eq_nil_iff, List.cons_ne_nil, and_false, ite_false]
      rw [show spOf R0 + 0x390#64 = spOf R0 + BitVec.ofNat 64 0x390 from rfl, rdF 0x390 (by decide) (by decide)]
      exact hc1
  have hH2 : HeapAt env live0 τ0 live1 (((M1.setMem (ptr + BitVec.ofNat 64 ts.length <<< 4) v0).setMem
      (ptr + BitVec.ofNat 64 ts.length <<< 4 + 8#64) v1).setMem (spOf R0 + 0x3a0#64)
      (BitVec.ofNat 64 ts.length + 1#64)) (sideOwn bL wb bp bm bk bb bfs bfm [b] R0 M1 ++ own) spent1 :=
    V.heap_store (c := 0x3a0) (by decide) _
      ((hH1.store (notStep_block (sp := spOf R0) hA1 hb1 (by omega) (by omega))).store
      (notStep_block (sp := spOf R0) hA1 hb1 (by omega) (by omega)))
  rw [← sideOwn_congr (m := M1) (fun c hc => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact rdF _ (by decide) (by decide))] at hH2
  exact ⟨Vx.tl_keep2 V h hlv h0 hsub (wr := Wt) (fun c hc => by unfold Wt at hc; unfold Wk; omega) hf hlv1 hT2 hH2
    r2 r24 r26 r27 (by decide) (by decide), rdF⟩

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
