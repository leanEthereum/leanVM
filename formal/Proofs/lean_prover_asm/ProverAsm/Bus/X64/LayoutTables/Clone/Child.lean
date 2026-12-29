module

public import ProverAsm.Bus.X64.LayoutTables.Clone.LeafKit

/-!
# `clone_subtree`: a child's clone

A recursive call enters 192 bytes below the entry's RSP with RDI a 24-byte slot of the frame, RSI a
child of the source and RDX the height minus one. Its precondition `ClonePre` follows from the cut's
(`child_pre`): the child's blocks are a run of the source's (`child_sublist`), apart from the frame
and the callee's stack.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame

set_option Elab.async false

@[expose] public section

/-- A child's blocks are a run of its parent's. -/
theorem child_sublist {n : Node} {j : Nat} (hj : j < (edgesOf n).length) :
    (edgesOf n)[j].blocks.Sublist n.blocks := by
  obtain ⟨a, keys, es⟩ := n
  rw [blocks_mk]
  refine List.Sublist.cons _ (List.Sublist.trans ?_ (List.sublist_append_right _ _))
  exact List.sublist_flatten_of_mem (List.mem_map_of_mem (List.getElem_mem hj))

/-- A child's count is at most its parent's. -/
theorem child_count {n : Node} {j : Nat} (hj : j < (edgesOf n).length) :
    count (edgesOf n)[j] ≤ count n := by
  obtain ⟨a, keys, es⟩ := n
  exact count_child hj

/-- A node at a positive height: its children, one more than its keys, each at its edge. -/
theorem nodeAt_child {d : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {n : Node}
    (hn : NodeAt d h par n) (hh : 0 < h) :
    (edgesOf n).length = (keysOf n).length + 1 ∧ ∀ j (hj : j < (edgesOf n).length),
      UsizeAt d (off n.addr (544 + 8 * j)) (edgesOf n)[j].addr.toNat ∧
        NodeAt d (h - 1) (some (n.addr, j)) (edgesOf n)[j] := by
  obtain ⟨a, keys, es⟩ := n
  rw [NodeAt.eq_def] at hn
  exact hn.2.2.2.2.2 hh

section
variable [Host] {rt : Runtime} {S S' : Nat} {σ0 σ : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData}

/-- **A child's clone's precondition**: entered 192 bytes below the entry's RSP, its result the
frame's 24 bytes at `o`, the child `j` of the source at height `h - 1`. -/
theorem child_pre (hpre : ClonePre rt S σ0 h par n m0) (hS : S' + 192 ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 192) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hrt : RtOk rt σ0 m0 σ d) (hsl : ∀ b ∈ σ0.live, b ∈ σ.live) (hdf : d.df = false) {o : Nat} (ho1 : 8 ≤ o)
        (ho2 : o + 24 ≤ 200)
    (hrdi : reg d .rdi = rspOf m0 - BitVec.ofNat 64 192 + BitVec.ofNat 64 o)
    {j : Nat} (hj : j < (edgesOf n).length) (hrsi : reg d .rsi = (edgesOf n)[j].addr)
    (hrdx : (reg d .rdx).toNat = h - 1)
    (hc : NodeAt d.dmem (h - 1) (some (n.addr, j)) (edgesOf n)[j]) :
    ClonePre rt S' σ (h - 1) (some (n.addr, j)) (edgesOf n)[j] d := by
  have hC := ctx hpre (by omega)
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨-, -, h16, -, -, -, hcnt, -, hlive, ⟨hall, hpw⟩⟩ := pre_parts hpre
  have hsub := child_sublist hj
  have h192 := rsp_sub (x := rspOf m0) (n := 192) (by omega)
  have hout : ∀ i < 24, rspOf m0 - BitVec.ofNat 64 192 + BitVec.ofNat 64 (o + i) =
      reg d .rdi + BitVec.ofNat 64 i := fun i hi => by
    rw [hrdi, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hfr : ∀ i < 24, (reg d .rdi + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 192 + o + i :=
    fun i hi => by
      rw [← hout i hi, frame_toNat hC (by omega)]
      omega
  have hsrc : ∀ b ∈ (edgesOf n)[j].blocks, OffStack m0 S b.1 b.2 ∧ (∀ i < b.2, ¬σ0.own (off b.1 i)) ∧
      GotApart b.1 b.2 := fun b hb => hall b (List.mem_cons_of_mem _ (hsub.subset hb))
  refine ⟨callee_rtPre_rt hC (by omega) hd hk hrt, hdf, ?_, hrsi, hrdx, hc,
    Nat.lt_of_le_of_lt (child_count hj) hcnt, fun i hi => ?_, fun b hb => hsl b (hlive b (hsub.subset hb)),
    ⟨fun r hr => ?_, ?_⟩⟩
  · rw [hd, h192]; omega
  · rw [← hout i hi]
    exact hk.getRt (frame_ok hC (frame_in hC (j := o + i) (by omega)).1 (frame_in hC (j := o + i) (by omega)).2).2.1
      (frame_ok hC (frame_in hC (j := o + i) (by omega)).1 (frame_in hC (j := o + i) (by omega)).2).1
  · rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨⟨?_, ?_⟩, fun i hi ho => ?_, fun l hl t ht hin => ?_⟩
      · have := hfr 0 (by decide)
        rw [BitVec.add_zero] at this
        unfold NoWrap; dsimp only; omega
      · have := hfr 0 (by decide)
        rw [BitVec.add_zero] at this
        unfold Apart; dsimp only
        rw [hd, rsp_sub (by rw [h192]; omega), h192]
        omega
      · rw [off, ← hout i hi] at ho
        exact frame_not_own hC hrt (frame_in hC (j := o + i) (by omega)).1
          (frame_in hC (j := o + i) (by omega)).2 ho
      · have h0 := hfr 0 (by decide)
        rw [BitVec.add_zero] at h0
        change InRange (reg d .rdi) 24 _ at hin
        unfold InRange at hin
        rw [BitVec.toNat_sub] at hin
        obtain ⟨u, hu, hue⟩ := addr_of_range (b := reg d .rdi) (a := gotAddr l + BitVec.ofNat 64 t)
          (n := 24) (by omega) (by omega)
        rw [← hout u hu] at hue
        exact frame_not_got hC (j := o + u) (by omega) hl ht hue.symm
    · obtain ⟨⟨hnw, hap⟩, hno, hga⟩ := hsrc r hr
      refine ⟨⟨hnw, ?_⟩, fun i hi ho => ?_, hga⟩
      · unfold Apart at hap ⊢
        rw [rsp_sub hS0] at hap
        rw [hd, rsp_sub (by rw [h192]; omega), h192]
        omega
      · rcases hrt.2 _ ho with h' | h'
        · exact hno i hi h'
        · have := (src_mine hpre (by omega) (hsub.subset hr) hi).1
          unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at this; cases this
  · refine List.pairwise_cons.mpr ⟨fun b hb => ?_, (List.pairwise_cons.mp hpw).2.sublist hsub⟩
    obtain ⟨⟨-, hap⟩, -, -⟩ := hsrc b hb
    have := hfr 0 (by decide)
    rw [BitVec.add_zero] at this
    unfold Apart at hap ⊢
    rw [rsp_sub hS0] at hap
    dsimp only
    omega

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
