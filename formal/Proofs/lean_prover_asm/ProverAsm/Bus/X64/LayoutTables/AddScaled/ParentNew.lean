module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentEdges
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentRem

/-!
# `Form::add_scaled`: the full parent's new node, its children relinked

The new node `b` (130) holds the parent's edges past the middle (`hR0`); its children's links are written from
child 0 on (`CNew J`, `LinkAt` from `J`): four at once (`un0` to `un4`, once: the new node has five to seven
children), then one at a time (`un5`, `un6`). `new_relink` takes a relink to `J + 1`. The parent's left part
`hL0` is kept: its blocks are apart from the new node's children (`take_child_out`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq usize_wrote load_usize base_of gOf_some gOf_cut)
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk InW)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## A node's parts -/

/-- A node's keys' buffers and children's blocks, after its own. -/
abbrev rest (ks : List KV) (es : List Node) : List (BitVec 64 × Nat) :=
  ks.flatMap (·.1.block 8) ++ (es.map Node.blocks).flatten

/-- The keys and children past some: their blocks among the node's. -/
theorem rest_drop (ks : List KV) (es : List Node) (m n : Nat) :
    List.Sublist (rest (ks.drop m) (es.drop n)) (rest ks es) := by
  refine List.Sublist.append ?_ ?_
  · conv_rhs => rw [← List.take_append_drop m ks, List.flatMap_append]
    exact List.sublist_append_right _ _
  · conv_rhs => rw [← List.take_append_drop n es, List.map_append, List.flatten_append]
    exact List.sublist_append_right _ _

/-- The first keys and children: their blocks among the node's. -/
theorem rest_take (ks : List KV) (es : List Node) (m n : Nat) :
    List.Sublist (rest (ks.take m) (es.take n)) (rest ks es) := by
  refine List.Sublist.append ?_ ?_
  · conv_rhs => rw [← List.take_append_drop m ks, List.flatMap_append]
    exact List.sublist_append_left _ _
  · conv_rhs => rw [← List.take_append_drop n es, List.map_append, List.flatten_append]
    exact List.sublist_append_left _ _

/-- **A node's later part at a new block** `c`: its blocks apart, given `c`'s apart from the node's. -/
theorem drop_ok {a c : BitVec 64} {ks : List KV} {es : List Node} (hbo : BlocksOk (Node.mk a ks es).blocks)
    (m n : Nat) (hc : ∀ x ∈ rest ks es, Apart c (Node.size (es.drop n)) x.1 x.2)
    (hnw : NoWrap c (Node.size (es.drop n))) : BlocksOk (Node.mk c (ks.drop m) (es.drop n)).blocks := by
  rw [Clone.blocks_mk] at hbo ⊢
  have hs := rest_drop ks es m n
  refine ⟨List.pairwise_cons.mpr ⟨fun x hx => hc x (hs.subset hx), (List.pairwise_cons.mp hbo.1).2.sublist hs⟩,
    fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hnw
  · exact hbo.2 x (List.mem_cons_of_mem _ (hs.subset hx))

/-- A byte of a node's first part, its own block or its first keys' buffers and children. -/
theorem take_in {a : BitVec 64} {ks : List KV} {es : List Node} {m n : Nat} {q : BitVec 64} (hn : 1 ≤ n)
    (hes : es ≠ []) (h : InRegions (Node.mk a (ks.take m) (es.take n)).blocks q) :
    InRange a 640 q ∧ Node.size es = 640 ∨ InRegions (rest (ks.take m) (es.take n)) q := by
  obtain ⟨x, hx, hr⟩ := h
  rw [Clone.blocks_mk] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · have hne : es.take n ≠ [] := fun h0 => by
      have := congrArg List.length h0
      simp only [List.length_take, List.length_nil] at this
      have : 0 < es.length := List.length_pos_iff.mpr hes
      omega
    exact .inl ⟨by rw [← size_ne hne]; exact hr, size_ne hes⟩
  · exact .inr ⟨x, hx, hr⟩

/-- **A later child's blocks miss a node's first part**: child `k` from `n` on. -/
theorem take_child_out {a : BitVec 64} {ks : List KV} {es : List Node} (hbo : BlocksOk (Node.mk a ks es).blocks)
    {m n k : Nat} (hn : 1 ≤ n) (hk : k < es.length) (hkn : n ≤ k) {q : BitVec 64}
    (hq : InRegions es[k].blocks q) : ¬InRegions (Node.mk a (ks.take m) (es.take n)).blocks q := fun h => by
  have hes : es ≠ [] := fun h0 => by rw [h0] at hk; simp at hk
  have hin := Clone.child_in_rest hk hq (keys := ks)
  rcases take_in hn hes h with ⟨hr, hsz⟩ | ⟨x, hx, hr⟩
  · exact Clone.rest_not_node hbo hin (by rw [hsz]; exact hr)
  · obtain ⟨hK, hC⟩ := blocks_parts hbo
    rcases List.mem_append.mp hx with hx | hx
    · have hsub : List.Sublist ((ks.take m).flatMap (·.1.block 8)) (ks.flatMap (·.1.block 8)) := by
        conv_rhs => rw [← List.take_append_drop m ks, List.flatMap_append]
        exact List.sublist_append_left _ _
      exact hK q ⟨x, hsub.subset hx, hr⟩ k hk hq
    · obtain ⟨_, hl, hx⟩ := List.mem_flatten.mp hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
      rw [List.getElem_take] at hx
      rw [List.length_take] at hj
      exact hC j k (by omega) hk (by omega) q ⟨x, hx, hr⟩ hq

/-! ## The new node's relinks -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **The new node's blocks apart**: the parent's later part at `b`. -/
theorem hR0_ok (hpre : AddScaledPre rt S σ0 f g tf tg m0) {hl : Nat} {p : Node} {i : Nat} {cx : Path}
    {l : Node} {kup : KV} {r : Node} {b : BitVec 64} {g' : Nat → BitVec 64} {d : MachineData}
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [(b, 640)] g' d) (hk : p.keys.length = 11) :
    BlocksOk (hR0 b p i l).blocks := by
  obtain ⟨σ, bl, hWM, hk0, hbo, hbl, -⟩ := up_insP_ws hpre hU
  obtain ⟨hie, hel, -⟩ := up_head hU
  have hP := insP_parts hel hie l kup r
  have hso := setEdge_ok hpre hU
  obtain ⟨a, ks, es⟩ := p
  replace hk : ks.length = 11 := hk
  replace hel : es.length = 12 := by have : es.length = ks.length + 1 := hel; omega
  have hmb := midOld_bounds i
  have hsz : Node.size ((es.set i l).drop (midOld i + 1)) = 640 := size_ne fun h0 => by
    have := congrArg List.length h0
    simp only [List.length_drop, List.length_set, List.length_nil] at this
    omega
  refine drop_ok hso (midOld i + 1) (midOld i + 1) (fun x hx => ?_) ?_
  · rw [hsz]
    have hx' : x ∈ (insP (.mk a ks es) i l kup r).blocks := hP.mem_iff.mpr (List.mem_append_left _
      (by show x ∈ (Node.mk a ks (es.set i l)).blocks; rw [Clone.blocks_mk]; exact List.mem_cons_of_mem _ hx))
    exact apart_symm ((List.pairwise_append.mp hbo.1).2.2 x hx' (b, 640) (List.mem_singleton_self _))
  · rw [hsz]; exact hbo.2 _ (List.mem_append_right _ (List.mem_singleton_self _))

end

/-- **A byte of the new node's blocks**: of `b`'s 640, or of the parent's. -/
theorem hR0_in {b : BitVec 64} {a : BitVec 64} {ks : List KV} {es : List Node} {i : Nat} {l : Node}
    {q : BitVec 64} (hes : (es.set i l).drop (midOld i + 1) ≠ [])
    (h : InRegions (hR0 b (.mk a ks es) i l).blocks q) :
    InRange b 640 q ∨ InRegions (Node.mk a ks (es.set i l)).blocks q := by
  obtain ⟨x, hx, hr⟩ := h
  change x ∈ (Node.mk b (ks.drop (midOld i + 1)) ((es.set i l).drop (midOld i + 1))).blocks at hx
  rw [Clone.blocks_mk, size_ne hes] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .inl hr
  · exact .inr ⟨x, by rw [Clone.blocks_mk]; exact List.mem_cons_of_mem _ ((rest_drop ks (es.set i l) _ _).subset hx),
      hr⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {J : Nat} {E E' : Node → Nat → Node → (Nat → BitVec 64) → Prop} {g' : Nat → BitVec 64}
  {d : MachineData}

/-- The ghosts the new node's relinks read: `PSp`'s, the side (131), the middle key and value, the new node's
length. -/
def NewG (j : Nat) : Prop := SpG j ∨ j = 131 ∨ j = 134 ∨ j = 137 ∨ j = 140 ∨ j = 141 ∨ j = 143 ∨ j = 144 ∨ j = 145

/-- **The new node's child `J` relinked**: its parent link `(b, J)` written, memory changed only there and on the
stack. -/
theorem new_relink (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hP : PSp rt S σ0 m0 f g tf tg false (CNew J E) g' d) {cA : BitVec 64}
    (hC : ∀ p i l, E p i l g' → ∃ h : J < (hR0 (g' 130) p i l).edges.length, cA = (hR0 (g' 130) p i l).edges[J].addr)
    {d' : MachineData} (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hR : ∀ q, R q → scratchRet m0 S q ∨ InW cA [(0, 8), (536, 2)] q)
    (hp : UsizeAt d'.dmem cA (g' 130).toNat) (hj : WordAt d'.dmem (off cA 536) 2 J) {g'' : Nat → BitVec 64}
    (hg : ∀ j, NewG j → g'' j = g' j) (hE : ∀ p i cx l kup r, CNew J E p i cx l kup r g' d.dmem → E' p i l g'') :
    PSp rt S σ0 m0 f g tf tg false (CNew (J + 1) E') g'' d' := by
  obtain ⟨h130, ⟨a, ks, es⟩, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, hlen, g111, hSI, hk1, hdf1, hs1, hCC⟩ := hP
  have hE' := hE _ i cx l kup r hCC
  obtain ⟨hL, hLk, ⟨hm, e137, e134, e140⟩, ⟨hm', hv⟩, g141, hRl, hEp⟩ := hCC
  obtain ⟨hJl, hcA⟩ := hC _ i l hEp
  have hso : BlocksOk (Node.mk a ks (es.set i l)).blocks := setEdge_ok hpre hU
  have hbo := hR0_ok hpre hU hlen
  have hoff := split_off hpre hS hU
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, -⟩ := split_pb hpre hU
  obtain ⟨-, hel, -⟩ := up_head hU
  replace hlen : ks.length = 11 := hlen
  replace hel : es.length = 12 := by have : es.length = ks.length + 1 := hel; omega
  have hmb := midOld_bounds i
  set mid := midOld i with hmid
  have hne : (es.set i l).drop (mid + 1) ≠ [] := fun h0 => by
    have := congrArg List.length h0
    simp only [List.length_drop, List.length_set, List.length_nil] at this
    omega
  have hk' : mid + 1 + J < (es.set i l).length := by
    have : J < ((es.set i l).drop (mid + 1)).length := hJl
    simp only [List.length_drop] at this
    omega
  have hch : (hR0 (g' 130) (.mk a ks es) i l).edges[J] = (es.set i l)[mid + 1 + J] := List.getElem_drop ..
  -- a byte of the child's link words: of the parent's blocks, in the child
  have hcnw := hso.2 _ (child_mem hk' (own_blk _) (a := a) (ks := ks))
  have hinW : ∀ q, InW cA [(0, 8), (536, 2)] q → InRegions ((es.set i l)[mid + 1 + J]).blocks q := fun q hq => by
    rw [hcA, hch] at hq
    exact inW_child hcnw hq
  have hscr : ∀ q, scratchRet m0 S q → ¬InRegions (Node.mk a ks (es.set i l)).blocks q ∧ ¬InRange (g' 130) 640 q :=
    fun q h => ⟨fun h' => (hoff q (.inl h')).1 h,
      fun h' => (worldM_byte hpre hS hk0 hWM (.inr ⟨_, hbb, h'⟩)).2.2 h⟩
  have hLk' := link_step hLk hbo hJl (hcA ▸ hp) (hcA ▸ hj) hs fun q hq =>
    (hR q hq).imp (fun h h' => (hR0_in hne h').elim (hscr q h).2 (hscr q h).1) fun h => hcA ▸ h
  have hL' : NodeAt d'.dmem ((g' 103).toNat + 1) (parOf cx) (hL0 (.mk a ks es) i l) :=
    Clone.nodeAt_congr _ hL fun q hq => hs q fun hr => by
      have hq' := not_not.mp hq
      rcases hR q hr with h | h
      · have hsz : Node.size (es.set i l) = 640 := size_ne (fun h0 => by rw [h0] at hk'; simp at hk')
        rcases take_in (a := a) (ks := ks) (es := es.set i l) (m := mid) (n := mid + 1) (by omega)
          (fun h0 => by rw [h0] at hk'; simp at hk') hq' with ⟨h1, -⟩ | ⟨x, hx, hr'⟩
        · exact (hscr q h).1 ⟨_, own_blk (Node.mk a ks (es.set i l)), by
            show InRange a (Node.size (es.set i l)) q
            rw [hsz]; exact h1⟩
        · have hx' : x ∈ (Node.mk a ks (es.set i l)).blocks := by
            rw [Clone.blocks_mk]; exact List.mem_cons_of_mem _ ((rest_take ks (es.set i l) _ _).subset hx)
          exact (hscr q h).1 ⟨x, hx', hr'⟩
      · exact take_child_out hso (m := mid) (n := mid + 1) (by omega) hk' (by omega) (hinW q h) hq'
  refine psp_of hpre hS hU (fun j hj => hg j (.inl hj)) (by rw [hg 131 (.inr (.inl rfl))]) h130
    ⟨g100, g101, g102, hK, hlen, g111, hSI⟩ (hk1.trans hk) hdf ((hs1.trans hs).mono fun q hq => ?_)
    ⟨by rw [hg 103 (.inl (.inr (.inl ⟨by omega, by omega⟩)))]; exact hL',
      by rw [hg 103 (.inl (.inr (.inl ⟨by omega, by omega⟩))), hg 130 (.inl (.inr (.inr (.inl rfl))))]; exact hLk',
      ⟨hm, by rw [hg 137 (by unfold NewG SpG UpG; omega)]; exact e137,
        by rw [hg 134 (by unfold NewG SpG UpG; omega)]; exact e134,
        by rw [hg 140 (by unfold NewG SpG UpG; omega)]; exact e140⟩,
      ⟨hm', by
        rw [hg 143 (by unfold NewG SpG UpG; omega), hg 144 (by unfold NewG SpG UpG; omega),
          hg 145 (by unfold NewG SpG UpG; omega)]
        exact hv⟩, by rw [hg 141 (by unfold NewG SpG UpG; omega)]; exact g141,
      by rw [hg 130 (.inl (.inr (.inr (.inl rfl))))]; exact hRl, hE'⟩
  rcases hq with h | h
  · exact h
  · rcases hR q h with h' | h'
    · exact .inl h'
    · exact .inr (.inr (.inl (.inr (kids_of hk' (hinW q h')))))

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
