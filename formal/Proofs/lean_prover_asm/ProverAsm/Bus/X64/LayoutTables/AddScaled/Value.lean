module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Ret
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Hit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Plug
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the value's update

`E` adds limb by limb by XOR (`add_limb`). A node whose value `i` alone changes in memory holds the node
with the new value (`nodeAt_setVal`), and the tree holds it below the same parents (`nodeAt_plug`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutTables.Clone (blocks_mk usizeAt_congr wordAt_congr usizesAt_congr
  esAt_congr nodeAt_congr BlocksOk)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- **`E` adds limb by limb by XOR.** -/
theorem add_limb (x y : E) (j : Fin 3) : ((x + y).limb j).lane = (x.limb j).lane ^^^ (y.limb j).lane := by
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-! ## A value in memory -/

/-- **A node whose value `i` alone changes** holds the node with its new value `v`. -/
theorem nodeAt_setVal {d d' : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64}
    {ks : List KV} {es : List Node} {i : Nat} (hi : i < ks.length) (hn : NodeAt d h par (.mk a ks es))
    (hok : BlocksOk (Node.mk a ks es).blocks) {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ p, R p → InRegions (Node.mk a ks es).blocks p → InRange (off a (272 + 24 * i)) 24 p) {v : E}
    (hv : EsAt d' (off a (272 + 24 * i)) [v]) :
    NodeAt d' h par ((Node.mk a ks es).setKey i (ks[i].1, ks[i].2.1, v)) := by
  have hbl := blocks_mk a ks es
  rw [hbl] at hok hR
  have hnw : NoWrap a (Node.size es) := hok.2 _ List.mem_cons_self
  have hsz : 544 ≤ Node.size es := by unfold Node.size; split <;> omega
  rw [NodeAt.eq_def] at hn
  obtain ⟨hl, hlen, hpar, hkv, h0, hpos⟩ := hn
  unfold NoWrap at hnw
  have hoff : ∀ o, o < Node.size es → (off a o).toNat = a.toNat + o := fun o ho => by
    rw [off, toNat_add_ofNat _ _ (by omega)]
  -- a changed byte of the node's blocks is the value's
  have hRin : ∀ p, R p → InRegions ((a, Node.size es) :: ks.flatMap (·.1.block 8) ++
      (es.map Node.blocks).flatten) p → a.toNat + 272 + 24 * i ≤ p.toNat ∧ p.toNat < a.toNat + 296 + 24 * i :=
    fun p hp hb => by
      have := hR p hp hb
      rw [inRange_iff (by rw [hoff _ (by omega)]; omega), hoff _ (by omega)] at this
      omega
  have hown : ∀ o, o < Node.size es → InRegions ((a, Node.size es) :: ks.flatMap (·.1.block 8) ++
      (es.map Node.blocks).flatten) (off a o) := fun o ho =>
    ⟨_, List.mem_cons_self, by simpa [off] using Clone.inRange_add (a := a) ho⟩
  -- bytes of the node off the value
  have hin' : ∀ o w, o + w ≤ Node.size es → (o + w ≤ 272 + 24 * i ∨ 296 + 24 * i ≤ o) →
      ∀ j < w, ¬R (off a o + BitVec.ofNat 64 j) := fun o w hw hd j hj hr => by
    have := hRin _ hr (by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hown (o + j) (by omega))
    rw [toNat_add_ofNat _ _ (by rw [hoff _ (by omega)]; omega), hoff _ (by omega)] at this
    omega
  -- bytes of the other blocks
  have hother : ∀ b ∈ ks.flatMap (·.1.block 8) ++ (es.map Node.blocks).flatten, ∀ p, InRange b.1 b.2 p → ¬R p :=
    fun b hb p hp hr => by
      have hap := (List.pairwise_cons.mp hok.1).1 b hb
      have hRp := hRin p hr ⟨b, List.mem_cons_of_mem _ hb, hp⟩
      refine not_apart_of (a := a) (n := Node.size es) (p := p) ?_ hp (by unfold NoWrap; omega)
        (hok.2 b (List.mem_cons_of_mem _ hb)) hap
      rw [inRange_iff (by omega)]
      omega
  have hi11 : i < 11 := by omega
  simp only [Node.setKey]
  rw [NodeAt.eq_def]
  dsimp only
  have hset : (ks.set i (ks[i].1, ks[i].2.1, v)).length = ks.length := List.length_set ..
  refine ⟨by rw [hset]; exact hl, by rw [hset]; exact wordAt_congr hs hlen (hin' 538 2 (by omega) (by omega)),
    ?_, fun j hj => ?_, h0, fun hp => ⟨by rw [hset]; exact (hpos hp).1, fun j hj => ?_⟩⟩
  · cases par with
    | none => exact usizeAt_congr hs hpar fun j hj => by simpa [off] using hin' 0 8 (by omega) (by omega) j hj
    | some q => exact ⟨usizeAt_congr hs hpar.1 fun j hj => by simpa [off] using hin' 0 8 (by omega) (by omega) j hj,
        wordAt_congr hs hpar.2 (hin' 536 2 (by omega) (by omega))⟩
  · rw [hset] at hj
    have hj11 : j < 11 := by omega
    have hkey : UsizesAt d' (off a (8 + 24 * j)) ks[j].1 ks[j].2.1 := by
      refine usizesAt_congr hs (hkv j hj).1 (hin' (8 + 24 * j) 24 (by omega) (.inl (by omega))) fun u hu hc => ?_
      have hcap : ks[j].1.cap ≠ 0 := by have := (hkv j hj).1.1.2.2.2.1; omega
      refine hother (ks[j].1.ptr, 8 * ks[j].1.cap) (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨_, List.getElem_mem hj, by simp [Buf.block, hcap]⟩)) _ (Clone.inRange_add ?_) hc
      have := (hkv j hj).1.1.2.2.2.1
      omega
    by_cases hji : j = i
    · subst hji
      simp only [List.getElem_set_self]
      exact ⟨hkey, hv⟩
    · have he : (ks.set i (ks[i].1, ks[i].2.1, v))[j]'(by rw [hset]; exact hj) = ks[j] := by
        simp [Ne.symm hji]
      rw [he]
      exact ⟨hkey, esAt_congr hs (hkv j hj).2 fun t ht => by
        have := hin' (272 + 24 * j) 24 (by omega) (by omega) t ht
        exact this⟩
  · obtain ⟨hw, hc⟩ := (hpos hp).2 j hj
    have hes := (hpos hp).1
    refine ⟨usizeAt_congr hs hw fun t ht => hin' (544 + 8 * j) 8 (by
      have : es ≠ [] := fun he => by simp [he] at hj
      have h640 : Node.size es = 640 := by simp [Node.size, this]
      omega) (.inr (by omega)) t ht, nodeAt_congr (h - 1) hc fun p hp' => hs p fun hr => hp' fun ⟨b, hb, hin⟩ =>
        hother b (List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem hj), hb⟩))
          p hin hr⟩

/-! ## The tree with a value changed -/

theorem length_weave {α : Type} : ∀ (cs : List (List α)) (ks : List α),
    (Node.weave cs ks).length = (cs.map List.length).sum + ks.length
  | c :: cs, k :: ks => by
    simp only [Node.weave, List.length_append, List.length_cons, length_weave cs ks, List.map_cons,
      List.sum_cons]
    omega
  | [], ks => by simp [Node.weave]
  | _ :: _, [] => by simp [Node.weave, List.length_flatten]

open ProverAsm.Bus.X64.LayoutOf.DyingNext (entries_mk) in
theorem setEdge_len (p : Node) (j : Nat) {n n' : Node} (h : n'.entries.length = n.entries.length) :
    (p.setEdge j n').entries.length = (p.setEdge j n).entries.length := by
  obtain ⟨a, ks, es⟩ := p
  simp only [Node.setEdge, entries_mk, length_weave, List.map_set, h]

theorem plug_len : ∀ (ctx : Path) {n n' : Node}, n'.entries.length = n.entries.length →
    (plug ctx n').entries.length = (plug ctx n).entries.length
  | [], _, _, h => h
  | (p, j) :: ctx, _, _, h => plug_len ctx (setEdge_len p j h)

open ProverAsm.Bus.X64.LayoutOf.DyingNext (entries_mk) in
theorem setKey_len (n : Node) (i : Nat) (kv : KV) : (n.setKey i kv).entries.length = n.entries.length := by
  obtain ⟨a, ks, es⟩ := n
  simp only [Node.setKey, entries_mk, length_weave, List.length_map, List.length_set]

theorem setEdge_blocks (p : Node) (j : Nat) {n n' : Node} (h : n'.blocks = n.blocks) :
    (p.setEdge j n').blocks = (p.setEdge j n).blocks := by
  obtain ⟨a, ks, es⟩ := p
  simp only [Node.setEdge, blocks_mk, size_set, List.map_set, h]

theorem plug_blocks : ∀ (ctx : Path) {n n' : Node}, n'.blocks = n.blocks → (plug ctx n').blocks = (plug ctx n).blocks
  | [], _, _, h => h
  | (p, j) :: ctx, _, _, h => plug_blocks ctx (setEdge_blocks p j h)

theorem flatMap_set_same {α β : Type} (f : α → List β) (y : α) : ∀ (l : List α) (i : Nat) (hi : i < l.length),
    f y = f l[i] → (l.set i y).flatMap f = l.flatMap f
  | [], _, hi, _ => by simp at hi
  | x :: xs, 0, _, hy => by simp only [List.set_cons_zero, List.flatMap_cons, List.getElem_cons_zero] at hy ⊢; rw [hy]
  | x :: xs, i + 1, hi, hy => by
    simp only [List.set_cons_succ, List.flatMap_cons, List.getElem_cons_succ] at hy ⊢
    rw [flatMap_set_same f y xs i (by simpa using hi) hy]

theorem setKey_blocks (a : BitVec 64) (ks : List KV) (es : List Node) {i : Nat} (hi : i < ks.length)
    (x : List Nat × E) : ((Node.mk a ks es).setKey i (ks[i].1, x)).blocks = (Node.mk a ks es).blocks := by
  simp only [Node.setKey, blocks_mk]
  rw [flatMap_set_same (fun x : KV => x.1.block 8) (ks[i].1, x) ks i hi rfl]

/-- **A tree's height is its shape's.** -/
theorem shape_unique : ∀ {h h' : Nat} {n : Node}, Shape h n → Shape h' n → h = h'
  | h, h', .mk a ks es, hs, hs' => by
    obtain ⟨-, z, p⟩ := shape_mk.mp hs
    obtain ⟨-, z', p'⟩ := shape_mk.mp hs'
    by_cases he : es = []
    · subst he
      have h0 : h = 0 := Classical.byContradiction fun h0 => by have := (p (by omega)).1; simp at this
      have h0' : h' = 0 := Classical.byContradiction fun h0 => by have := (p' (by omega)).1; simp at this
      omega
    · have hp : 0 < h := Nat.pos_of_ne_zero fun h0 => he (z h0)
      have hp' : 0 < h' := Nat.pos_of_ne_zero fun h0 => he (z' h0)
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil es he
      have := shape_unique ((p hp).2 c hc) ((p' hp').2 c hc)
      omega
termination_by _ _ n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem hc) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- A range `w` bytes from `o` of `a` lies in the `n` bytes from `a`. -/
theorem inRange_shift {a p : BitVec 64} {o w n : Nat} (h : InRange (off a o) w p) (hn : o + w ≤ n)
    (hs : n < 2 ^ 64) : InRange a n p := by
  unfold InRange off at *
  have he : p - a = (p - (a + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o := by bv_omega
  rw [he, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o) (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {σ : RtState} {d d' : MachineData}

/-- **A byte of the world's tree**: none of the runtime's, not `self`'s, no GOT slot's. -/
theorem tree_byte (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    {fc : FormRs} {n : Option Node} (hW : World rt σ0 m0 tf σ fc n [] d) {p : BitVec 64}
    (hp : InRegions (formBlocks n) p) :
    ¬σ.own p ∧ ¬InRange (reg m0 .rdi) 24 p ∧ ∀ l ∈ runtimeSyms, ∀ j < 8, p ≠ gotAddr l + BitVec.ofNat 64 j := by
  have hC := ctx hpre hS
  obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases hp
  have hb' : b ∈ formBlocks n ++ [] := List.mem_append_left _ hb
  refine ⟨(world_byte hpre hS hk0 hW (.inr ⟨b, hb', Clone.inRange_add hi⟩)).2.1, fun hself => ?_,
    fun l hl j hj he => ?_⟩
  · obtain ⟨hm, ho, -⟩ := hC.xs _ ⟨_, List.mem_cons_self, hself⟩
    rcases hW.2.2.2.2.2.1 b hb' with ht | hnb
    · obtain ⟨hnw, hd, -⟩ := pre_apart hpre
      have hap := hd b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ht)))
      exact not_apart_of hself (Clone.inRange_add hi) (hnw _ List.mem_cons_self)
        (blk_ok hpre (List.mem_append_left _ ht)).2.2.1 hap
    · rcases (hnb.2.2 i hi).1 with h | h
      · exact ho h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · obtain ⟨r, -, hσ⟩ := hW.2.2.2.2.1
    have hl' : b ∈ σ.live := hσ.mem_iff.mpr (List.mem_append_left _ hb')
    exact hW.1.1.2.2.2.1 b hl' l hl j hj (by rw [← he]; exact Clone.inRange_add hi)

/-- **A frame byte**: none of the runtime's, not `self`'s, of no block of the world, no GOT slot's. -/
theorem frame_free (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {fc : FormRs} {n : Option Node}
    {xs : List (BitVec 64 × Nat)} (hW : World rt σ0 m0 tf σ fc n xs d) {p : BitVec 64}
    (h1 : (rspOf m0).toNat - 368 ≤ p.toNat) (h2 : p.toNat < (rspOf m0).toNat + 8) :
    ¬σ.own p ∧ ¬InRange (reg m0 .rdi) 24 p ∧ ¬InRegions (formBlocks n) p ∧
      ∀ l ∈ runtimeSyms, ∀ j < 8, p ≠ gotAddr l + BitVec.ofNat 64 j := by
  have hC := ctx hpre hS
  obtain ⟨hm, ho, hout⟩ := frame_ok hC h1 h2
  refine ⟨frame_not_own hC hW.1 h1 h2, fun h => hout (.inr (.inr ⟨_, List.mem_cons_self, h⟩)), fun h => ?_,
    fun l hl j hj he => hC.pre.2.2.2.2.2 l hl j hj (by rw [← he]; exact frame_stack hC h1 h2)⟩
  obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases h
  rcases hW.2.2.2.2.2.1 b (List.mem_append_left _ hb) with ht | hnb
  · exact hout (.inr (.inr ⟨b, List.mem_cons_of_mem _ ht, Clone.inRange_add hi⟩))
  · rcases (hnb.2.2 i hi).1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **The node the search reached**, in memory below its parents. -/
theorem hit_node {fc : FormRs} {T nd : Node} {ctx : Path} {hl : Nat} {xs : List (BitVec 64 × Nat)}
    (hW : World rt σ0 m0 tf σ fc (some T) xs d) (hplug : plug ctx nd = T) (hPS : PathShape hl ctx)
    (hsh : Shape hl nd) : NodeAt d.dmem hl (parOf ctx) nd := by
  obtain ⟨-, -, ⟨H, -, -, -, hnT, -⟩, -⟩ := hW
  have hH : H = hl + ctx.length :=
    shape_unique (shape_of_nodeAt hnT) (by rw [← hplug]; exact plug_shape hPS hsh)
  rw [hH, ← hplug] at hnT
  exact nodeAt_sub ctx hPS.ok hnT

/-- **The world with the value `i` of a node of its tree changed**, and memory off the tree, `self`
and the runtime's (the frame) changed. -/
theorem world_setVal (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    {fc fc' : FormRs} {T : Node} {ctx : Path} {a : BitVec 64} {ks : List KV} {es : List Node} {hl i : Nat}
    (hi : i < ks.length) {x : List Nat × E} (hx : x.1 = ks[i].2.1)
    (hW : World rt σ0 m0 tf σ fc (some T) [] d) (hfc : fc.terms = T.entries)
    (hplug : plug ctx (.mk a ks es) = T) (hPS : PathShape hl ctx) (hsh : Shape hl (.mk a ks es))
    (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hh : HoleKept d d')
    (hR : ∀ p, R p → InRange (off a (272 + 24 * i)) 24 p ∨
      (¬σ.own p ∧ ¬InRange (reg m0 .rdi) 24 p ∧ ¬InRegions T.blocks p ∧
        ∀ l ∈ runtimeSyms, ∀ j < 8, p ≠ gotAddr l + BitVec.ofNat 64 j))
    (hv : EsAt d'.dmem (off a (272 + 24 * i)) [x.2]) (hdf : d'.df = false)
    (he : (plug ctx ((Node.mk a ks es).setKey i (ks[i].1, x))).entries = fc'.terms) (hso : fc'.Sorted) :
    World rt σ0 m0 tf σ fc' (some (plug ctx ((Node.mk a ks es).setKey i (ks[i].1, x)))) [] d' := by
  have hWc := hW
  obtain ⟨hrt, -, hfa, -, hsw, hnew, hpw, hht⟩ := hW
  obtain ⟨H, h0, h8, h16, hnT, hTe⟩ := hfa
  have hbt := fun p hp => tree_byte hpre hS hk0 hWc (n := some T) (p := p) hp
  have hbl := setKey_blocks a ks es hi x
  have hTb : (plug ctx ((Node.mk a ks es).setKey i (ks[i].1, x))).blocks = T.blocks := by
    rw [plug_blocks ctx hbl, hplug]
  have hpw' : T.blocks.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
    have : (formBlocks (some T)).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by simpa using hpw
    exact this
  have hok : BlocksOk T.blocks := ⟨hpw', fun b hb => world_nowrap hpre hWc (List.mem_append_left _ hb)⟩
  obtain ⟨Rst, hperm⟩ := blocks_plug_perm ctx hPS.ok
  have hpT := hperm (.mk a ks es)
  rw [hplug] at hpT
  have hndT : ∀ p, InRegions (Node.mk a ks es).blocks p → InRegions T.blocks p := fun p ⟨b, hb, h⟩ =>
    ⟨b, hpT.mem_iff.mpr (List.mem_append_left _ hb), h⟩
  have h11 : ks.length ≤ 11 := (shape_mk.mp hsh).1
  have hsz : 544 ≤ Node.size es ∧ Node.size es ≤ 640 := by unfold Node.size; split <;> omega
  have hvN : ∀ p, InRange (off a (272 + 24 * i)) 24 p → InRegions (Node.mk a ks es).blocks p := fun p hp =>
    ⟨(a, Node.size es), by rw [blocks_mk]; exact List.mem_cons_self, inRange_shift hp (by omega) (by omega)⟩
  have hvT := fun p hp => hndT p (hvN p hp)
  -- the height
  have hH : H = hl + ctx.length :=
    shape_unique (shape_of_nodeAt hnT) (by rw [← hplug]; exact plug_shape hPS hsh)
  rw [hH] at h8 hnT
  rw [← hplug] at hnT
  have hsub := nodeAt_sub ctx hPS.ok hnT
  have hbokN : BlocksOk (Node.mk a ks es).blocks := by
    have h2 := blocksOk_perm hpT hok
    exact ⟨(List.pairwise_append.mp h2.1).1, fun b hb => h2.2 b (List.mem_append_left _ hb)⟩
  have hxe : (ks[i].1, x) = (ks[i].1, ks[i].2.1, x.2) := by rw [← hx]
  have hn' := nodeAt_setVal hi hsub hbokN hs
    (fun p hp hin => (hR p hp).resolve_right fun h => h.2.2.1 (hndT p hin)) hv
  rw [← hxe] at hn'
  have hnT' := nodeAt_plug ctx hPS.ok hnT (by rw [hplug]; exact hok) hn' rfl hs fun p hp =>
    (hR p hp).elim (fun h => .inl (hvN p h)) fun h => .inr (by rw [hplug]; exact h.2.2.1)
  -- bytes of `self`
  have hself : ∀ o, o + 8 ≤ 24 → ∀ j < 8, ¬R (off (reg m0 .rdi) o + BitVec.ofNat 64 j) := fun o ho j hj hr =>
    (hR _ hr).elim (fun h => (hbt _ (hvT _ h)).2.1 (word_in ho hj)) fun h => h.2.1 (word_in ho hj)
  have hself0 : ∀ j < 8, ¬R (reg m0 .rdi + BitVec.ofNat 64 j) := fun j hj => by
    simpa [off] using hself 0 (by omega) j hj
  have hlen : fc'.terms.length = fc.terms.length := by
    rw [← he, plug_len ctx (setKey_len _ i _), hplug, hfc]
  have hHk : HeightsAt d.dmem (reg m0 .rdi) 1 0 → HeightsAt d'.dmem (reg m0 .rdi) 1 0 := ?_
  refine ⟨hrt.frame hs hk hh (fun p hp => (hR p hp).elim (fun h => (hbt _ (hvT _ h)).1) (·.1))
      (fun l hl j hj hr => (hR _ hr).elim
          (fun h => (hbt _ (hvT _ h)).2.2 l hl j hj rfl) fun h => h.2.2.2 l hl j hj rfl),
    hdf, ⟨hl + ctx.length, by
      rw [addr_plug ctx _ _ (show ((Node.mk a ks es).setKey i (ks[i].1, x)).addr = (Node.mk a ks es).addr from rfl),
        hplug]
      exact Clone.usizeAt_congr hs h0 hself0, Clone.usizeAt_congr hs h8 (hself 8 (by omega)),
      by rw [hlen]; exact Clone.usizeAt_congr hs h16 (hself 16 (by omega)), hnT', he⟩, hso,
    by show SwapLive σ0 σ _ ((plug ctx _).blocks ++ []); rw [hTb]; exact hsw,
    fun b hb => ?_, by show ((plug ctx _).blocks ++ []).Pairwise _; rw [hTb]; exact hpw,
    fun h0' => by rw [hlen]; exact (hht.1 h0').imp_left hHk,
    fun h0' => by rw [hlen]; exact ((hht.2.1 h0').imp_left hHk).imp_right (Or.imp_right fun h => nomatch h),
    fun ho => occupied_plug_congr (n := .mk a ks es) hPS.ok rfl (by simp [Node.setKey, Node.keys])
      (by rw [hplug]; exact hht.2.2 ho)⟩
  · have hb' : b ∈ formBlocks (some T) ++ [] := by
      have : b ∈ (plug ctx ((Node.mk a ks es).setKey i (ks[i].1, x))).blocks ++ [] := hb
      rw [hTb] at this; exact this
    exact (hnew b hb').imp id fun h => h.kept hk
  · intro h j hj
    obtain ⟨w, hw, hle⟩ := h j hj
    obtain rfl : j = 0 := by omega
    exact ⟨w, Clone.usizeAt_congr hs hw (hself 8 (by omega)), hle⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
