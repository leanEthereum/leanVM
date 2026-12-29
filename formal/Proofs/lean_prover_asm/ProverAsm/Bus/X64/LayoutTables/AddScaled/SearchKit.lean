module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.World
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Scan
public import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `Form::add_scaled`: the search's kit

The search only reads: its leaves write nothing, so memory and the world stay (`mem_same`,
`search_congr`). Its regions are ranges of `self`'s tree's blocks (`blocks_plug`: a subtree's blocks
are its tree's), new at an edge (`fresh_world`). A node's words: its length, a key's buffer and
length, an edge (`node_len`, `node_key`, `node_edge`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (load_usize base_of)

set_option Elab.async false

@[expose] public section

theorem off_add (a : BitVec 64) (x y : Nat) : off (off a x) y = off a (x + y) := by
  simp only [off, BitVec.add_assoc, BitVec.ofNat_add]

/-! ## The tree -/

/-- **A subtree's blocks are its tree's.** -/
theorem blocks_plug : ∀ (ctx : Path) (n : Node), PathOk ctx → ∀ b ∈ n.blocks, b ∈ (plug ctx n).blocks
  | [], _, _, _, hb => hb
  | (.mk a ks es, i) :: ctx, n, hok, b, hb => by
    have hi : i < es.length := (hok _ List.mem_cons_self).2
    refine blocks_plug ctx _ (fun q hq => hok q (List.mem_cons_of_mem _ hq)) b ?_
    show b ∈ (Node.mk a ks (es.set i n)).blocks
    rw [Clone.blocks_mk]
    refine List.mem_append_right _ (List.mem_flatten.mpr ⟨n.blocks, List.mem_map.mpr ⟨n, ?_, rfl⟩, hb⟩)
    exact List.mem_iff_getElem.mpr ⟨i, by simpa using hi, by simp⟩

/-- A node's own block and its keys' buffers' are its blocks. -/
theorem node_blocks {a : BitVec 64} {ks : List KV} {es : List Node} :
    (a, Node.size es) ∈ (Node.mk a ks es).blocks ∧
      ∀ i (hi : i < ks.length), ks[i].1.cap ≠ 0 → (ks[i].1.ptr, 8 * ks[i].1.cap) ∈ (Node.mk a ks es).blocks := by
  refine ⟨by rw [Clone.blocks_mk]; exact List.mem_cons_self, fun i hi hc => ?_⟩
  rw [Clone.blocks_mk]
  refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, ?_⟩))
  simp [Buf.block, hc]

/-- A child's blocks are its parent's. -/
theorem child_blocks {a : BitVec 64} {ks : List KV} {es : List Node} {j : Nat} (hj : j < es.length)
    {b : BitVec 64 × Nat} (hb : b ∈ es[j].blocks) : b ∈ (Node.mk a ks es).blocks := by
  rw [Clone.blocks_mk]
  exact List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩, hb⟩)

/-- A node's size: at least a leaf's. -/
theorem size_ge (es : List Node) : 544 ≤ Node.size es := by unfold Node.size; split <;> omega

/-- **A node in memory has its shape.** -/
theorem shape_of_nodeAt {d : DataMem} : ∀ {h : Nat} {par : Option (BitVec 64 × Nat)} {n : Node},
    NodeAt d h par n → Shape h n
  | h, par, .mk a ks es, hn => by
    rw [NodeAt.eq_def] at hn
    refine shape_mk.mpr ⟨hn.1, hn.2.2.2.2.1, fun hp => ⟨(hn.2.2.2.2.2 hp).1, fun c hc => ?_⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    exact shape_of_nodeAt ((hn.2.2.2.2.2 hp).2 j hj).2
termination_by _ _ n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem hj)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-! ## Memory a leaf does not write -/

/-- **A leaf that writes nothing** leaves memory as it was. -/
theorem mem_same [Kraken.Labels] {env : Env} {Sy : SState} {d' : MachineData} (hm : Match env Sy d')
    (hwf : env.WFRo) (hw : writesWithin Sy [] = true) : d'.dmem = env.mem0 :=
  Std.ExtHashMap.ext_getElem? fun p => by
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact (hm.sameOutside_within hwf hw) p fun ⟨q, hq, _⟩ => by cases hq

section
variable [Host] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {f g : FormRs}
  {tf tg : Option Node}

/-- **The search's facts in the same memory**, the ghosts it reads (22 to 30) the same. -/
theorem search_congr {t : Node} {h k : Nat} {kb : Buf} {m : List Nat} {c : E} {T : Node} {H : Nat}
    {ctx : Path} {nd : Node} {hl : Nat} {g' g'' : Nat → BitVec 64} {d d' : MachineData}
    (hs : Search rt σ0 m0 f g tf tg t h k kb m c T H ctx nd hl g' d) (hmem : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) (hg : ∀ j, 22 ≤ j → j ≤ 30 → g'' j = g' j) :
    Search rt σ0 m0 f g tf tg t h k kb m c T H ctx nd hl g'' d' := by
  obtain ⟨σ, xs, ⟨hO, hk, hgk, hus, hlim, hfr, h22⟩, hW, ⟨h29, hcw, hxs, h8, ha⟩, hSp, hH, hA, hlen, hPS,
    hn, h30⟩ := hs
  have hk' : Kept d.dmem d'.dmem := fun a h => by rw [hmem]; exact h
  have hsame : SameOutside d.dmem d'.dmem fun _ => False := fun a _ => by rw [hmem]
  have e := fun j (h1 : 22 ≤ j) (h2 : j ≤ 30) => hg j h1 h2
  have hG : Got m0 g tg t h k kb m c g'' := by
    refine ⟨hO, hk, hgk, hus, ?_, ?_, ?_⟩
    · rw [e 25 (by omega) (by omega), e 26 (by omega) (by omega), e 27 (by omega) (by omega)]; exact hlim
    · rw [e 23 (by omega) (by omega), e 24 (by omega) (by omega)]; exact hfr
    · rw [e 22 (by omega) (by omega)]; exact h22
  have hCl : Clone m xs g'' d' := by
    rw [Clone, e 28 (by omega) (by omega), e 29 (by omega) (by omega), hmem]
    exact ⟨h29, hcw, hxs, h8, ha⟩
  have hW' := world_frame hW hk' hsame (HoleKept.of_sameOutside hsame fun _ h => h.elim) (fun _ h => h.elim)
    (fun _ _ _ _ h => h) (by rw [hdf]; exact hW.2.1)
  refine ⟨σ, xs, hG, hW', hCl, fun b hb => (hSp b hb).kept hk', ?_, hA, hlen, hPS, ?_, ?_⟩
  · rw [hmem]; exact hH
  · rw [hmem]; exact hn
  · rw [e 30 (by omega) (by omega)]; exact h30

end

/-! ## Regions of the world, new at an edge -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {σ : RtState} {fc : FormRs} {n : Option Node} {xs : List (BitVec 64 × Nat)}
  {d : MachineData}

/-- A byte of the world's blocks (`WorldM`'s) is not `self`'s. -/
theorem worldM_not_self (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {bl : List (BitVec 64 × Nat)}
    (hW : WorldM rt σ0 m0 tf σ bl d) {a : BitVec 64} (ha : InRegions bl a) :
    ¬InRange (reg m0 .rdi) 24 a := fun hself => by
  have hC := ctx hpre hS
  obtain ⟨hnw, hd, -⟩ := pre_apart hpre
  obtain ⟨b, hb, i, hi, rfl⟩ := InRegions.cases ha
  rcases hW.2.2.2.1 b hb with htf | hnb
  · have hap := hd b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ htf)))
    exact not_inRange_of_apart (blk_ok hpre (List.mem_append_left _ htf)).2.2.1 (hnw _ List.mem_cons_self)
      (apart_symm hap) hi hself
  · obtain ⟨hm, ho, -⟩ := hC.xs _ ⟨_, List.mem_cons_self, hself⟩
    rcases (hnb.2.2 i hi).1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- A byte of the world's blocks is not `self`'s. -/
theorem world_not_self (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hW : World rt σ0 m0 tf σ fc n xs d) {a : BitVec 64} (ha : InRegions (formBlocks n ++ xs) a) :
    ¬InRange (reg m0 .rdi) 24 a :=
  worldM_not_self hpre hS (world_m hW) ha

/-- **Ranges of the world's blocks, new at a cut** `B` whose regions from `p` on they are (born,
read-only), and whose regions not read-only are the frame and `self`. -/
theorem fresh_world (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hW : World rt σ0 m0 tf σ fc n xs d) {B : Cut2} (hc : Std0 B = true) {gB : Nat → BitVec 64}
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi) {p : Nat}
    (hnro : ∀ r, r < B.rs.length → r ∉ B.ro → r = 0 ∨ r = 5)
    (hreg : ∀ r, p ≤ r → ∀ b sz, (B.regions gB)[r]? = some (b, sz) → r ∈ B.ro ∧ r ∈ B.born ∧ 0 < sz ∧
      ∃ t ∈ formBlocks n ++ xs, ∃ o, o + sz ≤ t.2 ∧ b = t.1 + BitVec.ofNat 64 o) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) B gB p := by
  have hC := ctx hpre hS
  intro r hr b sz hb
  obtain ⟨hro, hborn, hn, t, ht, o, hos, rfl⟩ := hreg r hr b sz hb
  have hnw := world_nowrap hpre hW ht
  unfold NoWrap at hnw
  have hbyte : ∀ i < sz, InRegions (formBlocks n ++ xs) (t.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi => ⟨t, ht, by rw [addr_add]; exact Clone.inRange_add (by omega)⟩
  have hby := fun i (hi : i < sz) => world_byte hpre hS hk0 hW (.inr (hbyte i hi))
  refine ⟨fun i hi => (hby i hi).1, by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun r2 b2 n2 hne hb2 hro2 => ?_, fun h => absurd hborn h, fun _ i hi => ?_⟩
  · have hr2 := hnro r2 (regions_lt (B := B.toCut) hb2) (hro2.resolve_left (not_not.mpr hro))
    rw [Cut.regions_get] at hb2
    rcases hr2 with rfl | rfl
    · rw [rs_get hc (by decide)] at hb2
      simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      refine apart_of_sep (Q := fun a => ¬scratchRet m0 S a) hn (by omega) (fun i hi => (hby i hi).2.2)
        fun j hj h => h ?_
      rw [h17]
      exact frame_stack hC (frame_in hC hj).1 (frame_in hC hj).2
    · rw [rs_get hc (by decide)] at hb2
      simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      refine apart_of_sep (Q := fun a => ¬InRange (reg m0 .rdi) 24 a) hn (by omega)
        (fun i hi => world_not_self hpre hS hW (hbyte i hi)) fun j hj h => h ?_
      rw [h5]
      exact Clone.inRange_add hj
  · rw [addr_add]
    rcases hW.2.2.2.2.2.1 t ht with htf | hnb
    · exact .inl (.inr (.inr ⟨t, List.mem_cons_of_mem _ htf, Clone.inRange_add (by omega)⟩))
    · rcases (hnb.2.2 (o + i) (by omega)).1 with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

end

/-! ## A node's words -/

section
variable [Kraken.Labels] {env : Env} {d : DataMem} {hl : Nat} {par : Option (BitVec 64 × Nat)}
  {a : BitVec 64} {ks : List KV} {es : List Node}

/-- **A node's length**, its word at `538`. -/
theorem node_len (hn : NodeAt d hl par (.mk a ks es)) (hb : env.base 6 = a) (hd : env.mem0 = d) :
    env.load 6 538 2 = BitVec.ofNat 64 ks.length := by
  rw [NodeAt.eq_def] at hn
  refine ProverAsm.Bus.X64.LayoutOf.DyingNext.load_word (by decide) (by rw [hb, hd]; exact hn.2.1) ?_
  have := hn.1
  show ks.length < 2 ^ 16
  omega

/-- **Key `i`'s buffer and length**, its words at `16 + 24 i` and `24 + 24 i`. -/
theorem node_key (hn : NodeAt d hl par (.mk a ks es)) (hb : env.base 6 = a) (hd : env.mem0 = d) {i : Nat}
    (hi : i < ks.length) :
    env.load 6 (16 + 24 * i) 8 = ks[i].1.ptr ∧ env.load 6 (24 + 24 * i) 8 = BitVec.ofNat 64 ks[i].2.1.length ∧
      ks[i].2.1.length ≤ ks[i].1.cap ∧ ks[i].1.cap < 2 ^ 63 ∧ ks[i].1.ptr ≠ 0 ∧
      ∀ j (hj : j < ks[i].2.1.length), UsizeAt d (off ks[i].1.ptr (8 * j)) ks[i].2.1[j] := by
  rw [NodeAt.eq_def] at hn
  obtain ⟨⟨-, u8, u16, hle, h63, hp0, -⟩, hw⟩ := (hn.2.2.2.1 i hi).1
  rw [off_add, show 8 + 24 * i + 8 = 16 + 24 * i by omega] at u8
  rw [off_add, show 8 + 24 * i + 16 = 24 + 24 * i by omega] at u16
  refine ⟨?_, load_usize (by rw [hb, hd]; exact u16), hle, h63, hp0, hw⟩
  rw [load_usize (by rw [hb, hd]; exact u8), BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Edge `j`**, its word at `544 + 8 j`, and the child there. -/
theorem node_edge (hn : NodeAt d hl par (.mk a ks es)) (hb : env.base 6 = a) (hd : env.mem0 = d)
    (hp : 0 < hl) {j : Nat} (hj : j < es.length) :
    env.load 6 (544 + 8 * j) 8 = es[j].addr ∧ es.length = ks.length + 1 ∧
      NodeAt d (hl - 1) (some (a, j)) es[j] := by
  rw [NodeAt.eq_def] at hn
  obtain ⟨hlen, hc⟩ := hn.2.2.2.2.2 hp
  obtain ⟨u, hc⟩ := hc j hj
  refine ⟨?_, hlen, hc⟩
  rw [load_usize (by rw [hb, hd]; exact u), BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
