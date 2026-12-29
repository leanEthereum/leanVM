module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentLoop

/-!
# `Form::add_scaled`: the relink loops' state

`PLink J C` holds `insP` with its children from `J` on to relink. A loop's cut loads an edge or holds a child:
`plink_edges` gives `insP`'s edges in memory, `plink_child` a child's bytes, `plink_fresh` the cut's regions in
`insP`'s blocks; `plink_relink` takes a relink to `J + 1`, `plink_done` relinks the last child and ends at `v` with
the length one more (`fit_done`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk InW)

set_option Elab.async false

@[expose] public section

/-- A node's own block and a child's are apart. -/
theorem own_child_apart {a : BitVec 64} {ks : List KV} {es : List Node} (hbo : BlocksOk (Node.mk a ks es).blocks)
    {j : Nat} (hj : j < es.length) :
    Apart a (Node.size es) es[j].addr (Node.size es[j].edges) := by
  have hpw := hbo.1
  rw [Clone.blocks_mk] at hpw
  exact (List.pairwise_cons.mp hpw).1 _ (List.mem_append_right _
    (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem hj), own_blk _⟩))

/-- A child's block is its node's. -/
theorem child_blk {P : Node} {j : Nat} (hj : j < P.edges.length) :
    (P.edges[j].addr, Node.size P.edges[j].edges) ∈ P.blocks := by
  obtain ⟨a, ks, es⟩ := P
  exact child_mem hj (own_blk _)

/-- A range of an internal node's own 640 bytes is apart from a child's first 544. -/
theorem edges_child_apart {P : Node} (hbo : BlocksOk P.blocks) (hsz : Node.size P.edges = 640) {j : Nat}
    (hj : j < P.edges.length) {o n : Nat} (hon : o + n ≤ 640) (hn : 0 < n) :
    Apart (off P.addr o) n P.edges[j].addr 544 := by
  have h1 : Apart P.addr 640 P.edges[j].addr (Node.size P.edges[j].edges) := by
    obtain ⟨a, ks, es⟩ := P
    have := own_child_apart hbo hj
    rwa [show Node.size es = 640 from hsz] at this
  have hnw : NoWrap _ _ := hbo.2 _ (own_blk P)
  dsimp only at hnw
  rw [hsz] at hnw
  have := (Clone.size_le P.edges[j].edges).1
  unfold Apart at h1 ⊢
  unfold NoWrap at hnw
  rw [off, toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {J : Nat} {C : Node → Prop} {g' : Nat → BitVec 64} {d : MachineData}

/-- **`insP` in the relink loop**: its edges in memory, its blocks apart and the world's at the climb's
memory `d1`. -/
theorem plink_node (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hP : PLink rt S σ0 m0 f g tf tg J C g' d) :
    ∃ P : Node, C P ∧ P.addr = g' 100 ∧ P.edges.length = (g' 111).toNat + 2 ∧ J ≤ P.edges.length ∧
      (g' 110).toNat + 1 ≤ J ∧ BlocksOk P.blocks ∧ Node.size P.edges = 640 ∧
      (∀ j (hj : j < P.edges.length), UsizeAt d.dmem (off P.addr (544 + 8 * j)) P.edges[j].addr.toNat) ∧
      ∃ σ bl d1, WorldM rt σ0 m0 tf σ bl d1 ∧ KeptRel (rtRel σ0.own) m0.dmem d1.dmem ∧ Kept d1.dmem d.dmem ∧
        (∀ b ∈ P.blocks, b ∈ bl) := by
  obtain ⟨p, i, cx, l, kup, r, d1, hU, g100, g110, g111, hroom, hk, -, -, hL, hJ1, hJ2, hC⟩ := hP
  obtain ⟨hie, hel, -⟩ := up_head hU
  obtain ⟨σ, bl, hWM, hk0, hbo, hPbl, -⟩ := up_insP hpre hU
  obtain ⟨he, hk'⟩ := insP_len hel hie l kup r
  refine ⟨insP p i l kup r, hC, g100.symm, by rw [he, hk', g111], by omega, by omega, hbo, insP_size hie l kup r,
    ?_, σ, bl, d1, hWM, hk0, hk, hPbl⟩
  revert hL
  generalize insP p i l kup r = P
  obtain ⟨a, ks, es⟩ := P
  exact fun hL j hj => (hL.2.2.2.2.2 j hj).1

/-- **`PLink` with other ghosts** that agree on the ones it reads, in the same memory. -/
theorem plink_congr (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hP : PLink rt S σ0 m0 f g tf tg J C g' d) {C' : Node → Prop} (hC : ∀ P, C P → C' P) {g'' : Nat → BitVec 64}
    (hg : ∀ j, UpG j ∨ (100 ≤ j ∧ j ≤ 111) → g'' j = g' j) {d' : MachineData} (hd : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) : PLink rt S σ0 m0 f g tf tg J C' g'' d' := by
  obtain ⟨p, i, cx, l, kup, r, d1, hU, g100, g110, g111, hroom, hk, hdf0, hs, hL, hJ1, hJ2, hCP⟩ := hP
  have hgg : ∀ j, 100 ≤ j → j ≤ 111 → g'' j = g' j := fun j h1 h2 => hg j (.inr ⟨h1, h2⟩)
  refine ⟨p, i, cx, l, kup, r, d1, ?_, (hgg 100 le_rfl (by omega)).trans g100,
    by rw [hgg 110 (by omega) (by omega)]; exact g110, by rw [hgg 111 (by omega) le_rfl]; exact g111, hroom,
    by rw [hd]; exact hk, by rw [hdf]; exact hdf0, by rw [hd]; exact hs, ?_, hJ1, hJ2, hC _ hCP⟩
  · rw [hgg 103 (by omega) (by omega)]
    exact up_ws hpre hS hU (fun _ h => h) rfl (R := fun _ => False) (fun _ _ => rfl) (fun _ h => h.elim)
      fun j hj => hg j (.inl hj)
  · rw [hd, hgg 103 (by omega) (by omega)]; exact hL

/-- **A relink loop's cut's regions, new**: each in a block of `insP`. -/
theorem plink_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hP : PLink rt S σ0 m0 f g tf tg J C g' d) {B : Cut2} (hc : Std0 B = true) {gB : Nat → BitVec 64}
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove")
    (hreg : ∀ P : Node, C P → P.addr = g' 100 → BlocksOk P.blocks → Node.size P.edges = 640 →
      (∀ r, 6 ≤ r → ∀ b sz, (B.regions gB)[r]? = some (b, sz) → r ∈ B.born ∧ 0 < sz ∧
        ∃ t ∈ P.blocks, ∃ o, o + sz ≤ t.2 ∧ b = t.1 + BitVec.ofNat 64 o) ∧
      (∀ r r2, 6 ≤ r → 6 ≤ r2 → r ≠ r2 → ∀ b sz b2 sz2, (B.regions gB)[r]? = some (b, sz) →
        (B.regions gB)[r2]? = some (b2, sz2) → Apart b sz b2 sz2)) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) B gB 6 := by
  obtain ⟨P, hC, hPa, -, -, -, hbo, hsz, -, σ, bl, d1, hWM, hk0, hk, hPbl⟩ := plink_node hpre hP
  obtain ⟨h1, h2⟩ := hreg P hC hPa hbo hsz
  refine fresh2_kept (fresh_worldM_rw hpre hS hk0 hWM hc h17 h5 hgot (fun r hr b sz hb => ?_) h2) hk
  obtain ⟨a1, a2, t, ht, o, ho, hb'⟩ := h1 r hr b sz hb
  exact ⟨a1, a2, t, hPbl t ht, o, ho, hb'⟩

/-- **Child `J` relinked**: its parent link `(insP, J)` written, memory changed only there and on the stack. -/
theorem plink_relink (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hP : PLink rt S σ0 m0 f g tf tg J C g' d) {cA : BitVec 64}
    (hC : ∀ P, C P → ∃ h : J < P.edges.length, cA = P.edges[J].addr) {d' : MachineData}
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → scratchRet m0 S q ∨ InW cA [(0, 8), (536, 2)] q)
    (hp : UsizeAt d'.dmem cA (g' 100).toNat) (hj : WordAt d'.dmem (off cA 536) 2 J) {C' : Node → Prop}
    (hC' : ∀ P, C P → C' P) {g'' : Nat → BitVec 64} (hg : ∀ j, UpG j ∨ (100 ≤ j ∧ j ≤ 111) → g'' j = g' j) :
    PLink rt S σ0 m0 f g tf tg (J + 1) C' g'' d' := by
  obtain ⟨p, i, cx, l, kup, r, d1, hU, g100, g110, g111, hroom, hk1, hdf1, hs1, hL, hJ1, hJ2, hCP⟩ := hP
  have hgg : ∀ j, 100 ≤ j → j ≤ 111 → g'' j = g' j := fun j h1 h2 => hg j (.inr ⟨h1, h2⟩)
  obtain ⟨σ, bl, hWM, hk0, hbo, hPbl, -⟩ := up_insP hpre hU
  obtain ⟨hJl, hcA⟩ := hC _ hCP
  have hscr : ∀ q, scratchRet m0 S q → ¬InRegions (insP p i l kup r).blocks q := fun q h ⟨b, hb, hin⟩ =>
    (worldM_byte hpre hS hk0 hWM (.inr ⟨b, hPbl b hb, hin⟩)).2.2 h
  have hinW : ∀ q, InW cA [(0, 8), (536, 2)] q → InRegions (insP p i l kup r).blocks q := by
    intro q hq
    revert hbo hJl hcA
    generalize insP p i l kup r = P
    obtain ⟨a, ks, es⟩ := P
    intro hbo hJl hcA
    rw [hcA] at hq
    exact Clone.inRegions_child hJl (inW_child (hbo.2 _ (child_mem hJl (own_blk _))) hq)
  have hL' : LinkAt d'.dmem (g' 103).toNat (parOf cx) (insP p i l kup r) (J + 1) := by
    have hpa : (insP p i l kup r).addr = p.addr := rfl
    revert hbo hJl hcA hL hscr hpa
    generalize insP p i l kup r = P
    obtain ⟨a, ks, es⟩ := P
    intro hL hbo hJl hcA hscr hpa
    change a = p.addr at hpa
    change cA = es[J].addr at hcA
    refine link_step hL hbo hJl (by rw [← hcA, hpa, ← g100]; exact hp) (by rw [← hcA]; exact hj) hs fun q hq => ?_
    rcases hR q hq with h' | h'
    · exact .inl (hscr q h')
    · exact .inr (by rw [← hcA]; exact h')
  refine ⟨p, i, cx, l, kup, r, d1, ?_, (hgg 100 le_rfl (by omega)).trans g100,
    by rw [hgg 110 (by omega) (by omega)]; exact g110, by rw [hgg 111 (by omega) le_rfl]; exact g111, hroom,
    hk1.trans hk, hdf, (hs1.trans hs).mono fun q hq => ?_, by rw [hgg 103 (by omega) (by omega)]; exact hL',
    by omega, ?_, hC' _ hCP⟩
  · rw [hgg 103 (by omega) (by omega)]
    exact up_ws hpre hS hU (fun _ h => h) rfl (R := fun _ => False) (fun _ _ => rfl) (fun _ h => h.elim)
      fun j hj => hg j (.inl hj)
  · rcases hq with h' | h'
    · exact h'
    · rcases hR q h' with h'' | h''
      · exact .inl h''
      · exact .inr (hinW q h'')
  · obtain ⟨hie, hel, -⟩ := up_head hU
    obtain ⟨he, hk'⟩ := insP_len hel hie l kup r
    omega

/-- **The last child relinked**: child `J`, the last, below `insP`, so `insP` below the parents; the length one
more; on to the value's update. -/
theorem plink_done (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hP : PLink rt S σ0 m0 f g tf tg J C g' d) (hJ : J = (g' 111).toNat + 1) {cA : BitVec 64}
    (hC : ∀ P, C P → ∃ h : J < P.edges.length, cA = P.edges[J].addr) {d' : MachineData}
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ q, R q → LenByte m0 q ∨ InW cA [(0, 8), (536, 2)] q)
    (hp : UsizeAt d'.dmem cA (g' 100).toNat) (hj : WordAt d'.dmem (off cA 536) 2 J)
    (hlen : ∀ v, UsizeAt d.dmem (off (reg m0 .rdi) 16) v → v + 1 < 2 ^ 64 →
      UsizeAt d'.dmem (off (reg m0 .rdi) 16) (v + 1))
    {g'' : Nat → BitVec 64} (hg : ∀ j, 22 ≤ j → j ≤ 28 → g'' j = g' j) (h30 : g'' 30 = g' 73)
    (h49 : g'' 49 = g' 62) : PV rt σ0 m0 f g tf tg g'' d' := by
  obtain ⟨p, i, cx, l, kup, r, d1, hU, g100, g110, g111, hroom, hk1, -, hs1, hL, -, -, hCP⟩ := hP
  obtain ⟨hie, hel, -⟩ := up_head hU
  obtain ⟨σ, bl, hWM, hk0, hbo, hPbl, -⟩ := up_insP hpre hU
  obtain ⟨he, hk'⟩ := insP_len hel hie l kup r
  obtain ⟨hJl, hcA⟩ := hC _ hCP
  -- a byte of `self` is in no block of `insP`, nor on the stack
  have hself : ∀ q, InRange (reg m0 .rdi) 24 q → ¬scratchRet m0 S q ∧ ¬InRegions (insP p i l kup r).blocks q :=
    fun q hq => ⟨(worldM_byte hpre hS hk0 hWM (.inl hq)).2.2, fun ⟨b, hb, hin⟩ =>
      worldM_not_self hpre hS hWM ⟨b, hPbl b hb, hin⟩ hq⟩
  have hlb : ∀ q, LenByte m0 q → InRange (reg m0 .rdi) 24 q := fun q ⟨j, _, hj, he⟩ => he ▸ Clone.inRange_add hj
  have hinW : ∀ q, InW cA [(0, 8), (536, 2)] q → InRegions (insP p i l kup r).blocks q := by
    intro q hq
    revert hbo hJl hcA
    generalize insP p i l kup r = P
    obtain ⟨a, ks, es⟩ := P
    intro hbo hJl hcA
    rw [hcA] at hq
    exact Clone.inRegions_child hJl (inW_child (hbo.2 _ (child_mem hJl (own_blk _))) hq)
  have hn' : NodeAt d'.dmem ((g' 103).toNat + 1) (parOf cx) (insP p i l kup r) := by
    have hlenE : (insP p i l kup r).edges.length = J + 1 := by rw [he, hk', hJ, g111]
    have hpa : (insP p i l kup r).addr = p.addr := rfl
    have hself' : ∀ q, LenByte m0 q → ¬InRegions (insP p i l kup r).blocks q := fun q h => (hself q (hlb q h)).2
    generalize insP p i l kup r = P at hL hlenE hbo hJl hcA hpa hself' ⊢
    obtain ⟨a, ks, es⟩ := P
    change es.length = J + 1 at hlenE
    change a = p.addr at hpa
    change cA = es[J].addr at hcA
    have hL' := link_step hL hbo hJl (by rw [← hcA, hpa, ← g100]; exact hp) (by rw [← hcA]; exact hj) hs
      fun q hq => (hR q hq).elim (fun h' => .inl (hself' q h')) fun h' => .inr (by rw [← hcA]; exact h')
    rw [← hlenE] at hL'
    exact link_done hL'
  refine fit_done hpre hS hU hroom hn' (hk1.trans hk) hdf ((hs1.trans hs).mono fun q hq => ?_) (fun v hv hv1 => ?_)
    hg h30 h49
  · rcases hq with h' | h'
    · rcases h' with h'' | h''
      · exact .inl h''
      · exact .inr (.inr h'')
    · rcases hR q h' with h'' | h''
      · exact .inr (.inl h'')
      · exact .inr (.inr (hinW q h''))
  · refine hlen v (Clone.usizeAt_congr hs1 hv fun t ht hr => ?_) hv1
    have hq : InRange (reg m0 .rdi) 24 (off (reg m0 .rdi) 16 + BitVec.ofNat 64 t) := by
      rw [off, addr_add]; exact Clone.inRange_add (by omega)
    rcases hr with h' | h'
    · exact (hself _ hq).1 h'
    · exact (hself _ hq).2 h'

/-- `insP`'s edges, in memory `d`: its address (100), its length `L + 2` (111) with `L < 11`, its edge words. -/
def EdgesAt (g' : Nat → BitVec 64) (d : MachineData) (P : Node) : Prop :=
  P.addr = g' 100 ∧ P.edges.length = (g' 111).toNat + 2 ∧ (g' 111).toNat < 11 ∧
    ∀ j (hj : j < P.edges.length), UsizeAt d.dmem (off P.addr (544 + 8 * j)) P.edges[j].addr.toNat

/-- **`PLink` with `insP`'s edges** (`EdgesAt`), for the loads of the loops. -/
theorem plink_edges (hP : PLink rt S σ0 m0 f g tf tg J C g' d) :
    PLink rt S σ0 m0 f g tf tg J (fun P => C P ∧ EdgesAt g' d P) g' d := by
  obtain ⟨p, i, cx, l, kup, r, d1, hU, g100, g110, g111, hroom, hk, hdf, hs, hL, hJ1, hJ2, hC⟩ := hP
  obtain ⟨hie, hel, -⟩ := up_head hU
  obtain ⟨he, hk'⟩ := insP_len hel hie l kup r
  refine ⟨p, i, cx, l, kup, r, d1, hU, g100, g110, g111, hroom, hk, hdf, hs, hL, hJ1, hJ2,
    ⟨hC, g100.symm, by rw [he, hk', g111], by rw [g111]; exact hroom, ?_⟩⟩
  revert hL
  generalize insP p i l kup r = P
  obtain ⟨a, ks, es⟩ := P
  exact fun hL j hj => (hL.2.2.2.2.2 j hj).1

/-- **A child of `insP` in the loops**: its first 544 bytes do not wrap and are outer memory or the heap part. -/
theorem plink_child (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hP : PLink rt S σ0 m0 f g tf tg J C g' d)
    {cA : BitVec 64} (hC : ∀ P, C P → ∃ j, ∃ h : j < P.edges.length, cA = P.edges[j].addr) :
    NoWrap cA 544 ∧ ∀ q, InRange cA 544 q → ∀ g'' : Nat → BitVec 64,
      Out 368 (xs0 m0 tf) σ0 S m0 q ∨ Hp σ0 m0 g'' q := by
  obtain ⟨P, hCP, -, -, -, -, hbo, -, -, σ, bl, d1, hWM, -, -, hPbl⟩ := plink_node hpre hP
  obtain ⟨j, hj, rfl⟩ := hC P hCP
  have hb := child_blk hj
  have hsz := (Clone.size_le P.edges[j].edges).1
  have hnw : NoWrap _ _ := hbo.2 _ hb
  dsimp only at hnw
  refine ⟨by unfold NoWrap at hnw ⊢; omega, fun q hq g'' => worldM_out hWM ⟨_, hPbl _ hb, ?_⟩⟩
  unfold InRange at hq ⊢
  dsimp only
  omega

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
