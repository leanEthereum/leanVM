module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentSplit

/-!
# `Form::add_scaled`: a full parent split, the climb one level up

Once a full parent `p`'s halves are in memory, the left `splitLeft` below `p`'s parents and the right
`splitRight` (the new node `b`) with no parent, the climb goes on one level up with the middle key `splitKey`
going up (`split_up`): the climb's state `Up` at `p`'s height and below its parents, from the one below `p`
with `b` handed out. The middle key's buffer is the parent's key's (`up_midKey`), in no half's block.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk usizeAt_congr)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {hl : Nat} {p : Node} {i : Nat} {cx : Path} {l : Node} {kup : KV} {r : Node}
  {ws : List (BitVec 64 × Nat)} {g' : Nat → BitVec 64} {d : MachineData}

/-- **The middle key in the climb**: a full parent's key at the middle, in its buffer. -/
theorem up_midKey (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r ws g' d) (hk : p.keys.length = 11) (b : BitVec 64) :
    KeyBuf d.dmem (splitKey p i l kup r) := by
  have hn := up_parent hpre hS hU
  obtain ⟨hie, hel, -⟩ := up_head hU
  rw [(split_halves hk (by omega) (by omega) l kup r b).2.2]
  have hmb := midOld_bounds i
  obtain ⟨a, ks, es⟩ := p
  replace hk : ks.length = 11 := hk
  change KeyBuf d.dmem (ks.getD (midOld i) kup)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  change NodeAt d.dmem (hl + 1) (parOf cx) (.mk a ks (es.set i l)) at hn
  rw [NodeAt.eq_def] at hn
  obtain ⟨⟨-, -, -, h1, h2, h3, h4⟩, h5⟩ := (hn.2.2.2.1 (midOld i) (by omega)).1
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **The climb one level up**: the halves of the full parent `p` in memory, its left below `p`'s parents, its right
(the new node `b`) with no parent; memory since the climb's state below `p` changed only on the stack and in the
halves' blocks. -/
theorem split_up (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {b : BitVec 64}
    {g'' : Nat → BitVec 64} {d1 : MachineData}
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [(b, 640)] g' d1) (hk11 : p.keys.length = 11)
    (hk : Kept d1.dmem d.dmem) (hdf : d.df = false)
    (hs : SameOutside d1.dmem d.dmem (fun q => scratchRet m0 S q ∨
      InRegions ((splitLeft p i l kup r).blocks ++ (splitRight b p i l kup r).blocks) q))
    (hL : NodeAt d.dmem (hl + 1) (parOf cx) (splitLeft p i l kup r))
    (hR : NodeAt d.dmem (hl + 1) none (splitRight b p i l kup r)) (hg : ∀ j, UpG j → g'' j = g' j) :
    Up rt S σ0 m0 f g tf tg (hl + 1) cx (splitLeft p i l kup r) (splitKey p i l kup r) (splitRight b p i l kup r)
      [] g'' d := by
  have hkb := up_midKey hpre hS hU hk11 b
  obtain ⟨-, -, -, -, hbo, -, -⟩ := up_insP_ws hpre hU
  obtain ⟨hie, hel, -⟩ := up_head hU
  have hsb := split_blocks hel hie hk11 l kup r b
  obtain ⟨t, h, k, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd, hG, hW0, hk0, hT, hPS, hSh, hH, hE, hEl,
    -, hbl, -, -, -, hWM, hk1, hs1, hlen, -, -, -, hocc, hpH, hPH, hpl, hne, hnk, h73, hkey⟩ := hU
  have hkd : KeptRel (rtRel σ0.own) m0.dmem d1.dmem := hk1
  have hok := hPS.ok
  have hok' : PathOk cx := fun q hq => hok q (List.mem_cons_of_mem _ hq)
  set L' := splitLeft p i l kup r with hL'
  set K' := splitKey p i l kup r with hK'
  set R' := splitRight b p i l kup r with hR'
  -- the halves' blocks: of `p` with `o`, the new nodes, the clone's or `b`
  have hP := insP_blocks hel hie l kup r o (Y := ys ++ xs) (by rw [← List.append_assoc]; exact hbl)
  have hTo : plug cx (p.setEdge i o) = T := hT
  have hin4 : ∀ x ∈ L'.blocks ++ K'.1.block 8 ++ R'.blocks,
      x ∈ (p.setEdge i o).blocks ∨ x ∈ ys ∨ x ∈ xs ∨ x = (b, 640) := fun x hx => by
    rcases List.mem_append.mp (hsb.mem_iff.mp hx) with hx | hx
    · rcases List.mem_append.mp (hP.mem_iff.mp hx) with hx | hx
      · exact .inl hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact .inr (.inl hx)
        · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr (List.mem_singleton.mp hx)))
  have hinW : ∀ x ∈ L'.blocks ++ K'.1.block 8 ++ R'.blocks, x ∈ formBlocks (some T) ++ ys ++ xs ++ [(b, 640)] :=
    fun x hx => by
      have hT' : ∀ y ∈ (p.setEdge i o).blocks, y ∈ formBlocks (some T) := fun y hy => by
        show y ∈ T.blocks; rw [← hTo]; exact blocks_plug cx _ hok' y hy
      rcases hin4 x hx with h' | h' | h' | rfl
      · simp [hT' x h']
      · simp [h']
      · simp [h']
      · simp
  have hbo' : BlocksOk (L'.blocks ++ K'.1.block 8 ++ R'.blocks) :=
    ⟨(hsb.pairwise_iff fun h => apart_symm h).mpr hbo.1, fun x hx => hbo.2 x (hsb.mem_iff.mp hx)⟩
  -- the middle key's buffer: in no half's block
  have hKoff : ∀ q, InRegions (K'.1.block 8) q → ¬InRegions (L'.blocks ++ R'.blocks) q := by
    have hpm : (L'.blocks ++ K'.1.block 8 ++ R'.blocks).Perm (K'.1.block 8 ++ (L'.blocks ++ R'.blocks)) := by
      refine List.perm_iff_count.mpr fun x => ?_
      simp only [List.count_append]; omega
    exact fun q hq => apart_bytes ((hpm.pairwise_iff fun h => apart_symm h).mp hbo'.1)
      (fun x hx => hbo'.2 x (hpm.mem_iff.mpr hx)) hq
  -- a byte of the halves' blocks: of the world's
  have hhw : ∀ q, InRegions (L'.blocks ++ R'.blocks) q →
      InRegions (formBlocks (some T) ++ ys ++ xs ++ [(b, 640)]) q := fun q ⟨x, hx, hr⟩ =>
    ⟨x, hinW x (by simp only [List.mem_append] at hx ⊢; tauto), hr⟩
  have hWMd := worldM_frame hpre hS hkd hWM hk hdf hs fun q hq => hq.elim (fun h' => .inr (.inl h'))
    fun h' => .inl (hhw q h')
  have hperm : (formBlocks (some T) ++ ys ++ xs ++ [(b, 640)]).Perm
      (formBlocks (some T) ++ (ys ++ [(b, 640)]) ++ xs ++ []) := by
    refine List.perm_iff_count.mpr fun x => ?_
    simp only [List.count_append, List.append_nil]; omega
  -- the clone's blocks: off `self` and the tree
  have hpw := hWM.2.2.2.2
  have hxs : ∀ q, InRegions xs q → ¬(InRange (reg m0 .rdi) 24 q ∨ InRegions (formBlocks (some T)) q) := by
    intro q ⟨x, hx, hr⟩ h'
    have hxw : x ∈ formBlocks (some T) ++ ys ++ xs ++ [(b, 640)] := by simp [hx]
    rcases h' with h' | ⟨y, hy, hr'⟩
    · exact worldM_not_self hpre hS hWM ⟨x, hxw, hr⟩ h'
    · have hyw : y ∈ formBlocks (some T) ++ ys ++ xs ++ [(b, 640)] := by simp [hy]
      have hap : Apart y.1 y.2 x.1 x.2 :=
        (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2 y
          (List.mem_append_left _ hy) x hx
      exact not_apart_of hr' hr (worldM_nowrap hpre hWM hyw) (worldM_nowrap hpre hWM hxw) hap
  -- `o`'s blocks: `p` with `o`'s
  have ho : ∀ q, InRegions o.blocks q → InRegions (p.setEdge i o).blocks q := by
    obtain ⟨a, ks, es⟩ := p
    have hi : i < es.length := hie
    intro q hq
    exact Clone.inRegions_child (j := i) (by simpa using hi) (by simpa using hq)
  -- `self`'s bytes: off the stack and the halves
  have hself : ∀ q, InRange (reg m0 .rdi) 24 q → ¬(scratchRet m0 S q ∨ InRegions (L'.blocks ++ R'.blocks) q) :=
    fun q hq h' => h'.elim (worldM_byte hpre hS hkd hWM (.inl hq)).2.2
      fun h'' => worldM_not_self hpre hS hWM (hhw q h'') hq
  obtain ⟨k1, k2, k3, k4, k5⟩ := hkb
  obtain ⟨side', j, hj, hpl'⟩ := insP_split_plug hie hpH (splitIdx i) p.addr b
    ((insP p i l kup r).keys.take (splitIdx i)) ((insP p i l kup r).keys.drop (splitIdx i + 1))
  have hshp : Shape (hl + 1) (if side' then L' else R') := by
    cases side'
    · exact shape_of_nodeAt hR
    · exact shape_of_nodeAt hL
  refine ⟨t, h, k, kb, m, c, T, σr, zs, d0, p.setEdge i o, xs, ys ++ [(b, 640)], σ, side',
    pH ++ [(if side' then L' else R', j)], nd, got_congr hG fun j h1 h2 => hg j (.inl ⟨h1, by omega⟩), hW0, hk0, hTo,
    hPS.2.2, ?_, by rw [show hl + 1 + cx.length = hl + ((p, i) :: cx).length by simp; omega]; exact hH,
    by rw [split_entries hel hie hk11 l kup r b]; exact hE, hEl, fun h0 => absurd h0 (by omega), ?_, ?_,
    shape_of_nodeAt hL, shape_of_nodeAt hR, worldM_perm hWMd hperm, hk1.trans hk, ?_,
    usizeAt_congr hs hlen fun u hu => hself _ (by rw [off, addr_add]; exact Clone.inRange_add (by omega)), hL, hR,
    ⟨k1, k2, k3, k4, fun j hj => usizeAt_congr hs (k5 j hj) fun u hu hr => ?_⟩,
    fun ho => ⟨full_splitLeft hel hie hk11 kup (edges_full hok (by rw [hT]; exact world_occ hW0 ho)) (hocc ho).1
      (hocc ho).2, full_splitRight b hel hie hk11 kup (edges_full hok (by rw [hT]; exact world_occ hW0 ho))
      (hocc ho).1 (hocc ho).2⟩, hpl',
    pathShape_append pH _ hPH ⟨by rw [hpl, Nat.zero_add]; exact hshp, hj, trivial⟩, by simp [hpl], hne, hnk,
    by rw [hg 73 (by unfold UpG; omega)]; exact h73, by
      rw [hg 62 (by unfold UpG; omega), hg 28 (by unfold UpG; omega)]; exact hkey⟩
  · obtain ⟨a, ks, es⟩ := p
    exact shape_setEdge hPS.1 hSh
  · refine List.perm_iff_count.mpr fun x => ?_
    have c1 := hsb.count_eq x
    have c2 := hP.count_eq x
    simp only [List.count_append] at c1 c2 ⊢
    omega
  · obtain ⟨a, ks, es⟩ := p
    rfl
  · refine (hs1.trans hs).mono fun q hq => ?_
    rcases hq with (⟨x, hx, hr⟩ | h' | h' | h') | h' | ⟨x, hx, hr⟩
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with (hx | hx) | rfl
      · exact .inl (by obtain ⟨y, hy, hr'⟩ := ho q ⟨x, hx, hr⟩; exact ⟨y, by simp [hy], hr'⟩)
      · exact .inl ⟨x, by simp [hx], hr⟩
      · exact .inl ⟨_, by simp, hr⟩
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · exact .inr (.inr (.inr h'))
    · exact .inr (.inl h')
    · rcases hin4 x (by simp only [List.mem_append] at hx ⊢; tauto) with h' | h' | h' | rfl
      · exact .inl ⟨x, by simp [h'], hr⟩
      · exact .inl ⟨x, by simp [h'], hr⟩
      · exact .inr (.inr (.inr (hxs q ⟨x, h', hr⟩)))
      · exact .inl ⟨_, by simp, hr⟩
  · have hq : InRegions (K'.1.block 8) (off K'.1.ptr (8 * j) + BitVec.ofNat 64 u) :=
      keyBuf_in k1 (by rw [off, addr_add]; exact Clone.inRange_add (by omega))
    rcases hr with h' | h'
    · obtain ⟨x, hx, hr'⟩ := hq
      exact (worldM_byte hpre hS hkd hWM (.inr ⟨x, hinW x (by simp [hx]), hr'⟩)).2.2 h'
    · exact hKoff _ hq h'

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
