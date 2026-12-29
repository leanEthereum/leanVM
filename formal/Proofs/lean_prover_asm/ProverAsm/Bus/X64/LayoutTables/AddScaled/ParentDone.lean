module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentLink

/-!
# `Form::add_scaled`: the climb's end at a parent with room

The parent `p` with room holds the split child's halves around the key going up (`insP`) once its children are
relinked (`LinkAt`, `link_done`): the tree is `plug cx (insP p i l kup r)`, one entry more, the key's leaf in
`insP`'s child below it. `fit_done` rebuilds the world and the value's state (`PV`) from the climb's state at
`d1` (`Up`), memory since then changed only on the stack, in `self`'s length and in `insP`'s blocks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutTables.Clone (usizeAt_congr)

set_option Elab.async false

@[expose] public section

/-- **`insP`'s blocks**: the parent's with the child `o`, the key's and the new nodes `Y`, given the halves'
blocks are `o`'s and `Y`. -/
theorem insP_blocks {p : Node} {i : Nat} (hel : p.edges.length = p.keys.length + 1) (hi : i < p.edges.length)
    (l : Node) (kup : KV) (r o : Node) {Y : List (BitVec 64 × Nat)}
    (hbl : (l.blocks ++ kup.1.block 8 ++ r.blocks).Perm (o.blocks ++ Y)) :
    (insP p i l kup r).blocks.Perm ((p.setEdge i o).blocks ++ Y) := by
  obtain ⟨a, ks, es⟩ := p
  simp only [Node.edges, Node.keys] at hi hel
  have hEl : (es.set i l).length = es.length := List.length_set
  have hne1 : es ≠ [] := fun h => by rw [h] at hi; simp at hi
  have hne2 : ((es.set i l).insertIdx (i + 1) r) ≠ [] := fun h => by
    have := congrArg List.length h
    rw [List.length_insertIdx_of_le_length (by omega)] at this
    simp at this
  have hsz : Node.size ((es.set i l).insertIdx (i + 1) r) = Node.size es := by
    simp only [Node.size, hne1, hne2, ite_false]
  have hK := flatMap_insertIdx_perm (fun k : Buf × List Nat × E => k.1.block 8) (l := ks) (i := i) (by omega) kup
  have hE := flatMap_insertIdx_perm Node.blocks (l := es.set i l) (i := i + 1) (by omega) r
  have hL := blocks_setEdge a ks es hi l
  have hO := blocks_setEdge a ks es hi o
  refine List.perm_iff_count.mpr fun x => ?_
  have c1 := hK.count_eq x
  have c2 := hE.count_eq x
  have c3 := hL.count_eq x
  have c4 := hO.count_eq x
  have c5 := hbl.count_eq x
  simp only [insP, Node.setEdge, Node.addr, Node.keys, Node.edges, Clone.blocks_mk, hsz, size_set, List.count_cons,
    List.count_append, List.flatMap_def, List.cons_append] at c1 c2 c3 c4 c5 ⊢
  omega

/-- **`ins` into a parent with room is `insP`**, its entries the parent's with the child's replaced by the
halves'. -/
theorem insP_entries {a : BitVec 64} {ks : List KV} {es : List Node} {i : Nat} (hel : es.length = ks.length + 1)
    (hi : i < es.length) (hroom : ks.length < 11) (l : Node) (kup : KV) (r : Node) :
    (insP (.mk a ks es) i l kup r).entries =
      Node.weave ((es.map Node.entries).set i (l.entries ++ kup.2 :: r.entries)) (ks.map (·.2)) := by
  have h1 := ins_node_entries a ks es i hel hi l kup r a
  have h0 := ins_insP (.mk a ks es) i l kup r a
  simp only [Node.keys, hroom, ite_true] at h0
  change ins (Node.mk a ks (es.set i l)) i kup (some r) a = _ at h0
  rw [h0] at h1
  exact h1

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- The tree with the split child's halves in a parent with room: occupied when `tf` is. -/
theorem fit_occ {σ : RtState} {fc : FormRs} {T : Node} {xs : List (BitVec 64 × Nat)} {d : MachineData}
    (hW : World rt σ0 m0 tf σ fc (some T) xs d) {p : Node} {i : Nat} {cx : Path} {o l r : Node} {kup : KV}
    (hT : plug ((p, i) :: cx) o = T) (hok : PathOk ((p, i) :: cx)) (hocc : Occupied tf → l.Full ∧ r.Full) :
    Occupied tf → Occupied (some (plug cx (insP p i l kup r))) := fun ho =>
  occupied_plug_insP hok kup (hT ▸ world_occ hW ho) (hocc ho).1 (hocc ho).2

/-- **The climb ends at a parent with room**: `insP` in memory below the parents, memory since the climb's
state changed only on the stack, in `self`'s length (one more) and in `insP`'s blocks; the value's update next,
the key's leaf (30) and index (49) the climb's (73, 62). -/
theorem fit_done (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {hl : Nat} {p : Node} {i : Nat}
    {cx : Path} {l : Node} {kup : KV} {r : Node} {g' g'' : Nat → BitVec 64} {d1 d : MachineData}
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [] g' d1) (hroom : p.keys.length < 11)
    (hn : NodeAt d.dmem (hl + 1) (parOf cx) (insP p i l kup r)) (hk : Kept d1.dmem d.dmem) (hdf : d.df = false)
    (hs : SameOutside d1.dmem d.dmem
      (fun q => scratchRet m0 S q ∨ LenByte m0 q ∨ InRegions (insP p i l kup r).blocks q))
    (hlen : ∀ v, UsizeAt d1.dmem (off (reg m0 .rdi) 16) v → v + 1 < 2 ^ 64 →
      UsizeAt d.dmem (off (reg m0 .rdi) 16) (v + 1))
    (hg : ∀ j, 22 ≤ j → j ≤ 28 → g'' j = g' j) (h30 : g'' 30 = g' 73) (h49 : g'' 49 = g' 62) :
    PV rt σ0 m0 f g tf tg g'' d := by
  obtain ⟨t, h, kk, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd, hG, hW0, hk00, hT, hPS, hSh, hH, hE,
    hEl, h11, hbl, hla, hSl, hSr, hWM, hk1, hs1, hlen1, hnl, hnr, hkb, hocc, hpH, hPH, hpl, hne, hnk, h73, hkey⟩ := hU
  have hkd : KeptRel (rtRel σ0.own) m0.dmem d1.dmem := hk1
  have hok := hPS.ok
  have hok' : PathOk cx := fun q hq => hok q (List.mem_cons_of_mem _ hq)
  obtain ⟨-, -, hPScx⟩ := hPS
  obtain ⟨a, ks, es⟩ := p
  have hi : i < es.length := (hok _ List.mem_cons_self).2
  have hel : es.length = ks.length + 1 := (hok _ List.mem_cons_self).1
  replace hroom : ks.length < 11 := hroom
  set P := insP (.mk a ks es) i l kup r with hPdef
  set n0 := (Node.mk a ks es).setEdge i o with hn0
  have hTn : plug cx n0 = T := hT
  obtain ⟨-, -, ⟨H, hroot0, hH0, -, hT0, hTe⟩, hso, -, -, hpw0, hht⟩ := id hW0
  obtain rfl : H = hl + 1 + cx.length := by
    have := usizeAt_same hH0 hH; simp at this; omega
  have hbo : Clone.BlocksOk (plug cx n0).blocks := by
    rw [hTn]; exact ⟨(List.pairwise_append.mp hpw0).1, fun b hb => world_nowrap hpre hW0 (List.mem_append_left _ hb)⟩
  -- the new nodes and the clone's blocks: off the tree
  have hpw := hWM.2.2.2.2
  have hnwB : ∀ b ∈ formBlocks (some T) ++ ys ++ xs ++ [], NoWrap b.1 b.2 := fun b hb => worldM_nowrap hpre hWM hb
  have hYX : ∀ q, InRegions (ys ++ xs) q → ¬InRegions (formBlocks (some T)) q := fun q hq hT' => by
    simp only [List.append_assoc] at hpw hnwB
    exact apart_bytes hpw hnwB hT' (by obtain ⟨b, hb, hr⟩ := hq; exact ⟨b, by simp [hb], hr⟩)
  have hinBl : ∀ q, InRegions (formBlocks (some T) ++ ys ++ xs) q → InRegions
      (formBlocks (some T) ++ ys ++ xs ++ []) q :=
    fun q ⟨b, hb, hr⟩ => ⟨b, by simp only [List.append_nil]; exact hb, hr⟩
  have hn0T : ∀ b ∈ n0.blocks, b ∈ formBlocks (some T) := fun b hb => by
    show b ∈ T.blocks; rw [← hTn]; exact blocks_plug cx n0 hok' b hb
  have hP : P.blocks.Perm (n0.blocks ++ (ys ++ xs)) :=
    insP_blocks (p := .mk a ks es) hel hi l kup r o (by rw [← List.append_assoc]; exact hbl)
  have hPin : ∀ q, InRegions P.blocks q → InRegions n0.blocks q ∨ InRegions (ys ++ xs) q := fun q ⟨b, hb, hr⟩ => by
    rcases List.mem_append.mp (hP.mem_iff.mp hb) with hb | hb
    · exact .inl ⟨b, hb, hr⟩
    · exact .inr ⟨b, hb, hr⟩
  have hPbl : ∀ q, InRegions P.blocks q → InRegions (formBlocks (some T) ++ ys ++ xs ++ []) q := fun q hq =>
    (hPin q hq).elim (fun ⟨b, hb, hr⟩ => ⟨b, by simp [hn0T b hb], hr⟩)
      fun ⟨b, hb, hr⟩ => ⟨b, by rcases List.mem_append.mp hb with hb | hb <;> simp [hb], hr⟩
  have hTbl : ∀ q, InRegions (formBlocks (some T)) q → InRegions (formBlocks (some T) ++ ys ++ xs ++ []) q :=
    fun q ⟨b, hb, hr⟩ => ⟨b, by simp [hb], hr⟩
  -- the bytes memory changed since `d0`
  have hsC := hs1.trans hs
  have hRC : ∀ q, ((InRegions (o.blocks ++ ys ++ []) q ∨ scratchRet m0 S q ∨ LenByte m0 q ∨
      ¬(InRange (reg m0 .rdi) 24 q ∨ InRegions (formBlocks (some T)) q)) ∨
      (scratchRet m0 S q ∨ LenByte m0 q ∨ InRegions P.blocks q)) →
      InRegions n0.blocks q ∨ ¬InRegions (plug cx n0).blocks q := by
    intro q hq
    rw [hTn]
    have hsr : scratchRet m0 S q → ¬InRegions (formBlocks (some T)) q := fun h hT' =>
      (worldM_byte hpre hS hkd hWM (.inr (hTbl q hT'))).2.2 h
    have hlb : LenByte m0 q → ¬InRegions (formBlocks (some T)) q := fun ⟨j, _, hj, he⟩ hT' =>
      worldM_not_self hpre hS hWM (hTbl q hT') (he ▸ Clone.inRange_add hj)
    rcases hq with (⟨b, hb, hr⟩ | h' | h' | h') | (h' | h' | h')
    · simp only [List.append_nil, List.mem_append] at hb
      rcases hb with hb | hb
      · exact .inl ⟨b, (blocks_setEdge a ks es hi o).mem_iff.mpr (List.mem_append_left _ hb), hr⟩
      · exact .inr (hYX q ⟨b, List.mem_append_left _ hb, hr⟩)
    · exact .inr (hsr h')
    · exact .inr (hlb h')
    · exact .inr fun h'' => h' (.inr h'')
    · exact .inr (hsr h')
    · exact .inr (hlb h')
    · exact (hPin q h').imp id (hYX q)
  have hTd : NodeAt d.dmem (hl + 1 + cx.length) none (plug cx P) :=
    nodeAt_plug cx hok' (by rw [hTn]; exact hT0) hbo hn rfl hsC hRC
  -- `self`'s root and height
  have hnot16 : ∀ j < 16, ¬((InRegions (o.blocks ++ ys ++ []) (reg m0 .rdi + BitVec.ofNat 64 j) ∨
      scratchRet m0 S (reg m0 .rdi + BitVec.ofNat 64 j) ∨ LenByte m0 (reg m0 .rdi + BitVec.ofNat 64 j) ∨
      ¬(InRange (reg m0 .rdi) 24 (reg m0 .rdi + BitVec.ofNat 64 j) ∨
        InRegions (formBlocks (some T)) (reg m0 .rdi + BitVec.ofNat 64 j))) ∨
      (scratchRet m0 S (reg m0 .rdi + BitVec.ofNat 64 j) ∨ LenByte m0 (reg m0 .rdi + BitVec.ofNat 64 j) ∨
        InRegions P.blocks (reg m0 .rdi + BitVec.ofNat 64 j))) := by
    intro j hj h'
    have hsr : InRange (reg m0 .rdi) 24 (reg m0 .rdi + BitVec.ofNat 64 j) := Clone.inRange_add (by omega)
    have hlb : ¬LenByte m0 (reg m0 .rdi + BitVec.ofNat 64 j) := fun ⟨j', hj1, hj', he⟩ => by
      have := congrArg (fun x => (x - reg m0 .rdi).toNat) he
      simp only [add_ofNat_sub] at this
      omega
    have hscr : ¬scratchRet m0 S (reg m0 .rdi + BitVec.ofNat 64 j) := (worldM_byte hpre hS hkd hWM (.inl hsr)).2.2
    rcases h' with (⟨b, hb, hin⟩ | h' | h' | h') | (h' | h' | h')
    · refine worldM_not_self hpre hS hWM ⟨b, ?_, hin⟩ hsr
      simp only [List.append_nil, List.mem_append] at hb ⊢
      rcases hb with hb | hb
      · exact .inl (.inl (subtree_blk hT hok hb))
      · exact .inl (.inr hb)
    · exact hscr h'
    · exact hlb h'
    · exact h' (.inl hsr)
    · exact hscr h'
    · exact hlb h'
    · exact worldM_not_self hpre hS hWM (hPbl _ h') hsr
  have hroot : UsizeAt d.dmem (reg m0 .rdi) (plug cx P).addr.toNat := by
    rw [addr_plug cx n0 P rfl, hTn]
    exact usizeAt_congr hsC hroot0 fun j hj => hnot16 j (by omega)
  have hheight : UsizeAt d.dmem (off (reg m0 .rdi) 8) (hl + 1 + cx.length) :=
    usizeAt_congr hsC hH0 fun j hj => by rw [off, addr_add]; exact hnot16 (8 + j) (by omega)
  -- the entries
  have hent : (plug cx P).entries = entryAdd T.entries m 0 := by
    rw [plug_entries, hPdef, insP_entries hel hi hroom, ← hE]
    rfl
  have hTs : TermsSorted T.entries := by rw [hTe]; exact hso
  have hlenT : (plug cx P).entries.length = (fk f g kk).terms.length + 1 := by rw [hent, hEl, hTe]
  have hlenN := hlen _ hlen1 (world_len_lt hpre hW0)
  -- the blocks
  have hperm : (formBlocks (some (plug cx P)) ++ []).Perm (formBlocks (some T) ++ ys ++ xs ++ []) := by
    obtain ⟨R, hR⟩ := blocks_plug_perm cx hok'
    refine List.perm_iff_count.mpr fun x => ?_
    have c1 := (hR P).count_eq x
    have c2 := (hR n0).count_eq x
    have c3 := hP.count_eq x
    rw [← hTn]
    simp only [formBlocks, List.append_nil, List.count_append] at c1 c2 c3 ⊢
    omega
  have hWM' := worldM_frame hpre hS hkd hWM hk hdf hs fun q hq => by
    rcases hq with h' | ⟨j, _, hj, rfl⟩ | h'
    · exact .inr (.inl h')
    · exact .inr (.inr (Clone.inRange_add hj))
    · exact .inl (hPbl q h')
  have hW' : World rt σ0 m0 tf σ ⟨(plug cx P).entries⟩ (some (plug cx P)) [] d := by
    obtain ⟨hrt, hdf', ⟨rest, h1, h2⟩, hnew, hpw'⟩ := hWM'
    -- a leaf `self` grew no root above it: the parent's split needs twelve terms
    have hgrow : HeightsAt d0.dmem (reg m0 .rdi) 1 0 ∨ 12 ≤ (fk f g kk).terms.length →
        12 ≤ (plug cx P).entries.length := fun hh => by
      show 12 ≤ (plug cx P).entries.length
      rw [hlenT]
      rcases hh with hh | hh
      · exfalso
        obtain ⟨v, hv, hle⟩ := hh 0 (by omega)
        have := usizeAt_same hv hH0
        omega
      · omega
    refine ⟨hrt, hdf', ⟨hl + 1 + cx.length, hroot, hheight, by rw [hlenT]; exact hlenN, hTd, rfl⟩,
      show TermsSorted _ by rw [hent]; exact entryAdd_sorted _ _ _ hTs,
      ⟨rest, h1, h2.trans (hperm.append_right rest).symm⟩, fun b hb => hnew b (hperm.mem_iff.mp hb),
      (hperm.pairwise_iff fun h => apart_symm h).mpr hpw', fun h0 => .inr (hgrow (hht.1 h0)),
      fun h0 => .inr (.inl (hgrow ((hht.2.1 h0).imp_right fun h => h.resolve_right fun h => nomatch h))),
      fit_occ hW0 hT hok hocc⟩
  -- the key's leaf below `insP`
  set idx : Nat := if side then i else i + 1 with hidx
  have hplugP : plug (pH ++ [(P, idx)]) nd = P := insP_plug (p := .mk a ks es) hi hpH
  have hplug : plug (pH ++ [(P, idx)] ++ cx) nd = plug cx P := by rw [plug_append, hplugP]
  have hShP : Shape (0 + pH.length + 1) P := by rw [hpl]; simpa using shape_of_nodeAt hn
  have hidxl : idx < P.edges.length := by
    obtain ⟨e1, e2⟩ := insP_edge (p := .mk a ks es) hi l kup r
    rw [hidx]
    cases side
    · exact (List.getElem?_eq_some_iff.mp e2).1
    · exact (List.getElem?_eq_some_iff.mp e1).1
  have hPS' : PathShape 0 (pH ++ [(P, idx)] ++ cx) :=
    pathShape_append (pH ++ [(P, idx)]) cx (pathShape_append pH [(P, idx)] hPH ⟨hShP, hidxl, trivial⟩)
      (by simpa [hpl] using hPScx)
  obtain ⟨na, nks, nes⟩ := nd
  obtain rfl : nes = [] := hne
  obtain ⟨hj, hkj⟩ := hkey
  replace hj : (g' 62).toNat < nks.length := hj
  replace hkj : nks[(g' 62).toNat] = (⟨m.length, g' 28⟩, m, 0) := hkj
  have hentT : (plug (pH ++ [(P, idx)] ++ cx) (.mk na nks [])).entries = entryAdd T.entries m 0 := by
    rw [hplug, hent]
  have hhit := hit_entries hPS'.ok hj hTs hentT (by rw [hkj]) (by rw [hkj]) (1 * c)
  refine ⟨t, h, kk, c, plug cx P, pH ++ [(P, idx)] ++ cx, .mk na nks [], kb, m, σ, ⟨(plug cx P).entries⟩,
    got_congr hG fun j h1 h2 => hg j h1 (by omega), hW', rfl, hplug, h30.trans h73,
    ⟨0, hPS', shape_mk.mpr ⟨hnk, fun _ => rfl, fun h0 => absurd h0 (lt_irrefl 0)⟩⟩, ?_⟩
  rw [h49]
  refine ⟨hj, by show nks[(g' 62).toNat].2.1 = m; rw [hkj], ?_⟩
  show (plug (pH ++ [(P, idx)] ++ cx) ((Node.mk na nks []).setKey (g' 62).toNat
    (nks[(g' 62).toNat].1, m, nks[(g' 62).toNat].2.2 + 1 * c))).entries = _
  rw [hhit, hTe, fk_succ f g hG.2.2.1]

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
