module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafSplit
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.HitModel
import Elf.X64.Sym.Cfg.RtPost

/-!
# `Form::add_scaled`: the climb's state

A full leaf splits into halves `l` and `r` around a key `kup` going up; each full parent does the same
one level up, until a parent has room (the climb's segment U) or the root splits (segment R). While it
climbs, `self`'s memory is no tree: the parent still has its old keys and edges. `Up` states it against
the memory `d0` before the insertion, where `World` holds with the tree `T`:

- the subtree `o` below the parents `ctx` is now `l`, `kup`, `r` (`l` at `o`'s address), their entries
  with the parents' `entryAdd T m 0` (the key `m` with `E::ZERO`), their blocks `o`'s, the new nodes
  `ys` and the clone's `xs`;
- memory changed since `d0` only in `o`'s blocks, the new nodes (`ys`, and `ws` not yet in a node), on the
  stack, in `self`'s length (still the old one: the code counts the key once the climb ends) and off `self`
  and the tree (the runtime's, in a `malloc`); `l` is in memory below the parents, `r` with no parent, the
  key going up in its buffer; the runtime's part of the world (`WorldM`) holds now;
- the key's leaf `nd` (73), the key at its index 62, is the subtree of `l` or `r` at the path `pH`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutTables.Clone (usizeAt_congr)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- A key going up: its buffer's words and bytes, at `d`. -/
def KeyBuf (d : DataMem) (kv : KV) : Prop :=
  kv.2.1.length ≤ kv.1.cap ∧ kv.1.cap < 2 ^ 63 ∧ kv.1.ptr ≠ 0 ∧ kv.1.ptr.toNat % 8 = 0 ∧
    ∀ i (hi : i < kv.2.1.length), UsizeAt d (off kv.1.ptr (8 * i)) kv.2.1[i]

/-- **The climb at height `hl`** below the parents `ctx`: the subtree split into `l`, `kup`, `r`; `ws` the
blocks handed out for the next split, in no node yet. -/
def Up (hl : Nat) (ctx : Path) (l : Node) (kup : KV) (r : Node) (ws : List (BitVec 64 × Nat))
    (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ t h k kb m c T σr zs d0 o xs ys σ, ∃ side : Bool, ∃ pH nd,
    Got m0 g tg t h k kb m c g' ∧
    -- before the insertion
    World rt σ0 m0 tf σr (fk f g k) (some T) zs d0 ∧ KeptRel (rtRel σ0.own) m0.dmem d0.dmem ∧
    plug ctx o = T ∧ PathShape hl ctx ∧ Shape hl o ∧ UsizeAt d0.dmem (off (reg m0 .rdi) 8) (hl + ctx.length) ∧
    -- the halves
    ctxEntries ctx (l.entries ++ kup.2 :: r.entries) = entryAdd T.entries m 0 ∧
    (entryAdd T.entries m 0).length = T.entries.length + 1 ∧ (hl + ctx.length = 0 → 11 ≤ T.entries.length) ∧
    (l.blocks ++ kup.1.block 8 ++ r.blocks).Perm (o.blocks ++ ys ++ xs) ∧ l.addr = o.addr ∧ Shape hl l ∧
    Shape hl r ∧
    -- memory now
    WorldM rt σ0 m0 tf σ (formBlocks (some T) ++ ys ++ xs ++ ws) d ∧ KeptRel (rtRel σ0.own) m0.dmem d.dmem ∧
    SameOutside d0.dmem d.dmem (fun p => InRegions (o.blocks ++ ys ++ ws) p ∨ scratchRet m0 S p ∨
      LenByte m0 p ∨ ¬(InRange (reg m0 .rdi) 24 p ∨ InRegions (formBlocks (some T)) p)) ∧
    UsizeAt d.dmem (off (reg m0 .rdi) 16) (fk f g k).terms.length ∧
    NodeAt d.dmem hl (parOf ctx) l ∧ NodeAt d.dmem hl none r ∧ KeyBuf d.dmem kup ∧
    -- the halves full when `tf` is occupied
    (Occupied tf → l.Full ∧ r.Full) ∧
    -- the key's leaf
    (if side then l else r) = plug pH nd ∧ PathShape 0 pH ∧ pH.length = hl ∧ nd.edges = [] ∧
    nd.keys.length ≤ 11 ∧ g' 73 = nd.addr ∧
    ∃ hj : (g' 62).toNat < nd.keys.length, nd.keys[(g' 62).toNat] = (⟨m.length, g' 28⟩, m, 0)

/-- The key going up in the frame: its capacity (104), pointer (105), length (106) and value (107 to 109). -/
def UpKey (kup : KV) (g' : Nat → BitVec 64) : Prop :=
  g' 104 = BitVec.ofNat 64 kup.1.cap ∧ g' 105 = kup.1.ptr ∧ g' 106 = BitVec.ofNat 64 kup.2.1.length ∧
    Limbs kup.2.2 (g' 107) (g' 108) (g' 109)

/-- `u`: the climb below a parent (100), the split child `l` (101) its edge `i` (the word at 165), the right
half (102), the height (103), the key going up. -/
def PU (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ p i ctx l kup r, Up rt S σ0 m0 f g tf tg (g' 103).toNat ((p, i) :: ctx) l kup r [] g' d ∧ g' 100 = p.addr ∧
    g' 101 = l.addr ∧ g' 102 = r.addr ∧ g' 165 = off (g' 101) 536 ∧ UpKey kup g'

/-- The root split's ghosts: the right half (174), the key going up: its pointer (171), length (172) and
capacity (173), its value (107 to 109). -/
abbrev RootK (kup : KV) (r : Node) (g' : Nat → BitVec 64) : Prop :=
  g' 174 = r.addr ∧ g' 171 = kup.1.ptr ∧ g' 172 = BitVec.ofNat 64 kup.2.1.length ∧
    g' 173 = BitVec.ofNat 64 kup.1.cap ∧ Limbs kup.2.2 (g' 107) (g' 108) (g' 109)

/-- `rp0`: the root split, the old root `l`, the height (170). -/
def PR (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ l kup r, Up rt S σ0 m0 f g tf tg (g' 170).toNat [] l kup r [] g' d ∧ RootK kup r g'

end

/-- **A parent's block**: a subtree below a parent, put back, has the parent's 640 bytes and the
subtree's blocks among its own. -/
theorem plug_parent_perm {p : Node} {j : Nat} {cx : Path} (hok : PathOk ((p, j) :: cx)) (n : Node) :
    ∃ R, (plug ((p, j) :: cx) n).blocks.Perm ((p.addr, 640) :: (n.blocks ++ R)) := by
  obtain ⟨a, ks, es⟩ := p
  have hi : j < es.length := (hok _ List.mem_cons_self).2
  obtain ⟨R, hR⟩ := blocks_plug_perm cx fun q hq => hok q (List.mem_cons_of_mem _ hq)
  have hs : Node.size es = 640 := by
    unfold Node.size; split
    · next h => simp [h] at hi
    · rfl
  refine ⟨ks.flatMap (·.1.block 8) ++ ((es.eraseIdx j).map Node.blocks).flatten ++ R, ?_⟩
  refine (hR _).trans (((blocks_setEdge a ks es hi n).append_right R).trans ?_)
  rw [hs]
  simp only [List.append_assoc, List.cons_append]
  exact List.perm_middle

/-- **The parents' blocks**: each parent's 640 bytes are among the tree's blocks. -/
theorem parent_blk : ∀ (ctx : Path), PathOk ctx → ∀ (n : Node), ∀ q ∈ ctx, (q.1.addr, 640) ∈ (plug ctx n).blocks
  | [], _, _, q, hq => by simp at hq
  | (p, j) :: cx, hok, n, q, hq => by
    rcases List.mem_cons.mp hq with rfl | hq
    · obtain ⟨R, hR⟩ := plug_parent_perm hok n
      exact hR.mem_iff.mpr List.mem_cons_self
    · exact parent_blk cx (fun q hq => hok q (List.mem_cons_of_mem _ hq)) (p.setEdge j n) q hq

/-! ## The halves' blocks -/

/-- **The halves' blocks are the world's**: the subtree's, the new nodes and the clone's. -/
theorem halves_mem {ctx : Path} {o T l r : Node} {kup : KV} {ys xs : List (BitVec 64 × Nat)}
    (hT : plug ctx o = T) (hok : PathOk ctx)
    (hp : (l.blocks ++ kup.1.block 8 ++ r.blocks).Perm (o.blocks ++ ys ++ xs)) :
    ∀ b ∈ l.blocks ++ kup.1.block 8 ++ r.blocks, b ∈ formBlocks (some T) ++ ys ++ xs := fun b hb => by
  have h := hp.mem_iff.mp hb
  simp only [List.mem_append] at h ⊢
  rcases h with (h | h) | h
  · exact .inl (.inl (hT ▸ blocks_plug ctx o hok b h))
  · exact .inl (.inr h)
  · exact .inr h

/-- **The halves' blocks and those handed out pairwise apart**, as the world's. -/
theorem halves_pw {ctx : Path} {o T l r : Node} {kup : KV} {ys xs ws : List (BitVec 64 × Nat)}
    (hT : plug ctx o = T) (hok : PathOk ctx)
    (hp : (l.blocks ++ kup.1.block 8 ++ r.blocks).Perm (o.blocks ++ ys ++ xs))
    (hpw : (formBlocks (some T) ++ ys ++ xs ++ ws).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    (l.blocks ++ kup.1.block 8 ++ r.blocks ++ ws).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
  obtain ⟨R, hR⟩ := blocks_plug_perm ctx hok
  have h1 : (formBlocks (some T) ++ ys ++ xs ++ ws).Perm ((o.blocks ++ ys ++ xs ++ ws) ++ R) := by
    subst hT
    refine List.perm_iff_count.mpr fun x => ?_
    have := (hR o).count_eq x
    simp only [formBlocks, List.count_append] at this ⊢
    omega
  exact ((hp.append_right ws).pairwise_iff fun h => apart_symm h).mpr
    (((h1.pairwise_iff fun h => apart_symm h).mp hpw).sublist (List.sublist_append_left _ _))

/-- A subtree's blocks are the tree's. -/
theorem subtree_blk {ctx : Path} {o T : Node} (hT : plug ctx o = T) (hok : PathOk ctx)
    {b : BitVec 64 × Nat} (hb : b ∈ o.blocks) : b ∈ formBlocks (some T) :=
  hT ▸ blocks_plug ctx o hok b hb

/-- **A byte of a key's words** is in its buffer's block. -/
theorem keyBuf_in {kv : KV} (hle : kv.2.1.length ≤ kv.1.cap) {p : BitVec 64}
    (hp : InRange kv.1.ptr (8 * kv.2.1.length) p) : InRegions (kv.1.block 8) p := by
  have hc : kv.1.cap ≠ 0 := by unfold InRange at hp; omega
  refine ⟨(kv.1.ptr, 8 * kv.1.cap), by simp [Buf.block, hc], ?_⟩
  unfold InRange at hp ⊢
  dsimp only
  omega

/-- **Blocks apart have no byte in common.** -/
theorem apart_bytes {A B : List (BitVec 64 × Nat)}
    (hpw : (A ++ B).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) (hnw : ∀ b ∈ A ++ B, NoWrap b.1 b.2)
    {p : BitVec 64} (hA : InRegions A p) : ¬InRegions B p := fun ⟨y, hy, h2⟩ => by
  obtain ⟨x, hx, h1⟩ := hA
  exact not_apart_of h1 h2 (hnw x (List.mem_append_left _ hx)) (hnw y (List.mem_append_right _ hy))
    ((List.pairwise_append.mp hpw).2.2 x hx y hy)

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {σ : RtState} {bl : List (BitVec 64 × Nat)} {d d' : MachineData}

/-- **The world's runtime part across memory that changes in the world's blocks, on the stack and in
`self`.** -/
theorem worldM_frame (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hW : WorldM rt σ0 m0 tf σ bl d) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → InRegions bl p ∨ scratchRet m0 S p ∨ InRange (reg m0 .rdi) 24 p) :
    WorldM rt σ0 m0 tf σ bl d' := by
  have hC := ctx hpre hS
  have hown : ∀ p, R p → ¬σ.own p := fun p hp => by
    rcases hR p hp with h1 | h1 | h1
    · exact (worldM_byte hpre hS hk0 hW (.inr h1)).2.1
    · refine fun ho => (stack_ok hC h1).2 ((hW.1.2 p ho).elim id fun h => ?_)
      have := (stack_ok hC h1).1; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    · exact (worldM_byte hpre hS hk0 hW (.inl h1)).2.1
  have hgot : ∀ l ∈ runtimeSyms, ∀ t < 8, ¬R (gotAddr l + BitVec.ofNat 64 t) := fun l hl t ht hp => by
    rcases hR _ hp with h1 | h1 | h1
    · exact worldM_not_got hpre hW (.inr h1) hl ht rfl
    · exact hC.pre.2.2.2.2.2 l hl t ht h1
    · exact worldM_not_got hpre hW (.inl h1) hl ht rfl
  have hh : HoleKept d d' := HoleKept.of_sameOutside hs fun p hp => by
    rcases hR p hp with h1 | h1 | h1
    · exact (worldM_byte hpre hS hk0 hW (.inr h1)).1
    · exact hk0.getRt (stack_ok hC h1).2 (stack_ok hC h1).1
    · exact (worldM_byte hpre hS hk0 hW (.inl h1)).1
  obtain ⟨hrt, -, hsw, hnew, hpw⟩ := hW
  exact ⟨hrt.frame hs hk hh hown hgot, hdf, hsw, fun b hb => (hnew b hb).imp id fun h => h.kept hk, hpw⟩

/-- **`malloc` from the frame**, `WorldM`'s: memory kept off the runtime's and the callee's stack, so at
`self` and the world's blocks; the result null, or a new block, one more of the world's. -/
theorem worldM_malloc (hpre : AddScaledPre rt S σ0 f g tf tg m0) {Sr : Nat} (hSr : Sr + 368 ≤ S)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {bl : List (BitVec 64 × Nat)} (hW : WorldM rt σ0 m0 tf σ bl d)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 368) {σ' : RtState} {p : BitVec 64} {sz : Nat}
    {al : BitVec 64 → Prop} (hal : Allocated rt Sr σ σ' d d' p sz al) (hdf : d'.df = false) :
    SameOutside d.dmem d'.dmem (fun a => ¬(InRange (reg m0 .rdi) 24 a ∨ InRegions bl a)) ∧
      (p = 0 ∨ p ≠ 0 ∧ al p ∧ WorldM rt σ0 m0 tf σ' (bl ++ [(p, sz)]) d') := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hpost := hal.1
  have hself : ∀ a, InRange (reg m0 .rdi) 24 a → (d.dmem.get? a).isSome ∧ ¬σ.own a ∧ ¬scratchRet m0 S a :=
    fun a ha => by
      obtain ⟨hm, ho, hs⟩ := hC.xs a ⟨_, List.mem_cons_self, ha⟩
      refine ⟨hk0.getRt ho hm, fun h => (hW.1.2 a h).elim ho fun h => ?_, hs⟩
      unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  refine ⟨fun a ha => hpost.2.2.2.1 a fun h => ?_, ?_⟩
  · obtain ⟨hm, ho, hsr⟩ := (not_not.mp ha).elim (hself a) fun h => worldM_byte hpre hS hk0 hW (.inr h)
    rcases h with h | h | h | h
    · exact ho h
    · exact hsr (callee_out hC hSr hd h).2.2
    · exact h
    · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  rcases hal.2 with ⟨h0, -⟩ | ⟨hp0, hH, halign, hlive⟩
  · exact .inl h0
  have hk : KeptRel (rtRel σ.own) d.dmem d'.dmem := hpost.keep
  obtain ⟨hrt, -, hsw, hnew, -⟩ := hW
  have hnb : NewBlk σ0 m0 σ' d' p sz := newBlk_of_handed_rt hk0 hrt.2 hH
  have hdis := hpost.2.2.1.2.1
  unfold LiveDisjoint at hdis
  rw [hlive] at hdis
  obtain ⟨r1, h0, h1⟩ := hsw
  have hperm : ((p, sz) :: σ.live).Perm ((bl ++ [(p, sz)]) ++ r1) := by
    refine (h1.cons _).trans ?_
    simp only [List.append_assoc, List.singleton_append]
    exact List.perm_middle.symm
  refine .inr ⟨hp0, halign, ⟨⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hal.2.2,
    hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩, hdf,
    ⟨r1, h0, by rw [hlive]; exact hperm⟩, fun b hb => ?_, ?_⟩⟩
  · rcases hpost.2.2.2.2.1 a h with h | h | h
    · exact hrt.2 a h
    · exact (hk0.isNoneRt h)
    · exact h.elim
  · rcases List.mem_append.mp hb with hb | hb
    · exact (hnew b hb).imp id fun h => newBlk_post h hpost.toFree fun _ _ h => h
    · rw [List.mem_singleton.mp hb]; exact .inr hnb
  · exact ((hperm.pairwise_iff fun {_ _} h => apart_symm h).mp hdis).sublist (List.sublist_append_left _ _)

end

/-! ## The climb across writes and `malloc` -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {hl : Nat} {ctx : Path} {l r : Node} {kup : KV} {ws : List (BitVec 64 × Nat)}
  {g' : Nat → BitVec 64} {d d' : MachineData}

/-- The ghosts `Up` reads: `Got`'s (22 to 27), the clone (28), the index in the half (62), the half (73). -/
def UpG (j : Nat) : Prop := (22 ≤ j ∧ j ≤ 28) ∨ j = 62 ∨ j = 73

/-- **`self`'s root and height words in the climb**: the height as before the insertion, at the root
split the old root. -/
theorem up_self (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hU : Up rt S σ0 m0 f g tf tg hl ctx l kup r ws g' d) :
    UsizeAt d.dmem (off (reg m0 .rdi) 8) (hl + ctx.length) ∧
      (ctx = [] → UsizeAt d.dmem (reg m0 .rdi) l.addr.toNat) := by
  obtain ⟨t, h, k, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd, -, hW0, hk0, hT, hPS, -, hH, -, -, -,
    -, hla, -, -, hWM, hk1, hs1, -⟩ := hU
  have hkd := hk1
  have hnot : ∀ i < 16, ¬(InRegions (o.blocks ++ ys ++ ws) (reg m0 .rdi + BitVec.ofNat 64 i) ∨
      scratchRet m0 S (reg m0 .rdi + BitVec.ofNat 64 i) ∨ LenByte m0 (reg m0 .rdi + BitVec.ofNat 64 i) ∨
      ¬(InRange (reg m0 .rdi) 24 (reg m0 .rdi + BitVec.ofNat 64 i) ∨
        InRegions (formBlocks (some T)) (reg m0 .rdi + BitVec.ofNat 64 i))) := by
    intro i hi h
    have hsr : InRange (reg m0 .rdi) 24 (reg m0 .rdi + BitVec.ofNat 64 i) := Clone.inRange_add (by omega)
    rcases h with ⟨b, hb, hin⟩ | h | ⟨j, hj1, hj, he⟩ | h
    · refine worldM_not_self hpre hS hWM ⟨b, ?_, hin⟩ hsr
      simp only [List.mem_append] at hb ⊢
      rcases hb with (hb | hb) | hb
      · exact .inl (.inl (.inl (subtree_blk hT hPS.ok hb)))
      · exact .inl (.inl (.inr hb))
      · exact .inr hb
    · exact (worldM_byte hpre hS hkd hWM (.inl hsr)).2.2 h
    · have := congrArg (fun x => (x - reg m0 .rdi).toNat) he
      simp only [add_ofNat_sub] at this
      omega
    · exact h (.inl hsr)
  refine ⟨usizeAt_congr hs1 hH fun i hi => ?_, fun hcx => ?_⟩
  · rw [off, addr_add]; exact hnot (8 + i) (by omega)
  · subst hcx
    obtain ⟨-, -, ⟨H, hroot, -⟩, -⟩ := hW0
    rw [hla, show o = T from hT]
    exact usizeAt_congr hs1 hroot fun i hi => hnot i (by omega)

/-- **The parent above the split child, in memory**: its other children and its own words as before the
insertion, the left half `l` at the child's edge. -/
theorem up_parent (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {p : Node} {i : Nat}
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: ctx) l kup r ws g' d) :
    NodeAt d.dmem (hl + 1) (parOf ctx) (p.setEdge i l) := by
  obtain ⟨t, h, k, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd, -, hW0, hk0, hT, hPS, -, hH, -, -, -, -,
    hla, -, -, hWM, hk1, hs1, -, hnl, -⟩ := hU
  have hkd := hk1
  have hok := hPS.ok
  have hok' : PathOk ctx := fun q hq => hok q (List.mem_cons_of_mem _ hq)
  obtain ⟨a, ks, es⟩ := p
  have hi : i < es.length := (hok _ List.mem_cons_self).2
  obtain ⟨-, -, ⟨H, -, hH0, -, hT0, -⟩, -, -, -, hpw0, -⟩ := id hW0
  obtain rfl : H = hl + 1 + ctx.length := by
    have := usizeAt_same hH0 hH; simp at this; omega
  have hTe : plug ctx ((Node.mk a ks es).setEdge i o) = T := hT
  have hn0 : NodeAt d0.dmem (hl + 1) (parOf ctx) ((Node.mk a ks es).setEdge i o) :=
    nodeAt_sub ctx hok' (by rw [hTe]; exact hT0)
  -- the parent's blocks, the tree's
  have hsub : ∀ b ∈ ((Node.mk a ks es).setEdge i o).blocks, b ∈ formBlocks (some T) := fun b hb =>
    hTe ▸ blocks_plug ctx _ hok' b hb
  obtain ⟨R, hR⟩ := blocks_plug_perm ctx hok'
  have hbo : Clone.BlocksOk ((Node.mk a ks es).setEdge i o).blocks := by
    refine ⟨?_, fun b hb => worldM_nowrap hpre hWM (by simp [hsub b hb])⟩
    have h1 := (List.pairwise_append.mp hpw0).1
    change T.blocks.Pairwise _ at h1
    rw [← hTe] at h1
    exact (List.pairwise_append.mp (((hR _).pairwise_iff fun h => apart_symm h).mp h1)).1
  have hpw := hWM.2.2.2.2
  have hnw : ∀ b ∈ formBlocks (some T) ++ ys ++ xs ++ ws, NoWrap b.1 b.2 := fun b hb => worldM_nowrap hpre hWM hb
  have hTy : ∀ q, InRegions (ys ++ ws) q → ¬InRegions (formBlocks (some T)) q := by
    intro q ⟨y, hy, hq⟩ ⟨b, hb, hq'⟩
    have hap : Apart b.1 b.2 y.1 y.2 := by
      rcases List.mem_append.mp hy with hy | hy
      · exact (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).1).2.2 b hb y hy
      · exact (List.pairwise_append.mp hpw).2.2 b (by simp [hb]) y hy
    exact not_apart_of hq' hq (hnw b (by simp [hb])) (hnw y (by
      rcases List.mem_append.mp hy with hy | hy <;> simp [hy])) hap
  refine nodeAt_setEdge hi hn0 hbo hnl hla hs1 fun q hq => ?_
  have hnT : ¬InRegions (formBlocks (some T)) q → ¬InRegions ((Node.mk a ks es).setEdge i o).blocks q :=
    fun h ⟨b, hb, hr⟩ => h ⟨b, hsub b hb, hr⟩
  rcases hq with ⟨y, hy, hr⟩ | h' | ⟨j, -, hj, rfl⟩ | h'
  · simp only [List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact .inl ⟨y, hy, hr⟩
    · exact .inr (hnT (hTy q ⟨y, List.mem_append_left _ hy, hr⟩))
    · exact .inr (hnT (hTy q ⟨y, List.mem_append_right _ hy, hr⟩))
  · exact .inr (hnT fun ⟨b, hb, hr⟩ =>
      (worldM_byte hpre hS hkd hWM (.inr ⟨b, by simp [hb], hr⟩)).2.2 h')
  · exact .inr (hnT fun ⟨b, hb, hr⟩ =>
      worldM_not_self hpre hS hWM ⟨b, by simp [hb], hr⟩ (Clone.inRange_add hj))
  · exact .inr (hnT fun h'' => h' (.inr h''))

/-- **The climb's world**: the halves' blocks and those handed out, the world's, pairwise apart; the parents'
blocks, the world's. -/
theorem up_worldM (hU : Up rt S σ0 m0 f g tf tg hl ctx l kup r ws g' d) :
    ∃ σ bl, WorldM rt σ0 m0 tf σ bl d ∧ KeptRel (rtRel σ0.own) m0.dmem d.dmem ∧
      (∀ b ∈ l.blocks ++ kup.1.block 8 ++ r.blocks ++ ws, b ∈ bl) ∧
      (l.blocks ++ kup.1.block 8 ++ r.blocks ++ ws).Pairwise (fun b b' => Apart b.1 b.2 b'.1 b'.2) ∧
      ∀ q ∈ ctx, (q.1.addr, 640) ∈ bl := by
  obtain ⟨t, h, k, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd, -, -, hk0, hT, hPS, -, -, -, -, -,
    hbl, -, -, -, hWM, hk1, -⟩ := hU
  refine ⟨σ, _, hWM, hk1, fun b hb => (List.mem_append.mp hb).elim
    (fun h' => List.mem_append_left _ (halves_mem hT hPS.ok hbl b h')) (List.mem_append_right _),
    halves_pw hT hPS.ok hbl hWM.2.2.2.2, fun q hq => ?_⟩
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
  rw [← hT]
  exact parent_blk ctx hPS.ok o q hq

/-- **The climb across writes to the blocks handed out and the stack**, the ghosts `Up` reads kept. -/
theorem up_ws (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hU : Up rt S σ0 m0 f g tf tg hl ctx l kup r ws g' d) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → InRegions ws p ∨ scratchRet m0 S p) {g'' : Nat → BitVec 64}
    (hg : ∀ j, UpG j → g'' j = g' j) : Up rt S σ0 m0 f g tf tg hl ctx l kup r ws g'' d' := by
  obtain ⟨t, h, k, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd, hG, hW0, hk0, hT, hPS, hSh, hH, hE,
    hEl, h11, hbl, hla, hSl, hSr, hWM, hk1, hs1, hlen, hnl, hnr, hkb, hocc, hpH, hPH, hpl, hne, hnk, h73, hkey⟩ := hU
  have hkd := hk1
  have hsub := halves_mem hT hPS.ok hbl
  have hws : ∀ p, InRegions ws p → InRegions (formBlocks (some T) ++ ys ++ xs ++ ws) p :=
    fun p ⟨b, hb, hin⟩ => ⟨b, List.mem_append_right _ hb, hin⟩
  -- a byte of the halves' blocks is off the blocks handed out and the stack
  have hoff : ∀ p, InRegions (l.blocks ++ kup.1.block 8 ++ r.blocks) p → ¬R p := fun p ⟨b, hb, hin⟩ hr => by
    rcases hR p hr with h' | h'
    · exact apart_bytes hWM.2.2.2.2 (fun b hb => worldM_nowrap hpre hWM hb) ⟨b, hsub b hb, hin⟩ h'
    · exact (worldM_byte hpre hS hkd hWM (.inr ⟨b, List.mem_append_left _ (hsub b hb), hin⟩)).2.2 h'
  have hin : ∀ {p : BitVec 64} {X : List (BitVec 64 × Nat)}, (∀ b ∈ X, b ∈ l.blocks ++ kup.1.block 8 ++ r.blocks) →
      InRegions X p → InRegions (l.blocks ++ kup.1.block 8 ++ r.blocks) p :=
    fun hX ⟨b, hb, h'⟩ => ⟨b, hX b hb, h'⟩
  obtain ⟨hkb1, hkb2, hkb3, hkb4, hkb5⟩ := hkb
  refine ⟨t, h, k, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd,
    got_congr hG fun j h1 h2 => hg j (.inl ⟨h1, by omega⟩), hW0, hk0, hT, hPS, hSh, hH, hE, hEl, h11, hbl, hla,
    hSl, hSr, worldM_frame hpre hS hkd hWM hk (hdf.trans hWM.2.1) hs fun p hp => (hR p hp).imp (hws p) .inl,
        hk1.trans hk,
    (hs1.trans hs).mono fun p hp => hp.elim id fun h' => (hR p h').elim
      (fun ⟨b, hb, hin⟩ => .inl ⟨b, List.mem_append_right _ hb, hin⟩) fun h' => .inr (.inl h'),
    usizeAt_congr hs hlen fun i hi hr => ?_,
    Clone.nodeAt_congr _ hnl fun p hp => hs p fun hr => hoff p (hin (fun b hb => by simp [hb]) (not_not.mp hp)) hr,
    Clone.nodeAt_congr _ hnr fun p hp => hs p fun hr => hoff p (hin (fun b hb => by simp [hb]) (not_not.mp hp)) hr,
    ⟨hkb1, hkb2, hkb3, hkb4, fun i hi => usizeAt_congr hs (hkb5 i hi) fun t ht hr => ?_⟩, hocc, hpH, hPH, hpl, hne,
    hnk, by rw [hg 73 (by unfold UpG; omega)]; exact h73, by
      rw [hg 62 (by unfold UpG; omega), hg 28 (by unfold UpG; omega)]; exact hkey⟩
  · have hsr : InRange (reg m0 .rdi) 24 (off (reg m0 .rdi) 16 + BitVec.ofNat 64 i) := by
      rw [off, addr_add]; exact Clone.inRange_add (by omega)
    rcases hR _ hr with h' | h'
    · exact worldM_not_self hpre hS hWM (hws _ h') hsr
    · exact (worldM_byte hpre hS hkd hWM (.inl hsr)).2.2 h'
  · rw [off, addr_add] at hr
    exact hoff _ (hin (fun b hb => by simp [hb]) (keyBuf_in hkb1 (Clone.inRange_add (by omega)))) hr

/-- **The climb across `malloc`** from the frame: the world's runtime part, the parents' and `l`'s blocks among
its blocks; the result null, or a new block, one more of the blocks handed out. -/
theorem up_malloc (hpre : AddScaledPre rt S σ0 f g tf tg m0) {Sr : Nat} (hSr : Sr + 368 ≤ S)
    (hU : Up rt S σ0 m0 f g tf tg hl ctx l kup r ws g' d) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 368) :
    ∃ σ bl, WorldM rt σ0 m0 tf σ bl d ∧ (∀ q ∈ ctx, (q.1.addr, 640) ∈ bl) ∧ (∀ b ∈ l.blocks, b ∈ bl) ∧
      ∀ {d' : MachineData} {σ' : RtState} {p : BitVec 64} {sz : Nat}
      {al : BitVec 64 → Prop}, Allocated rt Sr σ σ' d d' p sz al → d'.df = false →
      ∀ {g'' : Nat → BitVec 64}, (∀ j, UpG j → g'' j = g' j) →
        p = 0 ∨ p ≠ 0 ∧ al p ∧ Up rt S σ0 m0 f g tf tg hl ctx l kup r (ws ++ [(p, sz)]) g'' d' := by
  have hS : 368 ≤ S := by omega
  obtain ⟨t, h, k, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd, hG, hW0, hk0, hT, hPS, hSh, hH, hE,
    hEl, h11, hbl, hla, hSl, hSr', hWM, hk1, hs1, hlen, hnl, hnr, hkb, hocc, hpH, hPH, hpl, hne, hnk, h73, hkey⟩ := hU
  have hkd := hk1
  refine ⟨σ, _, hWM, fun q hq => ?_, fun b hb => ?_, ?_⟩
  · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [← hT]
    exact parent_blk ctx hPS.ok o q hq
  · exact List.mem_append_left _ (halves_mem hT hPS.ok hbl b (by simp [hb]))
  intro d' σ' p sz al hal hdf g'' hg
  obtain ⟨hs, hcase⟩ := worldM_malloc hpre hSr hkd hWM hd hal hdf
  rcases hcase with h0 | ⟨hp0, hal', hWM'⟩
  · exact .inl h0
  have hk : KeptRel (rtRel σ.own) d.dmem d'.dmem := hal.1.keep
  have hsub := halves_mem hT hPS.ok hbl
  have hoff : ∀ q, InRegions (l.blocks ++ kup.1.block 8 ++ r.blocks) q →
      ¬¬(InRange (reg m0 .rdi) 24 q ∨ InRegions (formBlocks (some T) ++ ys ++ xs ++ ws) q) :=
    fun q ⟨b, hb, hin⟩ hc => hc (.inr ⟨b, List.mem_append_left _ (hsub b hb), hin⟩)
  have hin : ∀ {q : BitVec 64} {X : List (BitVec 64 × Nat)}, (∀ b ∈ X, b ∈ l.blocks ++ kup.1.block 8 ++ r.blocks) →
      InRegions X q → InRegions (l.blocks ++ kup.1.block 8 ++ r.blocks) q :=
    fun hX ⟨b, hb, h'⟩ => ⟨b, hX b hb, h'⟩
  obtain ⟨hkb1, hkb2, hkb3, hkb4, hkb5⟩ := hkb
  refine .inr ⟨hp0, hal', t, h, k, kb, m, c, T, σr, zs, d0, o, xs, ys, σ', side, pH, nd,
    got_congr hG fun j h1 h2 => hg j (.inl ⟨h1, by omega⟩), hW0, hk0, hT, hPS, hSh, hH, hE, hEl, h11, hbl, hla,
    hSl, hSr', by rw [← List.append_assoc]; exact hWM', hk1.trans_rt hk (fun _ h => h) hWM.1.2,
    (hs1.trans hs).mono fun q hq => hq.elim (fun h' => h'.imp (fun ⟨b, hb, hin⟩ => ⟨b, by
        rw [← List.append_assoc]; exact List.mem_append_left _ hb, hin⟩) id)
      fun h' => .inr (.inr (.inr fun h'' => h' (h''.imp id fun ⟨b, hb, hin⟩ =>
        ⟨b, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)), hin⟩))),
    usizeAt_congr hs hlen fun i hi hr => hr (.inl (by rw [off, addr_add]; exact Clone.inRange_add (by omega))),
    Clone.nodeAt_congr _ hnl fun q hq => hs q (hoff q (hin (fun b hb => by simp [hb]) (not_not.mp hq))),
    Clone.nodeAt_congr _ hnr fun q hq => hs q (hoff q (hin (fun b hb => by simp [hb]) (not_not.mp hq))),
    ⟨hkb1, hkb2, hkb3, hkb4, fun i hi => usizeAt_congr hs (hkb5 i hi) fun t ht => ?_⟩, hocc, hpH, hPH, hpl, hne,
    hnk, by rw [hg 73 (by unfold UpG; omega)]; exact h73, by
      rw [hg 62 (by unfold UpG; omega), hg 28 (by unfold UpG; omega)]; exact hkey⟩
  rw [off, addr_add]
  exact hoff _ (hin (fun b hb => by simp [hb]) (keyBuf_in hkb1 (Clone.inRange_add (by omega))))

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
