module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.SplitModel
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the full parent's split, its new node

A full parent `p` (100) splits at the child's edge `i`: `malloc(640)` gave its right half's block `b` (130,
`us1`). `PSp` states the split against the memory `d1` where the climb's `Up` holds with `b` handed out:
since then memory changed only on the stack, in `b`'s 640 bytes and in the blocks of `p` with `l` at `i` (and,
once the key goes in, of `r`); the stage's facts `C` hold now. The new node's header (`us2`) has no parent and
the length `10 - mid`, the middle key's words read.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq load_usize usize_wrote)
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- A stage's facts: of the parent `p`, the child's index `i`, the parents above `cx`, the split child's halves,
the ghosts and the memory. -/
abbrev SpC := Node → Nat → Path → Node → KV → Node → (Nat → BitVec 64) → DataMem → Prop

/-- A byte of an internal node's own 640 bytes or of its children's blocks: not of its keys' buffers. -/
def OwnKids (n : Node) (q : BitVec 64) : Prop :=
  InRange n.addr 640 q ∨ InRegions (n.edges.map Node.blocks).flatten q

/-- A byte of a child's blocks, of the children's. -/
theorem kids_of {es : List Node} {j : Nat} (hj : j < es.length) {q : BitVec 64} (h : InRegions es[j].blocks q) :
    InRegions (es.map Node.blocks).flatten q := by
  obtain ⟨x, hx, hr⟩ := h
  exact ⟨x, List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem hj), hx⟩, hr⟩

/-- **`OwnKids`, of the node's blocks**, for an internal node. -/
theorem ownKids_in {n : Node} (hsz : Node.size n.edges = 640) {q : BitVec 64} (h : OwnKids n q) :
    InRegions n.blocks q := by
  obtain ⟨a, ks, es⟩ := n
  rcases h with h | ⟨x, hx, hr⟩
  · replace hsz : Node.size es = 640 := hsz
    exact ⟨_, by rw [Clone.blocks_mk]; exact List.mem_cons_self, by dsimp only; rw [hsz]; exact h⟩
  · exact ⟨x, by rw [Clone.blocks_mk]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hx), hr⟩

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- **The full parent splitting**: the climb at `d1` below the full parent `p` (100), its right half's block
(130) handed out, the child's index `i` with the split's ghosts (`SplitI`); since `d1` memory changed only on the
stack, in the new node's 640 bytes, in the own bytes and children of `p` with `l` at `i` (not its keys' buffers) and
(`half`) in `r`'s blocks; the stage's facts `C` now. -/
def PSp (half : Bool) (C : SpC) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  g' 130 ≠ 0 ∧ ∃ p i cx l kup r d1,
    Up rt S σ0 m0 f g tf tg (g' 103).toNat ((p, i) :: cx) l kup r [(g' 130, 640)] g' d1 ∧ g' 100 = p.addr ∧
    g' 101 = l.addr ∧ g' 102 = r.addr ∧ UpKey kup g' ∧ p.keys.length = 11 ∧ (g' 111).toNat = 11 ∧ SplitI i g' ∧
    Kept d1.dmem d.dmem ∧ d.df = false ∧
    SameOutside d1.dmem d.dmem (fun q => scratchRet m0 S q ∨ InRange (g' 130) 640 q ∨
      OwnKids (p.setEdge i l) q ∨ (half = true ∧ InRegions r.blocks q)) ∧
    C p i cx l kup r g' d.dmem

end

/-- The ghosts `PSp` reads but the side's (131, read by its low byte): `Up`'s, the parent's and the halves'
(100 to 111), the new node (130), the index in the half (132), the middle (133). -/
def SpG (j : Nat) : Prop := UpG j ∨ (100 ≤ j ∧ j ≤ 111) ∨ j = 130 ∨ j = 132 ∨ j = 133

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **`insP` in the climb with blocks handed out**: its blocks and those apart, the world's; the right half in
memory. -/
theorem up_insP_ws (hpre : AddScaledPre rt S σ0 f g tf tg m0) {hl : Nat} {p : Node} {i : Nat} {cx : Path}
    {l : Node} {kup : KV} {r : Node} {ws : List (BitVec 64 × Nat)} {g' : Nat → BitVec 64} {d : MachineData}
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r ws g' d) :
    ∃ σ bl, WorldM rt σ0 m0 tf σ bl d ∧ KeptRel (rtRel σ0.own) m0.dmem d.dmem ∧ BlocksOk
        ((insP p i l kup r).blocks ++ ws) ∧
      (∀ b ∈ (insP p i l kup r).blocks ++ ws, b ∈ bl) ∧ NodeAt d.dmem hl none r := by
  obtain ⟨t, h, k, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd, -, -, hk0, hT, hPS, -, -, -, -, -, hbl, -,
    -, -, hWM, hk1, -, -, -, hnr, -⟩ := hU
  have hok := hPS.ok
  have hok' : PathOk cx := fun q hq => hok q (List.mem_cons_of_mem _ hq)
  have hi : i < p.edges.length := (hok _ List.mem_cons_self).2
  have hel : p.edges.length = p.keys.length + 1 := (hok _ List.mem_cons_self).1
  have hP := (insP_blocks hel hi l kup r o (Y := ys ++ xs) (by rw [← List.append_assoc]; exact hbl)).append_right ws
  have hTn : plug cx (p.setEdge i o) = T := hT
  obtain ⟨R, hR⟩ := blocks_plug_perm cx hok'
  have h1 : (formBlocks (some T) ++ ys ++ xs ++ ws).Perm ((((p.setEdge i o).blocks ++ (ys ++ xs)) ++ ws) ++ R) := by
    refine List.perm_iff_count.mpr fun x => ?_
    have := (hR (p.setEdge i o)).count_eq x
    rw [← hTn]
    simp only [formBlocks, List.count_append] at this ⊢
    omega
  have hmem : ∀ b ∈ (insP p i l kup r).blocks ++ ws, b ∈ formBlocks (some T) ++ ys ++ xs ++ ws := fun b hb =>
    h1.mem_iff.mpr (List.mem_append_left _ (hP.mem_iff.mp hb))
  exact ⟨σ, _, hWM, hk1, ⟨(hP.pairwise_iff fun h => apart_symm h).mpr
    (((h1.pairwise_iff fun h => apart_symm h).mp hWM.2.2.2.2).sublist (List.sublist_append_left _ _)),
    fun b hb => worldM_nowrap hpre hWM (hmem b hb)⟩, hmem, hnr⟩

/-- **`PSp` from its parts**, the ghosts it reads as `g'`'s. -/
theorem psp_of (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {half : Bool} {C : SpC} {p : Node}
    {i : Nat} {cx : Path} {l : Node} {kup : KV} {r : Node} {d1 d : MachineData} {g' g'' : Nat → BitVec 64}
    (hU : Up rt S σ0 m0 f g tf tg (g' 103).toNat ((p, i) :: cx) l kup r [(g' 130, 640)] g' d1)
    (hg : ∀ j, SpG j → g'' j = g' j) (h131 : low .W8 (g'' 131) = low .W8 (g' 131)) (h130 : g' 130 ≠ 0)
    (hP : g' 100 = p.addr ∧ g' 101 = l.addr ∧ g' 102 = r.addr ∧ UpKey kup g' ∧ p.keys.length = 11 ∧
      (g' 111).toNat = 11 ∧ SplitI i g')
    (hk : Kept d1.dmem d.dmem) (hdf : d.df = false)
    (hs : SameOutside d1.dmem d.dmem (fun q => scratchRet m0 S q ∨ InRange (g' 130) 640 q ∨
      OwnKids (p.setEdge i l) q ∨ (half = true ∧ InRegions r.blocks q)))
    (hC : C p i cx l kup r g'' d.dmem) : PSp rt S σ0 m0 f g tf tg half C g'' d := by
  obtain ⟨h100, h101, h102, hK, hlen, h111, hmid, hside, hidx⟩ := hP
  have hgg : ∀ j, (100 ≤ j ∧ j ≤ 111) ∨ j = 130 ∨ j = 132 ∨ j = 133 → g'' j = g' j := fun j h => hg j (.inr h)
  have e130 : g'' 130 = g' 130 := hgg 130 (by omega)
  refine ⟨by rw [e130]; exact h130, p, i, cx, l, kup, r, d1, ?_, (hgg 100 (by omega)).trans h100,
    (hgg 101 (by omega)).trans h101, (hgg 102 (by omega)).trans h102,
    upKey_congr hK fun j h1 h2 => hgg j (by omega), hlen, by rw [hgg 111 (by omega)]; exact h111,
    ⟨by rw [hgg 133 (by omega)]; exact hmid, by rw [h131]; exact hside, by rw [hgg 132 (by omega)]; exact hidx⟩, hk,
    hdf, by rw [e130]; exact hs, hC⟩
  rw [hgg 103 (by omega), e130]
  exact up_ws hpre hS hU (fun _ h => h) rfl (R := fun _ => False) (fun _ _ => rfl) (fun _ h => h.elim)
    fun j hj => hg j (.inl hj)

end

/-- **`insP`'s blocks**: the parent's with `l` at the edge, the key's and `r`'s. -/
theorem insP_parts {p : Node} {i : Nat} (hel : p.edges.length = p.keys.length + 1) (hi : i < p.edges.length)
    (l : Node) (kup : KV) (r : Node) :
    (insP p i l kup r).blocks.Perm ((p.setEdge i l).blocks ++ (kup.1.block 8 ++ r.blocks)) :=
  insP_blocks hel hi l kup r l (by simp only [List.append_assoc, List.Perm.refl])

/-- The side's low byte through its 32-bit word. -/
theorem low8_trunc32 (x : BitVec 64) : low .W8 (UnOp.apply .trunc .W32 x) = low .W8 x := by
  simp only [low, UnOp.apply, ext]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, Width.bits]
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **The split's blocks off the stack and the new node**: a byte of the parent with `l` at its edge, or of `r`. -/
theorem split_off (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {hl : Nat} {p : Node} {i : Nat}
    {cx : Path} {l : Node} {kup : KV} {r : Node} {b : BitVec 64} {g' : Nat → BitVec 64} {d : MachineData}
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [(b, 640)] g' d) :
    ∀ q, InRegions (p.setEdge i l).blocks q ∨ InRegions r.blocks q → ¬scratchRet m0 S q ∧ ¬InRange b 640 q := by
  obtain ⟨σ, bl, hWM, hk0, hbo, hbl, -⟩ := up_insP_ws hpre hU
  obtain ⟨hie, hel, -⟩ := up_head hU
  have hP := insP_parts hel hie l kup r
  intro q hq
  obtain ⟨x, hx, hr⟩ : ∃ x ∈ (insP p i l kup r).blocks, InRange x.1 x.2 q := by
    rcases hq with ⟨x, hx, hr⟩ | ⟨x, hx, hr⟩
    · exact ⟨x, hP.mem_iff.mpr (List.mem_append_left _ hx), hr⟩
    · exact ⟨x, hP.mem_iff.mpr (List.mem_append_right _ (List.mem_append_right _ hx)), hr⟩
  refine ⟨(worldM_byte hpre hS hk0 hWM (.inr ⟨x, hbl x (List.mem_append_left _ hx), hr⟩)).2.2, fun hb => ?_⟩
  exact not_apart_of hr hb (hbo.2 x (List.mem_append_left _ hx))
      (hbo.2 _ (List.mem_append_right _ (List.mem_singleton_self _)))
    ((List.pairwise_append.mp hbo.1).2.2 x hx (b, 640) (List.mem_singleton_self _))

/-- **The parent's and the new node's blocks**: the world's, apart. -/
theorem split_pb (hpre : AddScaledPre rt S σ0 f g tf tg m0) {hl : Nat} {p : Node} {i : Nat}
    {cx : Path} {l : Node} {kup : KV} {r : Node} {b : BitVec 64} {g' : Nat → BitVec 64} {d : MachineData}
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [(b, 640)] g' d) :
    ∃ σ bl, WorldM rt σ0 m0 tf σ bl d ∧ KeptRel (rtRel σ0.own) m0.dmem d.dmem ∧ (p.addr, 640) ∈ bl ∧ (b, 640) ∈ bl ∧
      Apart p.addr 640 b 640 ∧ NoWrap p.addr 640 ∧ NoWrap b 640 ∧ ∀ x ∈ (insP p i l kup r).blocks, x ∈ bl := by
  obtain ⟨σ, bl, hWM, hk0, hbo, hbl, -⟩ := up_insP_ws hpre hU
  obtain ⟨hie, -, -⟩ := up_head hU
  have hpm : (p.addr, 640) ∈ (insP p i l kup r).blocks := by
    have := own_blk (insP p i l kup r)
    rwa [insP_size hie] at this
  exact ⟨σ, bl, hWM, hk0, hbl _ (List.mem_append_left _ hpm), hbl _
      (List.mem_append_right _ (List.mem_singleton_self _)),
    (List.pairwise_append.mp hbo.1).2.2 _ hpm (b, 640) (List.mem_singleton_self _), hbo.2 _
        (List.mem_append_left _ hpm),
    hbo.2 _ (List.mem_append_right _ (List.mem_singleton_self _)), fun x hx => hbl x (List.mem_append_left _ hx)⟩

end

/-! ## The new node -/

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- `us3`: the new node's header written (no parent, the length `10 - mid`), the parent intact; three times the
middle (135), the new node's length (136), the middle key's pointer (134) and capacity (137). -/
abbrev CHead : SpC := fun p i cx l _ _ g' d =>
  NodeAt d ((g' 103).toNat + 1) (parOf cx) (p.setEdge i l) ∧ UsizeAt d (g' 130) 0 ∧
    WordAt d (off (g' 130) 538) 2 (10 - midOld i) ∧ (g' 135).toNat = 3 * midOld i ∧
    (g' 136).toNat = 10 - midOld i ∧ ∃ h : midOld i < p.keys.length,
      g' 137 = BitVec.ofNat 64 p.keys[midOld i].1.cap ∧ g' 134 = p.keys[midOld i].1.ptr

end

sym_walk wUs1 := run code jt cuts us1.i us1.S
sym_walk wUs2 := run code jt cuts us2.i us2.S

/-- The ghosts `us2 → us3` sets: the middle key's pointer (134), three times the middle (135), the new node's
length (136), the side's word (131), the middle key's capacity (137). -/
abbrev σUs3 : List (Nat × Sym) :=
  [(134, .loadx 6 16 (.bin .mul .W64 (mid3 133) (.lit 8)) 8), (135, mid3 133),
    (136, .bin .add .W64 (.un (.zext .W16) .W32 (.load 6 538 2)) (.un .not .W64 (.var 133))),
    (131, .un .trunc .W32 (.var 131)), (137, .loadx 6 8 (.bin .mul .W64 (mid3 133) (.lit 8)) 8)]

/-- The frame words `us2 → us3` writes. -/
abbrev limUs2 : List (Nat × Nat × Nat) := [(0, 48, 56), (0, 176, 184), (0, 152, 156)]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **After `malloc(640)` for the full parent's right half**: null stops at `handle_alloc_error`; else `us2`, the
parent and the new node regions. -/
theorem us1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us1 (PUs1 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us2 (PUn rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.us 2) g'' < μ (.us 1) g') st := by
  have hc : Std0 us1 = true := by decide +kernel
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUs1 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  have h130 : g' 130 ≠ 0 := fun h0 => by have := (zero_test (.var 130) hcd.1).mpr h0; cases this
  obtain ⟨-, p, i, cx, l, kup, r, hU, g100, g101, g102, hK, hlen, g111, hSI⟩ := hA.p.resolve_left h130
  have hmem := mem_same hm hA.wf (by decide +kernel)
  have hk' : Kept st.data.dmem st'.data.dmem := fun a h => by rw [hmem]; exact h
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have hg : gOf [] (us1.envAt k g' st.data) = g' := funext fun _ => rfl
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, hap, -, -, -⟩ := split_pb hpre hU
  have e6 : (us2.regions g')[6]? = some (g' 100, 640) := rfl
  have e7 : (us2.regions g')[7]? = some (g' 130, 640) := rfl
  have hU' : Up rt S σ0 m0 f g tf tg (g' 103).toNat ((p, i) :: cx) l kup r [(g' 130, 640)] g' st'.data :=
    up_ws hpre hS hU hk' (df_leaf hm) (R := fun _ => False) (fun a _ => by rw [hmem]; rfl) (fun _ h => h.elim)
      fun _ _ => rfl
  refine .done _ (.inr ⟨_, next_as hA hm hpc (B := us2) (σ := []) (p := 6) (lim := []) (by decide +kernel)
    (by decide +kernel) ?_ (fun q hq => by cases hq) ?_ ?_, mu_cl rfl rfl rfl rfl rfl (by decide) (by decide)⟩)
  · rw [hg]
    refine fresh_worldM_rw hpre hS (hk0.trans hk') (worldM_frame hpre hS hk0 hWM hk' (df_leaf hm |>.trans
        hWM.2.1) (R := fun _ => False) (fun a _ => by rw [hmem]; rfl) fun _ h => h.elim) (by decide +kernel) h17 h5
      ⟨h18, h19, h20, h21⟩ (fun r hr b sz hb => ?_) (fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_)
    · have : r < 8 := by have := regions_lt (B := us2.toCut) hb; have : us2.rs.length = 8 := rfl; omega
      obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
      · rw [e6, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨by decide, by decide, _, hpb, 0, le_refl _, by simp [g100]⟩
      · rw [e7, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨by decide, by decide, _, hbb, 0, le_refl _, by simp⟩
    · have : r < 8 := by have := regions_lt (B := us2.toCut) hb; have : us2.rs.length = 8 := rfl; omega
      have : r2 < 8 := by have := regions_lt (B := us2.toCut) hb2; have : us2.rs.length = 8 := rfl; omega
      obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
      · obtain rfl : r2 = 7 := by omega
        rw [e6, Option.some.injEq, Prod.mk.injEq] at hb
        rw [e7, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hb2
        rw [g100]; exact hap
      · obtain rfl : r2 = 6 := by omega
        rw [e7, Option.some.injEq, Prod.mk.injEq] at hb
        rw [e6, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hb2
        rw [g100]; exact apart_symm hap
  · intro q hq
    simp only [us2, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hq, hg]
    show (BinOp.apply .add .W64 (g' 133) (BinOp.apply .mul .W64 (g' 133) (BitVec.ofNat 64 2))).toNat < 19
    have := midOld_bounds i
    rw [triple_toNat (by rw [hSI.1]; omega), hSI.1]
    omega
  · rw [hg]
    exact ⟨h130, p, i, cx, l, kup, r, hU', g100, g101, g102, hK, hlen, g111, hSI⟩

/-- **The new node's header** (`us2`): no parent, the length `10 - mid`; the middle key's words read. A failed
length check panics. -/
theorem us2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us2 (PUn rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us3
        (PSp rt S σ0 m0 f g tf tg false CHead) g'' st' (rtRel σ0.own) ∧ μ (.us 3) g'' < μ (.us 2) g') st := by
  have hC := ctx hpre hS
  have hc : Std0 us2 = true := by decide +kernel
  obtain ⟨h130, p, i, cx, l, kup, r, hU, g100, g101, g102, hK, hlen, g111, hSI⟩ := hA.p
  obtain ⟨hie, hel, -⟩ := up_head hU
  have hn := up_parent hpre hS hU
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, -⟩ := split_pb hpre hU
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUs2 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
    fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set env := us2.envAt k g' st.data with henv
  have e6 : env.regions[6]? = some (g' 100, 640) := rfl
  have e7 : env.regions[7]? = some (g' 130, 640) := rfl
  have hb6 : env.base 6 = p.addr := (Env.base_eq e6).trans g100
  set mid := midOld i with hmid_def
  have hmb := midOld_bounds i
  have g133 : (g' 133).toNat = mid := hSI.1
  have hmk : mid < p.keys.length := by omega
  have hn' := hn
  obtain ⟨a, ks, es⟩ := p
  change NodeAt st.data.dmem ((g' 103).toNat + 1) (parOf cx) (.mk a ks (es.set i l)) at hn'
  rw [NodeAt.eq_def] at hn'
  replace hlen : ks.length = 11 := hlen
  replace hmk : mid < ks.length := hmk
  -- the parent's length and the middle key's words
  have hl11 : env.load 6 538 2 = BitVec.ofNat 64 11 := by
    refine ProverAsm.Bus.X64.LayoutOf.DyingNext.load_word (by decide) ?_ (by decide)
    show WordAt st.data.dmem (env.base 6 + BitVec.ofNat 64 538) 2 11
    rw [hb6, ← hlen]
    exact hn'.2.1
  obtain ⟨⟨u0, u8, -, -, -, -, -⟩, -⟩ := (hn'.2.2.2.1 _ hmk).1
  rw [off_add, show 8 + 24 * mid + 8 = 16 + 24 * mid by omega] at u8
  have hg : ∀ j, j ∉ [134, 135, 136, 131, 137] → gOf σUs3 env j = g' j := fun j hj => by
    rw [gOf, sv_of_not_mem _ (by simp at hj ⊢; omega)]; rfl
  have e24 := triple8_toNat (x := g' 133) (by omega)
  have g135 : (gOf σUs3 env 135).toNat = 3 * mid := by
    show (BinOp.apply .add .W64 (g' 133) (BinOp.apply .mul .W64 (g' 133) (BitVec.ofNat 64 2))).toNat = _
    rw [triple_toNat (by omega), g133]
  have hlh := len_half (x := g' 133) (by omega) (by omega)
  have g136 : (gOf σUs3 env 136).toNat = 10 - mid := by
    show (BinOp.apply .add .W64 (UnOp.apply (.zext .W16) .W32 (env.load 6 538 2))
      (UnOp.apply .not .W64 (g' 133))).toNat = _
    rw [hl11, hlh.1, g133]
  have g137 : gOf σUs3 env 137 = BitVec.ofNat 64 ks[mid].1.cap := by
    show env.load 6 (8 + (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 133)
      (BinOp.apply .mul .W64 (g' 133) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [e24, g133]
    exact load_usize (by rw [hb6]; exact u0)
  have g134 : gOf σUs3 env 134 = ks[mid].1.ptr := by
    show env.load 6 (16 + (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 133)
      (BinOp.apply .mul .W64 (g' 133) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [e24, g133, load_usize (by rw [hb6]; exact u8), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the new node's header
  have hu0 : UsizeAt st'.data.dmem (g' 130) 0 := by
    have := usize_wrote hm e7 (o := 0) (by decide) (v := .lit 0) (by decide +kernel)
    rw [show ((Sym.lit 0).eval env).toNat = 0 from rfl] at this
    simpa [off] using this
  have hw538 : WordAt st'.data.dmem (off (g' 130) 538) 2 (10 - mid) := by
    rw [← g133]
    exact word16_wrote_sym hm e7 (o := 538) (by decide) (by omega) (v := .un .trunc .W16 (.bin .add .W64
      (.un (.zext .W16) .W32 (.load 6 538 2)) (.un .not .W64 (.var 133))))
      (by show UnOp.apply .trunc .W16 (BinOp.apply .add .W64 (UnOp.apply (.zext .W16) .W32
            (env.load 6 538 2)) (UnOp.apply .not .W64 (g' 133))) = _
          rw [hl11]; exact hlh.2) (by decide +kernel)
  -- memory: the frame and the new node written
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := leaf_region hS hC hA hc hm (l1 := limUs2) (l2 := [(7, 538, 540), (7, 0, 8)])
    (by decide +kernel) (by decide +kernel) (r := 7) e7 hnwb (by decide +kernel)
  have hoff := split_off hpre hS hU
  have hn1 : NodeAt st'.data.dmem ((g' 103).toNat + 1) (parOf cx) ((Node.mk a ks es).setEdge i l) :=
    Clone.nodeAt_congr _ hn fun q hq => hs q fun h => by
      have := hoff q (.inl (not_not.mp hq))
      exact h.elim this.1 this.2
  refine .done _ (.inr ⟨_, next_as hA hm hpc (B := us3) (σ := σUs3) (p := 8)
    (lim := limUs2 ++ [(7, 538, 540), (7, 0, 8)]) (by decide +kernel) (by decide +kernel)
    (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq) ?_ ?_, mu_cl rfl rfl rfl rfl rfl (by decide)
        (by decide)⟩)
  · intro q hq
    simp only [us3, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show (gOf σUs3 env 135).toNat < 19; omega
    · show (gOf σUs3 env 136).toNat < 12; omega
  refine psp_of hpre hS hU (fun j hj => hg j (by unfold SpG UpG at hj; simp; omega))
    (by show low .W8 (UnOp.apply .trunc .W32 (g' 131)) = _; exact low8_trunc32 _) h130
    ⟨g100, g101, g102, hK, hlen, g111, hSI⟩ hk (df_leaf hm |>.trans (up_df hU)) (hs.mono fun q hq =>
      hq.elim .inl fun h => .inr (.inl h)) ⟨?_, ?_, ?_, g135, g136, hmk, g137, g134⟩
  · rw [hg 103 (by decide)]; exact hn1
  · rw [hg 130 (by decide)]; exact hu0
  · rw [hg 130 (by decide)]; exact hw538

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
