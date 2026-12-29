module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentDone
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the parent with room, its new edge and its children's links

At `uf5` the code writes the new edge (the right half `r` at `i + 1`) and the length `L + 1`: the parent is
`insP p i l kup r` but for its children's links from `i + 1` on (`link_init`, `PLink`). It relinks them first
`(L + 1 - i) % 4` at a time (`uh0`, `uh1`), then four at a time (`uq0` to `uq4`), and ends at `v` (`fit_done`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq usize_wrote nodeBlocks)
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk InW)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- **The parent with its new edge and length**: `insP` with the children from `i + 1` on not yet relinked. -/
theorem link_init {d1 d : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64} {ks : List KV}
    {es : List Node} {i : Nat} {l : Node} {kup : KV} {r : Node} (hel : es.length = ks.length + 1)
    (hi : i < es.length) (hroom : ks.length < 11) (hn : NodeAt d1 (h + 1) par (.mk a ks (es.set i l)))
    (hr : NodeAt d1 h none r) (hbo : BlocksOk (insP (.mk a ks es) i l kup r).blocks) {R : BitVec 64 → Prop}
    (hs : SameOutside d1 d R)
    (hR : ∀ q, R q → InRange a 640 q ∨ ¬InRegions (insP (.mk a ks es) i l kup r).blocks q)
    (hgap : Gap d a ks i true true) (hkv : KeyAt d a i kup ∧ ValAt d a i kup)
    (hegap : EGap d a (es.set i l) (i + 1) true) (hnew : UsizeAt d (off a (544 + 8 * (i + 1))) r.addr.toNat)
    (hlen : WordAt d (off a 538) 2 (ks.length + 1)) (hpar : ParAt d a par) :
    LinkAt d h par (insP (.mk a ks es) i l kup r) (i + 1) := by
  rw [NodeAt.eq_def] at hn
  obtain ⟨-, -, -, -, -, hpos⟩ := hn
  obtain ⟨-, hch⟩ := hpos (by omega)
  simp only [Nat.add_sub_cancel] at hch
  have hEl : (es.set i l).length = es.length := List.length_set
  have hE'l : ((es.set i l).insertIdx (i + 1) r).length = es.length + 1 := by
    rw [List.length_insertIdx_of_le_length (by omega), hEl]
  have hsz : Node.size ((es.set i l).insertIdx (i + 1) r) = 640 := by
    have hne : ((es.set i l).insertIdx (i + 1) r) ≠ [] := fun h0 => by rw [h0] at hE'l; simp at hE'l
    simp only [Node.size, hne, ite_false]
  change LinkAt d h par (.mk a (ks.insertIdx i kup) ((es.set i l).insertIdx (i + 1) r)) (i + 1)
  change BlocksOk (Node.mk a (ks.insertIdx i kup) ((es.set i l).insertIdx (i + 1) r)).blocks at hbo
  change ∀ q, R q → InRange a 640 q ∨
    ¬InRegions (Node.mk a (ks.insertIdx i kup) ((es.set i l).insertIdx (i + 1) r)).blocks q at hR
  -- the children: their blocks off the parent's 640 bytes, so kept
  have hkept : ∀ j (hj : j < ((es.set i l).insertIdx (i + 1) r).length) (q' : Option (BitVec 64 × Nat)),
      NodeAt d1 h q' ((es.set i l).insertIdx (i + 1) r)[j] → NodeAt d h q' ((es.set i l).insertIdx (i + 1) r)[j] :=
    fun j hj q' hc => Clone.nodeAt_congr h hc fun q hq => hs q fun hr' => (hR q hr').elim
      (fun h1 => Clone.rest_not_node hbo (Clone.child_in_rest hj (not_not.mp hq)) (by rw [hsz]; exact h1))
      fun h1 => h1 (Clone.inRegions_child hj (not_not.mp hq))
  refine ⟨by rw [List.length_insertIdx_of_le_length (by omega)]; omega,
    by rw [List.length_insertIdx_of_le_length (by omega)]; exact hlen, hpar, gap_insert (by omega) hgap hkv.1 hkv.2,
    by rw [hE'l, List.length_insertIdx_of_le_length (by omega)]; omega, fun j hj => ?_⟩
  rcases Nat.lt_trichotomy j (i + 1) with hlt | rfl | hgt
  · have he : ((es.set i l).insertIdx (i + 1) r)[j] = (es.set i l)[j]'(by omega) :=
      List.getElem_insertIdx_of_lt hlt hj
    refine ⟨?_, fun _ => hkept j hj _ (by rw [he]; exact (hch j (by omega)).2), fun h' => absurd h' (by omega)⟩
    have := hegap j (by omega)
    rw [slot_true' hlt] at this
    rw [he]; exact this
  · refine ⟨by rw [List.getElem_insertIdx_self]; exact hnew, fun h' => absurd h' (by omega),
      fun _ => ⟨none, hkept _ hj none (by rw [List.getElem_insertIdx_self]; exact hr)⟩⟩
  · have he : ((es.set i l).insertIdx (i + 1) r)[j] = (es.set i l)[j - 1]'(by omega) :=
      List.getElem_insertIdx_of_gt hgt hj
    refine ⟨?_, fun h' => absurd h' (by omega),
      fun _ => ⟨some (a, j - 1), hkept j hj _ (by rw [he]; exact (hch (j - 1) (by omega)).2)⟩⟩
    have := hegap (j - 1) (by omega)
    rw [slot_true (by omega), show j - 1 + 1 = j by omega] at this
    rw [he]; exact this

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- **The parent with room relinking its children** from `J` on: the climb at `d1` below `p` (100), the child's
index `i` (110), `p`'s length (111); since `d1` memory changed only on the stack and in `insP`'s blocks, where
`insP` is in memory (`LinkAt`) and has `C`. -/
def PLink (J : Nat) (C : Node → Prop) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ p i cx l kup r d1, Up rt S σ0 m0 f g tf tg (g' 103).toNat ((p, i) :: cx) l kup r [] g' d1 ∧
    g' 100 = p.addr ∧ (g' 110).toNat = i ∧ (g' 111).toNat = p.keys.length ∧ p.keys.length < 11 ∧
    Kept d1.dmem d.dmem ∧ d.df = false ∧
    SameOutside d1.dmem d.dmem (fun q => scratchRet m0 S q ∨ InRegions (insP p i l kup r).blocks q) ∧
    LinkAt d.dmem (g' 103).toNat (parOf cx) (insP p i l kup r) J ∧ i + 1 ≤ J ∧ J ≤ p.keys.length + 2 ∧
    C (insP p i l kup r)

/-- The unrolled loop's counters: from the next child (113) four at a time to the end (125), its edges (124). -/
def QuadG (g' : Nat → BitVec 64) : Prop :=
  g' 125 = BitVec.ofNat 64 ((g' 111).toNat + 2) ∧ (g' 113).toNat + 4 ≤ (g' 111).toNat + 2 ∧
    ((g' 111).toNat + 2 - (g' 113).toNat) % 4 = 0 ∧ g' 124 = off (g' 100) (544 + 8 * (g' 113).toNat)

/-- `uq0`: the children from the next one (113) on, four at a time. -/
def PUq0 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLink rt S σ0 m0 f g tf tg (g' 113).toNat (fun _ => True) g' d ∧ QuadG g'

/-- `uq j`, `uq4`: child `113 + j` (126) loaded. -/
def PUq (j : Nat) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLink rt S σ0 m0 f g tf tg ((g' 113).toNat + j)
    (fun P => ∃ h : (g' 113).toNat + j < P.edges.length, g' 126 = (P.edges[(g' 113).toNat + j]).addr) g' d ∧ QuadG g'

/-- The remainder's counters: the step (121) below the steps (122), `(L + 1 - i) % 4`; the edges from the new
one (120); the end (125), `L + 2`. -/
def RemG (g' : Nat → BitVec 64) : Prop :=
  (g' 113).toNat = (g' 110).toNat + 1 ∧ g' 120 = off (g' 100) (552 + 8 * (g' 110).toNat) ∧
    (g' 121).toNat < (g' 122).toNat ∧ (g' 122).toNat = ((g' 111).toNat + 1 - (g' 110).toNat) % 4 ∧
    g' 125 = BitVec.ofNat 64 ((g' 111).toNat + 2)

/-- `uh0`: the remainder's child `113 + 121`, its edge (119). -/
def PUh0 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLink rt S σ0 m0 f g tf tg ((g' 113).toNat + (g' 121).toNat) (fun _ => True) g' d ∧ RemG g' ∧
    g' 119 = off (g' 120) (8 * (g' 121).toNat)

/-- `uh1`: the remainder's child (123) loaded. -/
def PUh1 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLink rt S σ0 m0 f g tf tg ((g' 113).toNat + (g' 121).toNat)
    (fun P => ∃ h : (g' 113).toNat + (g' 121).toNat < P.edges.length,
      g' 123 = (P.edges[(g' 113).toNat + (g' 121).toNat]).addr) g' d ∧ RemG g'

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **`insP` in the climb**: its blocks apart, the world's; the right half in memory. -/
theorem up_insP (hpre : AddScaledPre rt S σ0 f g tf tg m0) {hl : Nat} {p : Node} {i : Nat} {cx : Path} {l : Node}
    {kup : KV} {r : Node} {g' : Nat → BitVec 64} {d : MachineData}
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [] g' d) :
    ∃ σ bl, WorldM rt σ0 m0 tf σ bl d ∧ KeptRel (rtRel σ0.own) m0.dmem d.dmem ∧ BlocksOk (insP p i l kup r).blocks ∧
      (∀ b ∈ (insP p i l kup r).blocks, b ∈ bl) ∧ NodeAt d.dmem hl none r := by
  obtain ⟨t, h, k, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd, -, -, hk0, hT, hPS, -, -, -, -, -, hbl, -,
    -, -, hWM, hk1, -, -, -, hnr, -⟩ := hU
  have hok := hPS.ok
  have hok' : PathOk cx := fun q hq => hok q (List.mem_cons_of_mem _ hq)
  have hi : i < p.edges.length := (hok _ List.mem_cons_self).2
  have hel : p.edges.length = p.keys.length + 1 := (hok _ List.mem_cons_self).1
  have hP := insP_blocks hel hi l kup r o (Y := ys ++ xs) (by rw [← List.append_assoc]; exact hbl)
  have hTn : plug cx (p.setEdge i o) = T := hT
  obtain ⟨R, hR⟩ := blocks_plug_perm cx hok'
  have hpw := hWM.2.2.2.2
  have h1 : (formBlocks (some T) ++ ys ++ xs ++ []).Perm (((p.setEdge i o).blocks ++ (ys ++ xs)) ++ R) := by
    refine List.perm_iff_count.mpr fun x => ?_
    have := (hR (p.setEdge i o)).count_eq x
    rw [← hTn]
    simp only [formBlocks, List.append_nil, List.count_append] at this ⊢
    omega
  have hmem : ∀ b ∈ (insP p i l kup r).blocks, b ∈ formBlocks (some T) ++ ys ++ xs ++ [] := fun b hb => by
    rcases List.mem_append.mp (hP.mem_iff.mp hb) with hb | hb
    · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
      show b ∈ T.blocks
      rw [← hTn]; exact blocks_plug cx _ hok' b hb
    · simp only [List.mem_append] at hb ⊢; tauto
  refine ⟨σ, _, hWM, hk1, ⟨(hP.pairwise_iff fun h => apart_symm h).mpr
    (((h1.pairwise_iff fun h => apart_symm h).mp hpw).sublist (List.sublist_append_left _ _)),
    fun b hb => worldM_nowrap hpre hWM (hmem b hb)⟩, hmem, hnr⟩

end

/-- The tests on the child's index `i` and the length `L` at `uf5`, and the length word `L + 1`. -/
theorem uf5_cmp : ∀ i ≤ 10, ∀ L ≤ 10, i ≤ L →
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 (i + 1)) (BinOp.apply .add .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 2)) =
      true ∧
    CmpOp.apply .ult .W32 (BinOp.apply .sub .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 i)) (BitVec.ofNat 64 3) =
      decide (L - i < 3) ∧
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32
      (UnOp.apply .trunc .W32 (BitVec.ofNat 64 L)) (BitVec.ofNat 64 i)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3))
      (BitVec.ofNat 64 0) = decide ((L + 1 - i) % 4 = 0) ∧
    (BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32
      (UnOp.apply .trunc .W32 (BitVec.ofNat 64 L)) (BitVec.ofNat 64 i)) (BitVec.ofNat 64 1))
          (BitVec.ofNat 64 3)).toNat =
      (L + 1 - i) % 4 ∧
    UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 1))) =
      BitVec.ofNat 64 (L + 1) := by
  decide +kernel

/-- `insP`'s node is an internal node's 640 bytes. -/
theorem insP_size {p : Node} {i : Nat} (hi : i < p.edges.length) (l : Node) (kup : KV) (r : Node) :
    Node.size (insP p i l kup r).edges = 640 := by
  obtain ⟨a, ks, es⟩ := p
  simp only [Node.edges] at hi
  have hne : ((es.set i l).insertIdx (i + 1) r) ≠ [] := fun h0 => by
    have := congrArg List.length h0
    rw [List.length_insertIdx_of_le_length (by simp; omega)] at this
    simp at this
  simp only [insP, Node.edges, Node.size, hne, ite_false]

/-- A byte of `insP`'s 640 bytes is of its blocks. -/
theorem insP_own {p : Node} {i : Nat} (hi : i < p.edges.length) {l : Node} {kup : KV} {r : Node} {q : BitVec 64}
    (h : InRange p.addr 640 q) : InRegions (insP p i l kup r).blocks q :=
  ⟨_, own_blk _, by rw [insP_size hi]; exact h⟩

/-- Edge `j`'s slot, as the code computes it. -/
theorem edge_at (p : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)))
      (BitVec.ofNat 64 544) = off p (544 + 8 * j) := by
  rw [add_eq, add_eq, mul_eq, off, ← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add,
    show j * 8 + 544 = 544 + 8 * j by omega]

/-- The edges from the new one, as the code computes them. -/
theorem edge_new (p : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 p (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 552)) = off p (552 + 8 * i) := by
  rw [add_eq, add_eq, mul_eq, off, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, show i * 8 + 552 = 552 + 8 * i by omega]

/-- The parent's length word `L + 1`, as `uf5` writes it. -/
abbrev lenS1 : Sym := .un .trunc .W16 (.un .trunc .W32 (.bin .add .W64 (.var 111) (.lit 1)))

/-- The ghosts `uf5 → uq0` sets: the end (125), the four edges (124). -/
abbrev σUq0 : List (Nat × Sym) :=
  [(125, .bin .add .W64 (.var 111) (.lit 2)),
    (124, .bin .add .W64 (.bin .add .W64 (.var 100) (.bin .mul .W64 (.var 113) (.lit 8))) (.lit 544))]

/-- The remainder's edges from the new one. -/
abbrev s120 : Sym := .bin .add .W64 (.var 100) (.bin .add .W64 (.bin .mul .W64 (.var 110) (.lit 8)) (.lit 552))

/-- The ghosts `uf5 → uh0` sets: the edges from the new one (120), the step (121), the end (125), the steps
(122), the edge (119). -/
abbrev σUh0 : List (Nat × Sym) :=
  [(120, s120), (121, .lit 0), (125, .bin .add .W64 (.var 111) (.lit 2)),
    (122, .bin .and .W32 (.bin .add .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 111)) (.var 110)) (.lit 1)) (.lit 3)),
    (119, .bin .add .W64 s120 (.bin .mul .W64 (.lit 0) (.lit 8)))]

/-- The frame words `uf5`'s leaves write: the new edge and the length. -/
abbrev limUf5 : List (Nat × Nat × Nat) := [(7, 0, 2), (6, 0, 8)]

sym_walk wUf5 := run code jt cuts uf5.i uf5.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The new edge and the length** (`uf5`): on to the remainder's relinks (`uh0`) or the unrolled ones
(`uq0`). -/
theorem uf5_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf5 (PUf5 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uq0 (PUq0 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ .uq0 g'' < μ (.uf 5) g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uh0 (PUh0 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ .uh0 g'' < μ (.uf 5) g'))
      st := by
  have hc : Std0 uf5 = true := by decide +kernel
  obtain ⟨⟨p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, g110, g111, hroom, hk, hdf, hs0, hgap, hegap, hlen,
    hpar, hkw⟩, hFG, g117, g118⟩ := hA.p
  obtain ⟨g112, g113, g116⟩ := hFG
  have hKV := hkw rfl
  obtain ⟨hie, hel, -⟩ := up_head hU
  obtain ⟨σ, bl, hWM, hk0, hpb, hbufs, hhalves⟩ := up_pmem hpre hS hU
  obtain ⟨σ', bl', hWM', hk0', hbo, hPbl, hr⟩ := up_insP hpre hU
  have hpar1 := up_parent hpre hS hU
  obtain ⟨kb1, -, -, -, -⟩ := up_keyBuf hU
  have hnw : NoWrap p.addr 640 := worldM_nowrap hpre hWM hpb
  have hnw' := hnw
  unfold NoWrap at hnw'
  set L := p.keys.length with hLdef
  have hiL : i ≤ L := by omega
  have e110 : g' 110 = BitVec.ofNat 64 i := by rw [← g110, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e111 : g' 111 = BitVec.ofNat 64 L := by rw [← g111, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e113 : g' 113 = BitVec.ofNat 64 (i + 1) := by rw [g113, g110]
  obtain ⟨c0, c1, c2, c3, c4⟩ := uf5_cmp i (by omega) L (by omega) hiL
  set env := uf5.envAt k g' st.data with henv
  have e117 : g' 117 = off p.addr (544 + 8 * (i + 1)) := by
    rw [g117, g100, g110, show 552 + 8 * i = 544 + 8 * (i + 1) by omega]
  have e118 : g' 118 = off p.addr 538 := by rw [g118, g100]
  have r6 : env.regions[6]? = some (g' 117, 8) := rfl
  have r7 : env.regions[7]? = some (g' 118, 2) := rfl
  have t117 : (g' 117).toNat = p.addr.toNat + (544 + 8 * (i + 1)) := by rw [e117, off, toNat_add_ofNat _ _ (by omega)]
  have t118 : (g' 118).toNat = p.addr.toNat + 538 := by rw [e118, off, toNat_add_ofNat _ _ (by omega)]
  -- the leaf's bytes: the new edge's slot and the length word
  let W : BitVec 64 → Prop := fun q =>
    (p.addr.toNat + (544 + 8 * (i + 1)) ≤ q.toNat ∧ q.toNat < p.addr.toNat + (552 + 8 * (i + 1))) ∨
      (p.addr.toNat + 538 ≤ q.toNat ∧ q.toNat < p.addr.toNat + 540)
  have hcls : ∀ q, InLim env limUf5 q → W q := by
    intro q ⟨qq, hq, b', sz, hb', h1, h2⟩
    simp only [limUf5, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [r7, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      dsimp only at h1 h2; rw [t118] at h1 h2; dsimp only [W]; omega
    · rw [r6, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      dsimp only at h1 h2; rw [t117] at h1 h2; dsimp only [W]; omega
  have hWP : ∀ q, W q → InRange p.addr 640 q := fun q h => (inRange_iff hnw).mpr (by dsimp only [W] at h; omega)
  have hraw : ∀ y, y < 640 → (y < 538 ∨ 540 ≤ y) → (y < 544 + 8 * (i + 1) ∨ 552 + 8 * (i + 1) ≤ y) →
      ¬W (p.addr + BitVec.ofNat 64 y) := fun y hy h1 h2 h => by
    dsimp only [W] at h; rw [toNat_add_ofNat _ _ (by omega)] at h; omega
  have hoff : ∀ o t, o + t < 640 → (o + t < 538 ∨ 540 ≤ o + t) →
      (o + t < 544 + 8 * (i + 1) ∨ 552 + 8 * (i + 1) ≤ o + t) → ¬W (off p.addr o + BitVec.ofNat 64 t) :=
    fun o t h1 h2 h3 => by rw [off, addr_add]; exact hraw _ h1 h2 h3
  have hout : ∀ q, ¬InRange p.addr 640 q → ¬W q := fun q h1 h2 => h1 (hWP q h2)
  -- the parent at a leaf of the walk
  have hlink : ∀ {Sy : SState} {st' : MachineState}, Match env Sy st'.data → writesWithin Sy limUf5 = true →
      (∀ t < 8, findWrite 6 (0 + t) Sy.mem = some (.var 102, t)) →
      (∀ t < 2, findWrite 7 (0 + t) Sy.mem = some (lenS1, t)) → ∀ g'' : Nat → BitVec 64,
      (∀ j, UpG j ∨ (100 ≤ j ∧ j ≤ 111) → g'' j = g' j) →
      PLink rt S σ0 m0 f g tf tg (i + 1) (fun _ => True) g'' st'.data := by
    intro Sy st' hm hw w6 w7 g'' hg
    have hs : SameOutside st.data.dmem st'.data.dmem W :=
      (hm.sameOutside_within hA.wf hw).mono fun q h => hcls q h
    have hnew : UsizeAt st'.data.dmem (off p.addr (544 + 8 * (i + 1))) r.addr.toNat := by
      have := usize_wrote hm r6 (o := 0) (by omega) w6
      rwa [e117, off_add, Nat.add_zero, show ((Sym.var 102).eval env).toNat = r.addr.toNat by
        show (g' 102).toNat = _; rw [g102]] at this
    have hlen' : WordAt st'.data.dmem (off p.addr 538) 2 (L + 1) := by
      have := word16_wrote_sym hm r7 (o := 0) (by omega) (show L + 1 < 2 ^ 16 by omega) (v := lenS1) (by
        show UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (g' 111) (BitVec.ofNat 64 1))) = _
        rw [e111]; exact c4) w7
      rwa [e118, off_add, Nat.add_zero] at this
    obtain ⟨⟨hh, hkw2⟩, hv⟩ := hKV
    have hgap' : Gap st'.data.dmem p.addr p.keys i true true := gap_frame hgap hs fun j hj => by
      have hsl : slot true i j ≤ 10 := by unfold slot; split <;> simp_all <;> omega
      refine ⟨fun t ht => hoff _ _ (by omega) (by omega) (by omega), fun t ht => hoff _ _ (by omega) (by omega)
        (by omega), fun u hu => ?_⟩
      have hb : InBufs p.keys (p.keys[j].1.ptr + BitVec.ofNat 64 u) := ⟨j, hj, Clone.inRange_add hu⟩
      exact hout _ (hbufs _ hb).2
    have hKV' : KeyAt st'.data.dmem p.addr i kup ∧ ValAt st'.data.dmem p.addr i kup := by
      refine ⟨Clone.usizesAt_congr hs ⟨hh, hkw2⟩ (fun t ht => hoff _ _ (by omega) (by omega) (by omega))
        fun u hu => ?_, Clone.esAt_congr hs hv fun t ht => hoff _ _ (by omega) (by omega) (by omega)⟩
      obtain ⟨b, hb, hin⟩ := keyBuf_in kb1 (Clone.inRange_add hu)
      obtain ⟨hbl, hap⟩ := hhalves b (by simp [hb])
      exact hout _ fun h => not_apart_of h hin hnw (worldM_nowrap hpre hWM hbl) hap
    have hegap' : EGap st'.data.dmem p.addr (p.edges.set i l) (i + 1) true := fun j hj => by
      have hj' : j < L + 1 := by simp at hj; omega
      have hsl : slot true (i + 1) j ≠ i + 1 ∧ slot true (i + 1) j ≤ L + 1 := by
        unfold slot; split <;> simp_all <;> omega
      exact Clone.usizeAt_congr hs (hegap j hj) fun t ht => hoff _ _ (by omega) (by omega) (by omega)
    have hpar' := parAt_congr hpar hs (fun t ht => hraw t (by omega) (by omega) (by omega))
      fun t ht => hoff _ _ (by omega) (by omega) (by omega)
    have hscr : ∀ q, scratchRet m0 S q → ¬InRegions (insP p i l kup r).blocks q := fun q h ⟨b, hb, hin⟩ =>
      (worldM_byte hpre hS hk0' hWM' (.inr ⟨b, hPbl b hb, hin⟩)).2.2 h
    have hs1 : SameOutside d1.dmem st'.data.dmem (fun q => (InRange p.addr 640 q ∨ scratchRet m0 S q) ∨ W q) :=
      hs0.trans hs
    obtain ⟨a, ks, es⟩ := p
    have hLink := link_init (h := (g' 103).toNat) (par := parOf cx) (kup := kup) hel hie hroom hpar1 hr hbo hs1
      (fun q hq => by
        rcases hq with (h' | h') | h'
        · exact .inl h'
        · exact .inr (hscr q h')
        · exact .inl (hWP q h')) hgap' hKV' hegap' hnew hlen' hpar'
    refine ⟨.mk a ks es, i, cx, l, kup, r, d1, ?_, (hg 100 (.inr ⟨le_rfl, by omega⟩)).trans g100,
      by rw [hg 110 (.inr ⟨by omega, by omega⟩)]; exact g110, by rw [hg 111 (.inr ⟨by omega, le_rfl⟩)]; exact g111,
      hroom, hk.trans (hm.kept_ro hA.wf), (df_leaf hm).trans hdf, hs1.mono fun q hq => ?_, ?_, le_rfl,
      by omega, trivial⟩
    · rw [hg 103 (.inr ⟨by omega, by omega⟩)]
      exact up_ws hpre hS hU (fun _ h => h) rfl (R := fun _ => False) (fun _ _ => rfl) (fun _ h => h.elim)
        fun j hj => hg j (.inl hj)
    · rcases hq with (h' | h') | h'
      · exact .inr (insP_own hie h')
      · exact .inl h'
      · exact .inr (insP_own hie (hWP q h'))
    · rw [hg 103 (.inr ⟨by omega, by omega⟩)]; exact hLink
  -- the dirty bytes at the next cut: the parent's, outer memory or the heap part
  have hdirty : ∀ {B : Cut2} {gB : Nat → BitVec 64} {D : MachineData} (q : BitVec 64), W q →
      InLim (B.envAt k gB D) B.dirty q ∨ Hp σ0 m0 gB q ∨ Out 368 (xs0 m0 tf) σ0 S m0 q ∨ Unm m0 q := fun q h =>
    .inr ((worldM_out hWM ⟨_, hpb, hWP q h⟩ (g' := _)).elim (fun h => .inr (.inl h)) .inl)
  have hsplit : ∀ qq ∈ uf5.dirty ++ limUf5, (qq.1 = 6 ∧ qq.2.2 ≤ 8) ∨ (qq.1 = 7 ∧ qq.2.2 ≤ 2) ∨
      qq ∈ ([(0, 0, 368), (5, 0, 24)] : List (Nat × Nat × Nat)) := by decide +kernel
  have hW67 : ∀ (qq : Nat × Nat × Nat) (b' : BitVec 64) (sz : Nat) (q : BitVec 64),
      (qq.1 = 6 ∧ qq.2.2 ≤ 8) ∨ (qq.1 = 7 ∧ qq.2.2 ≤ 2) → env.regions[qq.1]? = some (b', sz) →
      b'.toNat + qq.2.1 ≤ q.toNat → q.toNat < b'.toNat + qq.2.2 → W q := by
    intro qq b' sz q hq hb' h1 h2
    rcases hq with ⟨h6, hq2⟩ | ⟨h7, hq2⟩
    · rw [h6, r6, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [t117] at h1 h2; dsimp only [W]; omega
    · rw [h7, r7, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [t118] at h1 h2; dsimp only [W]; omega
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUf5 ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · exfalso
    have h : (!CmpOp.apply .ult .W32 (g' 113) (BinOp.apply .add .W64 (g' 111) (BitVec.ofNat 64 2))) = true := hcd.1
    rw [e113, e111, c0] at h
    exact Bool.false_ne_true h
  · exfalso
    have h1 : CmpOp.apply .ult .W32 (BinOp.apply .sub .W64 (g' 111) (g' 110)) (BitVec.ofNat 64 3) = true := hcd.1
    have h2 : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32
      (UnOp.apply .trunc .W32 (g' 111)) (g' 110)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3))
          (BitVec.ofNat 64 0) = true :=
      hcd.2.1
    rw [e111, e110, c1] at h1
    rw [e111, e110, c2] at h2
    simp at h1 h2
    omega
  · -- four at a time
    have h1 : CmpOp.apply .ult .W32 (BinOp.apply .sub .W64 (g' 111) (g' 110)) (BitVec.ofNat 64 3) = false := hcd.1
    have h2 : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32
      (UnOp.apply .trunc .W32 (g' 111)) (g' 110)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3))
          (BitVec.ofNat 64 0) = true :=
      hcd.2.1
    rw [e111, e110, c1] at h1
    rw [e111, e110, c2] at h2
    simp at h1 h2
    set g'' := gOf σUq0 env with hg''
    have hg : ∀ j, j ≠ 124 → j ≠ 125 → g'' j = g' j := fun j j1 j2 => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have h124 : g'' 124 = off p.addr (544 + 8 * (i + 1)) := by
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 100) (BinOp.apply .mul .W64 (g' 113) (BitVec.ofNat 64 8)))
        (BitVec.ofNat 64 544) = _
      rw [g100, e113, edge_at]
    have h125 : g'' 125 = BitVec.ofNat 64 (L + 2) := by
      show BinOp.apply .add .W64 (g' 111) (BitVec.ofNat 64 2) = _
      rw [e111, add_eq, ← BitVec.ofNat_add]
    have h113 : (g'' 113).toNat = i + 1 := by rw [hg 113 (by decide) (by decide), e113, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    have h100 : g'' 100 = p.addr := (hg 100 (by decide) (by decide)).trans g100
    have h17' : g'' 17 = rspOf m0 - BitVec.ofNat 64 368 := (hg 17 (by decide) (by decide)).trans h17
    refine .done _ (.inl ⟨g'', At2.nextOut hA hm hpc (B := uq0) (σ := σUq0) (p := 6) (lim := limUf5)
      (by decide +kernel) ?_ ?_ (fun q hq => alignB_bd hpre hS (c := uq0) (by decide +kernel) h17' q hq) ?_
      ⟨by rw [h113]; exact hlink hm (by decide +kernel) (by decide +kernel) (by decide +kernel) g'' fun j hj =>
        hg j (by unfold UpG at hj; omega) (by unfold UpG at hj; omega), ?_⟩, mu_cl (x := 0)
            (y := 5 * upC (g'' 113) + 4) rfl rfl rfl rfl rfl (by decide) (by simp only [QB, upC]; omega)⟩)
    · refine fresh2_kept (fresh_worldM_rw hpre hS hk0 hWM (B := uq0) (by decide +kernel) h17'
        ((hg 5 (by decide) (by decide)).trans h5)
        ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
          (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩
        (fun r' hr b sz hb => ?_) (fun r' r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_)) (hk.trans (hm.kept_ro hA.wf))
      · have : r' < 7 := by have := regions_lt (B := uq0.toCut) hb; have : uq0.rs.length = 7 := rfl; omega
        obtain rfl : r' = 6 := by omega
        rw [show (uq0.regions g'')[6]? = some (g'' 124, 32) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨by decide, by decide, _, hpb, 544 + 8 * (i + 1), by omega, by rw [h124]⟩
      · have : r' < 7 := by have := regions_lt (B := uq0.toCut) hb; have : uq0.rs.length = 7 := rfl; omega
        have : r2 < 7 := by have := regions_lt (B := uq0.toCut) hb2; have : uq0.rs.length = 7 := rfl; omega
        omega
    · intro q hq
      simp only [uq0, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      show BinOp.apply .add .W64 (g'' 100) (BinOp.apply .mul .W64 (g'' 113) (BitVec.ofNat 64 8)) =
        g'' 124 + BitVec.ofInt 64 (-544)
      show _ = BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 100) (BinOp.apply .mul .W64 (g' 113)
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) + BitVec.ofInt 64 (-544)
      rw [hg 100 (by decide) (by decide), hg 113 (by decide) (by decide), add_eq (BinOp.apply .add .W64 _ _),
        BitVec.add_assoc, show BitVec.ofNat 64 544 + BitVec.ofInt 64 (-544) = 0#64 by decide, BitVec.add_zero]
    · rintro q (⟨qq, hq, b', sz, hb', h1', h2'⟩ | h')
      · rcases hsplit qq hq with hq' | hq' | hq'
        · exact hdirty q (hW67 qq b' sz q (.inl hq') hb' h1' h2')
        · exact hdirty q (hW67 qq b' sz q (.inr hq') hb' h1' h2')
        · exact .inl (covered_all (σ := σUq0) (ex := []) (fun _ _ => rfl) (by decide +kernel)
            ⟨qq, hq', b', sz, hb', h1', h2'⟩)
      · exact .inr (.inl h')
    · rw [← hg'']
      refine ⟨by rw [h125, hg 111 (by decide) (by decide), g111], ?_, ?_, ?_⟩
      · rw [h113, hg 111 (by decide) (by decide), g111]; omega
      · rw [h113, hg 111 (by decide) (by decide), g111]; omega
      · rw [h124, h113, h100]
  · -- the remainder first
    have h2 : CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32
      (UnOp.apply .trunc .W32 (g' 111)) (g' 110)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3))
          (BitVec.ofNat 64 0) = false :=
      hcd.1
    rw [e111, e110, c2] at h2
    simp at h2
    set g'' := gOf σUh0 env with hg''
    have hg : ∀ j, j ∉ [119, 120, 121, 122, 125] → g'' j = g' j := fun j hj => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp at hj ⊢; omega)]; rfl
    have h120 : g'' 120 = off p.addr (552 + 8 * i) := by
      show BinOp.apply .add .W64 (g' 100) (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g' 110) (BitVec.ofNat 64 8))
        (BitVec.ofNat 64 552)) = _
      rw [g100, e110, edge_new]
    have h121 : g'' 121 = BitVec.ofNat 64 0 := rfl
    have h119 : g'' 119 = off (g'' 120) (8 * (g'' 121).toNat) := by
      show BinOp.apply .add .W64 (g'' 120) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 8)) = _
      rw [add_eq, off]
      rfl
    have h122 : (g'' 122).toNat = (L + 1 - i) % 4 := by
      show (BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32
        (UnOp.apply .trunc .W32 (g' 111)) (g' 110)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3)).toNat = _
      rw [e111, e110, c3]
    have h113 : (g'' 113).toNat = i + 1 := by rw [hg 113 (by decide), e113, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    have h17' : g'' 17 = rspOf m0 - BitVec.ofNat 64 368 := (hg 17 (by decide)).trans h17
    have t119 : g'' 119 = off p.addr (552 + 8 * i) := by
      rw [h119, h120, h121, off_add, show (BitVec.ofNat 64 0).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
    refine .done _ (.inr ⟨g'', At2.nextOut hA hm hpc (B := uh0) (σ := σUh0) (p := 6) (lim := limUf5)
      (by decide +kernel) ?_ ?_ (fun q hq => alignB_bd hpre hS (c := uh0) (by decide +kernel) h17' q hq) ?_
      ⟨by rw [h113, show (g'' 121).toNat = 0 from rfl]
          exact hlink hm (by decide +kernel) (by decide +kernel) (by decide +kernel) g'' fun j hj =>
            hg j (by unfold UpG at hj; simp; omega),
        ⟨by rw [← hg'', h113, hg 110 (by decide), g110],
          by rw [← hg'', h120, hg 100 (by decide), g100, hg 110 (by decide), g110],
          by rw [← hg'', show (g'' 121).toNat = 0 from rfl, h122]; omega,
          by rw [← hg'', h122, hg 111 (by decide), g111, hg 110 (by decide), g110],
          by rw [← hg'', hg 111 (by decide), g111]; show BinOp.apply .add .W64 (g' 111) (BitVec.ofNat 64 2) = _
             rw [e111, add_eq, ← BitVec.ofNat_add]⟩, h119⟩, mu_cl (x := 0)
                 (y := 2 * upC (g'' 121) + 1) rfl rfl rfl rfl rfl (by decide) (by simp only [QB, upC]; omega)⟩)
    · refine fresh2_kept (fresh_worldM_rw hpre hS hk0 hWM (B := uh0) (by decide +kernel) h17'
        ((hg 5 (by decide)).trans h5)
        ⟨(hg 18 (by decide)).trans h18, (hg 19 (by decide)).trans h19,
          (hg 20 (by decide)).trans h20, (hg 21 (by decide)).trans h21⟩
        (fun r' hr b sz hb => ?_) (fun r' r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_)) (hk.trans (hm.kept_ro hA.wf))
      · have : r' < 7 := by have := regions_lt (B := uh0.toCut) hb; have : uh0.rs.length = 7 := rfl; omega
        obtain rfl : r' = 6 := by omega
        rw [show (uh0.regions g'')[6]? = some (g'' 119, 8) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨by decide, by decide, _, hpb, 552 + 8 * i, by omega, by rw [t119]⟩
      · have : r' < 7 := by have := regions_lt (B := uh0.toCut) hb; have : uh0.rs.length = 7 := rfl; omega
        have : r2 < 7 := by have := regions_lt (B := uh0.toCut) hb2; have : uh0.rs.length = 7 := rfl; omega
        omega
    · intro q hq
      simp only [uh0, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      show BinOp.apply .add .W64 (g'' 120) (BinOp.apply .mul .W64 (g'' 121) (BitVec.ofNat 64 8)) =
        g'' 119 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · rintro q (⟨qq, hq, b', sz, hb', h1', h2'⟩ | h')
      · rcases hsplit qq hq with hq' | hq' | hq'
        · exact hdirty q (hW67 qq b' sz q (.inl hq') hb' h1' h2')
        · exact hdirty q (hW67 qq b' sz q (.inr hq') hb' h1' h2')
        · exact .inl (covered_all (σ := σUh0) (ex := []) (fun _ _ => rfl) (by decide +kernel)
            ⟨qq, hq', b', sz, hb', h1', h2'⟩)
      · exact .inr (.inl h')

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
