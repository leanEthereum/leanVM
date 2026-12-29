module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ClimbU
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the parent with room, its keys and values moved

The parent `p` (100) with room takes the key going up at the child's edge `i` (110): its keys and values
from `i` on move a slot on (`uf0` to `uf2`, as the leaf's in `lf1`, `lf2`). `PFit` states it against the
memory `d1` at `uf0`, where the climb's `Up` holds: since then memory changed only in `p`'s 640 bytes and
on the stack; `p`'s keys at their slots (`Gap`), its edges (`EGap`, from `i + 1` on an edge on once moved),
its length and parent link as at `d1`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq cmp_ult16)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- **The parent's edges** `es` at their slots: from `s` on an edge on if moved (`me`). -/
def EGap (d : DataMem) (a : BitVec 64) (es : List Node) (s : Nat) (me : Bool) : Prop :=
  ∀ j (hj : j < es.length), UsizeAt d (off a (544 + 8 * slot me s j)) es[j].addr.toNat

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- **The parent with room, its slots moving** (`mk`, `mv`, `me`: the keys, values, edges moved; `kw`: the key
going up written at `i`): the climb at `d1` below `p` (100), the child's index `i` (110), `p`'s length (111); since
`d1` memory changed only in `p`'s 640 bytes and on the stack. -/
def PFit (mk mv me kw : Bool) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ p i cx l kup r d1, Up rt S σ0 m0 f g tf tg (g' 103).toNat ((p, i) :: cx) l kup r [] g' d1 ∧
    g' 100 = p.addr ∧ g' 101 = l.addr ∧ g' 102 = r.addr ∧ UpKey kup g' ∧ (g' 110).toNat = i ∧
    (g' 111).toNat = p.keys.length ∧ p.keys.length < 11 ∧ Kept d1.dmem d.dmem ∧ d.df = false ∧
    SameOutside d1.dmem d.dmem (fun q => InRange p.addr 640 q ∨ scratchRet m0 S q) ∧
    Gap d.dmem p.addr p.keys i mk mv ∧ EGap d.dmem p.addr (p.edges.set i l) (i + 1) me ∧
    WordAt d.dmem (off p.addr 538) 2 p.keys.length ∧ ParAt d.dmem p.addr (parOf cx) ∧
    (kw = true → KeyAt d.dmem p.addr i kup ∧ ValAt d.dmem p.addr i kup)

/-- The fit's ghosts from the child's index (110): three times it (112), the next index (113), the key's slot
(116). -/
def FitG (g' : Nat → BitVec 64) : Prop :=
  g' 112 = BitVec.ofNat 64 (3 * (g' 110).toNat) ∧ g' 113 = BitVec.ofNat 64 ((g' 110).toNat + 1) ∧
    g' 116 = off (g' 100) (8 + 24 * (g' 110).toNat)

/-- `uf1`: the keys moved; `24 · (i + 1)` (114) and the values' size (115). -/
def PUf1 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  PFit rt S σ0 m0 f g tf tg true false false false g' d ∧ FitG g' ∧
    g' 114 = BitVec.ofNat 64 (24 * ((g' 110).toNat + 1)) ∧
    g' 115 = BitVec.ofNat 64 (24 * ((g' 111).toNat - (g' 110).toNat))

/-- `uf2`, `uf3`: the keys and values moved. -/
def PUf2 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  PFit rt S σ0 m0 f g tf tg true true false false g' d ∧ FitG g'

end

/-- The fit's addresses as the code computes them, for the child's index `i`. -/
theorem fit_arith : ∀ i < 12,
    BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (3 * i) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) ∧
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (3 * i)) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (8 + 24 * i) ∧
    BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 8)))
      (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (i + 1))
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * (i + 1)) ∧
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (3 * i)) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 272) =
      BitVec.ofNat 64 (272 + 24 * i) := by
  decide +kernel

/-- `24 · (L - i)` as the code computes it. -/
theorem fit_len : ∀ i < 12, ∀ L < 12, i ≤ L →
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 i))
      (BitVec.ofNat 64 3)) (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 L)
        (BitVec.ofNat 64 i)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * (L - i)) := by
  decide +kernel

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {hl : Nat} {p : Node} {i : Nat} {cx : Path} {l r : Node} {kup : KV}
  {ws : List (BitVec 64 × Nat)} {g' : Nat → BitVec 64} {d : MachineData}

/-- **The parent's slots in the climb**: its keys, edges, length and parent link as `NodeAt` has them. -/
theorem fit_init (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r ws g' d) :
    Gap d.dmem p.addr p.keys i false false ∧ EGap d.dmem p.addr (p.edges.set i l) (i + 1) false ∧
      WordAt d.dmem (off p.addr 538) 2 p.keys.length ∧ ParAt d.dmem p.addr (parOf cx) := by
  have hn := up_parent hpre hS hU
  obtain ⟨a, ks, es⟩ := p
  change NodeAt d.dmem (hl + 1) (parOf cx) (.mk a ks (es.set i l)) at hn
  have hpar := nodeAt_par hn
  rw [NodeAt.eq_def] at hn
  obtain ⟨-, hlen, -, hkv, -, hpos⟩ := hn
  refine ⟨fun j hj => ?_, fun j hj => ?_, hlen, hpar⟩
  · rw [slot_false]; exact hkv j hj
  · rw [slot_false]; exact ((hpos (by omega)).2 j hj).1

/-- **The parent's block and its keys' buffers in the climb**: the world's blocks, the buffers off the
parent's 640 bytes. -/
theorem up_pmem (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r ws g' d) :
    ∃ σ bl, WorldM rt σ0 m0 tf σ bl d ∧ KeptRel (rtRel σ0.own) m0.dmem d.dmem ∧ (p.addr, 640) ∈ bl ∧
      (∀ q, InBufs p.keys q → InRegions bl q ∧ ¬InRange p.addr 640 q) ∧
      ∀ b ∈ l.blocks ++ kup.1.block 8 ++ r.blocks, b ∈ bl ∧ Apart p.addr 640 b.1 b.2 := by
  have hG := (fit_init hpre hS hU).1
  obtain ⟨t, h, k, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd, -, -, hk0, hT, hPS, -, -, -, -, -, hbl, -,
    -, -, hWM, hk1, -⟩ := hU
  have hok := hPS.ok
  have hok' : PathOk cx := fun q hq => hok q (List.mem_cons_of_mem _ hq)
  obtain ⟨a, ks, es⟩ := p
  dsimp only [Node.keys, Node.addr] at hG ⊢
  have hi : i < es.length := (hok _ List.mem_cons_self).2
  have hTe : plug cx (.mk a ks (es.set i o)) = T := hT
  have hsub : ∀ b ∈ (Node.mk a ks (es.set i o)).blocks, b ∈ formBlocks (some T) ++ ys ++ xs ++ ws := fun b hb =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (hTe ▸ blocks_plug cx _ hok' b hb)))
  have hpw := hWM.2.2.2.2
  obtain ⟨R, hR⟩ := blocks_plug_perm cx hok'
  have hbo : Clone.BlocksOk (Node.mk a ks (es.set i o)).blocks := by
    refine ⟨?_, fun b hb => worldM_nowrap hpre hWM (hsub b hb)⟩
    have h1 := (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).1).1
    change T.blocks.Pairwise _ at h1
    rw [← hTe] at h1
    exact (List.pairwise_append.mp (((hR _).pairwise_iff fun h => apart_symm h).mp h1)).1
  have hsz : Node.size (es.set i o) = 640 := by
    unfold Node.size; split
    · next h => have := congrArg List.length h; rw [List.length_set, List.length_nil] at this; omega
    · rfl
  refine ⟨σ, _, hWM, hk1, ?_, fun q ⟨j, hj, hr⟩ => ?_, fun b hb => ?_⟩
  · have := hsub (a, Node.size (es.set i o)) (by rw [Clone.blocks_mk]; exact List.mem_cons_self)
    rw [hsz] at this
    simpa using this
  · have hk := (hG j hj).1
    rw [slot_false] at hk
    have hcap : ks[j].2.1.length ≤ ks[j].1.cap := hk.1.2.2.2.1
    have hr' : InRange ks[j].1.ptr (8 * ks[j].1.cap) q := by unfold InRange at hr ⊢; omega
    have hkv : (ks[j].1.ptr, 8 * ks[j].1.cap) ∈ ks.flatMap (·.1.block 8) := by
      refine List.mem_flatMap.mpr ⟨ks[j], List.getElem_mem hj, ?_⟩
      have : ks[j].1.cap ≠ 0 := by unfold InRange at hr; omega
      simp [Buf.block, this]
    have hmem : (ks[j].1.ptr, 8 * ks[j].1.cap) ∈ (Node.mk a ks (es.set i o)).blocks := by
      rw [Clone.blocks_mk]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hkv)
    refine ⟨⟨(ks[j].1.ptr, 8 * ks[j].1.cap), hsub _ hmem, hr'⟩, fun hp => ?_⟩
    have := Clone.rest_not_node hbo ⟨_, List.mem_append_left _ hkv, hr'⟩
    rw [hsz] at this
    exact this hp
  · -- the parent's block, apart from the subtree's, the new nodes' and the clone's
    obtain ⟨R', hR'⟩ := plug_parent_perm hok o
    have h1 := hpw
    simp only [List.append_assoc] at h1
    change (T.blocks ++ (ys ++ (xs ++ ws))).Pairwise _ at h1
    rw [← hT] at h1
    have h2 := ((hR'.append_right (ys ++ (xs ++ ws))).pairwise_iff fun h => apart_symm h).mp h1
    rw [List.cons_append, List.pairwise_cons] at h2
    have hb' := hbl.mem_iff.mp hb
    have hin : b ∈ o.blocks ++ R' ++ (ys ++ (xs ++ ws)) := by
      simp only [List.mem_append] at hb' ⊢; tauto
    refine ⟨?_, h2.1 b hin⟩
    have := halves_mem hT hok hbl b hb
    simp only [List.mem_append] at this ⊢
    tauto

end

/-- **`UpKey` with other ghosts** that agree on its own (104 to 109). -/
theorem upKey_congr {kup : KV} {g' g'' : Nat → BitVec 64} (h : UpKey kup g')
    (hg : ∀ j, 104 ≤ j → j ≤ 109 → g'' j = g' j) : UpKey kup g'' := by
  obtain ⟨k1, k2, k3, k4⟩ := h
  exact ⟨(hg 104 (by omega) (by omega)).trans k1, (hg 105 (by omega) (by omega)).trans k2,
    (hg 106 (by omega) (by omega)).trans k3,
    by rw [hg 107 (by omega) (by omega), hg 108 (by omega) (by omega), hg 109 (by omega) (by omega)]; exact k4⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **`PFit` from its parts**, the ghosts it reads (`Up`'s and 100 to 111) as `g'`'s. -/
theorem pfit_of (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {mk mv me kw : Bool} {p : Node} {i : Nat}
    {cx : Path} {l r : Node} {kup : KV} {d1 d : MachineData} {g' g'' : Nat → BitVec 64}
    (hU : Up rt S σ0 m0 f g tf tg (g' 103).toNat ((p, i) :: cx) l kup r [] g' d1)
    (hg : ∀ j, UpG j ∨ (100 ≤ j ∧ j ≤ 111) → g'' j = g' j)
    (hP : g' 100 = p.addr ∧ g' 101 = l.addr ∧ g' 102 = r.addr ∧ UpKey kup g' ∧ (g' 110).toNat = i ∧
      (g' 111).toNat = p.keys.length ∧ p.keys.length < 11)
    (hk : Kept d1.dmem d.dmem) (hdf : d.df = false)
    (hs : SameOutside d1.dmem d.dmem (fun q => InRange p.addr 640 q ∨ scratchRet m0 S q))
    (hgap : Gap d.dmem p.addr p.keys i mk mv) (hegap : EGap d.dmem p.addr (p.edges.set i l) (i + 1) me)
    (hlen : WordAt d.dmem (off p.addr 538) 2 p.keys.length) (hpar : ParAt d.dmem p.addr (parOf cx))
    (hkw : kw = true → KeyAt d.dmem p.addr i kup ∧ ValAt d.dmem p.addr i kup) :
    PFit rt S σ0 m0 f g tf tg mk mv me kw g'' d := by
  obtain ⟨h100, h101, h102, hK, h110, h111, hroom⟩ := hP
  have hgg : ∀ j, 100 ≤ j → j ≤ 111 → g'' j = g' j := fun j h1 h2 => hg j (.inr ⟨h1, h2⟩)
  refine ⟨p, i, cx, l, kup, r, d1, ?_, (hgg 100 (by omega) (by omega)).trans h100,
    (hgg 101 (by omega) (by omega)).trans h101, (hgg 102 (by omega) (by omega)).trans h102,
    upKey_congr hK fun j h1 h2 => hgg j (by omega) (by omega), by rw [hgg 110 (by omega) (by omega)]; exact h110,
    by rw [hgg 111 (by omega) (by omega)]; exact h111, hroom, hk, hdf, hs, hgap, hegap, hlen, hpar, hkw⟩
  rw [hgg 103 (by omega) (by omega)]
  exact up_ws hpre hS hU (fun _ h => h) rfl (R := fun _ => False) (fun _ _ => rfl) (fun _ h => h.elim)
    fun j hj => hg j (.inl hj)

/-- **`uf3`'s region, new**: the key's slot (116) in the parent's block. -/
theorem uf3_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {gB : Nat → BitVec 64}
    {d : MachineData} {σ : RtState} {bl : List (BitVec 64 × Nat)} (hWM : WorldM rt σ0 m0 tf σ bl d)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {a : BitVec 64} (hpb : (a, 640) ∈ bl)
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove") {i : Nat} (hi : i ≤ 10) (h116 : gB 116 = off a (8 + 24 * i)) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) uf3 gB 6 := by
  refine fresh_worldM_rw hpre hS hk0 hWM (by decide +kernel) h17 h5 hgot (fun r hr b sz hb => ?_)
    fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_
  · have : r < 7 := by have := regions_lt (B := uf3.toCut) hb; have : uf3.rs.length = 7 := rfl; omega
    obtain rfl : r = 6 := by omega
    rw [show (uf3.regions gB)[6]? = some (gB 116, 288) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨by decide, by decide, _, hpb, 8 + 24 * i, by omega, by rw [h116]⟩
  · have : r < 7 := by have := regions_lt (B := uf3.toCut) hb; have : uf3.rs.length = 7 := rfl; omega
    have : r2 < 7 := by have := regions_lt (B := uf3.toCut) hb2; have : uf3.rs.length = 7 := rfl; omega
    omega

omit [Host] in
/-- **`uf3`'s alias**: the key's slot from the parent and three times the index. -/
theorem al_uf3 {gB : Nat → BitVec 64} {a : BitVec 64} {i : Nat} (h100 : gB 100 = a)
    (h112 : gB 112 = BitVec.ofNat 64 (3 * i)) (h116 : gB 116 = off a (8 + 24 * i)) :
    BinOp.apply .add .W64 (gB 100) (BinOp.apply .mul .W64 (gB 112) (BitVec.ofNat 64 8)) =
      gB 116 + BitVec.ofInt 64 (-8) := by
  rw [add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq, h100, h112, h116, off, ← BitVec.ofNat_mul,
    show 3 * i * 8 = 24 * i by ring, BitVec.ofNat_add, show BitVec.ofInt 64 (-8) = -8 from rfl,
    show BitVec.ofNat 64 8 = 8 from rfl]
  ring

end

/-- Three times the child's index. -/
abbrev s112 : Sym := .bin .add .W64 (.var 110) (.bin .mul .W64 (.var 110) (.lit 2))
/-- The next index. -/
abbrev s113 : Sym := .bin .add .W64 (.var 110) (.lit 1)
/-- The key's slot in the parent. -/
abbrev s116 : Sym := .bin .add .W64 (.var 100) (.bin .add .W64 (.bin .mul .W64 s112 (.lit 8)) (.lit 8))
/-- `8 · (i + 1)` in 32 bits. -/
abbrev s8i : Sym := .un .trunc .W32 (.bin .mul .W64 s113 (.lit 8))
/-- `24 · (i + 1)`. -/
abbrev s114 : Sym := .bin .add .W64 s8i (.bin .mul .W64 s8i (.lit 2))
/-- `8 · (L - i)`. -/
abbrev s8L : Sym := .bin .shl .W64 (.bin .sub .W64 (.var 111) (.var 110)) (.lit 3)
/-- `24 · (L - i)`. -/
abbrev s115 : Sym := .bin .add .W64 s8L (.bin .mul .W64 s8L (.lit 2))

/-- The ghosts `uf0 → uf3` sets. -/
abbrev σUf3 : List (Nat × Sym) := [(116, s116), (112, s112), (113, s113)]
/-- The ghosts `uf0 → uf1` sets. -/
abbrev σUf1 : List (Nat × Sym) := [(112, s112), (113, s113), (116, s116), (114, s114), (115, s115)]
/-- The frame words `uf0`'s `memmove` leaf writes. -/
abbrev limUf0 : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 32, 40), (0, 16, 24), (0, 56, 64), (0, 24, 32)]

sym_walk wUf0 := run code jt cuts uf0.i uf0.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The parent with room** (`uf0`): the key going up at its last edge, on to its slot (`uf3`); else the
keys from the child's index on a slot on (`memmove`), on to `uf1`. -/
theorem uf0_step (hp : Placed code k) {Sr : Nat} (hmm : MemmoveSpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf0 (PUf0 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf3 (PUf2 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.uf 3) g'' < μ (.uf 0) g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf1 (PUf1 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.uf 1) g'' < μ (.uf 0) g'))
      st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 uf0 = true := by decide +kernel
  obtain ⟨p, i, cx, l, kup, r, hU, g100, g101, g102, hK, g110, g111, hroom⟩ := hA.p
  have hP : g' 100 = p.addr ∧ g' 101 = l.addr ∧ g' 102 = r.addr ∧ UpKey kup g' ∧ (g' 110).toNat = i ∧
      (g' 111).toNat = p.keys.length ∧ p.keys.length < 11 := ⟨g100, g101, g102, hK, g110, g111, hroom⟩
  obtain ⟨hi, hel, -⟩ := up_head hU
  obtain ⟨hgap, hegap, hlen, hpar⟩ := fit_init hpre hS hU
  obtain ⟨σ, bl, hWM, hk0, hpb, hbufs, -⟩ := up_pmem hpre hS hU
  have hdf0 : st.data.df = false := up_df hU
  have hnw : NoWrap p.addr 640 := worldM_nowrap hpre hWM hpb
  have hnw' := hnw
  unfold NoWrap at hnw'
  have hiL : i ≤ p.keys.length := by omega
  have hi12 : i < 12 := by omega
  have e110 : g' 110 = BitVec.ofNat 64 i := by rw [← g110, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e111 : g' 111 = BitVec.ofNat 64 p.keys.length := by rw [← g111, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨a3, a1, a8, a24, -⟩ := fit_arith i hi12
  set env := uf0.envAt k g' st.data with henv
  have v112 : s112.eval env = BitVec.ofNat 64 (3 * i) := by
    show BinOp.apply .add .W64 (g' 110) (BinOp.apply .mul .W64 (g' 110) (BitVec.ofNat 64 2)) = _
    rw [e110, a3]
  have v113 : s113.eval env = BitVec.ofNat 64 (i + 1) := by
    show BinOp.apply .add .W64 (g' 110) (BitVec.ofNat 64 1) = _
    rw [e110, a1]
  have v116 : s116.eval env = off p.addr (8 + 24 * i) := by
    show BinOp.apply .add .W64 (g' 100) (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (s112.eval env)
      (BitVec.ofNat 64 8)) (BitVec.ofNat 64 8)) = _
    rw [v112, a8, add_eq, g100]
  have v114 : s114.eval env = BitVec.ofNat 64 (24 * (i + 1)) := by
    show BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (s113.eval env) (BitVec.ofNat 64 8)))
      (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (s113.eval env) (BitVec.ofNat 64 8)))
        (BitVec.ofNat 64 2)) = _
    rw [v113, a24]
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUf0 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the key going up at the last edge: nothing to move
    have c0 : (!CmpOp.apply .ult .W16 (g' 110) (g' 111)) = true := hcd.1
    rw [e110, e111, cmp_ult16 (by omega) (by omega)] at c0
    have hiL' : i = p.keys.length := by simp at c0; omega
    have hmem := mem_same hm hA.wf (by decide +kernel)
    set g'' := gOf σUf3 env with hg''
    have hg : ∀ j, j ∉ [112, 113, 116] → g'' j = g' j := fun j hj => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp at hj ⊢; omega)]; rfl
    have h112 : g'' 112 = BitVec.ofNat 64 (3 * i) := v112
    have h113 : g'' 113 = BitVec.ofNat 64 (i + 1) := v113
    have h116 : g'' 116 = off p.addr (8 + 24 * i) := v116
    have h100 : g'' 100 = p.addr := (hg 100 (by decide)).trans g100
    have e110' : (g'' 110).toNat = i := by rw [hg 110 (by decide), g110]
    have h17' : g'' 17 = rspOf m0 - BitVec.ofNat 64 368 := (hg 17 (by decide)).trans h17
    refine .done _ (.inl ⟨g'', next_as hA hm hpc (B := uf3) (σ := σUf3) (p := 6) (lim := []) (by decide +kernel)
      (by decide +kernel)
      (fresh2_kept (uf3_fresh hpre hS hWM hk0 hpb h17' ((hg 5 (by decide)).trans h5)
        ⟨(hg 18 (by decide)).trans h18, (hg 19 (by decide)).trans h19, (hg 20 (by decide)).trans h20,
          (hg 21 (by decide)).trans h21⟩ (by omega) h116) (hm.kept_ro hA.wf)) ?_
      (fun q hq => alignB_bd hpre hS (c := uf3) (by decide +kernel) h17' q hq)
      ⟨pfit_of hpre hS hU (fun j hj => hg j (by unfold UpG at hj; simp; omega)) hP (hm.kept_ro hA.wf)
        ((df_leaf hm).trans hdf0) (fun q _ => by rw [hmem]; rfl) ?_ (by rw [hmem]; exact hegap)
            (by rw [hmem]; exact hlen)
        (by rw [hmem]; exact hpar) (fun h => absurd h (by decide)), by rw [e110']; exact h112,
        by rw [e110']; exact h113, by rw [e110']; exact h116.trans (by rw [← h100])⟩,
        mu_cl (x := 0) (y := 0) rfl rfl rfl rfl rfl (by decide) (by simp only [QB]; omega)⟩)
    · intro q hq
      simp only [uf3, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      show BinOp.apply .add .W64 (g'' 100) (BinOp.apply .mul .W64 (g'' 112) (BitVec.ofNat 64 8)) =
        g'' 116 + BitVec.ofInt 64 (-8)
      exact al_uf3 h100 h112 h116
    · rw [hmem, hiL']
      exact gap_end (hiL' ▸ hgap)
  · -- the keys from the child's index on, a slot on
    have c0 : (!CmpOp.apply .ult .W16 (g' 110) (g' 111)) = false := hcd.1
    rw [e110, e111, cmp_ult16 (by omega) (by omega)] at c0
    have hlt : i < p.keys.length := by simpa using c0
    have v115 : s115.eval env = BitVec.ofNat 64 (24 * (p.keys.length - i)) := by
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (g' 111) (g' 110)) (BitVec.ofNat 64 3))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (g' 111) (g' 110))
          (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) = _
      rw [e110, e111, fit_len i hi12 _ (by omega) hiL]
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hk0.trans hk1
    have hrsp := rsp_leaf hA hc hm (by decide +kernel)
    have hs1 := frame_same hS hC hA hc hm (lim := limUf0) (by decide +kernel) (by decide +kernel)
    have hsr : ∀ q, InRange p.addr 640 q ∨ InBufs p.keys q → ¬scratchRet m0 S q := fun q hq =>
      (worldM_byte hpre hS hk0 hWM (.inr (hq.elim (fun h => ⟨_, hpb, h⟩) fun h => (hbufs q h).1))).2.2
    have h544 : ∀ q, InRange p.addr 544 q → InRange p.addr 640 q := fun q h => by unfold InRange at h ⊢; omega
    have hnot : ∀ q, scratchRet m0 S q → ¬InRange p.addr 544 q ∧ ¬InBufs p.keys q := fun q h =>
      ⟨fun h' => hsr q (.inl (h544 q h')) h, fun h' => hsr q (.inr h') h⟩
    have hgap1 := gap_keep hgap hroom hs1 hnot
    have hnw544 : NoWrap p.addr 544 := by unfold NoWrap; omega
    obtain ⟨hlen1, hpar1⟩ := lenPar_keep hlen hpar hnw544 hs1 (o := 8) (n := 0) (le_refl _) (by omega)
      fun q h => .inl (hnot q h).1
    -- an edge's bytes: off the keys moved
    have hedge : ∀ {R : BitVec 64 → Prop}, (∀ q, R q → ¬InRange p.addr 640 q ∨
        InRange (off p.addr (32 + 24 * i)) (24 * (p.keys.length - i)) q) →
        ∀ j (hj : j < (p.edges.set i l).length), ∀ t < 8,
          ¬R (off p.addr (544 + 8 * slot false (i + 1) j) + BitVec.ofNat 64 t) := by
      intro R hR j hj t ht hr
      have hjl : j < p.keys.length + 1 := by simp at hj; omega
      rw [slot_false] at hr
      rcases hR _ hr with h | h
      · exact h (by rw [off, addr_add]; exact Clone.inRange_add (by omega))
      · exact not_inRange_slot (a := p.addr) (x := 544 + 8 * j) (w := 8) (by omega) (by omega) (by omega) t ht h
    have hegap1 : EGap st1.data.dmem p.addr (p.edges.set i l) (i + 1) false := fun j hj =>
      Clone.usizeAt_congr hs1 (hegap j hj) (hedge (fun q h => .inl fun h' => hsr q (.inl h') h) j hj)
    -- the call's arguments
    have hrdi : reg st1.data .rdi = off p.addr (32 + 24 * i) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .add .W64 s114 (.bin .add .W64 (.var 100) (.lit 8)))
        (by decide +kernel)]
      show BinOp.apply .add .W64 (s114.eval env) (BinOp.apply .add .W64 (g' 100) (BitVec.ofNat 64 8)) = _
      rw [v114, add_eq, add_eq, g100, off, show 32 + 24 * i = 8 + 24 * (i + 1) by omega, BitVec.ofNat_add]
      ac_rfl
    have hrsi : reg st1.data .rsi = off p.addr (8 + 24 * i) := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi s116 (by decide +kernel)]; exact v116
    have hrdx : (reg st1.data .rdx).toNat = 24 * (p.keys.length - i) := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx s115 (by decide +kernel), v115, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hwb1 : ∀ x < 544, (st1.data.dmem.get? (p.addr + BitVec.ofNat 64 x)).isSome ∧
        ¬scratchRet m0 S (p.addr + BitVec.ofNat 64 x) := fun x hx =>
      ⟨hk1 _ (worldM_byte hpre hS hk0 hWM (.inr ⟨_, hpb, Clone.inRange_add (by omega)⟩)).1,
        hsr _ (.inl (Clone.inRange_add (by omega)))⟩
    have hPc : MemmovePre Sr st1.data ∧ st1.data.df = false :=
      ⟨memmove_pre hpre hS hSr hk01 hrsp hnw544 hwb1 (by omega) (by omega) (by omega) (by omega) hrdi hrsi hrdx,
        (df_leaf hm).trans hdf0⟩
    refine Eventually.mono (At2.call hA hm hpc hmm hPc rfl (B := uf1) (σ := σUf1) (res := []) (resM := []) (p := 6)
      (lim := limUf0) (clim := []) (cp := [])
      (Rc := fun q => scratch st1.data Sr q ∨ InRange (off p.addr (32 + 24 * i)) (24 * (p.keys.length - i)) q)
      (by decide +kernel) ?_) fun st2 h => .inr
          ⟨_, h, mu_cl (x := 0) (y := 0) rfl rfl rfl rfl rfl (by decide) (by simp only [QB]; omega)⟩
    intro st2 ⟨hq, hdf2⟩
    obtain ⟨hby, hs12, hk12, hsv⟩ :=
      memmove_post hpre hS hSr hrsp (fun x hx => (hwb1 x hx).2) (by omega) hrdi hrsi hrdx hq
    have hdst : ∀ q, InRange (off p.addr (32 + 24 * i)) (24 * (p.keys.length - i)) q → InRange p.addr 640 q :=
      fun q h => h544 q (inRange_leaf h (by omega))
    set g'' := gC σUf1 [] [] env st2.data with hg''
    have hgs : ∀ j, g'' j = (sv σUf1 j).eval env := fun j => gC_gok σUf1 [] [] env st2.data j (by simp [exOf])
    have hg : ∀ j, j ∉ [112, 113, 116, 114, 115] → g'' j = g' j := fun j hj => by
      rw [hgs, sv_of_not_mem _ (by simp at hj ⊢; omega)]; rfl
    refine ⟨⟨hs12.mono fun q hq => .inr (.inl hq),
        fun q hq => hq.elim (fun h => .inl (callee_out hC hSr hrsp h).1) fun h =>
          (worldM_out hWM ⟨_, hpb, hdst q h⟩ (g' := g')).elim .inl fun h => h.elim (fun h => .inl (.inl h)) .inr,
        fun r b sz hr j hj hrc => ?_, Kept.toRel hk12, hsv⟩,
      (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun q h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
        (fun h => .inr (.inl h)), ?_⟩
    · have hr6 : r < 6 := by
        have := regions_lt (B := uf0.toCut) (g' := g') hr
        have : uf0.rs.length = 6 := rfl
        omega
      rcases hrc with h | h
      · exact std_not_scratch hpre hS hA hc hSr hrsp hr6 hr hj h
      · exact worldM_not_std hpre hS hA hc hk0 hWM hr6 hr hj ⟨_, hpb, hdst _ h⟩
    -- the keys moved
    have hR12 : ∀ q, (scratch st1.data Sr q ∨ InRange (off p.addr (32 + 24 * i)) (24 * (p.keys.length - i)) q) →
        InRange (off p.addr (32 + 24 * i)) (24 * (p.keys.length - i)) q ∨ ¬(InRange p.addr 544 q ∨ InBufs p.keys q) :=
      fun q hq => hq.elim (fun h => .inr fun h' => (h'.elim (fun h' => hsr q (.inl (h544 q h')))
        fun h' => hsr q (.inr h')) (callee_out hC hSr hrsp h).2.2) .inl
    have hgap2 := gap_keys (by omega) hiL hgap1 hby hs12 hR12 fun q h h' => (hbufs q h).2 (h544 q h')
    obtain ⟨hlen2, hpar2⟩ := lenPar_keep hlen1 hpar1 hnw544 hs12 (by omega) (by omega) fun q hq =>
      (hR12 q hq).elim .inr fun h => .inl fun h' => h (.inl h')
    have hegap2 : EGap st2.data.dmem p.addr (p.edges.set i l) (i + 1) false := fun j hj =>
      Clone.usizeAt_congr hs12 (hegap1 j hj) (hedge (fun q (hq : scratch st1.data Sr q ∨ _) => hq.elim
        (fun h => .inl fun h' => hsr q (.inl h') (callee_out hC hSr hrsp h).2.2) .inr) j hj)
    have hs02 : SameOutside st.data.dmem st2.data.dmem (fun q => InRange p.addr 640 q ∨ scratchRet m0 S q) :=
      (hs1.trans hs12).mono fun q hq => by
        rcases hq with h | h | h
        · exact .inr h
        · exact .inr (callee_out hC hSr hrsp h).2.2
        · exact .inl (hdst q h)
    have e110' : (g'' 110).toNat = i := by rw [hg 110 (by decide), g110]
    have e111' : (g'' 111).toNat = p.keys.length := by rw [hg 111 (by decide), g111]
    refine ⟨pfit_of hpre hS hU (fun j hj => hg j (by unfold UpG at hj; simp; omega)) hP (hk1.trans hk12) hdf2 hs02
      hgap2 hegap2 hlen2 hpar2 (fun h => absurd h (by decide)), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [e110']; exact (hgs 112).trans v112
    · rw [e110']; exact (hgs 113).trans v113
    · rw [e110', (hg 100 (by decide)).trans g100]; exact (hgs 116).trans v116
    · rw [e110']; exact (hgs 114).trans v114
    · rw [e110', e111']; exact (hgs 115).trans v115

end

sym_walk wUf1 := run code jt cuts uf1.i uf1.S
sym_walk wUf2 := run code jt cuts uf2.i uf2.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The parent's keys moved** (`uf1`): its values from the child's index on a slot on (`memmove`), on to
`uf2`. -/
theorem uf1_step (hp : Placed code k) {Sr : Nat} (hmm : MemmoveSpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf1 (PUf1 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf2 (PUf2 rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ (.uf 2) g'' < μ (.uf 1) g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 uf1 = true := by decide +kernel
  obtain ⟨⟨p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, g110, g111, hroom, hk, hdf, hs0, hgap, hegap, hlen,
    hpar, -⟩, hFG, g114, g115⟩ := hA.p
  obtain ⟨g112, g113, g116⟩ := hFG
  obtain ⟨hi, hel, -⟩ := up_head hU
  obtain ⟨σ, bl, hWM, hk0, hpb, hbufs, -⟩ := up_pmem hpre hS hU
  have hk0' : KeptRel (rtRel σ0.own) m0.dmem st.data.dmem := hk0.trans hk
  have hnw : NoWrap p.addr 640 := worldM_nowrap hpre hWM hpb
  have hnw' := hnw
  unfold NoWrap at hnw'
  have hnw544 : NoWrap p.addr 544 := by unfold NoWrap; omega
  have hiL : i ≤ p.keys.length := by omega
  have h544 : ∀ q, InRange p.addr 544 q → InRange p.addr 640 q := fun q h => by unfold InRange at h ⊢; omega
  -- the parent's block and its keys' buffers: the world's, off the stack (at `d1`, so now)
  have hsr : ∀ q, InRange p.addr 640 q ∨ InBufs p.keys q → ¬scratchRet m0 S q := fun q hq =>
    (worldM_byte hpre hS hk0 hWM (.inr (hq.elim (fun h => ⟨_, hpb, h⟩) fun h => (hbufs q h).1))).2.2
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUf1 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hk0'.trans hk1
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  have hs1 := frame_same hS hC hA hc hm (lim := [(0, 0, 8)]) (by decide +kernel) (by decide +kernel)
  have hnot : ∀ q, scratchRet m0 S q → ¬InRange p.addr 544 q ∧ ¬InBufs p.keys q := fun q h =>
    ⟨fun h' => hsr q (.inl (h544 q h')) h, fun h' => hsr q (.inr h') h⟩
  have hgap1 := gap_keep hgap hroom hs1 hnot
  obtain ⟨hlen1, hpar1⟩ := lenPar_keep hlen hpar hnw544 hs1 (o := 8) (n := 0) (le_refl _) (by omega)
    fun q h => .inl (hnot q h).1
  -- an edge's bytes: off the values moved
  have hedge : ∀ {R : BitVec 64 → Prop}, (∀ q, R q → ¬InRange p.addr 640 q ∨
      InRange (off p.addr (296 + 24 * i)) (24 * (p.keys.length - i)) q) →
      ∀ j (hj : j < (p.edges.set i l).length), ∀ t < 8,
        ¬R (off p.addr (544 + 8 * slot false (i + 1) j) + BitVec.ofNat 64 t) := by
    intro R hR j hj t ht hr
    have hjl : j < p.keys.length + 1 := by simp at hj; omega
    rw [slot_false] at hr
    rcases hR _ hr with h | h
    · exact h (by rw [off, addr_add]; exact Clone.inRange_add (by omega))
    · exact not_inRange_slot (a := p.addr) (x := 544 + 8 * j) (w := 8) (by omega) (by omega) (by omega) t ht h
  have hegap1 : EGap st1.data.dmem p.addr (p.edges.set i l) (i + 1) false := fun j hj =>
    Clone.usizeAt_congr hs1 (hegap j hj) (hedge (fun q h => .inl fun h' => hsr q (.inl h') h) j hj)
  -- the call's arguments
  have hrdi : reg st1.data .rdi = off p.addr (296 + 24 * i) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .add .W64 (.lit 272) (.bin .add .W64 (.var 114) (.var 100)))
      (by decide +kernel)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 272) (BinOp.apply .add .W64 (g' 114) (g' 100)) = _
    rw [add3_off (by decide), g100, g114, g110, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show 272 + 24 * (i + 1) = 296 + 24 * i by omega]
  have hrsi : reg st1.data .rsi = off p.addr (272 + 24 * i) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.bin .add .W64 (.var 100) (.bin .add .W64
      (.bin .mul .W64 (.var 112) (.lit 8)) (.lit 272))) (by decide +kernel)]
    show BinOp.apply .add .W64 (g' 100) (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g' 112) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 272)) = _
    rw [g112, g110, (fit_arith _ (by omega)).2.2.2.2, add_eq, g100]
  have hrdx : (reg st1.data .rdx).toNat = 24 * (p.keys.length - i) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.var 115) (by decide +kernel)]
    show (g' 115).toNat = _
    rw [g115, g110, g111, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hwb1 : ∀ x < 544, (st1.data.dmem.get? (p.addr + BitVec.ofNat 64 x)).isSome ∧
      ¬scratchRet m0 S (p.addr + BitVec.ofNat 64 x) := fun x hx =>
    ⟨(hk.trans hk1) _ (worldM_byte hpre hS hk0 hWM (.inr ⟨_, hpb, Clone.inRange_add (by omega)⟩)).1,
      hsr _ (.inl (Clone.inRange_add (by omega)))⟩
  have hPc : MemmovePre Sr st1.data ∧ st1.data.df = false :=
    ⟨memmove_pre hpre hS hSr hk01 hrsp hnw544 hwb1 (by omega) (by omega) (by omega) (by omega) hrdi hrsi hrdx,
      (df_leaf hm).trans hdf⟩
  refine Eventually.mono (At2.call hA hm hpc hmm hPc rfl (B := uf2) (σ := []) (res := []) (resM := []) (p := 6)
    (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun q => scratch st1.data Sr q ∨ InRange (off p.addr (296 + 24 * i)) (24 * (p.keys.length - i)) q)
    (by decide +kernel) ?_) fun st2 h =>
        ⟨_, h, mu_cl (x := 0) (y := 0) rfl rfl rfl rfl rfl (by decide) (by simp only [QB]; omega)⟩
  intro st2 ⟨hq, hdf2⟩
  obtain ⟨hby, hs12, hk12, hsv⟩ :=
    memmove_post hpre hS hSr hrsp (fun x hx => (hwb1 x hx).2) (by omega) hrdi hrsi hrdx hq
  have hdst : ∀ q, InRange (off p.addr (296 + 24 * i)) (24 * (p.keys.length - i)) q → InRange p.addr 640 q :=
    fun q h => h544 q (inRange_leaf h (by omega))
  set env := uf1.envAt k g' st.data
  set g'' := gC [] [] [] env st2.data
  have hg : ∀ j, g'' j = g' j := fun j => by
    rw [show g'' j = _ from gC_gok [] [] [] env st2.data j (by simp [exOf])]; rfl
  refine ⟨⟨hs12.mono fun q hq => .inr (.inl hq),
      fun q hq => hq.elim (fun h => .inl (callee_out hC hSr hrsp h).1) fun h =>
        (worldM_out hWM ⟨_, hpb, hdst q h⟩ (g' := g')).elim .inl fun h => h.elim (fun h => .inl (.inl h)) .inr,
      fun r b sz hr j hj hrc => ?_, Kept.toRel hk12, hsv⟩,
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun q h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h)), ?_⟩
  · have hr6 : r < 6 := by
      have := regions_lt (B := uf1.toCut) (g' := g') hr
      have : uf1.rs.length = 6 := rfl
      omega
    rcases hrc with h | h
    · exact std_not_scratch hpre hS hA hc hSr hrsp hr6 hr hj h
    · exact worldM_not_std hpre hS hA hc hk0 hWM hr6 hr hj ⟨_, hpb, hdst _ h⟩
  -- the values moved
  have hR12 : ∀ q, (scratch st1.data Sr q ∨ InRange (off p.addr (296 + 24 * i)) (24 * (p.keys.length - i)) q) →
      InRange (off p.addr (296 + 24 * i)) (24 * (p.keys.length - i)) q ∨ ¬(InRange p.addr 544 q ∨ InBufs p.keys q) :=
    fun q hq => hq.elim (fun h => .inr fun h' => (h'.elim (fun h' => hsr q (.inl (h544 q h')))
      fun h' => hsr q (.inr h')) (callee_out hC hSr hrsp h).2.2) .inl
  have hgap2 := gap_vals (by omega) hiL hnw544 hgap1 hby hs12 hR12 fun q h h' => (hbufs q h).2 (h544 q h')
  obtain ⟨hlen2, hpar2⟩ := lenPar_keep hlen1 hpar1 hnw544 hs12 (by omega) (by omega) fun q hq =>
    (hR12 q hq).elim .inr fun h => .inl fun h' => h (.inl h')
  have hegap2 : EGap st2.data.dmem p.addr (p.edges.set i l) (i + 1) false := fun j hj =>
    Clone.usizeAt_congr hs12 (hegap1 j hj) (hedge (fun q (hq : scratch st1.data Sr q ∨ _) => hq.elim
      (fun h => .inl fun h' => hsr q (.inl h') (callee_out hC hSr hrsp h).2.2) .inr) j hj)
  have hs02 : SameOutside d1.dmem st2.data.dmem (fun q => InRange p.addr 640 q ∨ scratchRet m0 S q) :=
    ((hs0.trans hs1).trans hs12).mono fun q hq => by
      rcases hq with (h | h) | h | h
      · exact h
      · exact .inr h
      · exact .inr (callee_out hC hSr hrsp h).2.2
      · exact .inl (hdst q h)
  refine ⟨pfit_of hpre hS hU (fun j _ => hg j) ⟨g100, g101, g102, hK, g110, g111, hroom⟩
    ((hk.trans hk1).trans hk12) hdf2 hs02 hgap2 hegap2 hlen2 hpar2 (fun h => absurd h (by decide)), ?_, ?_, ?_⟩
  · rw [hg, hg]; exact g112
  · rw [hg, hg]; exact g113
  · rw [hg, hg, hg]; exact g116

/-- **The parent's values moved** (`uf2`): on to the key's slot (`uf3`). -/
theorem uf2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf2 (PUf2 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf3 (PUf2 rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ (.uf 3) g'' < μ (.uf 2) g') st := by
  have hc : Std0 uf2 = true := by decide +kernel
  obtain ⟨⟨p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, g110, g111, hroom, hk, hdf, hs0, hgap, hegap, hlen,
    hpar, -⟩, hFG⟩ := hA.p
  obtain ⟨g112, g113, g116⟩ := id hFG
  obtain ⟨hie, hel, -⟩ := up_head hU
  obtain ⟨σ, bl, hWM, hk0, hpb, -, -⟩ := up_pmem hpre hS hU
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have hi : i ≤ 10 := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUf2 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _
      ⟨gOf [] (uf2.envAt k g' st.data), ?_, mu_cl (x := 0) (y := 0) rfl rfl rfl rfl rfl (by decide)
          (by simp only [QB]; omega)⟩, trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  have hg : gOf [] (uf2.envAt k g' st.data) = g' := funext fun _ => rfl
  have h116 : g' 116 = off p.addr (8 + 24 * i) := by rw [g116, g100, g110]
  refine next_as hA hm hpc (B := uf3) (σ := []) (p := 6) (lim := []) (by decide +kernel) (by decide +kernel)
    ?_ ?_ (fun q hq => alignB_bd hpre hS (c := uf3) (by decide +kernel) (by rw [hg]; exact h17) q hq) ?_
  · rw [hg]
    exact fresh2_kept (uf3_fresh hpre hS hWM hk0 hpb h17 h5 ⟨h18, h19, h20, h21⟩ hi h116)
      (hk.trans (hm.kept_ro hA.wf))
  · intro q hq
    simp only [uf3, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    rw [hg]
    exact al_uf3 g100 (by show g' 112 = _; rw [g112, g110]) h116
  · rw [hg]
    refine ⟨⟨p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, g110, g111, hroom, hk.trans (hm.kept_ro hA.wf),
      (df_leaf hm).trans hdf, ?_, ?_, ?_, ?_, ?_, fun h => absurd h (by decide)⟩, hFG⟩ <;> rw [hmem]
    exacts [hs0, hgap, hegap, hlen, hpar]

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
