module

public import ProverAsm.Bus.X64.Products.R.Facts
public import ProverAsm.Bus.X64.Products.BL.Cuts

/-!
# `gkr::prove_products_with`: what `BL`'s cuts carry

- `PB t X`: what every cut of tree `t` carries, from its head on, in `R.PR`'s terms: `E`'s exit
  (`E.PBl`) but the `Leaves` of the trees before `t`, which their `build_layers` consumed, and the
  live blocks those take (`freedB`), with those trees' layers built (`LayersAt`, the `Vec`s at
  `672 + 24 t'`, ghosts `111 + 3 t'` on, as `build_layers` leaves them: `LayersOf`), the transcript
  as at the entry (`R.PsAt`), and the cut's own facts `X` at the runtime's state; `PsAt.ofPre`: the
  entry's transcript (`PsPre`) as `PsAt`;
- the levels' loop: `Built` (the layers up to a level in `layers`' block), `XL` (at `c641`), `XN`
  (from `next`'s `malloc` on: the current level, `next`'s block `NextBlk`);
- `LvG t`: from `c339` on, ghosts 90 to 100 are tree `t`'s `Leaves`' words; `LvG.cap4`: the
  `fours`' capacity (ghost 93) is below `2^63`, so `stop536` refutes directive 536.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

@[expose] public section

/-- **The entry's transcript** (`PsPre`) is `PsAt` with no bytes sent. -/
theorem PsAt.ofPre [Kraken.Labels] {S : Nat} {σ0 : RtState} {m0 : MachineData} {T : Nat} {sc : Scratches}
    {a : ProductsArgs} {σ : RtState} {ps : BitVec 64} {d : MachineData} (h : PsPre σ ps a.ps d.dmem) :
    R.PsAt S σ0 m0 T sc a σ ps a.ps.sponge [] d :=
  ⟨a.ps.heap.proof, by rw [List.append_nil]; exact h.1, .inl rfl, h.2.2⟩

/-- **At a cut of `BL` for tree `t`**, its own facts `X` at the runtime's state: `Base`, the
`Leaves`' ghosts, `D` below `64`, `IN_TASK`'s address (ghost `taskG`, its byte the cut's region 24),
at the runtime's `σ` (`RtAtM`) the live blocks kept but those the call may take (`R.PR`'s), the pool
ready with the scratches' lines now (`PoolNow`),
the three clones done, the `Leaves` of the trees after `t` as at the entry, the transcript as at the
entry (`R.PsAt`), the layers of the trees before `t` (ghosts `111 + 3 t'` on: cap, pointer, length)
stored as `build_layers` leaves them (`LayersOf`), and `X σ`. -/
structure PB [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (t : Nat)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  ones : OnesG a g
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  task : g taskG = sc.tbs 0 + dtpoff
  rt : ∃ σ, RtAtM rt σ0 m0 T sc.lines a.taken σ d ∧
    (∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live) ∧
    PoolNow σ0 m0 σ T pool wp cell sc a.taken d.dmem ∧
    (∀ t' : Fin 3, E.CloneOk σ0 m0 σ d (g (E.blkG t')) (a.leaves t').ones) ∧
    (∀ t' : Fin 3, t < t'.val →
      LeavesAt d.dmem (off (reg m0 .rsi) (leavesBytes * t'.val)) (a.bufs t') (a.leaves t')) ∧
    R.PsAt S σ0 m0 T sc a σ (reg m0 .rdx) a.ps.sponge [] d ∧
    (∀ t' : Fin 3, t'.val < t →
      ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g (111 + 3 * t'.val)) (g (112 + 3 * t'.val)) (g (113 + 3 * t'.val))
        ls ∧ LayersOf a.D (a.P t') ls) ∧
    X σ g d

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **`PB` across writes to the stack**, under ghosts `g'` that keep `PB`'s (`D`, `IN_TASK`'s
address, the clones', `OnesG`'s, the earlier trees' layers'), the cut's facts carried by `hX`:
`Base` given. -/
theorem PB.stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Nat}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : PB rt S σ0 m0 T pool wp cell dtpoff sc a t X g d) (hb : Base m0 g' d')
    (hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (420 ≤ j ∧ j < 427) ∨ (111 ≤ j ∧ j < 120)) →
      g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x) (hX : ∀ σ, X σ g d → X σ g' d') :
    PB rt S σ0 m0 T pool wp cell dtpoff sc a t X g' d' := by
  have hN : ∀ y, RtMem σ0 T sc.lines m0.dmem y → ¬W y := fun y hy hr => rtMem_not_stack hpre hy (hR y hr)
  have hA : ∀ y, InRegions (a.regions m0) y → ¬W y := fun y hy hr => regions_not_stack hpre hy (hR y hr)
  obtain ⟨σ, hrt, hlive, hpool, hcl, hlv, hps, hly, hx⟩ := h.rt
  have ho := h.ones
  refine ⟨hb, ⟨fun t' => ?_, ?_⟩, by rw [hg 26 (.inl rfl)]; exact h.D, h.D64,
    by rw [hg taskG (.inr (.inl rfl))]; exact h.task, σ, rtAtM_stack hpre hrt hs hk hR, hlive,
    Products.PoolNow.stack hpre hpool hk hs hR, fun t' => ?_,
    fun t' ht' => LeavesAt.keep (hlv t' ht') hs fun x hx _ hr => hA x (leaves_foot hpre t' hx) hr,
    R.PsAt.stack hpre hps hs hk hR, fun t' ht' => ?_, hX σ hx⟩
  · have ht := t'.isLt
    rw [hg (420 + t'.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))),
      hg (424 + t'.val) (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))]
    exact ho.1 t'
  · rw [hg 423 (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))]
    exact ho.2
  · rw [hg _ (.inr (.inr (.inl ⟨t', rfl⟩)))]
    exact (hcl t').keep hk hs (fun x hx _ _ hr => new_not_stack hpre hx (hR x hr)) (fun _ h => h)
      (rtAtM_stack hpre hrt hs hk hR).2.1.1.1
  · have ht := t'.isLt
    rw [hg (111 + 3 * t'.val) (.inr (.inr (.inr (.inr ⟨by omega, by omega⟩)))),
      hg (112 + 3 * t'.val) (.inr (.inr (.inr (.inr ⟨by omega, by omega⟩)))),
      hg (113 + 3 * t'.val) (.inr (.inr (.inr (.inr ⟨by omega, by omega⟩))))]
    obtain ⟨ls, hl, hlo⟩ := hly t' ht'
    exact ⟨ls, R.LayersAt.keep hl hs hk hN (fun y ⟨b, hb, hy⟩ => hA y (R.taken_regions hb hy)), hlo⟩

/-- **`R`'s entry from tree 2's**: `PB 2` with tree 2's layers (cap, pointer, length `c`, `p`, `n`)
among the cut's facts is `R.PRt` under ghosts `g'` that keep `PB`'s and put the three trees' layers
at `120 + 3 t` (trees 0 and 1 from `111 + 3 t`). -/
theorem PB.toPRt {g g' : Nat → BitVec 64} {d : MachineData} {c p n : BitVec 64}
    (h : PB rt S σ0 m0 T pool wp cell dtpoff sc a 2
      (fun σ _ d => ∃ ls, LayersAt σ0 m0 T sc.lines a σ d c p n ls ∧ LayersOf a.D (a.P 2) ls) g d)
    (hb : Base m0 g' d) (hg : ∀ j, (j = 26 ∨ j = taskG ∨ ∃ t, j = E.blkG t) → g' j = g j)
    (hl : ∀ j, 120 ≤ j → j < 126 → g' j = g (j - 9)) (hc : g' 126 = c) (hp : g' 127 = p) (hn : g' 128 = n) :
    R.PRt rt S σ0 m0 T pool wp cell dtpoff sc a g' d := by
  obtain ⟨σ, hrt, hlive, hpool, hcl, -, hps, hly, hx⟩ := h.rt
  refine ⟨hb, by rw [hg 26 (.inl rfl)]; exact h.D, h.D64, by rw [hg taskG (.inr (.inl rfl))]; exact h.task,
    R.Rest.start a, σ, hrt, hlive, hpool, fun t => by rw [hg _ (.inr (.inr ⟨t, rfl⟩))]; exact hcl t, hps,
    fun t => ?_⟩
  match t with
  | ⟨0, _⟩ =>
    show ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g' 120) (g' 121) (g' 122) ls ∧ _
    rw [hl 120 (by omega) (by omega), hl 121 (by omega) (by omega), hl 122 (by omega) (by omega)]
    exact hly 0 (by decide)
  | ⟨1, _⟩ =>
    show ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g' 123) (g' 124) (g' 125) ls ∧ _
    rw [hl 123 (by omega) (by omega), hl 124 (by omega) (by omega), hl 125 (by omega) (by omega)]
    exact hly 1 (by decide)
  | ⟨2, _⟩ =>
    show ∃ ls, LayersAt σ0 m0 T sc.lines a σ d (g' 126) (g' 127) (g' 128) ls ∧ _
    rw [hc, hp, hn]
    exact hx

end

/-! ## The levels' loop -/

/-- **A tree's layers up to `level`** in `layers`' block at `p` (`D + 1` headers of 24 bytes): the
block live and handed out during the call (`NewBlkM`); header `j` a layer (`LayerAt`) holding `l`,
which for an even `j ≤ level` stores the product tree's level `j` (`StoresLevel`), and else is
empty, its capacity `0` (`build_layers`' `Vec::new()`, which its `free` skips). -/
def Built (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (σ : RtState) (d : MachineData) (P : Array LeanVM.Parameters.E) (D level : Nat)
    (p : BitVec 64) : Prop :=
  (p, 24 * (D + 1)) ∈ σ.live ∧ NewBlkM σ0 m0 T lines σ d p (24 * (D + 1)) ∧
    ∀ j ≤ D, ∃ l, LayerAt σ0 m0 T lines a σ d (off p (24 * j)) l ∧
      if j ≤ level ∧ j % 2 = 0 then StoresLevel l ((LeanVM.Prover.treeLayers D P).getD j #[])
      else l = [] ∧ UsizeAt d.dmem (off p (24 * j)) 0

/-- **At the levels' loop** (`c641`, `.LBB384_79`) of tree `t`: the layers up to the level (ghost 58,
even) built in `layers`' block (ghost 44), the next level (ghost 72, the word at 224) two above it
and at most `D`. -/
structure XL (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (t : Fin 3) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  built : Built σ0 m0 T lines a σ d (a.P t) a.D (g 58).toNat (g 44)
  even : (g 58).toNat % 2 = 0
  next : (g 72).toNat = (g 58).toNat + 2
  le : (g 72).toNat ≤ a.D

/-- **`next`'s block** (ghost 60) for the level `cur` (ghost 61, `|cur|` ghost 62): live and handed
out during the call, of at least `|cur| / 4` scalars (the code's `capS`, the word at 96). -/
def NextBlk (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) (cap : Nat) : Prop :=
  (g 60, 24 * cap) ∈ σ.live ∧ NewBlkM σ0 m0 T lines σ d (g 60) (24 * cap) ∧ (g 62).toNat / 4 ≤ cap

/-- **After `next`'s `malloc`** (`c670` on): the loop's facts, the current level (`layers[level]`,
ghosts 61 and 62: pointer and length) as its header holds it, `next`'s block. -/
structure XN (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (a : ProductsArgs) (t : Fin 3) (σ : RtState) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  loop : XL σ0 m0 T lines a t σ g d
  cur : ∃ l, EsAt d.dmem (g 61) l ∧ (g 62).toNat = l.length ∧
    StoresLevel l ((LeanVM.Prover.treeLayers a.D (a.P t)).getD (g 58).toNat #[])
  next : ∃ cap, NextBlk σ0 m0 T lines σ g d cap

/-- **Tree `t`'s `Leaves`' words** (`lv`): ghost `90 + i` the word at `8 i` of its 96 bytes at the
entry. -/
def LvG (m0 : MachineData) (t : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ i < 11, g (90 + i) = word m0.dmem (off (reg m0 .rsi) (leavesBytes * t + 8 * i))

/-- **The `fours`' capacity** (ghost 93) is below `2^63`: a `Vec`'s. -/
theorem LvG.cap4 {m0 : MachineData} {t : Nat} {g : Nat → BitVec 64} (hlv : LvG m0 t g) {b : LeavesBufs}
    {l : LeafVecs} (hl : LeavesAt m0.dmem (off (reg m0 .rsi) (leavesBytes * t)) b l) :
    (g 93).toNat < 2 ^ 63 := by
  obtain ⟨-, ⟨⟨⟨cap, hu, -, -, -, hc, -⟩, -⟩, -⟩, -⟩ := hl
  rw [off_off] at hu
  have h3 := hlv 3 (by omega)
  rw [show 90 + 3 = 93 from rfl, show leavesBytes * t + 8 * 3 = leavesBytes * t + 24 by omega,
    word_of_usizeAt hu] at h3
  rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hc

end

end ProverAsm.Bus.X64.Products.BL
