/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.Lemmas

  **`flushes_arith` as an instance of the frame kit** (`Layout/Frame/`), and the kit's frame and free lemmas stated
  over `flushes_arith`'s own `Ok`, `Base` and `Stops`: its entry as a `Frame.Ent` (`Ent.g`), its frame's layout `lay`
  (`0x1a0` bytes, scratch slots `[0, 0x138)` below the saves, `Km` the saves, `Kr` `sret` in `s1`), its `Base` as
  `BaseG lay` (`base_iff`) and its `Ok` as the kit's `Ctx` (`Ok.ctx`). The `fa_` lemmas are thin instantiations:
  where the kit asks for the registers' invariant, they ask `r' .x9 = V.R0 .x10`. `Call.lean` has the call lemmas.

  ## Main definitions

  * `Ent.g`, `lay`, `FW`, `Kp`, `KpO`, `KpG` (the kit's, at `flushes_arith`'s frame)

  ## Main results

  * `sp_add`, `Ok.fr`, `base_iff`, `Ok.ctx`
  * `fa_sl_toNat`, `fa_sl_nc`, `fa_sl_al`, `fa_fw_sl`, `fa_blk_bd`, `fa_stops_mono`
  * `Kp.refl`, `Kp.step`, `Kp.kpO`, `Kp.form`, `Kp.flushes`, `KpO.mono`, `KpO.form`, `KpO.flushes`, `KpG.form`,
    `KpG.flushes`: the kit's, their values at `V.sp`
  * `fa_base_entry`, `fa_base_keep`, `fa_form_keep`, `fa_flushes_keep`, `fa_base_perm`, `fa_base_storeB`,
    `fa_free_post`
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.Parts
import Rv64mcFaithful.ProofF.Layout.Frame.Alloc

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)
open Rv64mc.ProofF.Layout.Frame (BaseG Ctx)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)

/-! ## The instance -/

/-- `flushes_arith`'s entry as the kit's, its frame's base `sp`. -/
def Ent.g (V : Ent) : Frame.Ent := ⟨V.env, V.p, V.i, V.Q, V.ret, V.top, V.rest, V.R0, V.m0, V.live, V.τ, V.sp⟩

/-- **`flushes_arith`'s frame**: `0x1a0` bytes, the scratch slots `[0, 0x138)`, the saves, `sret` in `s1`. -/
abbrev lay : Frame.Lay := ⟨0x1a0, 0, 0x138, Saved, fun R0 r => r .x9 = R0 .x10⟩

/-- The frame slots from `sp + lo` to `sp + hi`. -/
abbrev FW (V : Ent) (lo hi : Nat) : Word → Prop := Frame.FW V.g lo hi

/-- The frame slots and the words of the blocks in use `lv` as in `Ms`. -/
abbrev Kp (V : Ent) (lv : List Hole) (Ms M : MachineState) : Prop := Frame.Kp lay V.g lv Ms M

/-- The frame slots outside `[o, o + n)` and the words of the blocks in use `lv` as in `Ms`. -/
abbrev KpO (V : Ent) (lv : List Hole) (o n : Nat) (Ms M : MachineState) : Prop := Frame.KpO lay V.g lv o n Ms M

/-- The frame slots outside `P` and the words of the blocks in use `lv` as in `Ms`. -/
abbrev KpG (V : Ent) (lv : List Hole) (P : Nat → Prop) (Ms M : MachineState) : Prop := Frame.KpG lay V.g lv P Ms M

theorem sp_add (V : Ent) : V.sp + 0x1a0#64 = V.top := by
  simp only [Ent.sp, BitVec.add_assoc]; exact BitVec.add_zero _

theorem base_iff {env : EnvH} {sp : Word} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {τ D : Nat}
    {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} :
    Base env sp R0 m0 live τ D B r M g lv ↔ BaseG lay env sp R0 m0 live τ D B r M g lv :=
  ⟨fun h => ⟨h.hsp, h.saved, h.sret, h.heap, h.frame, h.static, h.code⟩,
    fun h => ⟨h.hsp, h.km, h.kr, h.heap, h.frame, h.static, h.code⟩⟩

variable {V : Ent} {L : Link} {need : Nat}

/-- **The frame's numbers**: `sp + 0x1a0 = top`, `0x600` bytes of stack below `top`, the stack window. -/
theorem Ok.fr (hO : Ok V L need) : V.sp.toNat + 0x1a0 = V.top.toNat ∧
    V.env.stackLimit.toNat + 0x600 ≤ V.top.toNat ∧ V.top.toNat ≤ 0xc0000000 ∧
    0xa0000000 ≤ V.env.stackLimit.toNat := by
  have hs := hO.fx.stk
  have hn := hO.fx.needLe
  rw [sp_add] at hs
  have ht := hO.pre.2.top_le
  have hl := hO.pre.2.stackLimit_ge
  simp only [GenF.Needs.Verifier.Layout.FlushesArith] at hn
  have e : V.sp.toNat + 0x1a0 = V.top.toNat := by
    unfold Ent.sp; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  omega

/-- **`Ok` gives the kit's run facts.** -/
theorem Ok.ctx (hO : Ok V L need) : Ctx lay V.g need (tmpl L) where
  hp := hO.fx.hp
  hae := hO.fx.hae
  top := sp_add V
  spN := hO.fr.1
  stk := by have := hO.fx.stk; rw [sp_add] at this; exact this
  fsn := by
    have := hO.fx.needLe; simp only [GenF.Needs.Verifier.Layout.FlushesArith] at this; show 0x1a0 ≤ need; omega
  fs16 := by decide
  al := by have := hO.fx.al; rw [sp_add] at this; exact this
  win := hO.pre.2
  hheap := hO.fx.hheap
  lohi := by decide
  hifs := by decide
  km := fun M M' h ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ =>
    ⟨(h _ (by decide) (by decide)).trans s1, (h _ (by decide) (by decide)).trans s2,
      (h _ (by decide) (by decide)).trans s3, (h _ (by decide) (by decide)).trans s4,
      (h _ (by decide) (by decide)).trans s5, (h _ (by decide) (by decide)).trans s6,
      (h _ (by decide) (by decide)).trans s7, (h _ (by decide) (by decide)).trans s8,
      (h _ (by decide) (by decide)).trans s9, (h _ (by decide) (by decide)).trans s10,
      (h _ (by decide) (by decide)).trans s11, (h _ (by decide) (by decide)).trans s12,
      (h _ (by decide) (by decide)).trans s13⟩
  kr := fun _ _ habi h => habi.2.2.1.trans h

/-! ## The frame's numbers -/

theorem fa_sl_toNat (hO : Ok V L need) {o : Nat} (ho : o < 0x1a0) : (sl V.sp o).toNat = V.sp.toNat + o :=
  Frame.sl_toNat hO.ctx ho

/-- A store into a frame slot hits no code. -/
theorem fa_sl_nc (hO : Ok V L need) {M : MachineState} (hc : M.code = V.m0.code) {o : Nat} (ho : o + 8 ≤ 0x1a0) :
    noCodeAt M (V.sp + BitVec.ofNat 64 o) 8 = true :=
  Frame.sl_nc hO.ctx hc ho

/-- A frame slot at an 8-aligned offset is 8-aligned. -/
theorem fa_sl_al (hO : Ok V L need) {o : Nat} (ho : o < 0x1a0) (h8 : o % 8 = 0) :
    (V.sp + BitVec.ofNat 64 o).toNat % 8 = 0 :=
  Frame.sl_al hO.ctx ho h8

theorem fa_fw_sl (hO : Ok V L need) {lo hi o : Nat} (h1 : lo ≤ o) (h2 : o < hi) (h3 : hi ≤ 0x1a0) :
    FW V lo hi (V.sp + BitVec.ofNat 64 o) :=
  Frame.fw_sl hO.ctx h1 h2 h3

/-- A block in use lies in the heap, 8-aligned, at least a header. -/
theorem fa_blk_bd (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {b : Hole} (hb : b ∈ lv) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ 16 ≤ b.size ∧ b.addr % 8 = 0 :=
  Frame.blk_bd hO.ctx hA hb

/-- **A part's stop at a lower bound.** -/
theorem fa_stops_mono {P P' : Nat} (h : Stops V P) (hP : P' ≤ P) : Stops V P' :=
  Frame.stops_mono (V := V.g) h hP

/-! ## Reading values back through `Kp`, `KpO`, `KpG` (at `V.sp`, not the kit's `V.g.sp`) -/

theorem Kp.refl (lv : List Hole) (M : MachineState) : Kp V lv M M := Frame.Kp.refl lv M

/-- A step from the frame's `sp` keeps `Kp` for the blocks in use after it. -/
theorem Kp.step (hO : Ok V L need) {lv lv' : List Hole} {Ms M M' : MachineState} {g : LHeap}
    (hK : Kp V lv Ms M) (hA : AllocAt V.env.alloc M g lv) (hl : ∀ c ∈ lv', c ∈ lv)
    (hF : FrameW (StepW V.env lv' V.sp) M M') : Kp V lv' Ms M' :=
  Frame.Kp.step hO.ctx hK hA hl hF

theorem Kp.kpO {lv : List Hole} {Ms M : MachineState} (h : Kp V lv Ms M) (o n : Nat) : KpO V lv o n Ms M :=
  Frame.Kp.kpO h o n

theorem Kp.form {lv : List Hole} {Ms M : MachineState} (hK : Kp V lv Ms M) {o : Nat} (ho : o + 24 ≤ 0x1a0)
    {f : Form} {bs : List Hole} (hF : FormAtH Ms (sl V.sp o) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) :
    FormAtH M (sl V.sp o) f bs :=
  Frame.Kp.form hK ho hF hbs

theorem Kp.flushes {lv : List Hole} {Ms M : MachineState} (hK : Kp V lv Ms M) {o : Nat} (ho : o + 48 ≤ 0x1a0)
    {f : Flushes} {bs : List Hole} (hF : FlushesAtH Ms (sl V.sp o) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) :
    FlushesAtH M (sl V.sp o) f bs :=
  Frame.Kp.flushes hK ho hF hbs

/-- `KpO` for fewer blocks. -/
theorem KpO.mono {lv lv' : List Hole} {o n : Nat} {Ms M : MachineState} (h : KpO V lv o n Ms M)
    (hs : ∀ b ∈ lv', b ∈ lv) : KpO V lv' o n Ms M :=
  Frame.KpO.mono h hs

theorem KpO.form {lv : List Hole} {o n : Nat} {Ms M : MachineState} (hK : KpO V lv o n Ms M) {a : Nat}
    (ha : a + 24 ≤ 0x1a0) (hw : a + 24 ≤ o ∨ o + n ≤ a) {f : Form} {bs : List Hole}
    (hF : FormAtH Ms (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) : FormAtH M (sl V.sp a) f bs :=
  Frame.KpO.form hK ha hw hF hbs

theorem KpO.flushes {lv : List Hole} {o n : Nat} {Ms M : MachineState} (hK : KpO V lv o n Ms M) {a : Nat}
    (ha : a + 48 ≤ 0x1a0) (hw : a + 48 ≤ o ∨ o + n ≤ a) {f : Flushes} {bs : List Hole}
    (hF : FlushesAtH Ms (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) : FlushesAtH M (sl V.sp a) f bs :=
  Frame.KpO.flushes hK ha hw hF hbs

theorem KpG.form {lv : List Hole} {P : Nat → Prop} {Ms M : MachineState} (hK : KpG V lv P Ms M) {a : Nat}
    (ha : a + 24 ≤ 0x1a0) (hw : ∀ o', P o' → o' < a ∨ a + 24 ≤ o') {f : Form} {bs : List Hole}
    (hF : FormAtH Ms (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) : FormAtH M (sl V.sp a) f bs :=
  Frame.KpG.form hK ha hw hF hbs

theorem KpG.flushes {lv : List Hole} {P : Nat → Prop} {Ms M : MachineState} (hK : KpG V lv P Ms M) {a : Nat}
    (ha : a + 48 ≤ 0x1a0) (hw : ∀ o', P o' → o' < a ∨ a + 48 ≤ o') {f : Flushes} {bs : List Hole}
    (hF : FlushesAtH Ms (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) : FlushesAtH M (sl V.sp a) f bs :=
  Frame.KpG.flushes hK ha hw hF hbs

/-! ## What runs of stores and frees keep -/

/-- **`Base` after the prologue**, at the bound `0` with no block built: the stores into the frame leave the
allocator, the static data and the code, the saves are in their slots and `sret` in `s1`. -/
theorem fa_base_entry (hO : Ok V L need) {g : LHeap} (hA : AllocAt V.env.alloc V.m0 g V.live)
    (hτ : g.list.hi ≤ V.τ) {M : MachineState} (hf : FrameW (FW V 0 0x1a0) V.m0 M) (hc : M.code = V.m0.code)
    (hsv : Saved V.sp V.R0 M) {r : Reg → Word} (h2 : r .x2 = V.sp) (h9 : r .x9 = V.R0 .x10) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ 0 [] r M g V.live := by
  have hfr := hO.fr
  have hlay := V.env.layout
  refine ⟨h2, hsv, h9, ⟨Drop.VecVecForm.allocAt_above hA fun a ha => hf a fun hw => by
      unfold FW Frame.FW at hw; simp only [Ent.g] at hw; omega,
    List.Perm.refl _, fun b hb => absurd hb List.not_mem_nil, by omega⟩, fun a ha => hf a fun hw => ha ?_,
    V.env.static_frameW hO.pre.1.2.2.1 hf fun a hw => by unfold FW Frame.FW at hw; simp only [Ent.g] at hw; omega,
    hc⟩
  unfold FW Frame.FW at hw; simp only [Ent.g] at hw
  exact StepW.stack (by omega) (by rw [sp_add]; omega)

/-- **`Base` is kept by stores into the frame below the saves**, `sret` still in `s1`. -/
theorem fa_base_keep (hO : Ok V L need) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g : LHeap} {lv : List Hole} {lo hi : Nat} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf : FrameW (FW V lo hi) M M') (hhi : hi ≤ 0x138) (hc : M'.code = M.code) (h2 : r' .x2 = V.sp)
    (h9 : r' .x9 = V.R0 .x10) : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r' M' g lv :=
  base_iff.2 (Frame.base_keep hO.ctx (base_iff.1 hB) hf (Nat.zero_le _) hhi hc h2 h9)

/-- **A `Form` at a slot the stores miss**, owning blocks in use, is kept. -/
theorem fa_form_keep (hO : Ok V L need) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {lo hi a : Nat} (hf : FrameW (FW V lo hi) M M') (ha : a + 24 ≤ 0x1a0)
    (hw : a + 24 ≤ lo ∨ hi ≤ a) {f : Form} {bs : List Hole} (hF : FormAtH M (sl V.sp a) f bs)
    (hbs : ∀ b ∈ bs, b ∈ lv) : FormAtH M' (sl V.sp a) f bs :=
  Frame.form_keep hO.ctx hA hf ha hw hF hbs

/-- **A `Flushes` at a slot the stores miss**, owning blocks in use, is kept. -/
theorem fa_flushes_keep (hO : Ok V L need) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {lo hi a : Nat} (hf : FrameW (FW V lo hi) M M') (ha : a + 48 ≤ 0x1a0)
    (hw : a + 48 ≤ lo ∨ hi ≤ a) {f : Flushes} {bs : List Hole} (hF : FlushesAtH M (sl V.sp a) f bs)
    (hbs : ∀ b ∈ bs, b ∈ lv) : FlushesAtH M' (sl V.sp a) f bs :=
  Frame.flushes_keep hO.ctx hA hf ha hw hF hbs

/-- **`Base` is up to a permutation of its blocks.** -/
theorem fa_base_perm {D : Nat} {B B' : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) (hp : B.Perm B') :
    Base V.env V.sp V.R0 V.m0 V.live V.τ D B' r M g lv :=
  base_iff.2 (Frame.base_perm (V := V.g) (base_iff.1 hB) hp)

/-- **`Base` through stores into a block it lists** (a buffer the part fills), `sret` still in `s1`. -/
theorem fa_base_storeB (hO : Ok V L need) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) {b : Hole} (hb : b ∈ B)
    (hf : FrameW (fun a => b.Mem a.toNat) M M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp)
    (h9 : r' .x9 = V.R0 .x10) : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r' M' g lv :=
  base_iff.2 (Frame.base_storeB hO.ctx (base_iff.1 hB) hb hf hc h2 h9)

/-- **A free site of a block of `Base`'s `B`** (a drop's `deallocate`, `DeallocSpecTC` through `free_contract`):
after it and the `used` update, `Base` without the block at any registers with `sp` and `sret` in `s1`, and `Kp`
for the blocks still in use. -/
theorem fa_free_post (hO : Ok V L need) {D : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} {b : Hole} {Ms : MachineState} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hb : b ∈ B) (hK : Kp V lv Ms M) {regs r1 : Reg → Word} {m1 : MachineState} (h2 : regs .x2 = V.sp)
    (h10 : (regs .x10).toNat = V.env.alloc.heap + 8) (h11 : (regs .x11).toNat = b.addr)
    (h13 : alignSize (regs .x13).toNat = b.size)
    (hf : FrameW (Alloc.Hyps.DeallocW V.env g.list regs M) M m1) (hpost : Alloc.Hyps.DeallocPost g.list regs M r1 m1)
    (hS : V.env.Static m1) (hc : m1.code = M.code) :
    ∃ g', (∀ r' : Reg → Word, r' .x2 = V.sp → r' .x9 = V.R0 .x10 →
      Base V.env V.sp V.R0 V.m0 V.live V.τ D (B.erase b) r'
        (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) g' (lv.erase b)) ∧
      Kp V (lv.erase b) Ms (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
  obtain ⟨g', hB', hK'⟩ := Frame.free_post hO.ctx (base_iff.1 hB) hb hK h2 h10 h11 h13 hf hpost hS hc
  exact ⟨g', fun r' h2' h9 => base_iff.2 (hB' r' h2' h9), hK'⟩

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.Ok.ctx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.Ok.ctx
