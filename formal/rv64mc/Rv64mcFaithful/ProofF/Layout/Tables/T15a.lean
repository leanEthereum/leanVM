/-
  Rv64mcFaithful.ProofF.Layout.Tables.T15a

  **The first two runs of T15 of `tables`** (`GT15`, labels 1166 to 1216): `runA` (labels 1166 to 1196: `KECCAK`'s
  flushes copied from `sp + 0x4c0` to `sp + 0x460`, its padding of `0x5c0` bytes allocated by the inlined
  `__rust_alloc`, `halt` on `Err` as the part's stop, and zeroed by `memset`; to `LA`) and `runB` (labels 1197 to
  1216: the flushes copied on to `sp + 0x30`, the 200 stack bytes at `sp + 0x2c0` zeroed by `memset`, `keccak_f` on
  them; to `LB`).

  ## Main definitions

  * `T15.PW`: the words of a buffer between two offsets
  * `T15.PadZ`: the padding zeroed, with its bounds
  * `T15.LA`, `T15.LB`: the states at labels 1197 and 1217

  ## Main results

  * `T15.base_keepS`: `Base` kept by writes into the frame or the stack below it
  * `T15.finA`, `T15.finB`: `LA` and `LB` from their runs' facts
  * `T15.runA`, `T15.runB`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Call
import Rv64mcFaithful.ProofF.Layout.Tables.Move
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mc.Proof.Bytecode.StartsB

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

namespace T15

variable {V : Ent} {L : Link} {need : Nat}

/-- The words `p + d` for `lo ≤ d < hi`: a run of stores into a buffer. -/
def PW (p : Word) (lo hi : Nat) (a : Word) : Prop := ∃ d, lo ≤ d ∧ d < hi ∧ a = p + BitVec.ofNat 64 d

/-- `KECCAK`'s padding zeroed: `0x5c0` bytes at `pp`, 8-aligned, in the heap. -/
def PadZ (M : MachineState) (pp : Word) : Prop :=
  pp.toNat % 8 = 0 ∧ 0x20000000 ≤ pp.toNat ∧ pp.toNat + 0x5c0 ≤ 0x78000000 ∧
    ∀ i, i < 184 → M.getMem (pp + BitVec.ofNat 64 (8 * i)) = 0#64

/-- **After the padding's `memset`** (label 1197): its block added at `D + cT15`, the flushes at `sp + 0x460`, the
padding zeroed at `s3`. -/
def LA (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + cT15) (bF ++ [⟨(r .x19).toNat, alignSize 1472⟩]) r M g lv ∧
    Alc r ∧ FlushesAtH M (sl V.sp 0x460) flushesKeccakRust bF ∧ PadZ M (r .x19)


/-- **`LA` from labels 1166 to 1196**: the flushes copied to `sp + 0x460` (memory `M1`), the allocation's block,
`memset`'s zeros. -/
theorem finA (hO : Ok V L need) {D : Nat} {bF : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D bF r M g lv)
    (hF : FlushesAtH M (sl V.sp 0x4c0) flushesKeccakRust bF) {M1 m1 m2 : MachineState} {pp v : Word} {g' : LHeap}
    (hf0 : FrameW (FW V 0x460 0x490) M M1)
    (hv : ∀ o, o < 48 → o % 8 = 0 →
      M1.getMem (sl V.sp 0x460 + BitVec.ofNat 64 o) = M.getMem (sl V.sp 0x4c0 + BitVec.ofNat 64 o))
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 704#64 ∨ a = V.sp + 704#64 + 8 ∨
      a = V.sp + 704#64 + 16) M1 m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 1472 8 pp.toNat g' (m1.setMem 2684362760#64 v))
    (hf3 : FrameW (StackW V.env V.sp (fun a => pp.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < pp.toNat + 1472))
      (m1.setMem 2684362760#64 v) m2)
    (hz : ∀ k < 1472, m2.getByte (pp + BitVec.ofNat 64 k) = 0#8) (hst : V.env.Static m2)
    (hc : m2.code = M.code) {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hA : Alc r') (h19 : r' .x19 = pp) :
    LA V D r' m2 g' (⟨pp.toNat, alignSize 1472⟩ :: lv) := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hss := V.env.stat_le_stack
  have hlay := V.env.layout
  have hlo := hD.lo
  have hhi := hD.hi
  have hal8 := hD.al8
  have a1472 : alignSize 1472 = 1472 := by decide
  rw [a1472] at hhi
  have e704 : (V.sp + 704#64).toNat = V.sp.toNat + 704 := toNat_add_ofNat (by omega)
  have hblk : ∀ a : Word, pp.toNat / 8 * 8 ≤ a.toNat → a.toNat < pp.toNat + 1472 →
      (⟨pp.toNat, alignSize 1472⟩ : Hole).Mem a.toNat := fun a h1 h3 => by
    simp only [Hole.Mem, Hole.stop, a1472]; omega
  have hA2 : AllocAt V.env.alloc m2 g' (⟨pp.toNat, alignSize 1472⟩ :: lv) := allocAt_frame hD.mem hf3 fun a ha => by
    rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact keepA_out hD.mem.1 (by omega)
    · exact hD.keepA (hblk a h1 h3)
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => V.sp.toNat + 0x2c0 ≤ a.toNat ∧
      a.toNat < V.sp.toNat + 0x2c0 + 0x1d0) r M) M m2 := by
    have hx2 := hB.hsp
    refine FrameW.trans ((FrameW.trans (hf0.mono fun a ha => ?_) hf1 fun a ha => ?_).setMem ?_) hf3
      fun a ha => ?_
    · unfold FW at ha; exact .inr (.inl ⟨by omega, by omega⟩)
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl ⟨by omega, by omega⟩)
      · have : (V.sp + 704#64 + 8).toNat = V.sp.toNat + 712 := by rw [BitVec.toNat_add, e704]; simp; omega
        exact .inr (.inl ⟨by omega, by omega⟩)
      · have : (V.sp + 704#64 + 16).toNat = V.sp.toNat + 720 := by rw [BitVec.toNat_add, e704]; simp; omega
        exact .inr (.inl ⟨by omega, by omega⟩)
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
    · rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact .inl ⟨h1, by rw [hx2]; exact h3⟩
      · exact (hD.stepW (sp := V.sp) (hblk a h1 h3)).heapW (fun b hb _ => hb) (by rw [hx2])
  obtain ⟨hB', hKO⟩ := base_call hO hB (regs := r) (bufs := [⟨pp.toNat, alignSize 1472⟩]) hB.hsp
    (fun a ha => ha) (by decide) (by decide) hA2 (hD.postRel []) (by simp) (by simpa using hD.fresh) hFr hst hc h2
  have e712 : (V.sp + 704#64 + 8).toNat = V.sp.toNat + 712 := by rw [BitVec.toNat_add, e704]; simp; omega
  have e720 : (V.sp + 704#64 + 16).toNat = V.sp.toNat + 720 := by rw [BitVec.toNat_add, e704]; simp; omega
  have hsl : ∀ o, o < 0x600 → (o < 0x2c0 ∨ 0x2d8 ≤ o) → m2.getMem (sl V.sp o) = M1.getMem (sl V.sp o) := by
    intro o h1 h3
    have e := sl_toNat hO h1
    rw [hf3 _ ?_, MachineState.getMem_setMem_ne ?_, hf1 _ ?_]
    · rintro (h | h | h | h)
      · rcases stepW_img hO h with h | h | h <;> omega
      all_goals have := congrArg BitVec.toNat h; omega
    · intro he; have := congrArg BitVec.toNat he; rw [e] at this; simp at this; omega
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
  have hbs : ∀ b ∈ bF, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hzw := Rv64mc.Proof.Bytecode.StartsB.starts_zero (K := 183) (M := m2) hal8 (by omega) hz
  unfold LA
  rw [h19]
  refine ⟨bF, hB', hA, flushesAtH_move hF (fun o h1 h3 => ?_) fun y ⟨c, hc, hm⟩ => hKO.2 c (hbs c hc) y hm,
    hal8, by omega, by omega, fun i hi => hzw i (by omega)⟩
  have h := hsl (0x460 + o) (by omega) (by omega)
  rw [← hv o h1 h3, sl, Layout.addN]
  exact h

set_option rv_sym.heap true in
/-- **Labels 1166 to 1196**: from `CX`, the flushes copied, the padding allocated (halting on `Err`) and zeroed. -/
theorem runA (hO : Ok V L need) {D : Nat} (hS : Stops V (D + cT15)) (k : From V (LA V D) 2394) :
    From V (V.on CX D) 2332 := by
  intro r M g lv hC
  obtain ⟨bF, hB, hA, hF⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  obtain ⟨nM, hM, hnM⟩ := hO.callees.memset
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hWt : WindowsH V.env V.top M := hO.pre.2.after hB.code
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2394] with [hL, hnM] using [ha, hM, hH]
  rotate_right
  · have e712 : (V.sp + 712#64).toNat = (V.sp + 704#64).toNat + 8 := by
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]
    have hn := AffErr.of_eq hret1_16 e712 hc
    intro fr st r' m' h10 hacc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    unfold cT15 at hr
    rw [show (1472#64 : Word).toNat = 1472 from rfl]
    omega
  · repeat refine EnvH.static_setMem_stack ?_ ?_
    · exact hB.static
    all_goals rw [toNat_add_ofNat (by omega)]; omega
  all_goals
    have e704 : (V.sp + 704#64).toNat = V.sp.toNat + 704 := toNat_add_ofNat (by omega)
    have e712 : (V.sp + 712#64).toNat = (V.sp + 704#64).toNat + 8 := by
      rw [toNat_add_ofNat (by omega), e704]
    have e720 : (V.sp + 720#64).toNat = (V.sp + 704#64).toNat + 16 := by
      rw [toNat_add_ofNat (by omega), e704]
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e712 hc
    have hq := hN.ptr (V.sp + 704#64) rfl
    have hD := hN.done (V.sp + 720#64) e720
    have e1472 : (1472#64 : Word).toNat = 1472 := rfl
    have e8 : (8#64 : Word).toNat = 8 := rfl
    have a1472 : alignSize 1472 = 1472 := by decide
    simp only [e1472, e8] at hD
    try simp only [e1472] at hret2_14 hret2_16 hret2_17
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    rw [a1472] at hhi
    rw [← hq] at hlo hhi hal8
  · exact .inr (.inr ⟨by omega, by omega⟩)
  · subst hq
    refine k _ _ _ _ (finA hO hB hF ?_ ?_ hret1_14 hD hret2_14 (fun k hk => (hret2_16 k hk).trans rfl) hret2_15
      (by simp only [MachineState.code_setMem, hret2_18, hret1_17]) rfl ⟨rfl, rfl⟩ rfl)
    · (repeat refine FrameW.setMem ?_ (fw_sl hO (by decide) (by decide) (by decide)))
      exact FrameW.refl _ _
    · intro o ho h8
      obtain rfl | rfl | rfl | rfl | rfl | rfl : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by omega
      all_goals simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc,
        BitVec.reduceAdd, getMem_sl_ne, MachineState.getMem_setMem_eq]

/-- **`Base` kept by writes into the frame or the stack below it** that miss the saves and `sret`. -/
theorem base_keepS (hO : Ok V L need) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g : LHeap} {lv : List Hole} {W : Word → Prop} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf : FrameW W M M') (hW : ∀ x, W x → V.env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < V.sp.toNat + 0x598 ∧
      (x.toNat < V.sp.toNat ∨ V.sp.toNat + 0x18 ≤ x.toNat))
    (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r' M' g lv := by
  have hfr := hO.fr
  have hlay := V.env.layout
  obtain ⟨-, hsv, hsr, ⟨hA, hp, hb, hhi'⟩, hF, hst, hcd⟩ := hB
  have e : ∀ o, o < 0x600 → (o < 0x18 ∨ 0x598 ≤ o) → M'.getMem (sl V.sp o) = M.getMem (sl V.sp o) :=
    fun o h1 h2 => hf _ fun hx => by have := hW _ hx; have := sl_toNat hO h1; omega
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hsv
  refine ⟨h2, ⟨(e _ (by decide) (by decide)).trans s1, (e _ (by decide) (by decide)).trans s2,
    (e _ (by decide) (by decide)).trans s3, (e _ (by decide) (by decide)).trans s4,
    (e _ (by decide) (by decide)).trans s5, (e _ (by decide) (by decide)).trans s6,
    (e _ (by decide) (by decide)).trans s7, (e _ (by decide) (by decide)).trans s8,
    (e _ (by decide) (by decide)).trans s9, (e _ (by decide) (by decide)).trans s10,
    (e _ (by decide) (by decide)).trans s11, (e _ (by decide) (by decide)).trans s12,
    (e _ (by decide) (by decide)).trans s13⟩, (e _ (by decide) (by decide)).trans hsr,
    ⟨Drop.VecVecForm.allocAt_above hA fun a ha => hf a fun hx => by have := hW _ hx; omega, hp, hb, hhi'⟩,
    fun a ha => (hf a fun hw => ha (StepW.stack (by have := hW _ hw; omega)
      (by rw [toNat_add_ofNat (by omega)]; have := hW _ hw; omega))).trans (hF a ha),
    V.env.static_frameW hst hf fun a hw => by have := hW _ hw; omega, hc.trans hcd⟩

/-- **After `keccak_f`** (label 1217): `KECCAK`'s flushes at `sp + 0x30`, the padding zeroed at `s3`, the output
lanes `keccak_f` of the zero state at `sp + 0x2c0`. -/
def LB (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ bF, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + cT15) (bF ++ [⟨(r .x19).toNat, alignSize 1472⟩]) r M g lv ∧
    Alc r ∧ FlushesAtH M (sl V.sp 0x30) flushesKeccakRust bF ∧ PadZ M (r .x19) ∧
    WordsAt M (sl V.sp 0x2c0) (keccakFRust (List.replicate 25 0#64))

/-- **`LB` from labels 1197 to 1216**: the flushes copied to `sp + 0x30` (memory `M1`), the stack's `memset` and
`keccak_f`'s writes, its output lanes. -/
theorem finB (hO : Ok V L need) {D : Nat} {bF : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + cT15) (bF ++ [⟨(r .x19).toNat, alignSize 1472⟩]) r M g lv)
    (hF : FlushesAtH M (sl V.sp 0x460) flushesKeccakRust bF) (hZ : PadZ M (r .x19)) {M1 m1 m2 : MachineState}
    (hf0 : FrameW (FW V 0x30 0x60) M M1)
    (hv : ∀ o, o < 48 → o % 8 = 0 →
      M1.getMem (sl V.sp 0x30 + BitVec.ofNat 64 o) = M.getMem (sl V.sp 0x460 + BitVec.ofNat 64 o))
    (hf1 : FrameW (StackW V.env V.sp (fun a => (V.sp + 704#64).toNat / 8 * 8 ≤ a.toNat ∧
      a.toNat < (V.sp + 704#64).toNat + 200)) M1 m1) {R : Reg → Word}
    (hf2 : FrameW (StackW V.env V.sp (stateW R)) m1 m2)
    (hR : R .x10 = V.sp + 704#64) (hW : WordsAt m2 (sl V.sp 0x2c0) (keccakFRust (List.replicate 25 0#64)))
    (hc0 : M1.code = M.code) (hc : m2.code = M1.code) {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hA : Alc r')
    (h19 : r' .x19 = r .x19) : LB V D r' m2 g lv := by
  have hfr := hO.fr
  have e704 : (V.sp + 704#64).toNat = V.sp.toNat + 704 := toNat_add_ofNat (by omega)
  have hf12 : FrameW (StackW V.env V.sp (fun a => (V.sp + 704#64).toNat / 8 * 8 ≤ a.toNat ∧
      a.toNat < (V.sp + 704#64).toNat + 200)) M1 m2 := FrameW.trans hf1 hf2 fun a ha => by
    rcases ha with h | h
    · exact .inl h
    · unfold stateW at h; rw [hR] at h; exact .inr ⟨by omega, by omega⟩
  have hB1 := base_keepS hO (base_keep hO hB hf0 (by decide) (by decide) hc0 hB.hsp) hf12
    (fun x hx => by rcases hx with h | h <;> omega) hc h2
  have hlow : ∀ a : Word, a.toNat < V.env.stackLimit.toNat → m2.getMem a = M.getMem a := fun a ha =>
    (hf12 a fun h => by rcases h with h | h <;> omega).trans (fw_low hO hf0 ha)
  have hbs : ∀ b ∈ bF, b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb))
  obtain ⟨z1, z2, z3, z4⟩ := hZ
  unfold LB
  rw [h19]
  refine ⟨bF, hB1, hA, flushesAtH_move hF (fun o h1 h3 => ?_) fun y ⟨c, hc, hm⟩ => hlow y ?_,
    ⟨z1, z2, z3, fun i hi => (hlow _ ?_).trans (z4 i hi)⟩, hW⟩
  · rw [← hv o h1 h3]
    refine hf12 _ fun h => ?_
    have e : (sl V.sp 0x30 + BitVec.ofNat 64 o).toNat = V.sp.toNat + 0x30 + o := by
      rw [Layout.addN]; have := sl_toNat hO (o := 0x30 + o) (by omega); unfold sl at this; omega
    rcases h with h | h <;> omega
  · have := blk_heap hO hB.heap.1 (hbs c hc); simp only [Hole.Mem, Hole.stop] at hm; omega
  · rw [toNat_add_ofNat (by omega)]; omega

set_option rv_sym.heap true in
/-- **Labels 1197 to 1216**: the flushes copied to `sp + 0x30`, `keccak_f` on a zeroed state at `sp + 0x2c0`. -/
theorem runB (hO : Ok V L need) (D : Nat) (k : From V (LB V D) 2434) : From V (LA V D) 2394 := by
  intro r M g lv hC
  obtain ⟨bF, hB, hA, hF, hZ⟩ := hC
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hae := hO.fx.hae
  obtain ⟨nM, hM, hnM⟩ := hO.callees.memset
  obtain ⟨nK, hK, hnK⟩ := hO.callees.keccakF
  have hkfw := hK (List.replicate 25 0#64)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hWt : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hR := And.intro h2 (And.intro hA.1 hA.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2434] with [hL, hnM, hnK] using [hM, hkfw]
  · repeat refine EnvH.static_setMem_stack ?_ ?_
    · exact hB.static
    all_goals rw [toNat_add_ofNat (by omega)]; omega
  · have hzw := Rv64mc.Proof.Bytecode.StartsB.starts_zero (K := 24) (M := m1) (sl_al hO (o := 704) (by decide)
      (by decide)) (by rw [toNat_add_ofNat (by omega)]; omega) fun k hk => (hret1_16 k hk).trans rfl
    refine ⟨by rw [toNat_add_ofNat (by omega)]; simp; omega, fun k hk => ?_⟩
    simp only [List.length_replicate] at hk
    rw [List.getElem_replicate]
    exact hzw k (by omega)
  · have e200 : (200#64 : Word).toNat = 200 := rfl
    simp only [e200] at hret1_14
    refine k _ _ g lv (finB hO hB hF hZ ?_ ?_ hret1_14 hret2_14 rfl hret2_16
      (by simp only [MachineState.code_setMem]) (hret2_17.trans hret1_18)
      rfl ⟨rfl, rfl⟩ rfl)
    · (repeat refine FrameW.setMem ?_ (fw_sl hO (by decide) (by decide) (by decide)))
      exact FrameW.refl _ _
    · intro o ho h8
      obtain rfl | rfl | rfl | rfl | rfl | rfl : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by omega
      all_goals simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc,
        BitVec.reduceAdd, getMem_sl_ne, MachineState.getMem_setMem_eq]

end T15

end Rv64mc.ProofF.Layout.Tables
