/-
  Rv64mcFaithful.ProofF.Layout.Tables.T8

  **T8 of `tables`** (`GT8`, labels 955 to 1035): side 0's `memory` on cell `c`: `constant(GEN)` built inline (a
  40-byte terms' buffer through the inlined `GlobalAlloc::alloc`, `halt` on `Err`, the part's stop) with its header at
  `sp + 0x538`, the address's header copied from `sp + 0xc0` to `sp + 0x550`, `col(count, 1)` built inline at
  `sp + 0xf0` (its monomial in 8 bytes, `E::pow(GEN, 1)`, its terms' buffer of 40 bytes), then `Flushes::counted` on
  the `Flushes` at `sp + 0x4c0` (`counted_call`), to `CC0`.

  ## Main definitions

  * `KpG`: the frame slots outside a set and the words of the blocks in use as in a starting memory
  * `T8.EK`: what every state of T8 and T10 keeps from its cut (the `Flushes`, the side's slots, the lane tables, the
    `values`, the later sides' tuples)
  * `T8.RK`: the loop registers
  * `T8.S1`, `T8.S2`: the states after `constant(GEN)` (label 984) and after `col`'s monomial and `E::pow` (label
    1006)

  ## Main results

  * `KpG.form`, `KpG.flushes`, `frameW_used`, `notStep_sl`, `site_keep`, `allocG`
  * in `T8`: `EK.keepG`, `finA`, `segA`, `segB`, `callC`, `finC`, `segC`
  * `gT8`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T14
import Rv64mcFaithful.ProofF.Layout.Tables.T13b

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr allocAt_frame keepA_out)

variable {V : Ent} {L : Link} {need : Nat}

/-! ## Allocations whose stores hit two windows of the frame -/

/-- **The frame slots outside `P` and the words of the blocks in use `lv`** as in `Ms` (`KpO` for any set). -/
def KpG (V : Ent) (lv : List Hole) (P : Nat → Prop) (Ms M : MachineState) : Prop :=
  (∀ o', o' < 0x600 → ¬ P o' → M.getMem (sl V.sp o') = Ms.getMem (sl V.sp o')) ∧
    ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a

theorem KpG.form {lv : List Hole} {P : Nat → Prop} {Ms M : MachineState} (hK : KpG V lv P Ms M) {a : Nat}
    (ha : a + 24 ≤ 0x600) (hw : ∀ o', P o' → o' < a ∨ a + 24 ≤ o') {f : Form} {bs : List Hole}
    (hF : FormAtH Ms (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) : FormAtH M (sl V.sp a) f bs :=
  hF.keep (frameW_ne Ms M) (fun k hk h => h (by
      rw [addN]; exact hK.1 _ (by omega) fun hp => by have := hw _ hp; omega))
    fun b hb x h1 h2 h => h (hK.2 b (hbs b hb) x ⟨h1, h2⟩)

theorem KpG.flushes {lv : List Hole} {P : Nat → Prop} {Ms M : MachineState} (hK : KpG V lv P Ms M) {a : Nat}
    (ha : a + 48 ≤ 0x600) (hw : ∀ o', P o' → o' < a ∨ a + 48 ≤ o') {f : Flushes} {bs : List Hole}
    (hF : FlushesAtH Ms (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv) : FlushesAtH M (sl V.sp a) f bs :=
  flushes_keepG (frameW_ne Ms M) (fun k hk h => h (by
      rw [addN]; exact hK.1 _ (by omega) fun hp => by have := hw _ hp; omega)) hF
    fun b hb x h1 h2 h => h (hK.2 b (hbs b hb) x ⟨h1, h2⟩)

/-- **A run's frame with the allocator's `used` store taken out**: what the allocation's `AllocNew` is stated at. -/
theorem frameW_used {m1 M' : MachineState} {u v : Word} {W W' : Word → Prop}
    (h : FrameW (fun a => a.toNat = u.toNat ∨ W a) m1 M') (hv : M'.getMem u = v) (hW : ∀ a, W a → W' a) :
    FrameW W' (m1.setMem u v) M' := fun a ha => by
  by_cases hA : a = u
  · subst hA; rw [hv, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne hA]
    exact h a fun h' => h'.elim (fun e => hA (BitVec.eq_of_toNat_eq e)) fun hw => ha (hW a hw)

/-- A frame slot is not in a step's write set. -/
theorem notStep_sl (hO : Ok V L need) {lv : List Hole} {o : Nat} (ho : o < 0x600) :
    ¬ StepW V.env lv V.sp (sl V.sp o) := by
  have e := sl_toNat hO ho
  have hfr := hO.fr
  have hss := V.env.stat_le_stack
  have hae := hO.fx.hae
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  rintro (h | h | h | ⟨-, h, -⟩)
  · omega
  · exact h
  · rw [hae] at h; simp only [AllocEnv.image] at h; omega
  · rw [hae] at h; simp only [AllocEnv.image] at h; omega

/-- **A frame slot outside an allocation's result** is kept by the allocator's call. -/
theorem site_keep (hO : Ok V L need) {lv : List Hole} {o o' : Nat} {M m1 : MachineState}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = sl V.sp o ∨ a = sl V.sp o + 8 ∨ a = sl V.sp o + 16) M m1)
    (ho : o + 24 ≤ 0x600) (ho' : o' < 0x600) (hw : o' < o ∨ o + 24 ≤ o') :
    m1.getMem (sl V.sp o') = M.getMem (sl V.sp o') := by
  have e := sl_toNat hO ho'
  have e0 := sl_toNat hO (o := o) (by omega)
  have hfr := hO.fr
  refine hf1 _ fun h => ?_
  rcases h with h | h | h | h
  · exact notStep_sl hO ho' h
  · have := congrArg BitVec.toNat h; rw [e, e0] at this; omega
  · have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_add, e0] at this; simp at this; omega
  · have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_add, e0] at this; simp at this; omega

/-- **An inlined allocation of `s` bytes, its result in the slots `[o, o + 24)`, then stores into the new block and
into the frame window `[w0, w1)`**, both windows within `[lo, hi)`: `Base` at `D + alignSize s` with the block
added, and `KpG` of the two windows for the blocks in use before. -/
theorem allocG (hO : Ok V L need) {D s o w0 w1 lo hi : Nat} {B : List Hole} {r r' : Reg → Word}
    {M m1 M' : MachineState} {g g' : LHeap} {lv : List Hole} {q : Nat} {v : Word}
    (hlo : 0x18 ≤ lo) (hhi : hi ≤ 0x598) (ho1 : lo ≤ o) (ho2 : o + 24 ≤ hi) (hw1 : lo ≤ w0) (hw2 : w1 ≤ hi)
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = sl V.sp o ∨ a = sl V.sp o + 8 ∨ a = sl V.sp o + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) s 8 q g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize s) ∨ FW V w0 w1 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64 v) M')
    (hst : V.env.Static M') (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize s) (B ++ [⟨q, alignSize s⟩]) r' M' g'
      (⟨q, alignSize s⟩ :: lv) ∧
      KpG V lv (fun o' => (o ≤ o' ∧ o' < o + 24) ∨ (w0 ≤ o' ∧ o' < w1)) M M' := by
  have hfr := hO.fr
  have hae := hO.fx.hae
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hae
  have hss := V.env.stat_le_stack
  have hlo' := hD.lo
  have hhi' := hD.hi
  have e0 : (sl V.sp o).toNat = V.sp.toNat + o := sl_toNat hO (by omega)
  have e8 : (sl V.sp o + 8).toNat = V.sp.toNat + o + 8 := by rw [BitVec.toNat_add, e0]; simp; omega
  have e16 : (sl V.sp o + 16).toNat = V.sp.toNat + o + 16 := by rw [BitVec.toNat_add, e0]; simp; omega
  have hblk : ∀ a : Word, q ≤ a.toNat → a.toNat < q + alignSize s → (⟨q, alignSize s⟩ : Hole).Mem a.toNat :=
    fun a h1 h3 => by simp only [Hole.Mem, Hole.stop]; omega
  have hA' : AllocAt V.env.alloc M' g' (⟨q, alignSize s⟩ :: lv) := allocAt_frame hD.mem hf2 fun a ha => by
    rcases ha with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact hD.keepA (hblk a h1 h3)
    · exact keepA_out hD.mem.1 (by omega)
    · exact keepA_out hD.mem.1 (by omega)
  have hx2 := hB.hsp
  have hFr : FrameW (HeapW V.env lv [] (fun _ _ a => (V.sp.toNat + o ≤ a.toNat ∧ a.toNat < V.sp.toNat + o + 24) ∨
      FW V w0 w1 a) r M) M M' := by
    refine FrameW.trans ((hf1.mono fun a ha => ?_).setMem ?_) hf2 fun a ha => ?_
    · rcases ha with h | rfl | rfl | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl (.inl ⟨by omega, by omega⟩))
      · exact .inr (.inl (.inl ⟨by omega, by omega⟩))
      · exact .inr (.inl (.inl ⟨by omega, by omega⟩))
    · exact .inr (.inr (.inl ⟨by rw [i1]; rfl, by rw [i1, i2]; decide⟩))
    · rcases ha with ⟨h1, h3⟩ | h | ⟨h1, h3⟩
      · exact (hD.stepW (sp := V.sp) (hblk a h1 h3)).heapW (fun b hb _ => hb) (by rw [hx2])
      · exact .inr (.inl (.inr h))
      · exact .inl ⟨h1, by rw [hx2]; exact h3⟩
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  refine ⟨(base_call hO hB (regs := r) (bufs := [⟨q, alignSize s⟩]) (o := lo) (n := hi - lo) hx2
    (fun a ha => by rcases ha with h | h; omega; unfold FW at h; omega) hlo (by omega) hA' (hD.postRel [])
    (by simp) (by simpa using hD.fresh) hFr hst hc h2).1, fun o' ho' hP => hFr _ fun h => ?_,
    fun c hc a ha => hFr _ fun h => ?_⟩
  · have e := sl_toNat hO ho'
    rcases h with h | h | h | ⟨-, h, -⟩
    · rw [hx2] at h; omega
    · rcases h with h | h
      · exact hP (.inl ⟨by omega, by omega⟩)
      · unfold FW at h; exact hP (.inr ⟨by omega, by omega⟩)
    · rw [hae] at h; simp only [AllocEnv.image] at h; omega
    · rw [hae] at h; simp only [AllocEnv.image] at h; omega
  · have hb := blk_heap hO hB.heap.1 hc
    have ha' := ha
    simp only [Hole.Mem, Hole.stop] at ha'
    rcases h with h | h | h | ⟨-, -, hp⟩
    · omega
    · rcases h with h | h
      · omega
      · unfold FW at h; omega
    · rw [hae] at h; simp only [AllocEnv.image] at h; omega
    · exact hp ⟨c, hc, by simp, ha⟩

namespace T8

/-- **What every state of T8 and T10 keeps from its cut**: the cell's `Flushes`, the side's slots, the lane tables,
the `values`, the later sides' tuples. -/
def EK (V : Ent) (s c : Nat) (bF bv : List Hole) (M : MachineState) : Prop :=
  c < keccakCellsRust ∧ FlushesAtH M (sl V.sp 0x4c0) (kfCell s c) bF ∧ SideSlots V.sp M s ∧ LaneTabs V.sp M ∧
    Vals V.sp M s c bv ∧ ∀ t, s < t → t < 2 → SideTup V.sp M t

/-- The loop registers on cell `c` of side `s`. -/
def RK (V : Ent) (s c : Nat) (r : Reg → Word) : Prop :=
  Alc r ∧ r .x18 = 1#64 ∧ r .x19 = BitVec.ofNat 64 c ∧ r .x24 = 2#64 ∧ r .x25 = 8#64 ∧
    r .x27 = sl V.sp 0x520 ∧ r .x26 = BitVec.ofNat 64 (kCount s c)

/-- `EK` kept by stores and calls that write only frame slots in `[0xc0, 0x120)` and `[0x538, 0x568)`. -/
theorem EK.keepG {s c : Nat} {bF bv lk : List Hole} {P : Nat → Prop} {Ms M : MachineState}
    (h : EK V s c bF bv Ms) (hK : KpG V lk P Ms M)
    (hP : ∀ o', P o' → (0xc0 ≤ o' ∧ o' < 0x120) ∨ (0x538 ≤ o' ∧ o' < 0x568))
    (hbs : ∀ b ∈ bF ++ bv, b ∈ lk) : EK V s c bF bv M := by
  obtain ⟨hc, hF, ⟨a1, a2, a3, a4, a5, a6, a7⟩, hLT, ⟨b0, b1, h0, h1, rfl⟩, hT⟩ := h
  have k : ∀ o', o' < 0x600 → (o' < 0xc0 ∨ (0x120 ≤ o' ∧ o' < 0x538) ∨ 0x568 ≤ o') →
      M.getMem (sl V.sp o') = Ms.getMem (sl V.sp o') := fun o' h1 h2 =>
    hK.1 o' h1 fun hp => by have := hP _ hp; omega
  refine ⟨hc, hK.flushes (by decide) (fun o' hp => by have := hP _ hp; omega) hF fun x hx => hbs x (by simp [hx]),
    ⟨(k _ (by decide) (by omega)).trans a1, (k _ (by decide) (by omega)).trans a2,
      (k _ (by decide) (by omega)).trans a3, (k _ (by decide) (by omega)).trans a4,
      (k _ (by decide) (by omega)).trans a5, (k _ (by decide) (by omega)).trans a6,
      optU_keep (k _ (by decide) (by omega)) (by rw [sl_add8]; exact k _ (by decide) (by omega)) a7⟩,
    laneTabs_keep (fun o' h1 h2 => k o' (by omega) (by omega)) hLT,
    ⟨b0, b1, hK.form (by decide) (fun o' hp => by have := hP _ hp; omega) h0 fun x hx => hbs x (by simp [hx]),
      hK.form (by decide) (fun o' hp => by have := hP _ hp; omega) h1 fun x hx => hbs x (by simp [hx]), rfl⟩,
    fun t h1 h2 => sideTup_keep (fun o' h3 h4 => k o' (by omega) (by omega)) (hT t h1 h2)⟩

/-- **After `constant(GEN)`** (label 984): its terms' buffer at `Q` (in `s6`) and header at `sp + 0x538`, the
address's header copied to `sp + 0x550`. -/
def S1 (V : Ent) (D c : Nat) (bF bv ba : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  ∃ Q : Word, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 40)
      (bF ++ bv ++ ba ++ [⟨Q.toNat, alignSize 40⟩]) r M g lv ∧
    EK V 0 c bF bv M ∧ RK V 0 c r ∧ r .x22 = Q ∧ Q.toNat + 40 ≤ 0x78000000 ∧
    FormAtH M (sl V.sp 0x538) (constantRust gen) [⟨Q.toNat, alignSize 40⟩] ∧ M.getMem (sl V.sp 0x538) = 1#64 ∧
    M.getMem (sl V.sp 0x540) = Q ∧ FormAtH M (sl V.sp 0x550) (keccakAddressRust c) ba

/-- **`S1` from labels 955 to 983's run**: the block allocated at `Q`, the constant's term stored in it, its
header, the address's header copied. -/
theorem finA (hO : Ok V L need) {D c : Nat} {bF bv ba : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bv ++ ba) r M g lv)
    (hE : EK V 0 c bF bv M) (hA0 : FormAtH M (sl V.sp 0xc0) (keccakAddressRust c) ba)
    {m1 : MachineState} {Q v : Word} {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 240#64 ∨ a = V.sp + 240#64 + 8 ∨
      a = V.sp + 240#64 + 16) M m1) (hst1 : V.env.Static m1) (hcd1 : m1.code = M.code)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 40 8 Q.toNat g' (m1.setMem 2684362760#64 v))
    {M' : MachineState} (hfo : FrameW (fun a => a.toNat = (2684362760#64 : Word).toNat ∨
      (Q.toNat ≤ a.toNat ∧ a.toNat < Q.toNat + 40) ∨ FW V 0x538 0x568 a) m1 M') (hv : M'.getMem 2684362760#64 = v)
    (hcd : M'.code = m1.code)
    (w0 : M'.getMem Q = 0#64) (w8 : M'.getMem (Q + 8#64) = 8#64) (w16 : M'.getMem (Q + 16#64) = 0#64)
    (w24 : M'.getMem (Q + 24#64) = 2#64) (w32 : M'.getMem (Q + 32#64) = 0#64)
    (s0 : M'.getMem (V.sp + 1336#64) = 1#64) (s8 : M'.getMem (V.sp + 1344#64) = Q)
    (s16 : M'.getMem (V.sp + 1352#64) = 1#64) (t0 : M'.getMem (V.sp + 1360#64) = m1.getMem (V.sp + 192#64))
    (t8 : M'.getMem (V.sp + 1368#64) = m1.getMem (V.sp + 200#64))
    (t16 : M'.getMem (V.sp + 1376#64) = m1.getMem (V.sp + 208#64))
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hR : RK V 0 c r') (h22 : r' .x22 = Q) :
    S1 V D c bF bv ba r' M' g' (⟨Q.toNat, alignSize 40⟩ :: lv) := by
  have hfr := hO.fr
  have hlo := hD.lo
  have hhi := hD.hi
  have a40 : alignSize 40 = 40 := by decide
  have hae := hO.fx.hae
  rw [hae] at hlo hhi; simp only [AllocEnv.image] at hlo hhi
  rw [a40] at hhi
  have hst : V.env.Static M' := V.env.static_frameW hst1 hfo fun a ha => by
    have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    rw [hae] at hwf; simp only [AllocEnv.image] at hwf
    rcases ha with ha | ha | ha
    · rw [show (2684362760#64 : Word).toNat = 2684362760 from rfl] at ha; omega
    · omega
    · unfold FW at ha; omega
  obtain ⟨hB', hK⟩ := allocG hO (o := 0xf0) (w0 := 0x538) (w1 := 0x568) (lo := 0xf0) (hi := 0x568) (by decide)
    (by decide) le_rfl (by decide) (by decide) le_rfl hB hf1 hD
    (frameW_used hfo hv fun a ha => ha.elim (fun h => .inl ⟨h.1, by rw [a40]; exact h.2⟩) fun h => .inr (.inl h))
    hst (hcd.trans hcd1) h2
  have hlv : ∀ b ∈ bF ++ bv ++ ba, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hP : ∀ o', (0xf0 ≤ o' ∧ o' < 0xf0 + 24) ∨ (0x538 ≤ o' ∧ o' < 0x568) →
      (0xc0 ≤ o' ∧ o' < 0x120) ∨ (0x538 ≤ o' ∧ o' < 0x568) := fun o' h => by omega
  have hTB : TermBufH M' Q (constantRust gen) [⟨Q.toNat, alignSize 40⟩] :=
    ⟨([], gen), ⟨Q.toNat, alignSize 40⟩, [], rfl, rfl, rfl, rfl,
      T14.termAtH_const w0 w8 w16 (by rw [limbs_gen]; exact w24) (by rw [limbs_gen]; exact w32)⟩
  have hk0 := site_keep hO (o := 0xf0) (o' := 0xc0) hf1 (by decide) (by decide) (by decide)
  have hk8 := site_keep hO (o := 0xf0) (o' := 0xc8) hf1 (by decide) (by decide) (by decide)
  have hk16 := site_keep hO (o := 0xf0) (o' := 0xd0) hf1 (by decide) (by decide) (by decide)
  refine ⟨Q, hB', hE.keepG hK hP fun b hb => hlv b (List.mem_append_left _ hb), hR, h22, by omega,
    T14.formAtH_of_termBuf hTB (by omega) s0 (by rw [sl_add8]; exact s8)
      (by rw [show sl V.sp 0x538 + 16#64 = sl V.sp 0x548 from addN _ _ _]; exact s16), s0, s8,
    formAtH_move hA0 (t0.trans hk0) ?_ ?_ fun y ⟨b, hb, hm⟩ => hK.2 b (hlv b (List.mem_append_right _ hb)) y hm⟩
  · rw [sl_add8, sl_add8]; exact t8.trans hk8
  · rw [show sl V.sp 0x550 + 16#64 = sl V.sp 0x560 from addN _ _ _,
      show sl V.sp 0xc0 + 16#64 = sl V.sp 0xd0 from addN _ _ _]; exact t16.trans hk16

set_option hygiene false in
/-- Two words apart, by their numbers (`omega` over the address facts in context). -/
macro "nev8" : tactic => `(tactic| (apply Tactic.ne_of_toNat; omega))

set_option hygiene false in
/-- A word read back from a run's stores: past the stores elsewhere (`nev8`), to the store at the address. -/
macro "rd8" : tactic =>
  `(tactic| (
    repeat rw [MachineState.getMem_setMem_ne (by nev8)]
    rw [MachineState.getMem_setMem_eq]))

set_option hygiene false in
/-- A run's frame, store by store: the `used` word, the new block at `Q`, or a frame window. -/
macro "frm8" : tactic =>
  `(tactic| (
    repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | exact .inr (.inl ⟨by omega, by omega⟩)
      | exact .inl (by omega)
      | exact .inr (.inr (fw_sl hO' (by decide) (by decide) (by decide)))))

/-- **`S1` from the run's memory**: the stores of labels 955 to 983 after the allocation, read back. -/
theorem runA (hO : Ok V L need) {D c : Nat} {bF bv ba : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bv ++ ba) r M g lv)
    (hE : EK V 0 c bF bv M) (hA0 : FormAtH M (sl V.sp 0xc0) (keccakAddressRust c) ba)
    {m1 : MachineState} {Q v : Word} {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 240#64 ∨ a = V.sp + 240#64 + 8 ∨
      a = V.sp + 240#64 + 16) M m1) (hst1 : V.env.Static m1) (hcd1 : m1.code = M.code)
    (hD : Auto.AllocNew V.env g lv (V.τ + D) 40 8 Q.toNat g' (m1.setMem 2684362760#64 v))
    (h18 : r .x18 = 1#64) (h24 : r .x24 = 2#64) (h25 : r .x25 = 8#64)
    {M' : MachineState} (hM : M' = (((((((((((m1.setMem 2684362760#64 v).setMem Q 0#64).setMem (Q + 8#64)
      (r .x25)).setMem (Q + 16#64) 0#64).setMem (Q + 24#64) (r .x24)).setMem (Q + 32#64) 0#64).setMem
      (V.sp + 1360#64) (m1.getMem (V.sp + 192#64))).setMem (V.sp + 1368#64) (m1.getMem (V.sp + 200#64))).setMem
      (V.sp + 1376#64) (m1.getMem (V.sp + 208#64))).setMem (V.sp + 1336#64) (r .x18)).setMem (V.sp + 1344#64)
      Q).setMem (V.sp + 1352#64) (r .x18))
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hR : RK V 0 c r') (h22 : r' .x22 = Q) :
    S1 V D c bF bv ba r' M' g' (⟨Q.toNat, alignSize 40⟩ :: lv) := by
  have hO' := hO
  have hfr := hO.fr
  have hlo := hD.lo
  have hhi := hD.hi
  have hae := hO.fx.hae
  rw [hae] at hlo hhi; simp only [AllocEnv.image] at hlo hhi
  have a40 : alignSize 40 = 40 := by decide
  rw [a40] at hhi
  have q8 : (Q + 8#64).toNat = Q.toNat + 8 := toNat_add_ofNat (by omega)
  have q16 : (Q + 16#64).toNat = Q.toNat + 16 := toNat_add_ofNat (by omega)
  have q24 : (Q + 24#64).toNat = Q.toNat + 24 := toNat_add_ofNat (by omega)
  have q32 : (Q + 32#64).toNat = Q.toNat + 32 := toNat_add_ofNat (by omega)
  have ea : (2684362760#64 : Word).toNat = 2684362760 := rfl
  have s0 : (V.sp + 1336#64).toNat = V.sp.toNat + 1336 := sl_toNat hO (by decide)
  have s1 : (V.sp + 1344#64).toNat = V.sp.toNat + 1344 := sl_toNat hO (by decide)
  have s2 : (V.sp + 1352#64).toNat = V.sp.toNat + 1352 := sl_toNat hO (by decide)
  have s3 : (V.sp + 1360#64).toNat = V.sp.toNat + 1360 := sl_toNat hO (by decide)
  have s4 : (V.sp + 1368#64).toNat = V.sp.toNat + 1368 := sl_toNat hO (by decide)
  have s5 : (V.sp + 1376#64).toNat = V.sp.toNat + 1376 := sl_toNat hO (by decide)
  have hss := V.env.stat_le_stack
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  subst hM
  refine finA hO hB hE hA0 hf1 hst1 hcd1 hD ?_ ?_ (by simp only [MachineState.code_setMem]) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ h2 hR h22
  · frm8
  · rd8
  · rd8
  · rd8; exact h25
  · rd8
  · rd8; exact h24
  · rd8
  · rd8; exact h18
  · rd8
  · rd8; exact h18
  · rd8
  · rd8
  · rd8

set_option rv_sym.heap true in
/-- **Labels 955 to 983**: `constant(GEN)`'s terms' 40 bytes allocated (halting on `Err`, the part's stop), its term
and header stored, the address's header copied to `sp + 0x550`, to `S1`. -/
theorem segA (hO : OkP V L need) {D c : Nat} (hS : Stops V (D + cT8 c)) {bF bv ba : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ bv ++ ba) r M g lv) (hE : EK V 0 c bF bv M)
    (hR : RK V 0 c r) (hA0 : FormAtH M (sl V.sp 0xc0) (keccakAddressRust c) ba)
    (k : ∀ r M g lv, S1 V D c bF bv ba r M g lv → At V 1968 r M) : At V 1910 r M := by
  obtain ⟨hAlc, h18, h19, h24, h25, h27, h26⟩ := hR
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hae := hO'.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO'.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO'.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 240#64).toNat = V.sp.toNat + 0xf0 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 248#64).toNat = (V.sp + 240#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 256#64).toNat = (V.sp + 240#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1968] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try
    (intro fr st r' m' h10 hacc
     have hn := AffErr.of_eq hret1_16 e8 (by assumption)
     refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
       hacc
     unfold Room at hr ⊢
     unfold cT8 at hr
     rw [show (40#64 : Word).toNat = 40 from rfl]
     omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 240#64) rfl
    have hD := hN.done (V.sp + 256#64) e16
    subst hq
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a40 : alignSize 40 = 40 := by decide
    have hq8 : ∀ k, k < 40 → (m1.getMem (V.sp + 240#64) + BitVec.ofNat 64 k).toNat =
        (m1.getMem (V.sp + 240#64)).toNat + k := fun k hk => toNat_add_ofNat (by omega)
    have q8 := hq8 8 (by decide)
    have q16 := hq8 16 (by decide)
    have q24 := hq8 24 (by decide)
    have q32 := hq8 32 (by decide)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO'.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  refine k _ _ g' (⟨(m1.getMem (V.sp + 240#64)).toNat, alignSize 40⟩ :: lv) ?_
  exact runA hO' hB hE hA0 hret1_14 hret1_15 hret1_17 hD h18 h24 h25 rfl (Tactic.rf_get_x2 ..)
    ⟨⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18,
      (Tactic.rf_get_x19 ..).trans h19, (Tactic.rf_get_x24 ..).trans h24, (Tactic.rf_get_x25 ..).trans h25,
      (Tactic.rf_get_x27 ..).trans h27, (Tactic.rf_get_x26 ..).trans h26⟩ (Tactic.rf_get_x22 ..)

/-- **After `col(count, 1)`'s monomial and `E::pow(GEN, 1)`** (label 1006): the monomial `[count]` in the block at
`q1` (in `s4`), the power in `s7`, `s8`. -/
def S2 (V : Ent) (D c : Nat) (bF bv ba : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  ∃ Q q1 : Word, Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 40 + alignSize 8)
      (bF ++ bv ++ ba ++ [⟨Q.toNat, alignSize 40⟩] ++ [⟨q1.toNat, alignSize 8⟩]) r M g lv ∧
    EK V 0 c bF bv M ∧ Alc r ∧ r .x18 = 1#64 ∧ r .x19 = BitVec.ofNat 64 c ∧ r .x25 = 8#64 ∧
    r .x27 = sl V.sp 0x520 ∧ r .x26 = BitVec.ofNat 64 (kCount 0 c) ∧ r .x22 = Q ∧ Q.toNat + 40 ≤ 0x78000000 ∧
    r .x20 = q1 ∧ r .x23 = (ePow (2#64, 0#64) 1#64).1 ∧ r .x24 = (ePow (2#64, 0#64) 1#64).2 ∧
    M.getMem q1 = BitVec.ofNat 64 (kCount 0 c) ∧
    FormAtH M (sl V.sp 0x538) (constantRust gen) [⟨Q.toNat, alignSize 40⟩] ∧ M.getMem (sl V.sp 0x538) = 1#64 ∧
    M.getMem (sl V.sp 0x540) = Q ∧ FormAtH M (sl V.sp 0x550) (keccakAddressRust c) ba

set_option rv_sym.heap true in
/-- **Labels 984 to 1005**: `col`'s monomial's 8 bytes allocated (halting on `Err`, the part's stop), the count
stored in it, `E::pow(GEN, 1)`, to `S2`. -/
theorem segB (hO : OkP V L need) {D c : Nat} (hS : Stops V (D + cT8 c)) {bF bv ba : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S1 V D c bF bv ba r M g lv)
    (k : ∀ r M g lv, S2 V D c bF bv ba r M g lv → At V 2012 r M) : At V 1968 r M := by
  obtain ⟨Q, hB, hE, ⟨hAlc, h18, h19, h24, h25, h27, h26⟩, h22, hQ, hK0, k0, k8, hA⟩ := hC
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hae := hO'.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO'.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  obtain ⟨nP, hP, hnP⟩ := hO'.callees.pow
  have hH := hO'.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 240#64).toNat = V.sp.toNat + 0xf0 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 248#64).toNat = (V.sp + 240#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 256#64).toNat = (V.sp + 240#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2012] with [hL, hnP] using [ha, hP, hH]
  · exact hB.static
  all_goals try
    (intro fr st r' m' h10 hacc
     have hn := AffErr.of_eq hret1_16 e8 (by assumption)
     refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
       hacc
     unfold Room at hr ⊢
     unfold cT8 colP at hr
     rw [show (8#64 : Word).toNat = 8 from rfl]
     omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 240#64) rfl
    have hD := hN.done (V.sp + 256#64) e16
    subst hq
    simp only [show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a8 : alignSize 8 = 16 := by decide
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO'.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  have hf2 : FrameW (fun a => ((m1.getMem (V.sp + 240#64)).toNat ≤ a.toNat ∧
      a.toNat < (m1.getMem (V.sp + 240#64)).toNat + alignSize 8) ∨ FW V 0xf0 0xf0 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat))
      (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 + m1.getMem (V.sp + 256#64))) m2 :=
    FrameW.trans ((FrameW.refl _ _).setMem (.inl ⟨by omega, by omega⟩)) hret2_14 fun a ha => by
      rcases ha with h | h; exact .inr (.inr h); exact h.elim
  obtain ⟨hB', hK⟩ := allocG hO' (o := 0xf0) (w0 := 0xf0) (w1 := 0xf0) (lo := 0xf0) (hi := 0x108) (by decide)
    (by decide) le_rfl (by decide) le_rfl (by decide) hB hret1_14 hD hf2 hret2_15
    (hret2_18.trans (by simp only [MachineState.code_setMem, hret1_17])) (Tactic.rf_get_x2 ..)
  have hlv : ∀ b ∈ bF ++ bv ++ ba ++ [⟨Q.toNat, alignSize 40⟩], b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hP' : ∀ o', (0xf0 ≤ o' ∧ o' < 0xf0 + 24) ∨ (0xf0 ≤ o' ∧ o' < 0xf0) →
      (0xc0 ≤ o' ∧ o' < 0x120) ∨ (0x538 ≤ o' ∧ o' < 0x568) := fun o' h => by omega
  have hst : ¬ StackW V.env V.sp (fun _ => False) (m1.getMem (V.sp + 240#64)) := by
    rintro (⟨h1, -⟩ | h); omega; exact h
  refine k _ _ g' (⟨(m1.getMem (V.sp + 240#64)).toNat, alignSize 8⟩ :: lv) ⟨Q, m1.getMem (V.sp + 240#64), hB',
    hE.keepG hK hP' fun b hb => hlv b (List.mem_append_left _ (List.mem_append_left _ hb)),
    ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩, (Tactic.rf_get_x18 ..).trans h18, (Tactic.rf_get_x19 ..).trans h19,
    (Tactic.rf_get_x25 ..).trans h25, (Tactic.rf_get_x27 ..).trans h27, (Tactic.rf_get_x26 ..).trans h26,
    (Tactic.rf_get_x22 ..).trans h22, hQ, Tactic.rf_get_x20 .., Tactic.rf_get_x23 .., Tactic.rf_get_x24 .., ?_,
    hK.form (by decide) (fun o' h => by omega) hK0 (fun b hb => hlv b (List.mem_append_right _ hb)),
    (hK.1 _ (by decide) (by omega)).trans k0, (hK.1 _ (by decide) (by omega)).trans k8,
    hK.form (by decide) (fun o' h => by omega) hA fun b hb =>
      hlv b (List.mem_append_left _ (List.mem_append_right _ hb))⟩
  rw [hret2_14 _ hst, MachineState.getMem_setMem_eq, h26]

/-- The count of side 0 fits a word. -/
theorem kCount0_lt {c : Nat} (hc : c < keccakCellsRust) : kCount 0 c < 2 ^ 64 := by
  have : keccakCntRust = 65 := by decide
  unfold kCount; simp only [keccakCellsRust, this] at hc ⊢; omega

/-- **`counted`'s call** (label 1035) from its arguments in place: `constant(GEN)` at `sp + 0x538`, the address at
`sp + 0x550`, `col(count, 1)` at `sp + 0xf0`, to `CC0`. -/
theorem callC (hO : OkP V L need) {D c : Nat} (hS : Stops V (D + cT8 c))
    (k : From V (V.on CC0 (D + cT8 c) c) 2072) {bF bv ba : List Hole} {Q q1 Q2 : Word} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 40 + alignSize 8 + alignSize 40)
      (bF ++ bv ++ ba ++ [⟨Q.toNat, alignSize 40⟩] ++ [⟨q1.toNat, alignSize 8⟩] ++
        [⟨Q2.toNat, alignSize 40⟩]) r M g lv)
    (hE : EK V 0 c bF bv M) (hK0 : FormAtH M (sl V.sp 0x538) (constantRust gen) [⟨Q.toNat, alignSize 40⟩])
    (k0 : M.getMem (sl V.sp 0x538) = 1#64) (k8 : M.getMem (sl V.sp 0x540) = Q)
    (hA : FormAtH M (sl V.sp 0x550) (keccakAddressRust c) ba)
    (hCt : FormAtH M (sl V.sp 0xf0) (colRust (kCount 0 c) 1)
      [⟨Q2.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 8⟩])
    (hAlc : Alc r) (h18 : r .x18 = 1#64) (h19 : r .x19 = BitVec.ofNat 64 c) (h22 : r .x22 = Q)
    (h25 : r .x25 = 8#64) (h27 : r .x27 = sl V.sp 0x520)
    (h10 : r .x10 = sl V.sp 0x4c0) (h11 : r .x11 = sl V.sp 0x538) (h12 : r .x12 = sl V.sp 0xf0)
    (h13 : r .x13 = BitVec.ofNat 64 (kCount 0 c)) (h14 : r .x14 = sl V.sp 0x508) (h15 : r .x15 = 2#64)
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[2071]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r tgt = some L.counted.idx) : At V 2071 r M := by
  have hO' := hO.toOk
  have hfr := hO'.fr
  have eD : D + alignSize 40 + alignSize 8 + alignSize 40 + countedP (kfCell 0 c).push.length
      (kfCell 0 c).pull.length [constantRust gen, kAddr 0 c] (kCounter 0 c) (kCount 0 c) (kLimbs 0 c) =
      D + cT8 c := by
    unfold cT8 colP; simp only [show GenF.Layouts.VecUsizeE.byteSize = 40 from rfl]; omega
  obtain ⟨hcc, hF, hSS, hLT, ⟨b0, b1, hv0, hv1, rfl⟩, hT⟩ := hE
  have e1 := sl_toNat hO' (o := 0x538) (by decide)
  have e2 := sl_toNat hO' (o := 0x508) (by decide)
  refine counted_call hO (f := kfCell 0 c) (pre := [constantRust gen, kAddr 0 c]) (counter := kCounter 0 c)
    (suffix := kLimbs 0 c) (cnt := kCount 0 c) (Bo := (b0 ++ b1) ++ ([⟨Q.toNat, alignSize 40⟩] ++ ba))
    (bF := bF) (cbs := [⟨Q2.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 8⟩]) eD.le hS hB ?_ hi hc (o := 0x4c0)
    (op := 0x538) (oc := 0xf0) (os := 0x508)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [T14.kLimbs_length]; decide) (by decide) h10 h11 h12
    (by rw [h13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (kCount0_lt hcc)]) h14 (by rw [h15, T14.kLimbs_length]) hF rfl
    (T14.slice2 (by rw [e1]; omega) hK0
      (by rw [show sl V.sp 0x538 + 24#64 = sl V.sp 0x550 from addN _ _ _]; exact hA))
    (fun b hb => List.mem_append_right _ hb) hCt
    (T14.slice2 (by rw [e2]; omega) hv0
      (by rw [show sl V.sp 0x508 + 24#64 = sl V.sp 0x520 from addN _ _ _]; exact hv1))
    (fun b hb => List.mem_append_left _ hb) fun r' M' g' lv' bs hB' hF' habi hK => ?_
  · refine List.perm_iff_count.2 fun a => ?_
    simp only [List.count_append, List.count_cons, List.count_nil]; omega
  rw [eD] at hB'
  obtain ⟨-, a8', a9', a18, a19, -, -, a22, -, -, a25, -, a27⟩ := habi
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hSS
  have kk : ∀ o', o' < 0x600 → (o' < 0x4c0 ∨ 0x4f0 ≤ o') → M'.getMem (sl V.sp o') = M.getMem (sl V.sp o') :=
    fun o' h1 h2 => hK.1 o' h1 (by omega)
  refine k r' M' g' lv' ⟨b0 ++ b1, [⟨Q.toNat, alignSize 40⟩], ba, ⟨by decide, hcc, bs, base_perm hB' ?_,
    ⟨a9'.trans hAlc.1, a8'.trans hAlc.2⟩, a18.trans h18, a19.trans h19,
    by rw [kfCell_succ 0 c (by decide)]; exact hF',
    ⟨(kk _ (by decide) (by omega)).trans s1, (kk _ (by decide) (by omega)).trans s2,
      (kk _ (by decide) (by omega)).trans s3, (kk _ (by decide) (by omega)).trans s4,
      (kk _ (by decide) (by omega)).trans s5, (kk _ (by decide) (by omega)).trans s6,
      optU_keep (kk _ (by decide) (by omega)) (by rw [sl_add8]; exact kk _ (by decide) (by omega)) s7⟩,
    laneTabs_keep (fun o' h1 h2 => kk o' (by omega) (by omega)) hLT,
    fun t h1 h2 => sideTup_keep (fun o' h3 h4 => kk o' (by omega) (by omega)) (hT t h1 h2)⟩,
    a25.trans h25, a27.trans h27,
    ⟨b0, b1, hK.form (by decide) (by decide) hv0 fun b hb => List.mem_append_left _ (List.mem_append_left _ hb),
      hK.form (by decide) (by decide) hv1 fun b hb => List.mem_append_left _ (List.mem_append_right _ hb), rfl⟩,
    hK.form (by decide) (by decide) hK0 (fun b hb => List.mem_append_right _ (List.mem_append_left _ hb)),
    (kk _ (by decide) (by omega)).trans k0,
    a22.trans (h22.trans (k8.symm.trans (kk _ (by decide) (by omega)).symm)),
    hK.form (by decide) (by decide) hA (fun b hb => List.mem_append_right _ (List.mem_append_right _ hb))⟩
  refine List.perm_iff_count.2 fun a => ?_
  simp only [List.count_append, List.count_cons, List.count_nil]; omega

/-- **`counted`'s arguments from labels 1006 to 1034's run**: the terms' block allocated at `Q2`, `col`'s term
stored in it, its header at `sp + 0xf0`. -/
theorem runC (hO : OkP V L need) {D c : Nat} (hS : Stops V (D + cT8 c))
    (k : From V (V.on CC0 (D + cT8 c) c) 2072) {bF bv ba : List Hole} {Q q1 : Word} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 40 + alignSize 8)
      (bF ++ bv ++ ba ++ [⟨Q.toNat, alignSize 40⟩] ++ [⟨q1.toNat, alignSize 8⟩]) r M g lv)
    (hE : EK V 0 c bF bv M) (hm : M.getMem q1 = BitVec.ofNat 64 (kCount 0 c))
    (hK0 : FormAtH M (sl V.sp 0x538) (constantRust gen) [⟨Q.toNat, alignSize 40⟩])
    (k0 : M.getMem (sl V.sp 0x538) = 1#64) (k8 : M.getMem (sl V.sp 0x540) = Q)
    (hA : FormAtH M (sl V.sp 0x550) (keccakAddressRust c) ba)
    {m1 : MachineState} {Q2 v : Word} {g' : LHeap}
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = V.sp + 240#64 ∨ a = V.sp + 240#64 + 8 ∨
      a = V.sp + 240#64 + 16) M m1) (hst1 : V.env.Static m1) (hcd1 : m1.code = M.code)
    (hD : Auto.AllocNew V.env g lv (V.τ + (D + alignSize 40 + alignSize 8)) 40 8 Q2.toNat g'
      (m1.setMem 2684362760#64 v))
    {M' : MachineState} (hM : M' = (((((((((m1.setMem (Q2 + 32#64) (r .x24)).setMem 2684362760#64 v).setMem Q2
      (r .x18)).setMem (Q2 + 8#64) (r .x20)).setMem (Q2 + 16#64) (r .x18)).setMem (Q2 + 24#64) (r .x23)).setMem
      (V.sp + 240#64) (r .x18)).setMem (V.sp + 248#64) Q2).setMem (V.sp + 256#64) (r .x18)))
    (h18 : r .x18 = 1#64) (h20 : r .x20 = q1) (h23 : r .x23 = (ePow (2#64, 0#64) 1#64).1)
    (h24 : r .x24 = (ePow (2#64, 0#64) 1#64).2)
    {r' : Reg → Word} (h2 : r' .x2 = V.sp) (hAlc : Alc r') (h18' : r' .x18 = 1#64)
    (h19 : r' .x19 = BitVec.ofNat 64 c) (h22 : r' .x22 = Q) (h25 : r' .x25 = 8#64) (h27 : r' .x27 = sl V.sp 0x520)
    (h10 : r' .x10 = sl V.sp 0x4c0) (h11 : r' .x11 = sl V.sp 0x538) (h12 : r' .x12 = sl V.sp 0xf0)
    (h13 : r' .x13 = BitVec.ofNat 64 (kCount 0 c)) (h14 : r' .x14 = sl V.sp 0x508) (h15 : r' .x15 = 2#64)
    {rv : Word} {tgt : Target Reg} (hi : (tmpl L).body[2071]? = some (.Lcall rv tgt))
    (hc : rvIsa.callee V.p r' tgt = some L.counted.idx) : At V 2071 r' M' := by
  have hO' := hO.toOk
  have hfr := hO'.fr
  have hlo := hD.lo
  have hhi := hD.hi
  have hae := hO'.fx.hae
  rw [hae] at hlo hhi; simp only [AllocEnv.image] at hlo hhi
  have a40 : alignSize 40 = 40 := by decide
  have a8 : alignSize 8 = 16 := by decide
  rw [a40] at hhi
  have q8 : (Q2 + 8#64).toNat = Q2.toNat + 8 := toNat_add_ofNat (by omega)
  have q16 : (Q2 + 16#64).toNat = Q2.toNat + 16 := toNat_add_ofNat (by omega)
  have q24 : (Q2 + 24#64).toNat = Q2.toNat + 24 := toNat_add_ofNat (by omega)
  have q32 : (Q2 + 32#64).toNat = Q2.toNat + 32 := toNat_add_ofNat (by omega)
  have ea : (2684362760#64 : Word).toNat = 2684362760 := rfl
  have s0 : (V.sp + 240#64).toNat = V.sp.toNat + 240 := sl_toNat hO' (by decide)
  have s1 : (V.sp + 248#64).toNat = V.sp.toNat + 248 := sl_toNat hO' (by decide)
  have s2 : (V.sp + 256#64).toNat = V.sp.toNat + 256 := sl_toNat hO' (by decide)
  have hss := V.env.stat_le_stack
  rw [hae] at hss; simp only [AllocEnv.image] at hss
  have hfo : FrameW (fun a => a.toNat = (2684362760#64 : Word).toNat ∨
      (Q2.toNat ≤ a.toNat ∧ a.toNat < Q2.toNat + 40) ∨ FW V 0xf0 0x108 a) m1 M' := by rw [hM]; frm8
  have hst : V.env.Static M' := V.env.static_frameW hst1 hfo fun a ha => by
    have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after (hB.code)).callee (by omega)
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    rw [hae] at hwf; simp only [AllocEnv.image] at hwf
    rcases ha with ha | ha | ha
    · rw [ea] at ha; omega
    · omega
    · unfold FW at ha; omega
  obtain ⟨hB', hK⟩ := allocG hO' (o := 0xf0) (w0 := 0xf0) (w1 := 0x108) (lo := 0xf0) (hi := 0x108) (by decide)
    (by decide) le_rfl le_rfl le_rfl le_rfl hB hf1 hD
    (frameW_used hfo (by rw [hM]; rd8) fun a ha =>
      ha.elim (fun h => .inl ⟨h.1, by rw [a40]; exact h.2⟩) fun h => .inr (.inl h))
    hst (by rw [hM]; simp only [MachineState.code_setMem]; exact hcd1) h2
  have hlv : ∀ b ∈ bF ++ bv ++ ba ++ [⟨Q.toNat, alignSize 40⟩] ++ [⟨q1.toNat, alignSize 8⟩], b ∈ lv :=
    fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbq1 : (⟨q1.toNat, alignSize 8⟩ : Hole) ∈ lv := hlv _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hq1 := blk_heap hO' hB.heap.1 hbq1
  simp only [a8] at hq1
  have hP : ∀ o', (0xf0 ≤ o' ∧ o' < 0xf0 + 24) ∨ (0xf0 ≤ o' ∧ o' < 0x108) →
      (0xc0 ≤ o' ∧ o' < 0x120) ∨ (0x538 ≤ o' ∧ o' < 0x568) := fun o' h => by omega
  have hm' := (hK.2 _ hbq1 q1 (by simp only [Hole.Mem, Hole.stop, a8]; omega)).trans hm
  have hCt : FormAtH M' (sl V.sp 0xf0) (colRust (kCount 0 c) 1)
      [⟨Q2.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 8⟩] := by
    rw [a40]
    refine formAtH_single (ms := [kCount 0 c]) (c := gpowRust (BitVec.ofNat 64 1)) rfl rfl rfl (by simp)
      (by simp; omega) (by omega) (by show M'.getMem (V.sp + 240#64) = _; rw [hM]; rd8; exact h18)
      (by rw [sl_add8]; show M'.getMem (V.sp + 248#64) = _; rw [hM]; rd8)
      (by rw [addN]; show M'.getMem (V.sp + 256#64) = _; rw [hM]; rd8; exact h18)
      (by rw [hM]; rd8; exact h18) (by rw [hM]; rd8; exact h20) (by rw [hM]; rd8; exact h18)
      (by rw [limbs_gpowRust, hM]; rd8; exact h23) (by rw [limbs_gpowRust, hM]; rd8; exact h24) fun j hj => ?_
    obtain rfl : j = 0 := by simpa using hj
    refine ⟨kCount0_lt hE.1, ?_⟩
    simp only [Nat.mul_zero, List.getElem_cons_zero]
    rw [show q1 + BitVec.ofNat 64 0 = q1 from BitVec.add_zero q1]
    exact hm'
  exact callC hO hS k hB' (hE.keepG hK hP fun b hb =>
      hlv b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))))
    (hK.form (by decide) (fun o' h => by omega) hK0 fun b hb =>
      hlv b (List.mem_append_left _ (List.mem_append_right _ hb)))
    ((hK.1 _ (by decide) (by omega)).trans k0) ((hK.1 _ (by decide) (by omega)).trans k8)
    (hK.form (by decide) (fun o' h => by omega) hA fun b hb =>
      hlv b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))))
    hCt hAlc h18' h19 h22 h25 h27 h10 h11 h12 h13 h14 h15 hi hc

set_option rv_sym.heap true in
/-- **Labels 1006 to 1035**: `col`'s terms' 40 bytes allocated (halting on `Err`, the part's stop), its term and
header stored at `sp + 0xf0`, `counted`'s arguments; then the call, to `CC0`. -/
theorem segC (hO : OkP V L need) {D c : Nat} (hS : Stops V (D + cT8 c)) {bF bv ba : List Hole}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hC : S2 V D c bF bv ba r M g lv)
    (k : From V (V.on CC0 (D + cT8 c) c) 2072) : At V 2012 r M := by
  obtain ⟨Q, q1, hB, hE, hAlc, h18, h19, h25, h27, h26, h22, hQ, h20, h23, h24, hm, hK0, k0, k8, hA⟩ := hC
  have hO' := hO.toOk
  have hp := hO'.fx.hp
  have hL := hO'.fx.hL
  have hfr := hO'.fr
  have h2 := hB.hsp
  have hae := hO'.fx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO'.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO'.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO'.pre.2.after hB.code).callee (by omega)
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 240#64).toNat = V.sp.toNat + 0xf0 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 248#64).toNat = (V.sp + 240#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 256#64).toNat = (V.sp + 240#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2071] with [hL] using [ha, hH]
  · exact hB.static
  all_goals try
    (intro fr st r' m' h10 hacc
     have hn := AffErr.of_eq hret1_16 e8 (by assumption)
     refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩
       hacc
     unfold Room at hr ⊢
     unfold cT8 colP at hr
     rw [show (40#64 : Word).toNat = 40 from rfl]
     simp only [show GenF.Layouts.VecUsizeE.byteSize = 40 from rfl] at hr
     omega)
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 240#64) rfl
    have hD := hN.done (V.sp + 256#64) e16
    subst hq
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    have hlo := hD.lo
    have hhi := hD.hi
    have hal8 := hD.al8
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have a40 : alignSize 40 = 40 := by decide
    have hq8 : ∀ k, k < 40 → (m1.getMem (V.sp + 240#64) + BitVec.ofNat 64 k).toNat =
        (m1.getMem (V.sp + 240#64)).toNat + k := fun k hk => toNat_add_ofNat (by omega)
    have q8 := hq8 8 (by decide)
    have q16 := hq8 16 (by decide)
    have q24 := hq8 24 (by decide)
    have q32 := hq8 32 (by decide)
  all_goals try first
    | exact inWindow_iff.2 (.inl ⟨by omega, by omega⟩)
    | omega
    | exact (hO'.pre.2.after (by simp only [MachineState.code_setMem, hret1_17, hB.code])).noCodeAt
        (inWindow_iff.2 (.inl ⟨by omega, by omega⟩)) (by decide)
  exact runC hO hS k hB hE hm hK0 k0 k8 hA hret1_14 hret1_15 hret1_17 hD rfl h18 h20 h23 h24 (Tactic.rf_get_x2 ..)
    ⟨Tactic.rf_get_x9 .., Tactic.rf_get_x8 ..⟩ ((Tactic.rf_get_x18 ..).trans h18) ((Tactic.rf_get_x19 ..).trans h19)
    ((Tactic.rf_get_x22 ..).trans h22) ((Tactic.rf_get_x25 ..).trans h25) ((Tactic.rf_get_x27 ..).trans h27)
    (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..) (Tactic.rf_get_x12 ..) ((Tactic.rf_get_x13 ..).trans h26)
    (Tactic.rf_get_x14 ..) (Tactic.rf_get_x15 ..) (by body_at) (callee_site hL.counted hL.s59 (Tactic.rf_get_x1 ..))

end T8

/-- **T8**: from `CA0` at label 955 to `CC0` at label 1036. -/
theorem gT8 : GT8 cT8 := by
  intro V L need hO D c hS k r M g lv hC
  obtain ⟨bv, ba, ⟨-, hcc, bF, hB, -, -, h19, hF, hSS, hLT, hT⟩, ⟨hAlc, h18, h24, h25, h27⟩, h26, hV,
    hA0⟩ := hC
  rw [← List.append_assoc] at hB
  exact T8.segA hO hS hB ⟨hcc, hF, hSS, hLT, hV, hT⟩ ⟨hAlc, h18, h19, h24, h25, h27, h26⟩ hA0
    fun r M g lv h => T8.segB hO hS h fun r M g lv h => T8.segC hO hS h k

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT8
