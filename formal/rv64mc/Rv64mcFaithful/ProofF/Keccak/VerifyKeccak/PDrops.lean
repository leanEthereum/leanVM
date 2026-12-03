/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PDrops

  **L3 of `verify_keccak`**: the shared drops of its `Err` paths (labels 948 to 1033), the current claim's three
  buffers, the first claim's, `lanes` and the segment's samples freed in turn (each inlined `__rust_dealloc`:
  `deallocate`, then `used -=`), then the epilogue (labels 93 to 108) and the return with `Err` and the entry's live
  set.

  ## Main results

  * `ret_of`: the epilogue returns
  * `drops_proof`: `DropsGoal`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Parts
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat} {X : Ctx}

/-! ## The frame's numbers -/

theorem top_ge (F : Fx env p i L n X.top X.m) : 0xa50 ≤ X.top.toNat := by
  have := F.room 80 (by simp [Needs.all]); omega

theorem sp_toNat (h : 0xa50 ≤ X.top.toNat) : X.sp.toNat = X.top.toNat - 0xa50 :=
  Rv64mc.ProofF.Heap.toNat_neg rfl h

theorem fr_toNat {o : Nat} (h : 0xa50 ≤ X.top.toNat) (ho : o < 0xa50) :
    (X.sp + BitVec.ofNat 64 o).toNat = X.top.toNat - 0xa50 + o := by
  have := X.top.isLt
  rw [BitVec.toNat_add, sp_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem at_toNat {o : Nat} (h : 0xa50 ≤ X.top.toNat) (ho : o < 0xa50) :
    (X.at_ o).toNat = X.top.toNat - 0xa50 + o := fr_toNat h ho

theorem sp_add_frame : X.sp + 2640#64 = X.top := by
  rw [Ctx.sp, BitVec.add_assoc, show (0xfffffffffffff5b0#64 + 2640#64 : Word) = 0#64 from rfl, BitVec.add_zero]

/-- A frame access's side goals: its window, its alignment, no code at a store. -/
macro "fr_side" htop:term:max hwin:term:max hcode:term:max : tactic => `(tactic| first
  | (rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega)
  | (rw [fr_toNat $htop (by norm_num)]; omega)
  | exact (WindowsH.after $hwin (by
        first | (simp only [MachineState.code_setMem]; exact $hcode) | exact $hcode)).noCodeAt
      (by rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega) (by decide))

/-! ## The epilogue -/

/-- The thirteen saved registers' slots, by offset. -/
theorem saved_words {M : MachineState} (h : Saved X M) :
    M.getMem (X.sp + 2632#64) = X.regs .x1 ∧ M.getMem (X.sp + 2624#64) = X.regs .x8 ∧
      M.getMem (X.sp + 2616#64) = X.regs .x9 ∧ M.getMem (X.sp + 2608#64) = X.regs .x18 ∧
      M.getMem (X.sp + 2600#64) = X.regs .x19 ∧ M.getMem (X.sp + 2592#64) = X.regs .x20 ∧
      M.getMem (X.sp + 2584#64) = X.regs .x21 ∧ M.getMem (X.sp + 2576#64) = X.regs .x22 ∧
      M.getMem (X.sp + 2568#64) = X.regs .x23 ∧ M.getMem (X.sp + 2560#64) = X.regs .x24 ∧
      M.getMem (X.sp + 2552#64) = X.regs .x25 ∧ M.getMem (X.sp + 2544#64) = X.regs .x26 ∧
      M.getMem (X.sp + 2536#64) = X.regs .x27 :=
  ⟨h 0 (by simp [savedRegs]), h 1 (by simp [savedRegs]), h 2 (by simp [savedRegs]), h 3 (by simp [savedRegs]),
    h 4 (by simp [savedRegs]), h 5 (by simp [savedRegs]), h 6 (by simp [savedRegs]), h 7 (by simp [savedRegs]),
    h 8 (by simp [savedRegs]), h 9 (by simp [savedRegs]), h 10 (by simp [savedRegs]), h 11 (by simp [savedRegs]),
    h 12 (by simp [savedRegs])⟩

set_option rv_sym.heap true in
/-- **The epilogue returns** with `VkPost` under `HeapPost`, from the frame and the post at label 93. -/
theorem ret_of {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hk : Rets X p Q ret rest)
    (hFr : Fr X r M)
    (hpost : HeapPost X.env.alloc X.live [] X.τ (vkPR X.regs X.m)
      (VkPost X.env X.t X.bs X.inst X.output X.live [] X.τ X.regs X.m r M) M) :
    AtO p i Q ret X.top rest 186 r M := by
  obtain ⟨-, h2, hsv, hFW, hSt, hcode⟩ := hFr
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := saved_words hsv
  have hp := F.hp
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0xa50 ≤ X.top.toNat := top_ge F
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.room 80 (by simp [Needs.all])
  rw [← he] at hroom
  have hal : X.top.toNat % 16 = 0 := F.al
  have hx1 : X.regs .x1 = ret := hE.1.1.1
  unfold Rets at hk
  unfold AtO
  rv_introT h2
  rv_symTH hp
  iterate 26 fr_side htop hwin hcode
  · rv_mem; exact sp_add_frame
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_mem
    · exact sp_add_frame
    exacts [f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13]
  · exact fun a h => h
  · exact hpost


/-! ## A free on the `Err` paths -/

namespace Drops

/-- **The numbers a drop reads**: the image's allocator, the frame below `top` and the room under it, the windows,
the result's slot above the frame. -/
structure Geo (X : Ctx) : Prop where
  hae : X.env.alloc = AllocEnv.image
  room : X.env.stackLimit.toNat + 0xa50 + 80 ≤ X.top.toNat
  al : X.top.toNat % 16 = 0
  win : WindowsH X.env X.top X.m
  res : X.top.toNat ≤ X.res.toNat ∧ X.res.toNat + 88 ≤ 0xc0000000

theorem Geo.of (he : X.env = env) (F : Fx env p i L n X.top X.m) (hEnt : Ent X) : Geo X := by
  obtain ⟨h2, -, ⟨-, hle, hhi⟩, -⟩ := hEnt
  rw [h2] at hle
  exact ⟨he ▸ F.hae, he ▸ F.room 80 (by simp [Needs.all]), F.al, he ▸ F.win, hle, hhi⟩

theorem Geo.top (G : Geo X) : 0xa50 ≤ X.top.toNat := by have := G.room; omega

theorem Geo.stk (G : Geo X) : 0xa0002038 ≤ X.env.stackLimit.toNat := by
  have h := X.env.stat_le_stack
  rw [G.hae] at h; simp only [AllocEnv.image] at h; omega

/-- **A step's write set on the image**: the stack below `sp`, the allocator's static, or the heap outside `lv`. -/
theorem Geo.stepW (G : Geo X) {lv : List Hole} {a : Word} (h : StepW X.env lv X.sp a) :
    (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.sp.toNat) ∨
      (0xa0002008 ≤ a.toNat ∧ a.toNat < 0xa0002038) ∨
      (0x20000000 ≤ a.toNat ∧ a.toNat < 0x78000000 ∧ ∀ c ∈ lv, ¬ c.Mem a.toNat) := by
  have hae := G.hae
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · exact .inl h
  · exact h.elim
  · rw [hae] at h; simp only [AllocEnv.image] at h; exact .inr (.inl h)
  · rw [hae] at h1 h2; simp only [AllocEnv.image] at h1 h2
    exact .inr (.inr ⟨h1, h2, fun c hc hm => hp ⟨c, hc, by simp, hm⟩⟩)

/-- A frame slot is outside a step's write set. -/
theorem Geo.notW_at (G : Geo X) {lv : List Hole} {o : Nat} (ho : o < 0xa50) :
    ¬ StepW X.env lv X.sp (X.at_ o) := fun h => by
  have t := at_toNat G.top ho
  have := G.stk
  have := G.room
  have := sp_toNat G.top
  rcases G.stepW h with h | h | h <;> omega

/-- A step's write set, or the caller's frame and above. -/
def DW (X : Ctx) (lv : List Hole) (a : Word) : Prop := StepW X.env lv X.sp a ∨ X.top.toNat ≤ a.toNat

theorem Geo.notD_at (G : Geo X) {lv : List Hole} {o : Nat} (ho : o < 0xa50) : ¬ DW X lv (X.at_ o) :=
  fun h => h.elim (G.notW_at ho) fun h => by
    have := at_toNat G.top ho; have := sp_toNat G.top; have := G.top; omega

/-- A frame slot is kept by a step. -/
theorem Geo.slot (G : Geo X) {lv : List Hole} {W : Word → Prop} {M M2 : MachineState} (hf : FrameW W M M2)
    {o : Nat} (ho : o < 0xa50) (hW : ∀ a, W a → DW X lv a := by intro a h; exact .inl h) :
    M2.getMem (X.at_ o) = M.getMem (X.at_ o) :=
  hf _ fun h => G.notD_at ho (hW _ h)

/-- The bytes of a block in use are outside a step's write set. -/
theorem Geo.notW_blk (G : Geo X) {g : LHeap} {lv : List Hole} (hg : GhostOk X.env.alloc g lv) {c : Hole} (hc : c ∈ lv)
    (x : Word) (h1 : c.addr ≤ x.toNat) (h2 : x.toNat < c.addr + c.size) : ¬ StepW X.env lv X.sp x := fun h => by
  obtain ⟨hb0, ht, hcn, -⟩ := hg
  obtain ⟨-, -, -, hlo, hhi⟩ := hcn.block c hc
  rw [hb0, G.hae] at hlo
  rw [ht, G.hae] at hhi
  simp only [AllocEnv.image, Hole.stop] at hlo hhi
  have := G.stk
  have := G.room
  rcases G.stepW h with h | h | ⟨-, -, h⟩
  · omega
  · omega
  · exact h c hc (by simp only [Hole.Mem, Hole.stop]; omega)

theorem Geo.notD_blk (G : Geo X) {g : LHeap} {lv : List Hole} (hg : GhostOk X.env.alloc g lv) {c : Hole}
    (hc : c ∈ lv) (x : Word) (h1 : c.addr ≤ x.toNat) (h2 : x.toNat < c.addr + c.size) : ¬ DW X lv x := fun h =>
  h.elim (G.notW_blk hg hc x h1 h2) fun h => by
    obtain ⟨hb0, ht, hcn, -⟩ := hg
    obtain ⟨-, -, -, -, hhi⟩ := hcn.block c hc
    rw [ht, G.hae] at hhi
    simp only [AllocEnv.image, Hole.stop] at hhi
    have := G.stk
    have := G.room
    omega

theorem at_add (o k : Nat) : X.at_ o + BitVec.ofNat 64 k = X.at_ (o + k) := by
  unfold Ctx.at_; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

/-- **A `Vec<E>` in the frame kept by a step**, its blocks in use. -/
theorem Geo.evec (G : Geo X) {g : LHeap} {lv bv : List Hole} (hg : GhostOk X.env.alloc g lv)
    (hbv : ∀ c ∈ bv, c ∈ lv)
    {W : Word → Prop} {M M2 : MachineState} (hf : FrameW W M M2) {o : Nat} (ho : o + 24 ≤ 0xa50)
    {es : List (Word × Word)} (h : EVecAtH M (X.at_ o) es bv)
    (hW : ∀ a, W a → DW X lv a := by intro a h; exact .inl h) :
    EVecAtH M2 (X.at_ o) es bv :=
  EVecAtH.keep h hf (by
    simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, at_add]
    exact ⟨fun h => G.notD_at (by omega) (hW _ h), fun h => G.notD_at (by omega) (hW _ h),
      fun h => G.notD_at (by omega) (hW _ h)⟩)
    fun c hc x h1 h2 h => G.notD_blk hg (hbv c hc) x h1 h2 (hW _ h)

/-- **A claim in the frame kept by a step**, its blocks in use. -/
theorem Geo.claim (G : Geo X) {g : LHeap} {lv bv : List Hole} (hg : GhostOk X.env.alloc g lv)
    (hbv : ∀ c ∈ bv, c ∈ lv)
    {W : Word → Prop} {M M2 : MachineState} (hf : FrameW W M M2) {o : Nat} (ho : o + 88 ≤ 0xa50)
    {c : KeccakClaim} (h : KeccakClaimAtH M (X.at_ o) c bv)
    (hW : ∀ a, W a → DW X lv a := by intro a h; exact .inl h) :
    KeccakClaimAtH M2 (X.at_ o) c bv := by
  obtain ⟨bm, bp, bw, hv, hm, hpt, hw, rfl⟩ := h
  unfold KeccakClaimAtH
  simp only [EAtH, GenF.Layouts.KeccakClaim.value, GenF.Layouts.KeccakClaim.mu, GenF.Layouts.KeccakClaim.point,
    GenF.Layouts.KeccakClaim.weights, GenF.Layouts.E.c0, GenF.Layouts.E.c1, at_add] at hv hm hpt hw ⊢
  refine ⟨bm, bp, bw, ⟨(G.slot hf (by omega) hW).trans hv.1, (G.slot hf (by omega) hW).trans hv.2⟩,
    G.evec hg (fun c hc => hbv c (List.mem_append_left _ (List.mem_append_left _ hc))) hf (by omega) hm hW,
    G.evec hg (fun c hc => hbv c (List.mem_append_left _ (List.mem_append_right _ hc))) hf (by omega) hpt hW,
    G.evec hg (fun c hc => hbv c (List.mem_append_right _ hc)) hf (by omega) hw hW, rfl⟩

/-- **One free of the drops**: from `EDone` and the heap with `b` first, the site's `deallocate` frame and post at
`m1` and the `used` store, `EDone`, the heap without `b`, and a step's frame over the blocks left in use. -/
theorem Geo.freeB (G : Geo X) {b : Hole} {bs : List Hole} {δ : Nat} {r : Reg → Word} {M m1 : MachineState}
    {g : LHeap} {l' : HoleList} {used' : Nat} {v : Word} (hD : EBase X r M) (hH : Heap X (b :: bs) δ M)
    (hat : AllocAt X.env.alloc M g (b :: bs ++ X.live)) (hhi : g.list.hi ≤ X.τ + δ)
    (hd : g.list.deallocate b.addr b.size = some l')
    (hf : FrameW (StepW X.env (bs ++ X.live) X.sp) M m1) (hS : X.env.Static m1) (hc : m1.code = M.code)
    (hA : AllocAtS X.env (m1.setMem allocA v) ⟨l', used'⟩ (bs ++ X.live)) :
    (∀ r' : Reg → Word, r' .x2 = X.sp → r' .x23 = allocA → EBase X r' (m1.setMem allocA v)) ∧
      (m1.setMem allocA v).getMem X.res = M.getMem X.res ∧ Heap X bs δ (m1.setMem allocA v) ∧
      FrameW (StepW X.env (bs ++ X.live) X.sp) M (m1.setMem allocA v) := by
  obtain ⟨⟨hEnt, -, hsv, hFW, -, hcode⟩, hMN, h60, -⟩ := hD
  obtain ⟨-, hnd, hbs, hlv⟩ := hH
  have hsA : StepW X.env (bs ++ X.live) X.sp allocA :=
    StepW.static (by rw [G.hae]; decide) (by rw [G.hae]; decide)
  have hf2 : FrameW (StepW X.env (bs ++ X.live) X.sp) M (m1.setMem allocA v) := hf.setMem hsA
  have hlv2 : ∀ c ∈ X.live, c ∈ bs ++ X.live := fun c hc => List.mem_append_right _ hc
  have hgl := hat.1
  have hcode2 : (m1.setMem allocA v).code = X.m.code := by rw [MachineState.code_setMem, hc, hcode]
  have hsl := G.stk
  have hroom := G.room
  have hrs := G.res
  refine ⟨fun r' h2 h23 => ⟨⟨hEnt, h2, fun k hk => ?_,
      FrameW.trans hFW hf2 fun a h => StepW.heapW h (fun c hc _ => hlv2 c hc)
    (by rw [hEnt.1, sp_toNat G.top]; omega), X.env.static_setMem hS ?_, hcode2⟩, hMN, ?_, h23⟩, ?_,
    ⟨⟨_, hA.get, le_trans (free_hi hgl (List.mem_cons_self ..) hd) hhi⟩, hnd.of_cons,
      fun c hc => hbs c (List.mem_cons_of_mem _ hc), fun c hc a ha => ?_⟩, hf2⟩
  · have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [show X.at_ (0xa48 - 8 * k) = X.at_ (0xa48 - 8 * k) from rfl, G.slot hf2 (by omega)]; exact hsv k hk
  · have := X.env.layout
    have hok := X.env.alloc_ok
    unfold AllocEnv.Ok at hok
    rw [G.hae] at hok this; simp only [AllocEnv.image] at hok this
    show 0xa0002008 < _ ∨ _ ≤ 0xa0002008; omega
  · rw [G.slot hf2 (by omega)]; exact h60
  · refine hf2 _ fun h => ?_
    have := sp_toNat G.top
    rcases G.stepW h with h | h | h <;> omega
  · simp only [Hole.Mem, Hole.stop] at ha
    exact (hf2 _ (G.notW_blk hA.get.1 (hlv2 c hc) a (by omega) (by omega))).trans (hlv c hc a (by
      simp only [Hole.Mem, Hole.stop]; omega))

theorem Geo.free (G : Geo X) {b : Hole} {bs : List Hole} {δ : Nat} {r : Reg → Word} {M m1 : MachineState}
    {g : LHeap} {l' : HoleList} {used' : Nat} {v : Word} (hD : EDone X r M) (hH : Heap X (b :: bs) δ M)
    (hat : AllocAt X.env.alloc M g (b :: bs ++ X.live)) (hhi : g.list.hi ≤ X.τ + δ)
    (hd : g.list.deallocate b.addr b.size = some l')
    (hf : FrameW (StepW X.env (bs ++ X.live) X.sp) M m1) (hS : X.env.Static m1) (hc : m1.code = M.code)
    (hA : AllocAtS X.env (m1.setMem allocA v) ⟨l', used'⟩ (bs ++ X.live)) :
    (∀ r' : Reg → Word, r' .x2 = X.sp → r' .x8 = 1#64 → r' .x21 = 16#64 → r' .x23 = allocA →
      EDone X r' (m1.setMem allocA v)) ∧ Heap X bs δ (m1.setMem allocA v) ∧
      FrameW (StepW X.env (bs ++ X.live) X.sp) M (m1.setMem allocA v) :=
  let ⟨h1, h2, h3, h4⟩ := G.freeB hD.1 hH hat hhi hd hf hS hc hA
  ⟨fun r' a b c d => ⟨h1 r' a d, h2.trans hD.2.1, b, c⟩, h3, h4⟩

/-- **`lanes` kept by a step**, its block in use. -/
theorem Geo.lanesB (G : Geo X) {g : LHeap} {lv bL : List Hole} (hg : GhostOk X.env.alloc g lv)
    (hbv : ∀ c ∈ bL, c ∈ lv) {W : Word → Prop} {M M2 : MachineState} (hf : FrameW W M M2) (h : LanesB X M bL)
    (hW : ∀ a, W a → DW X lv a := by intro a h; exact .inl h) : LanesB X M2 bL :=
  let ⟨es, h⟩ := h; ⟨es, G.evec hg hbv hf (by norm_num) h hW⟩

/-- **The segment's samples kept by a step.** -/
theorem Geo.segB (G : Geo X) {lv bS : List Hole} {W : Word → Prop} {M M2 : MachineState} (hf : FrameW W M M2)
    (h : SegB X M bS) (hW : ∀ a, W a → DW X lv a := by intro a h; exact .inl h) : SegB X M2 bS := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [G.slot hf (by norm_num) hW]; exact h1, (G.slot hf (by norm_num) hW).trans h2,
    (G.slot hf (by norm_num) hW).trans h3⟩

/-- **The first claim kept by a step**, its blocks in use. -/
theorem Geo.firstB (G : Geo X) {g : LHeap} {lv bF : List Hole} (hg : GhostOk X.env.alloc g lv)
    (hbv : ∀ c ∈ bF, c ∈ lv) {W : Word → Prop} {M M2 : MachineState} (hf : FrameW W M M2) (h : FirstB X M bF)
    (hW : ∀ a, W a → DW X lv a := by intro a h; exact .inl h) : FirstB X M2 bF := by
  obtain ⟨⟨c, hc⟩, h70, h100⟩ := h
  exact ⟨⟨c, G.claim hg hbv hf (by norm_num) hc hW⟩,
    by rw [G.slot hf (by norm_num) hW, G.slot hf (by norm_num) hW]; exact h70,
    (G.slot hf (by norm_num) hW).trans h100⟩

end Drops

open Drops

/-- **Nothing left to free is the return's post**: `HeapPost` with the entry's live set, `VkPost`'s `none` side. -/
theorem post_of {δ D : Nat} {r : Reg → Word} {M : MachineState} (hD : EDone X r M) (hH : Heap X [] δ M) :
    HeapPost X.env.alloc X.live [] X.τ D (VkPost X.env X.t X.bs X.inst X.output X.live [] X.τ X.regs X.m r M) M := by
  obtain ⟨⟨-, hMN, -, -⟩, hres, -, -⟩ := hD
  obtain ⟨⟨h, hat, -⟩, -⟩ := hH
  refine ⟨h, X.live, by simpa using hat, ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩, ?_⟩
  unfold VkPost
  rw [show shapeOf X.regs = X.shape from rfl, hMN.1]
  exact ⟨hres, List.Perm.refl _, hMN.2⟩

/-- **A nonempty buffer of `E`s owns one block**, and `cap << 4` is its byte size. -/
theorem eb_one {ptr cap : Word} {b : List Hole} (h : EB ptr cap b) (h0 : cap ≠ 0#64) :
    ∃ blk : Hole, b = [blk] ∧ blk.addr = ptr.toNat ∧ blk.size = alignSize ((cap <<< 4).toNat) := by
  obtain ⟨hlt, hb⟩ := h
  have e : (cap <<< 4).toNat = 16 * cap.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rcases hb with ⟨h1, -⟩ | ⟨-, blk, rfl, ha, hs⟩
  · exact absurd (BitVec.eq_of_toNat_eq (by simp; omega)) h0
  · exact ⟨blk, rfl, ha, by rw [e, hs]⟩

/-- **A `Vec<E>` in the frame is a buffer** of its capacity at its pointer. -/
theorem evec_eb {M : MachineState} {o : Nat} {es : List (Word × Word)} {b : List Hole}
    (h : EVecAtH M (X.at_ o) es b) : EB (M.getMem (X.at_ (o + 8))) (M.getMem (X.at_ o)) b := by
  obtain ⟨buf, hb, rfl⟩ := h.blocks
  unfold EVecAtH PVecAtH at h
  obtain ⟨cap, -, hc, -, hlt, hw, -⟩ := h.header
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.E.byteSize, at_add, Nat.add_zero] at hb hc hw
  refine ⟨?_, hb⟩
  rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega

/-- An empty buffer owns no block. -/
theorem eb_zero {ptr : Word} {b : List Hole} (h : EB ptr 0#64 b) : b = [] := BufH.zero h.2

/-- **The last free, then the epilogue and the return.** -/
theorem ret_free (G : Geo X) {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    (F : Fx X.env p i L n X.top X.m) (hE : Entry X need ret) (hk : Rets X p Q ret rest) {b : Hole} {δ : Nat}
    {r r' : Reg → Word} {M m1 : MachineState} {g : LHeap} {l' : HoleList} {used' : Nat} {v : Word}
    (hD : EDone X r M) (hH : Heap X [b] δ M) (hat : AllocAt X.env.alloc M g (b :: X.live))
    (hhi : g.list.hi ≤ X.τ + δ) (hd : g.list.deallocate b.addr b.size = some l')
    (hf : FrameW (StepW X.env X.live X.sp) M m1) (hS : X.env.Static m1) (hc : m1.code = M.code)
    (hA : AllocAtS X.env (m1.setMem allocA v) ⟨l', used'⟩ X.live)
    (h2 : r' .x2 = X.sp) (h8 : r' .x8 = 1#64) (h21 : r' .x21 = 16#64) (h23 : r' .x23 = allocA) :
    AtO p i Q ret X.top rest 186 r' (m1.setMem allocA v) := by
  obtain ⟨hD', hH', -⟩ := G.free (bs := []) hD hH hat hhi hd hf hS hc hA
  have hD2 := hD' r' h2 h8 h21 h23
  exact ret_of rfl F hE hk hD2.1.1 (post_of hD2 hH')

set_option hygiene false in
/-- What a drop's run reads off the frame (from `G : Geo X`, `F`, `hD : EDone X r M`). -/
local macro "drop_setup" : tactic => `(tactic| (
  have hroom := G.room; have hsp := sp_toNat G.top; have hal := G.al; have hwin := G.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hD.1.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp; have hL := F.hL; have hae := G.hae))

/-- `EDone` reads four registers. -/
theorem EDone.of_regs {r r' : Reg → Word} {M : MachineState} (h : EDone X r M) (h2 : r' .x2 = X.sp)
    (h8 : r' .x8 = 1#64) (h21 : r' .x21 = 16#64) (h23 : r' .x23 = allocA) : EDone X r' M := by
  obtain ⟨⟨⟨hEnt, -, hr⟩, hMN, h60, -⟩, hres, -, -⟩ := h
  exact ⟨⟨⟨hEnt, h2, hr⟩, hMN, h60, h23⟩, hres, h8, h21⟩

/-- **Label 1023, the segment's samples freed**, then the epilogue and the return. -/
theorem k1023 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hk : Rets X p Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E1023 X r M) : AtO p i Q ret X.top rest 2046 r M := by
  obtain ⟨bS, hD, hH, ⟨hbS, h58, h78⟩, h9⟩ := h
  have G := Geo.of he F hD.1.1.1
  subst he
  have hroom := G.room
  have hsp := sp_toNat G.top
  have hal := G.al
  have hwin := G.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hD.1.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp
  have hL := F.hL
  have hae := G.hae
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  rcases hbS with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
  · omega
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: X.live) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: X.live) := AllocAtS.intro hat
  have hR := And.intro hD.1.1.2.1 (And.intro hD.2.2.1 (And.intro hD.2.2.2 (And.intro h9 hD.1.2.2.2)))
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [186] through [2056] with [hL] using [hgD]
  · exact absurd hc (by decide)
  · exact hD.1.1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  · rw [hbsz]; rfl
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hD.1.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  exact ret_free G F hE hk hD hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18 (by rfl) (by rfl) (by rfl)
    (by rfl)


theorem e1015_of {r : Reg → Word} {M : MachineState} {bS b : List Hole} {p c : Word} (hD : EDone X r M)
    (hH : Heap X (b ++ bS) (vkP X.ls) M) (h11 : r .x11 = p) (h13 : r .x13 = c) (hEB : EB p c b) (hc : c ≠ 0#64)
    (hS : SegB X M bS) (h9 : r .x9 = holesA) : E1015 X r M :=
  ⟨bS, b, hD, hH, h11 ▸ h13 ▸ hEB, h13 ▸ hc, hS, h9⟩

/-- **Label 1015, one buffer freed** (`lanes`, or the first point), to the segment's samples at 1023. -/
theorem k1015 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hk : Rets X p Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E1015 X r M) : AtO p i Q ret X.top rest 2030 r M := by
  obtain ⟨bS, b, hD, hH, hEB, h13, ⟨hbS, h58, h78⟩, h9⟩ := h
  have G := Geo.of he F hD.1.1.1
  subst he
  have hroom := G.room
  have hsp := sp_toNat G.top
  have hal := G.al
  have hwin := G.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hD.1.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp
  have hL := F.hL
  have hae := G.hae
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h13
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bS ++ X.live)) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bS ++ X.live)) := AllocAtS.intro hat
  have hR := And.intro hD.1.1.2.1 (And.intro hD.2.2.1 (And.intro hD.2.2.2 (And.intro h9 hD.1.2.2.2)))
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2046] with [hL] using [hgD]
  · exact hD.1.1.2.2.2.2.1
  · rw [hae]; rfl
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hD.1.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hD', hH', hf2⟩ := G.free hD hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
  refine k1023 rfl F hE hk ⟨bS, hD' _ rfl rfl rfl rfl, hH', ⟨?_, (G.slot hf2 (by norm_num)).trans h58,
    (G.slot hf2 (by norm_num)).trans h78⟩, rfl⟩
  rw [G.slot hf2 (by norm_num)]; exact hbS

/-- The drops' last two entries, total. -/
def Tail (X : Ctx) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret : Word) (rest : List Frame) :
    Prop :=
  (∀ r M, E1015 X r M → AtO p i Q ret X.top rest 2030 r M) ∧
    (∀ r M, E1023 X r M → AtO p i Q ret X.top rest 2046 r M)

theorem tail_of {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hk : Rets X p Q ret rest) : Tail X p i Q ret rest :=
  ⟨fun _ _ h => k1015 he F hE hk h, fun _ _ h => k1023 he F hE hk h⟩

/-- **Label 1002, the first claim's weights to free** (at `0x70`, 1,600 of them), then `lanes`, the segment's. -/
def D1002 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bw, EDone X r M ∧ Heap X (bw ++ bL ++ bS) (vkP X.ls) M ∧ BufH (M.getMem (X.at_ 0x70)) 25600 bw ∧
    LanesB X M bL ∧ SegB X M bS ∧ r .x9 = holesA

/-- **Label 1002**: the weights freed, then `lanes`' test (to 1015 or 1023). -/
theorem k1002 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hT : Tail X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : D1002 X r M) : AtO p i Q ret X.top rest 2004 r M := by
  obtain ⟨bS, bL, bw, hD, hH, hbw, hLB, hSB, h9⟩ := h
  have G := Geo.of he F hD.1.1.1
  subst he
  have hroom := G.room
  have hsp := sp_toNat G.top
  have hal := G.al
  have hwin := G.win
  have hstkD : X.env.stackLimit.toNat + 80 ≤ X.sp.toNat := by omega
  have hWs : WindowsH X.env X.sp M := (hwin.after hD.1.1.2.2.2.2.2).callee (by omega)
  have hsp16 : X.sp.toNat % 16 = 0 := by omega
  have hp := F.hp
  have hL := F.hL
  have hae := G.hae
  rcases hbw with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
  · omega
  simp only [List.singleton_append] at hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bL ++ bS ++ X.live)) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bL ++ bS ++ X.live)) := AllocAtS.intro (by simpa using hat)
  have hR := And.intro hD.1.1.2.1 (And.intro hD.2.2.1 (And.intro hD.2.2.2 (And.intro h9 hD.1.2.2.2)))
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2030, 2046] with [hL] using [hgD]
  · exact hD.1.1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  · rw [hbsz]; rfl
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hD.1.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  all_goals
    obtain ⟨hD', hH', hf2⟩ := G.free (bs := bL ++ bS) hD hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
    have hg := hret1_18.get.1
    obtain ⟨esL, hLB'⟩ := G.lanesB hg (fun c hc => List.mem_append_left _ (List.mem_append_left _ hc)) hf2 hLB
    have e13 : MachineState.getMem m1 (X.sp + 184#64) =
        (MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)).getMem (X.at_ 184) := by
      rw [G.slot hf2 (by norm_num)]; exact hret1_14 _ (G.notW_at (by norm_num))
    have hEB := evec_eb hLB'
    rw [← e13, show X.at_ (184 + 8) = X.sp + 192#64 from rfl] at hEB
    have hSB' := G.segB hf2 hSB
  · rw [hc] at hEB
    rw [eb_zero hEB] at hH'
    exact hT.2 _ _ ⟨bS, hD' _ rfl rfl rfl rfl, hH', hSB', rfl⟩
  · exact hT.1 _ _ (e1015_of (hD' _ rfl rfl rfl rfl) hH' (Tactic.rf_get_x11 ..) (Tactic.rf_get_x13 ..) hEB
      hc hSB' rfl)

/-- **Label 991, the first claim's point to free** (at `0xe8`), then its weights, `lanes`, the segment's. -/
def D991 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bp bw, EDone X r M ∧ Heap X (bp ++ bw ++ bL ++ bS) (vkP X.ls) M ∧
    (∃ es, EVecAtH M (X.at_ 0xe8) es bp) ∧ BufH (M.getMem (X.at_ 0x70)) 25600 bw ∧ LanesB X M bL ∧
    SegB X M bS ∧
    r .x9 = holesA

/-- **Label 991**: the first claim's point freed where it has a block, to 1002. -/
theorem k991 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hT : Tail X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : D991 X r M) : AtO p i Q ret X.top rest 1982 r M := by
  obtain ⟨bS, bL, bp, bw, hD, hH, ⟨esP, hP⟩, hbw, hLB, hSB, h9⟩ := h
  have G := Geo.of he F hD.1.1.1
  subst he
  drop_setup
  have hEB := evec_eb hP
  have hR := And.intro hD.1.1.2.1 (And.intro hD.2.2.1 (And.intro hD.2.2.2 (And.intro h9 hD.1.2.2.2)))
  by_cases h0 : M.getMem (X.at_ 0xe8) = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hH
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [2004] with [hL]
    · exact k1002 rfl F hT ⟨bS, bL, bw, hD.of_regs rfl rfl rfl rfl, hH, hbw, hLB, hSB, rfl⟩
    exact absurd h0 hc
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bw ++ bL ++ bS)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bw ++ bL ++ bS ++ X.live)) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bw ++ bL ++ bS ++ X.live)) := AllocAtS.intro hat
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2004] with [hL] using [hgD]
  · exact absurd hc h0
  · exact hD.1.1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  · exact hbsz.symm
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hD.1.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hD', hH', hf2⟩ := G.free hD hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
  have hg := hret1_18.get.1
  have hLB' := G.lanesB hg (fun c hc =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))) hf2 hLB
  have hbw' : BufH ((MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)).getMem
      (X.at_ 0x70)) 25600 bw := by
    rw [G.slot hf2 (by norm_num)]; exact hbw
  exact k1002 rfl F hT ⟨bS, bL, bw, hD' _ rfl rfl rfl rfl, hH', hbw', hLB', G.segB hf2 hSB, rfl⟩

/-- **A claim in the frame owns its three vectors' blocks.** -/
theorem claim_parts {M : MachineState} {o : Nat} {c : KeccakClaim} {b : List Hole}
    (h : KeccakClaimAtH M (X.at_ o) c b) : ∃ bm bp bw, b = bm ++ bp ++ bw ∧ (∃ es, EVecAtH M (X.at_ o) es bm) ∧
      (∃ es, EVecAtH M (X.at_ (o + 24)) es bp) ∧ ∃ es, EVecAtH M (X.at_ (o + 48)) es bw := by
  obtain ⟨bm, bp, bw, -, hm, hpt, hw, rfl⟩ := h
  simp only [GenF.Layouts.KeccakClaim.mu, GenF.Layouts.KeccakClaim.point, GenF.Layouts.KeccakClaim.weights,
    at_add] at hm hpt hw
  exact ⟨bm, bp, bw, rfl, ⟨_, hm⟩, ⟨_, hpt⟩, _, hw⟩

/-- **Label 980, the first claim to free**, then `lanes`, the segment's. -/
def D980 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF, EDone X r M ∧ Heap X (bF ++ bL ++ bS) (vkP X.ls) M ∧ FirstB X M bF ∧ LanesB X M bL ∧
    SegB X M bS ∧
    r .x9 = holesA

/-- **Label 982, the first claim's `mu` to free** (`x13 ≠ 0` its capacity, loaded at 980 or 627). -/
def D982 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  D980 X r M ∧ r .x13 = M.getMem (X.at_ 0xd0) ∧ r .x13 ≠ 0#64

/-- **Label 982**: the first claim's `mu` freed, to 991. -/
theorem k982 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hT : Tail X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : D982 X r M) : AtO p i Q ret X.top rest 1964 r M := by
  obtain ⟨⟨bS, bL, bF, hD, hH, ⟨⟨c, hC⟩, h70, h100⟩, hLB, hSB, h9⟩, h13, h0⟩ := h
  obtain ⟨bm, bp, bw, rfl, ⟨esM, hM⟩, ⟨esP, hP⟩, ⟨esW, hW⟩⟩ := claim_parts hC
  have hbw : BufH (M.getMem (X.at_ 0x70)) 25600 bw := by
    have h := (evec_eb hW).2
    rwa [show 208 + 48 + 8 = 0x108 from rfl, ← h70, show 208 + 48 = 0x100 from rfl, h100] at h
  have G := Geo.of he F hD.1.1.1
  subst he
  drop_setup
  have hEB := evec_eb hM
  rw [h13] at h0
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bp ++ bw ++ bL ++ bS)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bp ++ bw ++ bL ++ bS ++ X.live)) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bp ++ bw ++ bL ++ bS ++ X.live)) := AllocAtS.intro hat
  have hR := And.intro hD.1.1.2.1 (And.intro hD.2.2.1 (And.intro hD.2.2.2 (And.intro h9
    (And.intro hD.1.2.2.2 h13))))
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1982] with [hL] using [hgD]
  · exact hD.1.1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hD.1.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hD', hH', hf2⟩ := G.free hD hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
  have hg := hret1_18.get.1
  have hLB' := G.lanesB hg (fun c hc => by simp [hc]) hf2 hLB
  have hP' := G.evec hg (fun c hc => by simp [hc]) hf2 (by norm_num) hP
  have hbw' : BufH ((MachineState.setMem m1 allocA (MachineState.getMem m1 allocA - r1 Reg.x11)).getMem
      (X.at_ 0x70)) 25600 bw := by
    rw [G.slot hf2 (by norm_num)]; exact hbw
  exact k991 rfl F hT ⟨bS, bL, bp, bw, hD' _ rfl rfl rfl rfl, hH', ⟨esP, hP'⟩, hbw', hLB',
    G.segB hf2 hSB, rfl⟩

/-- **The first claim with no `mu` block**, to 991. -/
theorem d991_of {r : Reg → Word} {M : MachineState} (h : D980 X r M) (h0 : M.getMem (X.at_ 0xd0) = 0#64) :
    D991 X r M := by
  obtain ⟨bS, bL, bF, hD, hH, ⟨⟨c, hC⟩, h70, h100⟩, hLB, hSB, h9⟩ := h
  obtain ⟨bm, bp, bw, rfl, ⟨esM, hM⟩, ⟨esP, hP⟩, ⟨esW, hW⟩⟩ := claim_parts hC
  have hbw : BufH (M.getMem (X.at_ 0x70)) 25600 bw := by
    have h := (evec_eb hW).2
    rwa [show 208 + 48 + 8 = 0x108 from rfl, ← h70, show 208 + 48 = 0x100 from rfl, h100] at h
  have hEB := evec_eb hM
  rw [h0] at hEB
  rw [eb_zero hEB] at hH
  exact ⟨bS, bL, bp, bw, hD, by simpa using hH, ⟨esP, hP⟩, hbw, hLB, hSB, h9⟩

/-- `D980` reads four registers. -/
theorem D980.of_regs {r r' : Reg → Word} {M : MachineState} (h : D980 X r M) (h2 : r' .x2 = X.sp)
    (h8 : r' .x8 = 1#64) (h21 : r' .x21 = 16#64) (h23 : r' .x23 = allocA) (h9 : r' .x9 = holesA) : D980 X r' M :=
  let ⟨bS, bL, bF, hD, hH, hF, hL, hS, _⟩ := h
  ⟨bS, bL, bF, hD.of_regs h2 h8 h21 h23, hH, hF, hL, hS, h9⟩

/-- **Label 980**: the first claim's `mu` freed where it has a block, to 991. -/
theorem k980 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hT : Tail X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : D980 X r M) : AtO p i Q ret X.top rest 1960 r M := by
  have hD := h.choose_spec.choose_spec.choose_spec.1
  have h9 := h.choose_spec.choose_spec.choose_spec.2.2.2.2.2
  have G := Geo.of he F hD.1.1.1
  subst he
  drop_setup
  have hR := And.intro hD.1.1.2.1 (And.intro hD.2.2.1 (And.intro hD.2.2.2 (And.intro h9 hD.1.2.2.2)))
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1964, 1982] with [hL]
  · exact k991 rfl F hT (d991_of (h.of_regs rfl rfl rfl rfl rfl) hc)
  · exact k982 rfl F hT ⟨h.of_regs rfl rfl rfl rfl rfl, (Tactic.rf_get_x13 ..), (Tactic.rf_get_x13 ..).trans_ne hc⟩

/-- **Label 969, the current claim's weights to free** (at `0x158`), then the first claim, `lanes`, the
segment's. -/
def D969 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bw, EDone X r M ∧ Heap X (bw ++ bF ++ bL ++ bS) (vkP X.ls) M ∧
    (∃ es, EVecAtH M (X.at_ 0x158) es bw) ∧
    FirstB X M bF ∧ LanesB X M bL ∧ SegB X M bS ∧ r .x9 = holesA

/-- **Label 969**: the current claim's weights freed where they have a block, to 980. -/
theorem k969 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hT : Tail X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : D969 X r M) : AtO p i Q ret X.top rest 1938 r M := by
  obtain ⟨bS, bL, bF, bw, hD, hH, ⟨esW, hW⟩, hFB, hLB, hSB, h9⟩ := h
  have G := Geo.of he F hD.1.1.1
  subst he
  drop_setup
  have hEB := evec_eb hW
  have hR := And.intro hD.1.1.2.1 (And.intro hD.2.2.1 (And.intro hD.2.2.2 (And.intro h9 hD.1.2.2.2)))
  by_cases h0 : M.getMem (X.at_ 0x158) = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hH
    have hH : Heap X (bF ++ bL ++ bS) (vkP X.ls) M := by simpa using hH
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1960] with [hL]
    · exact k980 rfl F hT ⟨bS, bL, bF, hD.of_regs rfl rfl rfl rfl, hH, hFB, hLB, hSB, rfl⟩
    exact absurd h0 hc
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bF ++ bL ++ bS)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bF ++ bL ++ bS ++ X.live)) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bF ++ bL ++ bS ++ X.live)) := AllocAtS.intro hat
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1960] with [hL] using [hgD]
  · exact absurd hc h0
  · exact hD.1.1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  · exact hbsz.symm
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hD.1.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hD', hH', hf2⟩ := G.free hD hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
  have hg := hret1_18.get.1
  have hLB' := G.lanesB hg (fun c hc => by simp [hc]) hf2 hLB
  have hFB' := G.firstB hg (fun c hc => by simp [hc]) hf2 hFB
  exact k980 rfl F hT ⟨bS, bL, bF, hD' _ rfl rfl rfl rfl, hH', hFB', hLB', G.segB hf2 hSB, rfl⟩

/-- **Label 957**: the hole list in `x9`, the current claim's point freed where it has a block, to 969. -/
theorem k957 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hT : Tail X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E957 X r M) : AtO p i Q ret X.top rest 1914 r M := by
  obtain ⟨bS, bL, bF, bp, bw, hD, hH, ⟨esP, hP⟩, ⟨esW, hW⟩, hFB, hLB, hSB⟩ := h
  have G := Geo.of he F hD.1.1.1
  subst he
  drop_setup
  have hEB := evec_eb hP
  have hR := And.intro hD.1.1.2.1 (And.intro hD.2.2.1 (And.intro hD.2.2.2 hD.1.2.2.2))
  by_cases h0 : M.getMem (X.at_ 0x140) = 0#64
  · rw [h0] at hEB
    rw [eb_zero hEB] at hH
    have hH : Heap X (bw ++ bF ++ bL ++ bS) (vkP X.ls) M := by simpa using hH
    unfold AtO
    rv_introT hR
    rv_symTH hp stop [1938] with [hL]
    · exact k969 rfl F hT ⟨bS, bL, bF, bw, hD.of_regs rfl rfl rfl rfl, hH, ⟨esW, hW⟩, hFB, hLB, hSB, rfl⟩
    exact absurd h0 hc
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bw ++ bF ++ bL ++ bS)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bw ++ bF ++ bL ++ bS ++ X.live)) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bw ++ bF ++ bL ++ bS ++ X.live)) := AllocAtS.intro hat
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1938] with [hL] using [hgD]
  · exact absurd hc h0
  · exact hD.1.1.2.2.2.2.1
  · rw [hae]; rfl
  · exact hba.symm
  · exact hbsz.symm
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hD.1.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hD', hH', hf2⟩ := G.free hD hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
  have hg := hret1_18.get.1
  have hW' := G.evec hg (fun c hc => by simp [hc]) hf2 (by norm_num) hW
  have hLB' := G.lanesB hg (fun c hc => by simp [hc]) hf2 hLB
  have hFB' := G.firstB hg (fun c hc => by simp [hc]) hf2 hFB
  exact k969 rfl F hT ⟨bS, bL, bF, bw, hD' _ rfl rfl rfl rfl, hH', ⟨esW, hW'⟩, hFB', hLB',
    G.segB hf2 hSB, rfl⟩

/-- **Label 948**: the current claim's `mu` freed, to 957. -/
theorem k948 {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} (he : X.env = env)
    (F : Fx env p i L n X.top X.m) (hT : Tail X p i Q ret rest) {r : Reg → Word}
    {M : MachineState} (h : E948 X r M) : AtO p i Q ret X.top rest 1896 r M := by
  obtain ⟨bS, bL, bF, bC, hD, hH, ⟨⟨c, hC⟩, hFB, hLB, hSB⟩, h26, h0, h9⟩ := h
  obtain ⟨bm, bp, bw, rfl, ⟨esM, hM⟩, ⟨esP, hP⟩, ⟨esW, hW⟩⟩ := claim_parts hC
  have G := Geo.of he F hD.1.1.1
  subst he
  drop_setup
  have hEB := evec_eb hM
  rw [← h26, show X.at_ (296 + 8) = X.at_ 0x130 from rfl, ← h9] at hEB
  obtain ⟨blk, rfl, hba, hbsz⟩ := eb_one hEB h0
  have hH : Heap X (blk :: (bp ++ bw ++ bF ++ bL ++ bS)) (vkP X.ls) M := by simpa using hH
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hH
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hat.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hD.site hae (b := blk) (lv := blk :: (bp ++ bw ++ bF ++ bL ++ bS ++ X.live))
    (List.mem_cons_self ..) (List.erase_cons_head ..) hd' (A := allocA) (by rw [hae]; rfl)
  have hA' : AllocAtS X.env M g (blk :: (bp ++ bw ++ bF ++ bL ++ bS ++ X.live)) := AllocAtS.intro hat
  have hR := And.intro hD.1.1.2.1 (And.intro hD.2.2.1 (And.intro hD.2.2.2 hD.1.2.2.2))
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1914] with [hL] using [hgD]
  · exact hD.1.1.2.2.2.2.1
  · rw [hae]; rfl
  · rfl
  any_goals decide
  · exact (hwin.after (hret1_19.trans hD.1.1.2.2.2.2.2)).noCodeAt (by decide) (by decide)
  obtain ⟨hD', hH', hf2⟩ := G.free hD hH hat hhi hd' hret1_14 hret1_15 hret1_19 hret1_18
  have hg := hret1_18.get.1
  have hP' := G.evec hg (fun c hc => by simp [hc]) hf2 (by norm_num) hP
  have hW' := G.evec hg (fun c hc => by simp [hc]) hf2 (by norm_num) hW
  have hLB' := G.lanesB hg (fun c hc => by simp [hc]) hf2 hLB
  have hFB' := G.firstB hg (fun c hc => by simp [hc]) hf2 hFB
  exact k957 rfl F hT ⟨bS, bL, bF, bp, bw, hD' _ rfl rfl rfl rfl, hH', ⟨esP, hP'⟩, ⟨esW, hW'⟩, hFB', hLB',
    G.segB hf2 hSB⟩

/-- **L3**: the shared drops. -/
theorem drops_proof : DropsGoal env p i L n need := fun _ _ _ _ he F hE hk =>
  let hT := tail_of he F hE hk
  ⟨fun _ _ h => k948 he F hT h, fun _ _ h => k957 he F hT h, hT.1, hT.2⟩

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.drops_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.drops_proof
