/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PFrame

  **What parts A to C of `verify_keccak` read off the frame**: its geometry (`Geo`: `sp = top - 0xa50`, room for
  the callees below it, the entry's `VkPre`), the frame slots' addresses, `Fr` kept by a change in the call's write
  set that misses the saved registers (`Fr.keep_gen`), a step's write set inside the call's (`stepW_fr`), and the
  `require`'s `Err` return (labels 91 to 108, `ret91`).

  ## Main definitions

  * `Geo`

  ## Main results

  * `Geo.of`, `Geo.at`, `sp_add_frame`, `Fr.keep_gen`, `stepW_fr`, `ret91`, `ret93`
  * `block_heap`, `offFree_nw`, `elist_frame`, `instH_of`, `outH_of`, `live_keep`, `tr_keep`: the entry's slices,
    blocks in use and transcript kept by a change in the call's write set
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Parts
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.ModelL
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Fail
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript
import Rv64mcFaithful.ProofF.Shared.Lemmas.Move

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **The frame's geometry**: `sp` the stack top less `0xa50`, room below it, the entry's `VkPre` and heap. -/
structure Geo (X : Ctx) : Prop where
  sp : X.sp.toNat = X.top.toNat - 0xa50
  lo : X.env.stackLimit.toNat + 0xa50 + 80 ≤ X.top.toNat
  hi : X.top.toNat ≤ 0xc0000000
  al : X.top.toNat % 16 = 0
  x2 : X.regs .x2 = X.top
  pre : VkPre X.env X.t X.bs X.inst X.output X.live [] X.τ X.regs X.m
  heap : HeapPre X.env.alloc X.live [] X.τ X.m
  st : X.env.Static X.m

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

theorem Geo.of {X : Ctx} {ret : Word} (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) :
    Geo X := by
  have h1 := F.room 80 (by simp [Needs.all])
  rw [← he] at h1
  exact ⟨toNat_neg (k := 0xa50) rfl (by omega), by omega, F.win.top_le, F.al, hE.1.1.2, hE.1.2.2.2.1.1,
    hE.1.2.2.2.1.2, hE.1.2.2.1⟩

section
variable {X : Ctx} (G : Geo X)
include G

theorem Geo.at {o : Nat} (ho : o < 0xa50) : (X.at_ o).toNat = X.sp.toNat + o :=
  Rv64mc.toNat_add_ofNat (by have := G.hi; rw [G.sp]; omega)

theorem Geo.fr {o : Nat} (ho : o < 0xa50) : (X.sp + BitVec.ofNat 64 o).toNat = X.sp.toNat + o := G.at ho

theorem Geo.top : 0xa50 ≤ X.top.toNat := by have := G.lo; omega

end

theorem ne_toNat {a b : Word} (h : a.toNat ≠ b.toNat) : a ≠ b := fun e => h (by rw [e])

/-- The frame's top: `sp + 0xa50`. -/
theorem sp_add_frame {X : Ctx} : X.sp + 2640#64 = X.top := by
  rw [Ctx.sp, BitVec.add_assoc, show (0xfffffffffffff5b0#64 + 2640#64 : Word) = 0#64 from rfl, BitVec.add_zero]

/-- A frame access's side goals: its window, its alignment, no code at a store. -/
macro "vk_side" G:term:max hwin:term:max hcode:term:max : tactic => `(tactic| first
  | (rw [inWindow_iff, Geo.fr $G (by norm_num)]; have := ($G).sp; have := ($G).lo; have := ($G).hi; omega)
  | (rw [Geo.fr $G (by norm_num)]; have := ($G).sp; have := ($G).al; omega)
  | exact (WindowsH.after $hwin (by
        first | (simp only [MachineState.code_setMem]; exact $hcode) | exact $hcode)).noCodeAt
      (by rw [inWindow_iff, Geo.fr $G (by norm_num)]; have := ($G).sp; have := ($G).lo; have := ($G).hi; omega)
      (by decide))

/-- **`Fr` kept** by a change in the call's write set, off the static data, missing the saved registers. -/
theorem Fr.keep_gen {X : Ctx} (G : Geo X) {W : Word → Prop} {r r' : Reg → Word} {M M' : MachineState}
    (hFr : Fr X r M) (hk : FrameW W M M') (hW : ∀ a, W a → X.Wr a ∧
      (a.toNat < X.sp.toNat + 0x9e8 ∨ X.top.toNat ≤ a.toNat) ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat))
    (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) : Fr X r' M' := by
  obtain ⟨hEnt, -, hSv, hFW, hS, hC⟩ := hFr
  have hsp := G.sp
  have hlo := G.lo
  refine ⟨hEnt, h2, fun k hk' => ?_, fun a ha => ?_, ?_, hc.trans hC⟩
  · have hk13 : k < 13 := by simpa [savedRegs] using hk'
    rw [hk _ fun h => by have := G.at (o := 0xa48 - 8 * k) (by omega); have := (hW _ h).2.1; omega]
    exact hSv k hk'
  · rw [hk a fun h => ha (hW a h).1]; exact hFW a ha
  · exact X.env.static_frame M M' (fun a h1 h2 => hk a fun h => by have := (hW a h).2.2; omega) hS

/-- **A step's write set is the call's**, below `sp`, off the static data. -/
theorem stepW_fr {X : Ctx} (G : Geo X) {a : Word} (h : StepW X.env X.live X.sp a) :
    X.Wr a ∧ (a.toNat < X.sp.toNat + 0x9e8 ∨ X.top.toNat ≤ a.toNat) ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  rcases h with ⟨h1, h2⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · refine ⟨.inl ⟨h1, show a.toNat < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega), .inr (by omega)⟩
  · exact h.elim
  · exact ⟨.inr (.inr (.inl ⟨h1, h2⟩)), .inl (by omega), by omega⟩
  · exact ⟨.inr (.inr (.inr ⟨h1, h2, h3⟩)), .inl (by omega), .inl (by omega)⟩

/-! ## The epilogue (labels 93 to 108) and the `require`'s `Err` return (labels 91, 92) -/

set_option rv_sym.heap true in
/-- **The epilogue returns** with `VkPost` under `HeapPost`, from the frame and the post at label 93. -/
theorem ret93 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {r : Reg → Word}
    {M : MachineState} (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hk : Rets X p Q ret rest) (hFr : Fr X r M)
    (hpost : HeapPost X.env.alloc X.live [] X.τ (vkPR X.regs X.m)
      (VkPost X.env X.t X.bs X.inst X.output X.live [] X.τ X.regs X.m r M) M) :
    AtO p i Q ret X.top rest 186 r M := by
  have G := Geo.of he F hE
  subst he
  have hp := F.hp
  have hwin : WindowsH X.env X.top X.m := F.win
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hx1 : X.regs .x1 = ret := hE.1.1.1
  obtain ⟨hEnt, h2, hSv, hFW, hSt, -⟩ := hFr
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  replace hpost : True → _ := fun _ => hpost
  replace G : True → Geo X := fun _ => G
  replace hEnt : True → Ent X := fun _ => hEnt
  clear hE F
  unfold Rets at hk
  unfold AtO
  rv_introT h2
  rv_symTH hp
  iterate 26 vk_side (G trivial) hwin hcode
  · exact (hSv 0 (by decide) : M.getMem (X.sp + 2632#64) = X.regs .x1).trans hx1
  · rv_mem; exact sp_add_frame
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rv_mem
    · exact sp_add_frame
    exacts [hSv 1 (by decide), hSv 2 (by decide), hSv 3 (by decide), hSv 4 (by decide), hSv 5 (by decide),
      hSv 6 (by decide), hSv 7 (by decide), hSv 8 (by decide), hSv 9 (by decide), hSv 10 (by decide),
      hSv 11 (by decide), hSv 12 (by decide)]
  · exact fun a h => h
  · exact hpost trivial

/-- **The slot's first two words stored** keep the frame and the allocator. -/
theorem slot2_keep {X : Ctx} (G : Geo X) {r r' : Reg → Word} {M : MachineState} (v0 v1 : Word) (hFr : Fr X r M)
    (h2 : r' .x2 = X.sp) :
    Fr X r' ((M.setMem X.res v0).setMem (X.res + 8#64) v1) ∧
      ((M.setMem X.res v0).setMem (X.res + 8#64) v1).getMem X.res = v0 ∧
      ∀ g lv, GhostOk X.env.alloc g lv → AllocAt X.env.alloc M g lv →
        AllocAt X.env.alloc ((M.setMem X.res v0).setMem (X.res + 8#64) v1) g lv := by
  obtain ⟨-, ⟨hra, hrle, hrhi⟩, -⟩ := G.pre
  rw [G.x2] at hrle
  simp only [GenF.Layouts.ResultKeccakOpenings.byteSize] at hrhi
  replace hrle : X.top.toNat ≤ X.res.toNat := hrle
  replace hrhi : X.res.toNat + 88 ≤ 0xc0000000 := hrhi
  replace hra : X.res.toNat % 8 = 0 := hra
  have hl := X.env.layout
  have hwf := G.lo
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have e8 : (X.res + 8#64).toNat = X.res.toNat + 8 := Rv64mc.toNat_add_ofNat (by omega)
  have hres : X.res = X.regs .x10 := rfl
  refine ⟨Fr.keep_gen G hFr (W := fun a => X.res.toNat ≤ a.toNat ∧ a.toNat < X.res.toNat + 16)
    (((FrameW.refl _ M).setMem ⟨le_refl _, by omega⟩).setMem ⟨by omega, by omega⟩) (fun a ha => ⟨?_, .inr (by omega),
      .inr (by omega)⟩) (by simp only [MachineState.code_setMem]) h2, ?_, fun g lv hg hA => ?_⟩
  · exact .inr (.inl (.inl ⟨ha.1, show a.toNat < X.res.toNat + 88 by omega⟩))
  · rw [MachineState.getMem_setMem_ne (ne_toNat (by omega)), MachineState.getMem_setMem_eq]
  · exact allocAt_setMem (allocAt_setMem hA (keepA_out hg ⟨.inr (by omega), .inr (by omega)⟩))
      (keepA_out hg ⟨.inr (by omega), .inr (by omega)⟩)

set_option rv_sym.heap true in
/-- **Label 91, an `Err` before any allocation**: the niche and the error stored in the slot, the epilogue, the
return with `VkPost`'s `none` side. -/
theorem ret91 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {r : Reg → Word}
    {M : MachineState} (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret)
    (hk : Rets X p Q ret rest) (hFr : Fr X r M) (hH : Heap X [] 0 M) (hN : MNone X) (h25 : r .x25 = X.res)
    (h11 : r .x11 = errTag) : AtO p i Q ret X.top rest 182 r M := by
  have G := Geo.of he F hE
  subst he
  have hlo := G.lo
  have hp := F.hp
  have hwin : WindowsH X.env X.top X.m := F.win
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  obtain ⟨-, ⟨hra, hrle, hrhi⟩, -⟩ := G.pre
  rw [G.x2] at hrle
  simp only [GenF.Layouts.ResultKeccakOpenings.byteSize] at hrhi
  replace hrle : X.top.toNat ≤ X.res.toNat := hrle
  replace hrhi : X.res.toNat + 88 ≤ 0xc0000000 := hrhi
  replace hra : X.res.toNat % 8 = 0 := hra
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have e8 : (X.res + 8#64).toNat = X.res.toNat + 8 := Rv64mc.toNat_add_ofNat (by omega)
  have hres : X.res = X.regs .x10 := rfl
  have hR := And.intro hFr.2.1 h25
  replace hFr : True → Fr X r M := fun _ => hFr
  replace hH : True → Heap X [] 0 M := fun _ => hH
  replace G : True → Geo X := fun _ => G
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp
  · obtain ⟨-, hv0, hA'⟩ := slot2_keep (G trivial) (r .x11) (r .x10) (hFr trivial) (r' := fun _ => X.sp) rfl
    obtain ⟨⟨g, hat, hhi⟩, -, -, -⟩ := hH trivial
    refine ret93 rfl F (hE' trivial) hk (slot2_keep (G trivial) _ _ (hFr trivial) rfl).1
      ⟨g, X.live, hA' g X.live hat.1 hat,
      ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩, ?_⟩
    unfold VkPost
    rw [show (Model.verifyKeccakRust (shapeOf X.regs) X.inst X.output).run X.t = none from hN.1]
    exact ⟨hv0.trans h11, List.Perm.refl _, hN.2⟩

/-! ## Blocks, the entry's slices, the transcript -/

/-- A block in use of a ghost allocator in memory lies in the heap, 8-aligned. -/
theorem block_heap {ae : AllocEnv} {M : MachineState} {g : LHeap} {lv : List Hole} (hat : AllocAt ae M g lv)
    {b : Hole} (hb : b ∈ lv) : ae.bottom ≤ b.addr ∧ b.addr + b.size ≤ ae.top ∧ b.addr % 8 = 0 := by
  obtain ⟨-, h8, -, h1, h2⟩ := hat.1.2.2.1.block b hb
  have e0 := hat.1.1
  have e1 := hat.1.2.1
  simp only [Hole.stop] at h2
  exact ⟨by omega, by omega, Nat.mod_eq_zero_of_dvd h8⟩

theorem Geo.live {X : Ctx} (G : Geo X) {b : Hole} (hb : b ∈ X.live) :
    X.env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ X.env.alloc.top ∧ b.addr % 8 = 0 := by
  obtain ⟨g, hat, -, -⟩ := G.heap
  exact block_heap hat hb

/-- **Off the free heap and the static, outside the stack below `top`, apart from the slot and the transcript**:
outside the call's write set. -/
theorem offFree_nw {X : Ctx} (G : Geo X) {a : Word} {k : Nat} (hoff : OffFree X.env X.live a k)
    (hs : a.toNat + k ≤ X.env.stackLimit.toNat ∨ X.top.toNat ≤ a.toNat)
    (h1 : Apart a k X.tr GenF.Layouts.Transcript.byteSize)
    (h2 : Apart a k X.res GenF.Layouts.ResultKeccakOpenings.byteSize)
    {w : Word} (hw1 : a.toNat ≤ w.toNat) (hw2 : w.toNat < a.toNat + k) : ¬ X.Wr w := by
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hx2 := G.x2
  unfold Apart at h1 h2
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.ResultKeccakOpenings.byteSize] at h1 h2
  rintro (⟨w1, w2⟩ | (⟨w1, w2⟩ | ⟨w1, w2⟩) | ⟨w1, w2⟩ | ⟨w1, w2, w3⟩)
  · rw [hx2] at w2; omega
  · have w1' : X.res.toNat ≤ w.toNat := w1
    have w2' : w.toNat < X.res.toNat + 88 := w2
    omega
  · have w1' : X.tr.toNat ≤ w.toNat := w1
    have w2' : w.toNat < X.tr.toNat + 360 := w2
    omega
  · rcases hoff with h0 | ⟨-, h3⟩ | ⟨b, hb, h3, h4⟩
    · omega
    · omega
    · have := G.live hb; omega
  · rcases hoff with h0 | ⟨h3, -⟩ | ⟨b, hb, h3, h4⟩
    · omega
    · omega
    · exact w3 ⟨b, hb, List.not_mem_nil, by omega, by simp only [Hole.stop]; omega⟩

/-- **An `E`-list kept** by a change outside its words. -/
theorem elist_frame {W : Word → Prop} {M M' : MachineState} {a : Word} {xs : List (Word × Word)}
    (h : EListAtH M a xs) (hk : FrameW W M M')
    (hW : ∀ w : Word, a.toNat ≤ w.toNat → w.toNat < a.toNat + 16 * xs.length → ¬ W w) : EListAtH M' a xs := by
  have h0 := h.1
  simp only [GenF.Layouts.E.byteSize] at h0
  refine ⟨h.1, fun k hk' => ?_⟩
  have e : (a + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)).toNat = a.toNat + 16 * k :=
    Rv64mc.toNat_add_ofNat (by simp only [GenF.Layouts.E.byteSize]; have : k + 1 ≤ xs.length := hk'; omega)
  refine EAtH.keep (fun y hy1 hy2 => hk y fun hr => hW y (by omega) ?_ hr) (h.2 k hk') (by
    rw [e]; have : k + 1 ≤ xs.length := hk'; omega)
  have : k + 1 ≤ xs.length := hk'
  omega

/-- **`instance` readable at every cut**: its words outside the call's write set. -/
theorem instH_of {X : Ctx} (G : Geo X) {M : MachineState} (hk : FrameW X.Wr X.m M) : InstH X M := by
  obtain ⟨-, -, -, -, -, ⟨⟨hlen, hel, hw⟩, hoff, hap⟩, -⟩ := G.pre
  rw [G.x2] at hw
  refine ⟨hlen, elist_frame hel hk fun w h1 h2 => ?_, ?_⟩
  · rcases hw with h0 | ⟨-, -, hw⟩
    · simp [h0] at h2; omega
    rcases hap with h0 | ⟨ha1, ha2⟩
    · simp [h0] at h2; omega
    simp only [List.length_map] at h2
    exact offFree_nw G hoff hw ha1 ha2 h1 (by simp only [GenF.Layouts.E.byteSize]; exact h2)
  · rcases hw with h0 | ⟨h1, h2, h3⟩
    · exact .inl h0
    · refine .inr ⟨h1, h2, ?_⟩
      have := G.sp
      unfold Ctx.ip; omega

/-- **`output` readable at every cut**. -/
theorem outH_of {X : Ctx} (G : Geo X) {M : MachineState} (hk : FrameW X.Wr X.m M) : OutH X M := by
  obtain ⟨-, -, -, -, -, -, hlen, ⟨hl, hel, hw⟩, hoff, ha1, ha2⟩ := G.pre
  rw [G.x2] at hw
  refine ⟨hl, elist_frame hel hk fun w h1 h2 => ?_, ?_⟩
  · simp only [List.length_map, hlen] at h2
    rcases hw with h0 | ⟨-, -, hw⟩
    · rw [h0] at hlen; simp at hlen
    rw [hlen] at hw
    exact offFree_nw G hoff hw ha1 ha2 h1 (by simp only [GenF.Layouts.E.byteSize]; exact h2)
  · rcases hw with h0 | ⟨h1, h2, h3⟩
    · exact .inl h0
    · refine .inr ⟨h1, h2, ?_⟩
      have := G.sp
      unfold Ctx.op; omega

/-- **The entry's blocks kept** at every cut. -/
theorem live_keep {X : Ctx} (G : Geo X) {M : MachineState} (hk : FrameW X.Wr X.m M) :
    ∀ b ∈ X.live, ∀ a : Word, b.Mem a.toNat → M.getMem a = X.m.getMem a := by
  intro b hb a ha
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  obtain ⟨-, ⟨hra, hrle, hrhi⟩, -, ⟨htr, -⟩, -⟩ := G.pre
  rw [G.x2] at hrle htr
  have hb' := G.live hb
  unfold Hole.Mem at ha
  simp only [Hole.stop] at ha
  refine hk a ?_
  rintro (⟨w1, w2⟩ | (⟨w1, w2⟩ | ⟨w1, w2⟩) | ⟨w1, w2⟩ | ⟨w1, w2, w3⟩)
  · omega
  · have w1' : X.res.toNat ≤ a.toNat := w1
    have w2' : a.toNat < X.res.toNat + 88 := w2
    have : X.top.toNat ≤ X.res.toNat := hrle
    omega
  · have w1' : X.tr.toNat ≤ a.toNat := w1
    have w2' : a.toNat < X.tr.toNat + 360 := w2
    have : X.top.toNat ≤ X.tr.toNat := htr
    omega
  · omega
  · exact w3 ⟨b, hb, List.not_mem_nil, ha.1, by simp only [Hole.stop]; omega⟩

/-- **The transcript kept** by a change in the stack below `top`. -/
theorem tr_keep {X : Ctx} (G : Geo X) {W : Word → Prop} {t : Model.TState} {M M' : MachineState} (hT : Tr X t M)
    (hk : FrameW W M M') (hW : ∀ a, W a → X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) :
    Tr X t M' := by
  obtain ⟨-, -, ⟨-, ⟨-, -, hrq, -⟩, -⟩, ⟨h11, -⟩, -⟩ := G.pre
  rw [G.x2, show X.regs .x11 = X.tr from rfl] at hrq h11
  unfold ReadOk at hrq
  simp only [GenF.Layouts.Proof.byteSize] at hrq
  obtain ⟨hT, hq⟩ := hT
  have hlo := G.lo
  have hl := X.env.layout
  have hpq : proofAddr M' X.tr = proofAddr M X.tr := by
    unfold proofAddr
    refine hk _ fun hx => ?_
    have hnw := hT.nowrap
    have := hW _ hx
    simp only [GenF.Layouts.Transcript.byteSize] at hnw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    simp only [GenF.Layouts.Transcript.proof] at this
    change X.top.toNat ≤ X.tr.toNat at h11
    omega
  refine ⟨trKeepT _ _ _ _ _ _ _ hT hk (fun x h1 h2 hx => ?_) (fun x h1 h2 hx => ?_) (fun b hb x h1 h2 hx => ?_),
    hpq.trans hq⟩
  · have := hW x hx; change X.top.toNat ≤ X.tr.toNat at h11; omega
  · have := hW x hx
    rw [hq] at h1 h2
    simp only [GenF.Layouts.Proof.byteSize] at h2
    rcases hrq with h0 | ⟨-, h3 | h3⟩
    · simp at h0
    · omega
    · omega
  · have hb' := hT.proof.heap b hb
    have := hW x hx
    unfold InHeapB at hb'; omega

end Rv64mc.ProofF.Keccak.VerifyKeccak

/-- info: 'Rv64mc.ProofF.Keccak.VerifyKeccak.ret91' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyKeccak.ret91
