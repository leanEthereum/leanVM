/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ScCall

  **Part B10 of `verify_bus_balance`, the layer's `sumcheck` call** (wave B2), labels 745 to 765, and the part's
  composition from `GInv` (label 686). The call writes a step's bytes (its stack, the allocator's static, the free
  heap), the result's slot (`sp + 0x3c0`) and the transcript, and returns the point's buffer.

  `SumcheckC`'s `Ok` post gives the point's `Vec` by `EVecAtH`, whose capacity is only at least its length, while `Sc`
  pins it (`sp + 0x3c0` and `sp + 0xa8` hold `|pt|`, the buffer `eBuf _ |pt|`): the `Sc` exit is reached under that
  equality, `a3`'s and `b10`'s continuation taking it as a premise.

  ## Main definitions

  * `ScOut`: the call's own writes, the slot and the transcript

  ## Main results

  * `Vx.sc_nf`, `Vx.sc_nb`: a frame word off the slot, a byte of the cut's blocks, is no write of the call's
  * `Vx.frE_sc`, `Vx.fr_sc`, `Vx.lc_sc`, `lheap_call`: the cuts' parts across the call
  * `Vx.sc_mk`, `Vx.err_mk`: `Sc` and `ErrL` (2355) from the call's post
  * `a3`: labels 745 to 765, from `Eqs`
  * `b10`: part B10, from `GInv` to `Sc` or `ErrL`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Eqs
import Rv64mcFaithful.ProofF.Shared.Contracts.Sumcheck
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ModelL

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- `sumcheck`'s own writes: the result's slot `s`, the transcript. -/
abbrev ScOut (R0 : Reg → Word) (s : Word) (a : Word) : Prop :=
  (s.toNat ≤ a.toNat ∧ a.toNat < s.toNat + GenF.Layouts.ResultVecEE.byteSize) ∨
    ((R0 .x12).toNat ≤ a.toNat ∧ a.toNat < (R0 .x12).toNat + GenF.Layouts.Transcript.byteSize)

/-- A callee's write set: a step's, or its own. -/
theorem mw_cases {sl : Word} {ae : AllocEnv} {lv own : List Hole} {sp : Word} {out : Word → Prop} {a : Word}
    (h : MayWriteH sl ae lv own sp out a) : MayWriteH sl ae lv own sp (fun _ => False) a ∨ out a := by
  rcases h with h | h | h | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- **An `E` read from its 16 bytes**: kept where they are. -/
theorem eAt_keep {M M' : MachineState} {a : Word} {e : Word × Word} (ha : a.toNat + 16 < 2 ^ 64) (h : EAtH M a e)
    (hk : ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + 16 → M'.getMem y = M.getMem y) : EAtH M' a e := by
  unfold EAtH at h ⊢
  rw [hk _ (by rw [toNat_add_ofNat (by simp only [GenF.Layouts.E.c0]; omega)]; omega)
      (by rw [toNat_add_ofNat (by simp only [GenF.Layouts.E.c0]; omega)]; simp only [GenF.Layouts.E.c0]; omega),
    hk _ (by rw [toNat_add_ofNat (by simp only [GenF.Layouts.E.c1]; omega)]; omega)
      (by rw [toNat_add_ofNat (by simp only [GenF.Layouts.E.c1]; omega)]; simp only [GenF.Layouts.E.c1]; omega)]
  exact h

/-- **An `Option<E>` read from its 24 bytes**: kept where they are. -/
theorem optE_keep {M M' : MachineState} {a : Word} {e : Word × Word} (ha : a.toNat + 24 < 2 ^ 64)
    (h : OptEAtH M a (some e))
    (hk : ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + 24 → M'.getMem y = M.getMem y) :
    OptEAtH M' a (some e) := by
  obtain ⟨h0, h1⟩ := h
  have e8 : (a + BitVec.ofNat 64 GenF.Layouts.OptionE.Some.f0).toNat = a.toNat + 8 :=
    toNat_add_ofNat (by simp only [GenF.Layouts.OptionE.Some.f0]; omega)
  refine ⟨?_, eAt_keep (by omega) h1 fun y h3 h4 => hk y (by omega) (by omega)⟩
  rw [hk _ (by rw [toNat_add_ofNat (by simp only [GenF.Layouts.OptionE.tagOffset]; omega)]; omega)
    (by rw [toNat_add_ofNat (by simp only [GenF.Layouts.OptionE.tagOffset]; omega)]
        simp only [GenF.Layouts.OptionE.tagOffset]; omega)]
  exact h0

/-- The layer's parity, `L & 1`. -/
theorem par_and (L : Nat) : BitVec.ofNat 64 L &&& 1#64 = BitVec.ofNat 64 (L % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, show (1 : Nat) % 2 ^ 64 = 1 from rfl, Nat.and_one_is_mod]
  omega

/-- `2 ^ step` from the parity (label 749), and `sumcheck`'s count `2 ^ step + 1` (label 750). -/
theorem par_step (L : Nat) : 4#64 >>> (BitVec.ofNat 64 (L % 2) &&& 63#64).toNat =
      BitVec.ofNat 64 (2 ^ layerStep L) ∧
    ((UnOp.sext Width.b4).eval (BitVec.ofNat 64 (2 ^ layerStep L) + 1#64)).toNat = (1 <<< layerStep L) + 1 := by
  rcases Nat.mod_two_eq_zero_or_one L with h | h <;> simp only [layerStep, h] <;> decide

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **A frame word off the slot** is no write of the call's. -/
theorem sc_nf {lv : List Hole} {sp' s : Word} (hs : s.toNat = (spOf R0).toNat + 0x3c0)
    (hsp : sp'.toNat ≤ (spOf R0).toNat) {x : Word} (h1 : (spOf R0).toNat ≤ x.toNat) (h2 : x.toNat < top.toNat)
    (h3 : x.toNat < s.toNat ∨ s.toNat + 40 ≤ x.toNat) :
    ¬ MayWriteH env.stackLimit env.alloc lv [] sp' (ScOut R0 s) x := fun hw => by
  have hlim := V.lim
  have hs' := V.sp_toNat
  rcases mw_cases hw with h | (⟨h4, h5⟩ | ⟨h4, h5⟩)
  · exact notStep_frame (by omega) hsp h1 h
  · simp only [GenF.Layouts.ResultVecEE.byteSize] at h5; omega
  · have := V.ta_off h4 h5; omega

/-- **A byte of one of the cut's blocks `own`** is no write of the call's. -/
theorem sc_nb {lv own : List Hole} {sp' s : Word} {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap}
    (hA : AllocAt env.alloc M g lv) (hp : lv.Perm (own ++ live0)) (hs : s.toNat = (spOf R0).toNat + 0x3c0)
    {b : Hole} (hb : b ∈ own) {x : Word} (h1 : b.addr ≤ x.toNat) (h2 : x.toNat < b.addr + b.size) :
    ¬ MayWriteH env.stackLimit env.alloc lv [] sp' (ScOut R0 s) x := fun hw => by
  have hbl : b ∈ lv := hp.symm.subset (List.mem_append_left _ hb)
  obtain ⟨c1, c2, -⟩ := allocAt_block hA hbl
  have hlay := env.layout
  have hlim := V.lim
  have hs' := V.sp_toNat
  rcases mw_cases hw with h | (⟨h4, h5⟩ | ⟨h4, h5⟩)
  · exact notStep_block hA hbl h1 h2 h
  · omega
  · exact off_own hp hA V.pre.2.1.2.2.1 h4 h5 b hb ⟨h1, h2⟩

/-- **`FrE` across the call.** -/
theorem frE_sc {lv : List Hole} {sp' s : Word} {regs' : Reg → Word} {M M' : MachineState}
    (h : FrE env live0 R0 m0 regs M) (hf : FrameW (MayWriteH env.stackLimit env.alloc lv [] sp' (ScOut R0 s)) M M')
    (hl : ∀ b ∈ live0, b ∈ lv) (hs : s.toNat = (spOf R0).toNat + 0x3c0) (hsp : sp'.toNat ≤ (spOf R0).toNat)
    (hx2 : regs' .x2 = spOf R0) : FrE env live0 R0 m0 regs' M' := by
  have hs' := V.sp_toNat
  have hwt := V.win.top_le
  refine ⟨hx2, h.frame.trans hf fun a ha => ?_, Saved.keep' h.saved (by omega) fun a h1 h2 =>
    hf a (V.sc_nf hs hsp (by omega) (by omega) (by omega))⟩
  rcases mw_cases ha with h' | (⟨h4, h5⟩ | h')
  · exact StepW.vw h' hl (by rw [V.x2]; omega)
  · have hlim := V.lim
    exact .inl ⟨by omega, by rw [V.x2]; simp only [GenF.Layouts.ResultVecEE.byteSize] at h5; omega⟩
  · exact .inr (.inr (.inr (.inr h')))

/-- **`Fr` across the call**, the proof's reference kept. -/
theorem fr_sc {lv : List Hole} {sp' s : Word} {regs' : Reg → Word} {M M' : MachineState}
    (h : Fr env live0 R0 m0 regs M) (hf : FrameW (MayWriteH env.stackLimit env.alloc lv [] sp' (ScOut R0 s)) M M')
    (hl : ∀ b ∈ live0, b ∈ lv) (hs : s.toNat = (spOf R0).toNat + 0x3c0) (hsp : sp'.toNat ≤ (spOf R0).toNat)
    (hx2 : regs' .x2 = spOf R0) (hpr : proofAddr M' (R0 .x12) = proofAddr M (R0 .x12)) :
    Fr env live0 R0 m0 regs' M' :=
  have h' := V.frE_sc h.toFrE hf hl hs hsp hx2
  ⟨h'.sp, h'.frame, h'.saved, hpr.trans h.proof⟩

/-- **`LC` across the call.** -/
theorem lc_sc {sp' s : Word} {M M' : MachineState} {bL wb : List Hole} {w : List E} {b ct : E} {vp : Word}
    {vc : Nat} {vs pt : List E} {own : List Hole} (h : LC env l R0 m0 live M bL wb w b ct vp vc vs pt)
    {g : Rv64mc.Heap.Llff.LHeap} (hA : AllocAt env.alloc M g live) (hp : live.Perm (own ++ live0))
    (ho : ∀ c ∈ lcOwn R0 M bL wb vp vc, c ∈ own) (hs : s.toNat = (spOf R0).toNat + 0x3c0)
    (hsp : sp'.toNat ≤ (spOf R0).toNat)
    (hf : FrameW (MayWriteH env.stackLimit env.alloc live [] sp' (ScOut R0 s)) M M') :
    LC env l R0 m0 live M' bL wb w b ct vp vc vs pt := by
  have hs' := V.sp_toNat
  refine V.lc_keep0 h hA hf (fun x hx _ => ?_) fun c hc x h1 h2 => V.sc_nb hA hp hs (ho c hc) h1 h2
  rcases hx with ⟨c, hc, h1, h2⟩ | ⟨h1, h2⟩
  · have := lw_lt hc
    have hall : ∀ c ∈ lwList, c < 0x1e0 := by decide
    have hcl := hall c hc
    exact V.sc_nf hs hsp (by omega) (by omega) (by omega)
  · exact V.sc_nf hs hsp (by omega) (by omega) (by omega)

end Vx

/-- **`LHeap` after an allocating call** entered at top `τ` within the cut's budget, returning with the blocks `new`
added (its `PostRel` of drift `D`): the cut owns them too, `D` more spent. -/
theorem lheap_call {own live' new : List Hole} {L n spent D τ : Nat} {g' : Rv64mc.Heap.Llff.LHeap}
    {M M' : MachineState} (hp : live.Perm (own ++ live0)) (hpre : HeapPre env.alloc live [] τ M)
    (hτ : τ + gkrP L n ≤ τ0 + gkrTop l + spent) (hA' : AllocAt env.alloc M' g' live')
    (hr : PostRel live [] τ D live') (hl : live'.Perm (new ++ live)) :
    LHeap env l live0 τ0 live' M' (own ++ new) L n (spent + D) := by
  obtain ⟨g, hA, -, hhi⟩ := hpre
  have hg : g'.list.hi ≤ τ + D := by
    have hb0 := GhostOk.bottom_le_hi hA.1 env.alloc_ok.2.1
    have e1 := hA.1.1
    have e2 := hA'.1.1
    have e3 := hA'.1.2.1
    by_cases ht : τ + D ≤ env.alloc.top
    · refine hA'.1.2.2.1.hi_le (by omega) (by omega) fun b hb => ?_
      by_cases hbl : b ∈ live
      · have := hA.1.2.2.1.stop_le_hi hbl; omega
      · exact hr.2 b hb hbl
    · have := hA'.1.2.2.1.hi_le_top; omega
  have hp' : live'.Perm (own ++ new ++ live0) := by
    refine hl.trans ((hp.append_left new).trans ?_)
    rw [← List.append_assoc]; exact List.perm_append_comm.append_right _
  exact ⟨hp', ⟨τ + D, g', hA', by simp, hg⟩, ⟨τ + D, ⟨g', hA', by simp, hg⟩, by omega⟩⟩

/-- **A layer's heap as the function's**, what the layer has spent within its `gkrP`. -/
theorem LHeap.heapAt {own : List Hole} {L n spent : Nat} (h : LHeap env l live0 τ0 live m own L n spent)
    (hB : spent ≤ gkrP L n) : HeapAt env live0 τ0 live m own (vbbP l bc) := by
  obtain ⟨τ, hτa, hτ⟩ := h.budget
  have := vbbPSplit l bc
  exact ⟨h.perm, h.allocator, ⟨τ, hτa, by omega⟩⟩

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

set_option maxHeartbeats 1000000 in
/-- **`Sc` from the call's `Ok`**, the point's capacity (`hcap`) the rounds'. -/
theorem sc_mk {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp : Word} {M1 m1 : MachineState} {g g' : Rv64mc.Heap.Llff.LHeap}
    {τ : Nat} {live' bufs : List Hole} {xs : List E} {cl : E} {ts : Model.TState} {regs' : Reg → Word}
    (h1 : Eq0 env l t bs live0 R0 m0 τ0 live regs M1 bL wb w b sh ct tc Ly vs pt ti vp vc eqp)
    (hents : ∀ k (hk : k < pt.length), OptEAtH M1 (eqp + BitVec.ofNat 64 (24 * k)) (some (Model.limbs pt[k])))
    (hcomb : M1.getMem (spOf R0 + 0xa0#64) = (Model.limbs ti.sponge.sample.1).1)
    (h78 : M1.getMem (spOf R0 + 0x78#64) = BitVec.ofNat 64 (Ly % 2))
    (hA : AllocAt env.alloc M1 g live) (hτg : g.list.hi ≤ τ)
    (hτ : τ + gkrP Ly pt.length ≤ τ0 + gkrTop l + layerSpent Ly pt.length 1)
    (hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64))) M1 m1)
    (hA' : AllocAt env.alloc m1 g' live')
    (hPR : PostRel live [] τ (allocP (GenF.Layouts.E.byteSize * pt.length)) live')
    (hlp : live'.Perm (bufs ++ live)) (hev : EVecAtH m1 (spOf R0 + 0x3c0#64) (xs.map Model.limbs) bufs)
    (hcl : EAtH m1 (spOf R0 + 0x3c0#64 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1) (Model.limbs cl))
    (htr : TranscriptAtH env m1 (R0 .x12) ts bs) (hpr : proofAddr m1 (R0 .x12) = proofAddr M1 (R0 .x12))
    (hsc : (Model.TM.sumcheck (Model.polyEvalRust vs ti.sponge.sample.1) ((1 <<< layerStep Ly) + 1)
      (pt.map some)).run { ti with sponge := ti.sponge.sample.2 } = some ((xs, cl), ts))
    (r2 : regs' .x2 = spOf R0) (r8 : regs' .x8 = R0 .x12) (r16 : regs' .x16 = m1.getMem (spOf R0 + 0x3c8#64))
    (r18 : regs' .x18 = eqp) (r22 : regs' .x22 = regs .x22) (r23 : regs' .x23 = BitVec.ofNat 64 (2 ^ layerStep Ly))
    (r24 : regs' .x24 = regs .x24) (r25 : regs' .x25 = regs .x25) (r27 : regs' .x27 = regs .x27)
    (r26 : regs' .x26 = regs .x26) (r21 : regs' .x21 = regs .x21) (r19 : regs' .x19 = regs .x19)
    (hcap : m1.getMem (spOf R0 + 0x3c0#64) = BitVec.ofNat 64 pt.length) :
    Sc env l t bs live0 R0 m0 τ0 live' regs' ((m1.setMem (spOf R0 + 0x88#64) (m1.getMem (spOf R0 + 0x3d0#64))).setMem
      (spOf R0 + 0xa8#64) (m1.getMem (spOf R0 + 0x3c0#64))) bL wb w b sh ct tc Ly vs pt ti ti.sponge.sample.1 xs cl
      ts := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := V.win.top_le
  have hlk := h1.lk
  have hn64 := h1.point_len.2
  have hp : live.Perm ((lcOwn R0 M1 bL wb vp vc ++ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length) ++ live0) :=
    hlk.heap.perm
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have hll : ∀ b ∈ live, b ∈ live' := fun b hb => hlp.symm.subset (List.mem_append_right _ hb)
  have hex : ∀ e ∈ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length, e ∈ live := fun e he =>
    hp.symm.subset (List.mem_append_left _ (List.mem_append_right _ he))
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  -- the call's frame words, the stores' words
  have kc : ∀ c, c < 0x5d0 → c + 8 ≤ 0x3c0 ∨ 0x3e8 ≤ c →
      m1.getMem (spOf R0 + BitVec.ofNat 64 c) = M1.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hc' =>
    hf _ (V.sc_nf f3c0 (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega) (by rw [V.frame_toNat hc]; omega)
      (by rw [V.frame_toNat hc, f3c0]; omega))
  generalize hm2 : (m1.setMem (spOf R0 + 0x88#64) (m1.getMem (spOf R0 + 0x3d0#64))).setMem (spOf R0 + 0xa8#64)
    (m1.getMem (spOf R0 + 0x3c0#64)) = m2
  have k2 : ∀ c, c < 0x5d0 → c ≠ 0x88 → c ≠ 0xa8 →
      m2.getMem (spOf R0 + BitVec.ofNat 64 c) = m1.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h88 ha8 => by
    rw [← hm2, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        rw [V.frame_toNat hc, V.frame_toNat (by decide)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [V.frame_toNat hc, V.frame_toNat (by decide)]; omega))]
  have kh : ∀ y : Word, y.toNat < env.alloc.top → m2.getMem y = m1.getMem y := fun y hy => by
    rw [← hm2, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [V.frame_toNat (by decide)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [V.frame_toNat (by decide)]; omega))]
  have k88 : m2.getMem (spOf R0 + 0x88#64) = m1.getMem (spOf R0 + 0x3d0#64) := by
    rw [← hm2, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [V.frame_toNat (by decide), V.frame_toNat (by decide)]; omega)), MachineState.getMem_setMem_eq]
  have ka8 : m2.getMem (spOf R0 + 0xa8#64) = m1.getMem (spOf R0 + 0x3c0#64) := by
    rw [← hm2, MachineState.getMem_setMem_eq]
  -- the point `xs`
  obtain ⟨cap, ptr, buf, ebs, hc0, hc8, hc16, hle, hcl64, hpe, hbuf, hebl, helem, hbs⟩ := hev
  have e8 : spOf R0 + 0x3c0#64 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = spOf R0 + 0x3c8#64 := by
    rw [BitVec.add_assoc]; rfl
  have e16 : spOf R0 + 0x3c0#64 + BitVec.ofNat 64 GenF.Layouts.Vec.len = spOf R0 + 0x3d0#64 := by
    rw [BitVec.add_assoc]; rfl
  have e0 : spOf R0 + 0x3c0#64 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = spOf R0 + 0x3c0#64 := by
    simp [GenF.Layouts.Vec.cap]
  rw [e0] at hc0
  rw [e8] at hc8
  rw [e16] at hc16
  have hxl : xs.length = pt.length := by
    have := TableSumcheck.sumcheck_length hsc; simpa using this
  simp only [List.length_map] at hc16 hle hebl helem
  have hcn : cap = pt.length := by
    have := congrArg BitVec.toNat (hc0.symm.trans hcap)
    simp only [BitVec.toNat_ofNat] at this
    omega
  subst hcn
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun e he => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    exact (helem k (by omega) hk).2
  have hbf : bufs = eBuf ptr pt.length := by
    rw [hbs, hfl, List.append_nil]
    rcases hbuf with ⟨h0, rfl⟩ | ⟨h0, bb, rfl, ha, hsz⟩
    · have hz : pt.length = 0 := by simp only [GenF.Layouts.E.byteSize] at h0; omega
      simp only [vBuf, hz, ↓reduceIte]
    · have hz : pt.length ≠ 0 := by simp only [GenF.Layouts.E.byteSize] at h0; omega
      simp only [vBuf, hz, ↓reduceIte, List.cons.injEq, and_true]
      cases bb; simp_all
  subst hbf
  -- `LC` and `Fr` across the call and the two stores
  have lc1 := Vx.lc_mono (V.lc_sc hlk.lc hA hp (fun c hc => List.mem_append_left _ hc) f3c0 (Nat.le_refl _) hf) hll
  have fw88 := V.fwl_c (R0 := R0) (c := 0x88) (by decide) (by decide) (by decide) (by decide)
  have fwa8 := V.fwl_c (R0 := R0) (c := 0xa8) (by decide) (by decide) (by decide) (by decide)
  have hf2 : FrameW (fun x => x = spOf R0 + 0x88#64 ∨ x = spOf R0 + 0xa8#64) m1 m2 := by
    rw [← hm2]; exact ((FrameW.refl _ _).setMem (.inl rfl)).setMem (.inr rfl)
  have hW2 : ∀ x, (x = spOf R0 + 0x88#64 ∨ x = spOf R0 + 0xa8#64) → LWr env R0 [] x := fun x hx =>
    .inr (.inl (hx.elim (fun e => e ▸ fw88) (fun e => e ▸ fwa8)))
  have eo : lcOwn R0 m1 bL wb vp vc = lcOwn R0 M1 bL wb vp vc := by
    unfold lcOwn; rw [kc 0x120 (by decide) (by decide), kc 0xc0 (by decide) (by decide)]
  have lc2 := V.lc_keep0 lc1 hA' hf2 (fun x hx _ hw => V.nw_lw hA' (ex := []) (fun e he => by simp at he) hx
    (hW2 x hw)) fun c hc x h3 h4 hw => by
      rw [eo] at hc
      obtain ⟨c1, c2, -⟩ := allocAt_block hA' (hll _ (hp.symm.subset (List.mem_append_left _
        (List.mem_append_left _ hc))))
      rcases hw with rfl | rfl <;> rw [V.frame_toNat (by decide)] at h3 h4 <;> omega
  have fr1 := V.fr_sc (regs' := regs') hlk.fr hf hl0 f3c0 (Nat.le_refl _) r2 hpr
  have fr2 : Fr env live0 R0 m0 regs' m2 := by
    rw [← hm2]; exact V.fr_store (c := 0xa8) (by decide) _ (V.fr_store (c := 0x88) (by decide) _ fr1 r2) r2
  -- the heap
  have nsf : ∀ c, c < 0x5d0 → ¬ StepW env live' (spOf R0) (spOf R0 + BitVec.ofNat 64 c) := fun c hc =>
    notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega)
  have hA2 : AllocAt env.alloc m2 g' live' := by
    rw [← hm2]; exact allocAt_store (allocAt_store hA' (nsf 0x88 (by decide))) (nsf 0xa8 (by decide))
  have hLH := lheap_call (new := eBuf ptr pt.length) hp ⟨g, hA, by simp, hτg⟩ hτ hA2 hPR hlp
  have e2 : layerSpent Ly pt.length 2 = layerSpent Ly pt.length 1 +
      sumcheckP (2 ^ layerStep Ly + 1) pt.length := by
    simp [layerSpent, layerParts]
  have hsP : allocP (GenF.Layouts.E.byteSize * pt.length) ≤ sumcheckP (2 ^ layerStep Ly + 1) pt.length := by
    unfold sumcheckP
    split
    · simp_all [allocP]
    · omega
  have hn0 : ∀ k, k < pt.length → pt.length ≠ 0 := fun k hk => by omega
  have hbE : ∀ k, k < pt.length → (⟨eqp.toNat, alignSize (24 * pt.length)⟩ : Hole) ∈
      vBuf GenF.Layouts.OptionE.byteSize eqp pt.length := fun k hk => by
    simp [vBuf, hn0 k hk, GenF.Layouts.OptionE.byteSize]
  have hle24 := le_alignSize (24 * pt.length)
  have hle16 := le_alignSize (16 * pt.length)
  have ev0 : m2.getMem (spOf R0 + 0xb0#64) = vp :=
    (k2 0xb0 (by decide) (by decide) (by decide)).trans ((kc 0xb0 (by decide) (by decide)).trans h1.vp)
  have ev8 : (m2.getMem (spOf R0 + 0xb8#64)).toNat = vc := by
    rw [k2 0xb8 (by decide) (by decide) (by decide), kc 0xb8 (by decide) (by decide)]; exact h1.vcap
  have ep : m2.getMem (spOf R0 + 0x3c8#64) = ptr := (k2 0x3c8 (by decide) (by decide) (by decide)).trans hc8
  have hbl : ∀ c ∈ eBuf ptr pt.length, c ∈ live' := fun c hc => hlp.symm.subset (List.mem_append_left _ hc)
  have hpb : pt.length ≠ 0 → ptr.toNat + alignSize (16 * pt.length) ≤ env.alloc.top ∧ ptr.toNat % 8 = 0 := by
    intro hz
    have hm : (⟨ptr.toNat, alignSize (16 * pt.length)⟩ : Hole) ∈ eBuf ptr pt.length := by simp [vBuf, hz]
    obtain ⟨-, c2, c3⟩ := allocAt_block hA' (hbl _ hm)
    exact ⟨c2, c3⟩
  have eqw : ∀ k (hk : k < pt.length), OptEAtH m2 (eqp + BitVec.ofNat 64 (24 * k)) (some (Model.limbs pt[k])) := by
    intro k hk
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (hex _ (hbE k hk))
    dsimp only at c1 c2
    have e : (eqp + BitVec.ofNat 64 (24 * k)).toNat = eqp.toNat + 24 * k := toNat_add_ofNat (by omega)
    refine optE_keep (by omega) (hents k hk) fun y h3 h4 => ?_
    rw [kh y (by omega)]
    exact hf y (V.sc_nb hA hp f3c0 (List.mem_append_right _ (hbE k hk)) (by dsimp only; omega)
      (by dsimp only; omega))
  have hxs : EsAt m2 ptr xs := by
    refine esAt_keep (M := m1) (by simp only [GenF.Layouts.E.byteSize] at hpe; omega) (fun k hk => ?_) fun y h3 h4 => ?_
    · have := (helem k hk (by omega)).1
      simpa [List.getElem_map, GenF.Layouts.E.byteSize] using this
    · have := hpb (by omega); exact kh y (by omega)
  have ecl : (m2.getMem (spOf R0 + 0x3d8#64), m2.getMem (spOf R0 + 0x3e0#64)) = Model.limbs cl := by
    obtain ⟨l0, l8⟩ := hcl
    have a0 : spOf R0 + 0x3c0#64 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1 + BitVec.ofNat 64 GenF.Layouts.E.c0 =
        spOf R0 + 0x3d8#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    have a8 : spOf R0 + 0x3c0#64 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1 + BitVec.ofNat 64 GenF.Layouts.E.c1 =
        spOf R0 + 0x3e0#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [a0] at l0
    rw [a8] at l8
    rw [k2 0x3d8 (by decide) (by decide) (by decide), k2 0x3e0 (by decide) (by decide) (by decide), l0, l8]
  obtain ⟨hpm, hal, τ', hτa, hτ'⟩ := hLH
  refine ⟨fr2, ⟨lc2.ta, r25.trans hlk.res, r27.trans hlk.la, lc2.lm, lc2.lb, lc2.beta, lc2.weights, lc2.layouts,
    ⟨r26.trans hlk.alloc, lc2.alloc8⟩, ⟨r21.trans hlk.push.1, r19.trans hlk.push.2⟩, lc2.lens, lc2.consts, lc2.ptrs,
    lc2.count, ⟨(k2 0x158 (by decide) (by decide) (by decide)).trans ((kc 0x158 (by decide) (by decide)).trans
      hlk.layer), (k2 0x78 (by decide) (by decide) (by decide)).trans ((kc 0x78 (by decide) (by decide)).trans h78)⟩,
    by rw [ev0, ev8, ← h1.values_len]; exact lc2.values, lc2.point,
    ⟨(k2 0x80 (by decide) (by decide) (by decide)).trans ((kc 0x80 (by decide) (by decide)).trans h1.e80),
      k88.trans (hc16.trans (by rw [hxl])), by rw [r18]; exact h1.eqp.2,
      by rw [r18]; exact fun c hc => hll _ (hex _ hc), by rw [r18]; exact eqw⟩,
    (k2 0xa0 (by decide) (by decide) (by decide)).trans ((kc 0xa0 (by decide) (by decide)).trans hcomb)⟩,
    r8, r22.trans (congrArg Prod.snd h1.comb),
    ⟨(k2 0x3c0 (by decide) (by decide) (by decide)).trans hcap,
      (k2 0x3d0 (by decide) (by decide) (by decide)).trans (hc16.trans (by rw [hxl])), hxl, ?_, by rw [ep]; exact hxs,
      r16.trans (k2 0x3c8 (by decide) (by decide) (by decide)).symm, ka8.trans hcap⟩,
    ecl, ⟨r23, r24.trans h1.x24⟩, ⟨?_, hal, τ', hτa, by omega⟩,
    V.tr_lk (ex := []) hA' hpm (fun e he => by simp at he) htr fr1.proof hf2 (fun x hx => .inr (.inl
      (hx.elim (fun e => e ▸ fw88) (fun e => e ▸ fwa8)))),
    h1.model, sc_run hsc⟩
  · rw [ep]
    by_cases hz : pt.length = 0
    · exact .inl ⟨hz, hz⟩
    · exact .inr ⟨hbl, Nat.le_refl _, (hpb hz).2⟩
  · have el : lOwn bL wb m2 (spOf R0) (regs' .x18) pt.length ++ eBuf (m2.getMem (spOf R0 + 0x3c8#64)) pt.length =
        lcOwn R0 M1 bL wb vp vc ++ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++ eBuf ptr pt.length := by
      simp only [lOwn, lcOwn, ev0, ev8, ep, r18, List.append_assoc, k2 0x120 (by decide) (by decide) (by decide),
        k2 0xc0 (by decide) (by decide) (by decide), kc 0x120 (by decide) (by decide),
        kc 0xc0 (by decide) (by decide)]
    rw [el]; exact hpm

set_option maxHeartbeats 1000000 in
/-- **`ErrL` at 2355 from the call's `Err`.** -/
theorem err_mk {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp : Word} {M1 m1 : MachineState} {g g' : Rv64mc.Heap.Llff.LHeap}
    {τ : Nat} {live' : List Hole} {regs' : Reg → Word}
    (h1 : Eq0 env l t bs live0 R0 m0 τ0 live regs M1 bL wb w b sh ct tc Ly vs pt ti vp vc eqp)
    (hA : AllocAt env.alloc M1 g live) (hτg : g.list.hi ≤ τ)
    (hτ : τ + gkrP Ly pt.length ≤ τ0 + gkrTop l + layerSpent Ly pt.length 1)
    (hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64))) M1 m1)
    (hA' : AllocAt env.alloc m1 g' live')
    (hPR : PostRel live [] τ (allocP (GenF.Layouts.E.byteSize * pt.length)) live') (hlp : live'.Perm live)
    (hword : ErrWordOk m1 (spOf R0 + 0x3c0#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.f0))
    (hn : (Model.TM.sumcheck (Model.polyEvalRust vs ti.sponge.sample.1) ((1 <<< layerStep Ly) + 1)
      (pt.map some)).run { ti with sponge := ti.sponge.sample.2 } = none)
    (r2 : regs' .x2 = spOf R0) (r16 : regs' .x16 = m1.getMem (spOf R0 + 0x3c8#64)) (r18 : regs' .x18 = eqp)
    (r25 : regs' .x25 = regs .x25) (r26 : regs' .x26 = regs .x26) :
    ErrL env l t live0 R0 m0 τ0 live' regs' ((m1.setMem (spOf R0 + 0x88#64) (m1.getMem (spOf R0 + 0x3d0#64))).setMem
      (spOf R0 + 0xa8#64) (m1.getMem (spOf R0 + 0x3c0#64))) bc 2355 bL wb w := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hst := env.stat_le_stack
  have hwt := V.win.top_le
  have hlk := h1.lk
  have hn64 := h1.point_len.2
  have hLy := heads_layer h1.model
  have hp : live.Perm ((lcOwn R0 M1 bL wb vp vc ++ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length) ++ live0) :=
    hlk.heap.perm
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => hp.symm.subset (List.mem_append_right _ hb)
  have hll : ∀ b ∈ live, b ∈ live' := fun b hb => hlp.symm.subset hb
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have kc : ∀ c, c < 0x5d0 → c + 8 ≤ 0x3c0 ∨ 0x3e8 ≤ c →
      m1.getMem (spOf R0 + BitVec.ofNat 64 c) = M1.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hc' =>
    hf _ (V.sc_nf f3c0 (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega) (by rw [V.frame_toNat hc]; omega)
      (by rw [V.frame_toNat hc, f3c0]; omega))
  generalize hm2 : (m1.setMem (spOf R0 + 0x88#64) (m1.getMem (spOf R0 + 0x3d0#64))).setMem (spOf R0 + 0xa8#64)
    (m1.getMem (spOf R0 + 0x3c0#64)) = m2
  have k2 : ∀ c, c < 0x5d0 → c ≠ 0x88 → c ≠ 0xa8 →
      m2.getMem (spOf R0 + BitVec.ofNat 64 c) = m1.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h88 ha8 => by
    rw [← hm2, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        rw [V.frame_toNat hc, V.frame_toNat (by decide)]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [V.frame_toNat hc, V.frame_toNat (by decide)]; omega))]
  have lc1 := Vx.lc_mono (V.lc_sc hlk.lc hA hp (fun c hc => List.mem_append_left _ hc) f3c0 (Nat.le_refl _) hf) hll
  have fw88 := V.fwl_c (R0 := R0) (c := 0x88) (by decide) (by decide) (by decide) (by decide)
  have fwa8 := V.fwl_c (R0 := R0) (c := 0xa8) (by decide) (by decide) (by decide) (by decide)
  have hf2 : FrameW (fun x => x = spOf R0 + 0x88#64 ∨ x = spOf R0 + 0xa8#64) m1 m2 := by
    rw [← hm2]; exact ((FrameW.refl _ _).setMem (.inl rfl)).setMem (.inr rfl)
  have eo : lcOwn R0 m1 bL wb vp vc = lcOwn R0 M1 bL wb vp vc := by
    unfold lcOwn; rw [kc 0x120 (by decide) (by decide), kc 0xc0 (by decide) (by decide)]
  have lc2 := V.lc_keep0 lc1 hA' hf2 (fun x hx _ hw => V.nw_lw hA' (ex := []) (fun e he => by simp at he) hx
    (.inr (.inl (hw.elim (fun e => e ▸ fw88) (fun e => e ▸ fwa8))))) fun c hc x h3 h4 hw => by
      rw [eo] at hc
      obtain ⟨c1, c2, -⟩ := allocAt_block hA' (hll _ (hp.symm.subset (List.mem_append_left _
        (List.mem_append_left _ hc))))
      rcases hw with rfl | rfl <;> rw [V.frame_toNat (by decide)] at h3 h4 <;> omega
  have frE1 := V.frE_sc (regs' := regs') hlk.fr.toFrE hf hl0 f3c0 (Nat.le_refl _) r2
  have frE2 : FrE env live0 R0 m0 regs' m2 := ⟨r2, frE1.frame.trans hf2 fun a ha => .inl (by
      rcases ha with rfl | rfl <;> rw [V.frame_toNat (by decide)] <;> rw [V.x2] <;> omega),
    Saved.keep' frE1.saved (by omega) fun a h3 h4 => hf2 a fun hw => by
      rcases hw with rfl | rfl <;> rw [V.frame_toNat (by decide)] at h3 <;> omega⟩
  have nsf : ∀ c, c < 0x5d0 → ¬ StepW env live' (spOf R0) (spOf R0 + BitVec.ofNat 64 c) := fun c hc =>
    notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega)
  have hA2 : AllocAt env.alloc m2 g' live' := by
    rw [← hm2]; exact allocAt_store (allocAt_store hA' (nsf 0x88 (by decide))) (nsf 0xa8 (by decide))
  have hLH := lheap_call (new := []) hp ⟨g, hA, by simp, hτg⟩ hτ hA2 hPR (by simpa using hlp)
  have hsP : layerSpent Ly pt.length 1 + allocP (GenF.Layouts.E.byteSize * pt.length) ≤ gkrP Ly pt.length := by
    have h2 := spent_le hLy.1 pt.length 2
    have e2 : layerSpent Ly pt.length 2 = layerSpent Ly pt.length 1 +
        sumcheckP (2 ^ layerStep Ly + 1) pt.length := by
      simp [layerSpent, layerParts]
    have : allocP (GenF.Layouts.E.byteSize * pt.length) ≤ sumcheckP (2 ^ layerStep Ly + 1) pt.length := by
      unfold sumcheckP
      split
      · simp_all [allocP]
      · omega
    omega
  have hH := hLH.heapAt (bc := bc) hsP
  have ev0 : m2.getMem (spOf R0 + 0xb0#64) = vp :=
    (k2 0xb0 (by decide) (by decide) (by decide)).trans ((kc 0xb0 (by decide) (by decide)).trans h1.vp)
  have ev8 : (m2.getMem (spOf R0 + 0xb8#64)).toNat = vc := by
    rw [k2 0xb8 (by decide) (by decide) (by decide), kc 0xb8 (by decide) (by decide)]; exact h1.vcap
  have e80 : (m2.getMem (spOf R0 + 0x80#64)).toNat = pt.length := by
    rw [k2 0x80 (by decide) (by decide) (by decide), kc 0x80 (by decide) (by decide), h1.e80, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨frE2, vbb_errL h1.model (step_none_sc hn), r26.trans hlk.alloc, lc2.layouts⟩, r25.trans hlk.res,
    lc2.alloc8, fun h => absurd h (by decide), fun h => absurd h (by decide), ⟨fun _ => ?_, fun h => absurd h
      (by decide)⟩, lc2.weights, ⟨hH.perm.trans ?_, hH.allocator, hH.budget⟩⟩
  · have a8 : spOf R0 + 0x3c0#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.f0 = spOf R0 + 0x3c8#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [a8] at hword
    rw [r16]; exact hword
  · simp only [layerErrRest, ↓reduceIte, r18, ev0, ev8, e80, lcOwn, List.append_nil, List.append_assoc,
      k2 0x120 (by decide) (by decide) (by decide), k2 0xc0 (by decide) (by decide) (by decide),
      kc 0x120 (by decide) (by decide), kc 0xc0 (by decide) (by decide)]
    refine List.Perm.append_left _ (List.Perm.append_left _ (List.perm_iff_count.2 fun a => ?_))
    simp only [List.count_append]
    omega

end Vx

set_option maxHeartbeats 1000000 in
/-- **Labels 745 to 765**: the layer's parity stored, `sumcheck(sp + 0x3c0, tr, claim, 2^step + 1, eqs)`; to `Sc`
(conditional on the point's capacity, see `a3`'s note) or `ErrL` at 2355. -/
theorem a3 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nS : Nat}
    (hSC : SumcheckC env p L.sumcheck.idx nS) (hnS : 0x5d0 + nS ≤ need) {bL wb : List Hole}
    {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E} {ti : Model.TState} {vp : Word}
    {vc : Nat} {eqp : Word}
    (h : Eqs env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp)
    (hk : ∀ live' regs' m' xs cl ts, (m'.getMem (spOf R0 + 0x3c0#64) = BitVec.ofNat 64 pt.length →
      Sc env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti ti.sponge.sample.1 xs cl ts) →
      Run p i Q ret top rest m0 1532 regs' m')
    (hx : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2355 bL wb w →
      Run p i Q ret top rest m0 4710 regs' m') :
    Run p i Q ret top rest m0 1490 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hlk := h.eq0.lk
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hlk.heap.budget
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x18 = eqp ∧
      regs .x16 = BitVec.ofNat 64 pt.length := ⟨hlk.fr.sp.trans V.sp_eq, h.eq0.eqp.1, h.x16⟩
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := hw.top_le
  have hH := h.eq0.model
  have hLy := heads_layer hH
  have hn64 := h.eq0.point_len.2
  have hperm : live.Perm ((lcOwn R0 m bL wb vp vc ++ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length) ++ live0) :=
    hlk.heap.perm
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have hex : ∀ e ∈ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length, e ∈ live := fun e he =>
    hperm.symm.subset (List.mem_append_left _ (List.mem_append_right _ he))
  have hbE : pt.length ≠ 0 → (⟨eqp.toNat, alignSize (24 * pt.length)⟩ : Hole) ∈
      vBuf GenF.Layouts.OptionE.byteSize eqp pt.length := fun hz => by
    simp [vBuf, hz, GenF.Layouts.OptionE.byteSize]
  have hle24 := le_alignSize (24 * pt.length)
  have hpre := V.pre.2.1
  have hx2 := V.x2
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have f78 := V.frame_toNat (R0 := R0) (c := 0x78) (by decide)
  have e78 : top + 18446744073709550248#64 = spOf R0 + 0x78#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e158 : top + 18446744073709550472#64 = spOf R0 + 0x158#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e160 : top + 18446744073709550480#64 = spOf R0 + 0x160#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c8 : top + 18446744073709551096#64 = spOf R0 + 0x3c8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d0 : top + 18446744073709551104#64 = spOf R0 + 0x3d0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e88 : top + 18446744073709550264#64 = spOf R0 + 0x88#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ea8 : top + 18446744073709550296#64 = spOf R0 + 0xa8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hl158 := hlk.layer
  have hta := hlk.lc.ta
  have pand := par_and Ly
  obtain ⟨ps1, ps2⟩ := par_step Ly
  -- the parity's store
  have d78 : (0x78 : Nat) ∉ lwList := by decide
  have he1 := V.eq0_store (c := 0x78) (BitVec.ofNat 64 (Ly % 2)) h.eq0 (by decide) d78 (by decide) (by decide)
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have k1 : ∀ y : Word, y.toNat < env.alloc.top →
      (m.setMem (spOf R0 + 0x78#64) (BitVec.ofNat 64 (Ly % 2))).getMem y = m.getMem y := fun y hy =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f78]; omega))
  have hents1 : ∀ k (hk : k < pt.length), OptEAtH (m.setMem (spOf R0 + 0x78#64) (BitVec.ofNat 64 (Ly % 2)))
      (eqp + BitVec.ofNat 64 (24 * k)) (some (Model.limbs pt[k])) := fun k hk => by
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (hex _ (hbE (by omega)))
    dsimp only at c1 c2
    have e : (eqp + BitVec.ofNat 64 (24 * k)).toNat = eqp.toNat + 24 * k := toNat_add_ofNat (by omega)
    exact optE_keep (by omega) (h.ents k hk) fun y h3 h4 => k1 y (by omega)
  have hcomb1 : (m.setMem (spOf R0 + 0x78#64) (BitVec.ofNat 64 (Ly % 2))).getMem (spOf R0 + 0xa0#64) =
      (Model.limbs ti.sponge.sample.1).1 := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [f78, V.frame_toNat (by decide)]; omega))]
    exact h.comb_lo
  have h78 : (m.setMem (spOf R0 + 0x78#64) (BitVec.ofNat 64 (Ly % 2))).getMem (spOf R0 + 0x78#64) =
      BitVec.ofNat 64 (Ly % 2) := MachineState.getMem_setMem_eq
  have hA1 : AllocAt env.alloc (m.setMem (spOf R0 + 0x78#64) (BitVec.ofNat 64 (Ly % 2))) g live :=
    allocAt_store hA (notStep_frame (sp := spOf R0) (sp' := spOf R0) (by omega) (Nat.le_refl _) (by rw [f78]; omega))
  have e2 : layerSpent Ly pt.length 2 = layerSpent Ly pt.length 1 + sumcheckP (2 ^ layerStep Ly + 1) pt.length := by
    simp [layerSpent, layerParts]
  have hs2 := spent_le hLy.1 pt.length 2
  have hg0 := sample_ground0 (TranscriptStep.sample_run ti)
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [1532, 4710] with [hL, hnS] using [hSC { ti with sponge := ti.sponge.sample.2 } bs
    (Model.polyEvalRust vs ti.sponge.sample.1) (pt.map some) live [] τ]
  all_goals subst hP
  all_goals simp only [e78, e158, e160, e3c0, e3c8, e3d0, e88, ea8] at *
  all_goals simp only [hl158, hta, pand, ps1, ps2] at *
  · rw [toNat_neg (k := 1488) rfl (by omega)]; have := V.stk; omega
  · exact V.static he1.lk.fr.frame
  · exact fun b hb => hl0 b (hpre.1 b hb)
  · exact he1.transcript
  · exact hpre.2.1.2.1.of_sp_le (by rw [hx2, ← V.sp_eq]; omega)
  · rw [he1.lk.fr.proof]; exact hpre.2.1.2.2.1.of_sp_le (by rw [hx2, ← V.sp_eq]; omega)
  · exact hpre.2.1.2.2.2
  · exact hpre.2.2.1.mono hl0
  · rw [he1.lk.fr.proof]; exact hpre.2.2.2.1.mono hl0
  · exact .inr (.inl ⟨.inr (by rw [f3c0]; omega), .inr (by rw [f3c0]; omega)⟩)
  · have hd := hpre.2.1.2.1
    rw [hx2] at hd
    simp only [GenF.Layouts.ResultVecEE.byteSize, GenF.Layouts.Transcript.byteSize, DstOk] at hd ⊢
    rw [f3c0]
    rcases hd with hd | hd | hd <;> omega
  · have hr := hpre.2.1.2.2.1
    rw [hx2] at hr
    rw [he1.lk.fr.proof]
    simp only [GenF.Layouts.ResultVecEE.byteSize, GenF.Layouts.Proof.byteSize, ReadOk] at hr ⊢
    rw [f3c0]
    rcases hr with hr | ⟨-, hr | hr⟩ <;> omega
  · intro b hb
    obtain ⟨c1, c2, -⟩ := allocAt_block hA1 (hl0 _ (hpre.1 b hb))
    have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; omega
    refine Or.inl ?_
    rw [e, f3c0]; omega
  · exact congrArg Prod.fst h.eq0.claim
  · exact congrArg Prod.snd h.eq0.claim
  · have := Nat.one_le_two_pow (n := layerStep Ly)
    simp only [Nat.shiftLeft_eq, Nat.one_mul]; omega
  · rw [List.length_map]
  · simp only [GenF.Layouts.OptionE.byteSize, List.length_map]
    by_cases hz : pt.length = 0
    · exact .inl (by rw [hz])
    · right
      obtain ⟨c1, c2, -⟩ := allocAt_block hA (hex _ (hbE hz))
      dsimp only at c1 c2
      have h8 := h.eq0.eqp.2
      have a1 : eqp.toNat / 8 * 8 = eqp.toNat := by omega
      have a2 : (eqp.toNat + 24 * pt.length + 7) / 8 * 8 = eqp.toNat + 24 * pt.length := by omega
      rw [a1, a2, Nat.add_sub_cancel_left]
      refine ⟨?_, .inl (by omega)⟩
      have := hw.heap (a := eqp) (w := 24 * pt.length) (by omega) (by omega)
      simpa using this
  · simp only [GenF.Layouts.OptionE.byteSize, List.length_map]
    by_cases hz : pt.length = 0
    · exact .inl (by rw [hz])
    · exact .inr (.inr ⟨_, hex _ (hbE hz), Nat.le_refl _, by dsimp only; omega⟩)
  · simp only [GenF.Layouts.OptionE.byteSize, List.length_map]
    by_cases hz : pt.length = 0
    · exact .inl (by rw [hz])
    · right
      have hn := hpre.2.1.1.nowrap
      simp only [GenF.Layouts.Transcript.byteSize] at hn ⊢
      have hbo : (⟨eqp.toNat, alignSize (24 * pt.length)⟩ : Hole) ∈
          lcOwn R0 m bL wb vp vc ++ vBuf GenF.Layouts.OptionE.byteSize eqp pt.length :=
        List.mem_append_right _ (hbE hz)
      have o1 := off_own hperm hA hpre.2.2.1 (x := R0 .x12) (Nat.le_refl _)
        (by simp only [GenF.Layouts.Transcript.byteSize]; omega) _ hbo
      by_cases hlt : (R0 .x12).toNat < eqp.toNat
      · by_cases hin : eqp.toNat < (R0 .x12).toNat + 360
        · exact absurd ⟨Nat.le_refl _, by dsimp only; omega⟩ (off_own hperm hA hpre.2.2.1 (x := eqp) (by omega)
            (by simp only [GenF.Layouts.Transcript.byteSize]; omega) _ hbo)
        · exact .inr (by omega)
      · exact .inl (by dsimp only at o1; omega)
  · exact .inr h.eq0.eqp.2
  · intro k hk
    simp only [List.length_map] at hk
    simpa [List.getElem_map, GenF.Layouts.OptionE.byteSize] using hents1 k hk
  · exact ⟨g, hA1, by simp, hτg⟩
  · intro fr st r' m' ⟨h2, hS⟩ hacc
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x14, Tactic.rf_get_x16,
      BitVec.toNat_ofNat] at hS
    refine V.hstop fr st r' m' ⟨h2, .inl ?_⟩ hacc
    rcases hS with hr | hF
    · rw [(par_step Ly).2, Nat.mod_eq_of_lt (by omega)] at hr
      refine Vx.room_layer hτ ?_ hr
      rw [Nat.one_shiftLeft]
      omega
    · exact absurd hF (not_sumcheckFail hg0)
  all_goals
    obtain ⟨g', lv', hA', hPR, hpost⟩ := hret1_16
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hPR
    have hf : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64)))
        (m.setMem (spOf R0 + 0x78#64) (BitVec.ofNat 64 (Ly % 2))) m1 := by
      rw [← V.sp_eq] at hret1_14; exact hret1_14
    have hcd' : ((m1.setMem (spOf R0 + 0x88#64) (m1.getMem (spOf R0 + 0x3d0#64))).setMem (spOf R0 + 0xa8#64)
        (m1.getMem (spOf R0 + 0x3c0#64))).code = m0.code := by
      simp only [MachineState.code_setMem]; rw [hret1_17]; simp only [MachineState.code_setMem]; exact hcd
    have hx24 := h.eq0.x24
    rcases hsc : StateT.run (Model.TM.sumcheck (Model.polyEvalRust vs ti.sponge.sample.1) (1 <<< layerStep Ly + 1)
      (List.map some pt)) { ti with sponge := ti.sponge.sample.2 } with _ | ⟨⟨xs, cl⟩, ts⟩ <;> rw [hsc] at hpost
  · exfalso
    obtain ⟨-, htag, -⟩ := hpost
    simp only [GenF.Layouts.ResultVecEE.tagOffset, BitVec.add_zero] at htag
    rw [htag, hx24] at hc
    exact hc rfl
  · obtain ⟨bufs, hlp, -, hev, hcl, htr, hpr⟩ := hpost
    have hev' : EVecAtH m1 (spOf R0 + 0x3c0#64) (xs.map Model.limbs) bufs := by
      simpa [GenF.Layouts.VecEE.f0] using hev
    refine hk lv' _ _ xs cl ts (fun hcap => ?_) hcd'
    have hcap' : m1.getMem (spOf R0 + 0x3c0#64) = BitVec.ofNat 64 pt.length := by
      rwa [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          rw [V.frame_toNat (by decide), V.frame_toNat (by decide)]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
          rw [V.frame_toNat (by decide), V.frame_toNat (by decide)]; omega))] at hcap
    exact V.sc_mk he1 hents1 hcomb1 h78 hA1 hτg hτ hf hA' hPR hlp hev' hcl htr hpr hsc
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x16 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x19 ..) hcap'
  · obtain ⟨hlp, -, hword, -⟩ := hpost
    exact hx lv' _ _ (V.err_mk he1 hA1 hτg hτ hf hA' hPR hlp hword hsc
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x16 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)) hcd'
  · exfalso
    obtain ⟨bufs, -, -, hev, -⟩ := hpost
    obtain ⟨cap, ptr, -, -, hc0, -, -, -, -, hpe, -⟩ := hev
    simp only [GenF.Layouts.VecEE.f0, GenF.Layouts.Vec.cap, BitVec.add_zero] at hc0
    rw [hc0, hx24] at hc
    have := congrArg BitVec.toNat hc
    simp only [BitVec.toNat_ofNat, GenF.Layouts.E.byteSize] at this hpe
    have : cap < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this] at *
    simp at *
    omega

/-- **Part B10** (labels 686 to 765): from `GInv` at the layer's head, the combiner sampled (`a1`), the claim and the
equalities' buffer (`a2`), the equalities written (`eq0_eqs`), the `sumcheck` call (`a3`): to `Sc` at 766, given that
the point's capacity at `sp + 0x3c0` is its length (which `SumcheckC` leaves open), or to `ErrL` at 2355. -/
theorem b10 (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD nP nA nS : Nat}
    (hD : DuplexC env p L.duplex.idx nD) (hnD : 0x5d0 + nD ≤ need)
    (hPE : Contracts.PolyEvalC env p L.polyEval.idx nP) (hnP : 0x5d0 + nP ≤ need)
    (hRA : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx nA) (hnA : 0x5d0 + nA ≤ need)
    (hSC : SumcheckC env p L.sumcheck.idx nS) (hnS : 0x5d0 + nS ≤ need) {bL wb : List Hole} {w : List E}
    {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E} {ti : Model.TState}
    (h : GInv env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti)
    (hk : ∀ live' regs' m' xs cl ts, (m'.getMem (spOf R0 + 0x3c0#64) = BitVec.ofNat 64 pt.length →
      Sc env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti ti.sponge.sample.1 xs cl ts) →
      Run p i Q ret top rest m0 1532 regs' m')
    (hx : ∀ live' regs' m', ErrL env l t live0 R0 m0 τ0 live' regs' m' bc 2355 bL wb w →
      Run p i Q ret top rest m0 4710 regs' m') :
    Run p i Q ret top rest m0 1372 regs m :=
  a1 V hD hnD h fun _ _ h1 => a2 V hPE hnP hRA hnA h1 fun _ _ _ _ h2 => eq0_eqs V h2 fun _ _ h3 =>
    a3 V hSC hnS h3 hk hx

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.b10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.b10
