/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartK

  **Part B26 of `verify_bus_balance`, what its runs keep** (wave B2): `Cl`'s facts that only memory states
  (`Clk`), carried to a memory agreeing on the frame's words off `ClW` and on `clOwn`'s blocks; `E57` and `E60` from
  them.

  ## Main definitions

  * `ClW`: the frame words B26 writes (`res` and the push blocks' spills, the slot point's header, the shares and
    the callees' results)
  * `Clk`: `Cl`'s memory facts

  ## Main results

  * `Vx.clk_move`: `Clk` at an agreeing memory
  * `Vx.e57_of`, `Vx.e60_of'`: the `Err` cuts from `Clk`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BsPartBase

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- The frame words labels 2293 to 2402 write: `sp + 0x10`, `0x18`, `0xb0`, `0xb8` and from `sp + 0x320` on. -/
def ClW (c : Nat) : Prop := c = 0x10 ∨ c = 0x18 ∨ c = 0xb0 ∨ c = 0xb8 ∨ 0x320 ≤ c

/-- **`Cl`'s facts that memory alone states**, the push blocks' pointer `pP` and the count's length `cL` given. -/
structure Clk (env : EnvH) (l : Model.LayoutRust) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole)
    (m : MachineState) (bL wb bp bm bk : List Hole) (M : Mid) (pP cL : Word) : Prop where
  ta : m.getMem (spOf R0 + 0x160#64) = R0 .x12
  alloc8 : m.getMem (spOf R0 + 0x150#64) = allocW env + 8#64
  lm : m.getMem (spOf R0 + 0x130#64) = BitVec.ofNat 64 l.logMemory
  lb : m.getMem (spOf R0 + 0x128#64) = BitVec.ofNat 64 l.logBytecode
  beta : (m.getMem (spOf R0 + 0xf8#64), m.getMem (spOf R0 + 0x100#64)) = Model.limbs M.b
  kept : Kept R0 live m wb bp M.w M.pt M.tv (vcapOf R0 m)
  memory : MemAt R0 m M.mem bm
  claims : ClaimsAt R0 live m (M.claims l) bk
  mf : m.getMem (spOf R0 + 0x1e8#64) = (Model.limbs M.mf).2
  bf : (m.getMem (spOf R0 + 0x1f0#64), m.getMem (spOf R0 + 0x1f8#64)) = Model.limbs M.bf
  blocks : BlocksIn l R0 m0 pP (m.getMem (spOf R0 + 0x38#64)) (m.getMem (spOf R0 + 0x98#64))
    (m.getMem (spOf R0 + 0x108#64)) (m.getMem (spOf R0 + 0x90#64)) cL
  values_len : m.getMem (spOf R0 + 0xf0#64) = 3#64
  layouts : LayoutsAt l (spOf R0) m bL
  pt_mem : ¬ M.pt.length < l.logMemory
  pt_bc : ¬ M.pt.length < l.logBytecode
  mem_len : ¬ M.mem.length < 2
  tv_len : M.tv.length = 3

/-- `Clk` from `Cl`. -/
theorem Cl.clk {bL wb bp bm bk : List Hole} {M : Mid} {tf : Model.TState}
    (h : Cl env l t bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk M tf) :
    Clk env l R0 m0 live m bL wb bp bm bk M (regs .x21) (regs .x22) :=
  ⟨h.hd.ta, h.hd.alloc.2, h.hd.lm, h.hd.lb, h.hd.beta, h.kept, h.memory, h.claims,
    congrArg Prod.snd h.fin.mf, h.fin.bf, h.blocks, h.values_len, h.layouts, h.pt_mem, h.pt_bc, h.mem_len,
    (fin_memRun h.model).elim fun _ hm => mem_tvlen hm⟩

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **`Clk` at a memory agreeing** on the frame's words off `ClW` and on `clOwn`'s blocks, its blocks in the new
live set; `clOwn` unchanged. -/
theorem clk_move {liveV : List Hole} {mV : MachineState} {bL wb bp bm bk : List Hole} {M : Mid} {pP cL : Word}
    (h : Clk env l R0 m0 liveV mV bL wb bp bm bk M pP cL) {g : Rv64mc.Heap.Llff.LHeap}
    (hAV : AllocAt env.alloc mV g liveV)
    (hag : Agr R0 (clOwn bL wb bp bm bk R0 mV) ClW mV m) (hlv : ∀ b ∈ clOwn bL wb bp bm bk R0 mV, b ∈ live) :
    Clk env l R0 m0 live m bL wb bp bm bk M pP cL ∧ clOwn bL wb bp bm bk R0 m = clOwn bL wb bp bm bk R0 mV := by
  have hs := V.sp_toNat
  have hwt := V.win.top_le
  have Wc : ∀ c, c < 0x5d0 → ¬ ClW c →
      m.getMem (spOf R0 + BitVec.ofNat 64 c) = mV.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc hn =>
    hag.word hc hn
  have nW : ∀ c, c < 0x320 → c ≠ 0x10 → c ≠ 0x18 → c ≠ 0xb0 → c ≠ 0xb8 → ¬ ClW c := fun c h1 h2 h3 h4 h5 hw => by
    unfold ClW at hw; omega
  have W : ∀ c, c < 0x320 → c ≠ 0x10 → c ≠ 0x18 → c ≠ 0xb0 → c ≠ 0xb8 →
      m.getMem (spOf R0 + BitVec.ofNat 64 c) = mV.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c h1 h2 h3 h4 h5 =>
    Wc c (by omega) (nW c h1 h2 h3 h4 h5)
  have hl : ∀ {bs' : List Hole}, (∀ b ∈ bs', b ∈ clOwn bL wb bp bm bk R0 mV) → BKs mV m bs' :=
    fun hb => hag.blk hb
  have h140 : m.getMem (spOf R0 + 0x140#64) = mV.getMem (spOf R0 + 0x140#64) :=
    W 0x140 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc0 : m.getMem (spOf R0 + 0xc0#64) = mV.getMem (spOf R0 + 0xc0#64) :=
    W 0xc0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have ecl : clOwn bL wb bp bm bk R0 m = clOwn bL wb bp bm bk R0 mV := by simp only [clOwn, vcapOf, h140, hc0]
  have hk : ∀ c, c + 24 ≤ 0x320 → c ≠ 0x10 → c ≠ 0x18 → c ≠ 0xb0 → c ≠ 0xb8 → c + 8 ≠ 0x10 → c + 8 ≠ 0x18 →
      c + 8 ≠ 0xb0 → c + 8 ≠ 0xb8 → c + 16 ≠ 0x10 → c + 16 ≠ 0x18 → c + 16 ≠ 0xb0 → c + 16 ≠ 0xb8 →
      HK mV m (spOf R0 + BitVec.ofNat 64 c) := fun c h0 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =>
    hag.hk (by omega) ⟨nW c (by omega) a1 a2 a3 a4, nW _ (by omega) b1 b2 b3 b4, nW _ (by omega) c1 c2 c3 c4⟩
  have r : ∀ c, c < 0x320 → c ≠ 0x10 → c ≠ 0x18 → c ≠ 0xb0 → c ≠ 0xb8 → ∀ w : Word,
      w = BitVec.ofNat 64 c → m.getMem (spOf R0 + w) = mV.getMem (spOf R0 + w) := by
    rintro c h1 h2 h3 h4 h5 w rfl; exact W c h1 h2 h3 h4 h5
  refine ⟨⟨(r 0x160 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl).trans h.ta,
    (r 0x150 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl).trans h.alloc8,
    (r 0x130 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl).trans h.lm,
    (r 0x128 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl).trans h.lb, ?_,
    ⟨⟨evec_keep h.kept.weights.1 (hk 0x2c0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hl fun b hb => by simp [clOwn, hb]),
      (r 0x2c0 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl).trans h.kept.weights.2.1, ?_⟩,
      ⟨evec_keep h.kept.point.1 (hk 0x2d8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hl fun b hb => by simp [clOwn, hb]),
      (r 0x2d8 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl).trans h.kept.point.2⟩, ?_, ?_⟩,
    ⟨evec_keep h.memory.1 (hk 0x2f0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hl fun b hb => by simp [clOwn, hb]),
      (r 0x2f0 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl).trans h.memory.2⟩,
    ⟨claims_keep h.claims.1 (hk 0x308 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        (hl fun b hb => by simp [clOwn, hb]),
      (r 0x308 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl).trans h.claims.2.1,
      fun b hb => hlv b (by simp [clOwn, hb])⟩,
    (r 0x1e8 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl).trans h.mf, ?_, ?_,
    (r 0xf0 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl).trans h.values_len, ?_,
    h.pt_mem, h.pt_bc, h.mem_len, h.tv_len⟩, ecl⟩
  · rw [r 0xf8 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl,
      r 0x100 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl]
    exact h.beta
  · rw [r 0x2c8 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl]
    exact h.kept.weights.2.2
  · rw [h140, vcapOf, hc0]
    rcases h.kept.values.1 with h0 | ⟨hin, hle, hal⟩
    · exact .inl h0
    · exact .inr ⟨fun b hb => hlv b (by simp [clOwn, vcapOf, hb]), hle, hal⟩
  · rw [h140]
    exact bufLive_esAt hAV h.kept.values.1 h.tv_len.le h.kept.values.2 (hl fun b hb => by simp [clOwn, vcapOf, hb])
  · rw [r 0x1f0 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl,
      r 0x1f8 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl]
    exact h.bf
  · rw [r 0x38 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl,
      r 0x98 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl,
      r 0x108 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl,
      r 0x90 (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl]
    exact h.blocks
  · refine LayoutsAt.keep h.layouts (by omega) fun x hx => ?_
    rcases hx with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
    · have ex : x = spOf R0 + BitVec.ofNat 64 (x.toNat - (spOf R0).toNat) := by
        apply BitVec.eq_of_toNat_eq
        rw [V.frame_toNat (by omega)]
        omega
      rw [ex]
      exact W _ (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact hag.blk (bs := bL) (fun b hb => by simp [clOwn, hb]) b hb x h1 h2

end Vx

/-- **`E57` from `Clk`**, at an `Err`: the tag in `x10`, the discriminant in `x11`, the slot in `x25`. -/
theorem e57_of {live : List Hole} {regs : Reg → Word} {m : MachineState} {bL wb bp bm bk : List Hole} {M : Mid}
    {pP cL : Word} {s : Nat} (F : FrE env live0 R0 m0 regs m)
    (hmod : (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t)
    (r25 : regs .x25 = R0 .x10) (r26 : regs .x26 = allocW env)
    (r10 : regs .x10 = BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag) (r11 : (regs .x11).toNat < errVariants)
    (hK : Clk env l R0 m0 live m bL wb bp bm bk M pP cL)
    (h : HeapAt env live0 τ0 live m (clOwn bL wb bp bm bk R0 m) s) (hs : s ≤ vbbP l bc) :
    E57 env l t live0 R0 m0 τ0 live regs m bc bL wb M.w :=
  e57_mk F hmod r25 r26 r10 r11 hK.layouts hK.alloc8 hK.kept hK.memory hK.claims h hs

/-- **`E60` from `Clk`**, the `Err` written: its tag at the slot and its discriminant a `VerifierError`. -/
theorem e60_mk {live : List Hole} {regs : Reg → Word} {m : MachineState} {bL wb bp bm bk : List Hole} {M : Mid}
    {pP cL : Word} {s : Nat} (F : FrE env live0 R0 m0 regs m)
    (hmod : (Model.verifyBusBalanceRust l bc).run t = none ∧ ¬ VerifyBusBalanceFail l bc t)
    (r26 : regs .x26 = allocW env)
    (hw : m.getMem (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.tag)
    (hwd : ErrWordOk m (R0 .x10 + BitVec.ofNat 64 GenF.Layouts.ResultBusResult.Err.f0))
    (hK : Clk env l R0 m0 live m bL wb bp bm bk M pP cL)
    (h : HeapAt env live0 τ0 live m (clOwn bL wb bp bm bk R0 m) s) (hs : s ≤ vbbP l bc) :
    E60 env l t live0 R0 m0 τ0 live regs m bc bL wb M.w := by
  have h' := clOwn_err hK.kept hK.memory hK.claims h
  obtain ⟨τ, hτa, hτ⟩ := h'.budget
  exact ⟨⟨F, hmod, r26, hK.layouts⟩, hw, hwd, hK.alloc8, hK.kept.weights, (claimsB_of hK.claims).2.1,
    ⟨h'.perm, h'.allocator, ⟨τ, hτa, by omega⟩⟩⟩

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.clk_move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.clk_move

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.e60_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.e60_mk

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.e57_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.e57_of
