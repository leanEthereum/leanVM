/-
  Rv64mc.Proof.WalkB.Total

  **`walk` never aborts, given its parts** (`totalP`): the prologue (as `WalkT.totalA`'s, to `I14aB`), then the parts
  in program order, each handing its end cuts to the next through the strengthened cuts: `s0aB`'s `I14aB`, `DefsY`'s
  `I85Y` and `I129Y`, `DefsX`'s `I138X` to `I541X`, `S8`'s `I665X` and `P66`'s `I691X`; the exits and the epilogue
  (`WalkT.ret_ok`).

  ## Main results

  * `goesB1`, `goesB2`, `i14aB_entry`, `totalP`
-/

import Rv64mc.Proof.WalkB.DefsY
import Rv64mc.Proof.WalkB.S0
import Rv64mc.Proof.WalkB.S9
import Rv64mc.Proof.WalkT.Exit

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx Mem Agree I14 I702 X201 X236 X192 X712 agree_entry getMem_setMem_top ret_ok)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {regs : Reg → Word} {m : MachineState}

/-- One end cut. -/
theorem goesB1 {pa : Nat} {Ia : Inv} (ha : Goes env p i Q ret top rest regs m pa Ia) :
    ∀ o ∈ [(pa, Ia)], Goes env p i Q ret top rest regs m o.1 o.2 := by
  simpa using ha

/-- Two end cuts. -/
theorem goesB2 {pa pb : Nat} {Ia Ib : Inv} (ha : Goes env p i Q ret top rest regs m pa Ia)
    (hb : Goes env p i Q ret top rest regs m pb Ib) :
    ∀ o ∈ [(pa, Ia), (pb, Ib)], Goes env p i Q ret top rest regs m o.1 o.2 := by
  simpa using ⟨ha, hb⟩

/-- **The prologue's state is `I14aB`** given `I14`, `NEXT` kept and the memory at or above `top` as at the entry:
    the bytecode's facts and the proof's stream kept (the bytecode and the proof's header owned by the entry). -/
theorem i14aB_entry {R : Reg → Word} {M : MachineState} (hC : Ctx env top regs m) (hCB : CtxB env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hI : I14 env ret top regs m R M)
    (hn : env.next M = env.next m)
    (hab : ∀ b : Word, top.toNat ≤ b.toNat → M.getMem b = m.getMem b) : I14aB env ret top regs m R M := by
  have hA : Agree env top m M := agree_entry hI.2.2.2.2.2 hC (by omega) hab
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := hI.2.2.2.2.2.1.1.trans hI.2.2.2.2.2.1.2.1
  have e10 := hA.word (o := 16) hC.pO (by decide)
  have e8 := hA.word (o := 8) hC.pO (by decide)
  refine ⟨⟨hI, hn, bcB_keep ⟨hCB.bc, hCB.pos⟩ hC.bc hA hnx (by omega), ?_⟩, hab⟩
  rw [show (0x10#64 : Word) = BitVec.ofNat 64 16 from rfl, e10, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, e8]
  rcases hCB.st with h | h
  · exact .inl h
  · right
    unfold Placed at h ⊢
    rw [hn]
    exact h

/-- **`walk` never aborts**, given its parts (the strengthened cuts from `I14aB` on). -/
theorem totalP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need)
    (h0 : S0aB env p i need) (h1 : S1B env p i need) (h45 : P45Y env p i need) (h2 : S2Y env p i need)
    (h48 : P48Y env p i need) (h3 : S3X env p i need) (h4 : S4X env p i need) (h5 : S5X env p i need)
    (h6 : S6X env p i need) (h7 : S7X env p i need)
    (h8 : PartB env p i need 1322 I661B [(1330, I665X), (384, X192)])
    (h9 : PartB env p i need 1330 I665X [(1382, I691X), (384, X192)])
    (h66 : PartB env p i need 1382 I691X [(1404, I702), (1424, X712)]) (h10 : S10B env p i need)
    (e712 : E712B env p i need) (e192 : E192B env p i need) (e236 : E236B env p i need) :
    specB env p i need := by
  rv_autoT hp stop [28] with [(by omega : env.stackLimit.toNat + 1264 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ hpre_6
  have hCB : CtxB env top regs m := hpre_2 ▸ hpre_7
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have g201 := ret_ok env p i L hp hk hpre_3 hn hpre_8 hpre_9
  have g236 := e236 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB1 g201)
  have g192 := e192 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB1 g236)
  have g712 := e712 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB1 g192)
  have g702 := h10 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB1 g712)
  have g691 := h66 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB2 g702 g712)
  have g665 := h9 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB2 g691 g192)
  have g661 := h8 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB2 g665 g192)
  have g541 := h7 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB2 g661 g192)
  have g524 := h6 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB2 g541 g192)
  have g285 := h5 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB2 g524 g192)
  have g252 := h4 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB2 g285 g192)
  have g138 := h3 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB2 g252 g192)
  have g129 := h48 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB2 g138 g236)
  have g85 := h2 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB2 g129 g236)
  have g73 := h45 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB2 g85 g201)
  have g23 := h1 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB2 g73 g201)
  have g14 := h0 hpre_3 hpre_8 hpre_9 hpre_2 hC hCB (goesB1 g23)
  refine g14 _ _ (i14aB_entry hC hCB hlim hpre_8 ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ ?_ ?_)
  clear g14 g23 g73 g85 g129 g138 g252 g285 g524 g541 g661 g665 g691 g702 g712 g192 g236 g201 h0 h1 h45 h2 h48 h3
    h4 h5 h6 h7 h8 h9 h66 h10 e712 e192 e236 hk hstop
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · have ht : env.stackLimit.toNat ≤ top.toNat - 1264 := by omega
    simp (disch := (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only [Env.next_setMem_stack]
  · intro b hb
    have ht : 1264 ≤ top.toNat := by omega
    simp (disch := first | exact ht | exact hb | decide) only [getMem_setMem_top]

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.totalP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.totalP
