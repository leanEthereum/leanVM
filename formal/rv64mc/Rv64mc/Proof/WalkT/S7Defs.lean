/-
  Rv64mc.Proof.WalkT.S7Defs

  The cuts inside the part `S7` of `walk` (template labels 541 to 661) and what keeps their objects. `S7` as
  `Cuts.lean` types it is not provable: when the outputs' claim is `None` (label 559) the column claims' count at
  `I661` is the word at `sp + 0x3d8`, and `I661` asks `Away` of the claims' buffer unconditionally, which fails for an
  empty vector of capacity `0` whose dangling pointer lies inside the stack claims' header; and the push (labels 577
  to 582) stores into the claims' buffer, which keeps `walk`'s frame (`Mem`) only if that buffer was allocated since
  `walk`'s entry, and keeps the `Layout` and the bus forms only if it is apart from their buffers; `I541` says
  neither. `I541a` adds both: the count is not `0` (it is two more than the bus claims' count) and the buffer was
  allocated after the `Layout` and `W3`'s objects, themselves at or after the entry (`FreshC`); `S7a` is `S7` from
  `I541a`.

  The inner cuts: `J559` (after the keccak result's words are stored, before the outputs' branch), `J569` (before the
  push), `J585` (before `ring_switch` (61)), `J606` (before `committed` (57)), `J632` (before the box).

  ## Main definitions

  * `FreshC`, `I541a`, `S7a`, `R7`, `J559`, `J569`, `J585`, `J606`, `J632`

  ## Main results

  * `rd_ne`, `rd_eq`, `FreshC.keep`, `FreshC.reloc`, `FreshC.r7`, `R7.keep`, `st7`, `mem_out`, `x192_out`
-/

import Rv64mc.Proof.WalkT.S4Keep

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Bus.GkrT (VecOk)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The column claims' buffer at `q` allocated after the frame objects `R7` reads and the proof's openings**: some
    memory `M0` (at or after `walk`'s entry `m`) with the `Layout`, `W3` and the openings, `NEXT` at `M0` at most `q`
    and at most `NEXT` now, and the memory now agreeing with `M0` below that `NEXT`, at and above `top`, and on the
    frame words of the `Layout` and of `W3`. -/
def FreshC (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) (q : Word) : Prop :=
  ∃ M0 : MachineState, (env.next m).toNat ≤ (env.next M0).toNat ∧ (env.next M0).toNat ≤ q.toNat ∧
    (env.next M0).toNat ≤ (env.next M).toNat ∧ LayS env top regs M0 ∧ W3 env top M0 ∧
    OpeningsT env M0 (regs .x13) ∧
    (∀ b : Word, b.toNat < (env.next M0).toNat → M.getMem b = M0.getMem b) ∧
    (∀ b : Word, top.toNat ≤ b.toNat → M.getMem b = M0.getMem b) ∧
    ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1128) ∨
      (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) → M.getMem b = M0.getMem b

/-- `I541`, the column claims' count (the word at `sp + 0x3d8`) not `0`, and their buffer (pointer at `sp + 0x3d0`)
    allocated after the frame objects `R7` reads (`FreshC`). -/
def I541a : Inv := fun env ret top regs m R M =>
  I541 env ret top regs m R M ∧ M.getMem (top + 18446744073709551336#64) ≠ 0#64 ∧
    FreshC env top regs m M (M.getMem (top + 18446744073709551328#64))

/-- **`S7` from `I541a`**: the outputs' claim pushed, `ring_switch` (61), the placed ring claim boxed, the iterator. -/
def S7a (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 1082 I541a [(1322, I661), (384, X192)]

/-- The frame objects every inner cut keeps besides `K`: the `Layout`, `W3`, the column claims' vector at
    `sp + 0x3c8` (capacity and pointer words) with `l` claims. -/
def R7 (env : Env) (top : Word) (regs : Reg → Word) (M : MachineState) (l : Word) : Prop :=
  LayS env top regs M ∧ W3 env top M ∧
    ClaimsV env M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64)) l

/-- Label 559 (pc 1118), the keccak result's words stored: the claims' count in `s6`, not `0`, two more than the word
    at `sp + 0x70`, their buffer `FreshC`; `a4 = -1`; the point's header copied to `sp + 0x440`; the slices (`a2`,
    `a3`) of some capacity;
    unless `None`, the outputs' point (capacity `s9`, pointer and length at `sp + 0x430`, `0x438`). -/
def J559 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R7 env top regs M (R .x22) ∧ R .x22 ≠ 0#64 ∧
    FreshC env top regs m M (M.getMem (top + 18446744073709551328#64)) ∧
    R .x22 = M.getMem (top + 18446744073709550464#64) + 2#64 ∧ R .x14 = 18446744073709551615#64 ∧
    VecOk env M (M.getMem (top + 18446744073709551440#64)) (M.getMem (top + 18446744073709551448#64))
      (M.getMem (top + 18446744073709551456#64)) ∧
    (∃ c, VecOk env M c (R .x12) (R .x13)) ∧
    (R .x25 ≠ 18446744073709551615#64 →
      VecOk env M (R .x25) (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)))

/-- Label 569 (pc 1138), before the push: as `J559` with the count below the capacity and the outputs' point. -/
def J569 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R7 env top regs M (R .x22) ∧
    (R .x22).toNat < (M.getMem (top + 18446744073709551320#64)).toNat ∧
    FreshC env top regs m M (M.getMem (top + 18446744073709551328#64)) ∧
    R .x22 = M.getMem (top + 18446744073709550464#64) + 2#64 ∧
    VecOk env M (M.getMem (top + 18446744073709551440#64)) (M.getMem (top + 18446744073709551448#64))
      (M.getMem (top + 18446744073709551456#64)) ∧
    (∃ c, VecOk env M c (R .x12) (R .x13)) ∧
    VecOk env M (R .x25) (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64))

/-- Label 585 (pc 1170), before `ring_switch`: the claims' count in `s6`, not `0`; the point's header at `sp + 0x440`;
    the slices of some capacity. -/
def J585 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R7 env top regs M (R .x22) ∧ R .x22 ≠ 0#64 ∧
    VecOk env M (M.getMem (top + 18446744073709551440#64)) (M.getMem (top + 18446744073709551448#64))
      (M.getMem (top + 18446744073709551456#64)) ∧
    ∃ c, VecOk env M c (R .x12) (R .x13)

/-- Label 606 (pc 1212), before `committed`: the placements' slice (`a1`, `a2`) none or in a window and aligned; the
    ring weight's two vectors (capacity `s8`, words at `sp + 0x420`, `0x428`; capacity `s9`, words at `sp + 0x410`,
    `0x418`). -/
def J606 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R7 env top regs M (R .x22) ∧ R .x22 ≠ 0#64 ∧
    ((R .x12).toNat = 0 ∨ (InWin env (R .x11) (24 * (R .x12).toNat) ∧ (R .x11).toNat % 8 = 0)) ∧
    VecOk env M (R .x24) (M.getMem (top + 18446744073709551408#64)) (M.getMem (top + 18446744073709551416#64)) ∧
    VecOk env M (R .x25) (M.getMem (top + 18446744073709551392#64)) (M.getMem (top + 18446744073709551400#64))

/-- Label 632 (pc 1264), before `Box::new_uninit`: as `J606` but the placements. -/
def J632 : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R7 env top regs M (R .x22) ∧ R .x22 ≠ 0#64 ∧
    VecOk env M (R .x24) (M.getMem (top + 18446744073709551408#64)) (M.getMem (top + 18446744073709551416#64)) ∧
    VecOk env M (R .x25) (M.getMem (top + 18446744073709551392#64)) (M.getMem (top + 18446744073709551400#64))

variable {env : Env} {M X : MachineState}

/-- A frame word read past a store at another offset from the same base. -/
theorem rd_ne {t c1 c2 v : Word} (h : c2 ≠ c1) : (M.setMem (t + c1) v).getMem (t + c2) = M.getMem (t + c2) :=
  MachineState.getMem_setMem_ne fun e => h (by simpa using e)

/-- A frame word read at the offset just stored. -/
theorem rd_eq {t c1 c2 v : Word} (h : c2 = c1) : (M.setMem (t + c1) v).getMem (t + c2) = v := by
  subst h; exact MachineState.getMem_setMem_eq

/-- **`R7` kept** by a memory agreeing below `NEXT` and on the frame words it reads, `NEXT` no lower. -/
theorem R7.keep {top l : Word} {regs : Reg → Word} (h : R7 env top regs M l)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hw : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1128) ∨
      (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) ∨
      (top.toNat - 296 ≤ b.toNat ∧ b.toNat < top.toNat - 272) → X.getMem b = M.getMem b) :
    R7 env top regs X l := by
  have hl := env.layout
  obtain ⟨hL, h3, hC⟩ := h
  have k1 := hw (top + 18446744073709551320#64) (.inr (.inr ⟨by tn, by tn⟩))
  have k2 := hw (top + 18446744073709551328#64) (.inr (.inr ⟨by tn, by tn⟩))
  unfold R7
  rw [k1, k2]
  exact ⟨layS_keep_b hL hlim hn hk fun b h1 h2 => hw b (.inr (.inl ⟨h1, h2⟩)),
    w3_keep_b h3 hlim hn hk fun b h1 h2 => hw b (.inl ⟨h1, h2⟩), claimsV_keep_b hC hn hk⟩

/-- **`FreshC` kept** by a memory agreeing below `NEXT`, at and above `top` and on the frame words of the `Layout`
    and `W3`, `NEXT` no lower. -/
theorem FreshC.keep {top q : Word} {regs : Reg → Word} {m : MachineState} (h : FreshC env top regs m M q)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (ht : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b)
    (hw : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1128) ∨
      (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) → X.getMem b = M.getMem b) :
    FreshC env top regs m X q := by
  obtain ⟨M0, h1, h2, h3, hL, h3', hO, hb, htp, hf⟩ := h
  exact ⟨M0, h1, h2, by omega, hL, h3', hO, fun b h' => (hk b (by omega)).trans (hb b h'),
    fun b h' => (ht b h').trans (htp b h'), fun b h' => (hw b h').trans (hf b h')⟩

/-- `FreshC` of a buffer allocated later. -/
theorem FreshC.reloc {top q q' : Word} {regs : Reg → Word} {m : MachineState} (h : FreshC env top regs m M q)
    (hq : (env.next M).toNat ≤ q'.toNat) : FreshC env top regs m M q' := by
  obtain ⟨M0, h1, -, h3, hL, h3', hO, hb, htp, hf⟩ := h
  exact ⟨M0, h1, by omega, h3, hL, h3', hO, hb, htp, hf⟩

/-- **The `Layout` and `W3` from `FreshC`**, at a memory agreeing with `M0` as it says. -/
theorem FreshC.r7 {top q : Word} {regs : Reg → Word} {m : MachineState} (h : FreshC env top regs m M q)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) : LayS env top regs M ∧ W3 env top M := by
  obtain ⟨M0, -, -, h3, hL, h3', -, hb, -, hf⟩ := h
  exact ⟨layS_keep_b hL hlim h3 hb fun b h1 h2 => hf b (.inr ⟨h1, h2⟩),
    w3_keep_b h3' hlim h3 hb fun b h1 h2 => hf b (.inl ⟨h1, h2⟩)⟩

/-- **The frame objects across a store** into `walk`'s frame below the saved slots, apart from the transcript and the
    words `R7` reads. -/
theorem st7 {ret top l a v : Word} {regs : Reg → Word} {m : MachineState} (hB : BaseM env ret top regs m M)
    (hO : OpeningsT env M (regs .x13)) (hR : R7 env top regs M l) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hlo : top.toNat - 1264 ≤ a.toNat)
    (hhi : a.toNat + 112 ≤ top.toNat) (htr : a.toNat + 8 ≤ top.toNat - 1112 ∨ top.toNat - 752 ≤ a.toNat)
    (hr : a.toNat + 8 ≤ top.toNat - 1184 ∨ (top.toNat - 1128 ≤ a.toNat ∧ a.toNat + 8 ≤ top.toNat - 752) ∨
      (top.toNat - 560 ≤ a.toNat ∧ a.toNat + 8 ≤ top.toNat - 296) ∨ top.toNat - 272 ≤ a.toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ OpeningsT env (M.setMem a v) (regs .x13) ∧
      R7 env top regs (M.setMem a v) l ∧ env.next (M.setMem a v) = env.next M := by
  obtain ⟨hB', hO', hn⟩ := base_st_b hB hO hC hlim hlo hhi htr
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hl := env.layout
  have ne : ∀ b : Word, b.toNat ≠ a.toNat → (M.setMem a v).getMem b = M.getMem b :=
    fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  refine ⟨hB', hO', hR.keep hlim (by rw [hn]) (fun b hb => ne b (by omega)) fun b hb => ne b ?_, hn⟩
  rcases hb with h | h | h <;> omega

/-- **A store into the result keeps `Mem`.** -/
theorem mem_out {ret top a v : Word} {regs : Reg → Word} {m : MachineState} (h : Mem env ret top regs m M)
    (ho : Out regs m a) (ha : top.toNat ≤ a.toNat) (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) :
    Mem env ret top regs m (M.setMem a v) := by
  have hlay := env.layout
  have hne : a ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
  refine ⟨Tactic.frame_out h.1 ho hne, by rw [MachineState.code_setMem]; exact h.2.1,
    Tactic.static_store h.2.2.1 (by omega), h.2.2.2.keep (K := 104) (by omega) (fun x h1 h2 => ?_) slots⟩
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **The exit to `X192`** after three stores into the result's first three words, from `BaseM`, `LayS`, `W3`. -/
theorem x192_out {ret top v0 v1 v2 : Word} {regs : Reg → Word} {m : MachineState} {R : Reg → Word}
    (hB : BaseM env ret top regs m M) (hL : LayS env top regs M) (h3 : W3 env top M) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (h2 : R .x2 = sp top) :
    X192 env ret top regs m R
      (((M.setMem (regs .x10) v0).setMem (regs .x10 + 8#64) v1).setMem (regs .x10 + 16#64) v2) := by
  have hl := env.layout
  have hw := hC.wS
  simp only [Layouts.ResultSummary.byteSize] at hw
  have hlt := hw.lt
  have hS := hC.hS
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have o : ∀ k, k < 80 → ∀ b : Word, b.toNat = (regs .x10).toNat + k → Out regs m b := fun k hk b hb => by
    unfold Out InRange; simp only [Layouts.ResultSummary.byteSize]; omega
  have hM := mem_out (v := v2) (mem_out (v := v1) (mem_out (v := v0) hB.1 (o 0 (by omega) _ rfl) hS (by omega))
    (o 8 (by omega) _ e8) (by omega) (by omega)) (o 16 (by omega) _ e16) (by omega) (by omega)
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have ne : ∀ b : Word, b.toNat + 8 ≤ top.toNat →
      (((M.setMem (regs .x10) v0).setMem (regs .x10 + 8#64) v1).setMem (regs .x10 + 16#64) v2).getMem b =
        M.getMem b := fun b hb => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hn : env.next (((M.setMem (regs .x10) v0).setMem (regs .x10 + 8#64) v1).setMem (regs .x10 + 16#64) v2) =
      env.next M := by
    rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), Tactic.next_setMem (Tactic.ne_of_toNat (by omega)),
      Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]
  obtain ⟨⟨lm, hLay⟩, -⟩ := hL
  have ea : (top + 18446744073709550864#64).toNat = top.toNat - 752 := by tn
  refine ⟨⟨⟨h2, hM⟩, lm, hLay.keep (by rw [hn]) (fun b hb => ne b (by omega)) (fun b h1 h2 => ne b (by omega))
    (by omega)⟩, ?_⟩
  rw [ne _ (by tn), ne _ (by tn)]
  exact h3.2.2.2.2.mono (by rw [hn])

end Rv64mc.Proof.WalkT
