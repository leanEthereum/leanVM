/-
  Rv64mcFaithful.ProofF.Main.PCommon

  **What `main`'s parts share**: the frame's numbers from `Fx` (`sp = top - 0x1a0`, the cuts' slots `Cut.sl` as
  offsets from `V.sp`), the write set of a run between cuts (`MW`: the stack below the callee-saved area, the
  allocator's static and the heap), and what such a run keeps: the frame `Fr` (`Ok.fr_keep`), the heap `HeapM` where
  the run writes only outside the heap or inside the blocks it names (`HeapM.keep`), the bytecode and the public input
  at `0x58` and `0x98` (`Ok.hd_keep`). The input's words as the reader loads them (`Ok.input`).

  ## Main definitions

  * `MW`

  ## Main results

  * `Ok.frn`, `Ok.sl_toNat`, `Ok.sl_ne`, `Ok.align_sl`, `Ok.win`, `Ok.img`
  * `Ok.input`, `inputAddr_add`, `drop_cons`, `toNat_add_lit`, `ofNat_inj`
  * `Ok.fr_keep`, `HeapM.keep`, `Ok.hd_keep`
-/

import Rv64mcFaithful.ProofF.Main.Parts
import Rv64mcFaithful.ProofF.Walk.PCommon
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.ProofF.Shared LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile Rv64mc.MainDecode
open Rv64mc.ProofF.Main.Cut
open Rv64mc.GenF.Main (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-! ## The frame's numbers -/

theorem Ok.frn (hO : Ok V L need) : V.sp.toNat + 0x1a0 = V.top.toNat ∧
    V.env.stackLimit.toNat + need ≤ V.top.toNat ∧ 36688 ≤ need ∧ V.top.toNat ≤ 0xc0000000 ∧
    0xa0000000 ≤ V.env.stackLimit.toNat :=
  ⟨hO.fx.spN, hO.fx.stk, hO.fx.needLe, hO.fx.win.top_le, hO.fx.win.stackLimit_ge⟩

/-- The environment's facts as numbers. -/
theorem Ok.win (hO : Ok V L need) : WinFacts V.env V.top := hO.fx.win.winFacts

/-- The image's allocator as numbers. -/
theorem Ok.img (hO : Ok V L need) : ImgFacts V.env.alloc := imgFacts hO.fx.hae

theorem Ok.sl_toNat (hO : Ok V L need) {o : Nat} (ho : o < 0x1a0) :
    (Cut.sl V.R0 o).toNat = V.sp.toNat + o := by
  have := hO.frn; exact toNat_add_ofNat (a := V.sp) (by omega)

theorem Ok.sl_ne (hO : Ok V L need) {o o' : Nat} (ho : o < 0x1a0) (ho' : o' < 0x1a0) (h : o ≠ o') :
    Cut.sl V.R0 o ≠ Cut.sl V.R0 o' := fun he => h (by
  have := congrArg BitVec.toNat he
  rwa [hO.sl_toNat ho, hO.sl_toNat ho', Nat.add_left_cancel_iff] at this)

/-- `sp` is 16-aligned. -/
theorem Ok.sp_al (hO : Ok V L need) : V.sp.toNat % 16 = 0 := by
  have := hO.frn; have := hO.fx.al; omega

/-- An 8-aligned frame slot is its own doubleword. -/
theorem Ok.align_sl (hO : Ok V L need) {o : Nat} (ho : o < 0x1a0) (ha : o % 8 = 0) :
    alignToDword (Cut.sl V.R0 o) = Cut.sl V.R0 o := by
  have := hO.sp_al
  apply BitVec.eq_of_toNat_eq
  rw [toNat_alignToDword, hO.sl_toNat ho]; omega

/-! ## The input -/

theorem inputAddr_add (i j : Nat) :
    inputBase + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * j) = inputBase + BitVec.ofNat 64 (8 * (i + j)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- A word plus a literal `c = 2^64 - k`, as a subtraction of `k`. -/
theorem toNat_add_lit {t c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ t.toNat) :
    (t + c).toNat = t.toNat - k := by
  rw [BitVec.toNat_add]; have := t.isLt; omega

/-- Two small numbers with equal words are equal. -/
theorem ofNat_inj {n c : Nat} (hn : n < 2 ^ 64) (hc : c < 2 ^ 64) (h : BitVec.ofNat 64 n = BitVec.ofNat 64 c) :
    n = c := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hc] at this

theorem drop_cons {α : Type} {l : List α} {i : Nat} (h : i < l.length) : l.drop i = l[i] :: l.drop (i + 1) :=
  List.drop_eq_getElem_cons h

/-- **The input's word `i`** at its address, in a window and 8-aligned. -/
theorem Ok.input (hO : Ok V L need) {regs : Reg → Word} {m : MachineState}
    (h : Fr V.env V.words V.R0 V.m0 regs m) {i : Nat} (hi : i < V.words.length) :
    m.getMem (inputBase + BitVec.ofNat 64 (8 * i)) = V.words[i] ∧
      (inputBase + BitVec.ofNat 64 (8 * i)).toNat = 0x10000000 + 8 * i ∧
      inWindow (inputBase + BitVec.ofNat 64 (8 * i)) 8 = true := by
  have hc := hO.fx.pre.2.1
  unfold inputCapacity at hc
  have e : (inputBase + BitVec.ofNat 64 (8 * i)).toNat = 0x10000000 + 8 * i := by
    rw [toNat_add_ofNat (by unfold inputBase; simp; omega)]; rfl
  exact ⟨h.input i hi, e, inWindow_iff.2 (.inl ⟨by omega, by omega⟩)⟩

/-! ## A run's write set, and what it keeps -/

/-- **What a run between cuts may write**: the stack below the callee-saved area, the allocator's static, the heap.
-/
def MW (V : Ent) (a : Word) : Prop :=
  (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x138) ∨
    (V.env.alloc.heap ≤ a.toNat ∧ a.toNat < V.env.alloc.heap + V.env.alloc.statSize) ∨
    (V.env.alloc.bottom ≤ a.toNat ∧ a.toNat < V.env.alloc.top)

/-- **The frame kept** by a run writing inside `MW` that keeps the code, `sp` and `s4`. -/
theorem Ok.fr_keep (hO : Ok V L need) {regs regs' : Reg → Word} {m m' : MachineState}
    (h : Fr V.env V.words V.R0 V.m0 regs m) (hf : FrameW (MW V) m m') (hc : m'.code = m.code)
    (h2 : regs' .x2 = regs .x2) (h20 : regs' .x20 = regs .x20) : Fr V.env V.words V.R0 V.m0 regs' m' := by
  have hw := hO.win
  have hfr := hO.frn
  have hr0 := hO.fx.r0sp
  have hi := hO.img
  unfold WinFacts at hw
  unfold ImgFacts at hi
  have hkS : ∀ o, 0x138 ≤ o → o < 0x1a0 → m'.getMem (Cut.sl V.R0 o) = m.getMem (Cut.sl V.R0 o) := fun o h1 h2 =>
    hf _ fun hm => by unfold MW at hm; rw [hO.sl_toNat h2] at hm; omega
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := h.saved
  refine ⟨h.pre, h.len, h.image, h2.trans h.sp, h.frame.trans hf fun a ha => ?_,
    EnvH.static_frameW h.static hf fun a ha => ?_, hc.trans h.code,
    ⟨(hkS _ (by decide) (by decide)).trans s1, (hkS _ (by decide) (by decide)).trans s2,
      (hkS _ (by decide) (by decide)).trans s3, (hkS _ (by decide) (by decide)).trans s4,
      (hkS _ (by decide) (by decide)).trans s5, (hkS _ (by decide) (by decide)).trans s6,
      (hkS _ (by decide) (by decide)).trans s7, (hkS _ (by decide) (by decide)).trans s8,
      (hkS _ (by decide) (by decide)).trans s9, (hkS _ (by decide) (by decide)).trans s10,
      (hkS _ (by decide) (by decide)).trans s11, (hkS _ (by decide) (by decide)).trans s12,
      (hkS _ (by decide) (by decide)).trans s13⟩, fun i hi' => ?_, h20.trans h.alloc⟩
  · unfold HeapW MayWriteH
    unfold MW at ha
    rw [hr0]
    rcases ha with ha | ha | ha
    · exact .inl ⟨ha.1, by omega⟩
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ⟨ha.1, ha.2, by simp [Prot]⟩))
  · unfold MW at ha; omega
  · have hc := hO.fx.pre.2.1
    unfold inputCapacity at hc
    obtain ⟨-, e, -⟩ := hO.input h hi'
    rw [hf _ fun hm => by unfold MW at hm; rw [e] at hm; omega]
    exact h.input i hi'

/-- **The heap kept** by a run writing only outside the heap and the allocator's static, or inside a block it names.
-/
theorem HeapM.keep {env : EnvH} {live own : List Hole} {S : Nat} {m m' : MachineState} {W : Word → Prop}
    (h : HeapM env live m own S) (hf : FrameW W m m')
    (hW : ∀ a, W a → (a.toNat < env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ a.toNat) ∧
      ((a.toNat < env.alloc.bottom ∨ env.alloc.top ≤ a.toNat) ∨ ∃ b ∈ own, b.Mem a.toNat)) :
    HeapM env live m' own S := by
  obtain ⟨hp, hh, hn, τ, ⟨g, hA, hown, hτ⟩, hb⟩ := h
  refine ⟨hp, hh, hn, τ, ⟨g, allocAt_frame hA hf fun a ha => ?_, hown, hτ⟩, hb⟩
  obtain ⟨hs, hx | ⟨b, hb', hm⟩⟩ := hW a ha
  · exact keepA_out hA.1 ⟨hs, hx⟩
  · exact keepA_live hA.1 hs (hp.mem_iff.2 hb') hm

/-- **The bytecode and the public input kept** by a run writing inside `MW`, outside their slots (`0x58` to `0xb8`)
and the bytecode's blocks. -/
theorem Ok.hd_keep (hO : Ok V L need) {regs regs' : Reg → Word} {m m' : MachineState} {bc : List K}
    {pi : Digest} {b : Model.BytecodeRust} {bbs : List Hole} {W : Word → Prop}
    (h : Hd V.env V.words V.R0 V.m0 regs m bc pi b bbs) (hbb : ∀ x ∈ bbs, InHeapB V.env x) (hf : FrameW W m m')
    (hW : ∀ a, W a → MW V a ∧ ¬ (V.sp.toNat + 0x58 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0xb8) ∧
      ∀ x ∈ bbs, ¬ x.Mem a.toNat) (hc : m'.code = m.code)
    (h2 : regs' .x2 = regs .x2) (h20 : regs' .x20 = regs .x20) : Hd V.env V.words V.R0 V.m0 regs' m' bc pi b bbs := by
  have hfr := hO.frn
  have hw := hO.win
  unfold WinFacts at hw
  have e58 := hO.sl_toNat (o := 0x58) (by decide)
  have e98 := hO.sl_toNat (o := 0x98) (by decide)
  obtain ⟨hfr0, ⟨hnew, hbc⟩, hpi⟩ := h
  refine ⟨hO.fr_keep hfr0 (hf.mono fun a ha => (hW a ha).1) hc h2 h20, ⟨hnew, ?_⟩, ?_⟩
  · refine Rv64mc.ProofF.Walk.bytecode_keep hbc (by omega)
      (fun x hx => by have := hbb x hx; unfold InHeapB at this; omega) fun y hy => hf y fun hy' => ?_
    obtain ⟨-, h1, h3⟩ := hW y hy'
    rcases hy with hy | ⟨x, hx, hm⟩
    · exact h1 (by omega)
    · exact h3 x hx hm
  · unfold PiAt
    refine Rv64mc.Proof.Transcript.digest_keep hpi fun y hy1 hy2 => hf y fun hy' => (hW y hy').2.1 ?_
    rw [hO.align_sl (by decide) (by decide), e98] at hy1
    rw [e98] at hy2
    omega

/-! ## The stops -/

/-- **An input stop**: `a0 = 2` on an input that does not decode. -/
theorem Ok.stop_input (hO : Ok V L need) (hd : decodeInput V.words = none) {fr : Frame} {st : List Frame}
    {r' : Reg → Word} {m' : MachineState} (h10 : r' .x10 = 2)
    (hacc : rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩) : V.Q ⟨fr :: st, r', m'⟩ :=
  hO.hstop fr st r' m' (.inl (.inr ⟨h10, (exhausted_or_leftOver_iff _).2 hd⟩)) hacc

/-- **A heap stop**: `a0 = 2` without room for `decodeP` above the fresh heap. -/
theorem Ok.stop_heap (hO : Ok V L need) (hr : ¬ Room V.env.alloc V.env.alloc.bottom (decodeP V.words))
    {fr : Frame} {st : List Frame} {r' : Reg → Word} {m' : MachineState} (h10 : r' .x10 = 2)
    (hacc : rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩) : V.Q ⟨fr :: st, r', m'⟩ :=
  hO.hstop fr st r' m' (.inl (.inl ⟨h10, hr⟩)) hacc

/-- **A reader's abort is an input stop.** -/
theorem Ok.stop_abort (hO : Ok V L need) {s : St} {r : List Word} (hT : Tracks V.words s r)
    (e : MainDecode.step s r = .abort) {fr : Frame} {st : List Frame} {r' : Reg → Word} {m' : MachineState}
    (h10 : r' .x10 = 2) (hacc : rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩) : V.Q ⟨fr :: st, r', m'⟩ :=
  hO.stop_input (hT.abort e) h10 hacc

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.Ok.fr_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.fr_keep

/-- info: 'Rv64mc.ProofF.Main.Ok.hd_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.hd_keep

end Rv64mc.ProofF.Main
