/-
  Rv64mcFaithful.ProofF.Transcript.NextScalar.Defs

  **What `Transcript::next_scalar`'s parts share** (template `GenF/Tmpl/Verifier/Transcript/Transcript/NextScalar`,
  74 instructions, a frame of 48 bytes): the contract's postcondition and write set by name (`Post`, `Wr`), the
  entry's facts as numbers (`Fx`), the cut at label 20 after `next` (`Read`), and the cut at label 31 (`Mid`), where
  `absorb`'s queue has room: the stream's next scalar `v` in `s1`, `s0`, the stream offset stored past it, the sponge
  `base t.sponge` (permuted first where four scalars waited) with its count in `a3`.

  On the Model side: `Model.TM.nextScalar` where the stream has a scalar and no ground challenge waits
  (`run_some`) and where the stream is exhausted (`run_none`).

  ## Main definitions

  * `Post`, `Wr`, `base`, `Fx`, `Read`, `Mid`

  ## Main results

  * `base_lt`, `run_some`, `run_none`
  * `sponge0`, `ground_word`, `elem`, `stream_none`, `saves_getMem`: reading the transcript and the stack
-/

import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mc.GenF.Tmpl.Verifier.Transcript.Transcript.NextScalar
import Rv64mc.Proof.Transcript.Common
import Rv64mc.Proof.Transcript.SpongeMem
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Transcript.NextScalar

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters
open Rv64mc.ProofF.Shared
open Rv64mc.Spec.Transcript (SpongeAt ResultEAt)

/-- `NextScalarC`'s postcondition. -/
abbrev Post (env : EnvH) (t : Model.TState) (bs : List Heap.Llff.Hole) :
    (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop :=
  fun regs m _ m' => match Model.TM.nextScalar.run t with
    | some (v, t') => ResultEAt m' (regs .x10) (some v) ∧ TranscriptAtH env m' (regs .x11) t' bs ∧
        proofAddr m' (regs .x11) = proofAddr m (regs .x11)
    | none => ResultEAt m' (regs .x10) none ∧ ¬ nextScalarFail t

/-- `NextScalarC`'s write set. -/
abbrev Wr (env : EnvH) : (Reg → Word) → MachineState → Word → Prop :=
  fun regs _ a => StackW env (regs .x2)
    (fun a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultE.byteSize) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) a

/-! ## The Model -/

/-- **The sponge `absorb` pushes onto**: permuted first where four scalars wait. -/
def base (r : Model.SpongeRust) : Model.SpongeRust := if r.nPending = 4 then r.duplex else r

theorem base_lt {r : Model.SpongeRust} (h : r.Inv) : (base r).nPending < 4 := by
  unfold base; have := h.2.2; split <;> simp_all; omega

/-- **`next_scalar` where a scalar is left and no ground challenge waits.** -/
theorem run_some {t : Model.TState} {v : E} (ht : t.proof.stream[t.streamOffset]? = some v)
    (hg : t.sponge.ground = none) :
    Model.TM.nextScalar.run t =
      some (v, { t with streamOffset := t.streamOffset + 1, sponge := (base t.sponge).push (v, 1#64) }) := by
  simp only [StateT.run, Model.TM.nextScalar, ht, Model.SpongeRust.observe, Model.SpongeRust.absorb, hg,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_some, base, Model.dsObserveR]

/-- **`next_scalar` where the stream is exhausted.** -/
theorem run_none {t : Model.TState} (ht : t.proof.stream[t.streamOffset]? = none) :
    Model.TM.nextScalar.run t = none := by
  simp only [StateT.run, Model.TM.nextScalar, ht]

/-! ## Reading the transcript -/

/-- The sponge at the transcript's first field. -/
theorem sponge0 {env : EnvH} {M : MachineState} {a : Word} {t : Model.TState} {bs : List Heap.Llff.Hole}
    (hT : TranscriptAtH env M a t bs) : SpongeAt M a t.sponge := by
  simpa using hT.sponge

/-- **The ground challenge's tag word**: zero where none waits, one where one does. -/
theorem ground_word {M : MachineState} {a : Word} {r : Model.SpongeRust} (h : SpongeAt M a r) :
    (r.ground = none ∧ M.getMem a = 0#64) ∨ (r.ground ≠ none ∧ M.getMem a = 1#64) := by
  have hg := h.ground
  cases hr : r.ground with
  | none =>
    rw [hr] at hg
    simp only [Spec.Transcript.OptionEAt, Layouts.Sponge.ground, Layouts.OptionE.tagOffset,
      Layouts.OptionE.None.tag] at hg
    exact .inl ⟨rfl, by simpa using hg⟩
  | some e =>
    rw [hr] at hg
    simp only [Spec.Transcript.OptionEAt, Layouts.Sponge.ground, Layouts.OptionE.tagOffset,
      Layouts.OptionE.Some.tag] at hg
    exact .inr ⟨by simp, by simpa using hg.1⟩

/-- **The stream's scalar at the offset**, where the offset is below the length: its limbs at the element's
address as the code computes it, 8-aligned and inside the heap. -/
theorem elem {env : EnvH} {M : MachineState} {a : Word} {t : Model.TState} {bs : List Heap.Llff.Hole}
    (hT : TranscriptAtH env M a t bs)
    (hc : M.getMem (a + 336#64) < M.getMem (M.getMem (a + 328#64) + 16#64)) :
    ∃ v, t.proof.stream[t.streamOffset]? = some v ∧
      (M.getMem (M.getMem (a + 328#64) + 8#64) + M.getMem (a + 336#64) <<< 4).toNat =
        (M.getMem (M.getMem (a + 328#64) + 8#64)).toNat + 16 * t.streamOffset ∧
      (M.getMem (M.getMem (a + 328#64) + 8#64)).toNat % 8 = 0 ∧
      env.alloc.bottom ≤ (M.getMem (M.getMem (a + 328#64) + 8#64)).toNat ∧
      (M.getMem (M.getMem (a + 328#64) + 8#64)).toNat + 16 * t.proof.stream.length ≤ env.alloc.top ∧
      M.getMem (M.getMem (M.getMem (a + 328#64) + 8#64) + M.getMem (a + 336#64) <<< 4) = (Model.limbs v).1 ∧
      M.getMem (M.getMem (M.getMem (a + 328#64) + 8#64) + M.getMem (a + 336#64) <<< 4 + 8#64) =
        (Model.limbs v).2 := by
  obtain ⟨-, -, ⟨bst, bop, hs, -, hbs⟩, hh, -⟩ := hT.proof
  have hoff := hT.streamOffset
  simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.stream_offset,
    GenF.Layouts.Proof.stream] at hs hoff hh
  rw [BitVec.add_zero] at hs
  obtain ⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, hlt, hw, hbuf, hebl, he, rfl⟩ := hs
  simp only [GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.length_map] at hptr hlen hle hw he
  rw [hoff, hlen] at hc
  have hlen64 : t.proof.stream.length < 2 ^ 64 := by omega
  have hoff' : t.streamOffset < t.proof.stream.length :=
    (Proof.Transcript.ofNat_lt_iff (by have := hT.stream_le; omega) hlen64).1 hc
  refine ⟨t.proof.stream[t.streamOffset], by simp [hoff'], ?_⟩
  rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbsz⟩
  · have : GenF.Layouts.E.byteSize = 16 := rfl
    rw [this] at h0; omega
  obtain ⟨hb1, hb2, hb3⟩ := hh b (by rw [hbs]; simp)
  have hsz : 16 * cap ≤ b.size := by rw [hbsz]; exact le_alignSize _
  have hw' : ptr.toNat + 16 * cap < 2 ^ 64 := hw
  have hk := (he t.streamOffset (by simpa using hoff') (by rw [hebl]; simpa using hoff')).1
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, List.getElem_map] at hk
  rw [hptr, hoff, Proof.Transcript.shl4]
  rw [BitVec.add_zero] at hk
  exact ⟨toNat_add_ofNat (by omega), by omega, by omega, by omega, hk.1, hk.2⟩

/-- **The stream exhausted**, where the offset is at least the length. -/
theorem stream_none {env : EnvH} {M : MachineState} {a : Word} {t : Model.TState} {bs : List Heap.Llff.Hole}
    (hT : TranscriptAtH env M a t bs)
    (hc : M.getMem (M.getMem (a + 328#64) + 16#64) ≤ M.getMem (a + 336#64)) :
    t.proof.stream[t.streamOffset]? = none := by
  obtain ⟨-, -, ⟨bst, bop, hs, -, -⟩, -, -⟩ := hT.proof
  have hoff := hT.streamOffset
  simp only [proofAddr, GenF.Layouts.Transcript.proof, GenF.Layouts.Transcript.stream_offset,
    GenF.Layouts.Proof.stream] at hs hoff
  rw [BitVec.add_zero] at hs
  obtain ⟨cap, ptr, buf, ebs, -, -, hlen, hle, hlt, -⟩ := hs
  simp only [GenF.Layouts.Vec.len, List.length_map] at hlen hle
  rw [hoff, hlen, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
  have := hT.stream_le
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
  exact List.getElem?_eq_none (by omega)

/-- **The prologue's six saves**, below `top`: every word off them is kept. -/
theorem saves_getMem {m : MachineState} {top x v1 v2 v3 v4 v5 v6 : Word} (ht : 48 ≤ top.toNat)
    (hx : x.toNat < top.toNat - 48 ∨ top.toNat ≤ x.toNat) :
    ((((((m.setMem (top + 18446744073709551608#64) v1).setMem (top + 18446744073709551600#64) v2).setMem
      (top + 18446744073709551592#64) v3).setMem (top + 18446744073709551584#64) v4).setMem
      (top + 18446744073709551576#64) v5).setMem (top + 18446744073709551568#64) v6).getMem x = m.getMem x := by
  have e : ∀ c : Word, 2 ^ 64 - 48 ≤ c.toNat → (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := fun c hc => by
    rw [BitVec.toNat_add]; have := c.isLt; omega
  have n : ∀ c : Word, 2 ^ 64 - 48 ≤ c.toNat → x ≠ top + c := fun c hc he => by
    have := congrArg BitVec.toNat he; rw [e c hc] at this; have := c.isLt; omega
  rw [MachineState.getMem_setMem_ne (n _ (by decide)), MachineState.getMem_setMem_ne (n _ (by decide)),
    MachineState.getMem_setMem_ne (n _ (by decide)), MachineState.getMem_setMem_ne (n _ (by decide)),
    MachineState.getMem_setMem_ne (n _ (by decide)), MachineState.getMem_setMem_ne (n _ (by decide))]

/-! ## The entry's facts -/

/-- **The entry's facts, as numbers**: the windows and the stack, the transcript at `a1` (8-aligned, in the heap or
the caller's stack), the slot at `a0` likewise, the proof at the transcript's reference (8-aligned, readable, off the
callee's stack), the three apart, and every proof block apart from the transcript and the slot. -/
structure Fx (env : EnvH) (top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (bs : List Heap.Llff.Hole) : Prop where
  tr : TranscriptAtH env m (regs .x11) t bs
  win : WindowsH env top m
  room : env.stackLimit.toNat + 48 ≤ top.toNat
  al : top.toNat % 16 = 0
  a8 : (regs .x11).toNat % 8 = 0
  aw : (top.toNat ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 360 ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 360 ≤ env.alloc.top)
  ast : (regs .x11).toNat + 360 ≤ env.stackLimit.toNat ∨ top.toNat ≤ (regs .x11).toNat
  s8 : (regs .x10).toNat % 8 = 0
  sw : (top.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000) ∨
    (env.alloc.bottom ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ env.alloc.top)
  sst : (regs .x10).toNat + 24 ≤ env.stackLimit.toNat ∨ top.toNat ≤ (regs .x10).toNat
  sa : (regs .x10).toNat + 24 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 360 ≤ (regs .x10).toNat
  q8 : (m.getMem (regs .x11 + 328#64)).toNat % 8 = 0
  qw : (0x10000000 ≤ (m.getMem (regs .x11 + 328#64)).toNat ∧
      (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ 0x78000000) ∨
    (0xa0000000 ≤ (m.getMem (regs .x11 + 328#64)).toNat ∧ (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ 0xc0000000)
  qs : (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ env.stackLimit.toNat ∨
    top.toNat ≤ (m.getMem (regs .x11 + 328#64)).toNat
  qsa : (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ (regs .x10).toNat ∨
    (regs .x10).toNat + 24 ≤ (m.getMem (regs .x11 + 328#64)).toNat
  qa : (m.getMem (regs .x11 + 328#64)).toNat + 48 ≤ (regs .x11).toNat ∨
    (regs .x11).toNat + 360 ≤ (m.getMem (regs .x11 + 328#64)).toNat
  bsa : ∀ b ∈ bs, (b.addr + b.size ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 360 ≤ b.addr) ∧
    (b.addr + b.size ≤ (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ b.addr)

/-- **The cut at label 20**: the stream's next scalar `v` read into `s1`, `s0`, the stream offset stored past it,
no ground challenge, the sponge `t.sponge` untouched; the slot and the transcript in `a0`, `a1`; the saved registers
in their slots; the frame over the contract's write set; the transcript's other words as at the entry. -/
def Read (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (v : E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551568#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x9 = (Model.limbs v).1 ∧ R .x8 = (Model.limbs v).2 ∧
    R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧
    R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    FrameW (Wr env regs m) m M ∧ env.Static M ∧ M.code = m.code ∧
    SpongeAt M (regs .x11) t.sponge ∧
    M.getMem (regs .x11 + 336#64) = BitVec.ofNat 64 (t.streamOffset + 1) ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
    M.getMem (regs .x11 + 344#64) = m.getMem (regs .x11 + 344#64) ∧
    M.getMem (regs .x11 + 352#64) = m.getMem (regs .x11 + 352#64) ∧
    t.proof.stream[t.streamOffset]? = some v ∧ t.sponge.ground = none

/-- **The cut at label 31**: `absorb`'s queue of the sponge `base t.sponge` has room, its count in `a3` and `4` in
`s2`; the stream's next scalar `v` in `s1`, `s0`; the slot and the transcript in `a0`, `a1`; the saved registers in
their slots; the frame over the contract's write set; the stream offset stored past `v`, the transcript's other words
as at the entry. -/
def Mid (env : EnvH) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (v : E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551568#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x9 = (Model.limbs v).1 ∧ R .x8 = (Model.limbs v).2 ∧ R .x13 = BitVec.ofNat 64 (base t.sponge).nPending ∧
    R .x18 = 4#64 ∧ R .x21 = regs .x21 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧
    R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    FrameW (Wr env regs m) m M ∧ env.Static M ∧ M.code = m.code ∧
    SpongeAt M (regs .x11) (base t.sponge) ∧
    M.getMem (regs .x11 + 336#64) = BitVec.ofNat 64 (t.streamOffset + 1) ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
    M.getMem (regs .x11 + 344#64) = m.getMem (regs .x11 + 344#64) ∧
    M.getMem (regs .x11 + 352#64) = m.getMem (regs .x11 + 352#64) ∧
    t.proof.stream[t.streamOffset]? = some v ∧ t.sponge.ground = none

end Rv64mc.ProofF.Transcript.NextScalar
