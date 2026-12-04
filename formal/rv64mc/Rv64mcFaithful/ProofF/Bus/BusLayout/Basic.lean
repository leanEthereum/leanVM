/-
  Rv64mcFaithful.ProofF.Bus.BusLayout.Basic

  **`bus_layout`: the state between its parts** (wave B2). The run saves twelve registers in its 128 bytes of frame
  (`Framework.mem0`), allocates the sizes' buffer `S` (`8 n` bytes for `n = k + nb` sizes, `k` the framework's, `nb`
  the blocks'), copies the framework's sizes and each block's `log_rows` into it, calls `stack_offsets`, allocates the
  placements' buffer `P` (`16 n` bytes) and fills it, frees the offsets, allocates the tables' buffer `T` (`16 nb`
  bytes) and copies the tables' placements into it, stores the result and frees `S`. `Mm` is the memory between the
  parts; `Fx` the facts fixed from the entry on; `SBuf`, `OBuf` the buffers' blocks.

  ## Main definitions

  * `sizes`, `Mm`, `Fx`, `BlkOk`

  ## Main results

  * `sizes_length`, `sizes_get_fl`, `sizes_get_bl`, `Mm.keep`, `kept_notW`, `apart_of_kept`, `stop_le`,
    `alloc_stop`, `hi_le_of_postRel`
-/

import Rv64mcFaithful.ProofF.Bus.BusLayout.Defs
import Rv64mcFaithful.ProofF.Bus.Framework.Basic
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Shared.Lemmas.Move
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Tmpl.Verifier.Bus.BusLayout
import Rv64mc.TacticH.SymTH
import Rv64mc.Model.Layout
import Rv64mcFaithful.ProofF.Shared.Lemmas.Layout

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocNew allocFacts)
open Rv64mc.GenF.Verifier.Bus.BusLayout (Link tmpl)

/-- An address sum's `toNat` by `omega`. -/
macro "wnum" : tactic => `(tactic| ((try simp only [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- **The sizes `stack_offsets` stacks**: the framework's, then each block's `log_rows`. -/
def sizes (fl : List Nat) (bl : List BusBlock) : List Nat := fl ++ bl.map (·.logRows)

theorem sizes_length (fl : List Nat) (bl : List BusBlock) : (sizes fl bl).length = fl.length + bl.length := by
  simp [sizes]

theorem sizes_get_fl {fl : List Nat} {bl : List BusBlock} {t : Nat} (h : t < fl.length) :
    (sizes fl bl)[t]'(by rw [sizes_length]; omega) = fl[t] := by
  simp [sizes, List.getElem_append_left h]

theorem sizes_get_bl {fl : List Nat} {bl : List BusBlock} {t : Nat} (h : t < bl.length) :
    (sizes fl bl)[fl.length + t]'(by rw [sizes_length]; omega) = bl[t].logRows := by
  simp [sizes]

/-- **The memory between the parts**: the allocator with `lv` in use and its top at most `τ'`; the words outside the
entry's write set and the saves kept; the static data, the windows and the code. -/
def Mm (env : EnvH) (live lv : List Hole) (τ' : Nat) (top ret : Word) (regs : Reg → Word) (m M : MachineState) :
    Prop :=
  (∃ g, AllocAt env.alloc M g lv ∧ g.list.hi ≤ τ') ∧
  (∀ y, ¬ HeapW env live [] (fun _ _ _ => False) regs m y → M.getMem y = m.getMem y) ∧
  (∀ y : Word, top.toNat - 96 ≤ y.toNat → y.toNat < top.toNat →
    M.getMem y = (Framework.mem0 m top ret regs).getMem y) ∧
  env.Static M ∧ WindowsH env top M ∧ M.code = m.code

/-- **A buffer of `n` bytes at `ptr` owning `bs`, new since the entry**: `BufH`, each block new, inside the heap,
8-aligned. -/
def BlkOk (env : EnvH) (live : List Hole) (ptr : Word) (n : Nat) (bs : List Hole) : Prop :=
  BufH ptr n bs ∧ ∀ b ∈ bs, b ∉ live ∧ env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0

/-- **What holds from the entry on**: the template, the callees' contracts and the stack they need, the entry, and
the continuations. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (need : Nat) (Q : State rvIsa → Prop)
    (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) (live : List Hole) (τ : Nat)
    (fl : List Nat) (bl : List BusBlock) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hD : L.d_ALLOCATOR.addr = 0xa0002008#64 ∧ L.d_ALLOCATOR_1.addr = 0xa0002008#64 ∧
    L.d_ALLOCATOR_2.addr = 0xa0002008#64 ∧ L.d_ALLOCATOR_3.addr = 0xa0002008#64 ∧
    L.d_ALLOCATOR_4.addr = 0xa0002008#64
  hF : AffSpecT env p L.allocateFirstFit.idx
  hM : ∃ nM, MemcpyGH env p L.memcpy.idx nM ∧ 128 + nM ≤ need
  hSO : ∃ nS, StackOffsetsC env p L.stackOffsets.idx nS ∧ 128 + nS ≤ need
  hDe : ∃ nD, DeallocSpecTC env p L.deallocate.idx nD ∧ 128 + nD ≤ need
  hA : ∃ nA, AbortsH env p L.assertFailed.idx nA ∧ 128 + nA ≤ need
  hC : AbortsH env p L.capacityOverflow.idx 0
  hH : HaltH env p L.halt.idx
  hk : ∀ r' m', HoldsTH.post env
      (fun regs m r' m' => HeapPost env.alloc live [] τ (busLayoutP (fl.length + bl.length) fl.length)
        (BusLayoutPost fl bl live [] τ regs m r' m') m')
      (HeapW env live [] BusLayoutOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩
  hstop : ∀ fr st r' m', HeapStop env.alloc τ (busLayoutP (fl.length + bl.length) fl.length) regs m r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩
  x2 : regs .x2 = top
  stk : env.stackLimit.toNat + need ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m
  pre : BusLayoutPre env fl bl live [] τ regs m

theorem allocP_pos {x : Nat} (h : x ≠ 0) : allocP x = alignSize x := by simp [allocP, h]

theorem allocP_zero : allocP 0 = 0 := rfl

/-- **The sizes' buffer within `busLayoutP`**. -/
theorem alignSize_le_busLayoutP {n k : Nat} (h : n ≠ 0) : alignSize (8 * n) ≤ busLayoutP n k := by
  have e : allocP (usizeBytes * n) = alignSize (8 * n) := by
    rw [show usizeBytes = 8 from rfl]; exact allocP_pos (by omega)
  unfold busLayoutP; omega

/-- **`Mm` survives** a run that writes only the stack below the saves, keeping the allocator. -/
theorem Mm.keep {env : EnvH} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M M' : MachineState} (h : Mm env live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hk : ∀ y : Word, ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 96) → M'.getMem y = M.getMem y)
    (hs : env.Static M') (hc : M'.code = M.code) : Mm env live lv τ' top ret regs m M' := by
  obtain ⟨⟨g, hA, hhi⟩, hFr, hSv, -, hW, hcd⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hlay := env.layout
  refine ⟨⟨g, allocAt_keep (W := fun y => env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 96) hA
    (fun y hy => hk y hy) fun a ha => ⟨by omega, by omega⟩, hhi⟩, fun y hy => ?_, fun y h1 h2 => ?_, hs,
    hW.after (by rw [hc]), hc.trans hcd⟩
  · by_cases hw : env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 96
    · exact absurd (Or.inl ⟨hw.1, by rw [hx2]; omega⟩) hy
    · rw [hk y hw]; exact hFr y hy
  · rw [hk y (by omega)]; exact hSv y h1 h2

/-- **`Mm` survives** a run writing only the stack below the saves and the blocks in use since the entry. -/
theorem Mm.write {env : EnvH} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M M' : MachineState} {W : Word → Prop} (h : Mm env live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hW : ∀ y, W y → (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 96) ∨
      ∃ b ∈ lv, b ∉ live ∧ b.Mem y.toNat)
    (hf : FrameW W M M') (hs : env.Static M') (hc : M'.code = M.code) : Mm env live lv τ' top ret regs m M' := by
  obtain ⟨⟨g, hA, hhi⟩, hFr, hSv, -, hWn, hcd⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hWn.winFacts
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  have hbl : ∀ b ∈ lv, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top := fun b hb => by
    have := hA.1.2.2.1.mem (List.mem_append_right _ hb)
    rw [hA.1.1, hA.1.2.1] at this; exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  refine ⟨⟨g, allocAt_keep' hA hf fun a ha => ?_, hhi⟩, fun y hy => ?_, fun y h1 h2 => ?_, hs,
    hWn.after (by rw [hc]), hc.trans hcd⟩
  · rcases hW a ha with h | ⟨b, hb, -, hm⟩
    · exact ⟨by omega, fun g0 hg0 hm => by have := hole_free hA.1 hg0 hm; omega⟩
    · have := hbl b hb
      have hm2 := hm
      simp only [Hole.Mem, Hole.stop] at hm2 this
      exact ⟨by omega, fun g0 hg0 hm' => (hole_free hA.1 hg0 hm').2.2 b hb hm⟩
  · by_cases hw : W y
    · exfalso
      rcases hW y hw with h | ⟨b, hb, hbn, hm⟩
      · exact hy (.inl ⟨h.1, by rw [hx2]; omega⟩)
      · have := hbl b hb
        have hm2 := hm
        simp only [Hole.Mem, Hole.stop] at hm2 this
        refine hy (.inr (.inr (.inr ⟨by omega, by omega, fun ⟨b', hb', _, hm'⟩ => hbn ?_⟩)))
        rw [hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ (hl b' hb')) hm hm']
        exact hb'
    · rw [hf y hw]; exact hFr y hy
  · rw [hf y fun hw => ?_]
    · exact hSv y h1 h2
    rcases hW y hw with h | ⟨b, hb, -, hm⟩
    · omega
    · have := hbl b hb
      simp only [Hole.Mem, Hole.stop] at hm this; omega

/-- **A heap address is outside the static data.** -/
theorem static_heap {env : EnvH} {a : Word} (h : a.toNat < env.alloc.top) :
    a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat := by
  have hl := env.layout
  have ho := env.alloc_ok.2.2.2.2
  omega

/-- **A block in use lies inside the heap.** -/
theorem Mm.blk {env : EnvH} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M : MachineState} (h : Mm env live lv τ' top ret regs m M) {b : Hole} (hb : b ∈ lv) :
    env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top := by
  obtain ⟨⟨g, hA, -⟩, -⟩ := h
  have := hA.1.2.2.1.mem (List.mem_append_right _ hb)
  rw [hA.1.1, hA.1.2.1] at this; exact ⟨this.2.2.2.1, this.2.2.2.2⟩

/-- **`Mm` survives a store** into a block in use since the entry. -/
theorem Mm.store {env : EnvH} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M : MachineState} (h : Mm env live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv) {b : Hole} (hb : b ∈ lv)
    (hbn : b ∉ live) {a v : Word} (hm : b.Mem a.toNat) : Mm env live lv τ' top ret regs m (M.setMem a v) := by
  have hbb := h.blk hb
  simp only [Hole.Mem, Hole.stop] at hm
  refine h.write hx2 hlim hl (W := (· = a)) (fun y hy => .inr ⟨b, hb, hbn, by
    rw [hy]; simp only [Hole.Mem, Hole.stop]; omega⟩) (fun y hy => MachineState.getMem_setMem_ne hy)
    (EnvH.static_setMem h.2.2.2.1 (static_heap (by omega))) MachineState.code_setMem

/-- **`Mm` survives a call** entered below the saves, writing its stack, `Out` below the saves, the static data and
the heap outside the blocks in use, and returning an allocator with `lv'` in use. -/
theorem Mm.call {env : EnvH} {live lv0 lv lv' : List Hole} {τ' τ'' : Nat} {top ret sp : Word}
    {regs : Reg → Word} {m M M' : MachineState} {Out : Word → Prop} {g' : LHeap}
    (h : Mm env live lv0 τ' top ret regs m M)
    (hx2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hsp : sp.toNat ≤ top.toNat - 96)
    (hO : ∀ a, Out a → env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96)
    (hf : FrameW (MayWriteH env.stackLimit env.alloc lv [] sp Out) M M') (hA : AllocAt env.alloc M' g' lv')
    (hhi : g'.list.hi ≤ τ'') (hs : env.Static M') (hc : M'.code = M.code) : Mm env live lv' τ'' top ret regs m M' := by
  obtain ⟨-, hFr, hSv, -, hWn, hcd⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hWn.winFacts
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  refine ⟨⟨g', hA, hhi⟩, fun y hy => ?_, fun y h1 h2 => ?_, hs, hWn.after (by rw [hc]), hc.trans hcd⟩
  · rw [hf y fun hw => ?_]
    · exact hFr y hy
    rcases hw with h | h | h | ⟨h1, h2, hp⟩
    · exact hy (.inl ⟨h.1, by rw [hx2]; omega⟩)
    · have := hO y h; exact hy (.inl ⟨this.1, by rw [hx2]; omega⟩)
    · exact hy (.inr (.inr (.inl h)))
    · exact hy (.inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, hl b hb, by simp, hm⟩⟩)))
  · rw [hf y fun hw => ?_]
    · exact hSv y h1 h2
    rcases hw with h | h | h | ⟨h1, h2, hp⟩
    · omega
    · have := hO y h; omega
    · omega
    · omega

/-- **Words in two blocks in use are distinct.** -/
theorem Mm.ne_of_blk {env : EnvH} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M : MachineState} (h : Mm env live lv τ' top ret regs m M) {b c : Hole} (hb : b ∈ lv) (hc : c ∈ lv)
    (hbc : b ≠ c) {x y : Word} (hx : b.Mem x.toNat) (hy : c.Mem y.toNat) : x ≠ y := fun e => hbc (by
  subst e
  obtain ⟨⟨g, hA, -⟩, -⟩ := h
  exact hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ hc) hx hy)

/-- **The blocks in use are distinct.** -/
theorem Mm.nodup {env : EnvH} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M : MachineState} (h : Mm env live lv τ' top ret regs m M) : lv.Nodup := by
  obtain ⟨⟨g, hA, -⟩, -⟩ := h
  exact canon_nodup hA.1.2.2.1

/-- **`Mm` survives a free** at the slot `top - 128`: `deallocate`'s frame over the blocks still in use, then the
`used` store into the allocator's static. -/
theorem Mm.free {env : EnvH} {live lv rest : List Hole} {τ' τ'' : Nat} {top ret A v : Word} {regs : Reg → Word}
    {m M m' : MachineState} {g' : LHeap} (h : Mm env live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ rest)
    (hf : FrameW (StepW env rest (top + 18446744073709551488#64)) M m') (hAh : A.toNat = env.alloc.heap)
    (hA : AllocAt env.alloc (m'.setMem A v) g' rest) (hhi : g'.list.hi ≤ τ'') (hs : env.Static m')
    (hc : m'.code = M.code) : Mm env live rest τ'' top ret regs m (m'.setMem A v) := by
  have hsl := env.alloc_ok.2.2.2.2
  have hst := env.alloc_fields
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -, -, -, -, -, -, -, -, -, w18⟩ := h.2.2.2.2.1.winFacts
  have hlay := env.layout
  refine h.call (Out := fun _ => False) hx2 (by omega) hl (by rw [e128]; omega) (fun _ h => h.elim)
    (hf.setMem (StepW.static (by omega) (by omega))) hA hhi (EnvH.static_setMem hs ?_)
    (MachineState.code_setMem.trans hc)
  rw [hAh]; rcases hsl with h | h
  · left; omega
  · right; omega

/-- **A kept region is outside the entry's write set.** -/
theorem kept_notW {env : EnvH} {live : List Hole} {regs : Reg → Word} {m : MachineState} {a : Word} {n : Nat}
    (h : KeptH env live [] (regs .x2) a n) {y : Word} (h1 : a.toNat ≤ y.toNat) (h2 : y.toNat < a.toNat + n) :
    ¬ HeapW env live [] (fun _ _ _ => False) regs m y := h y h1 h2

/-- **A kept region misses every block new since the entry**: two intervals whose every common point would be in the
entry's write set are apart. -/
theorem apart_of_kept {env : EnvH} {live : List Hole} {sp a : Word} {n : Nat} (h : KeptH env live [] sp a n)
    {b : Hole} (hlo : env.alloc.bottom ≤ b.addr) (hhi : b.addr + b.size ≤ env.alloc.top)
    (hd : ∀ c ∈ live, Disj b c) {s : Nat} (hs : s ≤ b.size) (hn : 0 < n) (hs0 : 0 < s) :
    a.toNat + n ≤ b.addr ∨ b.addr + s ≤ a.toNat := by
  by_contra hc
  rw [not_or, Nat.not_le, Nat.not_le] at hc
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ : ∃ y : Nat, a.toNat ≤ y ∧ b.addr ≤ y ∧ y < a.toNat + n ∧ y < b.addr + s :=
    ⟨max a.toNat b.addr, le_max_left _ _, le_max_right _ _, by rw [Nat.max_def]; split_ifs <;> omega,
      by rw [Nat.max_def]; split_ifs <;> omega⟩
  have hx : y < 2 ^ 64 := by
    have := a.isLt; have := env.layout; have := env.staticLo.isLt; omega
  refine h (BitVec.ofNat 64 y) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]; omega)
    (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]; omega) (.inr (.inr (.inr ⟨?_, ?_, ?_⟩))) <;>
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  · omega
  · omega
  · rintro ⟨c, hc', -, hm⟩
    have := hd c hc'
    simp only [Disj, Hole.stop, Hole.Mem] at this hm
    omega

/-- **A peak below the call's**: no `Room` for a part means none for the whole. -/
theorem stop_le {ae : AllocEnv} {τ τ' P P' : Nat} (h : ¬ Room ae τ' P') (hle : τ' + P' ≤ τ + P) : ¬ Room ae τ P :=
  fun hr => h (by unfold Room at hr ⊢; omega)

/-- **The top after a call**, at most `τ + D` without `Room` too: the heap's top bounds it. -/
theorem hi_le_of_postRel {ae : AllocEnv} {g g' : LHeap} {lv own lv' : List Hole} {τ D : Nat}
    (hg : GhostOk ae g lv) (hτ : g.list.hi ≤ τ) (hg' : GhostOk ae g' lv') (hr : PostRel lv own τ D lv')
    (hbt : ae.bottom ≤ ae.top) :
    g'.list.hi ≤ τ + D := by
  have hb := GhostOk.bottom_le_hi hg hbt
  rw [hg.1] at hb
  by_cases hroom : τ + D ≤ ae.top
  · exact hr.hi_le hg hτ hg' hroom (by omega)
  · have := hg'.2.2.1.hi_le_top
    rw [hg'.2.1] at this
    omega

/-- **`Mm` at the saves**, from the entry. -/
theorem Mm.mem0 {env : EnvH} {live : List Hole} {τ : Nat} {top ret : Word} {regs : Reg → Word} {m : MachineState}
    {g : LHeap} (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hst : env.Static m) (hw : WindowsH env top m) :
    Mm env live live τ top ret regs m (Framework.mem0 m top ret regs) := by
  have hF := Framework.mem0_frame (env := env) (ret := ret) (regs := regs) (m := m) hlim
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hw.winFacts
  have hlay := env.layout
  refine ⟨⟨g, allocAt_keep hA hF fun a ⟨h1, h2⟩ => ⟨by omega, by omega⟩, hτ⟩, fun y hy => hF y fun h => hy ?_,
    fun _ _ _ => rfl, EnvH.static_frameW hst hF fun a ⟨h1, h2⟩ => by omega, hw.after ?_, ?_⟩
  · exact .inl ⟨by omega, by rw [hx2]; exact h.2⟩
  all_goals unfold Framework.mem0; simp only [MachineState.code_setMem]

/-- **`Mm` after an inlined allocation** into the slot at `sp = top - 128`, `used` raised at `A`: the new block in use,
the top raised by its size. -/
theorem Mm.alloc {env : EnvH} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M0 m1 : MachineState} {A w : Word} {g g' : LHeap} {q s al : Nat}
    (h : Mm env live lv τ' top ret regs m M0) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hf : ∀ a, ¬ (StepW env lv (top + 18446744073709551488#64) a ∨ a = top + 18446744073709551488#64 ∨
      a = top + 18446744073709551488#64 + 8 ∨ a = top + 18446744073709551488#64 + 16) →
      m1.getMem a = M0.getMem a)
    (hs1 : env.Static m1) (hc1 : m1.code = M0.code) (hA : A.toNat = env.alloc.heap)
    (hN : AllocNew env g lv τ' s al q g' (m1.setMem A (m1.getMem A + m1.getMem w))) :
    Mm env live (⟨q, alignSize s⟩ :: lv) (τ' + alignSize s) top ret regs m
      (m1.setMem A (m1.getMem A + m1.getMem w)) := by
  obtain ⟨-, hFr, hSv, -, hW, hcd⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -, -, -, -, -, -, -, -, -, w18⟩ := hW.winFacts
  have hlay := env.layout
  have hsl := env.alloc_ok.2.2.2.2
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have hsw : ∀ a : Word, (a = top + 18446744073709551488#64 ∨ a = top + 18446744073709551488#64 + 8 ∨
      a = top + 18446744073709551488#64 + 16) → top.toNat - 128 ≤ a.toNat ∧ a.toNat < top.toNat - 104 := by
    rintro a (rfl | rfl | rfl)
    · omega
    · rw [BitVec.toNat_add, e128, show (8 : Word).toNat = 8 from rfl]; omega
    · rw [BitVec.toNat_add, e128, show (16 : Word).toNat = 16 from rfl]; omega
  have hst' : A.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ A.toNat := by
    rw [hA]; rcases hsl with h | h
    · left; omega
    · right; omega
  have hne : ∀ y : Word, y.toNat ≠ env.alloc.heap → (m1.setMem A (m1.getMem A + m1.getMem w)).getMem y =
      m1.getMem y := fun y hy => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  refine ⟨⟨g', hN.mem, hN.top⟩, fun y hy => ?_, fun y h1 h2 => ?_, EnvH.static_setMem hs1 hst',
    hW.after (by simp [hc1, hcd]), by simp [hc1, hcd]⟩
  · have hyA : y.toNat ≠ env.alloc.heap := fun he => hy (.inr (.inr (.inl ⟨by omega, by omega⟩)))
    rw [hne y hyA, hf y fun h => ?_]
    · exact hFr y hy
    rcases h with h | h
    · exact hy (StepW.heapW h (fun b hb _ => hl b hb) (by rw [hx2, e128]; omega))
    · have := hsw y h
      exact hy (.inl ⟨by omega, by rw [hx2]; omega⟩)
  · rw [hne y (by omega), hf y fun h => ?_]
    · exact hSv y h1 h2
    rcases h with h | h
    · rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [e128] at h; omega
      · exact h
      · omega
      · omega
    · have := hsw y h; omega

end Rv64mc.ProofF.Bus.BusLayout
