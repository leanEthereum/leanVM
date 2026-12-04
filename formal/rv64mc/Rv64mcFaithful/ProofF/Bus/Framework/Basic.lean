/-
  Rv64mcFaithful.ProofF.Bus.Framework.Basic

  **`verify_bus_balance`'s closure 2: the saves, the Model's three `dot`s, the state between the calls** (wave B2).
  The run saves twelve registers in its 272 bytes of frame, allocates the result's 48 bytes (`allocate_first_fit`
  into `sp + 0x30`), then calls `dot` three times on `weights[..3]`, `weights[..5]`, `weights[..3]` and an array on
  its stack, and stores the three values. `St` is the memory between the calls; `Fx` the facts fixed from the
  allocation on. The stops' facts (`fail_*`) are the Model's failure.

  ## Main definitions

  * `mem0`, `affR`, `arr1`, `arr2`, `arr3`, `St`, `Fx`

  ## Main results

  * `mem0_frame`, `mem0_read`, `evec_eslice`, `eslice_take`, `framework_eq`, `fail_dot1`, `fail_dot2`, `fail_dot3`,
    `dot_short`, `St.keep`, `block_notW`, `vec_slice`, `cap_keep`, `e_keep`, `eslice_keep`, `arr_slice3`, `arr_slice5`
-/

import Rv64mcFaithful.ProofF.Bus.Framework.Defs
import Rv64mcFaithful.ProofF.Bus.Selectors.Step
import Rv64mc.GenF.Tmpl.Verifier.Bus.VerifyBusBalance.Closure2
import Rv64mc.Model.Extra.Layout

namespace Rv64mc.ProofF.Bus.Framework

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance.Closure2 (Link tmpl)

/-- An address sum's `toNat` by `omega`. -/
macro "wnum" : tactic => `(tactic| ((try simp only [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- A read through stores at distinct addresses, their `toNat`s given. -/
syntax "rd" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| rd [$ts,*]) => `(tactic| simp (disch := (apply Tactic.ne_of_toNat; (try simp only [$ts,*]); omega))
      only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne])

/-- The memory after the twelve saves. -/
def mem0 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  (((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64)
    (regs .x22)).setMem (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551536#64)
    (regs .x24)).setMem (top + 18446744073709551528#64) (regs .x25)).setMem (top + 18446744073709551520#64)
    (regs .x26)

/-- **The saves write the stack's last 96 bytes below `top`.** -/
theorem mem0_frame {env : EnvH} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (h : env.stackLimit.toNat + 96 ≤ top.toNat) :
    FrameW (fun a => top.toNat - 96 ≤ a.toNat ∧ a.toNat < top.toNat) m (mem0 m top ret regs) := by
  have e : ∀ k, 8 ≤ k → k ≤ 96 → ∀ c : Word, c.toNat + k = 2 ^ 64 →
      top.toNat - 96 ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := fun k h1 h2 c hc => by
    rw [toNat_neg hc (by omega)]; omega
  unfold mem0
  exact ((((((((((((FrameW.refl _ m).setMem (e 8 (by omega) (by omega) _ rfl)).setMem
    (e 16 (by omega) (by omega) _ rfl)).setMem (e 24 (by omega) (by omega) _ rfl)).setMem
    (e 32 (by omega) (by omega) _ rfl)).setMem (e 40 (by omega) (by omega) _ rfl)).setMem
    (e 48 (by omega) (by omega) _ rfl)).setMem (e 56 (by omega) (by omega) _ rfl)).setMem
    (e 64 (by omega) (by omega) _ rfl)).setMem (e 72 (by omega) (by omega) _ rfl)).setMem
    (e 80 (by omega) (by omega) _ rfl)).setMem (e 88 (by omega) (by omega) _ rfl)).setMem
    (e 96 (by omega) (by omega) _ rfl)

/-- **The saves read back**, each at its slot below `top`. -/
theorem mem0_read {m : MachineState} {top ret : Word} {regs : Reg → Word} (h : 96 ≤ top.toNat) :
    (mem0 m top ret regs).getMem (top + 18446744073709551608#64) = ret ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551600#64) = regs .x8 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551592#64) = regs .x9 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551584#64) = regs .x18 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551576#64) = regs .x19 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551568#64) = regs .x20 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551560#64) = regs .x21 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551552#64) = regs .x22 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551544#64) = regs .x23 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551536#64) = regs .x24 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551528#64) = regs .x25 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551520#64) = regs .x26 := by
  have e : ∀ k, 8 ≤ k → k ≤ 96 → ∀ c : Word, c.toNat + k = 2 ^ 64 → (top + c).toNat = top.toNat - k :=
    fun k h1 h2 c hc => toNat_neg hc (by omega)
  have e8 := e 8 (by omega) (by omega) 18446744073709551608#64 rfl
  have e16 := e 16 (by omega) (by omega) 18446744073709551600#64 rfl
  have e24 := e 24 (by omega) (by omega) 18446744073709551592#64 rfl
  have e32 := e 32 (by omega) (by omega) 18446744073709551584#64 rfl
  have e40 := e 40 (by omega) (by omega) 18446744073709551576#64 rfl
  have e48 := e 48 (by omega) (by omega) 18446744073709551568#64 rfl
  have e56 := e 56 (by omega) (by omega) 18446744073709551560#64 rfl
  have e64 := e 64 (by omega) (by omega) 18446744073709551552#64 rfl
  have e72 := e 72 (by omega) (by omega) 18446744073709551544#64 rfl
  have e80 := e 80 (by omega) (by omega) 18446744073709551536#64 rfl
  have e88 := e 88 (by omega) (by omega) 18446744073709551528#64 rfl
  have e96 := e 96 (by omega) (by omega) 18446744073709551520#64 rfl
  unfold mem0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      simp only [e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e88, e96]; omega))]
   exact MachineState.getMem_setMem_eq)

/-- `allocate_first_fit`'s arguments at the call: the result at `sp + 0x30`, 48 bytes. -/
def affR (L : Link) (top : Word) : Reg → Word
  | .x10 => top + 18446744073709551392#64
  | .x11 => L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64
  | .x12 => 8#64
  | .x13 => 48#64
  | _ => 0

/-! ## The Model -/

/-- The first `dot`'s right side: `[1, pc, gpow(0)]`. -/
def arr1 (pc : E) : List E := [1, pc, Model.gpowRust 0]

/-- The second `dot`'s right side: `[GEN, memory_index, memory_count, memory[0], memory[1]]`. -/
def arr2 (mem : List E) (mi mc : E) : List E := [gen, mi, mc, mem.getD 0 0, mem.getD 1 0]

/-- The third `dot`'s right side: `[SEP_BYTECODE, bytecode_index, bytecode_count]`. -/
def arr3 (bi bcnt : E) : List E := [Model.sepBytecodeRust, bi, bcnt]

theorem limbs_one : Model.limbs (1 : E) = (1#64, 0#64) := Model.limbs_one

theorem limbs_gpow0 : Model.limbs (Model.gpowRust 0) = (1#64, 0#64) := by
  rw [Model.limbs_gpowRust]; unfold Model.ePow; rw [Model.ePowLoop]; simp; rfl

theorem limbs_gen : Model.limbs gen = (2#64, 0#64) := Model.limbs_gen

theorem limbs_sep : Model.limbs Model.sepBytecodeRust = (4#64, 0#64) := by
  rw [Model.sepBytecodeRust, Model.ofLimbsW, Model.limbs_ofLimbs, BF64.toBitVec_ofBitVec, BF64.toBitVec_ofBitVec]

/-- **The Model's value** from the three `dot`s'. -/
theorem framework_eq {ws mem : List E} {mi bi bs pc mc bcnt a b c : E}
    (h1 : Model.dotRust (ws.take 3) (arr1 pc) = some a) (h2 : Model.dotRust (ws.take 5) (arr2 mem mi mc) = some b)
    (h3 : Model.dotRust (ws.take 3) (arr3 bi bcnt) = some c) :
    Model.frameworkRust ws mem mi bi bs pc mc bcnt = some [a, b, c + bs] := by
  unfold arr1 arr2 arr3 at *
  simp only [Model.frameworkRust, h1, h2, h3]
  rfl

/-- **The Model fails** where the first `dot` does. -/
theorem fail_dot1 {ws mem : List E} {mi bi bs pc mc bcnt : E} (h1 : Model.dotRust (ws.take 3) (arr1 pc) = none) :
    Model.frameworkRust ws mem mi bi bs pc mc bcnt = none := by
  unfold arr1 at h1; simp only [Model.frameworkRust, h1]; rfl

/-- **The Model fails** where the second `dot` does. -/
theorem fail_dot2 {ws mem : List E} {mi bi bs pc mc bcnt a : E} (h1 : Model.dotRust (ws.take 3) (arr1 pc) = some a)
    (h2 : Model.dotRust (ws.take 5) (arr2 mem mi mc) = none) :
    Model.frameworkRust ws mem mi bi bs pc mc bcnt = none := by
  unfold arr1 arr2 at *; simp only [Model.frameworkRust, h1, h2]; rfl

/-- **The Model fails** where the third `dot` does. -/
theorem fail_dot3 {ws mem : List E} {mi bi bs pc mc bcnt a b : E}
    (h1 : Model.dotRust (ws.take 3) (arr1 pc) = some a) (h2 : Model.dotRust (ws.take 5) (arr2 mem mi mc) = some b)
    (h3 : Model.dotRust (ws.take 3) (arr3 bi bcnt) = none) :
    Model.frameworkRust ws mem mi bi bs pc mc bcnt = none := by
  unfold arr1 arr2 arr3 at *; simp only [Model.frameworkRust, h1, h2, h3]; rfl

/-- **A `dot` of a prefix too short fails.** -/
theorem dot_short {ws ys : List E} {n : Nat} (h : ws.length < n) (hy : ys.length = n) :
    Model.dotRust (ws.take n) ys = none := by
  unfold Model.dotRust
  split_ifs with h'
  · simp only [List.length_take] at h'; omega
  · rfl

/-! ## Slices -/

/-- **A `Vec<E>` of `xs` in blocks of the heap is `ESliceH`'s slice** at its pointer and length words. -/
theorem evec_eslice {env : EnvH} {M : MachineState} {a sp : Word} {xs : List E} {bs : List Hole}
    (h : EVecAtH M a (xs.map Model.limbs) bs)
    (hb : ∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0)
    (hw : 0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000) :
    ESliceH env sp (M.getMem (a + 8#64)) (M.getMem (a + 16#64)) xs M := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, hl, hle, -, hpl, hbuf, hn, hel, rfl⟩ := h
  have hlay := env.layout
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hl hle hel hpl hbuf hn
  change M.getMem (a + BitVec.ofNat 64 8) = ptr at hp
  change M.getMem (a + BitVec.ofNat 64 16) = _ at hl
  refine ⟨hl, ⟨by rw [hp, List.length_map]; simp only [GenF.Layouts.E.byteSize]; omega, fun k hk => by
    rw [hp]; simpa using (hel k (by simpa using hk) (by rw [hn]; simpa using hk)).1⟩, ?_⟩
  by_cases hx : xs = []
  · exact .inl hx
  · right
    have hx0 : 0 < xs.length := List.length_pos_iff.2 hx
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    · obtain ⟨hb1, hb2, hb3⟩ := hb b (by simp)
      have hal := Shared.le_alignSize (16 * cap)
      rw [hp]
      simp only [GenF.Layouts.E.byteSize]
      refine ⟨by omega, ?_, .inl (by omega)⟩
      rw [inWindow_iff]; left; omega

/-- **A slice's prefix** of `n` elements. -/
theorem eslice_take {env : EnvH} {sp ptr len : Word} {xs : List E} {m : MachineState}
    (h : ESliceH env sp ptr len xs m) {n : Nat} (hn : n ≤ xs.length) :
    ESliceH env sp ptr (BitVec.ofNat 64 n) (xs.take n) m := by
  obtain ⟨-, ⟨hb, hel⟩, hw⟩ := h
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hb hel hw
  refine ⟨by rw [List.length_take, Nat.min_eq_left hn], ⟨?_, fun k hk => ?_⟩, ?_⟩
  · simp only [List.length_map, List.length_take, GenF.Layouts.E.byteSize]; omega
  · simp only [List.length_map, List.length_take] at hk
    have := hel k (by omega)
    simpa [List.getElem_take] using this
  · rcases hw with h0 | ⟨h1, h2, h3⟩
    · exact .inl (by simp [h0])
    · by_cases hx : xs.take n = []
      · exact .inl hx
      right
      have h0 : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · simp [h] at hx
        · exact h
      simp only [List.length_take, Nat.min_eq_left hn, GenF.Layouts.E.byteSize]
      rw [inWindow_iff] at h2 ⊢
      exact ⟨h1, by omega, by omega⟩

/-! ## Between the calls -/

/-- **The memory between the calls**: the allocator with the result's block `⟨q, 48⟩` in use, the words outside the
entry's write set and the saves kept. -/
def St (env : EnvH) (live : List Hole) (q : Nat) (top ret : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  (∃ g, AllocAt env.alloc M g (⟨q, alignSize 48⟩ :: live)) ∧
  (∀ y, ¬ HeapW env live [] (fun _ _ _ => False) regs m y → M.getMem y = m.getMem y) ∧
  (∀ y : Word, top.toNat - 96 ≤ y.toNat → y.toNat < top.toNat → M.getMem y = (mem0 m top ret regs).getMem y) ∧
  env.Static M ∧ WindowsH env top M ∧ M.code = m.code

/-- **What holds from the allocation on**: the template, `dot`'s contract and the stack it needs, the entry, the
result's block `⟨q, 48⟩` at `Qw`, new, and the continuations. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (need : Nat) (Q : State rvIsa → Prop)
    (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) (live : List Hole) (τ : Nat)
    (ws mem : List E) (bw bm : List Hole) (mi bi bs pc mc bcnt : E) (Qw : Word) (q : Nat) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hDot : ∃ nD, DotC env p L.dot.idx nD ∧ 272 + nD ≤ need
  hSI : AbortsH env p L.sliceIndexFail.idx 0
  hPB : AbortsH env p L.panicBoundsCheck.idx 0
  hk : ∀ r' m', HoldsTH.post env
      (fun regs m r' m' => HeapPost env.alloc live [] τ (frameworkP regs m)
        (FrameworkPost ws mem mi bi bs pc mc bcnt live [] τ regs m r' m') m')
      (HeapW env live [] FrameworkOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩
  hstop : ∀ fr st r' m', (r' .x10 = 2 ∧ (¬ Room env.alloc τ (frameworkP regs m) ∨
      FrameworkFail ws mem mi bi bs pc mc bcnt live [] τ regs m)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩
  x2 : regs .x2 = top
  stk : env.stackLimit.toNat + need ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m
  pre : FrameworkPre ws mem bw bm mi bi bs pc mc bcnt live [] τ regs m
  hq : Qw.toNat = q
  qb : env.alloc.bottom ≤ q
  qt : q + alignSize 48 ≤ env.alloc.top
  q8 : q % 8 = 0
  fresh : (⟨q, alignSize 48⟩ : Hole) ∉ live
  rel : PostRel live [] τ (alignSize 48) (⟨q, alignSize 48⟩ :: live)

/-- **`St` survives** a run that writes only the stack below the saves. -/
theorem St.keep {env : EnvH} {live : List Hole} {q : Nat} {top ret : Word} {regs : Reg → Word}
    {m M M' : MachineState} (h : St env live q top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat)
    (hk : ∀ y : Word, ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 96) → M'.getMem y = M.getMem y)
    (hs : env.Static M') (hc : M'.code = M.code) : St env live q top ret regs m M' := by
  obtain ⟨⟨g, hA⟩, hFr, hSv, -, hW, hcd⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hlay := env.layout
  refine ⟨⟨g, allocAt_keep (W := fun y => env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 96) hA
    (fun y hy => hk y hy) fun a ha => ⟨by omega, by omega⟩⟩, fun y hy => ?_, fun y h1 h2 => ?_, hs,
    hW.after (by rw [hc]), hc.trans hcd⟩
  · by_cases hw : env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 96
    · exact absurd (Or.inl ⟨hw.1, by rw [hx2]; omega⟩) hy
    · rw [hk y hw]; exact hFr y hy
  · rw [hk y (by omega)]; exact hSv y h1 h2

/-- **A word of a block in use** lies outside the entry's write set. -/
theorem block_notW {env : EnvH} {live lv : List Hole} {g : LHeap} (hg : GhostOk env.alloc g lv)
    (hl : ∀ b ∈ live, b ∈ lv) {regs : Reg → Word} {m : MachineState} {b : Hole} (hb : b ∈ live) {y : Word}
    (h1 : b.addr ≤ y.toNat) (h2 : y.toNat < b.addr + b.size) :
    ¬ HeapW env live [] (fun _ _ _ => False) regs m y := by
  have hly := env.layout
  have hst := env.stat_le_stack
  have hao := env.alloc_ok.2.2.1
  have hk := hg.2.2.1.block b (hl b hb)
  rw [hg.1, hg.2.1] at hk
  simp only [Hole.stop] at hk
  intro hw
  rcases hw with ⟨hw1, -⟩ | hw | ⟨hw1, hw2⟩ | ⟨-, -, hw⟩
  · omega
  · exact hw
  · omega
  · exact hw ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A `Vec<E>` the entry reads (`EVecRd`)** is kept in `St`'s memory, and its words are the callee's slice. -/
theorem vec_slice {env : EnvH} {live : List Hole} {q : Nat} {top ret : Word} {regs : Reg → Word}
    {m M : MachineState} (h : St env live q top ret regs m M) (hsp : env.stackLimit.toNat ≤ (regs .x2).toNat)
    {a sp : Word} {xs : List E} {bs : List Hole} (hv : EVecRd live (regs .x2) a xs bs m) :
    M.getMem (a + 8#64) = m.getMem (a + 8#64) ∧ M.getMem (a + 16#64) = m.getMem (a + 16#64) ∧
    ESliceH env sp (m.getMem (a + 8#64)) (m.getMem (a + 16#64)) xs M := by
  obtain ⟨⟨g, hA⟩, hFr, -, -, hW, -⟩ := h
  obtain ⟨-, -, -, -, w5, w6, w7, -⟩ := hW.winFacts
  obtain ⟨hR, hE, hbs⟩ := hv
  have hRk := Selectors.readAt_notW (m := m) hA.1 (fun b hb => List.mem_cons_of_mem _ hb) hsp hR
  simp only [GenF.Layouts.Vec.byteSize] at hRk
  have hab : a.toNat + 24 < 2 ^ 64 := by
    rcases hR.2 with h | ⟨b, hb, h1, h2⟩
    · omega
    · have hk := hA.1.2.2.1.block b (List.mem_cons_of_mem _ hb)
      rw [hA.1.1, hA.1.2.1] at hk
      simp only [Hole.stop] at hk
      omega
  have h8 : M.getMem (a + 8#64) = m.getMem (a + 8#64) :=
    hFr _ (hRk _ (by rw [toNat_add_lt (by omega)]; omega) (by rw [toNat_add_lt (by omega)]; omega))
  have h16 : M.getMem (a + 16#64) = m.getMem (a + 16#64) :=
    hFr _ (hRk _ (by rw [toNat_add_lt (by omega)]; omega) (by rw [toNat_add_lt (by omega)]; omega))
  have hE' : EVecAtH M a (xs.map Model.limbs) bs :=
    EVecAtH.keep hE hFr ⟨hRk _ (by simp [GenF.Layouts.Vec.cap]) (by simp [GenF.Layouts.Vec.cap]),
      hRk _ (by simp only [GenF.Layouts.Vec.ptr]; rw [toNat_add_lt (by omega)]; omega)
        (by simp only [GenF.Layouts.Vec.ptr]; rw [toNat_add_lt (by omega)]; omega),
      hRk _ (by simp only [GenF.Layouts.Vec.len]; rw [toNat_add_lt (by omega)]; omega)
        (by simp only [GenF.Layouts.Vec.len]; rw [toNat_add_lt (by omega)]; omega)⟩
      fun b hb x h1 h2 => block_notW hA.1 (fun b hb => List.mem_cons_of_mem _ hb) (hbs b hb).1 h1 h2
  have hs := evec_eslice (env := env) (sp := sp) hE' (fun b hb => by
    have hk := hA.1.2.2.1.block b (List.mem_cons_of_mem _ (hbs b hb).1)
    rw [hA.1.1, hA.1.2.1] at hk
    simp only [Hole.stop] at hk
    exact ⟨by omega, by omega, (hbs b hb).2⟩) ⟨w5, w7⟩
  rw [h8, h16] at hs
  exact ⟨h8, h16, hs⟩

/-- **A capture word** is kept in `St`'s memory. -/
theorem cap_keep {env : EnvH} {live : List Hole} {q : Nat} {top ret : Word} {regs : Reg → Word}
    {m M : MachineState} (h : St env live q top ret regs m M) (hx2 : regs .x2 = top)
    (hsp : env.stackLimit.toNat ≤ top.toNat) (h11 : top.toNat ≤ (regs .x11).toNat)
    (h40 : (regs .x11).toNat + 40 ≤ 0xc0000000) {o : Word} (ho : o.toNat < 40) :
    M.getMem (regs .x11 + o) = m.getMem (regs .x11 + o) := by
  obtain ⟨-, hFr, -, -, hW, -⟩ := h
  obtain ⟨w1, w2, -, -, -, -, -, w8, -⟩ := hW.winFacts
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have e : (regs .x11 + o).toNat = (regs .x11).toNat + o.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  refine hFr _ fun hw => ?_
  rcases hw with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
  · rw [e, hx2] at h; omega
  · exact h
  · rw [e] at h; omega
  · rw [e] at h; omega

/-- **An `E` the entry reads (`ERd`)** is kept in `St`'s memory. -/
theorem e_keep {env : EnvH} {live : List Hole} {q : Nat} {top ret : Word} {regs : Reg → Word}
    {m M : MachineState} (h : St env live q top ret regs m M) (hsp : env.stackLimit.toNat ≤ (regs .x2).toNat)
    {a : Word} {x : E} (hx : ERd live (regs .x2) a x m) :
    M.getMem a = (Model.limbs x).1 ∧ M.getMem (a + 8#64) = (Model.limbs x).2 ∧ a.toNat % 8 = 0 ∧
      inWindow a 16 = true := by
  obtain ⟨⟨g, hA⟩, hFr, -, -, hW, -⟩ := h
  obtain ⟨w1, -, -, -, w5, w6, w7, w8, -⟩ := hW.winFacts
  obtain ⟨hR, hE⟩ := hx
  have hRk := Selectors.readAt_notW (m := m) hA.1 (fun b hb => List.mem_cons_of_mem _ hb) hsp hR
  simp only [GenF.Layouts.E.byteSize] at hRk hR
  have hab : a.toNat + 16 ≤ 0xc0000000 ∧
      (0xa0000000 ≤ a.toNat ∨ (0x10000000 ≤ a.toNat ∧ a.toNat + 16 ≤ 0x78000000)) := by
    rcases hR.2 with h | ⟨b, hb, h1, h2⟩
    · have hlay := env.layout
      omega
    · have hk := hA.1.2.2.1.block b (List.mem_cons_of_mem _ hb)
      rw [hA.1.1, hA.1.2.1] at hk
      simp only [Hole.stop] at hk
      omega
  refine ⟨?_, ?_, hR.1, ?_⟩
  · rw [hFr _ (hRk _ (le_refl _) (by omega))]; simpa [GenF.Layouts.E.c0] using hE.1
  · have e : (a + 8#64).toNat = a.toNat + 8 := toNat_add_lt (by omega)
    rw [hFr _ (hRk _ (by omega) (by omega))]; exact hE.2
  · rw [inWindow_iff]; omega

/-- **A slice kept** by a run that writes only the stack below `top`, for a callee lower on the stack. -/
theorem eslice_keep {env : EnvH} {top sp ptr len : Word} {xs : List E} {M M' : MachineState}
    (h : ESliceH env top ptr len xs M)
    (hk : ∀ y : Word, (y.toNat < env.stackLimit.toNat ∨ top.toNat ≤ y.toNat) → M'.getMem y = M.getMem y)
    (hsp : sp.toNat ≤ top.toNat) : ESliceH env sp ptr len xs M' := by
  obtain ⟨hl, hE, hw⟩ := h
  refine ⟨hl, Selectors.elist_keep (fun y h1 h2 => hk y (by
    rcases hw with h0 | ⟨-, -, h3 | h3⟩
    · subst h0; simp at h2; omega
    · simp only [List.length_map, GenF.Layouts.E.byteSize] at h2 h3; omega
    · omega)) hE, ?_⟩
  rcases hw with h0 | ⟨h1, h2, h3 | h3⟩
  · exact .inl h0
  · exact .inr ⟨h1, h2, .inl h3⟩
  · exact .inr ⟨h1, h2, .inr (by omega)⟩

/-- **Three `E`s on the stack** are the callee's slice. -/
theorem arr_slice3 {env : EnvH} {sp a : Word} {M : MachineState} {x y z : E} (h8 : a.toNat % 8 = 0)
    (hw : inWindow a 48 = true) (hsp : sp.toNat ≤ a.toNat) (hb : a.toNat + 48 < 2 ^ 64)
    (h0 : M.getMem a = (Model.limbs x).1) (h1 : M.getMem (a + 8#64) = (Model.limbs x).2)
    (h2 : M.getMem (a + 16#64) = (Model.limbs y).1) (h3 : M.getMem (a + 24#64) = (Model.limbs y).2)
    (h4 : M.getMem (a + 32#64) = (Model.limbs z).1) (h5 : M.getMem (a + 40#64) = (Model.limbs z).2) :
    ESliceH env sp a 3#64 [x, y, z] M := by
  refine ⟨rfl, ⟨by simp only [List.length_map, List.length_cons, List.length_nil, GenF.Layouts.E.byteSize]; omega,
    fun k hk => ?_⟩, .inr ⟨h8, by simpa [GenF.Layouts.E.byteSize] using hw, .inr hsp⟩⟩
  simp only [List.length_map, List.length_cons, List.length_nil] at hk
  unfold EAtH
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp [BitVec.add_assoc, h0, h1, h2, h3, h4, h5]

/-- **Five `E`s on the stack** are the callee's slice. -/
theorem arr_slice5 {env : EnvH} {sp a : Word} {M : MachineState} {x y z u v : E} (h8 : a.toNat % 8 = 0)
    (hw : inWindow a 80 = true) (hsp : sp.toNat ≤ a.toNat) (hb : a.toNat + 80 < 2 ^ 64)
    (h0 : M.getMem a = (Model.limbs x).1) (h1 : M.getMem (a + 8#64) = (Model.limbs x).2)
    (h2 : M.getMem (a + 16#64) = (Model.limbs y).1) (h3 : M.getMem (a + 24#64) = (Model.limbs y).2)
    (h4 : M.getMem (a + 32#64) = (Model.limbs z).1) (h5 : M.getMem (a + 40#64) = (Model.limbs z).2)
    (h6 : M.getMem (a + 48#64) = (Model.limbs u).1) (h7 : M.getMem (a + 56#64) = (Model.limbs u).2)
    (h8' : M.getMem (a + 64#64) = (Model.limbs v).1) (h9 : M.getMem (a + 72#64) = (Model.limbs v).2) :
    ESliceH env sp a 5#64 [x, y, z, u, v] M := by
  refine ⟨rfl, ⟨by simp only [List.length_map, List.length_cons, List.length_nil, GenF.Layouts.E.byteSize]; omega,
    fun k hk => ?_⟩, .inr ⟨h8, by simpa [GenF.Layouts.E.byteSize] using hw, .inr hsp⟩⟩
  simp only [List.length_map, List.length_cons, List.length_nil] at hk
  unfold EAtH
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp [BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7, h8', h9]

end Rv64mc.ProofF.Bus.Framework
