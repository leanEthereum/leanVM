/-
  Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Cut

  **The states of `walk`'s claim loop** (`<Vec<(StackWeight, E)>>::extend_desugared` over the claims' `FilterMap`,
  the template `GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45`, 100 instructions; a label `k` at
  template pc `2 k`). The frame is 160 bytes: `ra`, `s0` to `s6` saved at `top - 8` down to `top - 64` (`pro`); the
  claim built at `sp` (the `Eq` tag at `sp`, `stack_point`'s result at `sp + 8`, the value at `sp + 64`), the
  placement's two words at `sp + 80` for `stack_point`. Registers: `s0` the vector, `s1 = sp + 8`, `s3` the claims'
  end, `s4` the layout, `s5 = 2^63`; `s6` the next claim (label 17) or `a3` (label 33).

  The cut map, with the registers and slots `liveness.py` reports live there
  (`campaign/faithful/contract-fuzz/run_liveness_extend_claims.log`):

  * label 17 (`I17`): `sp`, `s0`, `s1`, `s3` to `s6` (`St`, `s6` the claim), `s7` to `s11` (`Sv`); dead on purpose:
    `a3` to `a7` (written before their next read: `a3`, `a4` at labels 25 to 27, `a5` to `a7` counted live by the
    calls, which read `a0` to `a4` only).
  * label 33 (`I33`): the above but `s6`, with `a1` (the placements' length), `a2` (their pointer), `a3` (the claim);
    dead on purpose: `a4` to `a7` as at label 17.
  * label 47 (`I47`): `St`, `s2` (the claim), `s6` (the next one), `a0` (the placement); `a5` to `a7` dead as above.
  * label 58 (`I58`, after `stack_point`): `St`, `s2`, `s6`, and the result at `sp + 8` (`EVecAtH`); `a3` to `a7`
    dead as above (written before read, or counted by `memcpy`'s and the reserve's calls).
  * label 66 (`I66`, before the copy): `St`, `s2` (the length), `s6`; `a3` to `a7` dead on purpose (counted live by
    `memcpy`'s call, which reads `a0` to `a2` only); the claim at `sp`, `sp + 8` and `sp + 64` (the escaped slots
    `sp`, `sp + 8`, `sp + 80` are outside the pass: `I66` holds the first two, the third is dead after
    `stack_point`).
  * label 86 (`Iexit`): `sp`, `s7` to `s11`; `a0`, `a1` counted live by the return, which the contract does not
    read: dead on purpose.
  * the saved slots `sp + 96` to `sp + 152` are `St`'s `pro` at every label.

  The log is the pass's plain mode: this file writes registers `R .xN` and slots through `pro`, so the map above is
  checked by hand.

  ## Main definitions

  * `XOut`, `pro`, `Sv`, `Saved`, `preC`, `lenC`, `spent`, `NF`, `St`, `Hs`, `I17`, `I33`, `I47`, `I58`, `I66`,
    `Iexit`, `Fx`

  ## Main results

  * `pro_saved`, `keep_frame`, `preC_succ`, `spent_succ_none`, `spent_succ_some`, `spent_le`
-/

import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Basic
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem
import Rv64mcFaithful.ProofF.Shared.Contracts.StackPoint
import Rv64mcFaithful.ProofF.Shared.Lemmas.Bytes
import Rv64mcFaithful.ProofF.Shared.Lemmas.StackWords
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block
import Rv64mcFaithful.ProofF.Shared.Lemmas.Slice
import Rv64mcFaithful.ProofF.Auto.SiteGrow
import Rv64mcFaithful.ProofF.Heap.Calls
import Rv64mc.GenF.Tmpl.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45

namespace Rv64mc.ProofF.Multilinear.ExtendClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.Hyps (DoReserveSpecT)
open Rv64mc.ProofF.Shared.Contracts (ClaimArrH capTo growsP claimCost extendP ExtendClaimsPre StackPointC
  growsP_mono)
open Rv64mc.GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

/-- **The contract's `Out`**: `self`'s header. -/
abbrev XOut : (Reg → Word) → MachineState → Word → Prop :=
  fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.Vec.byteSize

/-- The memory after the prologue: `ra` and `s0` to `s6`. -/
def pro (m : MachineState) (top : Word) (regs : Reg → Word) : MachineState :=
  (((((((m.setMem (top + 0xfffffffffffffff8#64) (regs .x1)).setMem (top + 0xfffffffffffffff0#64)
    (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)).setMem (top + 0xffffffffffffffe0#64)
    (regs .x18)).setMem (top + 0xffffffffffffffd8#64) (regs .x19)).setMem (top + 0xffffffffffffffd0#64)
    (regs .x20)).setMem (top + 0xffffffffffffffc8#64) (regs .x21)).setMem (top + 0xffffffffffffffc0#64) (regs .x22)

/-- **The frame's top `64` bytes are the prologue's.** -/
def Saved (top : Word) (R0 : Reg → Word) (m0 M : MachineState) : Prop :=
  ∀ a, top + 0xffffffffffffffc0#64 ≤ a → a.toNat < top.toNat → M.getMem a = (pro m0 top R0).getMem a

/-- **The saved registers**, read from a memory that agrees with the prologue's on the frame's top `64` bytes. -/
theorem pro_saved {M m0 : MachineState} {top : Word} {regs : Reg → Word} (ht : 64 ≤ top.toNat)
    (hK : Saved top regs m0 M) :
    M.getMem (top + 0xfffffffffffffff8#64) = regs .x1 ∧ M.getMem (top + 0xfffffffffffffff0#64) = regs .x8 ∧
      M.getMem (top + 0xffffffffffffffe8#64) = regs .x9 ∧ M.getMem (top + 0xffffffffffffffe0#64) = regs .x18 ∧
      M.getMem (top + 0xffffffffffffffd8#64) = regs .x19 ∧ M.getMem (top + 0xffffffffffffffd0#64) = regs .x20 ∧
      M.getMem (top + 0xffffffffffffffc8#64) = regs .x21 ∧ M.getMem (top + 0xffffffffffffffc0#64) = regs .x22 := by
  have hle : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → k ≤ 64 → top + 0xffffffffffffffc0#64 ≤ top + c :=
    fun c k hc hk => by rw [BitVec.le_def, toNat_neg (k := 64) rfl ht, toNat_neg hc (by omega)]; omega
  have hlt : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 64 → (top + c).toNat < top.toNat :=
    fun c k hc h0 hk => by rw [toNat_neg hc (by omega)]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hK _ (hle _ 8 rfl (by omega)) (hlt _ 8 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 16 rfl (by omega)) (hlt _ 16 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 24 rfl (by omega)) (hlt _ 24 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 32 rfl (by omega)) (hlt _ 32 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 40 rfl (by omega)) (hlt _ 40 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 48 rfl (by omega)) (hlt _ 48 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 56 rfl (by omega)) (hlt _ 56 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 64 rfl (by omega)) (hlt _ 64 rfl (by omega) (by omega))]; unfold pro
    simp (disch := decide) only [MachineState.getMem_setMem_eq]

/-- **The frame's top `64` bytes kept by a frame** whose write set misses them. -/
theorem keep_frame {W : Word → Prop} {M M2 m0 : MachineState} {top : Word} {regs : Reg → Word}
    (hK : Saved top regs m0 M) (hF : FrameW W M M2) (ht : 64 ≤ top.toNat)
    (hW : ∀ a, W a → a.toNat < top.toNat - 64 ∨ top.toNat ≤ a.toNat) : Saved top regs m0 M2 :=
  fun a ha hb => by
    rw [hF a fun h => ?_, hK a ha hb]
    rw [BitVec.le_def, toNat_neg (k := 64) rfl ht] at ha
    have := hW a h
    omega

/-! ## The loop's arithmetic -/

/-- **The claims pushed** after the first `j` claims. -/
def preC (l : Model.LayoutRust) (claims : List ColumnClaim) (j : Nat) : List (Model.StackWeightRust × E) :=
  (claims.take j).filterMap (Model.onStackRust l)

/-- **The vector's length** after the first `j` claims, from `len` at entry. -/
def lenC (l : Model.LayoutRust) (claims : List ColumnClaim) (len j : Nat) : Nat := len + (preC l claims j).length

/-- **The allocations of the first `j` claims**: the vector's regrowths and `stack_point`'s. -/
def spent (l : Model.LayoutRust) (claims : List ColumnClaim) (cap len j : Nat) : Nat :=
  growsP GenF.Layouts.StackClaim.byteSize cap (lenC l claims len j) + ((claims.take j).map (claimCost l)).sum

/-- **No claim among the first `j` is past the placements.** -/
def NF (l : Model.LayoutRust) (claims : List ColumnClaim) (j : Nat) : Prop :=
  ∀ c ∈ claims.take j, c.column < l.placements.length

theorem take_succ_get {claims : List ColumnClaim} {j : Nat} {c : ColumnClaim} (hc : claims[j]? = some c) :
    claims.take (j + 1) = claims.take j ++ [c] := by
  rw [List.take_add_one, hc]; rfl

theorem preC_succ {l : Model.LayoutRust} {claims : List ColumnClaim} {j : Nat} {c : ColumnClaim}
    (hc : claims[j]? = some c) : preC l claims (j + 1) = preC l claims j ++ (Model.onStackRust l c).toList := by
  unfold preC
  rw [take_succ_get hc, List.filterMap_append]
  rcases h : Model.onStackRust l c with _ | x <;> simp [h]

theorem NF_succ {l : Model.LayoutRust} {claims : List ColumnClaim} {j : Nat} {c : ColumnClaim}
    (hc : claims[j]? = some c) (h : NF l claims j) (hcol : c.column < l.placements.length) : NF l claims (j + 1) := by
  intro x hx
  rw [take_succ_get hc] at hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.1 hx]; exact hcol

/-- **A claim without a placement** pushes nothing and allocates nothing. -/
theorem spent_succ_none {l : Model.LayoutRust} {claims : List ColumnClaim} {cap len j : Nat} {c : ColumnClaim}
    (hc : claims[j]? = some c) (hn : l.placements.getD c.column none = none) :
    preC l claims (j + 1) = preC l claims j ∧ lenC l claims len (j + 1) = lenC l claims len j ∧
      spent l claims cap len (j + 1) = spent l claims cap len j := by
  have ho : Model.onStackRust l c = none := by unfold Model.onStackRust; rw [hn]; rfl
  have hp : preC l claims (j + 1) = preC l claims j := by rw [preC_succ hc, ho]; simp
  have hcc : claimCost l c = 0 := by unfold claimCost; rw [hn]
  refine ⟨hp, by unfold lenC; rw [hp], ?_⟩
  unfold spent lenC
  rw [hp, take_succ_get hc, List.map_append, List.sum_append]
  simp [hcc]

/-- **A claim with a placement** pushes its `Eq` weight and allocates `stack_point`'s. -/
theorem spent_succ_some {l : Model.LayoutRust} {claims : List ColumnClaim} {cap len j : Nat} {c : ColumnClaim}
    {pl : Model.PlacementRust} (hc : claims[j]? = some c) (hs : l.placements.getD c.column none = some pl) :
    preC l claims (j + 1) = preC l claims j ++ [(.eq (pl.stackPoint c.point l.stackLog), c.value)] ∧
      lenC l claims len (j + 1) = lenC l claims len j + 1 ∧
      spent l claims cap len (j + 1) =
        growsP GenF.Layouts.StackClaim.byteSize cap (lenC l claims len j + 1) +
          ((claims.take j).map (claimCost l)).sum + claimCost l c := by
  have ho : Model.onStackRust l c = some (.eq (pl.stackPoint c.point l.stackLog), c.value) := by
    unfold Model.onStackRust; rw [hs]; rfl
  have hp := preC_succ (l := l) hc
  rw [ho] at hp
  simp only [Option.toList_some] at hp
  have hl : lenC l claims len (j + 1) = lenC l claims len j + 1 := by
    unfold lenC; rw [hp, List.length_append, List.length_singleton]; omega
  refine ⟨hp, hl, ?_⟩
  unfold spent
  rw [hl, take_succ_get hc, List.map_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

/-- **The allocations so far are within the loop's peak**, with the next claim's. -/
theorem spent_le {l : Model.LayoutRust} {claims : List ColumnClaim} {cap len j : Nat} :
    spent l claims cap len j ≤ extendP l claims cap len := by
  unfold spent extendP lenC preC
  have h1 : ((claims.take j).filterMap (Model.onStackRust l)).length ≤
      (claims.filterMap (Model.onStackRust l)).length := by
    have := List.take_append_drop j claims
    conv => rhs; rw [← this]
    rw [List.filterMap_append, List.length_append]; omega
  have h2 : ((claims.take j).map (claimCost l)).sum ≤ (claims.map (claimCost l)).sum := by
    have := List.take_append_drop j claims
    conv => rhs; rw [← this]
    rw [List.map_append, List.sum_append]; omega
  have := growsP_mono GenF.Layouts.StackClaim.byteSize cap (show len + _ ≤ len + _ from Nat.add_le_add_left h1 len)
  omega

/-- **The allocations so far with the next claim's own.** -/
theorem spent_cost_le {l : Model.LayoutRust} {claims : List ColumnClaim} {cap len j : Nat} {c : ColumnClaim}
    (hc : claims[j]? = some c) :
    spent l claims cap len j + claimCost l c ≤ spent l claims cap len (j + 1) := by
  rcases hs : l.placements.getD c.column none with _ | pl
  · have hcc : claimCost l c = 0 := by unfold claimCost; rw [hs]
    rw [(spent_succ_none hc hs).2.2, hcc]; omega
  · rw [(spent_succ_some hc hs).2.2]
    unfold spent
    have := growsP_mono GenF.Layouts.StackClaim.byteSize cap (Nat.le_add_right (lenC l claims len j) 1)
    omega

/-! ## The states -/

/-- **The callee-saved registers the code never writes**, `s7` to `s11`, as at the entry. -/
def Sv (R0 R : Reg → Word) : Prop :=
  R .x23 = R0 .x23 ∧ R .x24 = R0 .x24 ∧ R .x25 = R0 .x25 ∧ R .x26 = R0 .x26 ∧ R .x27 = R0 .x27

/-- **Every state after the prologue**: `sp`, the vector in `s0`, `sp + 8` in `s1`, the claims' end in `s3`, the
layout in `s4`, `2^63` in `s5`, `s7` to `s11` as at the entry; the saved words, the frame since the entry, the
static data, the code. -/
def St (env : EnvH) (top : Word) (R0 : Reg → Word) (m0 : MachineState) (live own : List Hole) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff60#64 ∧ R .x8 = R0 .x10 ∧ R .x9 = top + 0xffffffffffffff68#64 ∧
    R .x19 = m0.getMem (R0 .x11 + 8#64) ∧ R .x20 = m0.getMem (R0 .x11 + 16#64) ∧
    R .x21 = 0x8000000000000000#64 ∧ Sv R0 R ∧ Saved top R0 m0 M ∧
    FrameW (HeapW env live own XOut R0 m0) m0 M ∧ env.Static M ∧ M.code = m0.code

/-- **The exit's state**: `sp`, `s7` to `s11` as at the entry, the saved words, the frame, the static data, the code. -/
def Sx (env : EnvH) (top : Word) (R0 : Reg → Word) (m0 : MachineState) (live own : List Hole) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff60#64 ∧ Sv R0 R ∧ Saved top R0 m0 M ∧ FrameW (HeapW env live own XOut R0 m0) m0 M ∧
    env.Static M ∧ M.code = m0.code

theorem St.sx {env : EnvH} {top : Word} {R0 : Reg → Word} {m0 : MachineState} {live own : List Hole}
    {R : Reg → Word} {M : MachineState} (h : St env top R0 m0 live own R M) : Sx env top R0 m0 live own R M :=
  ⟨h.1, h.2.2.2.2.2.2⟩

/-- **The vector after the first `j` claims**, in `M`: it holds `cs ++ preC j`, owning `bufs`, each fresh (ending
below `τ + S`) or owned at entry; the blocks in use are `bufs` and the entry's but `own`; the top at most `τ + S`; the
capacity `capTo`'s from the entry's. `S` is `spent j` or more. -/
def Hs (env : EnvH) (R0 : Reg → Word) (m0 : MachineState) (cs : List (Model.StackWeightRust × E))
    (claims : List ColumnClaim) (l : Model.LayoutRust) (live own : List Hole) (τ S j : Nat) (M : MachineState) :
    Prop :=
  ∃ g lv bufs, AllocAt env.alloc M g lv ∧ lv.Perm (bufs ++ live.diff own) ∧
    StackClaimsAtH M (R0 .x10) (cs ++ preC l claims j) bufs ∧
    (∀ b ∈ bufs, (b ∉ live ∨ b ∈ own) ∧ (b ∉ live → b.stop ≤ τ + S)) ∧ g.list.hi ≤ τ + S ∧
    memNat M (R0 .x10).toNat = capTo (memNat m0 (R0 .x10).toNat) (lenC l claims cs.length j)

/-- **The fixed facts**: the template, its links, the callees' contracts at the stack `needE`, the allocator, the
stack and windows, the contract's arguments at the entry. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needE : Nat) (top : Word)
    (R0 : Reg → Word) (m0 : MachineState) (cs : List (Model.StackWeightRust × E)) (claims : List ColumnClaim)
    (l : Model.LayoutRust) (cbs : List (List Hole)) (bc : Word) (lbs live own : List Hole) (τ : Nat) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  hS : StackPointC env p L.stackPoint.idx needE
  hM : MemcpyGH env p L.memcpy.idx needE
  hR : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needE
  hO : AbortsH env p L.panicBoundsCheck.idx needE
  room : env.stackLimit.toNat + 160 + needE ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0
  h2 : R0 .x2 = top
  pre : ExtendClaimsPre env cs claims l cbs bc lbs live own τ R0 m0
  heap : HeapPre env.alloc live own τ m0
  st : env.Static m0

section States

variable (env : EnvH) (top : Word) (R0 : Reg → Word) (m0 : MachineState) (cs : List (Model.StackWeightRust × E))
  (claims : List ColumnClaim) (l : Model.LayoutRust) (live own : List Hole) (τ : Nat)

/-- **Label 17**: claim `j` next, its address in `s6`. -/
def I17 (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  j < claims.length ∧ NF l claims j ∧ St env top R0 m0 live own R M ∧
    Hs env R0 m0 cs claims l live own τ (spent l claims (memNat m0 (R0 .x10).toNat) cs.length j) j M ∧
    R .x22 = m0.getMem (R0 .x11) + BitVec.ofNat 64 (48 * j)

/-- **Label 33**: claim `j` next, its address in `a3`, the placements' length and pointer in `a1`, `a2`. -/
def I33 (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  j < claims.length ∧ NF l claims j ∧ St env top R0 m0 live own R M ∧
    Hs env R0 m0 cs claims l live own τ (spent l claims (memNat m0 (R0 .x10).toNat) cs.length j) j M ∧
    R .x13 = m0.getMem (R0 .x11) + BitVec.ofNat 64 (48 * j) ∧ R .x11 = BitVec.ofNat 64 l.placements.length ∧
    R .x12 = m0.getMem (m0.getMem (R0 .x11 + 16#64) + 0x68#64)

/-- **Label 47**: claim `j` (`c`) with the placement `pl`, its address in `s2`, the next one's in `s6`, the
placement's in `a0`. -/
def I47 (j : Nat) (c : ColumnClaim) (pl : Model.PlacementRust) (R : Reg → Word) (M : MachineState) : Prop :=
  claims[j]? = some c ∧ l.placements[c.column]? = some (some pl) ∧ NF l claims (j + 1) ∧
    St env top R0 m0 live own R M ∧
    Hs env R0 m0 cs claims l live own τ (spent l claims (memNat m0 (R0 .x10).toNat) cs.length j) j M ∧
    R .x18 = m0.getMem (R0 .x11) + BitVec.ofNat 64 (48 * j) ∧
    R .x22 = m0.getMem (R0 .x11) + BitVec.ofNat 64 (48 * (j + 1)) ∧
    R .x10 = m0.getMem (m0.getMem (R0 .x11 + 16#64) + 0x68#64) + BitVec.ofNat 64 (24 * c.column)

/-- **Label 58, after `stack_point`**: claim `j` (`c`, placement `pl`) in `s2`, the next one's address in `s6`;
the vector as before the call, `stack_point`'s blocks `spb` new and its result at `sp + 8`. -/
def I58 (j : Nat) (c : ColumnClaim) (pl : Model.PlacementRust) (R : Reg → Word) (M : MachineState) : Prop :=
  claims[j]? = some c ∧ l.placements[c.column]? = some (some pl) ∧ NF l claims (j + 1) ∧
    St env top R0 m0 live own R M ∧
    R .x18 = m0.getMem (R0 .x11) + BitVec.ofNat 64 (48 * j) ∧
    R .x22 = m0.getMem (R0 .x11) + BitVec.ofNat 64 (48 * (j + 1)) ∧
    ∃ g lv bufs spb, AllocAt env.alloc M g lv ∧ lv.Perm (spb ++ (bufs ++ live.diff own)) ∧
      StackClaimsAtH M (R0 .x10) (cs ++ preC l claims j) bufs ∧
      (∀ b ∈ bufs, (b ∉ live ∨ b ∈ own) ∧
        (b ∉ live → b.stop ≤ τ + spent l claims (memNat m0 (R0 .x10).toNat) cs.length j)) ∧
      (∀ b ∈ spb, (b ∉ live ∨ b ∈ own) ∧
        (b ∉ live → b.stop ≤ τ + spent l claims (memNat m0 (R0 .x10).toNat) cs.length j + claimCost l c)) ∧
      g.list.hi ≤ τ + spent l claims (memNat m0 (R0 .x10).toNat) cs.length j + claimCost l c ∧
      memNat M (R0 .x10).toNat = capTo (memNat m0 (R0 .x10).toNat) (lenC l claims cs.length j) ∧
      EVecAtH M (top + 0xffffffffffffff68#64) ((pl.stackPoint c.point l.stackLog).map Model.limbs) spb

/-- **Label 66, before the copy**: the claim built at `sp`, the vector with room for it, the length in `s2`. -/
def I66 (j : Nat) (c : ColumnClaim) (pl : Model.PlacementRust) (R : Reg → Word) (M : MachineState) : Prop :=
  claims[j]? = some c ∧ l.placements[c.column]? = some (some pl) ∧ NF l claims (j + 1) ∧
    St env top R0 m0 live own R M ∧
    R .x22 = m0.getMem (R0 .x11) + BitVec.ofNat 64 (48 * (j + 1)) ∧
    R .x18 = BitVec.ofNat 64 (lenC l claims cs.length j) ∧
    ∃ g lv bufs spb, AllocAt env.alloc M g lv ∧ lv.Perm (spb ++ (bufs ++ live.diff own)) ∧
      StackClaimsAtH M (R0 .x10) (cs ++ preC l claims j) bufs ∧
      (∀ b ∈ bufs, (b ∉ live ∨ b ∈ own) ∧
        (b ∉ live → b.stop ≤ τ + spent l claims (memNat m0 (R0 .x10).toNat) cs.length (j + 1))) ∧
      (∀ b ∈ spb, (b ∉ live ∨ b ∈ own) ∧
        (b ∉ live → b.stop ≤ τ + spent l claims (memNat m0 (R0 .x10).toNat) cs.length (j + 1))) ∧
      g.list.hi ≤ τ + spent l claims (memNat m0 (R0 .x10).toNat) cs.length (j + 1) ∧
      memNat M (R0 .x10).toNat = capTo (memNat m0 (R0 .x10).toNat) (lenC l claims cs.length (j + 1)) ∧
      lenC l claims cs.length j < memNat M (R0 .x10).toNat ∧
      EVecAtH M (top + 0xffffffffffffff68#64) ((pl.stackPoint c.point l.stackLog).map Model.limbs) spb ∧
      M.getMem (top + 0xffffffffffffff60#64) = 0x8000000000000000#64 ∧
      M.getMem (top + 0xffffffffffffffa0#64) = (Model.limbs c.value).1 ∧
      M.getMem (top + 0xffffffffffffffa8#64) = (Model.limbs c.value).2

/-- **Label 86, the exit**: every claim done. -/
def Iexit (R : Reg → Word) (M : MachineState) : Prop :=
  NF l claims claims.length ∧ Sx env top R0 m0 live own R M ∧
    Hs env R0 m0 cs claims l live own τ
      (spent l claims (memNat m0 (R0 .x10).toNat) cs.length claims.length) claims.length M

end States

end Rv64mc.ProofF.Multilinear.ExtendClaims
