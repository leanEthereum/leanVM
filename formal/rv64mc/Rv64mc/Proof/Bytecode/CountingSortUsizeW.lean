/-
  Rv64mc.Proof.Bytecode.CountingSortUsizeW

  `counting_sort::<usize, block_members::{closure#0}>(items, keys, key)` returns the model's counting sort of its
  items on their members' position counts (`FnT`): from `CountingSortUsizeT.PreT`, the result's slot at or above the
  stack pointer, `CountingSortUsizeB.ItemsOk` (every item a member's index, its key below `keys`), the items `items` at
  `a1` (`WordsAt`) and the members' position counts `lens` (`CountingSortUsize.LensAt`), it ends with `ClonePostT` and
  the result's buffer holding `Model.countingSortRust items keys (CountingSortUsize.key lens)`, or the run ends with
  `a0 = 2`; and so its windowed partial contract (`specW`, by `holds_abort_code`).

  The proof is `CountingSortUsizeB.totalE`'s with the total contracts of `try_allocate_in` (`TryAllocSpecZT`, which
  gives the zeroed `starts` block) and `alloc` (`AllocSpecT`) for the budgeted ones: the counting and prefix-sum loops
  are `CountingSortUsizeB`'s without the budget's bound on `NEXT` (`LInv1F`, `LInv2F`), and the placing loop carries
  the sorted copy as the model's list after `j` placements (`LInv3F`, `CountingSortW.place`, `wstep`); the key the code
  reads is the model's (`keyOf_eq`).

  ## Main definitions

  * `PreF`, `sorted`, `PostF`, `FnT`, `specW`, `LInv1F`, `LInv2F`, `LInv3F`

  ## Main results

  * `keyOf_eq`, `wstep`, `exitF`, `loop1`, `loop2`, `loop3`, `tail`, `total`, `ofT`
-/

import Rv64mc.Proof.Bytecode.CountingSortUsizeE
import Rv64mc.Proof.Bytecode.CountingSortUsize
import Rv64mc.Proof.Bytecode.CountingSortPairsW
import Rv64mc.Proof.Runtime.TryAllocateInZT

namespace Rv64mc.Proof.Bytecode.CountingSortUsizeW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocSafePost OkBuf)
open Rv64mc.Proof.Runtime.TryAllocateInZT (TryAllocSpecZT)
open Rv64mc.Proof.Runtime.VecHdrT (post_ok copyOut_in)
open Rv64mc.Proof.Bytecode.CountingSortUsizeT
open Rv64mc.Proof.Bytecode.CountingSortUsizeB (itemAt keyOf ItemsOk LInv3B addr_eq' item_read)
open Rv64mc.Proof.Bytecode.CountingSortPairsB (item_keep addrK dword_of_bytes)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (plcG_congr)
open Rv64mc.Proof.Bytecode.StartsB
open Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.Spec.Bytecode.CountingSortUsize (LensAt lenAt key)
open Rv64mc.Gen.Verifier.Bytecode.CountingSortUsizeBlockMembersClosure0 (Link tmpl)

/-- The precondition: `PreT`, the result's slot at or above the stack pointer, `ItemsOk`, the items `items` at `a1`,
    the members' position counts `lens` from `a4`. -/
def PreF (env : Env) (items lens : List Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ ItemsOk m regs ∧ (regs .x12).toNat = items.length ∧
    WordsAt m (regs .x11) (items.map (BitVec.ofNat 64)) ∧ (∀ x ∈ items, x < 2 ^ 64) ∧
    (regs .x15).toNat = lens.length ∧ LensAt m (regs .x14) lens

/-- The model's result: the items sorted on their members' position counts, `keys` (`a3`) keys. -/
def sorted (items lens : List Nat) (regs : Reg → Word) : List Nat :=
  Model.countingSortRust items (regs .x13).toNat (key lens)

/-- The postcondition: `SpecT`'s, and the result's buffer holding `sorted`. -/
def PostF (env : Env) (items lens : List Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ClonePostT env 8 regs m r' m' ∧ WordsAt m' (vecPtr m' (regs .x10)) ((sorted items lens regs).map (BitVec.ofNat 64))

/-- **This `counting_sort`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ items lens, HoldsT env p i need (PreF env items lens) (PostF env items lens) SretVecOut (Stop := AbortStop)

/-- **This `counting_sort`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ items lens, HoldsW env p i need (PreF env items lens) (PostF env items lens) SretVecOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun items lens => (h items lens).holds_abort_code

/-- Item `j`, read in the entry's memory. -/
theorem item_eq {m : MachineState} {regs : Reg → Word} {items : List Nat}
    (hA : WordsAt m (regs .x11) (items.map (BitVec.ofNat 64))) {j : Nat} (hj : j < items.length) :
    itemAt m regs j = BitVec.ofNat 64 items[j] := by
  rw [itemAt, hA.2 j (by simpa using hj), List.getElem_map]

/-- **`keyOf` is the model's key** on the items. -/
theorem keyOf_eq {m : MachineState} {regs : Reg → Word} {items lens : List Nat}
    (hA : WordsAt m (regs .x11) (items.map (BitVec.ofNat 64))) (h64 : ∀ x ∈ items, x < 2 ^ 64)
    (hn : (regs .x12).toNat = items.length) (hl : (regs .x15).toNat = lens.length) (hL : LensAt m (regs .x14) lens)
    (hok : ItemsOk m regs) {j : Nat} (hj : j < items.length) : keyOf m regs j = fk (key lens) items j := by
  have hx := h64 _ (List.getElem_mem hj)
  have hi : items[j] < lens.length := by
    have := (hok j (by omega)).1
    rw [item_eq hA hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
    omega
  rw [fk_of_lt _ hj, keyOf, item_eq hA hj, CountingSortUsize.addr_len _ hx, (hL.2 _ hi).1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (hL.2 _ hi).2, key, List.getD_eq_getElem _ _ hi]

/-- Every item's key is below `keys`, by `ItemsOk`. -/
theorem keys_lt {m : MachineState} {regs : Reg → Word} {items lens : List Nat}
    (hA : WordsAt m (regs .x11) (items.map (BitVec.ofNat 64))) (h64 : ∀ x ∈ items, x < 2 ^ 64)
    (hn : (regs .x12).toNat = items.length) (hl : (regs .x15).toNat = lens.length) (hL : LensAt m (regs .x14) lens)
    (hok : ItemsOk m regs) : ∀ x ∈ items, key lens x < (regs .x13).toNat := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have := (hok j (by omega)).2
  rwa [keyOf_eq hA h64 hn hl hL hok hj, fk_of_lt _ hj] at this

theorem sorted_nil (lens : List Nat) (regs : Reg → Word) : sorted [] lens regs = [] := by
  rw [sorted, ← place_all]
  rfl

/-- **One placing step on the sorted list**: word `v` set to `x`; the store into the block apart. -/
theorem wstep {M : MachineState} {P A Sa it w : Word} {v x : Nat} {l : List Nat}
    (hE : WordsAt M P (l.map (BitVec.ofNat 64))) (hv : v < l.length) (eA : A.toNat = P.toNat + 8 * v)
    (hit : it = BitVec.ofNat 64 x) (hSa : Sa.toNat + 8 ≤ P.toNat) :
    WordsAt ((M.setMem A it).setMem Sa w) P ((l.set v x).map (BitVec.ofNat 64)) := by
  have h1 := hE.1
  simp only [List.length_map] at h1
  refine ⟨by simpa using h1, fun c hc => ?_⟩
  simp only [List.length_map, List.length_set] at hc
  have ea : (P + BitVec.ofNat 64 (8 * c)).toNat = P.toNat + 8 * c := toNat_add_ofNat (by omega)
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), List.getElem_map]
  by_cases e : c = v
  · subst e
    have hA : P + BitVec.ofNat 64 (8 * c) = A := BitVec.eq_of_toNat_eq (by rw [ea, eA])
    rw [hA, MachineState.getMem_setMem_eq, List.getElem_set_self, hit]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), List.getElem_set_ne (Ne.symm e),
      hE.2 c (by simpa using hc), List.getElem_map]

set_option rv_sym.heap true in
/-- **The return**, from instruction 190: `exit` with `PostF`. -/
theorem exitF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {items lens : List Nat} {Q : State rvIsa → Prop} {ret top S : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env items lens) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + 112 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) :
    ∀ R M, Common env m top ret S regs R M → (∀ r, PostF env items lens regs m r M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 190, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hPost
  have hlay := env.layout
  rv_introT hI
  rv_symT hp with [_hL]
  exact ⟨⟨rfl, hI_15, hI_16, hI_17, hI_18, hI_19, hI_20, hI_21, hI_22, hI_23, hI_24, rfl, rfl⟩, hI_25, hI_26, hPost _⟩

/-- The counting loop's head with `k + 1` items left, the block holding the first `j` items' counts. -/
def LInv1F (env : Env) (m : MachineState) (top ret S : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret S regs R M ∧ R .x21 = regs .x11 ∧ R .x22 = regs .x12 <<< 3 ∧ R .x24 = regs .x24 ∧
    ∃ j, j + k + 1 = (regs .x12).toNat ∧ (R .x12).toNat = (regs .x11).toNat + 8 * j ∧ (R .x11).toNat = 8 * (k + 1) ∧
      StartsAt (regs .x13).toNat M S (cntG (keyOf m regs) j)

/-- The prefix sums' head with `k + 1` words left, the first `j` words summed. -/
def LInv2F (env : Env) (m : MachineState) (top ret S : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Common env m top ret S regs R M ∧ R .x21 = regs .x11 ∧ R .x22 = regs .x12 <<< 3 ∧ R .x24 = regs .x24 ∧
    R .x11 = S + 8#64 + regs .x13 <<< 3 ∧
    ∃ j, j + k + 1 = (regs .x13).toNat ∧ (R .x10).toNat = S.toNat + 8 + 8 * j ∧
      StartsAt (regs .x13).toNat M S (preG (keyOf m regs) (regs .x12).toNat j)

/-- The placing loop's head: `LInv3B`, and the sorted copy the model's list after the first `j` placements. -/
def LInv3F (env : Env) (items lens : List Nat) (m : MachineState) (top ret S P : Word) (regs : Reg → Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv3B env m top ret S P regs k R M ∧ ∀ j, j + k + 1 = (regs .x12).toNat →
    WordsAt M P ((place (key lens) items (regs .x13).toNat j).map (BitVec.ofNat 64))

/-- **The prefix sums**, from their head to instruction 114. -/
theorem loop2 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (_hn : 112 ≤ need)
    {Q : State rvIsa → Prop} {ret top S : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (_hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (hk59 : (regs .x13).toNat < 2 ^ 59)
    (hk3 : ∀ R M, (Common env m top ret S regs R M ∧ R .x21 = regs .x11 ∧ R .x22 = regs .x12 <<< 3 ∧
      R .x24 = regs .x24 ∧ StartsAt (regs .x13).toNat M S (plcG (keyOf m regs) (regs .x12).toNat 0)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv2F env m top ret S regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv2F env m top ret S regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hS1, hS2, hS8, hsl, hF, hSt, hcode⟩, -, -, -, -, j, hj, hx10,
    hst⟩ := id hI
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hS1' : 0x10000000 ≤ S.toNat := by omega
  have hS : S.toNat + 8 * ((regs .x13).toNat + 1) < 2 ^ 64 := by omega
  have e8 : (R .x10 + 18446744073709551608#64).toNat = (R .x10).toNat - 8 :=
    Runtime.CloneT.toNat_add_neg (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have e10 : (R .x10 + 8#64).toNat = (R .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have hs : (regs .x13 <<< 3).toNat = 8 * (regs .x13).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e11 : (S + 8#64 + regs .x13 <<< 3).toNat = S.toNat + 8 + 8 * (regs .x13).toNat := by
    rw [BitVec.toNat_add, toNat_add_ofNat (by omega), hs]; omega
  obtain ⟨m1, m2, m3, m4, m5⟩ := store_ok (a := R .x10) (v := MachineState.getMem M (R .x10) +
    MachineState.getMem M (R .x10 + 18446744073709551608#64)) (by omega) hF hSt hcode hsl (by omega) (by omega)
  have eA := addr_eq' (x := R .x10) (b := j + 1) hS (by omega) (by omega)
  have eB : R .x10 + 18446744073709551608#64 = S + BitVec.ofNat 64 (8 * j) :=
    addr_eq' hS (by omega) (by rw [e8]; omega)
  have hst' : StartsAt (regs .x13).toNat (M.setMem (R .x10) (MachineState.getMem M (R .x10) +
      MachineState.getMem M (R .x10 + 18446744073709551608#64))) S
      (preG (keyOf m regs) (regs .x12).toNat (j + 1)) := by
    rw [eB, eA, hst (j + 1) (by omega), hst j (by omega), add_ofNat]
    exact (hst.store hS (by omega)).congr fun c _ => preG_step _ _ j c
  rv_introT hI
  rv_symT hp stop [102, 114] with [_hL]
  · -- back to the head
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e10, e11]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1, by rw [m5]; exact hS2,
      hS8, m1, m2, m3, m4⟩, rfl, rfl, rfl, rfl, j + 1, by omega, ?_, hst'⟩
    simp only [Tactic.rf]; rw [e10]; omega
  · -- past the last word
    have hjk : j + 1 = (regs .x13).toNat := by
      have := congrArg BitVec.toNat hc
      rw [e10, e11] at this
      omega
    exact hk3 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1, by rw [m5]; exact hS2, hS8, m1, m2, m3,
      m4⟩, rfl, rfl, rfl, hst'.congr fun c hc => by rw [hjk]; exact plcG_zero _ hc⟩

set_option rv_sym.heap true in
/-- **The counting loop**, from its head to the prefix sums' head (instruction 102). -/
theorem loop1 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (_hn : 112 ≤ need) (hnP : 112 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top S : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hA : Args env m regs) (hn0 : (regs .x12).toNat ≠ 0)
    (hsr : top.toNat ≤ (regs .x10).toNat) (hok : ItemsOk m regs)
    (hk2 : ∀ R M, LInv2F env m top ret S regs ((regs .x13).toNat - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv1F env m top ret S regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv1F env m top ret S regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨hB1, hk1, hk59, hB2⟩ := hA
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hS1, hS2, hS8, -, hF, -, -⟩, -, -, -, j, hj, hx12, hx11, hst⟩ := id hI
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hsl, -, hSt, hcode⟩ := hI.1
  have hB1' : 0x10000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧
      (regs .x11).toNat % 8 = 0 := by
    rcases hB1 with h | ⟨h1, h2, h3⟩
    · exact absurd h hn0
    · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  have hB2' : (regs .x14).toNat + 32 * (regs .x15).toNat ≤ (env.next m).toNat := by
    rcases hB2 with h | ⟨-, h2, -⟩
    · rw [h]; have := (hok j (by omega)).1; omega
    · unfold Env.Live at h2; omega
  have hS1' : 0x10000000 ≤ S.toNat := by omega
  have hS : S.toNat + 8 * ((regs .x13).toNat + 1) < 2 ^ 64 := by omega
  obtain ⟨hit, hmem⟩ := item_read hF hsr (by omega) hnx hB1'.2.1 hB2' hok (by omega) hx12
  have hkw : (MachineState.getMem M (regs .x14 + MachineState.getMem M (R .x12) <<< 5 + 24#64)).toNat =
      keyOf m regs j := by rw [hit, hmem]; rfl
  have hkj := hok j (by omega)
  have hkw1 : (MachineState.getMem M (regs .x14 + MachineState.getMem M (R .x12) <<< 5 + 24#64) + 1#64).toNat =
      keyOf m regs j + 1 := by rw [toNat_add_ofNat (by omega), hkw]
  have hst' : StartsAt (regs .x13).toNat (M.setMem (S + (MachineState.getMem M (regs .x14 +
      MachineState.getMem M (R .x12) <<< 5 + 24#64) + 1#64) <<< 3) (MachineState.getMem M (S +
      (MachineState.getMem M (regs .x14 + MachineState.getMem M (R .x12) <<< 5 + 24#64) + 1#64) <<< 3) + 1#64)) S
      (cntG (keyOf m regs) (j + 1)) := by
    rw [addrK, hkw1, hst _ (by omega), add_ofNat]
    exact (hst.store hS (by omega)).congr fun c _ => cntG_step _ j c
  rv_introT hI
  -- the bounds checks close against `hkj`, the item a member's index and its key below `keys`
  rv_symT hp stop [66, 102] with [hL] using [hpb]
  · exact (member_ok hB2 hnx hW1 hc).1
  · exact (member_ok hB2 hnx hW1 hc).2
  · refine (start_ok hS1' hS2 hS8 hnM hW1 ?_).1
    rw [succ_toNat hc]; have := BitVec.lt_def.1 hc; omega
  · refine (start_ok hS1' hS2 hS8 hnM hW1 ?_).2.1
    rw [succ_toNat hc]; have := BitVec.lt_def.1 hc; omega
  · refine (start_ok hS1' hS2 hS8 hnM hW1 ?_).1
    rw [succ_toNat hc]; have := BitVec.lt_def.1 hc; omega
  · refine (start_ok hS1' hS2 hS8 hnM hW1 ?_).2.1
    rw [succ_toNat hc]; have := BitVec.lt_def.1 hc; omega
  all_goals
    have hK := BitVec.lt_def.1 hc_2
    have e1 := (start_ok hS1' hS2 hS8 hnM hW1 (K := MachineState.getMem M (regs .x14 +
      MachineState.getMem M (R .x12) <<< 5 + 24#64) + 1#64) (by rw [succ_toNat hc_2]; omega)).2.2
    rw [succ_toNat hc_2] at e1
    obtain ⟨m1, m2, m3, m4, m5⟩ := store_ok (v := MachineState.getMem M (S + (MachineState.getMem M (regs .x14 +
      MachineState.getMem M (R .x12) <<< 5 + 24#64) + 1#64) <<< 3) + 1#64) (by omega) hF hSt hcode hsl
      (by rw [e1]; omega) (by rw [e1]; omega)
    have h8 := Runtime.CloneT.toNat_add_neg (t := R .x11) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  · -- back to the head
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h8]; simp; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1, by rw [m5]; exact hS2,
      hS8, m1, m2, m3, m4⟩, rfl, rfl, rfl, j + 1, by omega, ?_, ?_, hst'⟩
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]; omega
    · simp only [Tactic.rf]; rw [h8]; omega
  · -- past the last item
    have hjn : j + 1 = (regs .x12).toNat := by
      have := congrArg BitVec.toNat hc
      rw [h8] at this
      simp at this
      omega
    exact hk2 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1, by rw [m5]; exact hS2, hS8, m1, m2, m3,
      m4⟩, rfl, rfl, rfl, rfl, 0, by omega,
      by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)],
      hst'.congr fun c _ => by rw [← hjn]; exact preG_zero _ _ c⟩

set_option rv_sym.heap true in
set_option rv_sym.heap true in
/-- **The placing loop**, from its head to the return, each step the model's placement. -/
theorem loop3 {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hn : 112 ≤ need) (hnP : 112 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {items lens : List Nat} {Q : State rvIsa → Prop} {ret top S P : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env items lens) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hA : Args env m regs) (hn0 : (regs .x12).toNat ≠ 0)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24)
    (hal : (regs .x10).toNat % 8 = 0) (hsr : top.toNat ≤ (regs .x10).toNat) (hok : ItemsOk m regs)
    (hWA : WordsAt m (regs .x11) (items.map (BitVec.ofNat 64)))
    (h64 : ∀ x ∈ items, x < 2 ^ 64) (hlen : (regs .x12).toNat = items.length) (hll : (regs .x15).toNat = lens.length)
    (hLs : LensAt m (regs .x14) lens) :
    ∀ k R M, LInv3F env items lens m top ret S P regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv3F env items lens m top ret S P regs) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨hB1, hk1, hk59, hB2⟩ := hA
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, -, -, hS1, hS2, hS8, hsl, hF, hSt, hcode⟩, -, hP1, hP2, hP8, hh0, hh8, hh16, hSP,
    j, hj, hx21, hx22, hst⟩, hArr⟩ := id hI
  have hArr0 := hArr j hj
  clear hArr
  replace hI := hI.1
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hS1' : 0x10000000 ≤ S.toNat := by omega
  have hP1' : 0x10000000 ≤ P.toNat := by omega
  have hS : S.toNat + 8 * ((regs .x13).toNat + 1) < 2 ^ 64 := by omega
  have hB1' : 0x10000000 ≤ (regs .x11).toNat ∧ (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧
      (regs .x11).toNat % 8 = 0 := by
    rcases hB1 with h | ⟨h1, h2, h3⟩
    · exact absurd h hn0
    · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  have hB2' : (regs .x14).toNat + 32 * (regs .x15).toNat ≤ (env.next m).toNat := by
    rcases hB2 with h | ⟨-, h2, -⟩
    · rw [h]; have := (hok j (by omega)).1; omega
    · unfold Env.Live at h2; omega
  obtain ⟨hit, hmem⟩ := item_read hF hsr (by omega) hnx hB1'.2.1 hB2' hok (by omega) hx21
  have hkj := hok j (by omega)
  have hkw : (MachineState.getMem M (regs .x14 + MachineState.getMem M (R .x21) <<< 5 + 24#64)).toNat =
      keyOf m regs j := by rw [hit, hmem]; rfl
  have hv : MachineState.getMem M (S + MachineState.getMem M (regs .x14 + MachineState.getMem M (R .x21) <<< 5 +
      24#64) <<< 3) = BitVec.ofNat 64 (plcG (keyOf m regs) (regs .x12).toNat j (keyOf m regs j)) := by
    rw [addrK, hkw, hst _ (by omega)]
  have hvn : plcG (keyOf m regs) (regs .x12).toNat j (keyOf m regs j) < (regs .x12).toNat :=
    place_lt (keyOf m regs) (by omega)
  have hv64 : plcG (keyOf m regs) (regs .x12).toNat j (keyOf m regs j) < 2 ^ 64 := by omega
  have hst3 : ∀ A v : Word, S.toNat + 8 * ((regs .x13).toNat + 1) ≤ A.toNat →
      StartsAt (regs .x13).toNat ((M.setMem A v).setMem (S + MachineState.getMem M (regs .x14 +
        MachineState.getMem M (R .x21) <<< 5 + 24#64) <<< 3) ((M.setMem A v).getMem (S + MachineState.getMem M
        (regs .x14 + MachineState.getMem M (R .x21) <<< 5 + 24#64) <<< 3) + 1#64)) S
        (plcG (keyOf m regs) (regs .x12).toNat (j + 1)) := by
    intro A v hA
    have h1 := hst.store_ne hS (a := A) (v := v) (.inr hA)
    rw [addrK, hkw, h1 _ (by omega), add_ofNat]
    exact (h1.store hS (by omega)).congr fun c _ => plcG_step _ _ j c
  have hkf : ∀ c, c < (regs .x12).toNat → keyOf m regs c = fk (key lens) items c :=
    fun c hc => CountingSortUsizeW.keyOf_eq hWA h64 hlen hll hLs hok (by omega)
  have hvp : (MachineState.getMem M (S + MachineState.getMem M (regs .x14 + MachineState.getMem M (R .x21) <<< 5 +
      24#64) <<< 3)).toNat =
      plcG (fk (key lens) items) items.length j (fk (key lens) items j) := by
    rw [hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv64, plcG_congr hkf (by omega), hkf j (by omega), hlen]
  have hplace : place (key lens) items (regs .x13).toNat (j + 1) = (place (key lens) items (regs .x13).toNat j).set
      (MachineState.getMem M (S + MachineState.getMem M (regs .x14 + MachineState.getMem M (R .x21) <<< 5 +
      24#64) <<< 3)).toNat (items[j]'(by omega)) := by
    rw [hvp, place_succ (keys_lt hWA h64 hlen hll hLs hok) (by omega)]
  have hpl : (place (key lens) items (regs .x13).toNat j).length = (regs .x12).toNat := by
    rw [place_length (keys_lt hWA h64 hlen hll hLs hok) (by omega), hlen]
  have hit' : MachineState.getMem M (R .x21) = BitVec.ofNat 64 (items[j]'(by omega)) :=
    hit.trans (CountingSortUsizeW.item_eq hWA (by omega))
  clear hvp hkf
  rv_introT hI
  rv_symT hp stop [142, 190] with [hL] using [hpb]
  · exact (member_ok hB2 hnx hW1 hc).1
  · exact (member_ok hB2 hnx hW1 hc).2
  · exact (word_ok (c := (regs .x13).toNat + 1) hS1' hS2 hS8 hnM hW1 (by have := BitVec.le_def.1 hc; omega)).1
  · exact (word_ok (c := (regs .x13).toNat + 1) hS1' hS2 hS8 hnM hW1 (by have := BitVec.le_def.1 hc; omega)).2.1
  · exact (word_ok hP1' hP2 hP8 hnM hW1 (BitVec.lt_def.1 hc)).1
  · exact (word_ok hP1' hP2 hP8 hnM hW1 (BitVec.lt_def.1 hc)).2.1
  all_goals
    have hl := BitVec.le_def.1 hc_2
    have eS := (word_ok (c := (regs .x13).toNat + 1) (K := MachineState.getMem M (regs .x14 +
      MachineState.getMem M (R .x21) <<< 5 + 24#64)) hS1' hS2 hS8 hnM hW1 (by omega)).2.2
  · exact (word_ok (c := (regs .x13).toNat + 1) hS1' hS2 hS8 hnM hW1 (by omega)).1
  · exact (word_ok (c := (regs .x13).toNat + 1) hS1' hS2 hS8 hnM hW1 (by omega)).2.1
  · exact (word_ok (c := (regs .x13).toNat + 1) hS1' hS2 hS8 hnM hW1 (by omega)).1
  · exact (word_ok (c := (regs .x13).toNat + 1) hS1' hS2 hS8 hnM hW1 (by omega)).2.1
  all_goals
    have hx := BitVec.lt_def.1 hc_3
    have eP := (word_ok hP1' hP2 hP8 hnM hW1 hx).2.2
    obtain ⟨m1, m2, m3, m4, m5⟩ := store_ok (v := MachineState.getMem M (R .x21)) (by omega) hF hSt hcode hsl
      (by rw [eP]; omega) (by rw [eP]; omega)
    have k1 := hdr_keep hown (by omega) hnM (by rw [eP]; omega) (by rw [eP]; omega)
    have nS := fun v => store_ok (v := v) (by omega) m2 m3 m4 m1 (by rw [eS]; omega) (by rw [eS, m5]; omega)
    have k2 := hdr_keep hown (by omega) (by rw [m5]; exact hnM) (by rw [eS]; omega) (by rw [eS, m5]; omega)
    have k10 := hdr_keep0 hown (by omega) hnM (by rw [eP]; omega) (by rw [eP]; omega)
    have k20 := hdr_keep0 hown (by omega) (by rw [m5]; exact hnM) (by rw [eS]; omega) (by rw [eS, m5]; omega)
    have h8 := Runtime.CloneT.toNat_add_neg (t := R .x22) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
    have hArr' := fun w => wstep (Sa := S + MachineState.getMem M (regs .x14 +
      MachineState.getMem M (R .x21) <<< 5 + 24#64) <<< 3) (w := w) hArr0 (by rw [hpl]; exact hx) eP hit'
      (by rw [eS]; omega)
    rw [← hplace] at hArr'
  · -- back to the head
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h8]; simp; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1,
      by rw [(nS _).2.2.2.2, m5]; exact hS2, hS8, (nS _).1, (nS _).2.1, (nS _).2.2.1, (nS _).2.2.2.1⟩, rfl, hP1,
      by rw [(nS _).2.2.2.2, m5]; exact hP2, hP8, ?_, ?_, ?_, hSP, j + 1, by omega, ?_, ?_,
      hst3 _ _ (by rw [eP]; omega)⟩, ?_⟩
    · rw [k20, k10]; exact hh0
    · rw [k2 _ 8 (by omega), k1 _ 8 (by omega)]; exact hh8
    · rw [k2 _ 16 (by omega), k1 _ 16 (by omega)]; exact hh16
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]; omega
    · simp only [Tactic.rf]; rw [h8]; omega
    · intro j' hj'
      obtain rfl : j' = j + 1 := by omega
      exact hArr' _
  · -- past the last item
    have hk0 : k = 0 := by
      have := congrArg BitVec.toNat hc
      rw [h8] at this
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hjn : j + 1 = (regs .x12).toNat := by omega
    have hn8 : (regs .x12).toNat * 8 < 2 ^ 63 := by omega
    refine exitF hp hL hk (by omega) hW h16 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hS1,
      by rw [(nS _).2.2.2.2, m5]; exact hS2, hS8, (nS _).1, (nS _).2.1, (nS _).2.2.1, (nS _).2.2.2.1⟩
      fun r => ⟨post_ok hwin hal ?_ ?_ ?_ (.inr ⟨hP1', hP1, by rw [(nS _).2.2.2.2, m5]; omega, hP8⟩) hn8, ?_⟩
    · rw [k20, k10]; exact hh0
    · rw [k2 _ 8 (by omega), k1 _ 8 (by omega)]; exact hh8
    · rw [k2 _ 16 (by omega), k1 _ 16 (by omega)]; exact hh16
    · unfold vecPtr
      rw [show (BitVec.ofNat 64 Layouts.Vec.ptr : Word) = BitVec.ofNat 64 8 from rfl, k2 _ 8 (by omega),
        k1 _ 8 (by omega), hh8, sorted, ← place_all, ← hlen, ← hjn]
      exact hArr' _

set_option rv_sym.heap true in
/-- **From instruction 114**: the sorted copy (`alloc`, `memcpy`) and the result's header, then the placing loop; or,
    with no items, the empty result. -/
theorem tail {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needM needP needH : Nat} (hn : 112 ≤ need) (hnA : 112 + needA ≤ need)
    (hnC : 112 + needM ≤ need) (hnP : 112 + needP ≤ need) (hnH : 112 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hhe : Aborts env p L.handleError.idx needH)
    {items lens : List Nat} {Q : State rvIsa → Prop} {ret top S : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env items lens) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hA : Args env m regs)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24) (hal8 : (regs .x10).toNat % 8 = 0)
    (hsr : top.toNat ≤ (regs .x10).toNat) (hok : ItemsOk m regs)
    (hWA : WordsAt m (regs .x11) (items.map (BitVec.ofNat 64)))
    (h64 : ∀ x ∈ items, x < 2 ^ 64) (hlen : (regs .x12).toNat = items.length) (hll : (regs .x15).toNat = lens.length)
    (hLs : LensAt m (regs .x14) lens) :
    ∀ R M, (Common env m top ret S regs R M ∧ R .x21 = regs .x11 ∧ R .x22 = regs .x12 <<< 3 ∧ R .x24 = regs .x24 ∧
      StartsAt (regs .x13).toNat M S (plcG (keyOf m regs) (regs .x12).toNat 0)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, hS1, hS2, hS8, hsl, hF, hSt, hcode⟩, -, -, -, hst0⟩ := id hI
  obtain ⟨hB1, hk1, hk59, hB2⟩ := id hA
  have hnM := hF.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have t112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 :=
    Runtime.CloneT.toNat_add_neg (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have hsep : (regs .x10).toNat + 24 ≤ top.toNat - 88 ∨ top.toNat ≤ (regs .x10).toNat := by
    rcases hown.1 with h1 | h1 <;> omega
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by have := hown.2; omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by have := hown.2; omega)
  have hs : (regs .x12 <<< 3).toNat = 8 * (regs .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    rcases hB1 with h | ⟨-, h2, -⟩
    · rw [h]
    · unfold Env.Live at h2; omega
  have hS : S.toNat + 8 * ((regs .x13).toNat + 1) < 2 ^ 64 := by omega
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_introT hI
  rv_symT hp stop [142, 190] with [hL] using [hal', hcp, hpb, hhe]
  · -- no items: the empty result
    have hn0 : (regs .x12).toNat = 0 := by rw [hc]; rfl
    obtain ⟨s1, f1, st1, c1, nx1, r0, r8, r16⟩ := hdr3 (v0 := 0#64) (v1 := 8#64) (v2 := 0#64) (by omega) hown hwin
      (fun b hb => hb) hI_25 hI_26 hI_27 ⟨hI_14, hI_15, hI_16, hI_17, hI_18, hI_19, hI_20, hI_21, hI_22, hI_23, hI_24⟩
    exact exitF hp hL hk (by omega) hW h16 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hI_11,
      by rw [nx1]; exact hI_12, hI_13, s1, f1, st1, c1⟩ fun r =>
      ⟨post_ok hwin hal8 (by rw [r0, hc]) r8 (by rw [r16, hc]) (.inl hn0) (by omega),
        by
          have h0 : items = [] := List.length_eq_zero_iff.1 (by omega)
          subst h0
          rw [sorted_nil]
          exact ⟨by simpa using (vecPtr _ _).isLt, fun c hc' => absurd hc' (by simp)⟩⟩
  all_goals
    have hn0 : (regs .x12).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    obtain ⟨a1, a2, a3⟩ : 0x10000000 ≤ (regs .x11).toNat ∧
        (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧ (regs .x11).toNat % 8 = 0 := by
      rcases hB1 with h | ⟨h1, h2, h3⟩
      · exact absurd h hn0
      · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
    have hn1 := hret1_14.1
    have hn2 := hret1_14.2.1
  · -- `memcpy`'s ranges
    clear hst0 hsr hok hWA hLs
    rw [hs]
    refine .inr ⟨.inl ⟨by omega, by omega⟩, .inl (by omega), ?_, .inl (by omega)⟩
    rw [inWindow_iff]; omega
  · -- the placing loop from its first item
    have hF1 : env.Frame top (SretVecOut regs m) m m1 := Tactic.frame_callF hI_25 hret1_14 (by rw [t112]; omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [t112]; omega)))
      ⟨hI_14, hI_15, hI_16, hI_17, hI_18, hI_19, hI_20, hI_21, hI_22, hI_23, hI_24⟩
    obtain ⟨s2, f2, st2, c2, nx2, r0, r8, r16⟩ := hdr3 (v0 := regs .x12) (v1 := r1 .x10) (v2 := 0#64) (by omega)
      hown hwin (fun b hb => hb) hF1 hret1_15 (hret1_19.trans hI_27) hsl1
    have hcout : ∀ b, CopyOut (updReg (Tactic.rf (r1 .x0) L.s2.hi (top + 18446744073709551504#64) (r1 .x3) (r1 .x4)
        (r1 .x5) (r1 .x6) (r1 .x7) (regs .x15) (regs .x13 + 1#64) (r1 .x10) (regs .x11) (regs .x12 <<< 3) (r1 .x13)
        (r1 .x14) (r1 .x15) (r1 .x16) (r1 .x17) (regs .x12) (regs .x14) (regs .x13) (regs .x11) (regs .x12 <<< 3)
        (regs .x10) (r1 .x10) S (regs .x26) (regs .x27) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31)) .x1
        (L.base + 280#64)) (((m1.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) (r1 .x10)).setMem
        (regs .x10 + 16#64) 0#64) b →
        (r1 .x10).toNat ≤ b.toNat ∧ b.toNat < (r1 .x10).toNat + 8 * (regs .x12).toNat :=
      fun b hb => copyOut_in (by exact rfl) (by exact hs) hret1_17 hb
    have hn3 := hret3_14.1
    rw [nx2] at hn3
    have hF3 : env.Frame top (SretVecOut regs m) m m3 := f2.trans hret3_14 (by rw [t112]; omega) fun b hb =>
      Or.inr (Or.inl ⟨by have := hcout b hb; omega, by have := hcout b hb; omega⟩)
    have hsl3 : Slots m3 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep3_1 a (BitVec.le_def.2 (by rw [t112]; omega)) fun hb => by
        have := hcout a hb; omega) s2
    have hk3 : ∀ a : Word, ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24) →
        MachineState.getMem m3 a = _ := fun a ha => keep3_2 a
      (by rw [nx2]; rcases hown.1 with h | h <;> [exact .inl (by omega); exact .inr (by rw [t112]; omega)])
      fun hb => by have := hcout a hb; rcases hown.1 with h | h <;> omega
    obtain ⟨s4, f4, st4, c4, nx4⟩ := out_store (v := regs .x12) (b := regs .x10 + 16#64) (by omega)
      ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩ (Runtime.MemsetT.InWin.sub hwin (by omega) (by omega))
      (by omega) hF3 hret3_15
      (by rw [hret3_19, c2]) hsl3
    have q0 : MachineState.getMem (MachineState.setMem m3 (regs .x10 + 16#64) (regs .x12)) (regs .x10) = regs .x12 := by
      rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
        hk3 _ ⟨by omega, by omega⟩, r0]
    have q8 : MachineState.getMem (MachineState.setMem m3 (regs .x10 + 16#64) (regs .x12)) (regs .x10 + 8#64) =
        r1 .x10 := by
      rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
        hk3 _ ⟨by omega, by omega⟩, r8]
    have sA : StartsAt (regs .x13).toNat m1 S (plcG (keyOf m regs) (regs .x12).toNat 0) :=
      hst0.keep fun b hb => keep1_2 _ (.inl (by rw [addr_toNat hS hb]; omega))
    have hx10 : S.toNat + 8 * ((regs .x13).toNat + 1) ≤ (regs .x10).toNat := by omega
    have sB := ((sA.store_ne hS (a := regs .x10) (v := regs .x12) (.inr hx10)).store_ne hS (a := regs .x10 + 8#64)
      (v := r1 .x10) (.inr (by rw [e8]; omega))).store_ne hS (a := regs .x10 + 16#64) (v := 0#64)
      (.inr (by rw [e16]; omega))
    have sC : StartsAt (regs .x13).toNat m3 S (plcG (keyOf m regs) (regs .x12).toNat 0) :=
      sB.keep fun b hb => keep3_2 _ (.inl (by rw [nx2, addr_toNat hS hb]; omega)) fun hb' => by
        have := hcout _ hb'; rw [addr_toNat hS hb] at this; omega
    have sD := sC.store_ne hS (a := regs .x10 + 16#64) (v := regs .x12) (.inr (by rw [e16]; omega))
    have hd : WordsAt (MachineState.setMem m3 (regs .x10 + 16#64) (regs .x12)) (r1 .x10)
        (items.map (BitVec.ofNat 64)) := by
      refine ⟨by simp only [List.length_map]; omega, fun c hc0 => ?_⟩
      have hc : c < (regs .x12).toNat := by simp only [List.length_map] at hc0; omega
      have eP : (r1 .x10 + BitVec.ofNat 64 (8 * c)).toNat = (r1 .x10).toNat + 8 * c := toNat_add_ofNat (by omega)
      have eI : (regs .x11 + BitVec.ofNat 64 (8 * c)).toNat = (regs .x11).toNat + 8 * c :=
        toNat_add_ofNat (by omega)
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eP, e16]; omega)),
        dword_of_bytes (m := ((m1.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) (r1 .x10)).setMem
          (regs .x10 + 16#64) 0#64) (b := regs .x11 + BitVec.ofNat 64 (8 * c))
          (by rw [eP]; omega) (by rw [eI]; omega) fun k hk => by
            rw [BitVec.add_assoc, BitVec.add_assoc, add_ofNat]
            exact hret3_17 _ (by rw [hs]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eI, e16]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eI, e8]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eI]; omega)),
        keep1_2 _ (.inl (by rw [eI]; omega)), item_keep hF hsr (by omega) hnx (by rw [eI]; omega)]
      exact hWA.2 c hc0
    refine loop3 (S := S) (P := r1 .x10) hp hL hn hnP hpb hk hstop hstk hnx hW h16 hA hn0 hown hwin hal8 hsr hok
      hWA h64 hlen hll hLs      ((regs .x12).toNat - 1) _ _
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hI_11, by rw [nx4]; omega, hI_13, s4, f4, st4, c4⟩, rfl,
        by omega, by rw [nx4]; omega, hret1_17, q0, q8, MachineState.getMem_setMem_eq, by omega, 0, by omega, by rfl,
        ?_, sD⟩, ?_⟩
    · simp only [Tactic.rf]; rw [hs]; omega
    · intro j hj
      obtain rfl : j = 0 := by omega
      exact hd

set_option rv_sym.heap true in
/-- **This `counting_sort` returns the model's counting sort**, with 112 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT needA needM needP needH : Nat} (hnT : 112 + needT ≤ need) (hnA : 112 + needA ≤ need)
    (hnC : 112 + needM ≤ need) (hnP : 112 + needP ≤ need) (hnH : 112 + needH ≤ need)
    (hta : TryAllocSpecZT env p L.tryAllocateInInVerifier.idx needT) (hal : AllocSpecT env p L.alloc.idx needA)
    (hcp : MemcpySpecT env p L.memcpy.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hhe : Aborts env p L.handleError.idx needH) : FnT env p i need := by
  intro items lens
  rv_autoT hp stop [66, 102] with [hL] using [hta, hhe]
  all_goals
    have hlay := env.layout
    rw [hpre_2] at hpre_6
    have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
    obtain ⟨hF0, hS0, hn0, hsl0, hc0⟩ := saved_ok (out := SretVecOut regs m) (ret := ret) (regs := regs) hlim hpre_5
      hpre_4
    simp only [saved] at hF0 hS0 hn0 hsl0 hc0
    have t112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 :=
      Runtime.CloneT.toNat_add_neg (c := 18446744073709551504#64) (k := 112) rfl (by omega)
    have hF1 := hF0.trans hret1_14 (by rw [t112]; omega) fun b hb => Or.inl (by
      unfold TryAllocOut InRange at hb; rw [show ((updReg (Tactic.rf (regs .x0) L.s0.hi (top + 18446744073709551504#64)
        (regs .x3) (regs .x4) (regs .x5) (regs .x6) (regs .x7) (regs .x15) (regs .x13 + 1#64)
        (top + 18446744073709551504#64) (regs .x13 + 1#64) (1#64) (8#64) (8#64) (regs .x15) (regs .x16) (regs .x17)
        (regs .x12) (regs .x14) (regs .x13) (regs .x11) (regs .x22) (regs .x10) (regs .x24) (regs .x25) (regs .x26)
        (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31)) .x1 (L.base + 104#64)) .x10) =
        top + 18446744073709551504#64 from rfl, t112] at hb
      unfold tryAllocBytes at hb; omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [t112]; omega)) fun hb => by
        unfold TryAllocOut InRange at hb; unfold tryAllocBytes at hb
        have : (updReg (Tactic.rf (regs .x0) L.s0.hi (top + 18446744073709551504#64)
          (regs .x3) (regs .x4) (regs .x5) (regs .x6) (regs .x7) (regs .x15) (regs .x13 + 1#64)
          (top + 18446744073709551504#64) (regs .x13 + 1#64) (1#64) (8#64) (8#64) (regs .x15) (regs .x16) (regs .x17)
          (regs .x12) (regs .x14) (regs .x13) (regs .x11) (regs .x22) (regs .x10) (regs .x24) (regs .x25) (regs .x26)
          (regs .x27) (regs .x28) (regs .x29) (regs .x30) (regs .x31)) .x1 (L.base + 104#64)) .x10 =
          top + 18446744073709551504#64 := rfl
        rw [this, t112] at hb; omega) hsl0
    have hk1 : (regs .x13 + 1#64).toNat = (regs .x13).toNat + 1 := toNat_add_ofNat (by omega)
    obtain ⟨-, hok⟩ := hret1_17 hc_1
    obtain ⟨-, hzc⟩ := hret1_16 hc_1
    rw [hk1, show (8#64 : Word).toNat = 8 from rfl, ptr_slot] at hok
    obtain ⟨-, -, hfr, hS8⟩ := hok.resolve_left (by omega)
    unfold Env.Fresh at hfr
    rw [hn0] at hfr
    have hA : Args env m regs := ⟨hpre_10, hpre_11, hpre_12, hpre_13⟩
    have hown : env.Owned m top (regs .x10) 24 := ⟨hpre_6, hpre_7⟩
    have hsr : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_14
    have hfin := tail (S := m1.getMem (top + 18446744073709551520#64)) hp hL (by omega) hnA hnC hnP hnH hal hcp hpb hhe
      hk hstop hpre_3 hpre_5 hpre_23 hpre_22 hA hown hpre_8 hpre_9 hsr hpre_15 hpre_17 hpre_18 hpre_16 hpre_19
      ⟨hpre_20, hpre_21⟩
    have h2 := loop2 hp hL (by omega) hpre_3 hpre_5 hpre_23 hpre_12 hfin
    have hge := hpre_23.next_ge
    have hS2 : (m1.getMem (top + 18446744073709551520#64)).toNat + 8 * ((regs .x13).toNat + 1) ≤
        (env.next m1).toNat := by omega
    have hc1 := hret1_19.trans hc0
    have hz : StartsAt (regs .x13).toNat m1 (m1.getMem (top + 18446744073709551520#64)) (fun _ => 0) := by
      rw [hk1, show (8#64 : Word).toNat = 8 from rfl, ptr_slot] at hzc
      obtain ⟨-, -, -, hzz⟩ := hzc.resolve_left (by omega)
      exact starts_zero hS8 (by omega) fun k hk => hzz (by decide) k (by omega)
  · -- no items: the prefix sums
    have hn0 : (regs .x12).toNat = 0 := by rw [hc]; rfl
    exact h2 ((regs .x13).toNat - 1) _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hfr.1, hS2, hS8, hsl1,
      hF1, hret1_15, hc1⟩, rfl, rfl, rfl, rfl, 0, by omega,
      by simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)],
      hz.congr fun c _ => by simp [hn0, preG, below, cnt]⟩
  · -- the counting loop from its first item
    have hn0' : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    have hB := hpre_10.resolve_left hn0'
    unfold Env.Live at hB
    have hs : (regs .x12 <<< 3).toNat = 8 * (regs .x12).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    exact loop1 hp hL (by omega) hnP hpb hstop hpre_3 hpre_5 hpre_23 hpre_22 hA hn0' hsr hpre_15 (h2 _)
      ((regs .x12).toNat - 1) _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hfr.1, hS2, hS8, hsl1, hF1, hret1_15, hc1⟩, rfl,
        rfl, rfl, 0, by omega, by simp only [Tactic.rf]; omega, by simp only [Tactic.rf]; rw [hs]; omega,
        hz.congr fun c _ => (cntG_zero _ c).symm⟩




end Rv64mc.Proof.Bytecode.CountingSortUsizeW

/-- info: 'Rv64mc.Proof.Bytecode.CountingSortUsizeW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.CountingSortUsizeW.total
