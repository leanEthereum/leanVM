/-
  Rv64mc.Proof.Bytecode.BlockMembersW.Sort

  `block_members`' functional proof from the order's indices to the placing loop: the order's indices `0, 1, …`
  written (`loop41W`), then the sort and the result's allocation (`part46W`, from instruction 92, label 46).
  `counting_sort::<usize>`'s functional contract is quantified over its items and the members' position counts, which
  the executor cannot instantiate; `csRead` restates it with both read from memory at the call (`readItems`,
  `readLens`), which are `0, …, N - 1` (the order's words) and the groups' counts (`MemsAt`), so the sorted order is
  `sortOrder`, the model's.

  ## Main definitions

  * `readItems`, `readLens`, `CsPre`, `CsPost`, `sortOrder`, `Extra92W`, `Extra41W`, `LInv41W`

  ## Main results

  * `csRead`, `readItems_eq`, `readLens_eq`, `sortOrder_perm`, `part46W`, `loop41W`
-/

import Rv64mc.Proof.Bytecode.BlockMembersW.Parts

namespace Rv64mc.Proof.Bytecode.BlockMembersW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.AllocT (AllocSpecT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.GroupByWordT (PostT ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.GroupByWordB (lenG)
open Rv64mc.Proof.Bytecode.BlockMembersT (Mem Common slots LInv83 LInv41)
open Rv64mc.Proof.Bytecode.BlockMembersB (PE PEs KeepPos InPos Extra83 PEs.zero)
open Rv64mc.Spec.Bytecode.CountingSortUsize (LensAt lenAt key)
open Rv64mc.Gen.Verifier.Bytecode.BlockMembers (Link tmpl)

/-- The `n` words from `a`, as numbers. -/
def readItems (m : MachineState) (a : Word) (n : Nat) : List Nat :=
  (List.range n).map fun c => (m.getMem (a + BitVec.ofNat 64 (8 * c))).toNat

/-- The `n` members' position counts from `a`. -/
def readLens (m : MachineState) (a : Word) (n : Nat) : List Nat :=
  (List.range n).map fun c => (m.getMem (lenAt a c)).toNat

/-- The sort's precondition without its lists: `PreT`, the result's slot at or above the stack pointer, `ItemsOk`. -/
def CsPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  CountingSortUsizeT.PreT env regs m ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧ CountingSortUsizeB.ItemsOk m regs

/-- The sort's postcondition on the items and counts read at the call. -/
def CsPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  CountingSortUsizeW.PostF env (readItems m (regs .x11) (regs .x12).toNat) (readLens m (regs .x14) (regs .x15).toNat)
    regs m r' m'

theorem buf_lt {env : Env} {m : MachineState} {n a : Word} {s : Nat} (h : BufT env m n a s) :
    a.toNat + s * n.toNat < 2 ^ 64 := by
  have := (env.next m).isLt
  have := a.isLt
  rcases h with h | ⟨-, h, -⟩
  · rw [h]; omega
  · unfold Env.Live at h; rw [Nat.mul_comm]; omega

/-- **The sort's functional contract on the lists read at the call.** -/
theorem csRead {env : Env} {p : Lprog (Op Reg) Reg} {f need : Nat} (h : CountingSortUsizeW.FnT env p f need) :
    HoldsT env p f need (CsPre env) (CsPost env) SretVecOut (Stop := AbortStop) :=
  fun Q ret top rest regs m hpre hstop hk => by
    obtain ⟨⟨h1, h2, h3, h4, ⟨hP, hx, hok⟩, h6⟩, hw⟩ := hpre
    have b1 := buf_lt hP.2.2.2.1
    have b2 := buf_lt hP.2.2.2.2.2.2
    have l1 : (regs .x12).toNat = (readItems m (regs .x11) (regs .x12).toNat).length := by simp [readItems]
    have l2 : (regs .x11).toNat + 8 * ((readItems m (regs .x11) (regs .x12).toNat).map (BitVec.ofNat 64)).length <
        2 ^ 64 := by simp only [readItems, List.length_map, List.length_range]; omega
    have l3 : (regs .x15).toNat = (readLens m (regs .x14) (regs .x15).toNat).length := by simp [readLens]
    have l4 : (regs .x14).toNat + Layouts.KVecU16.byteSize * (readLens m (regs .x14) (regs .x15).toNat).length <
        2 ^ 64 := by simp only [readLens, List.length_map, List.length_range, Layouts.KVecU16.byteSize]; omega
    refine h (readItems m (regs .x11) (regs .x12).toNat) (readLens m (regs .x14) (regs .x15).toNat) Q ret top rest
      regs m ⟨⟨h1, h2, h3, h4, ⟨hP, hx, hok, l1, ⟨l2, fun c hc => ?_⟩, fun x hx => ?_, l3, ⟨l4, fun c hc => ?_⟩⟩,
        h6⟩, hw⟩ hstop hk
    · simp only [readItems, List.getElem_map, List.getElem_range, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · simp only [readItems, List.mem_map] at hx
      obtain ⟨_, -, rfl⟩ := hx
      exact BitVec.isLt _
    · simp only [readLens, List.getElem_map, List.getElem_range, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact ⟨trivial, BitVec.isLt _⟩

theorem lenAt_eq (B : Word) (c : Nat) : B + BitVec.ofNat 64 (32 * c) + 24#64 = lenAt B c := by
  rw [lenAt, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Layouts.KVecU16.byteSize, Layouts.KVecU16.f1, Layouts.Vec.len]
  omega

/-- The order's words `0, …, n - 1` read as items. -/
theorem readItems_eq {M : MachineState} {O : Word} {n : Nat} (hn : n < 2 ^ 64)
    (h : ∀ j, j < n → M.getMem (O + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 j) :
    readItems M O n = List.range n := by
  apply List.ext_getElem (by simp [readItems])
  intro c h1 h2
  simp only [readItems, List.length_map, List.length_range] at h1
  simp only [readItems, List.getElem_map, List.getElem_range]
  rw [h c h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The groups' counts read through `MemsAt`. -/
theorem readLens_eq {M1 M : MachineState} {B : Word} {gs : List (Word × List (BitVec 16))} (hA : MemsAt M1 M B gs) :
    readLens M B gs.length = lensOf gs := by
  apply List.ext_getElem (by simp [readLens, lensOf])
  intro c h1 h2
  simp only [readLens, List.length_map, List.length_range] at h1
  simp only [readLens, lensOf, List.getElem_map, List.getElem_range]
  have := (hA c h1).2.1
  unfold lenG at this
  rw [← lenAt_eq, this]

/-- The model's order of the groups `gs`, `keys` the block's length plus one. -/
def sortOrder (gs : List (Word × List (BitVec 16))) (regs : Reg → Word) : List Nat :=
  Model.countingSortRust (List.range gs.length) ((regs .x12).toNat + 1) (key (lensOf gs))

theorem sortOrder_perm {gs : List (Word × List (BitVec 16))} {regs : Reg → Word}
    (hgs : ∀ j (h : j < gs.length), gs[j].2.length ≤ (regs .x12).toNat) :
    (sortOrder gs regs).Perm (List.range gs.length) :=
  Model.countingSortRust_perm _ _ _ fun x hx => by
    have hx' := List.mem_range.mp hx
    simp only [key, lensOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hx',
      Option.map_some, Option.getD_some]
    exact Nat.lt_succ_of_le (hgs x hx')

theorem acc_zero (gs : List (Word × List (BitVec 16))) (order : List Nat) : acc gs order 0 = ([], gs) := rfl

/-- What the sort's entry (instruction 92) holds beyond `part46`'s hypotheses: `KeepPos`, the groups `PE` (no bound
    on the positions), `M1`'s `NEXT` at most `M`'s, the order's words its indices, the groups `gs` (`MemsAt`). -/
def Extra92W (env : Env) (m M1 : MachineState) (gs : List (Word × List (BitVec 16))) (B N O0 : Word)
    (M : MachineState) : Prop :=
  KeepPos env m M1 B N M ∧ PEs env m M1 (2 ^ 64) B N M B N.toNat ∧ (env.next M1).toNat ≤ (env.next M).toNat ∧
    (∀ j, j < N.toNat → M.getMem (O0 + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 j) ∧ MemsAt M1 M B gs

set_option rv_sym.heap true in
/-- **The sort and the result's block**, from instruction 92 (label 46) to the placing loop or the return, the sorted
    order the model's. -/
theorem part46W {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needS needH : Nat} (hn : 128 ≤ need) (hnA : 128 + needA ≤ need)
    (hnS : 128 + needS ≤ need) (hnH : 128 + needH ≤ need)
    (hal : AllocSpecT env p L.alloc.idx needA)
    (hcs : CountingSortUsizeW.FnT env p L.countingSortUsizeBlockMembersClosure0.idx needS)
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hblk : (regs .x12).toNat < 2 ^ 58) {M1 : MachineState} {gs : List (Word × List (BitVec 16))} {B N O0 : Word}
    (hgl : gs.length = N.toNat) (hgs : ∀ j (h : j < gs.length), gs[j].2.length ≤ (regs .x12).toNat)
    (h166 : ∀ k R M, LInv83W env m M1 top ret regs gs (sortOrder gs regs) B N
      (M.getMem (top + 18446744073709551520#64)) (R .x10) k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 166, ret, top⟩ :: rest, R, M⟩)
    (h206 : ∀ R M, Common env m top ret regs R M → R .x12 = 0#64 → R .x13 = 0#64 → N.toNat = 0 →
      KeepPos env m M1 B N M → (env.next M1).toNat ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Common env m top ret regs R M → R .x9 = N → R .x19 = regs .x12 → R .x11 = O0 → R .x12 = N →
      M.getMem (top + 18446744073709551496#64) = B → BufT env M N O0 8 → N.toNat * 32 < 2 ^ 63 →
      (N.toNat = 0 ∨ ((env.next m).toNat ≤ B.toNat ∧ B.toNat % 8 = 0 ∧
        B.toNat + 32 * N.toNat ≤ (env.next M).toNat)) → MembersT env M B N.toNat →
      Extra92W env m M1 gs B N O0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h9 h19 h11 h12 hB hO hN63 hBf hmB hX
  obtain ⟨hkp, hpg, hNB, hord, hA⟩ := hX
  have hcs' := csRead hcs
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnM := hMem.1.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hMem.1.1
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hcnt : ∀ j, j < N.toNat → (M.getMem (B + BitVec.ofNat 64 (32 * j) + 24#64)).toNat ≤ (regs .x12).toNat :=
    fun j hj => by
      have := (hA j (by omega)).2.1
      unfold lenG at this
      rw [this]; exact hgs j (by omega)
  have hF : True → _ := fun _ => And.intro hA hgl
  clear hA
  have hI := And.intro hcom (And.intro h9 (And.intro h19 (And.intro h11 (And.intro h12 hB))))
  rv_introT hI
  rv_symT hp stop [166, 206] with [hL] using [hcs', hal', hhe]
  -- the sort's `ItemsOk`: item `j` is `j`, a group's index, its count at most the block's length
  · intro j hj
    have hj58 : j < 2 ^ 58 := by omega
    simp only [CountingSortUsizeB.itemAt, CountingSortUsizeB.keyOf, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
      ↓reduceIte]
    rw [hord j hj, hB]
    have hsh : BitVec.ofNat 64 j <<< 5 = BitVec.ofNat 64 (32 * j) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rw [hsh, BitVec.toNat_ofNat, toNat_add_ofNat (by omega)]
    have := hcnt j hj
    refine ⟨by omega, by omega⟩
  all_goals
    have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
    have t104 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := toNat_neg rfl (by omega)
    obtain ⟨hM1, -⟩ := hMem.call_at (K := 56) (F := 128) slots (by omega) (by omega) t128 hret1_14
      (fun a ha => by
        change (top + 18446744073709551512#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551512#64).toNat + 24 at ha
        omega)
      keep1_1 hret1_25 hret1_15
    have hlen : MachineState.getMem m1 (top + 18446744073709551528#64) = N := by
      rw [← hret1_22, (Runtime.SavedT.hdr_at _ _ _).2.2.2.2]; rfl
    have hsh : (N <<< 5).toNat = 32 * N.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hmB1 : MembersT env m1 B N.toNat := hmB.keep (fun a ha => keep1_2 a (.inl (by
        unfold InRange at ha; rcases hBf with h | h <;> omega)) (fun ho => by
        change (top + 18446744073709551512#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551512#64).toNat + 24 at ho
        unfold InRange at ha; rcases hBf with h | h <;> omega))
      (by rcases hBf with h | h <;> omega) hret1_14.1
    have hk1 : ∀ w, InPos env m M1 B N w → MachineState.getMem m1 w = M.getMem w := fun w hw => by
      obtain ⟨-, -, hw3, -⟩ := hw
      exact keep1_2 w (.inl (by omega)) (fun ho => by
        change (top + 18446744073709551512#64).toNat ≤ w.toNat ∧
          w.toNat < (top + 18446744073709551512#64).toNat + 24 at ho
        omega)
    have hnm1 := hret1_14.1
  · -- no groups: the empty result
    exact h206 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1⟩ rfl rfl (by rw [← hlen, hc]; rfl) (hkp.trans hk1)
      (by omega)
  · -- the size `0` with a group: impossible
    rw [hlen] at hc hc_2
    exact absurd (by rw [← hsh, hc_2]; rfl : 32 * N.toNat = 0) (fun h => hc (BitVec.eq_of_toNat_eq (by simp; omega)))
  · rw [hlen, hsh]; omega
  all_goals
    obtain ⟨hM2, -⟩ := hM1.call_below (K := 56) (F := 128) slots (by omega) (by omega) t128 hret2_14 keep2_1
      hret2_19 hret2_15
    have hk2 : ∀ w, InPos env m M1 B N w → MachineState.getMem m2 w = M.getMem w := fun w hw => by
      rw [keep2_2 w (.inl (by obtain ⟨-, -, hw3, -⟩ := hw; omega)), hk1 w hw]
  · -- the placing loop from its first item
    rw [hlen] at hc hret2_18
    rw [hsh] at hret2_18
    have hN0 : N.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq (by simp; omega))
    obtain ⟨hB0, hB8, hBn⟩ := hBf.resolve_left hN0
    obtain ⟨c1, c2, c3, c4, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551512#64 m1
    have e520 : (18446744073709551512#64 + 8#64 : Word) = 18446744073709551520#64 := rfl
    rw [c1, c2, e520] at hret1_19
    rw [c3, hret1_22] at hret1_21
    have hOf := hret1_23.resolve_left hN0
    rw [c4, e520] at hOf hret1_24
    obtain ⟨hOf1, hOf2⟩ := hOf
    obtain ⟨-, -, hO8⟩ := hret1_19.resolve_left (by omega)
    have hO1 : MachineState.getMem m2 (top + 18446744073709551520#64) =
        MachineState.getMem m1 (top + 18446744073709551520#64) :=
      keep2_1 _ (BitVec.le_def.2 (by rw [t128, toNat_neg (k := 96) rfl (by omega)]; omega))
    have hmB2 : MembersT env m2 B N.toNat := hmB1.keep (fun a ha => keep2_2 a (.inl (by
        unfold InRange at ha; have := hret1_14.1; omega)))
      (by omega) hret2_14.1
    have hpg2 : PEs env m M1 (2 ^ 64) B N m2 B N.toNat :=
      (hpg.keep (fun a ha => keep1_2 a (.inl (by unfold InRange at ha; omega)) (fun ho => by
        change (top + 18446744073709551512#64).toNat ≤ a.toNat ∧
          a.toNat < (top + 18446744073709551512#64).toNat + 24 at ho
        unfold InRange at ha; omega)) (by omega)).keep
        (fun a ha => keep2_2 a (.inl (by unfold InRange at ha; omega))) (by omega)
    -- the sorted order: the model's
    obtain ⟨hA, hgl⟩ := hF trivial
    simp only [CountingSortUsizeW.sorted, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_24
    rw [hB, readItems_eq (by omega) hord, ← hgl, readLens_eq hA, toNat_add_ofNat (by omega)] at hret1_24
    have hperm := sortOrder_perm (regs := regs) hgs
    have hol : (sortOrder gs regs).length = N.toNat := by rw [hperm.length_eq, List.length_range, hgl]
    have hoN : ∀ c (h : c < (sortOrder gs regs).length), (sortOrder gs regs)[c] < N.toNat := fun c h => by
      rw [← hgl]; exact List.mem_range.mp (hperm.subset (List.getElem_mem h))
    have hOw : WordsAt m2 (MachineState.getMem m2 (top + 18446744073709551520#64))
        ((sortOrder gs regs).map (BitVec.ofNat 64)) := by
      rw [hO1]
      refine WordsAt.keep hret1_24 fun b hb => keep2_2 b (.inl ?_)
      unfold InRange at hb
      simp only [List.length_map] at hb
      have hol' : (Model.countingSortRust (List.range gs.length) ((regs .x12).toNat + 1)
        (key (lensOf gs))).length = N.toNat := hol
      omega
    have hel2 : CountingSortUsizeB.ElemsBelow m2 (MachineState.getMem m2 (top + 18446744073709551520#64)) N.toNat
        N.toNat := fun c hc' => by
      rw [hOw.2 c (by simp only [List.length_map]; omega), List.getElem_map, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := hoN c (by omega); omega)]
      exact hoN c (by omega)
    have hA2 : MemsAt M1 m2 B gs := hA.keep (by omega) fun b h1 h2 => by
      rw [keep2_2 b (.inl (by have := hret1_14.1; omega)), keep1_2 b (.inl (by omega)) (fun ho => by
        change (top + 18446744073709551512#64).toNat ≤ b.toNat ∧
          b.toNat < (top + 18446744073709551512#64).toNat + 24 at ho
        omega)]
    have hz : N.toNat - (N.toNat - 1 + 1) = 0 := by omega
    refine h166 (N.toNat - 1) _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM2⟩, rfl, hB, rfl, hlen, rfl, ?_, hN63,
      hB0, hB8, ?_, ?_, ?_, hret2_17, by show (r2 .x10).toNat + 32 * N.toNat ≤ _; omega, hmB2, 0, by omega, rfl, ?_,
      ?_, MembersT.zero⟩, ⟨?_, hkp.trans hk2, hpg2, ?_, hel2⟩, hgl, hol, hoN, hOw, ?_, ?_⟩
    · show MachineState.getMem m1 _ <<< 3 = _
      rw [hlen]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
    · rw [hO1]; omega
    · rw [hO1]; exact hO8
    · show _ ≤ (r2 .x10).toNat
      rw [hO1]; omega
    · show (MachineState.getMem m1 _).toNat = _
      rw [hO1]; omega
    · show (r2 .x10 + 8#64).toNat = (r2 .x10).toNat + 8 + 32 * 0
      rw [toNat_add_ofNat (by omega)]
    · rw [hO1]; omega
    · rw [hz]; exact PEs.zero
    · rw [hz, acc_zero]; exact hA2
    · rw [hz, acc_zero]; exact MemsAt.nil
  · -- the empty result, after the allocation
    rw [hlen] at hc
    exact h206 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM2⟩ (by show MachineState.getMem m1 _ = _; rw [hlen, hc])
      rfl (by rw [hc]; rfl) (hkp.trans hk2) (by have := hret2_14.1; omega)

/-- What the order's loop keeps beyond `LInv41`, `k + 1` indices left: the order's block above `M1`'s `NEXT`,
    `KeepPos`, the groups `PE`, the `N - (k + 1)` words written their indices, the groups `gs` (`MemsAt`). -/
def Extra41W (env : Env) (m M1 : MachineState) (gs : List (Word × List (BitVec 16))) (B N O0 : Word) (k : Nat)
    (M : MachineState) : Prop :=
  (env.next M1).toNat ≤ O0.toNat ∧ KeepPos env m M1 B N M ∧ PEs env m M1 (2 ^ 64) B N M B N.toNat ∧
    (∀ j, j < N.toNat - (k + 1) → M.getMem (O0 + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 j) ∧ MemsAt M1 M B gs

/-- The order's head: `LInv41` and `Extra41W`. -/
def LInv41W (env : Env) (m M1 : MachineState) (top ret : Word) (regs : Reg → Word)
    (gs : List (Word × List (BitVec 16))) (B N O0 : Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  LInv41 env m top ret regs B N O0 k R M ∧ Extra41W env m M1 gs B N O0 k M

set_option rv_sym.heap true in
/-- **The order's indices** `0, 1, …` written, from the head to instruction 92 (label 46), with `Extra92W`. -/
theorem loop41W {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 128 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) {M1 : MachineState}
    {gs : List (Word × List (BitVec 16))} {B N O0 : Word} (hgl : gs.length = N.toNat)
    (h92 : ∀ R M, Common env m top ret regs R M → R .x9 = N → R .x19 = regs .x12 → R .x11 = O0 → R .x12 = N →
      M.getMem (top + 18446744073709551496#64) = B → BufT env M N O0 8 → N.toNat * 32 < 2 ^ 63 →
      (N.toNat = 0 ∨ ((env.next m).toNat ≤ B.toNat ∧ B.toNat % 8 = 0 ∧
        B.toNat + 32 * N.toNat ≤ (env.next M).toNat)) → MembersT env M B N.toNat →
      Extra92W env m M1 gs B N O0 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 92, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv41W env m M1 top ret regs gs B N O0 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv41W env m M1 top ret regs gs B N O0) fun k R M hIB ih => ?_
  obtain ⟨hI, hNB, hkp, hpg, hord, hA⟩ := hIB
  have hlay := env.layout
  obtain ⟨hcom, h9, h19, h11, h12, hB, hN63, hB0, hB8, hBO, hO8, hOn, hmB, j, hj, hx13, hx10⟩ := id hI
  obtain ⟨-, -, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnM := hMem.1.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hMem.1.1
  obtain ⟨hM', hnx⟩ := hMem.fresh (a := R .x10) (v := R .x13) slots (by omega) (by omega) (by omega)
  have hmB' : MembersT env (M.setMem (R .x10) (R .x13)) B N.toNat :=
    hmB.keep (Keeps.setMem fun h => by unfold InRange at h; omega) (by omega) (by rw [hnx])
  have hpg' : PEs env m M1 (2 ^ 64) B N (M.setMem (R .x10) (R .x13)) B N.toNat :=
    hpg.keep (Keeps.setMem fun h => by unfold InRange at h; omega) (by omega)
  have hkp' : KeepPos env m M1 B N (M.setMem (R .x10) (R .x13)) :=
    hkp.setMem fun ⟨_, _, h3, _⟩ => by omega
  have hjk : N.toNat - (k + 1) = j := by omega
  rw [hjk] at hord
  have hord' : ∀ j', j' < j + 1 → (M.setMem (R .x10) (R .x13)).getMem (O0 + BitVec.ofNat 64 (8 * j')) =
      BitVec.ofNat 64 j' := fun j' hj' => by
    have ej : (O0 + BitVec.ofNat 64 (8 * j')).toNat = O0.toNat + 8 * j' := toNat_add_ofNat (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | rfl
    · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]; exact hord j' hj'
    · rw [show O0 + BitVec.ofNat 64 (8 * j') = R .x10 from BitVec.eq_of_toNat_eq (by omega),
        MachineState.getMem_setMem_eq]
      exact BitVec.eq_of_toNat_eq (by rw [hx13, BitVec.toNat_ofNat]; omega)
  have hA' : True → MemsAt M1 (M.setMem (R .x10) (R .x13)) B gs := fun _ =>
    hA.keep (by rw [hgl]; omega) fun b h1 h2 => MachineState.getMem_setMem_ne (ne_of_toNat (by rw [hgl] at h2; omega))
  have hI' := And.intro hcom (And.intro h9 (And.intro h19 (And.intro h11 (And.intro h12 hB))))
  clear hI hA
  rv_introT hI'
  rv_symT hp stop [82, 92] with [_hL]
  · -- back to the head
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hc (BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩, rfl, rfl, rfl, rfl, ?_, hN63,
      hB0, hB8, hBO, hO8, by rw [hnx]; exact hOn, hmB', j + 1, by omega, ?_, ?_⟩,
      hNB, hkp', hpg', by rw [show N.toNat - (k - 1 + 1) = j + 1 by omega]; exact hord', hA' trivial⟩
    · rw [MachineState.getMem_setMem_ne (ne_of_toNat (by rw [toNat_neg (k := 120) rfl (by omega)]; omega))]; exact hB
    · show (R .x13 + 1#64).toNat = j + 1
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x10 + 8#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
  · -- past the last index
    have hjN : j + 1 = N.toNat := by
      have h := congrArg BitVec.toNat hc
      rw [toNat_add_ofNat (by omega)] at h; omega
    exact h92 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩ rfl rfl rfl rfl
      (by rw [MachineState.getMem_setMem_ne (ne_of_toNat (by rw [toNat_neg (k := 120) rfl (by omega)]; omega))]
          exact hB)
      (.inr ⟨by omega, by unfold Env.Live; rw [hnx]; omega, hO8⟩) hN63 (.inr ⟨hB0, hB8, by rw [hnx]; omega⟩) hmB'
      ⟨hkp', hpg', by rw [hnx]; omega, fun j' hj' => hord' j' (by omega), hA' trivial⟩

end Rv64mc.Proof.Bytecode.BlockMembersW
