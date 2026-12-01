/-
  Rv64mc.Proof.Bytecode.BlockMembersPartsB

  The parts of `block_members`' proof with no abort (`BlockMembersB`) from its placing loop on, over the total
  proof's (`BlockMembersT`): the contract (`PreB`: the block at most `2^14` words and `Fits` of `bmBudget`; `PostB`:
  the total postcondition, every position of every result element below the block's length `L`, and the positions'
  buffers fresh since the entry (`PosFresh`), which gives `Bytecode::evaluate`'s `PosOwned`), the return
  (`retPartB`) and the placing loop (`loop83B`).

  The positions are tracked from `group_by_word`'s return `M1`: each element (a group, or a result element copied
  from one) has a count at most `L` and either no positions (a group `mem::take` emptied, its pointer `2`) or
  positions in a buffer fresh since the entry, below `M1`'s `NEXT`, apart from the groups' words, and below `L` as
  read in `M1` (`PE`); and every doubleword of such a buffer is `M1`'s (`KeepPos`), since `block_members` writes only
  its frame, the groups' words and the blocks it allocates after `M1`. The placing loop also reads the sorted order's
  words below the groups' count (`counting_sort`'s `PostE`), which passes its bounds check.

  ## Main definitions

  * `bmBudget`, `PreB`, `PosFresh`, `PostB`, `SpecB`, `PE`, `PEs`, `InPos`, `KeepPos`, `LInv83B`

  ## Main results

  * `PosFresh.owned`, `half_keep`, `PEs.keep`, `ret_extra`, `retPartB`, `loop83B`
-/

import Rv64mc.Proof.Bytecode.BlockMembersT
import Rv64mc.Proof.Bytecode.BlockMembersCalleesB
import Rv64mc.Proof.Field.ESumBlockB

namespace Rv64mc.Proof.Bytecode.BlockMembersB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.GroupByWordT (PostT ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.BlockMembersT (PreT Mem Common slots LInv83 step_ok)
open Rv64mc.Proof.Bytecode.BytecodeOkB (PositionsOk)
open Rv64mc.Gen.Verifier.Bytecode.BlockMembers (Link tmpl)

/-- The heap `block_members` may use: `group_by_word`'s `gbBudget`, the order's block and `reserve`'s charge, the
    sort's `csuBudget` and the result's block, each over at most `L` groups, rounded up. -/
def bmBudget (regs : Reg → Word) (_m : MachineState) : Nat := 2100 * (regs .x12).toNat + 25200

/-- The precondition with no abort: `PreT`, the block at most `2^14` words (`Bytecode::new`'s chunks), `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ (regs .x12).toNat ≤ 2 ^ 14 ∧ Fits env bmBudget regs m

/-- **The `n` elements' positions from `q` fresh since `m`**: each element has none (its pointer at most `m`'s
    `NEXT`) or its `2 len` bytes allocated between `m` and `m'`. -/
def PosFresh (env : Env) (m m' : MachineState) (q : Word) (n : Nat) : Prop :=
  ∀ e, e < n →
    ((m'.getMem (q + BitVec.ofNat 64 (32 * e) + 24#64)).toNat = 0 ∧
      (m'.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64)).toNat ≤ (env.next m).toNat) ∨
    env.Fresh m m' (m'.getMem (q + BitVec.ofNat 64 (32 * e) + 16#64))
      (2 * (m'.getMem (q + BitVec.ofNat 64 (32 * e) + 24#64)).toNat)

/-- The postcondition with no abort: the total one, every position of every element below the block's length,
    the positions' buffers fresh since the entry. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧
    PositionsOk m' (vecPtr m' (regs .x10)) (vecLen m' (regs .x10)).toNat (regs .x12).toNat ∧
    PosFresh env m m' (vecPtr m' (regs .x10)) (vecLen m' (regs .x10)).toNat

/-- **`block_members` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) SretVecOut

/-- **`PosFresh` gives `ESumBlockB.PosOwned`** from any stack top, `NEXT` at least `0x10000000`. -/
theorem PosFresh.owned {env : Env} {m m' : MachineState} {q top : Word} {n : Nat} (h : PosFresh env m m' q n)
    (hn : (env.next m).toNat ≤ (env.next m').toNat) : Field.ESumBlockB.PosOwned env m' top q n := fun e he => by
  have := (env.next m').isLt
  rcases h e he with ⟨h0, h1⟩ | ⟨-, h2⟩
  · exact ⟨.inl (by omega), by omega⟩
  · exact ⟨.inl h2, by omega⟩

/-- An element's positions as `block_members` keeps them, from the groups `group_by_word` returned in `M1` (`Bg`,
    `G` of them): count at most `L`, and none (pointer at most `m`'s `NEXT`) or a buffer fresh since `m`, below `M1`'s
    `NEXT`, apart from the groups' words, every position below `L` in `M1`. -/
def PE (env : Env) (m M1 : MachineState) (L : Nat) (Bg G : Word) (M : MachineState) (q : Word) : Prop :=
  (M.getMem (q + 24#64)).toNat ≤ L ∧
    (((M.getMem (q + 24#64)).toNat = 0 ∧ (M.getMem (q + 16#64)).toNat ≤ (env.next m).toNat) ∨
      ((env.next m).toNat ≤ (M.getMem (q + 16#64)).toNat ∧
        (M.getMem (q + 16#64)).toNat + 2 * (M.getMem (q + 24#64)).toNat ≤ (env.next M1).toNat ∧
        ((M.getMem (q + 16#64)).toNat + 2 * (M.getMem (q + 24#64)).toNat ≤ Bg.toNat ∨
          Bg.toNat + 32 * G.toNat ≤ (M.getMem (q + 16#64)).toNat) ∧
        ∀ t, t < (M.getMem (q + 24#64)).toNat →
          (M1.getHalfword (M.getMem (q + 16#64) + BitVec.ofNat 64 (2 * t))).toNat < L))

/-- `PE` of the `n` elements from `q`, `32` bytes apart. -/
def PEs (env : Env) (m M1 : MachineState) (L : Nat) (Bg G : Word) (M : MachineState) (q : Word) (n : Nat) : Prop :=
  ∀ e, e < n → PE env m M1 L Bg G M (q + BitVec.ofNat 64 (32 * e))

/-- A doubleword some positions' buffer of `PE` may hold: aligned, ending above `m`'s `NEXT`, starting below `M1`'s,
    apart from the groups' words. -/
def InPos (env : Env) (m M1 : MachineState) (Bg G w : Word) : Prop :=
  w.toNat % 8 = 0 ∧ (env.next m).toNat ≤ w.toNat + 7 ∧ w.toNat < (env.next M1).toNat ∧
    (w.toNat + 1 ≤ Bg.toNat ∨ Bg.toNat + 32 * G.toNat ≤ w.toNat + 7)

/-- Every such doubleword as in `M1`. -/
def KeepPos (env : Env) (m M1 : MachineState) (Bg G : Word) (M : MachineState) : Prop :=
  ∀ w, InPos env m M1 Bg G w → M.getMem w = M1.getMem w

theorem KeepPos.refl {env : Env} {m M1 : MachineState} {Bg G : Word} : KeepPos env m M1 Bg G M1 :=
  fun _ _ => rfl

/-- `KeepPos` kept by a memory that keeps every such doubleword. -/
theorem KeepPos.trans {env : Env} {m M1 M X : MachineState} {Bg G : Word} (h : KeepPos env m M1 Bg G M)
    (hk : ∀ w, InPos env m M1 Bg G w → X.getMem w = M.getMem w) : KeepPos env m M1 Bg G X :=
  fun w hw => (hk w hw).trans (h w hw)

/-- `KeepPos` kept by a store outside every such doubleword. -/
theorem KeepPos.setMem {env : Env} {m M1 M : MachineState} {Bg G a v : Word} (h : KeepPos env m M1 Bg G M)
    (ha : ¬ InPos env m M1 Bg G a) : KeepPos env m M1 Bg G (M.setMem a v) :=
  h.trans fun _ hw => MachineState.getMem_setMem_ne fun he => ha (he ▸ hw)

/-- **A position of a `PE` element, read through `KeepPos`**: `M1`'s. -/
theorem half_keep {env : Env} {m M1 M : MachineState} {Bg G p : Word} {l t : Nat} (hk : KeepPos env m M1 Bg G M)
    (h1 : (env.next m).toNat ≤ p.toNat) (h2 : p.toNat + 2 * l ≤ (env.next M1).toNat)
    (h3 : p.toNat + 2 * l ≤ Bg.toNat ∨ Bg.toNat + 32 * G.toNat ≤ p.toNat) (ht : t < l) :
    M.getHalfword (p + BitVec.ofNat 64 (2 * t)) = M1.getHalfword (p + BitVec.ofNat 64 (2 * t)) := by
  have := (env.next M1).isLt
  have et : (p + BitVec.ofNat 64 (2 * t)).toNat = p.toNat + 2 * t := toNat_add_ofNat (by omega)
  have hal := toNat_alignToDword (p + BitVec.ofNat 64 (2 * t))
  rw [et] at hal
  simp only [MachineState.getHalfword]
  rw [hk _ ⟨by rw [hal]; omega, by rw [hal]; omega, by rw [hal]; omega, by rw [hal]; omega⟩]

/-- `PE` of an element whose two words are kept. -/
theorem PE.keep {env : Env} {m M1 M X : MachineState} {L : Nat} {Bg G q : Word} (h : PE env m M1 L Bg G M q)
    (h16 : X.getMem (q + 16#64) = M.getMem (q + 16#64)) (h24 : X.getMem (q + 24#64) = M.getMem (q + 24#64)) :
    PE env m M1 L Bg G X q := by
  unfold PE; rw [h16, h24]; exact h

/-- **`PEs` kept** by a memory that keeps the elements' `32 n` bytes. -/
theorem PEs.keep {env : Env} {m M1 M X : MachineState} {L : Nat} {Bg G q : Word} {n : Nat}
    (h : PEs env m M1 L Bg G M q n) (hk : Keeps M X q (32 * n)) (hq : q.toNat + 32 * n < 2 ^ 64) :
    PEs env m M1 L Bg G X q n := fun j hj => by
  have e : (q + BitVec.ofNat 64 (32 * j)).toNat = q.toNat + 32 * j := toNat_add_ofNat (by omega)
  have ek : ∀ o : Nat, o < 32 → X.getMem (q + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) =
      M.getMem (q + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 o) := fun o ho =>
    hk _ ⟨by rw [toNat_add_ofNat (by omega), e]; omega, by rw [toNat_add_ofNat (by omega), e]; omega⟩
  exact (h j hj).keep (ek 16 (by omega)) (ek 24 (by omega))

/-- No elements. -/
theorem PEs.zero {env : Env} {m M1 M : MachineState} {L : Nat} {Bg G q : Word} : PEs env m M1 L Bg G M q 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

/-- **The groups `group_by_word` returns in `M1` are `PE`**: their counts at most `L`, nonempty, their positions'
    buffers fresh since `M0` (whose `NEXT` is the entry's) and apart from the groups' words (`InnerT`), every
    position below `L`. -/
theorem pes_init {env : Env} {m M0 M1 : MachineState} {L : Nat} {B C N : Word}
    (hn0 : env.next M0 = env.next m) (hNC : N.toNat ≤ C.toNat) (hmem : MembersT env M1 B N.toNat)
    (hcnt : ∀ e, e < N.toNat → (M1.getMem (B + BitVec.ofNat 64 (32 * e) + 24#64)).toNat ≤ L)
    (hpos : PositionsOk M1 B N.toNat L)
    (hin : ∀ e, e < N.toNat → 0 < (M1.getMem (B + BitVec.ofNat 64 (32 * e) + 24#64)).toNat ∧
      GroupByWordT.InnerT env M0 M1 B C (B + BitVec.ofNat 64 (32 * e))) :
    PEs env m M1 L B N M1 B N.toNat := fun e he => by
  obtain ⟨h0, hI⟩ := hin e he
  obtain ⟨-, -, hlc, -⟩ := hmem e he
  have hc0 : (M1.getMem (B + BitVec.ofNat 64 (32 * e) + 8#64)).toNat ≠ 0 := by omega
  obtain ⟨i1, i2, i3⟩ := hI.resolve_left hc0
  rw [hn0] at i1
  refine ⟨hcnt e he, .inr ⟨i1, by omega, by omega, fun t ht => hpos e he t ht⟩⟩

/-- **The return's extra conjuncts**: after the result's header `(C, B, n)` is stored in the caller's slot `s`, the
    result's `n` elements, fresh since `m`, keep their positions below `L` and fresh. -/
theorem ret_extra {env : Env} {m M1 M : MachineState} {L : Nat} {Bg G top s B C n : Word}
    (hpe : PEs env m M1 L Bg G M B n.toNat) (hk : KeepPos env m M1 Bg G M)
    (hown : env.Owned m top s 24) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat) (hM1 : (env.next M1).toNat ≤ (env.next M).toNat)
    (hmM : (env.next m).toNat ≤ (env.next M).toNat) (hnC : n.toNat ≤ C.toNat)
    (hfr : C.toNat = 0 ∨ env.Fresh m M B (C.toNat * 32)) :
    let F := ((M.setMem s C).setMem (s + 8#64) B).setMem (s + 16#64) n
    PositionsOk F B n.toNat L ∧ PosFresh env m F B n.toNat := by
  intro F
  have hlay := env.layout
  have s24 := hown.2
  have e8 : (s + 8#64).toNat = s.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (s + 16#64).toNat = s.toNat + 16 := toNat_add_ofNat (by omega)
  have hsep : ∀ a : Word, (env.next m).toNat ≤ a.toNat + 7 → a.toNat < env.heapEnd.toNat → F.getMem a = M.getMem a :=
    fun a h1 h2 => by
      have hsep : s.toNat + 24 ≤ a.toNat + 7 ∨ a.toNat + 8 ≤ s.toNat := by rcases hown.1 with h | h <;> omega
      show MachineState.getMem (MachineState.setMem _ _ _) a = _
      rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne
        (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]
  have hnF : env.next F = env.next M := by
    have hne : ∀ a : Word, a.toNat = s.toNat ∨ a.toNat = s.toNat + 8 ∨ a.toNat = s.toNat + 16 →
        a ≠ env.nextAddr := fun a ha =>
      hown.not_next (by omega) hlim ⟨by omega, by omega⟩
    rw [Tactic.next_setMem (hne _ (.inr (.inr e16))), Tactic.next_setMem (hne _ (.inr (.inl e8))),
      Tactic.next_setMem (hne _ (.inl rfl))]
  rcases Nat.eq_zero_or_pos n.toNat with h0 | h0
  · exact ⟨fun e he => absurd he (by omega), fun e he => absurd he (by omega)⟩
  obtain ⟨hf1, hf2⟩ := hfr.resolve_left (by omega)
  have ea : ∀ e, e < n.toNat → ∀ o, o < 32 → (B + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 o).toNat =
      B.toNat + 32 * e + o := fun e he o ho => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have hw : ∀ e, e < n.toNat → ∀ o, o < 32 → F.getMem (B + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 o) =
      M.getMem (B + BitVec.ofNat 64 (32 * e) + BitVec.ofNat 64 o) := fun e he o ho =>
    hsep _ (by rw [ea e he o ho]; omega) (by rw [ea e he o ho]; omega)
  refine ⟨fun e he t ht => ?_, fun e he => ?_⟩
  · have h24 : F.getMem (B + BitVec.ofNat 64 (32 * e) + 24#64) = _ := hw e he 24 (by omega)
    have h16 : F.getMem (B + BitVec.ofNat 64 (32 * e) + 16#64) = _ := hw e he 16 (by omega)
    rw [h24] at ht
    rw [h16]
    obtain ⟨-, hP⟩ := hpe e he
    rcases hP with ⟨hl0, -⟩ | ⟨p1, p2, p3, p4⟩
    · exact absurd ht (by rw [hl0]; exact Nat.not_lt_zero _)
    · have et := toNat_add_ofNat (a := M.getMem (B + BitVec.ofNat 64 (32 * e) + 16#64)) (k := 2 * t)
        (by have := (env.next M1).isLt; omega)
      have hal := toNat_alignToDword (M.getMem (B + BitVec.ofNat 64 (32 * e) + 16#64) + BitVec.ofNat 64 (2 * t))
      rw [et] at hal
      have hF := hsep (alignToDword (M.getMem (B + BitVec.ofNat 64 (32 * e) + 16#64) + BitVec.ofNat 64 (2 * t)))
        (by omega) (by omega)
      simp only [MachineState.getHalfword] at p4 ⊢
      rw [hF, ← MachineState.getHalfword, half_keep hk p1 p2 p3 ht]
      exact p4 t ht
  · have h24 : F.getMem (B + BitVec.ofNat 64 (32 * e) + 24#64) = _ := hw e he 24 (by omega)
    have h16 : F.getMem (B + BitVec.ofNat 64 (32 * e) + 16#64) = _ := hw e he 16 (by omega)
    rw [h24, h16]
    obtain ⟨-, hP⟩ := hpe e he
    rcases hP with h | ⟨p1, p2, -, -⟩
    · exact .inl h
    · exact .inr ⟨p1, by rw [hnF]; omega⟩

attribute [local irreducible] PostT PostB in
set_option rv_sym.heap true in
/-- **The return**, from instruction 206 (label 103): the result's header `(C, B, n)` stored, the saved registers
    restored; the result's elements `PE`, so `PostB`. -/
theorem retPartB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {need : Nat} (hn : 128 ≤ need)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostB env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hown : env.Owned m top (regs .x10) 24) (hwin : InWin env (regs .x10) 24) (hal : (regs .x10).toNat % 8 = 0)
    {M1 : MachineState} {Bg G : Word} {C B n : Word} :
    ∀ R M, Common env m top ret regs R M → R .x12 = C → R .x10 = B → R .x13 = n →
      n.toNat ≤ C.toNat → C.toNat * 32 < 2 ^ 63 → BufT env M C B 32 →
      (C.toNat = 0 ∨ env.Fresh m M B (C.toNat * 32)) → MembersT env M B n.toNat →
      PEs env m M1 (regs .x12).toNat Bg G M B n.toNat → KeepPos env m M1 Bg G M →
      (env.next M1).toNat ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hcom h12 h10 h13 hnC hC63 hBC hfr hmem hpe hkp hM1
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, -, -, -, hF, hcode, hSt, hsv⟩ := id hcom
  have hI := And.intro hcom (And.intro h12 (And.intro h10 h13))
  rv_introT hI
  rv_symT hp stop [228] with [_hL]
  have hP := fun r' => GroupByWordT.ret_post (r' := r') rfl hown hwin hal (by omega) hF.2.1 hF.1 hW.next_ge hnC
    hC63 hBC hfr hmem
  rv_symT hp with [_hL]
  · have s24 := hown.2
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hne : ∀ a : Word, (regs .x10).toNat ≤ a.toNat → a.toNat < (regs .x10).toNat + 24 →
        a ≠ env.nextAddr := fun a h1 h2 he => by
      rw [he] at h1 h2; have := hW.nextAddr_ge; unfold InWin at hwin; omega
    refine Tactic.frame_out (Tactic.frame_out (Tactic.frame_out hF ?_ (hne _ (by omega) (by omega))) ?_
      (hne _ (by omega) (by omega))) ?_ (hne _ (by omega) (by omega)) <;>
      exact ⟨by omega, by simp only [Layouts.Vec.byteSize]; omega⟩
  · have s24 := hown.2
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    have hrd : vecPtr (((M.setMem (regs .x10) C).setMem (regs .x10 + 8#64) B).setMem
        (regs .x10 + 16#64) n) (regs .x10) = B ∧
        vecLen (((M.setMem (regs .x10) C).setMem (regs .x10 + 8#64) B).setMem
        (regs .x10 + 16#64) n) (regs .x10) = n := by
      refine ⟨?_, MachineState.getMem_setMem_eq⟩
      show MachineState.getMem _ (regs .x10 + 8#64) = _
      rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    have hX := ret_extra (s := regs .x10) hpe hkp hown (by omega) hF.2.1 hM1 hF.1 hnC hfr
    unfold PostB
    rw [hrd.1, hrd.2]
    exact ⟨hP _, hX⟩

/-- One placing pass's seven stores over `M`: group `x` at `e` taken, its words copied to the result's element `j`
    at `q - 8`. -/
def stepMem (M : MachineState) (e q : Word) : MachineState :=
  ((((((M.setMem (e + 8#64) 0#64).setMem (e + 16#64) 2#64).setMem (e + 24#64) 0#64).setMem
    (q + 18446744073709551608#64) (M.getMem e)).setMem q (M.getMem (e + 8#64))).setMem (q + 8#64)
    (M.getMem (e + 16#64))).setMem (q + 16#64) (M.getMem (e + 24#64))

/-- A word apart from the pass's stores is kept. -/
theorem stepMem_rd {M : MachineState} {e q a : Word} (he : e.toNat + 32 < 2 ^ 64) (hq8 : 8 ≤ q.toNat)
    (hq : q.toNat + 24 < 2 ^ 64) (h1 : a.toNat + 8 ≤ e.toNat + 8 ∨ e.toNat + 32 ≤ a.toNat)
    (h2 : a.toNat + 8 ≤ q.toNat - 8 ∨ q.toNat + 24 ≤ a.toNat) : (stepMem M e q).getMem a = M.getMem a := by
  have e8 : (e + 8#64).toNat = e.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (e + 16#64).toNat = e.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (e + 24#64).toNat = e.toNat + 24 := toNat_add_ofNat (by omega)
  have qm : (q + 18446744073709551608#64).toNat = q.toNat - 8 := toNat_neg rfl (by omega)
  have q8 : (q + 8#64).toNat = q.toNat + 8 := toNat_add_ofNat (by omega)
  have q16 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
  simp only [stepMem]
  rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (ne_of_toNat (by omega)), MachineState.getMem_setMem_ne (ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]

/-- The words the pass stores: group `x` emptied, the result's element holding its pointer and count. -/
theorem stepMem_vals {M : MachineState} {e q : Word} (he : e.toNat + 32 < 2 ^ 64) (hq8 : 8 ≤ q.toNat)
    (hq : q.toNat + 24 < 2 ^ 64) (hsep : e.toNat + 32 ≤ q.toNat - 8 ∨ q.toNat + 24 ≤ e.toNat) :
    (stepMem M e q).getMem (e + 16#64) = 2#64 ∧ (stepMem M e q).getMem (e + 24#64) = 0#64 ∧
      (stepMem M e q).getMem (q + 8#64) = M.getMem (e + 16#64) ∧
      (stepMem M e q).getMem (q + 16#64) = M.getMem (e + 24#64) := by
  have e16 : (e + 16#64).toNat = e.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (e + 24#64).toNat = e.toNat + 24 := toNat_add_ofNat (by omega)
  have qm : (q + 18446744073709551608#64).toNat = q.toNat - 8 := toNat_neg rfl (by omega)
  have q8 : (q + 8#64).toNat = q.toNat + 8 := toNat_add_ofNat (by omega)
  have q16 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
  simp only [stepMem]
  refine ⟨?_, ?_, ?_, MachineState.getMem_setMem_eq⟩ <;>
    (repeat rw [MachineState.getMem_setMem_ne (ne_of_toNat (by omega))]) <;> exact MachineState.getMem_setMem_eq

/-- `KeepPos` kept by the pass: its stores are in the groups' words or in the result's block, above `M1`'s
    `NEXT`. -/
theorem stepMem_keepPos {env : Env} {m M1 M : MachineState} {B N e q : Word} (hk : KeepPos env m M1 B N M)
    (he1 : B.toNat ≤ e.toNat) (he2 : e.toNat + 32 ≤ B.toNat + 32 * N.toNat) (hq1 : (env.next M1).toNat + 8 ≤ q.toNat)
    (hq : q.toNat + 24 < 2 ^ 64) (hB : B.toNat + 32 * N.toNat < 2 ^ 64) :
    KeepPos env m M1 B N (stepMem M e q) := by
  have e8 : (e + 8#64).toNat = e.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (e + 16#64).toNat = e.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (e + 24#64).toNat = e.toNat + 24 := toNat_add_ofNat (by omega)
  have qm : (q + 18446744073709551608#64).toNat = q.toNat - 8 := toNat_neg rfl (by omega)
  have q8 : (q + 8#64).toNat = q.toNat + 8 := toNat_add_ofNat (by omega)
  have q16 : (q + 16#64).toNat = q.toNat + 16 := toNat_add_ofNat (by omega)
  have nI : ∀ a : Word, (B.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ B.toNat + 32 * N.toNat) ∨
      (env.next M1).toNat ≤ a.toNat → ¬ InPos env m M1 B N a := fun a ha ⟨_, _, h3, h4⟩ => by omega
  simp only [stepMem]
  exact ((((((hk.setMem (nI _ (by omega))).setMem (nI _ (by omega))).setMem (nI _ (by omega))).setMem
    (nI _ (by omega))).setMem (nI _ (by omega))).setMem (nI _ (by omega))).setMem (nI _ (by omega))

/-- **One pass keeps the extra facts**: the groups and the `j + 1` placed elements `PE`, `KeepPos`, the sorted
    order's words below the groups' count. -/
theorem step_extra {env : Env} {m M1 M : MachineState} {L : Nat} {B N O P e q : Word} {j x : Nat}
    (hge : 0x10000000 ≤ (env.next m).toNat) (hBO : B.toNat + 32 * N.toNat ≤ O.toNat)
    (hOP : O.toNat + 8 * N.toNat ≤ P.toNat) (hPn : P.toNat + 32 * N.toNat < 2 ^ 64)
    (hNB : (env.next M1).toNat ≤ O.toNat) (hpg : PEs env m M1 L B N M B N.toNat) (hpr : PEs env m M1 L B N M P j)
    (hkp : KeepPos env m M1 B N M) (hel : CountingSortUsizeB.ElemsBelow M O N.toNat N.toNat)
    (hj : j < N.toNat) (hx : x < N.toNat) (he : e.toNat = B.toNat + 32 * x) (hq : q.toNat = P.toNat + 8 + 32 * j) :
    PEs env m M1 L B N (stepMem M e q) B N.toNat ∧ PEs env m M1 L B N (stepMem M e q) P (j + 1) ∧
      KeepPos env m M1 B N (stepMem M e q) ∧ CountingSortUsizeB.ElemsBelow (stepMem M e q) O N.toNat N.toNat := by
  obtain ⟨v16, v24, w16, w24⟩ := stepMem_vals (M := M) (e := e) (q := q) (by omega) (by omega) (by omega)
    (by omega)
  have ea : ∀ (Z : Word) (y o : Nat), Z.toNat + 32 * y + o < 2 ^ 64 →
      (Z + BitVec.ofNat 64 (32 * y) + BitVec.ofNat 64 o).toNat = Z.toNat + 32 * y + o := fun Z y o h => by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  refine ⟨fun y hy => ?_, fun y hy => ?_, stepMem_keepPos hkp (by omega) (by omega) (by omega) (by omega) (by omega),
    fun c hc => ?_⟩
  · have f16 := ea B y 16 (by omega)
    have f24 := ea B y 24 (by omega)
    by_cases hxy : y = x
    · subst hxy
      have h16 : B + BitVec.ofNat 64 (32 * y) + 16#64 = e + 16#64 :=
        BitVec.eq_of_toNat_eq (by rw [f16, toNat_add_ofNat (by omega)]; omega)
      have h24 : B + BitVec.ofNat 64 (32 * y) + 24#64 = e + 24#64 :=
        BitVec.eq_of_toNat_eq (by rw [f24, toNat_add_ofNat (by omega)]; omega)
      unfold PE
      rw [h16, h24, v16, v24]
      exact ⟨Nat.zero_le _, .inl ⟨rfl, by simp only [BitVec.toNat_ofNat]; omega⟩⟩
    · exact (hpg y hy).keep (stepMem_rd (by omega) (by omega) (by omega) (by rw [f16]; omega) (by rw [f16]; omega))
        (stepMem_rd (by omega) (by omega) (by omega) (by rw [f24]; omega) (by rw [f24]; omega))
  · have f16 := ea P y 16 (by omega)
    have f24 := ea P y 24 (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hy' | rfl
    · exact (hpr y hy').keep (stepMem_rd (by omega) (by omega) (by omega) (by rw [f16]; omega)
        (by rw [f16]; omega)) (stepMem_rd (by omega) (by omega) (by omega) (by rw [f24]; omega) (by rw [f24]; omega))
    · have h16 : P + BitVec.ofNat 64 (32 * y) + 16#64 = q + 8#64 :=
        BitVec.eq_of_toNat_eq (by rw [f16, toNat_add_ofNat (by omega)]; omega)
      have h24 : P + BitVec.ofNat 64 (32 * y) + 24#64 = q + 16#64 :=
        BitVec.eq_of_toNat_eq (by rw [f24, toNat_add_ofNat (by omega)]; omega)
      have hE := hpg x hx
      have hex : B + BitVec.ofNat 64 (32 * x) = e :=
        BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
      rw [hex] at hE
      unfold PE at hE ⊢
      rw [h16, h24, w16, w24]
      exact hE
  · have fo : (O + BitVec.ofNat 64 (8 * c)).toNat = O.toNat + 8 * c := toNat_add_ofNat (by omega)
    rw [stepMem_rd (by omega) (by omega) (by omega) (by rw [fo]; omega) (by rw [fo]; omega)]
    exact hel c hc

/-- What the placing loop keeps beyond `LInv83`, `k + 1` items left: the sorted order `O` above `M1`'s `NEXT`,
    `KeepPos`, the groups and the `N - (k + 1)` placed elements `PE`, the sorted order's words below `N`. -/
def Extra83 (env : Env) (m M1 : MachineState) (L : Nat) (B N O P : Word) (k : Nat) (M : MachineState) : Prop :=
  (env.next M1).toNat ≤ O.toNat ∧ KeepPos env m M1 B N M ∧ PEs env m M1 L B N M B N.toNat ∧
    PEs env m M1 L B N M P (N.toNat - (k + 1)) ∧ CountingSortUsizeB.ElemsBelow M O N.toNat N.toNat

/-- The placing loop's head with no abort: `LInv83` and `Extra83`. -/
def LInv83B (env : Env) (m M1 : MachineState) (top ret : Word) (regs : Reg → Word) (B N O P : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInv83 env m top ret regs B N O P k R M ∧ Extra83 env m M1 (regs .x12).toNat B N O P k M

set_option rv_sym.heap true in
/-- **The placing loop**, from its head to the return, its bounds check passed by the sorted order's words. -/
theorem loop83B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (_hn : 128 ≤ need) (hnP : 128 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {M1 : MachineState} {B N O P : Word}
    (hret : ∀ R M, Common env m top ret regs R M → R .x12 = N → R .x10 = P → R .x13 = N →
      MembersT env M P N.toNat → N.toNat * 32 < 2 ^ 63 → (env.next m).toNat ≤ P.toNat → P.toNat % 8 = 0 →
      P.toNat + 32 * N.toNat ≤ (env.next M).toNat → PEs env m M1 (regs .x12).toNat B N M P N.toNat →
      KeepPos env m M1 B N M → (env.next M1).toNat ≤ (env.next M).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInv83B env m M1 top ret regs B N O P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 166, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv83B env m M1 top ret regs B N O P) fun k R M hIB ih => ?_
  obtain ⟨hI, hNB, hkp, hpg, hpr, hel⟩ := hIB
  have hlay := env.layout
  obtain ⟨hcom, -, -, -, -, -, -, hN63, hB0, hB8, hBO, hO8, hOP, hP8, hPn, hmB, j, hj, hx13, hx19, hx15, hmP⟩ :=
    id hI
  obtain ⟨-, -, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnM := hMem.1.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hMem.1.1
  have hjk : N.toNat - (k + 1) = j := by omega
  rw [hjk] at hpr
  have hO19 : R .x19 = O + BitVec.ofNat 64 (8 * j) :=
    BitVec.eq_of_toNat_eq (by rw [hx19, toNat_add_ofNat (by omega)])
  -- the bounds check on `members[index]`, which `rv_symT` closes: the sorted order's words are below the count
  have hlt : (MachineState.getMem M (R .x19)).toNat < N.toNat := by rw [hO19]; exact hel j (by omega)
  rv_introT hI
  rv_symT hp stop [166, 206] with [hL] using [hpb]
  all_goals
    have hX := BitVec.lt_def.1 (by assumption : MachineState.getMem M (R .x19) < N)
    have hs : (MachineState.getMem M (R .x19) <<< 5).toNat = 32 * (MachineState.getMem M (R .x19)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have he : (B + MachineState.getMem M (R .x19) <<< 5).toNat =
        B.toNat + 32 * (MachineState.getMem M (R .x19)).toNat := by
      rw [BitVec.toNat_add, hs]; omega
  all_goals try (first
    | (rw [inWindow_iff, toNat_add_ofNat (by omega), he]; omega)
    | (rw [toNat_add_ofNat (by omega), he]; omega)
    | (rw [inWindow_iff, he]; omega)
    | (rw [he]; omega))
  all_goals
    obtain ⟨hM', hnx, hmB', hmP'⟩ := step_ok (x := (MachineState.getMem M (R .x19)).toNat) (j := j) hMem
      (by omega) hB0 hBO hOP hPn hmB hmP (by omega) hX he hx15
    obtain ⟨hpg', hpr', hkp', hel'⟩ := step_extra (M1 := M1) (L := (regs .x12).toNat)
      (x := (MachineState.getMem M (R .x19)).toNat) (j := j) hge hBO hOP (by omega) hNB hpg hpr hkp hel
      (by omega) hX he hx15
    simp only [stepMem] at hpg' hpr' hkp' hel'
  · -- back to the head
    have hk0 : k ≠ 0 := by rintro rfl; exact hc (by decide)
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩, rfl, rfl, rfl, rfl, rfl, ?_,
      hN63, hB0, hB8, hBO, hO8, hOP, hP8, by rw [hnx]; exact hPn, hmB', j + 1, by omega, ?_, ?_, ?_, hmP'⟩,
      hNB, hkp', hpg', by rw [show N.toNat - (k - 1 + 1) = j + 1 by omega]; exact hpr', hel'⟩
    · show BitVec.ofNat 64 (8 * (k + 1)) + 18446744073709551608#64 = BitVec.ofNat 64 (8 * (k - 1 + 1))
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    · show (R .x13 + 1#64).toNat = j + 1
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x19 + 8#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x15 + 32#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
  · -- past the last item
    have hk0 : k = 0 := by
      have h := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h; omega
    subst hk0
    have hjN : j + 1 = N.toNat := by omega
    rw [hjN] at hmP' hpr'
    exact hret _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩ rfl rfl
      (BitVec.eq_of_toNat_eq (by show (R .x13 + 1#64).toNat = _; rw [toNat_add_ofNat (by omega)]; omega)) hmP'
      hN63 (by omega) hP8 (by rw [hnx]; exact hPn) hpr' hkp' (by rw [hnx]; omega)

end Rv64mc.Proof.Bytecode.BlockMembersB
