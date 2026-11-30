/-
  Rv64mc.Proof.Bytecode.BytecodeNewW.Base

  What `Bytecode::new`'s functional proof (`BytecodeNewW`) shares: the contract (`PreF`, `PostF`, `FnT`, `specW`,
  `ofT`), the contract of `block_members` it uses (`BmT`: `BlockMembersW.FnT` with the result's pointer at most
  `NEXT` when it has no capacity, `EmptyPtr`, which `BlockMembersW.PostF` does not state and `Spec.Walk.BlockAt` asks
  of an empty block), the slice's chunks (`chunk`, `chunksW_eq`), and a block in memory as the result reads it
  (`Spec.Walk.BlockAt`) with its buffers from `lo` on (`BlockLo`): built from `block_members`' postcondition
  (`blockW_of`), moved to another header and kept by a memory that keeps everything from `lo` up to `NEXT`
  (`block_move`).

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`, `EmptyPtr`, `BmT`, `chunk`, `BlockLo`, `BlockW`

  ## Main results

  * `ofT`, `bmT_of`, `chunksW_eq`, `chunksW_length`, `chunksW_getElem`, `halves_keep`, `member_keep`, `block_move`,
    `blockW_of`, `bytes_keep`, `tag_eq`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewB
import Rv64mc.Proof.Bytecode.BlockMembersW.Base
import Rv64mc.Spec.Bytecode.New
import Rv64mc.Core.HoldsOfHoldsTStop
import Rv64mc.Core.HoldsTOfHolds

namespace Rv64mc.Proof.Bytecode.BytecodeNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Transcript (ArrayAt LiveVecAt)
open Rv64mc.Spec.Walk (BlockAt MemberAt HalvesAt)
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)

/-! ## The contract -/

/-- The functional precondition: `BytecodeNewT.PreT`, the result's slot at or above the stack pointer (a caller's
    frame, so apart from the slice). -/
def PreF (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  BytecodeNewT.PreT env ws regs m ∧ (regs .x2).toNat ≤ (regs .x10).toNat

/-- The functional postcondition: `BytecodeNewT.PostT`, and the result `Model.newRust ws`. -/
def PostF (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  BytecodeNewT.PostT env regs m r' m' ∧ Spec.Bytecode.New.ResultBytecodeAt env m' (regs .x10) (Model.newRust ws)

/-- **`Bytecode::new`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (PreF env ws) (PostF env ws) (Spec.Whir.SretOut 64) (Stop := AbortStop)

/-- **`Bytecode::new`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsW env p i need (PreF env ws) (PostF env ws) (Spec.Whir.SretOut 64)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun ws => (h ws).holds_abort_code

/-! ## `block_members`' contract -/

/-- The `Vec` at `a0`, when it has no capacity, points at most at `NEXT` (its dangling pointer is `8`). -/
def EmptyPtr (env : Env) (regs : Reg → Word) (m' : MachineState) : Prop :=
  (vecCap m' (regs .x10)).toNat = 0 → (vecPtr m' (regs .x10)).toNat ≤ (env.next m').toNat

/-- **`block_members`' functional total contract with `EmptyPtr`.** -/
def BmT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ block, HoldsT env p i need (BlockMembersW.PreF env block)
    (fun regs m r' m' => BlockMembersW.PostF env block regs m r' m' ∧ EmptyPtr env regs m') SretVecOut
    (Stop := AbortStop)

/-- `BmT` from `BlockMembersW.FnT` and a partial contract of `EmptyPtr`. -/
theorem bmT_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : BlockMembersW.FnT env p i need)
    (h0 : ∀ block, Holds env p i need (BlockMembersW.PreF env block) (fun regs _ _ m' => EmptyPtr env regs m')
      SretVecOut) : BmT env p i need := fun block =>
  Isa.TContract.mono (HoldsT.of_holds (h block) (h0 block))
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, ⟨hP, hP⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-! ## The slice's chunks -/

/-- Chunk `j` of the words: at most `2^14` words from word `2^14 j`. -/
def chunk (ws : List Word) (j : Nat) : List Word := (ws.drop (16384 * j)).take 16384

theorem chunksW_eq {α : Type} (S : Nat) (hS : 0 < S) :
    ∀ (n : Nat) (l : List α), l.length ≤ n →
      Model.chunksW S l = (List.range ((l.length + S - 1) / S)).map fun j => (l.drop (S * j)).take S
  | 0, l, h => by
    have h0 : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst h0
    rw [Model.chunksW, dite_eq_left (Or.inl rfl)]
    simp only [List.length_nil, zero_add, Nat.div_eq_of_lt (Nat.sub_lt hS Nat.one_pos), List.range_zero,
      List.map_nil]
  | n + 1, l, h => by
    by_cases hl : l = []
    · subst hl
      rw [Model.chunksW, dite_eq_left (Or.inl rfl)]
      simp only [List.length_nil, zero_add, Nat.div_eq_of_lt (Nat.sub_lt hS Nat.one_pos), List.range_zero,
        List.map_nil]
    · have hL : 0 < l.length := List.length_pos_iff.mpr hl
      rw [Model.chunksW, dite_eq_right (fun h' => h'.elim hl (by omega)),
        chunksW_eq S hS n (l.drop S) (by simp only [List.length_drop]; omega)]
      have e : (l.length + S - 1) / S = ((l.drop S).length + S - 1) / S + 1 := by
        simp only [List.length_drop]
        rw [Nat.div_eq_sub_div hS (by omega), show l.length + S - 1 - S = l.length - 1 by omega]
        rcases Nat.lt_or_ge l.length S with h1 | h1
        · rw [Nat.div_eq_of_lt (show l.length - 1 < S by omega),
            Nat.div_eq_of_lt (show l.length - S + S - 1 < S by omega)]
        · rw [show l.length - S + S - 1 = l.length - 1 by omega]
      rw [e, List.range_succ_eq_map]
      simp only [List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, List.drop_drop]
      congr 2
      rw [Nat.mul_succ, Nat.add_comm]

theorem chunksW_length (ws : List Word) :
    (Model.chunksW 16384 ws).length = (ws.length + 16383) / 16384 := by
  rw [chunksW_eq 16384 (by decide) ws.length ws le_rfl, List.length_map, List.length_range]
  rfl

theorem chunksW_getElem (ws : List Word) {j : Nat} (h : j < (Model.chunksW 16384 ws).length) :
    (Model.chunksW 16384 ws)[j] = chunk ws j := by
  simp only [chunksW_eq 16384 (by decide) ws.length ws le_rfl, List.getElem_map, List.getElem_range, chunk]

theorem chunk_length (ws : List Word) (j : Nat) : (chunk ws j).length = min 16384 (ws.length - 16384 * j) := by
  simp only [chunk, List.length_take, List.length_drop]

theorem chunk_getElem (ws : List Word) (j : Nat) {k : Nat} (h : k < (chunk ws j).length) :
    (chunk ws j)[k] = ws[16384 * j + k]'(by rw [chunk_length] at h; omega) := by
  simp only [chunk, List.getElem_take, List.getElem_drop]

/-- **Chunk `j`'s words** at word `2^14 j` of the slice. -/
theorem words_chunk {m : MachineState} {a : Word} {ws : List Word} (h : WordsAt m a ws) (j : Nat)
    (hj : 16384 * j ≤ ws.length) :
    WordsAt m (a + BitVec.ofNat 64 (131072 * j)) (chunk ws j) := by
  have h1 := h.1
  have hl := chunk_length ws j
  have ea : (a + BitVec.ofNat 64 (131072 * j)).toNat = a.toNat + 131072 * j := toNat_add_ofNat (by omega)
  refine ⟨by rw [ea, hl]; omega, fun k hk => ?_⟩
  rw [chunk_getElem, ← h.2 (16384 * j + k) (by rw [hl] at hk; omega)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [hl] at hk
  rw [toNat_add_ofNat (by rw [ea]; omega), ea, toNat_add_ofNat (by omega)]
  omega

/-! ## Blocks in memory -/

/-- **A block's buffers from `lo` on**: its members' (unless it has none) and each member's positions' (unless
    none). -/
def BlockLo (lo : Nat) (m : MachineState) (a : Word) (block : List (Word × List (BitVec 16))) : Prop :=
  (block = [] ∨ lo ≤ (vecPtr m a).toNat) ∧
    ∀ k (h : k < block.length), block[k].2 = [] ∨
      lo ≤ (vecPtr m (vecPtr m a + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 Layouts.KVecU16.f1)).toNat

/-- **The block at `a`**, its buffers from `lo` on. -/
def BlockW (env : Env) (lo : Nat) (m : MachineState) (a : Word) (block : List (Word × List (BitVec 16))) : Prop :=
  BlockAt env m a block ∧ BlockLo lo m a block

theorem BlockLo.mono {lo lo' : Nat} {m : MachineState} {a : Word} {block : List (Word × List (BitVec 16))}
    (h : BlockLo lo' m a block) (hl : lo ≤ lo') : BlockLo lo m a block :=
  ⟨h.1.imp_right fun h' => by omega, fun k hk => (h.2 k hk).imp_right fun h' => by omega⟩

/-- A byte read through a doubleword the memory keeps. -/
theorem getByte_congr {M X : MachineState} {b : Word} (h : X.getMem (alignToDword b) = M.getMem (alignToDword b)) :
    X.getByte b = M.getByte b := by
  simp only [MachineState.getByte, h]

/-- **Bytes kept** by a memory keeping their doublewords. -/
theorem bytes_keep {M X : MachineState} {a : Word} {d : List (BitVec 8)} (h : BytesAt M a d)
    (hk : ∀ b : Word, a.toNat - a.toNat % 8 ≤ b.toNat → b.toNat < a.toNat + d.length → X.getMem b = M.getMem b) :
    BytesAt X a d := by
  refine ⟨h.1, fun k hk' => ?_⟩
  have ek : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := toNat_add_ofNat (by have := h.1; omega)
  have hal := toNat_alignToDword (a + BitVec.ofNat 64 k)
  rw [ek] at hal
  rw [getByte_congr (hk _ (by omega) (by omega))]
  exact h.2 k hk'

/-- **Halfwords kept** by a memory keeping every doubleword from `lo` up to `N`, the halfwords in between. -/
theorem halves_keep {M X : MachineState} {a : Word} {hs : List (BitVec 16)} {lo N : Nat} (h : HalvesAt M a hs)
    (hlo : lo % 8 = 0) (ha : hs = [] ∨ lo ≤ a.toNat) (hn : a.toNat + 2 * hs.length ≤ N)
    (hk : ∀ b : Word, lo ≤ b.toNat → b.toNat < N → X.getMem b = M.getMem b) : HalvesAt X a hs := by
  refine ⟨h.1, fun k hk' => ?_⟩
  rcases ha with h0 | ha
  · subst h0; exact absurd hk' (Nat.not_lt_zero _)
  have g : ∀ c, c < 2 * hs.length → X.getByte (a + BitVec.ofNat 64 c) = M.getByte (a + BitVec.ofNat 64 c) :=
    fun c hc => by
      have ec : (a + BitVec.ofNat 64 c).toNat = a.toNat + c := toNat_add_ofNat (by have := h.1; omega)
      have hal := toNat_alignToDword (a + BitVec.ofNat 64 c)
      rw [ec] at hal
      exact getByte_congr (hk _ (by omega) (by omega))
  rw [g _ (by omega), g _ (by omega)]
  exact h.2 k hk'

/-- `e + 8 + c` as one offset. -/
theorem add8 (e : Word) (c : Nat) : e + BitVec.ofNat 64 Layouts.KVecU16.f1 + BitVec.ofNat 64 c =
    e + BitVec.ofNat 64 (8 + c) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A member kept** by a memory keeping every doubleword from `lo` up to `NEXT`, the member and its positions'
    buffer (unless empty) at or after `lo`. -/
theorem member_keep {env : Env} {M X : MachineState} {e : Word} {mem : Word × List (BitVec 16)} {lo : Nat}
    (h : MemberAt env M e mem) (hlo : lo % 8 = 0) (he : lo ≤ e.toNat) (he' : e.toNat + 32 ≤ (env.next M).toNat)
    (hp : mem.2 = [] ∨ lo ≤ (vecPtr M (e + BitVec.ofNat 64 Layouts.KVecU16.f1)).toNat)
    (hk : ∀ b : Word, lo ≤ b.toNat → b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) :
    MemberAt env X e mem ∧
      vecPtr X (e + BitVec.ofNat 64 Layouts.KVecU16.f1) = vecPtr M (e + BitVec.ofNat 64 Layouts.KVecU16.f1) := by
  obtain ⟨hw, pp, pc, ⟨pe, ce, le, ll, cl, el⟩, hlv⟩ := h
  have r : ∀ c, c < 32 → X.getMem (e + BitVec.ofNat 64 c) = M.getMem (e + BitVec.ofNat 64 c) := fun c hc =>
    hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have hptr : vecPtr X (e + BitVec.ofNat 64 Layouts.KVecU16.f1) = vecPtr M (e + BitVec.ofNat 64 Layouts.KVecU16.f1) :=
    by unfold vecPtr; rw [add8, r _ (by decide)]
  have hcap : vecCap X (e + BitVec.ofNat 64 Layouts.KVecU16.f1) = vecCap M (e + BitVec.ofNat 64 Layouts.KVecU16.f1) :=
    by unfold vecCap; rw [add8, r _ (by decide)]
  have hlen : vecLen X (e + BitVec.ofNat 64 Layouts.KVecU16.f1) = vecLen M (e + BitVec.ofNat 64 Layouts.KVecU16.f1) :=
    by unfold vecLen; rw [add8, r _ (by decide)]
  unfold Env.Live at hlv
  refine ⟨⟨by rw [r _ (by decide)]; exact hw, pp, pc,
    ⟨hptr.trans pe, hcap.trans ce, hlen.trans le, ll, cl, ?_⟩, by unfold Env.Live; omega⟩, hptr⟩
  exact halves_keep el hlo (by rw [← pe]; exact hp) hlv hk

/-- **A block moved** to the header `q` of `X` (its three words those of `s` in `M`), its buffers from `lo` on kept
    by `X` up to `M`'s `NEXT`. With `q = s` it is the block kept. -/
theorem block_move {env : Env} {M X : MachineState} {s q : Word} {blk : List (Word × List (BitVec 16))} {lo : Nat}
    (h : BlockW env lo M s blk) (hlo : lo % 8 = 0)
    (h0 : vecCap X q = vecCap M s) (h8 : vecPtr X q = vecPtr M s) (h16 : vecLen X q = vecLen M s)
    (hk : ∀ b : Word, lo ≤ b.toNat → b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : BlockW env lo X q blk := by
  obtain ⟨⟨ptr, cap, ⟨pe, ce, le, ll, cl, el⟩, hlv⟩, hl1, hl2⟩ := h
  unfold Env.Live at hlv
  simp only [Layouts.KVecU16.byteSize] at hlv
  have hm : ∀ k (hk' : k < blk.length), MemberAt env X (ptr + BitVec.ofNat 64 (32 * k)) blk[k] ∧
      vecPtr X (ptr + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 Layouts.KVecU16.f1) =
        vecPtr M (ptr + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 Layouts.KVecU16.f1) := fun k hk' => by
    have hlo' : lo ≤ ptr.toNat := by
      rw [← pe]; exact hl1.resolve_left (fun h' => by rw [h'] at hk'; exact absurd hk' (Nat.not_lt_zero _))
    have ek : (ptr + BitVec.ofNat 64 (32 * k)).toNat = ptr.toNat + 32 * k := toNat_add_ofNat (by omega)
    exact member_keep (el k hk') hlo (by omega) (by omega) (by rw [← pe]; exact hl2 k hk') hk hn
  refine ⟨⟨ptr, cap, ⟨h8.trans pe, h0.trans ce, h16.trans le, ll, cl, fun k hk' => (hm k hk').1⟩,
    by unfold Env.Live; simp only [Layouts.KVecU16.byteSize]; omega⟩, by rw [h8]; exact hl1, fun k hk' => ?_⟩
  rw [h8, pe, (hm k hk').2, ← pe]
  exact hl2 k hk'

/-- `e + c` as a number, `e` an element of a buffer below `2^64`. -/
theorem add_elem {e : Word} {c : Nat} (h : e.toNat + c < 2 ^ 64) : (e + BitVec.ofNat 64 c).toNat = e.toNat + c :=
  toNat_add_ofNat h

/-- **The block `block_members` returned** at `s` in `m1` (called from `M`): `BlockW` from `M`'s `NEXT`. -/
theorem blockW_of {env : Env} {M m1 : MachineState} {s : Word} {bm : List (Word × List (BitVec 16))}
    (hmv : MembersVecT env m1 s)
    (hfr : (vecCap m1 s).toNat = 0 ∨ env.Fresh M m1 (vecPtr m1 s) ((vecCap m1 s).toNat * 32))
    (hlen : (vecLen m1 s).toNat = bm.length) (hmf : GroupByWordW.MembersF m1 (vecPtr m1 s) bm)
    (hpf : BlockMembersB.PosFresh env M m1 (vecPtr m1 s) (vecLen m1 s).toNat)
    (hep : (vecCap m1 s).toNat = 0 → (vecPtr m1 s).toNat ≤ (env.next m1).toNat)
    (hn : (env.next M).toNat ≤ (env.next m1).toNat) :
    BlockW env (env.next M).toNat m1 s bm := by
  obtain ⟨⟨-, ⟨-, -, -, hC⟩, hlc⟩, hms⟩ := hmv
  have ec : m1.getMem (rvCapAt s) = vecCap m1 s := by
    rw [Runtime.ReserveT.vecCap_eq]; exact congrArg m1.getMem (BitVec.add_zero _)
  rw [ec] at hC
  have hnx := (env.next m1).isLt
  rw [hlen] at hpf hms hlc
  -- the members' buffer
  have hlive : (vecPtr m1 s).toNat + 32 * bm.length ≤ (env.next m1).toNat ∧
      (bm = [] ∨ (env.next M).toNat ≤ (vecPtr m1 s).toNat) := by
    rcases hfr with h0 | ⟨f1, f2⟩
    · have hb : bm.length = 0 := by omega
      exact ⟨by rw [hb]; have := hep h0; omega, .inl (List.length_eq_zero_iff.mp hb)⟩
    · exact ⟨by have := Nat.mul_le_mul_right 32 hlc; omega, .inr f1⟩
  obtain ⟨hl1, hl2⟩ := hlive
  -- each member
  have hmem : ∀ k (hk : k < bm.length), MemberAt env m1 (vecPtr m1 s + BitVec.ofNat 64 (32 * k)) bm[k] ∧
      (bm[k].2 = [] ∨ (env.next M).toNat ≤
        (vecPtr m1 (vecPtr m1 s + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 Layouts.KVecU16.f1)).toNat) := by
    intro k hk
    obtain ⟨hw, hlg, hh⟩ := hmf k hk
    obtain ⟨-, hc2, hle, hal⟩ := hms k hk
    have ek : (vecPtr m1 s + BitVec.ofNat 64 (32 * k)).toNat = (vecPtr m1 s).toNat + 32 * k := add_elem (by omega)
    have a16 : vecPtr m1 (vecPtr m1 s + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 Layouts.KVecU16.f1) =
        GroupByWordB.ptrG m1 (vecPtr m1 s) k := by
      unfold vecPtr GroupByWordB.ptrG; rw [add8]; rfl
    have a8 : vecCap m1 (vecPtr m1 s + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 Layouts.KVecU16.f1) =
        m1.getMem (vecPtr m1 s + BitVec.ofNat 64 (32 * k) + 8#64) := by
      unfold vecCap; rw [add8]; rfl
    have a24 : vecLen m1 (vecPtr m1 s + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 Layouts.KVecU16.f1) =
        m1.getMem (vecPtr m1 s + BitVec.ofNat 64 (32 * k) + 24#64) := by
      unfold vecLen; rw [add8]; rfl
    have hL : GroupByWordB.lenG m1 (vecPtr m1 s) k =
        (m1.getMem (vecPtr m1 s + BitVec.ofNat 64 (32 * k) + 24#64)).toNat := rfl
    rw [hL] at hlg
    -- the positions' buffer: none, or fresh since `M`
    have hpos : (GroupByWordB.ptrG m1 (vecPtr m1 s) k).toNat + 2 * bm[k].2.length ≤ (env.next m1).toNat ∧
        (bm[k].2 = [] ∨ (env.next M).toNat ≤ (GroupByWordB.ptrG m1 (vecPtr m1 s) k).toNat) := by
      unfold GroupByWordB.ptrG
      rcases hpf k hk with ⟨c0, c1⟩ | ⟨f1, f2⟩
      · rw [hlg] at c0
        exact ⟨by omega, .inl (List.length_eq_zero_iff.mp c0)⟩
      · rw [hlg] at f2
        exact ⟨f2, .inr f1⟩
    obtain ⟨hp1, hp2⟩ := hpos
    have hp2' : (GroupByWordB.ptrG m1 (vecPtr m1 s) k).toNat % 2 = 0 := hal
    refine ⟨⟨by rw [show BitVec.ofNat 64 Layouts.KVecU16.f0 = 0#64 from rfl, BitVec.add_zero]; exact hw,
      GroupByWordB.ptrG m1 (vecPtr m1 s) k, (m1.getMem (vecPtr m1 s + BitVec.ofNat 64 (32 * k) + 8#64)).toNat,
      ⟨a16, by rw [a8]; simp, by rw [a24]; apply BitVec.eq_of_toNat_eq; rw [hlg]; simp; omega,
        by rw [← hlg]; exact hle, by omega, ⟨by omega, fun t ht => ?_⟩⟩, by unfold Env.Live; omega⟩,
      by rw [a16]; exact hp2⟩
    have et : (GroupByWordB.ptrG m1 (vecPtr m1 s) k + BitVec.ofNat 64 (2 * t)).toNat =
        (GroupByWordB.ptrG m1 (vecPtr m1 s) k).toNat + 2 * t := add_elem (by omega)
    rw [← hh t ht, GroupByWordB.half_bytes (by rw [et]; omega) (by rw [et]; omega), BitVec.add_assoc,
      ← BitVec.ofNat_add]
  refine ⟨⟨vecPtr m1 s, (vecCap m1 s).toNat, ⟨rfl, by simp, ?_, hlc, by omega, fun k hk => (hmem k hk).1⟩,
    by unfold Env.Live; omega⟩, hl2, fun k hk => (hmem k hk).2⟩
  apply BitVec.eq_of_toNat_eq
  have := (vecLen m1 s).isLt
  rw [hlen]
  simp
  omega

/-- `TAG`'s nine bytes. -/
theorem tag_eq : Model.tagRust = [0x6c#8, 0x65#8, 0x61#8, 0x6e#8, 0x76#8, 0x6d#8, 0x2d#8, 0x76#8, 0x31#8] := by
  decide +kernel

end Rv64mc.Proof.Bytecode.BytecodeNewW
