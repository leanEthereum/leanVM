/-
  Rv64mc.Proof.Layout.StackFVals

  The values `stack(kappas)`'s functional contract (`StackF`) states and its parts carry, and the facts about
  memory they need. For `n = |kappas|` kappas, the blocks are `blocksOf kappas = Model.stackedBlocksRust n`, their
  sizes `sizesOf kappas` (`kappas[block]`), the words the first loop writes `wsOf kappas`, and `stack_offsets` of the
  sizes gives the offsets `offsOf kappas` and the log `logOf kappas`. The second loop sets `offsets[block] =
  Some(offset)` for each block in turn: after `j` blocks the offsets are `accOf kappas j`, and after all of them
  `Model.stackRust kappas` (`acc_full`).

  An `Option<u64>` is 16 bytes, its tag first (`OptU64At`): `1` and the value after it for `Some`, `0` for `None`
  (the second loop stores the tag `1`; `vec![None; n]` is a zeroed block).

  ## Main definitions

  * `PreF`, `PostF`, `SpecF`, `specW`
  * `OptU64At`, `blocksOf`, `sizesOf`, `wsOf`, `offsOf`, `logOf`, `setSome`, `accOf`

  ## Main results

  * `offs_length`, `acc_length`, `acc_succ`, `acc_full`, `ws_toNat`, `logOf_lt`
  * `words_read`, `usizes_read`, `blocks_lt`, `words_keep`, `words_frame`, `words_store`, `words_snoc`, `frame_read`
  * `opt_keep`, `elems_keep`, `elems_set`, `elems_zero`
-/

import Rv64mc.Proof.Layout.StackT
import Rv64mc.Proof.Layout.StackedBlocksW
import Rv64mc.Proof.Layout.ColumnKappasVals
import Rv64mc.Spec.Multilinear.StackOffsets
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Layout.StackF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Spec.Layout (UsizesAt ElemsAt)

/-- **The `Option<u64>` `o` at `a`**: tag `1` and the value at `a + 8` for `Some`, tag `0` for `None`. -/
def OptU64At (m : MachineState) (a : Word) : Option (BitVec 64) → Prop
  | none => m.getMem a = 0#64
  | some v => m.getMem a = 1#64 ∧ m.getMem (a + 8#64) = v

/-- **The functional precondition**: the total one, the kappas `n = a2` `usize`s at `a1`. -/
def PreF (env : Env) (kappas : List Nat) (regs : Reg → Word) (m : MachineState) : Prop :=
  StackT.PreT env regs m ∧ (regs .x12).toNat = kappas.length ∧ UsizesAt m (regs .x11) kappas ∧
    ∀ k ∈ kappas, k < 2 ^ 64

/-- **The functional postcondition**: the total one, the offsets' vector at `sret` holding `stackRust`'s offsets
    as `Option<u64>`s, the log after it `stackRust`'s. -/
def PostF (env : Env) (kappas : List Nat) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  StackT.PostT env regs m r' m' ∧
    (∃ q cap, VecAt (ElemsAt 16 OptU64At) m' (regs .x10) q cap (Model.stackRust kappas).1) ∧
    m'.getMem (regs .x10 + 24#64) = BitVec.ofNat 64 (Model.stackRust kappas).2

/-- **The functional total contract of `stack`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ kappas, HoldsT env p i need (PreF env kappas) (PostF env kappas) (Spec.Whir.SretOut 32) AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ kappas, HoldsW env p i need (PreF env kappas) (PostF env kappas) (Spec.Whir.SretOut 32)

/-- The blocks of `|kappas|` columns. -/
abbrev blocksOf (kappas : List Nat) : List Nat := Model.stackedBlocksRust kappas.length

/-- The blocks' sizes, `kappas[block]`. -/
abbrev sizesOf (kappas : List Nat) : List Nat := (blocksOf kappas).map (kappas.getD · 0)

/-- The blocks' sizes as the words the first loop writes. -/
abbrev wsOf (kappas : List Nat) : List Word := (sizesOf kappas).map (BitVec.ofNat 64)

/-- The blocks' offsets, `stack_offsets`' first result. -/
abbrev offsOf (kappas : List Nat) : List (BitVec 64) := (Model.stackOffsetsRust (sizesOf kappas)).1

/-- The stack's log size before the floor, `stack_offsets`' second result. -/
abbrev logOf (kappas : List Nat) : Nat := (Model.stackOffsetsRust (sizesOf kappas)).2

/-- `offsets[c] = Some(offset)`. -/
def setSome (offsets : List (Option (BitVec 64))) (e : Nat × BitVec 64) : List (Option (BitVec 64)) :=
  offsets.set e.1 (some e.2)

/-- **The offsets after the first `j` blocks** of the second loop. -/
def accOf (kappas : List Nat) (j : Nat) : List (Option (BitVec 64)) :=
  (((blocksOf kappas).zip (offsOf kappas)).take j).foldl setSome (List.replicate kappas.length none)

theorem offs_length (kappas : List Nat) : (offsOf kappas).length = (blocksOf kappas).length := by
  rw [Model.stackOffsetsRust_length, List.length_map]

theorem foldl_setSome_length (l : List (Nat × BitVec 64)) :
    ∀ acc : List (Option (BitVec 64)), (l.foldl setSome acc).length = acc.length := by
  induction l with
  | nil => intro acc; rfl
  | cons e l ih => intro acc; rw [List.foldl_cons, ih]; simp [setSome]

theorem acc_length (kappas : List Nat) (j : Nat) : (accOf kappas j).length = kappas.length := by
  unfold accOf; rw [foldl_setSome_length, List.length_replicate]

theorem acc_zero (kappas : List Nat) : accOf kappas 0 = List.replicate kappas.length none := by
  simp [accOf]

theorem acc_succ (kappas : List Nat) {j : Nat} (hj : j < (blocksOf kappas).length) :
    accOf kappas (j + 1) =
      (accOf kappas j).set (blocksOf kappas)[j] (some ((offsOf kappas)[j]'(by rw [offs_length]; exact hj))) := by
  have hz : j < ((blocksOf kappas).zip (offsOf kappas)).length := by
    rw [List.length_zip, offs_length, Nat.min_self]; exact hj
  unfold accOf
  rw [List.take_add_one, List.getElem?_eq_getElem hz, Option.toList_some, List.foldl_append, List.foldl_cons,
    List.foldl_nil, List.getElem_zip]
  rfl

theorem acc_full (kappas : List Nat) : accOf kappas (blocksOf kappas).length = (Model.stackRust kappas).1 := by
  unfold accOf
  rw [List.take_of_length_le (by rw [List.length_zip, offs_length, Nat.min_self])]
  rfl

theorem stack_snd (kappas : List Nat) : (Model.stackRust kappas).2 = max 16 (logOf kappas) := rfl

theorem getD_lt {kappas : List Nat} (hkb : ∀ k ∈ kappas, k < 2 ^ 64) (c : Nat) : kappas.getD c 0 < 2 ^ 64 := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : kappas[c]? with _ | k
  · simp
  · simpa using hkb k (List.mem_of_getElem? h)

/-- The first loop's words are the sizes, the kappas being `usize`s. -/
theorem ws_toNat {kappas : List Nat} (hkb : ∀ k ∈ kappas, k < 2 ^ 64) :
    (wsOf kappas).map BitVec.toNat = sizesOf kappas := by
  simp only [wsOf, sizesOf, List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (getD_lt hkb c)

theorem logOf_lt (kappas : List Nat) : logOf kappas < 2 ^ 64 := by
  have : logOf kappas ≤ 64 := by simp only [logOf, Model.stackOffsetsRust, Model.log2CeilRust]; omega
  omega

/-! ## Words in memory -/

theorem words_read {M : MachineState} {a b : Word} {ws : List Word} {j : Nat} (h : WordsAt M a ws)
    (hj : j < ws.length) (hb : b.toNat = a.toNat + 8 * j) : M.getMem b = ws[j] := by
  have e : b = a + BitVec.ofNat 64 (8 * j) :=
    BitVec.eq_of_toNat_eq (by rw [hb, toNat_add_ofNat (by have := h.1; omega)])
  rw [e]; exact h.2 j hj

theorem usizes_read {M : MachineState} {a b : Word} {ns : List Nat} {j : Nat} (h : UsizesAt M a ns)
    (hj : j < ns.length) (hb : b.toNat = a.toNat + 8 * j) : M.getMem b = BitVec.ofNat 64 ns[j] := by
  rw [words_read h (by rw [List.length_map]; exact hj) hb, List.getElem_map]

theorem blocks_lt (kappas : List Nat) {j : Nat} (hj : j < (blocksOf kappas).length) :
    (blocksOf kappas)[j] < kappas.length := by
  have hmem := List.getElem_mem hj
  simp only [blocksOf, Model.stackedBlocksRust, List.mem_filter, List.mem_range] at hmem
  exact hmem.1

theorem words_keep {M M' : MachineState} {a : Word} {ws : List Word} (h : WordsAt M a ws)
    (hk : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 8 * ws.length → M'.getMem b = M.getMem b) :
    WordsAt M' a ws := by
  refine ⟨h.1, fun k hk' => ?_⟩
  have e := toNat_add_ofNat (a := a) (k := 8 * k) (by have := h.1; omega)
  rw [hk _ (by omega) (by omega), h.2 k hk']

/-- **A call keeps the words below `NEXT`** where its `out` is on the stack. -/
theorem words_frame {env : Env} {top : Word} {out : Word → Prop} {M M' : MachineState} {a : Word} {ws : List Word}
    (hF : env.Frame top out M M') (ha : ws.length = 0 ∨ a.toNat + 8 * ws.length ≤ (env.next M).toNat)
    (hout : ∀ b, out b → env.stackLimit.toNat ≤ b.toNat) (h : WordsAt M a ws) : WordsAt M' a ws := by
  have hlay := env.layout
  have hnM := hF.1
  have hnM' := hF.2.1
  refine words_keep h fun b h1 h2 => hF.2.2 b fun hw => ?_
  have ha' : a.toNat + 8 * ws.length ≤ (env.next M).toNat := by rcases ha with h0 | h0 <;> omega
  rcases hw with hw | hw | hw | hw
  · omega
  · omega
  · rw [hw] at h2; omega
  · have := hout b hw; omega

/-- A store past the words keeps them. -/
theorem words_store {M : MachineState} {a c v : Word} {ws : List Word} (h : WordsAt M a ws)
    (hc : ws.length = 0 ∨ a.toNat + 8 * ws.length ≤ c.toNat) : WordsAt (M.setMem c v) a ws :=
  words_keep h fun b h1 h2 => MachineState.getMem_setMem_ne fun e => by
    rw [e] at h1 h2; rcases hc with h0 | h0 <;> omega

/-- **One more word written**: the first `j + 1` words after a store of word `j` at `a + 8 j`. -/
theorem words_snoc {M : MachineState} {a c v : Word} {ws : List Word} {j : Nat} (h : WordsAt M a (ws.take j))
    (hj : j < ws.length) (ha : a.toNat + 8 * ws.length < 2 ^ 64) (hc : c.toNat = a.toNat + 8 * j)
    (hv : v = ws[j]) : WordsAt (M.setMem c v) a (ws.take (j + 1)) := by
  have hl : ∀ i, (ws.take i).length = min i ws.length := fun i => List.length_take
  refine ⟨by rw [hl]; omega, fun k hk => ?_⟩
  rw [hl] at hk
  have e := toNat_add_ofNat (a := a) (k := 8 * k) (by omega)
  rcases Nat.lt_or_ge k j with hkj | hkj
  · rw [MachineState.getMem_setMem_ne fun e' => by rw [e', hc] at e; omega, List.getElem_take]
    have := h.2 k (by rw [hl]; omega)
    rw [List.getElem_take] at this
    exact this
  · have hkj' : k = j := by omega
    subst hkj'
    rw [show a + BitVec.ofNat 64 (8 * k) = c from BitVec.eq_of_toNat_eq (by rw [e, hc]),
      MachineState.getMem_setMem_eq, List.getElem_take, hv]

/-- **A word below `NEXT` at the entry** reads as at the entry, under the frame from the entry. -/
theorem frame_read {env : Env} {top : Word} {m M : MachineState} {b : Word} (hF : env.Frame top Tactic.F m M)
    (hb : b.toNat < (env.next m).toNat) : M.getMem b = m.getMem b := by
  have hlay := env.layout
  have hnM := hF.1
  have hnM' := hF.2.1
  refine hF.2.2 b fun hw => ?_
  rcases hw with hw | hw | hw | hw
  · omega
  · omega
  · rw [hw] at hb; omega
  · exact hw

/-! ## `Option<u64>`s in memory -/

/-- An `Option<u64>` kept by a memory that agrees on its two words. -/
theorem opt_keep {M M' : MachineState} {a : Word} {o : Option (BitVec 64)} (h : OptU64At M a o)
    (h0 : M'.getMem a = M.getMem a) (h8 : M'.getMem (a + 8#64) = M.getMem (a + 8#64)) : OptU64At M' a o := by
  cases o with
  | none => exact h0.trans h
  | some v => exact ⟨h0.trans h.1, h8.trans h.2⟩

theorem elems_keep {M M' : MachineState} {a : Word} {xs : List (Option (BitVec 64))}
    (h : ElemsAt 16 OptU64At M a xs)
    (hk : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 16 * xs.length → M'.getMem b = M.getMem b) :
    ElemsAt 16 OptU64At M' a xs := by
  refine ⟨h.1, fun k hk' => ?_⟩
  have h1 := h.1
  have e := toNat_add_ofNat (a := a) (k := 16 * k) (by omega)
  have e8 := toNat_add_ofNat (a := a + BitVec.ofNat 64 (16 * k)) (k := 8) (by omega)
  exact opt_keep (h.2 k hk') (hk _ (by omega) (by omega)) (hk _ (by omega) (by omega))

/-- **`offsets[c] = Some(v)`** by its two stores, tag then value. -/
theorem elems_set {M : MachineState} {a c v : Word} {xs : List (Option (BitVec 64))} {b : Nat}
    (h : ElemsAt 16 OptU64At M a xs) (hb : b < xs.length) (hc : c.toNat = a.toNat + 16 * b) :
    ElemsAt 16 OptU64At ((M.setMem c 1#64).setMem (c + 8#64) v) a (xs.set b (some v)) := by
  have h1 := h.1
  have ec8 : (c + 8#64).toNat = c.toNat + 8 := toNat_add_ofNat (by omega)
  refine ⟨by rw [List.length_set]; exact h1, fun k hk => ?_⟩
  rw [List.length_set] at hk
  have e := toNat_add_ofNat (a := a) (k := 16 * k) (by omega)
  have e8 := toNat_add_ofNat (a := a + BitVec.ofNat 64 (16 * k)) (k := 8) (by omega)
  by_cases hkb : k = b
  · subst hkb
    rw [List.getElem_set_self]
    have ea : a + BitVec.ofNat 64 (16 * k) = c := BitVec.eq_of_toNat_eq (by rw [e, hc])
    rw [ea]
    exact ⟨by rw [MachineState.getMem_setMem_ne fun e' => by
        have := congrArg BitVec.toNat e'; rw [ec8] at this; omega, MachineState.getMem_setMem_eq],
      MachineState.getMem_setMem_eq⟩
  · rw [List.getElem_set_ne (Ne.symm hkb)]
    have hs : 16 * k + 16 ≤ 16 * b ∨ 16 * b + 16 ≤ 16 * k := by omega
    refine opt_keep (h.2 k hk) ?_ ?_
    · rw [MachineState.getMem_setMem_ne fun e' => by rw [e', ec8] at e; omega,
        MachineState.getMem_setMem_ne fun e' => by rw [e', hc] at e; omega]
    · rw [MachineState.getMem_setMem_ne fun e' => by rw [e', ec8] at e8; omega,
        MachineState.getMem_setMem_ne fun e' => by rw [e', hc] at e8; omega]

/-- **`vec![None; n]`**: a block of `16 n` zero bytes holds `n` `None`s. -/
theorem elems_zero {M : MachineState} {a : Word} {n : Nat} (ha : a.toNat + 16 * n < 2 ^ 64)
    (hal : a.toNat % 8 = 0) (hz : ∀ k, k < 16 * n → M.getByte (a + BitVec.ofNat 64 k) = 0#8) :
    ElemsAt 16 OptU64At M a (List.replicate n none) := by
  refine ⟨by rw [List.length_replicate]; exact ha, fun k hk => ?_⟩
  rw [List.length_replicate] at hk
  rw [List.getElem_replicate]
  show _ = _
  have e := toNat_add_ofNat (a := a) (k := 16 * k) (by omega)
  refine ColumnKappasVals.getMem_zero (by rw [e]; omega) fun i hi => ?_
  rw [show a + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (16 * k + i) from
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by rw [e]; omega), e, toNat_add_ofNat (by omega)]; omega)]
  exact hz _ (by omega)

end Rv64mc.Proof.Layout.StackF
