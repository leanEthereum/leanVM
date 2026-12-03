/-
  Rv64mcFaithful.ProofF.Bus.Selectors.Basic

  **`from_iter` with closure 3: the saves, the allocation's arguments, the loop's head** (wave B2). The run saves
  eight registers in its 96 bytes of frame, allocates `16 n` bytes for `n` placements (`allocate_first_fit` into
  `sp + 8`), then (label 40) calls `eq_above` once a placement and stores its two limbs. `Inv` is the loop's head;
  `Fx` the facts fixed from the allocation on.

  ## Main definitions

  * `mem0`, `affR`, `Inv`, `Fx`

  ## Main results

  * `mem0_frame`, `mem0_read`, `mapM_of_get`, `kept_mono`, `readOk_sub`
-/

import Rv64mcFaithful.ProofF.Bus.Selectors.Defs
import Rv64mcFaithful.ProofF.Bus.Claim
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store
import Rv64mc.GenF.Tmpl.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter
import Rv64mc.GenF.Link.Alloc.Vec
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Bus.Selectors

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapH0a73a2e7.FromIter (Link tmpl)

/-- The memory after the eight saves. -/
def mem0 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  (((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64)
    (regs .x22)

/-- **The saves write the stack's last 64 bytes below `top`.** -/
theorem mem0_frame {env : EnvH} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (h : env.stackLimit.toNat + 64 ≤ top.toNat) :
    FrameW (fun a => top.toNat - 64 ≤ a.toNat ∧ a.toNat < top.toNat) m (mem0 m top ret regs) := by
  have e : ∀ k, 8 ≤ k → k ≤ 64 → ∀ c : Word, c.toNat + k = 2 ^ 64 →
      top.toNat - 64 ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := fun k h1 h2 c hc => by
    rw [toNat_neg hc (by omega)]; omega
  unfold mem0
  exact ((((((((FrameW.refl _ m).setMem (e 8 (by omega) (by omega) _ rfl)).setMem
    (e 16 (by omega) (by omega) _ rfl)).setMem (e 24 (by omega) (by omega) _ rfl)).setMem
    (e 32 (by omega) (by omega) _ rfl)).setMem (e 40 (by omega) (by omega) _ rfl)).setMem
    (e 48 (by omega) (by omega) _ rfl)).setMem (e 56 (by omega) (by omega) _ rfl)).setMem
    (e 64 (by omega) (by omega) _ rfl)

/-- **The saves read back**, each at its slot below `top`. -/
theorem mem0_read {m : MachineState} {top ret : Word} {regs : Reg → Word} (h : 64 ≤ top.toNat) :
    (mem0 m top ret regs).getMem (top + 18446744073709551608#64) = ret ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551600#64) = regs .x8 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551592#64) = regs .x9 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551584#64) = regs .x18 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551576#64) = regs .x19 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551568#64) = regs .x20 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551560#64) = regs .x21 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551552#64) = regs .x22 := by
  have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  unfold mem0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      simp only [e8, e16, e24, e32, e40, e48, e56, e64]; omega))]
   exact MachineState.getMem_setMem_eq)

/-- `allocate_first_fit`'s arguments at the call: the result at `sp + 8`, `bytes` bytes. -/
def affR (L : Link) (top bytes : Word) : Reg → Word
  | .x10 => top + 18446744073709551528#64
  | .x11 => L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64
  | .x12 => 8#64
  | .x13 => bytes
  | _ => 0

/-- **`Option.mapM` from its values**: every element maps to the value at its index. -/
theorem mapM_of_get {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, ys.length = xs.length →
      (∀ t (h : t < ys.length) (h' : t < xs.length), f xs[t] = some ys[t]) → xs.mapM f = some ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, hf => by
    have h0 := hf 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ih := mapM_of_get (f := f) (xs := xs) (ys := ys) (by simpa using h) fun t h1 h2 => by
      have := hf (t + 1) (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ] using this
    simp [List.mapM_cons, h0, ih]

/-- **A kept region stays kept** by a callee whose stack top is no higher, over more blocks in use. -/
theorem kept_mono {env : EnvH} {live lv : List Hole} {sp sp' a : Word} {n : Nat} (h : KeptH env live [] sp a n)
    (hsp : sp'.toNat ≤ sp.toNat) (hl : ∀ b ∈ live, b ∈ lv) : KeptH env lv [] sp' a n := fun x h1 h2 hw => by
  refine h x h1 h2 ?_
  rcases hw with ⟨h3, h4⟩ | h | h | ⟨h3, h4, h5⟩
  · exact .inl ⟨h3, by omega⟩
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h3, h4, fun ⟨b, hb, _, hm⟩ => h5 ⟨b, hl b hb, by simp, hm⟩⟩))

/-- **A readable region's 8-aligned subregion is readable**, by a callee whose stack top is no higher. -/
theorem readOk_sub {env : EnvH} {sp sp' a b : Word} {n k : Nat} (h : ReadOk env sp a n) (ha : a.toNat % 8 = 0)
    (hb : a.toNat ≤ b.toNat) (hbk : b.toNat + k ≤ a.toNat + n) (hb8 : b.toNat % 8 = 0) (hk : k % 8 = 0)
    (hsp : sp'.toNat ≤ sp.toNat) : ReadOk env sp' b k := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · exact .inl h0
  rcases h with h | ⟨hw, hs⟩
  · omega
  right
  have e1 : a.toNat / 8 * 8 = a.toNat := by omega
  have e2 : (a.toNat + n + 7) / 8 * 8 ≥ a.toNat + n := by omega
  have e3 : b.toNat / 8 * 8 = b.toNat := by omega
  have e4 : (b.toNat + k + 7) / 8 * 8 = b.toNat + k := by omega
  rw [e1] at hw hs
  rw [e3, e4]
  rw [inWindow_iff] at hw ⊢
  simp only [BitVec.toNat_ofNat] at hw ⊢
  have hlt : a.toNat < 2 ^ 64 := a.isLt
  have hlt' : b.toNat < 2 ^ 64 := b.isLt
  rw [Nat.mod_eq_of_lt (by omega)] at hw
  rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega⟩

/-- **The loop's head** (label 40), `k + 1` of the `n` placements left (`j = n - 1 - k` done): the registers; the
allocator with the result's block `blk` in use, its top at most `τ'`; the words outside the entry's write set and the
saves kept; the Model's first `j` selectors `vs`, written. -/
def Inv (env : EnvH) (live : List Hole) (blk : Hole) (τ' : Nat) (top ret : Word) (regs : Reg → Word)
    (m : MachineState) (pls : List Model.PlacementRust) (pt : List E) (Q S E22 : Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551520#64 ∧ R .x8 = S + BitVec.ofNat 64 (16 * (pls.length - 1 - k)) ∧
    R .x9 = BitVec.ofNat 64 pls.length ∧ R .x18 = regs .x10 ∧ R .x19 = Q ∧
    R .x20 = m.getMem (regs .x11 + 16#64) ∧
    R .x21 = Q + BitVec.ofNat 64 (8 + 16 * (pls.length - 1 - k)) ∧ R .x22 = E22 ∧ R .x23 = regs .x23 ∧
    R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27) ∧
  k < pls.length ∧ (∃ g, AllocAt env.alloc M g (blk :: live) ∧ g.list.hi ≤ τ') ∧
  (∀ y, ¬ HeapW env live [] (fun _ _ _ => False) regs m y → M.getMem y = m.getMem y) ∧
  (∀ y : Word, top.toNat - 64 ≤ y.toNat → y.toNat < top.toNat → M.getMem y = (mem0 m top ret regs).getMem y) ∧
  env.Static M ∧ WindowsH env top M ∧ M.code = m.code ∧
  ∃ vs : List E, vs.length = pls.length - 1 - k ∧ ∀ t (h : t < vs.length) (h' : t < pls.length),
    pls[t].eqAbove pt = some vs[t] ∧ EAtH M (Q + BitVec.ofNat 64 (16 * t)) (Model.limbs vs[t])

/-- **What holds from the allocation on**: the template, `eq_above`'s contract and the stack it needs, the entry,
the result's block `⟨q, sz⟩` at `Q`, new, the end `E22` of the placements, and the continuation. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (need : Nat) (Q : State rvIsa → Prop)
    (ret top : Word) (rest : List Frame) (regs : Reg → Word) (m : MachineState) (live : List Hole) (τ : Nat)
    (pls : List Model.PlacementRust) (pt : List E) (Qw E22 : Word) (q : Nat) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hEA : ∃ nE, EqAboveC env p L.eqAbove.idx nE ∧ 96 + nE ≤ need
  hk : ∀ r' m', HoldsTH.post env
      (fun regs m r' m' => HeapPost env.alloc live [] τ (selectorsD regs m)
        (SelectorsPost pls pt live [] τ regs m r' m') m')
      (HeapW env live [] SelectorsOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩
  hstop : ∀ fr st r' m', HeapStop env.alloc τ (selectorsP pt.length regs m) regs m r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩
  x2 : regs .x2 = top
  stk : env.stackLimit.toNat + need ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m
  pre : SelectorsPre env pls pt live [] τ regs m
  hn : pls ≠ []
  n28 : pls.length < 2 ^ 28
  hq : Qw.toNat = q
  qb : env.alloc.bottom ≤ q
  qt : q + alignSize (16 * pls.length) ≤ env.alloc.top
  q8 : q % 8 = 0
  fresh : (⟨q, alignSize (16 * pls.length)⟩ : Hole) ∉ live
  rel : PostRel live [] τ (alignSize (16 * pls.length)) (⟨q, alignSize (16 * pls.length)⟩ :: live)
  hD : selectorsD regs m = alignSize (16 * pls.length)
  hP : selectorsP pt.length regs m = alignSize (16 * pls.length) + eqAboveP pt.length
  e22 : E22.toNat = (m.getMem (regs .x11)).toNat + 16 * pls.length

end Rv64mc.ProofF.Bus.Selectors
