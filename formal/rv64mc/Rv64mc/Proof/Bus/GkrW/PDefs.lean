/-
  Rv64mc.Proof.Bus.GkrW.PDefs

  The values the products' part of `verify_gkr_grand_products` carries (instructions 202 to 287) and what keeps
  them. The values (`PV`) are read once, in the memory `M0` at instruction 202 (`PVal`): the rest of the run, the
  transcript, the three children's contents and the challenges. Later memories keep `M0`'s heap below `NEXT` and its
  words at or above `top` (`KV`), so the values are read back from them (`esl_keep`, `slice_keep`, `ginvF_of`). The
  frame's slots read back at the end (the grind slot, the combiner's and the claim's limbs, the count root spilled at
  `sp + 0x10`, `sp + 0x20`, the challenges' pointer and length) are stated per memory (`VM`).

  ## Main definitions

  * `PV`, `PVal`, `KV`, `VM`, `QInvF`, `FlInvF`, `PeInvF`

  ## Main results

  * `kv_slot`, `kv_heap`, `kv_call`, `hk_frame`, `vm_slot`, `vm_heap`, `vm_call`, `esl_keep`, `slice_keep`,
    `elist_push`, `foldl_take_succ`, `prods_take_succ`, `ac_none`, `limbs_inj`, `ginvF_of`, `xinvF_of`
-/

import Rv64mc.Proof.Bus.GkrW.DDefs
import Rv64mc.Proof.Bus.GkrW.GDefs
import Rv64mc.Proof.Bus.GkrW.HeadCalls
import Rv64mc.Proof.Bus.GkrT.ProductsLoop

namespace Rv64mc.Proof.Bus.GkrW.Pr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.GkrT (BaseM QInv PeInv FlInv GInv XInv rd_set next_slot next_set)

/-- **The products' values**, fixed from instruction 202 on: the count root `c0`, the combiner `cb`, the claim `cl`,
    the challenges `x` (at `xp`, length `xl`), the children `cs` (headers at `q`), the transcript's state `tj`, and the
    memory `M0` they are read in. -/
structure PV where
  c0 : E
  cb : E
  cl : E
  x : List E
  cs : List (List E)
  tj : Model.TState
  xp : Word
  xl : Word
  q : Word
  M0 : MachineState

/-- The children's products, as `afterChildren` folds them. -/
abbrev prods (cs : List (List E)) : List E := cs.map fun c => c.foldl (· * ·) 1

/-- **The values at instruction 202**, read in `M0`: `G` the rest of the run from the products' check on, the
    transcript at `tj`, three children (their headers in `M0`'s heap, each an `ESl`), the challenges at `xp`. -/
def PVal (env : Env) (t : Model.TState) (regs : Reg → Word) (layer : Word) (v : PV) : Prop :=
  G t regs = finR v.c0 (RestL layer.toNat (afterChildren layer.toNat v.cb v.cl v.x v.cs) v.tj) ∧
    TrW env t regs v.M0 v.tj ∧ v.cs.length = 3 ∧ v.q.toNat + 96 ≤ (env.next v.M0).toNat ∧
    (env.next v.M0).toNat ≤ env.heapEnd.toNat ∧
    (∀ j (h : j < v.cs.length), Multilinear.ShuntEvalW.ESl env v.M0 (v.q + BitVec.ofNat 64 (24 * j)) v.cs[j]) ∧
    SliceArgs EListAt v.M0 v.xp v.xl (v.x.map Model.limbs) ∧
    (v.x.map Model.limbs = [] ∨ env.Live v.M0 v.xp (Layouts.E.byteSize * (v.x.map Model.limbs).length))

/-- **`M` keeps `M0`**: `NEXT` no lower, the heap below `M0`'s `NEXT` and every word at or above `top` kept. -/
def KV (env : Env) (top : Word) (M0 M : MachineState) : Prop :=
  (env.next M0).toNat ≤ (env.next M).toNat ∧ HK env M0 M ∧
    ∀ b : Word, top.toNat ≤ b.toNat → M.getMem b = M0.getMem b

/-- **The values in a later memory**: `PVal`, `KV`, the grind slot `0`, the combiner's limbs at `sp + 0x50` and in
    `x22`, the claim's at `sp + 0x48`, `sp + 0x40`, the count root's at `sp + 0x10`, `sp + 0x20`, the challenges'
    pointer and length at `sp + 0x58`, `sp + 0x18`, and the transcript checking. -/
def VM (env : Env) (top : Word) (regs : Reg → Word) (t : Model.TState) (layer : Word) (v : PV) (R : Reg → Word)
    (M : MachineState) : Prop :=
  PVal env t regs layer v ∧ KV env top v.M0 M ∧ M.getMem (top + 18446744073709551256#64) = 0#64 ∧
    M.getMem (top + 18446744073709551280#64) = (Model.limbs v.cb).1 ∧ R .x22 = (Model.limbs v.cb).2 ∧
    M.getMem (top + 18446744073709551272#64) = (Model.limbs v.cl).1 ∧
    M.getMem (top + 18446744073709551264#64) = (Model.limbs v.cl).2 ∧
    v.c0 = Model.ofLimbsW (M.getMem (top + 18446744073709551216#64), M.getMem (top + 18446744073709551232#64)) ∧
    M.getMem (top + 18446744073709551288#64) = v.xp ∧ M.getMem (top + 18446744073709551224#64) = v.xl ∧
    v.tj.checked = true

/-- **The products' loop head with values** (instruction 254), `i` products stored: `QInv` with three children,
    `VM`, the products' buffer `pp` above `M0`'s `NEXT` holding the first `i` products. -/
def QInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (layer : Word)
    (v : PV) (pp : Word) (i : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  QInv env ret top regs m layer 3 v.q pp i R M ∧ VM env top regs t layer v R M ∧
    (env.next v.M0).toNat ≤ pp.toNat ∧ EListAt M pp ((prods (v.cs.take i)).map Model.limbs)

/-- **The fold's head with values** (instruction 266), `j` elements of child `c` (`ch`, at `b` in `M0`'s heap)
    multiplied: `FlInv`, `QInvF`'s values, the accumulator's limbs in `(x10, x11)`. -/
def FlInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (layer : Word)
    (v : PV) (pp : Word) (c : Nat) (ch : List E) (b : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  FlInv env ret top regs m layer 3 v.q pp c b ch.length j R M ∧ VM env top regs t layer v R M ∧
    (env.next v.M0).toNat ≤ pp.toNat ∧ EListAt M pp ((prods (v.cs.take c)).map Model.limbs) ∧
    v.cs[c]? = some ch ∧ EListAt v.M0 b (ch.map Model.limbs) ∧ b.toNat + 16 * ch.length ≤ (env.next v.M0).toNat ∧
    R .x10 = (Model.limbs ((ch.take j).foldl (· * ·) 1)).1 ∧ R .x11 = (Model.limbs ((ch.take j).foldl (· * ·) 1)).2

/-- **Before `poly_eval` with values** (instruction 273): `PeInv` with three children, `VM`, the products at `x25`
    above `M0`'s `NEXT`. -/
def PeInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState) (layer : Word)
    (v : PV) (R : Reg → Word) (M : MachineState) : Prop :=
  PeInv env ret top regs m layer 3 v.q R M ∧ VM env top regs t layer v R M ∧
    (env.next v.M0).toNat ≤ (R .x25).toNat ∧ EListAt M (R .x25) ((prods v.cs).map Model.limbs)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState}

/-! ## Keeping `M0` -/

/-- A frame word `top + c` lies in the frame, below `top`. -/
theorem slot_lo {c : Word} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hc1 : 18446744073709551200 ≤ c.toNat) :
    top.toNat - 416 ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := by
  have := c.isLt
  rw [BitVec.toNat_add]
  omega

/-- `KV` across a store into the frame. -/
theorem kv_slot {M0 X : MachineState} {c w : Word} (h : KV env top M0 X) (hn0 : (env.next M0).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hc1 : 18446744073709551200 ≤ c.toNat) :
    KV env top M0 (X.setMem (top + c) w) := by
  have hlay := env.layout
  have hs := slot_lo hlim hc1
  refine ⟨by rw [next_slot hlim hc1]; exact h.1, fun a ha => ?_, fun b hb => ?_⟩
  · rw [rd_set (by omega)]; exact h.2.1 a ha
  · rw [rd_set (by omega)]; exact h.2.2 b hb

/-- `KV` across a store into the heap above `M0`'s `NEXT`. -/
theorem kv_heap {M0 X : MachineState} {a w : Word} (h : KV env top M0 X)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (ha1 : (env.next M0).toNat ≤ a.toNat)
    (ha2 : a.toNat + 8 ≤ env.heapEnd.toNat) : KV env top M0 (X.setMem a w) := by
  have hlay := env.layout
  refine ⟨by rw [next_set (.inl (by omega))]; exact h.1, fun b hb => ?_, fun b hb => ?_⟩
  · rw [rd_set (by omega)]; exact h.2.1 b hb
  · rw [rd_set (by omega)]; exact h.2.2 b hb

/-- `KV` across a call keeping the heap below `NEXT` and the words at or above `top`. -/
theorem kv_call {M0 X Y : MachineState} (h : KV env top M0 X) (hk : HK env X Y)
    (ha : ∀ b : Word, top.toNat ≤ b.toNat → Y.getMem b = X.getMem b) (hn : (env.next X).toNat ≤ (env.next Y).toNat) :
    KV env top M0 Y :=
  ⟨by have := h.1; omega, fun a ha' => (hk a (by have := h.1; omega)).trans (h.2.1 a ha'),
    fun b hb => (ha b hb).trans (h.2.2 b hb)⟩

/-- **A call's frame keeps the heap below `NEXT`** when what it writes lies at or above the heap's end. -/
theorem hk_frame {sp : Word} {out : Word → Prop} {X Y : MachineState} (hf : env.Frame sp out X Y)
    (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (hout : ∀ a, out a → env.heapEnd.toNat ≤ a.toNat) :
    HK env X Y := fun a ha => hf.getMem_below_next hnx ha fun h => by have := hout a h; omega

/-! ## `VM` across the part's steps -/

/-- `VM` across a store into the frame but at its slots. -/
theorem vm_slot {v : PV} {layer : Word} {R : Reg → Word} {X : MachineState} {c w : Word}
    (h : VM env top regs t layer v R X) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hc1 : 18446744073709551200 ≤ c.toNat) (h38 : c ≠ 18446744073709551256#64) (h50 : c ≠ 18446744073709551280#64)
    (h48 : c ≠ 18446744073709551272#64) (h40 : c ≠ 18446744073709551264#64) (h10 : c ≠ 18446744073709551216#64)
    (h20 : c ≠ 18446744073709551232#64) (h58 : c ≠ 18446744073709551288#64) (h18 : c ≠ 18446744073709551224#64) :
    VM env top regs t layer v R (X.setMem (top + c) w) := by
  obtain ⟨hv, hk, s38, s50, x22, s48, s40, c0, s58, s18, hck⟩ := h
  have r : ∀ d : Word, d ≠ c → (X.setMem (top + c) w).getMem (top + d) = X.getMem (top + d) := fun d hd =>
    MachineState.getMem_setMem_ne fun e => hd ((BitVec.add_right_inj top).1 e)
  refine ⟨hv, kv_slot hk hv.2.2.2.2.1 hlim hc1, by rw [r _ (Ne.symm h38)]; exact s38,
    by rw [r _ (Ne.symm h50)]; exact s50, x22, by rw [r _ (Ne.symm h48)]; exact s48,
    by rw [r _ (Ne.symm h40)]; exact s40, by rw [r _ (Ne.symm h10), r _ (Ne.symm h20)]; exact c0,
    by rw [r _ (Ne.symm h58)]; exact s58, by rw [r _ (Ne.symm h18)]; exact s18, hck⟩

/-- `VM` across a store into the heap above `M0`'s `NEXT`. -/
theorem vm_heap {v : PV} {layer : Word} {R : Reg → Word} {X : MachineState} {a w : Word}
    (h : VM env top regs t layer v R X) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (ha1 : (env.next v.M0).toNat ≤ a.toNat) (ha2 : a.toNat + 8 ≤ env.heapEnd.toNat) :
    VM env top regs t layer v R (X.setMem a w) := by
  obtain ⟨hv, hk, s38, s50, x22, s48, s40, c0, s58, s18, hck⟩ := h
  have hlay := env.layout
  have r : ∀ d : Word, 18446744073709551200 ≤ d.toNat → (X.setMem a w).getMem (top + d) = X.getMem (top + d) :=
    fun d hd => rd_set (by have := slot_lo hlim hd; omega)
  refine ⟨hv, kv_heap hk hlim ha1 ha2, by rw [r _ (by decide)]; exact s38, by rw [r _ (by decide)]; exact s50, x22,
    by rw [r _ (by decide)]; exact s48, by rw [r _ (by decide)]; exact s40,
    by rw [r _ (by decide), r _ (by decide)]; exact c0, by rw [r _ (by decide)]; exact s58,
    by rw [r _ (by decide)]; exact s18, hck⟩

/-- `VM` across a call from `sp = top - 416` writing nothing of the caller's, `x22` kept. -/
theorem vm_call {v : PV} {layer : Word} {R R' : Reg → Word} {X Y : MachineState}
    (h : VM env top regs t layer v R X) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hnx : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hf : env.Frame (top + 18446744073709551200#64) (fun _ => False) X Y)
    (hk : ∀ a : Word, top + 18446744073709551200#64 ≤ a → Y.getMem a = X.getMem a) (h22 : R' .x22 = R .x22) :
    VM env top regs t layer v R' Y := by
  obtain ⟨hv, hkv, s38, s50, x22, s48, s40, c0, s58, s18, hck⟩ := h
  have hsp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have r : ∀ d : Word, 18446744073709551200 ≤ d.toNat → Y.getMem (top + d) = X.getMem (top + d) := fun d hd =>
    hk _ (Tactic.le_of_toNat (by have := slot_lo hlim hd; omega))
  refine ⟨hv, kv_call hkv (hk_frame hf hnx fun _ h => h.elim)
      (fun b hb => hk b (Tactic.le_of_toNat (by omega))) hf.1, by rw [r _ (by decide)]; exact s38,
    by rw [r _ (by decide)]; exact s50, h22.trans x22, by rw [r _ (by decide)]; exact s48,
    by rw [r _ (by decide)]; exact s40, by rw [r _ (by decide), r _ (by decide)]; exact c0,
    by rw [r _ (by decide)]; exact s58, by rw [r _ (by decide)]; exact s18, hck⟩

/-! ## Reading the values back -/

/-- **A child's header and contents read back** from a memory keeping `M0`. -/
theorem esl_keep {M0 M : MachineState} {hd : Word} {c : List E} (h : Multilinear.ShuntEvalW.ESl env M0 hd c)
    (hk : KV env top M0 M) (hh : hd.toNat + 24 ≤ (env.next M0).toNat) : Multilinear.ShuntEvalW.ESl env M hd c := by
  obtain ⟨⟨hl, hE⟩, hlive⟩ := h
  have hw : hd.toNat + 24 < 2 ^ 64 := by have := (env.next M0).isLt; omega
  have e8 : M.getMem (hd + 8#64) = M0.getMem (hd + 8#64) :=
    hk.2.1 _ (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega)]; omega)
  have e16 : M.getMem (hd + 16#64) = M0.getMem (hd + 16#64) :=
    hk.2.1 _ (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, toNat_add_ofNat (by omega)]; omega)
  have hlv : c.map Model.limbs = [] ∨ env.Live M0 (M0.getMem (hd + 8#64))
      (Layouts.E.byteSize * (c.map Model.limbs).length) := .inr (by rw [List.length_map]; exact hlive)
  refine ⟨⟨by rw [e16]; exact hl, by rw [e8]; exact EListAt.keepL hE hlv hk.2.1⟩, ?_⟩
  rw [e8]
  unfold Env.Live at hlive ⊢
  have := hk.1
  omega

/-- **A slice read back** from a memory keeping `M0`'s heap. -/
theorem slice_keep {M0 M : MachineState} {p l : Word} {xs : List E}
    (h : SliceArgs EListAt M0 p l (xs.map Model.limbs))
    (hl : xs.map Model.limbs = [] ∨ env.Live M0 p (Layouts.E.byteSize * (xs.map Model.limbs).length))
    (hk : HK env M0 M) : SliceArgs EListAt M p l (xs.map Model.limbs) :=
  ⟨h.1, EListAt.keepL h.2 hl hk⟩

/-- **An element pushed after `es`**: the two stores at `pp + 16 |es|`. -/
theorem elist_push {X : MachineState} {pp a w0 w1 : Word} {es : List (Word × Word)} (h : EListAt X pp es)
    (ha : a.toNat = pp.toNat + 16 * es.length) (hw : pp.toNat + 16 * (es.length + 1) < 2 ^ 64) :
    EListAt ((X.setMem a w0).setMem (a + 8#64) w1) pp (es ++ [(w0, w1)]) := by
  have e8 : (a + 8#64).toNat = a.toNat + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega)]
  refine ⟨by simp only [List.length_append, List.length_singleton, Layouts.E.byteSize]; omega, fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize]
  have ek : (pp + BitVec.ofNat 64 (16 * k)).toNat = pp.toNat + 16 * k := toNat_add_ofNat (by omega)
  have ek0 : (pp + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0).toNat = pp.toNat + 16 * k := by
    rw [toNat_add_ofNat (by omega), ek]; rfl
  have ek8 : (pp + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8).toNat = pp.toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by omega), ek]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · have hE := h.2 k hk
    simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize] at hE
    rw [List.getElem_append_left hk, rd_set (by omega), rd_set (by omega), rd_set (by omega), rd_set (by omega)]
    exact hE
  · rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_singleton]
    constructor
    · rw [rd_set (by omega)]
      rw [show pp + BitVec.ofNat 64 (16 * es.length) + BitVec.ofNat 64 0 = a from
        BitVec.eq_of_toNat_eq (by rw [ek0, ha])]
      exact MachineState.getMem_setMem_eq
    · rw [show pp + BitVec.ofNat 64 (16 * es.length) + BitVec.ofNat 64 8 = a + 8#64 from
        BitVec.eq_of_toNat_eq (by rw [ek8, e8, ha])]
      exact MachineState.getMem_setMem_eq

/-! ## The mirror -/

/-- The product of `j + 1` elements: the product of `j` times the next. -/
theorem foldl_take_succ (ch : List E) {j : Nat} (hj : j < ch.length) :
    (ch.take (j + 1)).foldl (· * ·) 1 = (ch.take j).foldl (· * ·) 1 * ch[j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.foldl_append]
  rfl

/-- The first `i + 1` products: the first `i` and child `i`'s. -/
theorem prods_take_succ (cs : List (List E)) {i : Nat} {ch : List E} (h : cs[i]? = some ch) :
    (prods (cs.take (i + 1))).map Model.limbs =
      (prods (cs.take i)).map Model.limbs ++ [Model.limbs (ch.foldl (· * ·) 1)] := by
  rw [List.take_add_one, h]
  simp [prods]

/-- **The check failing**: a checking transcript and a claim other than `poly_eval`'s value end the run. -/
theorem ac_none {layer : ℕ} {cb cl : E} {x : List E} {cs : List (List E)} {tj : Model.TState}
    (hck : tj.checked = true) (hne : cl ≠ Model.polyEvalRust (prods cs) cb) :
    RestL layer (afterChildren layer cb cl x cs) tj = none := by
  have hw : (Model.TM.whenChecked (Model.TM.require (cl = Model.polyEvalRust (prods cs) cb))).run tj = none := by
    simp only [Model.TM.whenChecked, Model.TM.checked, StateT.run, bind, StateT.bind, hck, Option.bind_some,
      ite_true]
    show Model.TM.require _ tj = _
    simp only [Model.TM.require, hne, ite_false]
  have hr : (afterChildren layer cb cl x cs).run tj = none := by
    unfold afterChildren
    simp only [StateT.run, bind, StateT.bind] at hw ⊢
    rw [hw]
    rfl
  simp only [RestL, StateT.run, bind, StateT.bind]
  simp only [StateT.run] at hr
  rw [hr]
  rfl

/-- Two elements with the same limbs are equal. -/
theorem limbs_inj {a b : E} (h1 : (Model.limbs a).1 = (Model.limbs b).1) (h2 : (Model.limbs a).2 = (Model.limbs b).2) :
    a = b := by
  rw [← Model.ofLimbsW_limbs a, ← Model.ofLimbsW_limbs b]
  exact congrArg Model.ofLimbsW (Prod.ext h1 h2)

/-! ## The part's ends -/

/-- **`GInvF` from `GInv` and the values**: the check passed or not made. -/
theorem ginvF_of {layer : Word} {v : PV} {R : Reg → Word} {M : MachineState} (hE : Ent env t top regs m)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hGI : GInv env ret top regs m layer 3 R M)
    (hv : PVal env t regs layer v) (hk : KV env top v.M0 M) (h38 : M.getMem (top + 18446744073709551256#64) = 0#64)
    (hc0 : cntR R = v.c0) (h20 : R .x20 = v.q) (h58 : M.getMem (top + 18446744073709551288#64) = v.xp)
    (h25 : R .x25 = v.xl) (hck : v.tj.checked = true → v.cl = Model.polyEvalRust (prods v.cs) v.cb) :
    GInvF env ret top regs m t layer R M := by
  obtain ⟨hG, ⟨hT, hpf⟩, hl3, hq, -, hes, hx, hxl⟩ := hv
  have hB : BaseM env ret top regs m M := hGI.2.2.2.2.2.2.2.2.2.1
  refine ⟨hGI, h38, v.cs, v.x, v.tj, ?_, ⟨trK hE (by omega) hB hT hpf hk.2.2, hpf⟩, hl3, fun j hj => ?_, ?_⟩
  · rw [hG, restL_afterChildren hck, hc0]
  · rw [h20]
    refine esl_keep (hes j hj) hk ?_
    rw [toNat_add_ofNat (by have := (env.next v.M0).isLt; omega)]
    omega
  · rw [h58, h25]
    exact slice_keep hx hxl hk.2.1

/-- **`XInvF` from `XInv` and the values**: the check failed. -/
theorem xinvF_of {layer : Word} {v : PV} {R : Reg → Word} {M : MachineState} (hX : XInv env ret top regs m R M)
    (hv : PVal env t regs layer v) (hck : v.tj.checked = true)
    (hne : v.cl ≠ Model.polyEvalRust (prods v.cs) v.cb) : XInvF env ret top regs m t R M :=
  ⟨hX, by rw [hv.1, ac_none hck hne]; rfl⟩

end Rv64mc.Proof.Bus.GkrW.Pr
