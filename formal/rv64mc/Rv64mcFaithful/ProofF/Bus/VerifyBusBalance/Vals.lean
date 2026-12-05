/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Vals

  **Part B21 of `verify_bus_balance`, the values** (wave B2), labels 1843 to 1945.
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.Back

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)
open Rv64mc.ProofF.Shared.Contracts (MultilinearEvalEC multilinearEvalEP)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-! ## The memories after the parts' stores (local notations, unhygienic: they name the proofs' locals) -/

set_option hygiene false in
local notation "MA" => ((m.setMem (spOf R0 + 0x1e8#64) 72#64).setMem (spOf R0 + 0xc8#64) 3#64)
set_option hygiene false in
local notation "MB2" => ((m1.setMem (r1 .x10) (Model.limbs a0).1).setMem (r1 .x10 + 8#64) (Model.limbs a0).2)
set_option hygiene false in
local notation "MB" => (((((MB2).setMem (spOf R0 + 1312#64) 4#64).setMem (spOf R0 + 1320#64) (r1 .x10)).setMem
  (spOf R0 + 1328#64) 1#64).setMem (spOf R0 + 24#64) (regs .x21))
set_option hygiene false in
local notation "MC2" => ((m.setMem (vq + BitVec.ofNat 64 (16 * j)) (Model.limbs a).1).setMem
  (vq + BitVec.ofNat 64 (16 * j + 8)) (Model.limbs a).2)
set_option hygiene false in
local notation "MC" => ((MC2).setMem (spOf R0 + 1328#64) (BitVec.ofNat 64 j + 1#64))

/-! ## The model -/

theorem ys_ch {Ly : Nat} {vs pt : List E} {ti : Model.TState} {c cl : E} {xs ys : List E} {ch : List (List E)}
    {ty : Model.TState} (h : (ysRun Ly vs pt).run ti = some ((c, xs, cl, ch, ys), ty)) :
    ∃ t3, (chRun Ly vs pt 3).run ti = some ((c, xs, cl, ch), t3) := by
  unfold ysRun at h
  obtain ⟨⟨c', xs', cl', ch'⟩, t3, h1, h⟩ := bind_some_inv h
  obtain ⟨_, t4, -, h⟩ := bind_some_inv h
  obtain ⟨_, t5, -, h⟩ := bind_some_inv h
  obtain ⟨y', t6, -, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, -⟩, -⟩ := h
  exact ⟨t3, h1⟩

theorem ys_xs {Ly : Nat} {vs pt : List E} {ti : Model.TState} {c cl : E} {xs ys : List E} {ch : List (List E)}
    {ty : Model.TState} (h : (ysRun Ly vs pt).run ti = some ((c, xs, cl, ch, ys), ty)) : xs.length = pt.length := by
  obtain ⟨t3, h1⟩ := ys_ch h
  obtain ⟨ts, hs, -⟩ := ch_sc h1
  exact sc_len hs

theorem mle_some {c y : List E} (h : c.length = 2 ^ y.length) (hy : y.length < 64) :
    ∃ a, Model.multilinearEvalRust c y = some a :=
  ⟨_, by unfold Model.multilinearEvalRust; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hy, h⟩)]⟩

theorem mapM_snoc {f : List E → Option E} {ch : List (List E)} {j : Nat} {vj : List E} {a : E} (hj : j < ch.length)
    (h : (ch.take j).mapM f = some vj) (ha : f ch[j] = some a) : (ch.take (j + 1)).mapM f = some (vj ++ [a]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.mapM_append, h]
  simp [ha]

theorem step_lt (Ly : Nat) : layerStep Ly < 64 ∧ 0 < layerStep Ly ∧ layerStep Ly ≤ 2 ∧
    2 ^ layerStep Ly ≤ 4 := by
  rcases Nat.mod_two_eq_zero_or_one Ly with h | h <;> simp only [layerStep, h] <;> decide

/-- **A `multilinear_eval` call's room**: its peak within what `y` and the values leave of the layer. -/
theorem ml_room (Ly n : Nat) :
    layerSpent Ly n 9 + multilinearEvalEP (2 ^ layerStep Ly) (layerStep Ly) ≤ layerSpent Ly n 12 := by
  rw [spent_succ _ _ 11 (by decide), spent_succ _ _ 10 (by decide), spent_succ _ _ 9 (by decide)]
  have e : (layerParts Ly n)[9]'(by simp [layerParts]) = allocP (GenF.Layouts.E.byteSize * 2 ^ layerStep Ly) := rfl
  rw [e]
  rcases Nat.mod_two_eq_zero_or_one Ly with h | h <;> simp only [layerStep, h] <;>
    simp (config := { decide := true }) [multilinearEvalEP, allocP] <;> omega

/-! ## The cuts -/

/-- **`BK` kept** by a memory keeping the children's blocks and the frame words it reads. -/
theorem bk_keep' {bL wb : List Hole} {w : List E} {b ct : E} {Ly : Nat} {vs pt : List E} {vp : Word} {vc : Nat}
    {eqp xp : Word} {c : E} {xs : List E} {ch : List (List E)} {cho ex : List Hole} {spent : Nat}
    {tt tt' : Model.TState} {regs' : Reg → Word} {M' : MachineState} {live' ex' : List Hole} {spent' : Nat}
    (h : BK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt vp vc eqp xp c xs ch cho ex spent tt)
    (hK : LyK env l bs live0 R0 m0 τ0 live' regs' M' bL wb w b ct Ly vs pt vp vc eqp xp c xs (ex' ++ cho) spent' tt')
    (hl : ∀ b ∈ live, b ∈ live')
    (kc : ∀ e ∈ cho, ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size → M'.getMem y = m.getMem y)
    (k40 : M'.getMem (spOf R0 + 0x40#64) = m.getMem (spOf R0 + 0x40#64))
    (ke0 : M'.getMem (spOf R0 + 0xe0#64) = m.getMem (spOf R0 + 0xe0#64))
    (k148 : M'.getMem (spOf R0 + 0x148#64) = m.getMem (spOf R0 + 0x148#64))
    (k70 : M'.getMem (spOf R0 + 0x70#64) = m.getMem (spOf R0 + 0x70#64))
    (kc8 : M'.getMem (spOf R0 + 0xc8#64) = m.getMem (spOf R0 + 0xc8#64)) :
    BK env l bs live0 R0 m0 τ0 live' regs' M' bL wb w b ct Ly vs pt vp vc eqp xp c xs ch cho ex' spent' tt' := by
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := h.lyk.lk.heap.budget
  have hown : ∀ e ∈ chOwn m (spOf R0), e ∈ live := fun e he =>
    h.lyk.hex e (List.mem_append_right _ (List.mem_append_right _ (h.cho ▸ he)))
  obtain ⟨hch, hcho⟩ := Vx.childrenAt_keep hA h.children hown hl k148 k70 kc8 fun e he => kc e (h.cho ▸ he)
  exact ⟨hK, k40.trans h.e40, ke0.trans h.ee0, hcho.trans h.cho, hch⟩

/-- **`BK` from `Ys`**, `y`'s block the other one. -/
theorem bk_ys {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    (h : Ys env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty) :
    BK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct Ly vs pt (m.getMem (spOf R0 + 0xb0#64))
      (m.getMem (spOf R0 + 0xb8#64)).toNat (m.getMem (spOf R0 + 0x40#64)) (m.getMem (spOf R0 + 0xe0#64)) c xs ch
      (chOwn m (spOf R0)) [⟨(regs .x9).toNat, alignSize (16 * layerStep Ly)⟩] (layerSpent Ly pt.length 8) ty := by
  have hv := head_vlen h.model.1
  have hxs := ys_xs h.model.2
  have hpos := (step_lt Ly).2.1
  have eb : eBuf (regs .x9) (layerStep Ly) = [⟨(regs .x9).toNat, alignSize (16 * layerStep Ly)⟩] := by
    simp [vBuf, show layerStep Ly ≠ 0 by omega]
  obtain ⟨hp, hal, hbud⟩ := h.heap
  have hp' : live.Perm (lcOwn R0 m bL wb (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat ++
      (vBuf GenF.Layouts.OptionE.byteSize (m.getMem (spOf R0 + 0x40#64)) pt.length ++
        eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++
        ([⟨(regs .x9).toNat, alignSize (16 * layerStep Ly)⟩] ++ chOwn m (spOf R0))) ++ live0) := by
    refine hp.trans (List.perm_iff_count.2 fun a => ?_)
    simp only [lcOwn, lOwn, eb, List.count_append, List.count_cons, List.count_nil]
    omega
  exact ⟨⟨⟨h.fr, h.slots.res, h.slots.la, h.slots.alloc.1, h.slots.push,
    ⟨h.slots.ta, h.slots.lm, h.slots.lb, h.slots.beta, h.slots.weights, h.slots.layouts, h.slots.alloc.2,
      h.slots.lens, h.slots.consts, h.slots.ptrs, h.slots.count, ⟨by rw [hv]; exact h.slots.values.1,
      h.slots.values.2⟩, h.slots.point⟩, h.slots.layer.1, ⟨hp', hal, hbud⟩⟩, rfl, rfl, hv, h.slots.layer.2,
    h.slots.eqs.1, h.slots.eqs.2.1, h.x.1, h.slots.comb_lo, h.slots.eqs.2.2.1, h.slots.eqs.2.2.2.2,
    ⟨hxs, h.x.2.1, h.x.2.2⟩, h.transcript⟩, rfl, rfl, rfl, h.children⟩

/-- **`VA`, label 1858**: the first child's `multilinear_eval` returned `a0` into the slot at `sp + 0x3c0`; `y` at
`yp` (in `x9`); `72` at `sp + 0x1e8`; the count `3` in `x22`, the push length in `x24`. -/
structure VA (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (vp : Word)
    (vc : Nat) (eqp xp : Word) (c : E) (xs : List E) (cl : E) (ch : List (List E)) (cho : List Hole) (ys : List E)
    (ty : Model.TState) (yp : Word) (a0 : E) : Prop where
  bk : BK env l bs live0 R0 m0 τ0 live regs m bL wb w b ct L vs pt vp vc eqp xp c xs ch cho
    [⟨yp.toNat, alignSize (16 * layerStep L)⟩] (layerSpent L pt.length 8) ty
  y : regs .x9 = yp ∧ yp.toNat % 8 = 0 ∧ ys.length = layerStep L ∧ EsAt m yp ys
  sz : m.getMem (spOf R0 + 0x1f8#64) = BitVec.ofNat 64 (layerStep L) ∧
    m.getMem (spOf R0 + 0x1f0#64) = BitVec.ofNat 64 (16 * layerStep L) ∧ m.getMem (spOf R0 + 0x1e8#64) = 72#64
  n : regs .x22 = 3#64 ∧ regs .x24 = regs .x19
  res : ResultEAtH m (spOf R0 + 0x3c0#64) (some a0)
  model : Head l t w b sh ct tc L vs pt ti ∧ (ysRun L vs pt).run ti = some ((c, xs, cl, ch, ys), ty) ∧
    ∃ h0 : 0 < ch.length, Model.multilinearEvalRust ch[0] ys = some a0

/-- **What the values' loop keeps** at its `j`-th evaluation (`0 < j ≤ 3`): the values' buffer at `vq` (capacity `4`
at `sp + 0x520`, its pointer at `sp + 0x528`, its length `j` at `sp + 0x530`) holding the first `j` children's
evaluations `vj`; `y` at `yp` (in `x9`); the layer's blocks kept at the register file `rk` (whose push words are at
`sp + 0x18` and in `x24`). -/
structure VM (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (vp : Word)
    (vc : Nat) (eqp xp : Word) (c : E) (xs : List E) (cl : E) (ch : List (List E)) (cho : List Hole) (ys : List E)
    (ty : Model.TState) (rk : Reg → Word) (yp vq : Word) (j : Nat) (vj : List E) : Prop where
  bk : BK env l bs live0 R0 m0 τ0 live rk m bL wb w b ct L vs pt vp vc eqp xp c xs ch cho
    [⟨vq.toNat, alignSize 64⟩, ⟨yp.toNat, alignSize (16 * layerStep L)⟩] (layerSpent L pt.length 9) ty
  rk : rk .x2 = regs .x2 ∧ rk .x25 = regs .x25 ∧ rk .x27 = regs .x27 ∧ rk .x26 = regs .x26 ∧
    rk .x21 = m.getMem (spOf R0 + 0x18#64) ∧ rk .x19 = regs .x24
  y : regs .x9 = yp ∧ yp.toNat % 8 = 0 ∧ ys.length = layerStep L ∧ EsAt m yp ys
  sz : m.getMem (spOf R0 + 0x1f8#64) = BitVec.ofNat 64 (layerStep L) ∧
    m.getMem (spOf R0 + 0x1f0#64) = BitVec.ofNat 64 (16 * layerStep L) ∧ m.getMem (spOf R0 + 0x1e8#64) = 72#64
  vals : vq.toNat % 8 = 0 ∧ m.getMem (spOf R0 + 0x520#64) = 4#64 ∧ m.getMem (spOf R0 + 0x528#64) = vq ∧
    m.getMem (spOf R0 + 0x530#64) = BitVec.ofNat 64 j ∧ vj.length = j ∧ EsAt m vq vj
  model : Head l t w b sh ct tc L vs pt ti ∧ (ysRun L vs pt).run ti = some ((c, xs, cl, ch, ys), ty) ∧
    (ch.take j).mapM (fun v => Model.multilinearEvalRust v ys) = some vj ∧ 0 < j ∧ j ≤ 3

/-- **`VL j`, label 1895**: `VM`, the values' pointer in `x10`, `j` in `x13`; the cursors `x8 = 16 (j - 1)`, `x18`
at child `j`'s length word, `x21 = 24 (3 - j)`. -/
structure VL (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (vp : Word)
    (vc : Nat) (eqp xp : Word) (c : E) (xs : List E) (cl : E) (ch : List (List E)) (cho : List Hole) (ys : List E)
    (ty : Model.TState) (rk : Reg → Word) (yp vq : Word) (j : Nat) (vj : List E) : Prop where
  core : VM env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc L vs pt ti vp vc eqp xp c xs cl ch cho ys ty rk
    yp vq j vj
  v : regs .x10 = vq ∧ regs .x13 = BitVec.ofNat 64 j
  cur : regs .x8 = BitVec.ofNat 64 (16 * (j - 1)) ∧
    regs .x18 = m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j + 16) ∧
    regs .x21 = BitVec.ofNat 64 (24 * (3 - j))

/-- **`VS j`, label 1913**: `VL j` and child `j`'s evaluation `a`, its limbs in `x19`, `x22`. -/
structure VS (env : EnvH) (l : Model.LayoutRust) (t : Model.TState) (bs live0 : List Hole) (R0 : Reg → Word)
    (m0 : MachineState) (τ0 : Nat) (live : List Hole) (regs : Reg → Word) (m : MachineState) (bL wb : List Hole)
    (w : List E) (b sh ct : E) (tc : Model.TState) (L : Nat) (vs pt : List E) (ti : Model.TState) (vp : Word)
    (vc : Nat) (eqp xp : Word) (c : E) (xs : List E) (cl : E) (ch : List (List E)) (cho : List Hole) (ys : List E)
    (ty : Model.TState) (rk : Reg → Word) (yp vq : Word) (j : Nat) (vj : List E) : Prop where
  vl : VL env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc L vs pt ti vp vc eqp xp c xs cl ch cho ys ty rk
    yp vq j vj
  ev : ∃ (hj : j < ch.length) (a : E), Model.multilinearEvalRust ch[j] ys = some a ∧
    regs .x19 = (Model.limbs a).1 ∧ regs .x22 = (Model.limbs a).2

namespace Vx

variable (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
include V

/-- **A live `Vec<E>` buffer as a callee's slice**, kept by the call. -/
theorem buf_slice {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {a : Word} {cap : Nat} {xs : List E}
    (hA : AllocAt env.alloc M g live) (hB : BufLive live a xs.length cap) (hE : EsAt M a xs)
    (hw : WindowsH env top M) :
    Contracts.ESliceH env (top + 18446744073709550128#64) a (BitVec.ofNat 64 xs.length) xs M ∧
      KeptH env live [] (top + 18446744073709550128#64) a (GenF.Layouts.E.byteSize * xs.length) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have e : (top + 18446744073709550128#64).toNat = top.toNat - 1488 := toNat_neg (k := 1488) rfl (by omega)
  rcases hB with ⟨-, h0⟩ | ⟨hin, hle, h8⟩
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero h0
    subst hx
    have := a.isLt
    exact ⟨⟨rfl, ⟨by simp only [List.map_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]; omega,
      fun k hk => by simp at hk⟩, .inl rfl⟩, by simpa using (KeptH.zero : KeptH env live [] _ a 0)⟩
  rcases Nat.eq_zero_or_pos xs.length with hx0 | hxp
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero hx0
    subst hx
    have := a.isLt
    exact ⟨⟨rfl, ⟨by simp only [List.map_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]; omega,
      fun k hk => by simp at hk⟩, .inl rfl⟩, by simpa using (KeptH.zero : KeptH env live [] _ a 0)⟩
  have hc0 : cap ≠ 0 := by omega
  have hmem : (⟨a.toNat, alignSize (16 * cap)⟩ : Hole) ∈ eBuf a cap := by simp [eBuf, vBuf, hc0]
  obtain ⟨c1, c2, -⟩ := allocAt_block hA (hin _ hmem)
  have hle' := le_alignSize (16 * cap)
  dsimp only at c1 c2
  refine ⟨⟨rfl, ⟨by simp only [List.length_map, GenF.Layouts.E.byteSize]; omega, fun k hk => ?_⟩, .inr ⟨h8,
    hw.heap (by omega) (by simp only [GenF.Layouts.E.byteSize]; omega), .inl (by
      simp only [GenF.Layouts.E.byteSize]; omega)⟩⟩,
    KeptH.of_block (hin _ hmem) (by simp) (by dsimp only; omega)
      (by simp only [Hole.stop, GenF.Layouts.E.byteSize]; omega) c1 (by simp only [Hole.stop]; omega)⟩
  simp only [List.length_map] at hk
  rw [List.getElem_map]
  exact hE k hk

omit V in
/-- **Child `j`'s `Vec`** in `ChildrenAt`: its words' addresses, its buffer, its scalars. -/
theorem ch_at {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {n : Nat} {ch : List (List E)}
    (hA : AllocAt env.alloc M g live) (hc : ChildrenAt R0 live M n ch)
    (hown : ∀ e ∈ chOwn M (spOf R0), e ∈ live) {j : Nat} (hj : j < 3) :
    let P := M.getMem (spOf R0 + 0x148#64)
    ∃ hjl : j < ch.length, BufLive live (M.getMem (P + BitVec.ofNat 64 (24 * j) + 8#64)) ch[j].length
        (M.getMem (P + BitVec.ofNat 64 (24 * j))).toNat ∧ ch[j].length = n ∧
      EsAt M (M.getMem (P + BitVec.ofNat 64 (24 * j) + 8#64)) ch[j] ∧
      M.getMem (P + BitVec.ofNat 64 (24 * j) + 16#64) = BitVec.ofNat 64 n ∧
      (P + BitVec.ofNat 64 (24 * j) + 8#64).toNat = P.toNat + 24 * j + 8 ∧
      (P + BitVec.ofNat 64 (24 * j) + 16#64).toNat = P.toNat + 24 * j + 16 ∧
      env.alloc.bottom ≤ P.toNat ∧ P.toNat + 24 * j + 24 ≤ env.alloc.top ∧ P.toNat % 8 = 0 := by
  intro P
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨-, h70, hpa, hlen, hch⟩ := hc
  have hjl : j < ch.length := by omega
  obtain ⟨c16, cl, cb, ce⟩ := hch j hjl
  have hob : (⟨P.toNat, alignSize (24 * (M.getMem (spOf R0 + 0x70#64)).toNat)⟩ : Hole) ∈ chOwn M (spOf R0) :=
    List.mem_append_right _ (by simp [P, vBuf, show (M.getMem (spOf R0 + 0x70#64)).toNat ≠ 0 by omega])
  obtain ⟨o1, o2, -⟩ := allocAt_block hA (hown _ hob)
  dsimp only at o1 o2
  have hle := le_alignSize (24 * (M.getMem (spOf R0 + 0x70#64)).toNat)
  have e8 : (P + BitVec.ofNat 64 (24 * j) + 8#64).toNat = P.toNat + 24 * j + 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat (by omega)]; omega
  have e16 : (P + BitVec.ofNat 64 (24 * j) + 16#64).toNat = P.toNat + 24 * j + 16 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat (by omega)]; omega
  exact ⟨hjl, cl ▸ cb, cl, ce, c16, e8, e16, o1, by omega, hpa⟩

omit V in
/-- **A live `Vec<E>`'s scalars below the heap's top.** -/
theorem buf_top {M : MachineState} {g : Rv64mc.Heap.Llff.LHeap} {a : Word} {n cap : Nat}
    (hA : AllocAt env.alloc M g live) (hB : BufLive live a n cap) : n = 0 ∨ a.toNat + 16 * n ≤ env.alloc.top := by
  rcases hB with ⟨-, h0⟩ | ⟨hin, hle, -⟩
  · exact .inl h0
  rcases Nat.eq_zero_or_pos n with h0 | hp
  · exact .inl h0
  have hc0 : cap ≠ 0 := by omega
  obtain ⟨-, c2, -⟩ := allocAt_block hA (hin _ (by simp [eBuf, vBuf, hc0] :
    (⟨a.toNat, alignSize (16 * cap)⟩ : Hole) ∈ eBuf a cap))
  have := le_alignSize (16 * cap)
  dsimp only at c2
  exact .inr (by omega)

omit V in
/-- **`EsAt` from a slice's limbs.** -/
theorem esAt_of {M : MachineState} {a : Word} {xs : List E} (h : Contracts.EListAtH M a (xs.map Model.limbs)) :
    EsAt M a xs := fun k hk => by
  have := h.2 k (by simpa using hk)
  simpa [GenF.Layouts.E.byteSize] using this

/-- **`multilinear_eval`'s writes**, from this frame: a step's, or the result's slot at `sp + 0x3c0`. -/
theorem ml_w {lv : List Hole} {r : Reg → Word} {M : MachineState} {x : Word}
    (h2 : r .x2 = top + 18446744073709550128#64) (h10 : r .x10 = spOf R0 + 960#64)
    (h : HeapW env lv [] (SlotOut GenF.Layouts.ResultE.byteSize) r M x) :
    StepW env lv (spOf R0) x ∨ ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3d8) := by
  unfold HeapW at h
  rw [h2, ← V.sp_eq] at h
  rcases mw_cases h with h | ⟨h3, h4⟩
  · exact .inl h
  · rw [h10, V.frame_toNat (by decide)] at h3 h4
    simp only [GenF.Layouts.ResultE.byteSize] at h4
    exact .inr ⟨h3, by omega⟩

/-- **`multilinear_eval`'s writes as `ScOut`'s.** -/
theorem ml_sc {lv : List Hole} {x : Word}
    (h : StepW env lv (spOf R0) x ∨ ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3d8)) :
    MayWriteH env.stackLimit env.alloc lv [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64)) x := by
  rcases h with (h | h | h | h) | ⟨h3, h4⟩
  · exact .inl h
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · refine .inr (.inl (.inl ⟨?_, ?_⟩)) <;> rw [V.frame_toNat (by decide)] <;>
      (try simp only [GenF.Layouts.ResultVecEE.byteSize]) <;> omega

/-- **The proof's reference** kept by a step's writes and frame words. -/
theorem pr_keep {lv : List Hole} {W : Word → Prop} {M M' : MachineState} (hf : FrameW W M M')
    (hW : ∀ x, W x → StepW env lv (spOf R0) x ∨
        ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568))
    (hl : ∀ b ∈ live0, b ∈ lv) : proofAddr M' (R0 .x12) = proofAddr M (R0 .x12) := by
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have hn := (V.pre.2.1.2.1.1).nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hn
  have t0 := V.ta_off (x := R0 .x12) (Nat.le_refl _) (by simp only [GenF.Layouts.Transcript.byteSize]; omega)
  have e : (R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat =
      (R0 .x12).toNat + GenF.Layouts.Transcript.proof :=
    toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)
  have hp : GenF.Layouts.Transcript.proof < GenF.Layouts.Transcript.byteSize := by decide
  have hp0 : 0 < GenF.Layouts.Transcript.proof := by decide
  unfold proofAddr
  rw [hf _ fun hw => ?_]
  rcases hW _ hw with hs' | ⟨h3, h4⟩
  · exact V.notStep_ta hl (by omega) (by omega) (by omega) hs'
  · have := V.ta_off (x := R0 .x12 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof) (by omega) (by omega)
    omega

set_option maxRecDepth 4000 in
/-- **Labels 1843 to 1857**: the count's spills, the first child's `multilinear_eval` against `y`, to `VA` at 1858. -/
theorem vl_a {nM : Nat} (hMl : MultilinearEvalEC env p L.multilinearEvalE.idx nM) (hnM : 0x5d0 + nM ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    (h : Ys env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty)
    (hk : ∀ regs' m' a0, VA env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti
      (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat (m.getMem (spOf R0 + 0x40#64))
      (m.getMem (spOf R0 + 0xe0#64)) c xs cl ch (chOwn m (spOf R0)) ys ty (regs .x9) a0 →
      Run p i Q ret top rest m0 3716 regs' m') :
    Run p i Q ret top rest m0 3686 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hlim := V.lim
  have hs := V.sp_toNat
  have hstk := V.stk
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := V.win.top_le
  have hw : WindowsH env top m := V.win.after hcd
  have h16 := V.al
  have e1e8 : top + 18446744073709550616#64 = spOf R0 + 0x1e8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ec8 : top + 18446744073709550328#64 = spOf R0 + 0xc8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e148 : top + 18446744073709550456#64 = spOf R0 + 0x148#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1f8 : top + 18446744073709550632#64 = spOf R0 + 0x1f8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hK := bk_ys h
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hK.lyk.lk.heap.budget
  have hown : ∀ e ∈ chOwn m (spOf R0), e ∈ live := fun e he =>
    hK.lyk.hex e (List.mem_append_right _ (List.mem_append_right _ he))
  obtain ⟨hj0, cb0, cl0, ce0, c16, e8, e16, o1, o2, o3⟩ := ch_at hA h.children hown (j := 0) (by decide)
  simp only [Nat.mul_zero, BitVec.add_zero, Nat.add_zero] at cb0 ce0 c16 e8 e16 o2
  obtain ⟨y1f8, y1f0, ylen, yb, ye⟩ := h.y
  obtain ⟨hsl, hspos, hst2, -⟩ := step_lt Ly
  obtain ⟨a0, ha0⟩ := mle_some (c := ch[0]) (y := ys) (by rw [cl0, ylen]) (by omega)
  -- the two spills
  have k1 : ∀ y : Word, y.toNat < env.alloc.top → (MA).getMem y = m.getMem y := fun y hy => by
    rw [V.fw_heap (c := 0xc8) (by decide) _ hy, V.fw_heap (c := 0x1e8) (by decide) _ hy]
  have nsf : ∀ c, c < 0x5d0 → ¬ StepW env live (spOf R0) (spOf R0 + BitVec.ofNat 64 c) := fun c hc =>
    notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega)
  have hA1 : AllocAt env.alloc MA g live :=
    allocAt_store (allocAt_store hA (nsf 0x1e8 (by decide))) (nsf 0xc8 (by decide))
  have hcd1 : (MA).code = m0.code := by simp only [MachineState.code_setMem]; exact hcd
  have hw1 : WindowsH env top MA := V.win.after hcd1
  have r8 : (MA).getMem (m.getMem (spOf R0 + 328#64) + 8#64) = m.getMem (m.getMem (spOf R0 + 328#64) + 8#64) :=
    k1 _ (by omega)
  have r16 : (MA).getMem (m.getMem (spOf R0 + 328#64) + 16#64) = m.getMem (m.getMem (spOf R0 + 328#64) + 16#64) :=
    k1 _ (by omega)
  have hpos2 := Nat.two_pow_pos (layerStep Ly)
  have ct0 := buf_top hA cb0
  have ce1 : EsAt MA (m.getMem (m.getMem (spOf R0 + 328#64) + 8#64)) ch[0] :=
    esAt_keep (by rcases ct0 with h0 | h0 <;> omega) ce0 fun x h3 h4 => k1 x (by rcases ct0 with h0 | h0 <;> omega)
  have hsl0 := V.buf_slice hA1 cb0 ce1 hw1
  have yt := buf_top hA yb
  have ye1 : EsAt MA (regs .x9) ys :=
    esAt_keep (by rcases yt with h0 | h0 <;> omega) ye fun x h3 h4 => k1 x (by rcases yt with h0 | h0 <;> omega)
  have hsly := V.buf_slice hA1 (ylen ▸ yb) ye1 hw1
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x22 = 3#64 :=
    ⟨hK.lyk.lk.fr.sp.trans V.sp_eq, h.n⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [3716, 3882] with [hL, hnM] using [hMl ch[0] ys live [] τ]
  all_goals subst hP
  all_goals simp only [e1e8, ec8, e148, e3c0, e1f8] at *
  all_goals simp only [r8, r16] at *
  · exact absurd hc (by decide)
  · exact hw.heap (by rw [e8]; omega) (by rw [e8]; omega)
  · rw [e8]; omega
  · exact hw.heap (by rw [e16]; omega) (by rw [e16]; omega)
  · rw [e16]; omega
  · exact V.static (V.fr_store (c := 0xc8) (by decide) _ (V.fr_store (c := 0x1e8) (by decide) _ hK.lyk.lk.fr
      hK.lyk.lk.fr.sp) hK.lyk.lk.fr.sp).frame
  · rw [toNat_neg (k := 1488) rfl (by omega), V.frame_toNat (by decide)]
    simp only [GenF.Layouts.ResultE.byteSize]
    exact .inl ⟨by omega, by omega⟩
  · rw [c16, cl0]
  · exact hsl0.1.2.1.1
  · exact hsl0.1.2.1.2
  · exact hsl0.1.2.2
  · exact hsl0.2
  · rw [y1f8, ylen]
  · exact hsly.1.2.1.2
  · exact hsly.1.2.2
  · exact hsly.2
  · rcases ct0 with h0 | h0
    · exact .inl (List.eq_nil_of_length_eq_zero h0)
    · refine .inr (.inr ?_); rw [V.frame_toNat (by decide)]; simp only [GenF.Layouts.E.byteSize]; omega
  · rcases yt with h0 | h0
    · exact .inl (List.eq_nil_of_length_eq_zero (ylen.trans h0))
    · refine .inr (.inr ?_); rw [V.frame_toNat (by decide), ylen]; simp only [GenF.Layouts.E.byteSize]; omega
  · exact ⟨g, hA1, by simp, hτg⟩
  · intro fr st r' m' ⟨h2, hS⟩ hacc
    rw [cl0, ylen] at hS
    refine V.hstop fr st r' m' ⟨h2, .inl (Vx.room_layer hτ ?_ hS)⟩ hacc
    have := ml_room Ly pt.length
    have := spent_le (heads_layer h.model.1).1 pt.length 12
    rw [spent_succ _ _ 8 (by decide)] at *
    omega
  have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => hK.lyk.lk.heap.perm.symm.subset (List.mem_append_right _ hb)
  have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
  have kmf : ∀ c, c < 0x5d0 → c ≠ 0x1e8 → c ≠ 0xc8 → (MA).getMem (spOf R0 + BitVec.ofNat 64 c) =
      m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h1 h2 =>
    (V.fw_ne (by decide) hc h2 _).trans (V.fw_ne (by decide) hc h1 _)
  have hK1 := V.lyk_store (c := 0xc8) 3#64 (V.lyk_store (c := 0x1e8) 72#64 hK.lyk (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl rfl rfl rfl rfl
  have hfT : FrameW (fun x => StepW env live (spOf R0) x ∨
      ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3d8)) MA m1 :=
    fun x hx => hret1_14 x fun hw => hx (V.ml_w rfl rfl hw)
  have hW : ∀ x, (StepW env live (spOf R0) x ∨
      ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3d8)) →
      StepW env live (spOf R0) x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) :=
    fun x hx => hx.imp id fun ⟨h3, h4⟩ => ⟨by omega, by omega⟩
  have hfS : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64))) MA m1 :=
    hfT.mono fun x hx => V.ml_sc hx
  obtain ⟨g', lv', hA', hPR, hlv, hres, -, -, hy'⟩ := hret1_16
  subst hlv
  have htr := V.tr_keep hK1.transcript hK1.lk.fr.proof hA1 hfT hW hl0 (Nat.le_refl _)
  have hpr := V.pr_keep hfT hW hl0
  have hres' : ResultEAtH m1 (spOf R0 + 0x3c0#64) (some a0) := by rw [← ha0]; exact hres
  have hye : EsAt m1 (regs .x9) ys := esAt_of hy'.2.1
  have hcho : ∀ e ∈ chOwn m (spOf R0), ∀ y : Word, e.addr ≤ y.toNat → y.toNat < e.addr + e.size →
      m1.getMem y = m.getMem y := fun e he y h3 h4 => by
    have hm : e ∈ lcOwn R0 MA bL wb (m.getMem (spOf R0 + 0xb0#64)) (m.getMem (spOf R0 + 0xb8#64)).toNat ++
        (vBuf GenF.Layouts.OptionE.byteSize (m.getMem (spOf R0 + 0x40#64)) pt.length ++
          eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++
          ([⟨(regs .x9).toNat, alignSize (16 * layerStep Ly)⟩] ++ chOwn m (spOf R0))) :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he))
    obtain ⟨c1, c2, -⟩ := allocAt_block hA (hown e he)
    exact (hfS y (V.sc_nb hA1 hK1.lk.heap.perm f3c0 hm h3 h4)).trans (k1 y (by omega))
  have kf : ∀ c, c < 0x5d0 → c + 8 ≤ 0x3c0 → c ≠ 0x1e8 → c ≠ 0xc8 →
      m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h1 h2 h3 =>
    (V.sc_kc hfS hc (.inl h1)).trans (kmf c hc h2 h3)
  have k1e8 : m1.getMem (spOf R0 + 0x1e8#64) = 72#64 :=
    (V.sc_kc hfS (c := 0x1e8) (by decide) (.inl (by decide))).trans
      ((V.fw_ne (c := 0xc8) (d := 0x1e8) (by decide) (by decide) (by decide) _).trans MachineState.getMem_setMem_eq)
  have kc8 : m1.getMem (spOf R0 + 0xc8#64) = m.getMem (spOf R0 + 0xc8#64) :=
    (V.sc_kc hfS (c := 0xc8) (by decide) (.inl (by decide))).trans
      (MachineState.getMem_setMem_eq.trans h.children.1.symm)
  have hy8 : (regs .x9).toNat % 8 = 0 := by
    rcases yb with ⟨-, h0⟩ | ⟨-, -, h8⟩
    · omega
    · exact h8
  refine hk _ _ a0 ⟨bk_keep' hK ?_ (fun b hb => hb) hcho (kf 0x40 (by decide) (by decide) (by decide) (by decide))
      (kf 0xe0 (by decide) (by decide) (by decide) (by decide))
      (kf 0x148 (by decide) (by decide) (by decide) (by decide))
      (kf 0x70 (by decide) (by decide) (by decide) (by decide)) kc8,
    ⟨Tactic.rf_get_x9 .., hy8, ylen, hye⟩,
    ⟨(kf 0x1f8 (by decide) (by decide) (by decide) (by decide)).trans y1f8,
      (kf 0x1f0 (by decide) (by decide) (by decide) (by decide)).trans y1f0, k1e8⟩,
    ⟨Tactic.rf_get_x22 .., Tactic.rf_get_x24 ..⟩, hres', h.model.1, h.model.2, hj0, ha0⟩ ?_
  · have hK2 := V.lyk_call hK1 hA1 hτg hτ hfS hA' hPR (new := []) (List.Perm.refl _) htr hpr
      (regs' := Tactic.rf (r1 .x0) (r1 .x1) (top + 18446744073709550128#64) (r1 .x3) (r1 .x4) (r1 .x5)
        (r1 .x6) (r1 .x7) (regs .x8) (regs .x9) (r1 .x10) (r1 .x11) (r1 .x12) (r1 .x13)
        (r1 .x14) (r1 .x15) (r1 .x16) (r1 .x17) (regs .x18) (regs .x19) (24#64) (regs .x21)
        (3#64) (regs .x23) (regs .x19) (regs .x25) (regs .x26) (regs .x27) (r1 .x28) (r1 .x29)
        (r1 .x30) (r1 .x31))
      ((Tactic.rf_get_x2 ..).trans V.sp_eq.symm) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x19 ..)
    simpa only [List.append_nil, Nat.add_zero] using hK2
  rw [hret1_17]; exact hcd1

omit V in
theorem esAt_one {M : MachineState} {a : Word} {e : E} (h0 : M.getMem a = (Model.limbs e).1)
    (h1 : M.getMem (a + 8#64) = (Model.limbs e).2) : EsAt M a [e] := fun k hk => by
  obtain rfl : k = 0 := by simpa using hk
  exact ⟨by simpa using h0, by simpa using h1⟩

omit V in
theorem spent_nine (Ly n : Nat) : layerSpent Ly n 9 = layerSpent Ly n 8 + 64 := by
  rw [spent_succ _ _ 8 (by decide)]; rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 270000 in -- one executor run: the values' allocation and its stop
/-- **Labels 1858 to 1894**: the first evaluation `Ok`, the values' buffer allocated (`__rust_alloc`'s stop without
room) with it first, capacity `4`, the cursors set, to `VL 1` at 1895. -/
theorem vl_b {nA : Nat} (hRA : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx nA)
    (hnA : 0x5d0 + nA ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cl : E} {ch : List (List E)}
    {cho : List Hole} {ys : List E} {ty : Model.TState} {yp : Word} {a0 : E}
    (h : VA env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho ys ty
      yp a0)
    (hk : ∀ live' regs' m' vq, VL env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp
      xp c xs cl ch cho ys ty regs yp vq 1 [a0] → Run p i Q ret top rest m0 3790 regs' m') :
    Run p i Q ret top rest m0 3716 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hstk := V.stk
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := V.win.top_le
  have hK := h.bk
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hK.lyk.lk.heap.budget
  have ha := hRA.site V.hae (g := g) (lv := live) hτg
  have rt : m.getMem (spOf R0 + 0x3c0#64) = 0#64 := h.res.1
  have rlo : m.getMem (spOf R0 + 0x3c8#64) = (Model.limbs a0).1 := by
    have := h.res.2.1; rw [BitVec.add_assoc] at this; exact this
  have rhi : m.getMem (spOf R0 + 0x3d0#64) = (Model.limbs a0).2 := by
    have := h.res.2.2; rw [BitVec.add_assoc] at this; exact this
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c8 : top + 18446744073709551096#64 = spOf R0 + 0x3c8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d0 : top + 18446744073709551104#64 = spOf R0 + 0x3d0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e120 : top + 18446744073709550416#64 = spOf R0 + 0x120#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e520 : top + 18446744073709551440#64 = spOf R0 + 0x520#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e528 : top + 18446744073709551448#64 = spOf R0 + 0x528#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e530 : top + 18446744073709551456#64 = spOf R0 + 0x530#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e18 : top + 18446744073709550152#64 = spOf R0 + 0x18#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e148 : top + 18446744073709550456#64 = spOf R0 + 0x148#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1e8 : top + 18446744073709550616#64 = spOf R0 + 0x1e8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x22 = 3#64 :=
    ⟨hK.lyk.lk.fr.sp.trans V.sp_eq, h.n.1⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [3790, 5102, 3892, 3884] with [hL, hnA] using [ha]
  all_goals subst hP
  all_goals simp only [e3c0, e3c8, e3d0, e120, e520, e528, e530, e18, e148, e1e8] at *
  all_goals simp only [rt, rlo, rhi] at *
  · exact V.static hK.lyk.lk.fr.frame
  · exact AllocAtS.intro hA
  · decide
  · intro fr st r' m' hS hacc
    obtain ⟨h2, hg⟩ := hS
    have hg' : galloc g 64 8 = none := hg
    have hnr := galloc_none_not_room hA.1 hτg (by decide) hg'
    refine V.hstop fr st r' m' ⟨h2, .inl (Vx.room_layer hτ ?_ hnr)⟩ hacc
    have := spent_le (heads_layer h.model.1).1 pt.length 9
    rw [spent_nine] at this
    exact this
  all_goals try
    (obtain ⟨g', hN⟩ := hret1_16
     have hN' : Auto.AllocNew env g live τ 64 8 (r1 .x10).toNat g' m1 := hN
     have q1 := hN'.lo
     have q2 := hN'.hi
     have q3 := hN'.al8
     have q4 : alignSize 64 = 64 := by decide)
  · exact hw.heap (by omega) (by omega)
  · omega
  · exact (V.win.after (by rw [hret1_17]; exact hcd)).noCodeAt (hw.heap (by omega) (by omega)) (by decide)
  · exact hw.heap (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  · rw [toNat_add_ofNat (by omega)]; omega
  · exact (V.win.after (by simp only [MachineState.code_setMem]; rw [hret1_17]; exact hcd)).noCodeAt
      (hw.heap (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)) (by decide)
  · exact absurd hc (by decide)
  · have q8 : (r1 .x10 + 8#64).toNat = (r1 .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb => hK.lyk.lk.heap.perm.symm.subset (List.mem_append_right _ hb)
    have hfa : FrameW (StepW env live (spOf R0)) m m1 := by rw [V.sp_eq]; exact hret1_14
    have hK1 := (V.lyk_alloc hK.lyk hA hτ (Nat.le_refl _) hfa hN').perm List.perm_append_comm
    have hf2 : FrameW (fun x => x = r1 .x10 ∨ x = r1 .x10 + 8#64) m1 MB2 :=
      ((FrameW.refl _ _).setMem (.inl rfl)).setMem (.inr rfl)
    obtain ⟨hK2, kex2, kf2⟩ := V.lyk_inb hK1 hf2 (fun x hx => by
        refine ⟨_, List.mem_singleton_self _, ?_, ?_⟩ <;> rcases hx with rfl | rfl <;> dsimp only <;> omega)
      (regs' := regs) rfl rfl rfl rfl rfl rfl
    have hK3 := V.lyk_store (c := 0x18) (regs .x21) (V.lyk_store (c := 0x530) 1#64 (V.lyk_store (c := 0x528) (r1 .x10)
      (V.lyk_store (c := 0x520) 4#64 hK2 (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
        rfl) (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl) (by decide)
      (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl) (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    have e9 : layerSpent Ly pt.length 8 + alignSize 64 = layerSpent Ly pt.length 9 := by rw [spent_nine]; rfl
    rw [e9] at hK3
    have kF2 : ∀ c, c < 0x5d0 → (MB2).getMem (spOf R0 + BitVec.ofNat 64 c)
        = m.getMem (spOf R0 + BitVec.ofNat 64 c) :=
      fun c hc => (kf2 c hc).trans (hfa _ (notStep_frame (by omega) (Nat.le_refl _) (by rw [V.frame_toNat hc]; omega)))
    have kF : ∀ c, c < 0x5d0 → c ≠ 0x520 → c ≠ 0x528 → c ≠ 0x530 → c ≠ 0x18 →
        (MB).getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h1 h2 h3 h4 => by
      rw [V.fw_ne (by decide) hc h4, V.fw_ne (by decide) hc h3, V.fw_ne (by decide) hc h2, V.fw_ne (by decide) hc h1]
      exact kF2 c hc
    have kH : ∀ y : Word, y.toNat < env.alloc.top → (MB).getMem y = (MB2).getMem y := fun y hy => by
      rw [V.fw_heap (by decide) _ hy, V.fw_heap (by decide) _ hy,
          V.fw_heap (by decide) _ hy, V.fw_heap (by decide) _ hy]
    have kB : ∀ e ∈ [(⟨yp.toNat, alignSize (16 * layerStep Ly)⟩ : Hole)] ++ cho,
        ∀ y : Word, e.addr ≤ y.toNat →
        y.toNat < e.addr + e.size → (MB).getMem y = m.getMem y := fun e he y h3 h4 => by
      have hel : e ∈ live := hK.lyk.hex e (List.mem_append_right _ he)
      obtain ⟨c1, c2, -⟩ := allocAt_block hA hel
      rw [kH y (by omega), kex2 e he y h3 h4]
      exact hfa y (notStep_block hA hel h3 h4)
    have hy8 := h.y.2.1
    have hyl := h.y.2.2.1
    obtain ⟨-, hyc, -⟩ := allocAt_block hA (hK.lyk.hex ⟨yp.toNat, alignSize (16 * layerStep Ly)⟩ (by simp))
    have hal := le_alignSize (16 * layerStep Ly)
    dsimp only at hyc
    have hye : EsAt MB yp ys := esAt_keep (by omega) h.y.2.2.2 fun x h3 h4 =>
      kB _ (List.mem_append_left _ (List.mem_singleton_self _)) x h3 (by dsimp only; omega)
    have v0 : (MB).getMem (r1 .x10) = (Model.limbs a0).1 := by
      rw [kH _ (by omega), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [q8]; omega)),
        MachineState.getMem_setMem_eq]
    have v8 : (MB).getMem (r1 .x10 + 8#64) = (Model.limbs a0).2 := by
      rw [kH _ (by omega), MachineState.getMem_setMem_eq]
    have s520 : (MB).getMem (spOf R0 + 0x520#64) = 4#64 := by
      rw [V.fw_ne (c := 0x18) (d := 0x520) (by decide) (by decide) (by decide),
        V.fw_ne (c := 0x530) (d := 0x520) (by decide) (by decide) (by decide),
        V.fw_ne (c := 0x528) (d := 0x520) (by decide) (by decide) (by decide)]
      exact MachineState.getMem_setMem_eq
    have s528 : (MB).getMem (spOf R0 + 0x528#64) = r1 .x10 := by
      rw [V.fw_ne (c := 0x18) (d := 0x528) (by decide) (by decide) (by decide),
        V.fw_ne (c := 0x530) (d := 0x528) (by decide) (by decide) (by decide)]
      exact MachineState.getMem_setMem_eq
    have s530 : (MB).getMem (spOf R0 + 0x530#64) = 1#64 := by
      rw [V.fw_ne (c := 0x18) (d := 0x530) (by decide) (by decide) (by decide)]
      exact MachineState.getMem_setMem_eq
    refine hk _ _ _ (r1 .x10) ⟨⟨bk_keep' hK hK3 (fun b hb => List.mem_cons_of_mem _ hb)
        (fun e he => kB e (List.mem_append_right _ he)) (kF 0x40 (by decide) (by decide) (by decide) (by decide)
        (by decide)) (kF 0xe0 (by decide) (by decide) (by decide) (by decide) (by decide))
        (kF 0x148 (by decide) (by decide) (by decide) (by decide) (by decide))
        (kF 0x70 (by decide) (by decide) (by decide) (by decide) (by decide))
        (kF 0xc8 (by decide) (by decide) (by decide) (by decide) (by decide)),
      ⟨hR_1.trans (Tactic.rf_get_x2 ..).symm, (Tactic.rf_get_x25 ..).symm, (Tactic.rf_get_x27 ..).symm,
        (Tactic.rf_get_x26 ..).symm,
            MachineState.getMem_setMem_eq.symm, h.n.2.symm.trans (Tactic.rf_get_x24 ..).symm⟩,
      ⟨(Tactic.rf_get_x9 ..).trans h.y.1, hy8, hyl, hye⟩,
      ⟨(kF 0x1f8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sz.1,
        (kF 0x1f0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sz.2.1,
        (kF 0x1e8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sz.2.2⟩,
      ⟨q3, s520, s528, s530, rfl, esAt_one v0 v8⟩,
      h.model.1, h.model.2.1, mapM_snoc (j := 0) h.model.2.2.1 rfl h.model.2.2.2, by decide, by decide⟩,
      ⟨Tactic.rf_get_x10 .., Tactic.rf_get_x13 ..⟩,
      ⟨Tactic.rf_get_x8 .., (Tactic.rf_get_x18 ..).trans (by rw [kF2 0x148 (by decide),
        kF 0x148 (by decide) (by decide) (by decide) (by decide) (by decide)]),
        (Tactic.rf_get_x21 ..).trans (by rw [kF2 0x1e8 (by decide), h.sz.2.2]; rfl)⟩⟩ ?_
    simp only [MachineState.code_setMem]; rw [hret1_17]; exact hcd
  · exact absurd (by decide) hc_1
  · exact absurd (by decide) hc_1

omit V in
theorem cnt_step {j : Nat} (hj : 0 < j ∧ j < 3) :
    BitVec.ofNat 64 (24 * (3 - j)) + 18446744073709551592#64 = BitVec.ofNat 64 (24 * (3 - (j + 1))) ∧
      (BitVec.ofNat 64 (24 * (3 - (j + 1))) = 0#64 ↔ j + 1 = 3) ∧ BitVec.ofNat 64 j ≠ 4#64 ∧
      BitVec.ofNat 64 (16 * (j - 1)) + 16#64 = BitVec.ofNat 64 (16 * (j + 1 - 1)) ∧
      BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
  have ev : ∀ {x y : BitVec 64}, x.toNat = y.toNat → x = y := BitVec.eq_of_toNat_eq
  have ne : ∀ {x y : BitVec 64}, x.toNat ≠ y.toNat → x ≠ y := fun h e => h (e ▸ rfl)
  obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
  · exact ⟨ev (by simp), iff_of_false (ne (by simp)) (by omega), ne (by simp), ev (by simp), ev (by simp)⟩
  · exact ⟨ev (by simp), iff_of_true (ev (by simp)) rfl, ne (by simp), ev (by simp), ev (by simp)⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 310000 in -- one executor run: the `multilinear_eval` call and the capacity check
/-- **Labels 1895 to 1912**: child `j`'s `multilinear_eval` against `y`, `Ok` (so the `Err` exits 2540 and 2551 are
not taken), its limbs in `x19`, `x22`; the length `j` against the capacity `4` (so the growth at 1928 is never
taken), to `VS` at 1913. -/
theorem vl_s1 {nM : Nat} (hMl : MultilinearEvalEC env p L.multilinearEvalE.idx nM) (hnM : 0x5d0 + nM ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cl : E} {ch : List (List E)}
    {cho : List Hole} {ys : List E} {ty : Model.TState} {rk : Reg → Word} {yp vq : Word} {j : Nat} {vj : List E}
    (h : VL env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho ys ty rk
      yp vq j vj) (hj : j < 3)
    (hk : ∀ regs' m', VS env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl
      ch cho ys ty rk yp vq j vj → Run p i Q ret top rest m0 3826 regs' m') :
    Run p i Q ret top rest m0 3790 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hstk := V.stk
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hwt := V.win.top_le
  have hC := h.core
  have hK := hC.bk
  have hj0 := hC.model.2.2.2.1
  obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hK.lyk.lk.heap.budget
  have hown : ∀ e ∈ chOwn m (spOf R0), e ∈ live := fun e he =>
    hK.lyk.hex e (List.mem_append_right _ (List.mem_append_right _ (hK.cho ▸ he)))
  obtain ⟨hjl, cbj, clj, cej, c16j, e8j, e16j, o1, o2, o3⟩ := ch_at hA hK.children hown (j := j) hj
  have ea : m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j + 16) + 18446744073709551608#64 =
      m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) + 8#64 := by
    rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  have eb : m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j + 16) =
      m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j) + 16#64 := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  obtain ⟨y9, hy8, ylen, ye⟩ := hC.y
  obtain ⟨hsl, hspos, hst2, -⟩ := step_lt Ly
  obtain ⟨a, ha⟩ := mle_some (c := ch[j]) (y := ys) (by rw [clj, ylen]) (by omega)
  have hpos2 := Nat.two_pow_pos (layerStep Ly)
  have ctj := buf_top hA cbj
  have hslj := V.buf_slice hA cbj cej hw
  have yb : BufLive live yp ys.length ys.length := by
    rw [ylen]
    have hs0 : layerStep Ly ≠ 0 := by omega
    refine .inr ⟨fun e he => ?_, Nat.le_refl _, hy8⟩
    simp only [eBuf, vBuf, hs0, ite_false, List.mem_singleton] at he
    subst he
    exact hK.lyk.hex _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
  have yt := buf_top hA yb
  have hsly := V.buf_slice hA yb ye hw
  have e3c0 : top + 18446744073709551088#64 = spOf R0 + 0x3c0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3c8 : top + 18446744073709551096#64 = spOf R0 + 0x3c8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e3d0 : top + 18446744073709551104#64 = spOf R0 + 0x3d0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e120 : top + 18446744073709550416#64 = spOf R0 + 0x120#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e520 : top + 18446744073709551440#64 = spOf R0 + 0x520#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e528 : top + 18446744073709551448#64 = spOf R0 + 0x528#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e530 : top + 18446744073709551456#64 = spOf R0 + 0x530#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e18 : top + 18446744073709550152#64 = spOf R0 + 0x18#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ee0 : top + 18446744073709550352#64 = spOf R0 + 0xe0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e1f8 : top + 18446744073709550632#64 = spOf R0 + 0x1f8#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have hR : regs .x2 = top + 18446744073709550128#64 ∧
      regs .x18 = m.getMem (spOf R0 + 0x148#64) + BitVec.ofNat 64 (24 * j + 16) ∧
      regs .x8 = BitVec.ofNat 64 (16 * (j - 1)) ∧ regs .x21 = BitVec.ofNat 64 (24 * (3 - j)) ∧ regs .x10 = vq ∧
      regs .x13 = BitVec.ofNat 64 j ∧ regs .x9 = yp :=
    ⟨(hC.rk.1.symm.trans hK.lyk.lk.fr.sp).trans V.sp_eq, h.cur.2.1, h.cur.1, h.cur.2.2, h.v.1, h.v.2, y9⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [3826, 3846, 3892, 5080, 5102] with [hL, hnM] using [hMl ch[j] ys live [] τ]
  all_goals subst hP
  all_goals simp only [e3c0, e3c8, e3d0, e120, e520, e528, e530, e18, ee0, e1f8] at *
  all_goals simp only [ea] at *
  all_goals simp only [eb] at *
  · exact V.static hK.lyk.lk.fr.frame
  · rw [toNat_neg (k := 1488) rfl (by omega), V.frame_toNat (by decide)]
    simp only [GenF.Layouts.ResultE.byteSize]
    exact .inl ⟨by omega, by omega⟩
  · rw [c16j, clj]
  · exact hslj.1.2.1.1
  · exact hslj.1.2.1.2
  · exact hslj.1.2.2
  · exact hslj.2
  · rw [hC.sz.1, ylen]
  · exact hsly.1.2.1.2
  · exact hsly.1.2.2
  · exact hsly.2
  · rcases ctj with h0 | h0
    · exact .inl (List.eq_nil_of_length_eq_zero h0)
    · refine .inr (.inr ?_); rw [V.frame_toNat (by decide)]; simp only [GenF.Layouts.E.byteSize]; omega
  · rcases yt with h0 | h0
    · exact .inl (List.eq_nil_of_length_eq_zero h0)
    · refine .inr (.inr ?_); rw [V.frame_toNat (by decide)]; simp only [GenF.Layouts.E.byteSize]; omega
  · exact ⟨g, hA, by simp, hτg⟩
  · intro fr st r' m' ⟨h2, hS⟩ hacc
    rw [clj, ylen] at hS
    refine V.hstop fr st r' m' ⟨h2, .inl (Vx.room_layer hτ ?_ hS)⟩ hacc
    have := ml_room Ly pt.length
    have := spent_le (heads_layer hC.model.1).1 pt.length 12
    omega
  all_goals
    obtain ⟨g', lv', hA', hPR, hlv, hres, -, -, hy'⟩ := hret1_16
    rw [ha] at hres
    have hfT : FrameW (fun x => StepW env live (spOf R0) x ∨
        ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3d8)) m m1 :=
      fun x hx => hret1_14 x fun hw => hx (V.ml_w rfl rfl hw)
    have hfS : FrameW (MayWriteH env.stackLimit env.alloc live [] (spOf R0) (ScOut R0 (spOf R0 + 0x3c0#64))) m m1 :=
      hfT.mono fun x hx => V.ml_sc hx
    have ht : m1.getMem (spOf R0 + 960#64) = 0#64 := hres.1
    have k520 : m1.getMem (spOf R0 + 1312#64) = 4#64 :=
      (V.sc_kc hfS (c := 0x520) (by decide) (.inr (by decide))).trans hC.vals.2.1
  · rw [ht] at hc_1; exact absurd (by decide) hc_1
  · rw [ht] at hc_1; exact absurd (by decide) hc_1
  · rw [ht] at hc_1; exact absurd (by decide) hc_1
  · rw [k520] at hc; exact absurd hc (cnt_step ⟨hj0, hj⟩).2.2.1
  · have hl0 : ∀ b ∈ live0, b ∈ live := fun b hb =>
      hK.lyk.lk.heap.perm.symm.subset (List.mem_append_right _ hb)
    have f3c0 := V.frame_toNat (R0 := R0) (c := 0x3c0) (by decide)
    have hW : ∀ x, (StepW env live (spOf R0) x ∨
        ((spOf R0).toNat + 0x3c0 ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x3d8)) →
        StepW env live (spOf R0) x ∨ ((spOf R0).toNat ≤ x.toNat ∧ x.toNat < (spOf R0).toNat + 0x568) :=
      fun x hx => hx.imp id fun ⟨h3, h4⟩ => ⟨by omega, by omega⟩
    subst hlv
    have htr := V.tr_keep hK.lyk.transcript hK.lyk.lk.fr.proof hA hfT hW hl0 (Nat.le_refl _)
    have hpr := V.pr_keep hfT hW hl0
    have hK2 := V.lyk_call hK.lyk hA hτg hτ hfS hA' hPR (new := []) (List.Perm.refl _) htr hpr (regs' := rk)
      hK.lyk.lk.fr.sp rfl rfl rfl rfl rfl
    have hK3 : LyK env l bs live0 R0 m0 τ0 lv' rk m1 bL wb w b ct Ly vs pt vp vc eqp xp c xs
        ([⟨vq.toNat, alignSize 64⟩, ⟨yp.toNat, alignSize (16 * layerStep Ly)⟩] ++ cho)
        (layerSpent Ly pt.length 9) ty := by simpa only [List.append_nil, Nat.add_zero] using hK2
    have kf : ∀ c, c < 0x5d0 → c + 8 ≤ 0x3c0 ∨ 0x3e8 ≤ c →
        m1.getMem (spOf R0 + BitVec.ofNat 64 c) = m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h' =>
      V.sc_kc hfS hc h'
    have hvb : (⟨vq.toNat, alignSize 64⟩ : Hole) ∈ lcOwn R0 m bL wb vp vc ++
        (vBuf GenF.Layouts.OptionE.byteSize eqp pt.length ++ eBuf xp pt.length ++
          ([⟨vq.toNat, alignSize 64⟩, ⟨yp.toNat, alignSize (16 * layerStep Ly)⟩] ++ cho)) :=
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..)))
    obtain ⟨v1, v2, -⟩ := allocAt_block hA (hK.lyk.lk.heap.perm.symm.subset (List.mem_append_left _ hvb))
    have q4 : alignSize 64 = 64 := by decide
    dsimp only at v1 v2
    have hvl := hC.vals.2.2.2.2.1
    have hvE : EsAt m1 vq vj := esAt_keep (by omega) hC.vals.2.2.2.2.2 fun y h3 h4 =>
      hfS y (V.sc_nb hA hK.lyk.lk.heap.perm f3c0 hvb (by dsimp only; omega) (by dsimp only; omega))
    have hlo : m1.getMem (spOf R0 + 968#64) = (Model.limbs a).1 := by
      have := hres.2.1
      change m1.getMem (spOf R0 + 960#64 + BitVec.ofNat 64 8) = _ at this
      rw [BitVec.add_assoc] at this; exact this
    have hhi : m1.getMem (spOf R0 + 976#64) = (Model.limbs a).2 := by
      have := hres.2.2
      change m1.getMem (spOf R0 + 960#64 + BitVec.ofNat 64 16) = _ at this
      rw [BitVec.add_assoc] at this; exact this
    refine hk _ _ ⟨⟨⟨bk_keep' hK hK3 (fun b hb => hb)
        (fun e he y h3 h4 => hfS y (V.sc_nb hA hK.lyk.lk.heap.perm f3c0
        (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ he))) h3 h4))
        (kf 0x40 (by decide) (by decide)) (kf 0xe0 (by decide) (by decide)) (kf 0x148 (by decide) (by decide))
        (kf 0x70 (by decide) (by decide)) (kf 0xc8 (by decide) (by decide)),
      ⟨(hC.rk.1.trans hR_1).trans (Tactic.rf_get_x2 ..).symm, hC.rk.2.1.trans (Tactic.rf_get_x25 ..).symm,
        hC.rk.2.2.1.trans (Tactic.rf_get_x27 ..).symm, hC.rk.2.2.2.1.trans (Tactic.rf_get_x26 ..).symm,
        hC.rk.2.2.2.2.1.trans (kf 0x18 (by decide) (by decide)).symm,
        hC.rk.2.2.2.2.2.trans (Tactic.rf_get_x24 ..).symm⟩,
      ⟨Tactic.rf_get_x9 .., hy8, ylen, esAt_of hy'.2.1⟩,
      ⟨(kf 0x1f8 (by decide) (by decide)).trans hC.sz.1, (kf 0x1f0 (by decide) (by decide)).trans hC.sz.2.1,
        (kf 0x1e8 (by decide) (by decide)).trans hC.sz.2.2⟩,
      ⟨hC.vals.1, k520, (kf 0x528 (by decide) (by decide)).trans hC.vals.2.2.1,
        (kf 0x530 (by decide) (by decide)).trans hC.vals.2.2.2.1, hvl, hvE⟩, hC.model⟩,
      ⟨Tactic.rf_get_x10 .., Tactic.rf_get_x13 ..⟩,
      ⟨Tactic.rf_get_x8 ..,
          (Tactic.rf_get_x18 ..).trans (by rw [kf 0x148 (by decide) (by decide), BitVec.ofNat_add, BitVec.add_assoc]),
        Tactic.rf_get_x21 ..⟩⟩,
      ⟨hjl, a, ha, (Tactic.rf_get_x19 ..).trans hlo, (Tactic.rf_get_x22 ..).trans hhi⟩⟩ ?_
    rw [hret1_17]; exact hcd

set_option maxRecDepth 4000 in
/-- **Labels 1913 to 1922, then 1938 to 1945**: child `j`'s evaluation stored at the values' `j`-th place, the
length and the cursors moved on; back to 1895 at `VL (j + 1)` or, after the third, the values reloaded (capacity
`4`, so the exit 2551 is not taken), to 1946. -/
theorem vl_s2 {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cl : E} {ch : List (List E)}
    {cho : List Hole} {ys : List E} {ty : Model.TState} {rk : Reg → Word} {yp vq : Word} {j : Nat} {vj : List E}
    (h : VS env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho ys ty rk
      yp vq j vj) (hj : j < 3)
    (hk : ∀ regs' m' a, VL env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp
        c xs cl
      ch cho ys ty rk yp vq (j + 1) (vj ++ [a]) → j + 1 < 3 → Run p i Q ret top rest m0 3790 regs' m')
    (hx : ∀ regs' m' a, VM env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp
        c xs cl
      ch cho ys ty rk yp vq (j + 1) (vj ++ [a]) → j + 1 = 3 → regs' .x10 = vq → regs' .x13 = 3#64 →
      regs' .x18 = 4#64 → regs' .x8 = m'.getMem (spOf R0 + 0x120#64) →
          regs' .x12 = m'.getMem (spOf R0 + 0xe0#64) →
      regs' .x21 = m'.getMem (spOf R0 + 0x18#64) → Run p i Q ret top rest m0 3892 regs' m') :
    Run p i Q ret top rest m0 3826 regs m := by
  intro hcd
  have hp := V.hp
  have hL := V.hL
  have hw : WindowsH env top m := V.win.after hcd
  have hlim := V.lim
  have h16 := V.al
  have hs := V.sp_toNat
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  have hst := env.stat_le_stack
  have hC := h.vl.core
  have hK := hC.bk
  have hj0 := hC.model.2.2.2.1
  obtain ⟨hjl, a, ha, r19, r22⟩ := h.ev
  obtain ⟨cs1, cs2, cs3, cs4, cs5⟩ := cnt_step ⟨hj0, hj⟩
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hK.lyk.lk.heap.budget
  have hvb : (⟨vq.toNat, alignSize 64⟩ : Hole) ∈ live :=
    hK.lyk.hex _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..)))
  obtain ⟨v1, v2, -⟩ := allocAt_block hA hvb
  have q4 : alignSize 64 = 64 := by decide
  dsimp only at v1 v2
  have hv8 := hC.vals.1
  have hvl := hC.vals.2.2.2.2.1
  have a16 : vq + BitVec.ofNat 64 (16 * (j - 1)) + 16#64 = vq + BitVec.ofNat 64 (16 * j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (j - 1) + 16 = 16 * j by omega]
  have a24 : vq + BitVec.ofNat 64 (16 * (j - 1)) + 24#64 = vq + BitVec.ofNat 64 (16 * j + 8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (j - 1) + 24 = 16 * j + 8 by omega]
  have t0 : (vq + BitVec.ofNat 64 (16 * j)).toNat = vq.toNat + 16 * j := toNat_add_ofNat (by omega)
  have t1 : (vq + BitVec.ofNat 64 (16 * j + 8)).toNat = vq.toNat + 16 * j + 8 := toNat_add_ofNat (by omega)
  have e530 : top + 18446744073709551456#64 = spOf R0 + 0x530#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e520 : top + 18446744073709551440#64 = spOf R0 + 0x520#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e528 : top + 18446744073709551448#64 = spOf R0 + 0x528#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e18 : top + 18446744073709550152#64 = spOf R0 + 0x18#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e120 : top + 18446744073709550416#64 = spOf R0 + 0x120#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have ee0 : top + 18446744073709550352#64 = spOf R0 + 0xe0#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have w0 : inWindow (vq + BitVec.ofNat 64 (16 * j)) 8 = true := hw.heap (by rw [t0]; omega) (by rw [t0]; omega)
  have w1 : inWindow (vq + BitVec.ofNat 64 (16 * j + 8)) 8 = true := hw.heap (by rw [t1]; omega) (by rw [t1]; omega)
  have hR : regs .x2 = top + 18446744073709550128#64 ∧ regs .x10 = vq ∧
      regs .x8 = BitVec.ofNat 64 (16 * (j - 1)) ∧ regs .x13 = BitVec.ofNat 64 j ∧
      regs .x21 = BitVec.ofNat 64 (24 * (3 - j)) ∧ regs .x19 = (Model.limbs a).1 ∧ regs .x22 = (Model.limbs a).2 :=
    ⟨(hC.rk.1.symm.trans hK.lyk.lk.fr.sp).trans V.sp_eq, h.vl.v.1, h.vl.cur.1, h.vl.v.2, h.vl.cur.2.2, r19, r22⟩
  generalize hP : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0 = P at V
  rv_introT hR
  rv_symTH hp stop [3790, 3892, 5102] with [hL]
  all_goals subst hP
  all_goals simp only [e530, e520, e528, e18, e120, ee0] at *
  all_goals simp only [a16, a24] at *
  all_goals
    have hf2 : FrameW (fun x => x = vq + BitVec.ofNat 64 (16 * j) ∨ x = vq + BitVec.ofNat 64 (16 * j + 8)) m MC2 :=
      ((FrameW.refl _ _).setMem (.inl rfl)).setMem (.inr rfl)
    obtain ⟨hK2, kex2, kf2⟩ := V.lyk_inb (ex := [⟨yp.toNat, alignSize (16 * layerStep Ly)⟩] ++ cho) hK.lyk hf2
      (fun x hx => by
        refine ⟨_, List.mem_singleton_self _, ?_, ?_⟩ <;> rcases hx with rfl | rfl <;> dsimp only <;> omega)
      (regs' := rk) rfl rfl rfl rfl rfl rfl
    have hK3 := V.lyk_store (c := 0x530) (BitVec.ofNat 64 j + 1#64) hK2 (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl rfl rfl rfl rfl rfl
    have kM : ∀ c, c < 0x5d0 → c ≠ 0x530 → (MC).getMem (spOf R0 + BitVec.ofNat 64 c) =
        m.getMem (spOf R0 + BitVec.ofNat 64 c) := fun c hc h' => (V.fw_ne (by decide) hc h' _).trans (kf2 c hc)
    have kH : ∀ y : Word, y.toNat < env.alloc.top → (MC).getMem y = (MC2).getMem y := fun y hy =>
      V.fw_heap (by decide) _ hy
    have kB : ∀ e ∈ [(⟨yp.toNat, alignSize (16 * layerStep Ly)⟩ : Hole)] ++ cho,
        ∀ y : Word, e.addr ≤ y.toNat →
        y.toNat < e.addr + e.size → (MC).getMem y = m.getMem y := fun e he y h3 h4 => by
      obtain ⟨c1, c2, -⟩ := allocAt_block hA (hK.lyk.hex e (List.mem_append_right _ (List.mem_cons_of_mem _ he)))
      rw [kH y (by omega)]
      exact kex2 e he y h3 h4
    obtain ⟨y9, hy8, ylen, ye⟩ := hC.y
    obtain ⟨-, hyc, -⟩ := allocAt_block hA (hK.lyk.hex ⟨yp.toNat, alignSize (16 * layerStep Ly)⟩
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))))
    have hal := le_alignSize (16 * layerStep Ly)
    dsimp only at hyc
    have hyE : EsAt MC yp ys := esAt_keep (by omega) ye fun x h3 h4 =>
      kB _ (List.mem_append_left _ (List.mem_singleton_self _)) x h3 (by dsimp only; omega)
    have hsn := esAt_snoc (by omega) hC.vals.2.2.2.2.2 a
    rw [hvl] at hsn
    have hvE : EsAt MC vq (vj ++ [a]) := esAt_keep (by simp; omega) hsn fun x h3 h4 => kH x (by simp at h4; omega)
    have hVM : ∀ R : Reg → Word, R .x2 = top + 18446744073709550128#64 → R .x9 = regs .x9 →
        R .x24 = regs .x24 → R .x25 = regs .x25 → R .x27 = regs .x27 → R .x26 = regs .x26 →
        VM env l t bs live0 R0 m0 τ0 live R MC bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho ys ty rk
        yp vq (j + 1) (vj ++ [a]) := fun R e2 e9 e24 e25 e27 e26 =>
      ⟨bk_keep' hK hK3 (fun b hb => hb) (fun e he => kB e (List.mem_append_right _ he))
        (kM 0x40 (by decide) (by decide)) (kM 0xe0 (by decide) (by decide)) (kM 0x148 (by decide) (by decide))
        (kM 0x70 (by decide) (by decide)) (kM 0xc8 (by decide) (by decide)),
      ⟨hC.rk.1.trans (hR_1.trans e2.symm), hC.rk.2.1.trans e25.symm,
        hC.rk.2.2.1.trans e27.symm, hC.rk.2.2.2.1.trans e26.symm,
        hC.rk.2.2.2.2.1.trans (kM 0x18 (by decide) (by decide)).symm,
        hC.rk.2.2.2.2.2.trans e24.symm⟩,
      ⟨e9.trans y9, hy8, ylen, hyE⟩,
      ⟨(kM 0x1f8 (by decide) (by decide)).trans hC.sz.1, (kM 0x1f0 (by decide) (by decide)).trans hC.sz.2.1,
        (kM 0x1e8 (by decide) (by decide)).trans hC.sz.2.2⟩,
      ⟨hv8, (kM 0x520 (by decide) (by decide)).trans hC.vals.2.1, (kM 0x528 (by decide) (by decide)).trans
        hC.vals.2.2.1, MachineState.getMem_setMem_eq.trans cs5, by simp [hvl], hvE⟩,
      hC.model.1, hC.model.2.1, mapM_snoc hjl hC.model.2.2.1 ha, by omega, by omega⟩
  · have hj1 : j + 1 < 3 := by
      rcases Nat.lt_or_ge (j + 1) 3 with h1 | h1
      · exact h1
      · exact absurd (cs1.trans (cs2.2 (by omega))) hc
    refine hk _ _ a ⟨(hVM _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
        (Tactic.rf_get_x27 ..) (Tactic.rf_get_x26 ..)), ⟨Tactic.rf_get_x10 .., (Tactic.rf_get_x13 ..).trans cs5⟩,
      ⟨(Tactic.rf_get_x8 ..).trans cs4, (Tactic.rf_get_x18 ..).trans ?_, (Tactic.rf_get_x21 ..).trans cs1⟩⟩ hj1 ?_
    · rw [h.vl.cur.2.1, kM 0x148 (by decide) (by decide), BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 * j + 16 + 24 = 24 * (j + 1) + 16 by omega]
    · simp only [MachineState.code_setMem]; exact hcd
  · rw [kf2 0x520 (by decide), hC.vals.2.1] at hc
    exact absurd hc (by decide)
  · have hj3 : j + 1 = 3 := cs2.1 (cs1.symm.trans hc_1)
    refine hx _ _ a (hVM _ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
        (Tactic.rf_get_x27 ..) (Tactic.rf_get_x26 ..)) hj3
      ((Tactic.rf_get_x10 ..).trans ((kf2 0x528 (by decide)).trans hC.vals.2.2.1))
      ((Tactic.rf_get_x13 ..).trans (cs5.trans (by rw [hj3])))
      ((Tactic.rf_get_x18 ..).trans ((kf2 0x520 (by decide)).trans hC.vals.2.1))
      ((Tactic.rf_get_x8 ..).trans (V.fw_ne (c := 0x530) (d := 0x120) (by decide) (by decide) (by decide) _).symm)
      ((Tactic.rf_get_x12 ..).trans (V.fw_ne (c := 0x530) (d := 0xe0) (by decide) (by decide) (by decide) _).symm)
      ((Tactic.rf_get_x21 ..).trans (V.fw_ne (c := 0x530) (d := 0x18) (by decide) (by decide) (by decide) _).symm) ?_
    simp only [MachineState.code_setMem]; exact hcd

omit V in
/-- **`Vals` at 1946** from `VM 3`, the values reloaded. -/
theorem vals_mk {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cl : E} {ch : List (List E)}
    {cho : List Hole} {ys : List E} {ty : Model.TState} {rk : Reg → Word} {yp vq : Word} {vs' : List E}
    (h : VM env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho ys ty rk
      yp vq 3 vs')
    (r10 : regs .x10 = vq) (r13 : regs .x13 = 3#64) (r18 : regs .x18 = 4#64)
    (r8 : regs .x8 = m.getMem (spOf R0 + 0x120#64)) (r12 : regs .x12 = m.getMem (spOf R0 + 0xe0#64))
    (r21 : regs .x21 = m.getMem (spOf R0 + 0x18#64)) :
    Vals env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty vs' := by
  have hK := h.bk
  have hL := hK.lyk
  obtain ⟨y9, hy8, ylen, ye⟩ := h.y
  have hpos := (step_lt Ly).2.1
  have ebY : eBuf (regs .x9) (layerStep Ly) = [⟨yp.toNat, alignSize (16 * layerStep Ly)⟩] := by
    rw [y9]; simp [vBuf, show layerStep Ly ≠ 0 by omega]
  have ebV : eBuf (regs .x10) (regs .x18).toNat = [⟨vq.toNat, alignSize 64⟩] := by
    rw [r10, r18]; simp [vBuf]
  have hp : live.Perm (lOwn bL wb m (spOf R0) (m.getMem (spOf R0 + 0x40#64)) pt.length ++
      eBuf (m.getMem (spOf R0 + 0xe0#64)) pt.length ++ chOwn m (spOf R0) ++ eBuf (regs .x9) (layerStep Ly) ++
      eBuf (regs .x10) (regs .x18).toNat ++ live0) := by
    refine hL.lk.heap.perm.trans (List.perm_iff_count.2 fun a => ?_)
    simp only [lcOwn, lOwn]
    rw [ebY, ebV, hK.e40, hK.ee0, hK.cho, hL.ev0, hL.ev8]
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  obtain ⟨τ, hH, hτ⟩ := hL.lk.heap.budget
  have h912 : layerSpent Ly pt.length 9 ≤ layerSpent Ly pt.length 12 := by
    rw [spent_succ _ _ 11 (by decide), spent_succ _ _ 10 (by decide), spent_succ _ _ 9 (by decide)]; omega
  have hex := hL.hex
  refine ⟨⟨h.rk.1.symm.trans hL.lk.fr.sp, hL.lk.fr.frame, hL.lk.fr.saved, hL.lk.fr.proof⟩, ?_,
    ⟨hL.ea8, by rw [hK.ee0]; exact hL.xs.2.1, by rw [hK.ee0]; exact hL.xs.2.2⟩, hK.children,
    ⟨h.sz.1, .inr ⟨fun e he => hex e (by rw [ebY] at he; simp only [List.mem_singleton] at he; simp [he]),
      Nat.le_refl _, by rw [y9]; exact hy8⟩, by rw [y9]; exact ye⟩,
    ⟨r13, .inr ⟨fun e he => hex e (by rw [ebV] at he; simp only [List.mem_singleton] at he; simp [he]),
      by rw [r18]; decide, by rw [r10]; exact h.vals.1⟩, by rw [r10]; exact h.vals.2.2.2.2.2⟩,
    ⟨r8, r12, h.sz.2.2, h.sz.2.1⟩, ⟨hp, hL.lk.heap.allocator, ⟨τ, hH, by omega⟩⟩, hL.transcript,
    h.model.1, h.model.2.1, ?_⟩
  · rw [hK.e40, ← h.rk.2.1, ← h.rk.2.2.1, ← h.rk.2.2.2.1, r21, ← h.rk.2.2.2.2.1, ← h.rk.2.2.2.2.2]
    exact lslots_of hL
  · have := h.model.2.2.1
    rwa [List.take_of_length_le (by rw [hK.children.2.2.2.1])] at this

/-- **The values' loop** (labels 1895 to 1945), by induction on the children left. -/
theorem vl_loop {nM : Nat} (hMl : MultilinearEvalEC env p L.multilinearEvalE.idx nM) (hnM : 0x5d0 + nM ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {vp : Word} {vc : Nat} {eqp xp : Word} {c : E} {xs : List E} {cl : E} {ch : List (List E)}
    {cho : List Hole} {ys : List E} {ty : Model.TState} {rk : Reg → Word} {yp vq : Word}
    (hx : ∀ regs' m' vs', Vals env l t bs live0 R0 m0 τ0 live regs' m' bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys
        ty
      vs' → Run p i Q ret top rest m0 3892 regs' m') :
    ∀ n j vj (regs1 : Reg → Word) (m1 : MachineState), 3 - j = n → j < 3 →
      VL env l t bs live0 R0 m0 τ0 live regs1 m1 bL wb w b sh ct tc Ly vs pt ti vp vc eqp xp c xs cl ch cho ys ty rk
        yp vq j vj → Run p i Q ret top rest m0 3790 regs1 m1 := by
  intro n
  induction n with
  | zero => intro j vj regs1 m1 hn hj; omega
  | succ n ih =>
    intro j vj regs1 m1 hn hj h
    exact V.vl_s1 hMl hnM h hj fun r m' hS => V.vl_s2 hS hj
      (fun r2 m2 a hL hj' => ih (j + 1) _ r2 m2 (by omega) hj' hL)
      fun r2 m2 a hM hj3 e10 e13 e18 e8 e12 e21 => hx r2 m2 _ (vals_mk (hj3 ▸ hM) e10 e13 e18 e8 e12 e21)

/-- **Part B21** (labels 1843 to 1945): from `Ys`, the three children's `multilinear_eval` against `y` (each `Ok`, so
the exits 2540 and 2551 are not taken) into the values' buffer (allocated at 1879, capacity `4`, so the growth at
1928 is never taken), to `Vals` at 1946. -/
theorem b21 {nM nA : Nat} (hMl : MultilinearEvalEC env p L.multilinearEvalE.idx nM) (hnM : 0x5d0 + nM ≤ need)
    (hRA : Rv64mc.ProofF.Alloc.Hyps.RustAllocSpecT env p L.rustAlloc.idx nA) (hnA : 0x5d0 + nA ≤ need)
    {bL wb : List Hole} {w : List E} {b sh ct : E} {tc : Model.TState} {Ly : Nat} {vs pt : List E}
    {ti : Model.TState} {c : E} {xs : List E} {cl : E} {ch : List (List E)} {ys : List E} {ty : Model.TState}
    (h : Ys env l t bs live0 R0 m0 τ0 live regs m bL wb w b sh ct tc Ly vs pt ti c xs cl ch ys ty)
    (hk : ∀ live' regs' m' vs', Vals env l t bs live0 R0 m0 τ0 live' regs' m' bL wb w b sh ct tc Ly vs pt ti c xs
        cl ch
      ys ty vs' → Run p i Q ret top rest m0 3892 regs' m') :
    Run p i Q ret top rest m0 3686 regs m :=
  V.vl_a hMl hnM h fun _ _ _ hA => V.vl_b hRA hnA hA fun live' r m' _ hL =>
    V.vl_loop hMl hnM (hk live') _ 1 _ r m' rfl (by decide) hL

end Vx

end Rv64mc.ProofF.Bus.VerifyBusBalance

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.b21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.VerifyBusBalance.Vx.b21
