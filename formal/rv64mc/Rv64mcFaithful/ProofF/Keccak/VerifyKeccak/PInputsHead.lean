/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PInputsHead

  **Part I of `verify_keccak`, its head** (labels 823 to 844): the pack's `sumcheck(claim.value, 3, &[None; 4])`
  (label 832, its `Err` to 1034) and `segments()` (844), with the Model's side of the whole part and the write sets
  the part's calls share.

  ## Main definitions

  * `Ka`, `P833`, `P845`: the cuts after the `sumcheck` and after `segments()`
  * `IW`: a run of stores and stack-only calls' write set

  ## Main results

  * `kInputs_run`, `mnone_sc`, `mnone_is`, `mnone_ns`, `inputs_ok`: the Model's side
  * `b823`, `b833n`, `b833`: labels 823 to 844, cut to cut
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.POut
import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.PCheck

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap Rv64mc.ProofF.Auto
open Rv64mc.GenF.Verifier.Keccak.VerifyKeccak (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n : Needs} {need : Nat}

/-! ## The Model's side -/

/-- **`kInputs` unfolded**: the pack's `sumcheck`, the inputs' `open`, the slices, the rest. -/
theorem kInputs_run {shape : Model.KeccakShape} {claim : KeccakClaim} {outs : Option (List E × E)} :
    kInputs shape claim outs = (Model.TM.sumcheck claim.value 3 (List.replicate 4 none) >>= fun x =>
      Model.openRust shape claim 0 shape.segments x.2 >>= fun is =>
        Model.TM.nextScalars 64 >>= fun sl => kFinish shape claim outs x.1 is sl) := rfl

/-- **The pack's `sumcheck` failed**: the whole run fails, without a panic. -/
theorem mnone_sc {X : Ctx} {V : Vals} {t7 : Model.TState} (hd : X.regs .x13 = 12#64)
    (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (h : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = none) : MNone X :=
  ⟨hK.1.trans (by rw [kInputs_run]; exact bind_none h), not_vkFail' hd⟩

/-- **The inputs' `open` failed**: the whole run fails, without a panic. -/
theorem mnone_is {X : Ctx} {V : Vals} {t7 t8 : Model.TState} {low : List E} {v : E} (hd : X.regs .x13 = 12#64)
    (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (hs : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8))
    (h : (Model.openRust X.shape V.cl 0 X.shape.segments v).run t8 = none) : MNone X :=
  ⟨hK.1.trans (by rw [kInputs_run]; exact bind_some hs (bind_none h)), not_vkFail' hd⟩

/-- **`next_scalars(64)` ran out**: the whole run fails, without a panic. -/
theorem mnone_ns {X : Ctx} {V : Vals} {t7 t8 t9 : Model.TState} {low : List E} {v : E}
    {is : List E × List E × E} (hd : X.regs .x13 = 12#64)
    (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (hs : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8))
    (ho : (Model.openRust X.shape V.cl 0 X.shape.segments v).run t8 = some (is, t9))
    (h : (Model.TM.nextScalars 64).run t9 = none) : MNone X :=
  ⟨hK.1.trans (by rw [kInputs_run]; exact bind_some hs (bind_some ho (bind_none h))), not_vkFail' hd⟩

/-- **The slices read**: `RunN` with `low`, the value, the inputs' `open` and the slices, and the rest from there. -/
theorem inputs_ok {X : Ctx} {V : Vals} {t7 t8 t9 t10 : Model.TState} {low : List E} {v : E}
    {is : List E × List E × E} {sl : List E} (hd : X.regs .x13 = 12#64) (hRO : RunO X V t7)
    (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (hs : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8))
    (ho : (Model.openRust X.shape V.cl 0 X.shape.segments v).run t8 = some (is, t9))
    (hn : (Model.TM.nextScalars 64).run t9 = some (sl, t10)) :
    RunN X { V with low := low, v := v, is := is, sl := sl } t10 ∧
      ContF X { V with low := low, v := v, is := is, sl := sl } t10 :=
  ⟨⟨t9, ⟨t8, ⟨t7, hRO, hs⟩, ho⟩, hn⟩,
    hK.1.trans (by rw [kInputs_run, run_bind_eq hs, run_bind_eq ho, run_bind_eq hn]; rfl),
    ⟨fun h => absurd h (not_vkFail' hd), fun h => h.elim⟩⟩

/-- **A callee's panic in part I** is `verify_keccak`'s. -/
theorem fail_sc {X : Ctx} {V : Vals} {t7 : Model.TState}
    (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (h : sumcheckFail 3 (List.replicate 4 none) ([], V.cl.value) t7) : vkFail X.shape X.inst X.output X.t :=
  hK.2.2 (.inl h)

theorem fail_is {X : Ctx} {V : Vals} {t7 t8 : Model.TState} {low : List E} {v : E}
    (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (hs : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8))
    (h : vkOpenFail X.shape v t8) : vkFail X.shape X.inst X.output X.t :=
  hK.2.2 (.inr ⟨low, v, t8, hs, .inl h⟩)

theorem fail_ns {X : Ctx} {V : Vals} {t7 t8 t9 : Model.TState} {low : List E} {v : E}
    {is : List E × List E × E}
    (hK : Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7)
    (hs : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8))
    (ho : (Model.openRust X.shape V.cl 0 X.shape.segments v).run t8 = some (is, t9))
    (h : nextScalarsFail 64 t9) : vkFail X.shape X.inst X.output X.t :=
  hK.2.2 (.inr ⟨low, v, t8, hs, .inr ⟨is, t9, ho, h⟩⟩)

/-! ## The charges -/

theorem vkS22_eq (ls : Nat) : vkS 22 ls = vkS 21 ls + scP 3 4 := by
  rw [vkS_succ]; simp [charges]

theorem vkS23_eq (ls : Nat) : vkS 23 ls = vkS 22 ls + vkOpenP := by
  rw [vkS_succ]; simp [charges]

theorem vkS24_eq (ls : Nat) : vkS 24 ls = vkS 23 ls + nsP 64 := by
  rw [vkS_succ]; simp [charges]

theorem vkS25_eq (ls : Nat) : vkS 25 ls = vkS 24 ls + mleP 16 4 := by
  rw [vkS_succ]; simp [charges]

/-- `sumcheck`'s drift of four rounds is within its charge. -/
theorem scD4_le : allocP (GenF.Layouts.E.byteSize * 4) ≤ scP 3 4 := by
  simp only [scP, sumcheckP]; simp only [Nat.reduceEqDiff, ↓reduceIte]; omega

/-- **No room for the `k`-th charge** at the bound before it: none at `vkPR`. -/
theorem noRoom_k {X : Ctx} (G : Geo X) (hq : ReqOk X) {k P : Nat} (hk : vkS (k + 1) X.ls = vkS k X.ls + P)
    (h : ¬ Room X.env.alloc (X.τ + vkS k X.ls) P) : ¬ Room X.env.alloc X.τ (vkPR X.regs X.m) := by
  intro hr
  apply h
  have hl := vkS_le (k + 1) X.ls
  unfold Room at hr ⊢
  rw [vkPR_eq G hq] at hr
  omega

/-! ## A transcript callee's write set at the slot `sp + 0x5c0` -/

/-- **A transcript callee's write set** (its slot of `k ≤ 0x428` bytes at `sp + 0x5c0`, the transcript) is `OW`. -/
theorem ow_tr {X : Ctx} (G : Geo X) {lv : List Hole} {k : Nat} (hk : k ≤ 0x428) {regs : Reg → Word}
    {m : MachineState} {a : Word} (h2 : regs .x2 = X.sp) (h10 : regs .x10 = X.at_ 0x5c0) (h11 : regs .x11 = X.tr)
    (h : HeapW X.env lv [] (fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + k) ∨
      ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)) regs m a) :
    OW X lv a := by
  have t := G.at (o := 0x5c0) (by norm_num)
  rcases h with h | (⟨h1, h3⟩ | h) | h | h
  · exact .inl (.inl (by rw [h2] at h; exact h))
  · rw [h10, t] at h1 h3; exact .inr (.inl ⟨h1, by omega⟩)
  · rw [h11] at h; exact .inr (.inr h)
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-! ## What part I keeps -/

/-- **`Tl` kept** where its slots below `0x180` and its blocks' words are. -/
theorem Tl.keepO {X : Ctx} (G : Geo X) {V : Vals} {bS bL bF bC : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} (h : Tl X V bS bL bF bC r M) (hFr : Fr X r' M')
    (sk' : ∀ o, 0x48 ≤ o → o + 8 ≤ 0x180 → o ≠ 0x50 → o ≠ 0x80 → o ≠ 0x88 → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (nB : ∀ c ∈ bC ++ bF ++ bL ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop → M'.getMem x = M.getMem x)
    (h9 : r' .x9 = r .x9) (h20 : r' .x20 = r .x20) (h23 : r' .x23 = r .x23) (h27 : r' .x27 = r .x27) :
    Tl X V bS bL bF bC r' M' := by
  have sk : ∀ o, 0x48 ≤ o → o + 8 ≤ 0x180 → o ≠ 0x50 → o ≠ 0x80 → o ≠ 0x88 →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := sk'
  obtain ⟨-, ⟨s60, s48⟩, ⟨hBS, s58, s78⟩, hEVL, hcF, s70, s100, hcC, hSz, e20, e9, e23, e27⟩ := h
  have hsp := G.sp
  have hEVL' : EVecAtH M' (X.at_ 0xb8) (V.lanes.map Model.limbs) bL := by
    refine EVecAtH.move hEVL (fun o ho => ?_) fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at ho
    rcases ho with rfl | rfl | rfl <;> rw [Drops.at_add] <;> exact sk _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hcF' := claim_move (a' := X.at_ 0xd0) hcF (by have := G.at (o := 0xd0) (by omega); have := G.hi; omega)
    (by have := G.at (o := 0xd0) (by omega); have := G.hi; omega)
    (fun j hj => by rw [Drops.at_add, sk _ (by omega) (by omega) (by omega) (by omega) (by omega)])
    fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
  have hcC' := claim_move (a' := X.at_ 0x128) hcC (by have := G.at (o := 0x128) (by omega); have := G.hi; omega)
    (by have := G.at (o := 0x128) (by omega); have := G.hi; omega)
    (fun j hj => by rw [Drops.at_add, sk _ (by omega) (by omega) (by omega) (by omega) (by omega)])
    fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
  have s : ∀ o, 0x48 ≤ o → o + 8 ≤ 0x180 → o ≠ 0x50 → o ≠ 0x80 → o ≠ 0x88 →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := sk
  exact ⟨hFr, ⟨(s 0x60 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans s60,
      (s 0x48 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans s48⟩,
    ⟨by rw [s 0x68 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hBS,
      (s 0x58 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans s58,
      (s 0x78 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans s78⟩,
    hEVL', hcF', by rw [s 0x70 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      s 0x108 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact s70,
    (s 0x100 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).trans s100, hcC', hSz,
    by rw [h20, e20, s 0x128 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)],
    by rw [h9, e9, s 0x130 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)], h23.trans e23,
    by rw [h27, e27, s 0xc0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]⟩

/-- `Tl`'s blocks are in use. -/
theorem tl_mem {bO bC bF bL bS lv : List Hole} :
    ∀ c ∈ bC ++ bF ++ bL ++ bS, c ∈ bO ++ bC ++ bF ++ bL ++ bS ++ lv := by
  intro c hc
  simp only [List.mem_append] at hc ⊢
  rcases hc with ((h | h) | h) | h <;> simp only [h, true_or, or_true]

/-! ## The four `None`s -/

/-- **A word of the static data lies in the static range** (`VerifyLayer.data_in_static`, not imported here). -/
theorem data_in_static' {env : EnvH} {M : MachineState} (hS : env.Static M) {q : Word × Word} (hq : q ∈ env.data) :
    env.staticLo.toNat ≤ q.1.toNat ∧ q.1.toNat < env.staticHi.toNat := by
  by_contra h
  have hS' : env.Static (M.setMem q.1 (q.2 + 1#64)) := env.static_frame M _ (fun a h1 h2 =>
    MachineState.getMem_setMem_ne fun e => h (e ▸ ⟨h1, h2⟩)) hS
  have := env.static_data _ hS' q hq
  rw [MachineState.getMem_setMem_eq] at this
  have e := congrArg BitVec.toNat this
  rw [BitVec.toNat_add] at e
  have := q.2.isLt
  simp only [show (1#64 : Word).toNat = 1 from rfl] at e
  omega

/-- **The pack's four `None`s** at the link's address in the static data: readable below the stack limit, off the
heap, apart from the transcript, aligned, each tag `None`'s. -/
theorem nones4 {X : Ctx} (G : Geo X) (F : Fx env p i L n X.top X.m) (he : X.env = env) {M : MachineState}
    (hS : X.env.Static M) (live : List Hole) :
    InputOk X.env live X.sp X.tr L.d_c96_2ea9ab91.addr
        (GenF.Layouts.OptionE.byteSize * (List.replicate 4 (none : Option E)).length) ∧
      ((List.replicate 4 (none : Option E)) = [] ∨ L.d_c96_2ea9ab91.addr.toNat % 8 = 0) ∧
      ∀ k (h : k < (List.replicate 4 (none : Option E)).length),
        OptEAtH M (L.d_c96_2ea9ab91.addr + BitVec.ofNat 64 (GenF.Layouts.OptionE.byteSize * k))
          ((List.replicate 4 (none : Option E))[k].map Model.limbs) := by
  subst he
  have hd := F.hdat
  have hNB := F.hNB
  have hw : Rv64mc.GenF.Verifier.Keccak.VerifyKeccak.d_c96_2ea9ab91_words = List.replicate 12 0#64 := by decide
  have q0 := F.win.data_ok _ (hd 0 (by rw [hw]; decide))
  simp only [Nat.mul_zero, BitVec.add_zero] at q0
  have i0 := data_in_static' hS (hd 0 (by rw [hw]; decide))
  simp only [Nat.mul_zero, BitVec.add_zero] at i0
  have i11 := data_in_static' hS (hd 11 (by rw [hw]; decide))
  rw [toNat_add_ofNat (by have := inWindow_iff.1 q0.1; omega)] at i11
  have q11 := F.win.data_ok _ (hd 11 (by rw [hw]; decide))
  rw [inWindow_iff, toNat_add_ofNat (by have := inWindow_iff.1 q0.1; omega)] at q11
  have hlo := G.lo
  have hlay := X.env.layout
  have hok := X.env.alloc_ok
  have htt := tr_ge G
  have hsl := F.win.stackLimit_ge
  have hae := F.hae
  have w0 := inWindow_iff.1 q0.1
  simp only [List.length_replicate, GenF.Layouts.OptionE.byteSize, Nat.reduceMul]
  refine ⟨⟨.inr ⟨?_, .inl (by omega)⟩, .inr (.inl ⟨.inr (by omega), ?_⟩), .inr (.inl (by
    simp only [Ctx.tr] at htt ⊢; omega))⟩, .inr q0.2, fun k hk => ?_⟩
  · rw [show L.d_c96_2ea9ab91.addr.toNat / 8 * 8 = L.d_c96_2ea9ab91.addr.toNat by omega,
      show (L.d_c96_2ea9ab91.addr.toNat + 96 + 7) / 8 * 8 - L.d_c96_2ea9ab91.addr.toNat = 96 by omega,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, inWindow_iff]
    omega
  · have h5 := hok.2.2.2.2
    rw [hae] at h5 ⊢
    simp only [AllocEnv.image] at h5 ⊢
    omega
  · simp only [List.getElem_replicate, Option.map_none, OptEAtH, GenF.Layouts.OptionE.tagOffset,
      GenF.Layouts.OptionE.None.tag, BitVec.add_zero]
    have e := X.env.static_data M hS _ (hd (3 * k) (by rw [hw, List.length_replicate]; omega))
    simp only [hw, List.getElem_replicate] at e
    rw [show 24 * k = 8 * (3 * k) by ring]
    exact e

/-! ## Labels 823 to 832: the pack's `sumcheck` -/

/-- **What labels 823 to 838 keep of label 823's facts**: `Tl`, the Model's prefix and rest, the shape, `log_steps`
at `0x88`, the outputs' point at `0x1c0` with its capacity in `x19` and its pointer and length at `0x30`, `0x28`, the
word at `0x40`, `0x38`; `x25` `mu`'s length, `x22`, `x24`. -/
def Ka (X : Ctx) (V : Vals) (t7 : Model.TState) (bS bL bF bC bO : List Hole) (r : Reg → Word) (M : MachineState) :
    Prop :=
  Tl X V bS bL bF bC r M ∧ RunO X V t7 ∧ Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7 ∧
    Sh X M ∧ M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls ∧
    EVecAtH M (X.at_ 0x1c0) ((X.inst ++ V.os.1).map Model.limbs) bO ∧ r .x19 = M.getMem (X.at_ 0x1c0) ∧
    M.getMem (X.at_ 0x30) = M.getMem (X.at_ 0x1c8) ∧ M.getMem (X.at_ 0x28) = M.getMem (X.at_ 0x1d0) ∧
    M.getMem (X.at_ 0x40) = (Model.limbs V.w).1 ∧ M.getMem (X.at_ 0x38) = (Model.limbs V.w).2 ∧
    r .x25 = M.getMem (X.at_ 0x138) ∧ r .x22 = X.tr ∧ r .x24 = 12#64

/-- **Label 833, the pack's `sumcheck` returned**: `Ka`; where the Model has a value, `low`'s `Vec` at `0x5c0`
(`bLow`, new) and the value at `0x5d8`, the transcript at its state; where it has none, the niche at `0x5c0`. -/
def P833 (X : Ctx) (V : Vals) (t7 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO, Ka X V t7 bS bL bF bC bO r M ∧
    match (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 with
    | some ((low, v), t8) => ∃ bLow, Heap X (bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkS 22 X.ls) M ∧ Tr X t8 M ∧
        EVecAtH M (X.at_ 0x5c0) (low.map Model.limbs) bLow ∧ EAtH M (X.at_ 0x5d8) (Model.limbs v)
    | none => Heap X (bO ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧ M.getMem (X.at_ 0x5c0) = 18446744073709551615#64

/-- **What a transcript callee at the slot keeps**: `Fr`, the slots below `0x5c0`, the blocks' words. -/
theorem ow_keep {X : Ctx} (G : Geo X) {bs : List Hole} {δ : Nat} {r r' : Reg → Word} {M m1 : MachineState}
    (hFr : Fr X r M) (hH : Heap X bs δ M) (hk : FrameW (OW X (bs ++ X.live)) M m1) (hc : m1.code = M.code)
    (h2 : r' .x2 = X.sp) :
    Fr X r' m1 ∧ (∀ o, o + 8 ≤ 0x5c0 → m1.getMem (X.at_ o) = M.getMem (X.at_ o)) ∧
      ∀ c ∈ bs ++ X.live, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop → m1.getMem x = M.getMem x := by
  obtain ⟨⟨g, hat, -⟩, -, -, -⟩ := hH
  refine ⟨ow_fr G (fun b hb => List.mem_append_right _ hb) hFr hk hc h2,
    fun o h => hk _ (ow_slot G (by omega) (.inl h)), fun c hc x h1 h2 => hk x (ow_blk G hc
      ⟨(block_heap hat hc).1, (block_heap hat hc).2.1⟩ x h1 (by simpa only [Hole.stop] using h2))⟩

/-- **`Ka` kept** where the slots below `0x5c0`, the blocks' words and the registers are. -/
theorem Ka.keep {X : Ctx} (G : Geo X) {V : Vals} {t7 : Model.TState} {bS bL bF bC bO : List Hole}
    {r r' : Reg → Word} {M M' : MachineState} (h : Ka X V t7 bS bL bF bC bO r M) (hFr : Fr X r' M')
    (sk : ∀ o, o + 8 ≤ 0x5c0 → M'.getMem (X.at_ o) = M.getMem (X.at_ o))
    (nB : ∀ c ∈ bO ++ bC ++ bF ++ bL ++ bS, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop →
      M'.getMem x = M.getMem x)
    (h9 : r' .x9 = r .x9) (h19 : r' .x19 = r .x19) (h20 : r' .x20 = r .x20) (h22 : r' .x22 = r .x22)
    (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25) (h27 : r' .x27 = r .x27) :
    Ka X V t7 bS bL bF bC bO r' M' := by
  obtain ⟨hTl, hRO, hK, ⟨sh0, sh1⟩, s88, hEO, e19, s30, s28, s40, s38, e25, e22, e24⟩ := h
  have hEO' : EVecAtH M' (X.at_ 0x1c0) ((X.inst ++ V.os.1).map Model.limbs) bO := by
    refine EVecAtH.move hEO (fun o ho => ?_) fun c hc y h1 h2 => nB c (by simp [hc]) y h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr,
      GenF.Layouts.Vec.len] at ho
    rcases ho with rfl | rfl | rfl <;> rw [Drops.at_add] <;> exact sk _ (by norm_num)
  refine ⟨hTl.keepO G hFr (fun o _ ho _ _ _ => sk o (by omega))
    (fun c hc => nB c (by simp only [List.mem_append] at hc ⊢; tauto)) h9 h20 h23 h27, hRO,
    hK, ⟨(sk _ (by norm_num)).trans sh0, (sk _ (by norm_num)).trans sh1⟩, (sk _ (by norm_num)).trans s88, hEO',
    by rw [h19, e19, sk _ (by norm_num)], by rw [sk _ (by norm_num), sk 0x1c8 (by norm_num)]; exact s30,
    by rw [sk _ (by norm_num), sk 0x1d0 (by norm_num)]; exact s28, (sk _ (by norm_num)).trans s40,
    (sk _ (by norm_num)).trans s38, by rw [h25, e25, sk _ (by norm_num)], h22.trans e22, h24.trans e24⟩

/-- **Label 833 from `sumcheck`'s return.** -/
theorem post823 {X : Ctx} (G : Geo X) {V : Vals} {t7 : Model.TState} {r r' : Reg → Word} {M m1 : MachineState}
    {bS bL bF bC bO : List Hole} {h' : LHeap} {live' : List Hole} (hKa : Ka X V t7 bS bL bF bC bO r M)
    (hH : Heap X (bO ++ bC ++ bF ++ bL ++ bS) (vkS823 X.ls) M) (hTr : Tr X t7 M)
    (hk : FrameW (OW X (bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) M m1) (hc : m1.code = M.code)
    (hA' : AllocAt X.env.alloc m1 h' live')
    (hr : PostRel (bO ++ bC ++ bF ++ bL ++ bS ++ X.live) [] (X.τ + vkS823 X.ls)
      (allocP (GenF.Layouts.E.byteSize * 4)) live')
    (hm : match (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 with
      | some ((point, c), t') => ∃ bufs, live'.Perm (bufs ++ (bO ++ bC ++ bF ++ bL ++ bS ++ X.live)) ∧
          (∀ b ∈ bufs, b ∉ bO ++ bC ++ bF ++ bL ++ bS ++ X.live) ∧
          EVecAtH m1 (X.at_ 0x5c0 + BitVec.ofNat 64 GenF.Layouts.VecEE.f0) (point.map Model.limbs) bufs ∧
          EAtH m1 (X.at_ 0x5c0 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1) (Model.limbs c) ∧
          TranscriptAtH X.env m1 X.tr t' X.bs ∧ proofAddr m1 X.tr = proofAddr M X.tr
      | none => live'.Perm (bO ++ bC ++ bF ++ bL ++ bS ++ X.live) ∧
          m1.getMem (X.at_ 0x5c0 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.tagOffset) =
            BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.tag ∧
          ErrWordOk m1 (X.at_ 0x5c0 + BitVec.ofNat 64 GenF.Layouts.ResultVecEE.Err.f0) ∧
          ¬ sumcheckFail 3 (List.replicate 4 none) ([], V.cl.value) t7)
    (e2 : r' .x2 = X.sp) (e9 : r' .x9 = r .x9) (e19 : r' .x19 = r .x19) (e20 : r' .x20 = r .x20)
    (e22 : r' .x22 = r .x22) (e23 : r' .x23 = r .x23) (e24 : r' .x24 = r .x24) (e25 : r' .x25 = r .x25)
    (e27 : r' .x27 = r .x27) : P833 X V t7 r' m1 := by
  have e : bO ++ bC ++ bF ++ bL ++ bS ++ X.live = (bO ++ bC ++ bF ++ bL ++ bS) ++ X.live := by
    simp only [List.append_assoc]
  rw [e] at hk hr
  obtain ⟨hFr', sk, nB⟩ := ow_keep G hKa.1.1 hH hk hc e2
  refine ⟨bS, bL, bF, bC, bO, hKa.keep G hFr' sk (fun c hc => nB c (List.mem_append_left _ hc)) e9 e19 e20 e22
    e23 e24 e25 e27, ?_⟩
  have f0 : vkS823 X.ls = vkS 21 X.ls := rfl
  have f1 := vkS22_eq X.ls
  have f2 := scD4_le
  have f3 := vkS_le 22 X.ls
  rcases hrun : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 with _ | ⟨⟨⟨low, v⟩, t8⟩⟩ <;>
    rw [hrun] at hm
  · obtain ⟨hp, h0, -⟩ := hm
    rw [e] at hp
    have hp' : live'.Perm ([] ++ ((bO ++ bC ++ bF ++ bL ++ bS) ++ X.live)) := by simpa using hp
    have := heap_open G hH hA' hr hp' (by simp) hk
    exact ⟨by simpa using this.mono (by omega), by simpa using h0⟩
  · obtain ⟨bufs, hp, hfr, hev, hea, hT', hq'⟩ := hm
    rw [e] at hp hfr
    refine ⟨bufs, ?_, ⟨hT', hq'.trans hTr.2⟩, by simpa using hev, ?_⟩
    · have := heap_open G hH hA' hr hp hfr hk
      simpa only [List.append_assoc] using this.mono (by omega)
    · rw [show X.at_ 0x5d8 = X.at_ 0x5c0 + BitVec.ofNat 64 GenF.Layouts.VecEE.f1 from (Drops.at_add 0x5c0 24).symm]
      exact hea

set_option rv_sym.heap true in
/-- **Labels 823 to 832**: the claim's value, the pack's `sumcheck`; to its return (`P833`). -/
theorem b823 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t7 : Model.TState}
    {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hst : Stops X p Q)
    (hC : C823 X V t7 r M) (k : ∀ r' M', P833 X V t7 r' M' → AtO p i Q ret X.top rest 1666 r' M') :
    AtO p i Q ret X.top rest 1646 r M := by
  have G := Geo.of he F hE
  subst he
  obtain ⟨bS, bL, bF, bC, bO, hTl, hH, hRO, hTr, hK, hSh, h88, hEO, h19, h30, h28, h40, h38, h25, h22, h24⟩ := hC
  have hKa : Ka X V t7 bS bL bF bC bO r M :=
    ⟨hTl, hRO, hK, hSh, h88, hEO, h19, h30, h28, h40, h38, h25, h22, h24⟩
  have hFr := hTl.1
  have hN4 := fun (_ : True) => nones4 G F rfl (M := M) hFr.2.2.2.2.1 (bO ++ bC ++ bF ++ bL ++ bS ++ X.live)
  obtain ⟨⟨g, hat, hhi⟩, -, hown, -⟩ := id hH
  have hp := F.hp
  have hL := F.hL
  have hS := F.hS
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hwin : WindowsH X.env X.top X.m := F.win
  have hWM : WindowsH X.env X.top M := hwin.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have htr := tr_ge G
  have hroom : X.env.stackLimit.toNat + 0xa50 + n.sumcheck ≤ X.top.toNat := F.room _ (by simp [Needs.all])
  have h2 : r .x2 = X.sp := hFr.2.1
  have hl := X.env.layout
  have hal := F.al
  obtain ⟨t5, t6, hRL, -⟩ := id hRO
  have hq := RunL.req G hRL
  have hd12 := Ctx.depth12 hFr.1
  have hts : True → TranscSlotPre X.env (bO ++ bC ++ bF ++ bL ++ bS ++ X.live) X.bs X.sp X.tr (X.sp + 1472#64) 40
      t7 M := fun _ => tslotK G hTr
    (live := bO ++ bC ++ bF ++ bL ++ bS ++ X.live) (fun b hb => List.mem_append_right _ hb) (off := 0x5c0) (n := 40)
    (by norm_num) (by norm_num) (by norm_num)
  have hv : True → M.getMem (X.sp + 368#64) = (Model.limbs V.cl.value).1 ∧
      M.getMem (X.sp + 376#64) = (Model.limbs V.cl.value).2 := fun _ => by
    obtain ⟨-, -, -, -, -, -, -, ⟨bm, bp, bw, ⟨hv0, hv1⟩, -⟩, -⟩ := hTl
    simp only [GenF.Layouts.KeccakClaim.value, GenF.Layouts.E.c0, GenF.Layouts.E.c1, Drops.at_add,
      BitVec.add_zero] at hv0 hv1
    exact ⟨hv0, hv1⟩
  have hR := And.intro h2 (And.intro h22 (And.intro h24 h25))
  replace G : True → Geo X := fun _ => G
  replace hKa : True → Ka X V t7 bS bL bF bC bO r M := fun _ => hKa
  replace hTr : True → Tr X t7 M := fun _ => hTr
  replace hat : True → AllocAt X.env.alloc M g (bO ++ bC ++ bF ++ bL ++ bS ++ X.live) := fun _ => hat
  replace hH : True → Heap X (bO ++ bC ++ bF ++ bL ++ bS) (vkS823 X.ls) M := fun _ => hH
  replace hK : True → _ := fun _ => hK
  clear hTl hRO hRL hEO hown hFr
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [1666] with [hL] using [hS t7 X.bs V.cl.value (List.replicate 4 none)
    (bO ++ bC ++ bF ++ bL ++ bS ++ X.live) [] (X.τ + vkS823 X.ls)]
  · exact (hKa trivial).1.1.2.2.2.2.1
  · exact (hts trivial).1
  · exact (hts trivial).2.1.1
  · exact (hts trivial).2.1.2.2.1
  · exact (hts trivial).2.1.2.2.2
  · exact (hts trivial).2.2.1
  · exact (hts trivial).2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.2.1
  · exact (hts trivial).2.2.2.2.2.2.2.2.2
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact (hv trivial).1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact (hv trivial).2
  · rw [hL.d_c96_2ea9ab91]; exact (hN4 trivial).1.1
  · rw [hL.d_c96_2ea9ab91]; exact (hN4 trivial).1.2.1
  · rw [hL.d_c96_2ea9ab91]; exact (hN4 trivial).2.1
  · rw [hL.d_c96_2ea9ab91]; exact (hN4 trivial).2.2
  · exact ⟨g, hat trivial, by simp, hhi⟩
  · intro fr st r' m' hs hacc
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf, show (3#64 : Word).toNat = 3 from rfl,
      show (4#64 : Word).toNat = 4 from rfl] at hs
    refine hst fr st r' m' ⟨hs.1, ?_⟩ hacc
    rcases hs.2 with h | h
    · exact .inl (noRoom_k (G trivial) hq (vkS22_eq X.ls) h)
    · exact .inr (fail_sc (hK trivial) h)
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    simp only [show (3#64 : Word).toNat = 3 from rfl, show (4#64 : Word).toNat = 4 from rfl] at hr hm
    exact k _ _ (post823 (G trivial) (hKa trivial) (hH trivial) (hTr trivial)
      (fun x hx => hret1_14 x fun hw => hx (ow_tr (G trivial) (k := GenF.Layouts.ResultVecEE.byteSize) (by decide)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl)
        (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hw))
      hret1_17 hA' hr hm (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..)
      ((Tactic.rf_get_x22 ..).trans h22.symm) (Tactic.rf_get_x23 ..) ((Tactic.rf_get_x24 ..).trans h24.symm)
      ((Tactic.rf_get_x25 ..).trans h25.symm) (Tactic.rf_get_x27 ..))

/-! ## Stores to the frame and callees writing only their stack -/

/-- **Words this part writes in the frame** besides a callee's stack: the slots `os`, the range `[lo, hi)`. -/
def IW (X : Ctx) (os : List Nat) (lo hi : Nat) (a : Word) : Prop :=
  (∃ o ∈ os, a = X.at_ o) ∨ (X.sp.toNat + lo ≤ a.toNat ∧ a.toNat < X.sp.toNat + hi) ∨
    StackW X.env X.sp (fun _ => False) a

theorem iw_wr {X : Ctx} (G : Geo X) {os : List Nat} {lo hi : Nat} (hos : ∀ o ∈ os, o + 8 ≤ 0x9e8)
    (hh : hi ≤ 0x9e8) {a : Word} (h : IW X os lo hi a) : X.Wr a ∧
      (a.toNat < X.sp.toNat + 0x9e8 ∨ X.top.toNat ≤ a.toNat) ∧
      (a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  rcases h with ⟨o, ho, rfl⟩ | ⟨h1, h3⟩ | h
  · have := hos o ho
    have t := G.at (o := o) (by omega)
    exact ⟨.inl ⟨by omega, show _ < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega), .inr (by omega)⟩
  · exact ⟨.inl ⟨by omega, show _ < (X.regs .x2).toNat by rw [G.x2]; omega⟩, .inl (by omega), .inr (by omega)⟩
  · exact stepW_fr G (h.elim (fun h => StepW.stack h.1 h.2) False.elim)

theorem iw_slot {X : Ctx} (G : Geo X) {os : List Nat} {lo hi o : Nat} (ho : o < 0xa50)
    (hos : ∀ o' ∈ os, o' < 0xa50 ∧ o' ≠ o) (hr : o + 8 ≤ lo ∨ hi ≤ o) : ¬ IW X os lo hi (X.at_ o) := by
  have hsp := G.sp
  have hlo := G.lo
  have t := G.at (o := o) ho
  rintro (⟨o', ho', e⟩ | ⟨h1, h3⟩ | (⟨h1, h3⟩ | h))
  · have t' := G.at (o := o') (hos o' ho').1
    have := congrArg BitVec.toNat e
    have := (hos o' ho').2
    omega
  · omega
  · omega
  · exact h

theorem iw_blk {X : Ctx} (G : Geo X) {os : List Nat} {lo hi : Nat} (hos : ∀ o ∈ os, o < 0xa50) {x : Word}
    (hx : x.toNat < X.env.alloc.top) : ¬ IW X os lo hi x := by
  have hsp := G.sp
  have hlo := G.lo
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have hok := X.env.alloc_ok
  unfold AllocEnv.Ok at hok
  rintro (⟨o', ho', rfl⟩ | ⟨h1, h3⟩ | (⟨h1, h3⟩ | h))
  · have := G.at (o := o') (hos o' ho'); omega
  · omega
  · omega
  · exact h

theorem iw_heap {X : Ctx} (G : Geo X) {os : List Nat} {lo hi : Nat} (hos : ∀ o ∈ os, o < 0xa50) {bs : List Hole}
    {δ : Nat} {M M' : MachineState} (hH : Heap X bs δ M) (hk : FrameW (IW X os lo hi) M M') : Heap X bs δ M' := by
  have hsp := G.sp
  have hlo := G.lo
  refine heap_keep (fun a ha => ?_) hH hk
  rcases ha with ⟨o', ho', rfl⟩ | ⟨h1, h3⟩ | (⟨h1, h3⟩ | h)
  · have := G.at (o := o') (hos o' ho'); omega
  · omega
  · omega
  · exact h.elim

theorem iw_tr {X : Ctx} (G : Geo X) {os : List Nat} {lo hi : Nat} (hos : ∀ o ∈ os, o + 8 ≤ 0xa50)
    (hh : hi ≤ 0xa50) {t : Model.TState} {M M' : MachineState} (hT : Tr X t M)
    (hk : FrameW (IW X os lo hi) M M') : Tr X t M' := by
  have hsp := G.sp
  have hlo := G.lo
  refine tr_keep G hT hk fun a ha => ?_
  rcases ha with ⟨o', ho', rfl⟩ | ⟨h1, h3⟩ | (⟨h1, h3⟩ | h)
  · have := hos o' ho'; have := G.at (o := o') (by omega); omega
  · omega
  · omega
  · exact h.elim

/-- A block's words, below the heap's top, kept. -/
theorem iw_nB {X : Ctx} (G : Geo X) {os : List Nat} {lo hi : Nat} (hos : ∀ o ∈ os, o < 0xa50) {bs : List Hole}
    {δ : Nat} {M M' : MachineState} (hH : Heap X bs δ M) (hk : FrameW (IW X os lo hi) M M') :
    ∀ c ∈ bs ++ X.live, ∀ x : Word, c.addr ≤ x.toNat → x.toNat < c.stop → M'.getMem x = M.getMem x := by
  obtain ⟨⟨g, hat, -⟩, -⟩ := hH
  intro c hc x h1 h2
  have := (block_heap hat hc).2.1
  simp only [Hole.stop] at h2
  exact hk x (iw_blk G hos (by omega))

/-- A callee writing its stack keeps the slots of a frame `FrameW` of `IW`. -/
theorem iw_stack {X : Ctx} {os : List Nat} {lo hi : Nat} {M m1 m2 : MachineState}
    (h1 : FrameW (IW X os lo hi) M m1) (h2 : FrameW (StackW X.env X.sp (fun _ => False)) m1 m2) :
    FrameW (IW X os lo hi) M m2 :=
  FrameW.trans h1 (h2.mono fun _ h => .inr (.inr h)) fun _ h => h

/-! ## Labels 833 to 844: the niche test, `low` and the value, `segments()` -/

/-- **Label 845, `segments()` returned**: the pack's `sumcheck` passed (`low` in `x18`, `0x80`, `x21`, `bLow`, the
value in `x8`, `x19`), the outputs' capacity copied to `0x50`; `x10` the segments' count. -/
def P845 (X : Ctx) (V : Vals) (t7 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO bLow low v t8, Tl X V bS bL bF bC r M ∧ RunO X V t7 ∧
    Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7 ∧
    (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8) ∧
    Heap X (bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkS 22 X.ls) M ∧ Tr X t8 M ∧
    M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls ∧
    EVecW M (M.getMem (X.at_ 0x50)) (M.getMem (X.at_ 0x30)) (M.getMem (X.at_ 0x28)) (X.inst ++ V.os.1) bO ∧
    M.getMem (X.at_ 0x40) = (Model.limbs V.w).1 ∧ M.getMem (X.at_ 0x38) = (Model.limbs V.w).2 ∧
    EVecW M (r .x18) (M.getMem (X.at_ 0x80)) (r .x21) low bLow ∧ r .x8 = (Model.limbs v).1 ∧
    r .x19 = (Model.limbs v).2 ∧ r .x10 = 2#64 ∧ r .x25 = M.getMem (X.at_ 0x138) ∧ r .x22 = X.tr ∧
    r .x24 = 12#64 ∧ r .x26 = 18446744073709551615#64

/-- **`EBase`** from `Tl`, the Model's `none` without a panic. -/
theorem ebase_of {X : Ctx} {V : Vals} {bS bL bF bC : List Hole} {r : Reg → Word} {M : MachineState}
    (h : Tl X V bS bL bF bC r M) (hMN : MNone X) : EBase X r M :=
  ⟨h.1, hMN, h.2.1.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- **`Drops`** from `Tl`. -/
theorem drops_of {X : Ctx} {V : Vals} {bS bL bF bC : List Hole} {r : Reg → Word} {M : MachineState}
    (h : Tl X V bS bL bF bC r M) : Drops X M bC bF bL bS := by
  obtain ⟨-, -, hSB, hL, hF, h70, h100, hC, -⟩ := h
  exact ⟨⟨_, hC⟩, ⟨⟨_, hF⟩, h70, h100⟩, ⟨_, hL⟩, hSB⟩

set_option maxHeartbeats 1710000 in -- one executor run: the window side goals of the stores split omega
set_option rv_sym.heap true in
/-- **Labels 833 to 837, the pack's `sumcheck` failed**: to its `Err` at 1034. -/
theorem b833n {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t7 : Model.TState}
    {r : Reg → Word} {M : MachineState} (G : Geo X) (hW : WindowsH X.env X.top M) (hP : P833 X V t7 r M)
    (hrun : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = none)
    (hp : p[i]? = some (tmpl L)) (k : ∀ r' M', E1034 X r' M' → AtO p i Q ret X.top rest 2068 r' M') :
    AtO p i Q ret X.top rest 1666 r M := by
  obtain ⟨bS, bL, bF, bC, bO, ⟨hTl, hRO, hK, -, -, hEO, h19, h30, -⟩, hm⟩ := hP
  rw [hrun] at hm
  obtain ⟨hH, h0⟩ := hm
  have hd := Ctx.depth12 hTl.1.1
  have hMN := mnone_sc hd hK hrun
  have hOB : OutB X M (r .x19) bO := by
    have := evec_eb (X := X) (o := 0x1c0) hEO
    unfold OutB; rw [h30, h19]; exact this
  have h0' : M.getMem (X.sp + 1472#64) = 18446744073709551615#64 := h0
  have h2 : r .x2 = X.sp := hTl.1.2.1
  have h2' := h2
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  unfold AtO
  rv_introT h2
  rv_symTH hp stop [2068, 1676]
  · refine k _ _ ⟨bS, bL, bF, bC, bO, ebase_of (hTl.regs ((Tactic.rf_get_x2 ..).trans h2'.symm) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x20 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x27 ..)) hMN, hH,
      drops_of hTl, ?_, ?_,
      (Tactic.rf_get_x20 ..).trans hTl.2.2.2.2.2.2.2.2.2.1, (Tactic.rf_get_x9 ..).trans hTl.2.2.2.2.2.2.2.2.2.2.1⟩
    · simp only [Tactic.rf_get_x19]; exact hOB
    · simp only [Tactic.rf_get_x26]
  · exact absurd h0' hc

/-- **The stores of labels 838, 839**: `low`'s pointer to `0x80`, the outputs' capacity to `0x50`. -/
abbrev st838 (X : Ctx) (M : MachineState) (a b : Word) : MachineState :=
  (M.setMem (X.sp + 128#64) a).setMem (X.sp + 80#64) b

theorem fw838 (X : Ctx) (M : MachineState) (a b : Word) : FrameW (IW X [0x80, 0x50] 0 0) M (st838 X M a b) :=
  ((FrameW.refl _ M).setMem (.inl ⟨0x80, by simp, rfl⟩)).setMem (.inl ⟨0x50, by simp, rfl⟩)

theorem st838_rd {X : Ctx} (G : Geo X) (M : MachineState) (a b : Word) :
    (st838 X M a b).getMem (X.at_ 0x80) = a ∧ (st838 X M a b).getMem (X.at_ 0x50) = b := by
  have nf : X.at_ 0x80 ≠ X.at_ 0x50 := ne_toNat (by rw [G.at (by norm_num), G.at (by norm_num)]; omega)
  refine ⟨?_, MachineState.getMem_setMem_eq⟩
  show ((M.setMem (X.at_ 0x80) a).setMem (X.at_ 0x50) b).getMem (X.at_ 0x80) = a
  rw [MachineState.getMem_setMem_ne nf]
  exact MachineState.getMem_setMem_eq

/-- **A word of the frame outside a callee's stack** is not its write set. -/
theorem notStk {X : Ctx} (G : Geo X) {o : Nat} (ho : o < 0xa50) : ¬ StackW X.env X.sp (fun _ => False) (X.at_ o) := by
  have t := G.at (o := o) ho
  rintro (⟨-, h⟩ | h)
  · omega
  · exact h

/-- **The segments' count** read through the shape at `0x90`. -/
theorem seg845 {X : Ctx} (G : Geo X) {M : MachineState} (hSh : Sh X M) (hd : X.regs .x13 = 12#64) (a b : Word) :
    (Segments.shapeAt (st838 X M a b) (X.sp + 144#64)).segments = 2 := by
  have nf : ∀ o o', o < 0xa50 → o' < 0xa50 → o ≠ o' → X.at_ o ≠ X.at_ o' :=
    fun o o' h1 h2 h3 => ne_toNat (by rw [G.at h1, G.at h2]; omega)
  have e : Segments.shapeAt (st838 X M a b) (X.sp + 144#64) = X.shape := by
    unfold Segments.shapeAt
    simp only [GenF.Layouts.KeccakShape.log_steps, GenF.Layouts.KeccakShape.depth]
    rw [show X.sp + 144#64 + BitVec.ofNat 64 0 = X.at_ 0x90 from Drops.at_add 0x90 0,
      show X.sp + 144#64 + BitVec.ofNat 64 8 = X.at_ 0x98 from Drops.at_add 0x90 8]
    simp only [st838]
    rw [show X.sp + 80#64 = X.at_ 0x50 from rfl, show X.sp + 128#64 = X.at_ 0x80 from rfl,
      MachineState.getMem_setMem_ne (nf _ _ (by norm_num) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_ne (nf _ _ (by norm_num) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_ne (nf _ _ (by norm_num) (by norm_num) (by norm_num)),
      MachineState.getMem_setMem_ne (nf _ _ (by norm_num) (by norm_num) (by norm_num)), hSh.1, hSh.2,
      shape_eq hd]
    rfl
  rw [e, segments_eq hd]

/-- **Label 845 from `segments()`'s return.** -/
theorem post833 {X : Ctx} (G : Geo X) {V : Vals} {t7 t8 : Model.TState} {low : List E} {v : E}
    {r r' : Reg → Word} {M m1 : MachineState} {bS bL bF bC bO bLow : List Hole}
    (hKa : Ka X V t7 bS bL bF bC bO r M)
    (hrun : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8))
    (hH : Heap X (bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkS 22 X.ls) M) (hTr : Tr X t8 M)
    (hEL : EVecAtH M (X.at_ 0x5c0) (low.map Model.limbs) bLow) (hEv : EAtH M (X.at_ 0x5d8) (Model.limbs v))
    (hk : FrameW (IW X [0x80, 0x50] 0 0) M m1) (hc : m1.code = M.code)
    (s80 : m1.getMem (X.at_ 0x80) = M.getMem (X.at_ 0x5c8)) (s50 : m1.getMem (X.at_ 0x50) = r .x19)
    (e2 : r' .x2 = X.sp) (e8 : r' .x8 = M.getMem (X.at_ 0x5d8)) (e9 : r' .x9 = r .x9)
    (e10 : r' .x10 = 2#64) (e18 : r' .x18 = M.getMem (X.at_ 0x5c0)) (e19 : r' .x19 = M.getMem (X.at_ 0x5e0))
    (e20 : r' .x20 = r .x20) (e21 : r' .x21 = M.getMem (X.at_ 0x5d0)) (e22 : r' .x22 = r .x22)
    (e23 : r' .x23 = r .x23) (e24 : r' .x24 = r .x24) (e25 : r' .x25 = r .x25)
    (e26 : r' .x26 = 18446744073709551615#64) (e27 : r' .x27 = r .x27) : P845 X V t7 r' m1 := by
  obtain ⟨hTl, hRO, hK, -, s88, hEO, h19, s30, s28, s40, s38, h25, h22, h24⟩ := hKa
  have hos : ∀ o ∈ [0x80, 0x50], o < 0xa50 := by simp
  have sk : ∀ o, o < 0xa50 → o ≠ 0x80 → o ≠ 0x50 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h1 h2 => hk _ (iw_slot G ho (by simp; omega) (.inr (Nat.zero_le _)))
  have nB := iw_nB G hos hH hk
  have hFr' : Fr X r' m1 := Fr.keep_gen G hTl.1 hk (fun a h => iw_wr G (by simp) (by norm_num) h) hc e2
  have hTl' := hTl.keepO G hFr' (fun o _ h3 h1 h2 _ => sk o (by omega) h2 h1)
    (fun c hc => nB c (by simp only [List.mem_append] at hc ⊢; tauto)) e9 e20 e23 e27
  have hO := evecW_of hEO
  have hLw := evecW_of hEL
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, Drops.at_add, Nat.add_zero,
    Nat.reduceAdd] at hO hLw
  obtain ⟨hv0, hv1⟩ := hEv
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, Drops.at_add, Nat.add_zero, Nat.reduceAdd] at hv0 hv1
  refine ⟨bS, bL, bF, bC, bO, bLow, low, v, t8, hTl', hRO, hK, hrun, iw_heap G hos hH hk,
    iw_tr G (by simp) (by norm_num) hTr hk, (sk _ (by norm_num) (by norm_num) (by norm_num)).trans s88, ?_,
    (sk _ (by norm_num) (by norm_num) (by norm_num)).trans s40,
    (sk _ (by norm_num) (by norm_num) (by norm_num)).trans s38,
    ?_, e8.trans hv0, e19.trans hv1, e10, by rw [e25, h25, sk _ (by norm_num) (by norm_num) (by norm_num)],
    e22.trans h22, e24.trans h24, e26⟩
  · rw [s50, h19, sk _ (by norm_num) (by norm_num) (by norm_num), sk _ (by norm_num) (by norm_num) (by norm_num),
      s30, s28]
    exact evecW_move hO fun c hc => nB c (by simp [hc])
  · rw [e18, s80, e21]
    exact evecW_move hLw fun c hc => nB c (by simp [hc])

set_option rv_sym.heap true in
/-- **Labels 833 to 844, the pack's `sumcheck` passed**: `low`'s header and the value loaded, the outputs' capacity
and `low`'s pointer stored, `segments()`; to its return (`P845`). -/
theorem b833 {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame} {V : Vals} {t7 t8 : Model.TState}
    {low : List E} {v : E} {r : Reg → Word} {M : MachineState}
    (he : X.env = env) (F : Fx env p i L n X.top X.m) (hE : Entry X need ret) (hP : P833 X V t7 r M)
    (hrun : (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((low, v), t8))
    (k : ∀ r' M', P845 X V t7 r' M' → AtO p i Q ret X.top rest 1690 r' M') :
    AtO p i Q ret X.top rest 1666 r M := by
  obtain ⟨bS, bL, bF, bC, bO, hKa, hm⟩ := hP
  rw [hrun] at hm
  obtain ⟨bLow, hH, hTr, hEL, hEv⟩ := hm
  have G := Geo.of he F hE
  subst he
  have hFr := hKa.1.1
  have hp := F.hp
  have hL := F.hL
  have hSg := F.hSg
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2
  have hWM : WindowsH X.env X.top M := F.win.after hcode
  have hwf := hWM.winFacts
  unfold WinFacts at hwf
  have hsp := G.sp
  have hlo := G.lo
  have hroom : X.env.stackLimit.toNat + 0xa50 + n.segments ≤ X.top.toNat := F.room _ (by simp [Needs.all])
  have hal := F.al
  have h2 : r .x2 = X.sp := hFr.2.1
  have hne : M.getMem (X.sp + 1472#64) ≠ 18446744073709551615#64 := by
    have := (evecW_of hEL).2.2.1
    simp only [GenF.Layouts.Vec.cap, Drops.at_add, Nat.add_zero] at this
    intro e
    rw [show X.at_ 1472 = X.sp + 1472#64 from rfl, e] at this
    have : (18446744073709551615#64 : Word).toNat = 18446744073709551615 := rfl
    omega
  obtain ⟨-, -, -, -, -, -, h19, -, -, -, -, h25, h22, h24⟩ := id hKa
  have hR := And.intro h2 (And.intro h22 (And.intro h24 (And.intro h25 h19)))
  replace hKa : True → _ := fun _ => hKa
  replace hH : True → _ := fun _ => hH
  replace hTr : True → _ := fun _ => hTr
  replace hEL : True → _ := fun _ => hEL
  replace hEv : True → _ := fun _ => hEv
  replace G : True → Geo X := fun _ => G
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [2068, 1690] with [hL] using [hSg]
  · exact absurd hc hne
  · exact X.env.static_frame M _ (fun a h1 h2 => fw838 X M _ _ a fun h => by
      have := (iw_wr (G trivial) (by simp) (by norm_num) h).2.2; omega) (hKa trivial).1.1.2.2.2.2.1
  · have hk1 := iw_stack (fw838 X M (M.getMem (X.sp + 1480#64)) (M.getMem (X.at_ 448))) hret1_14
    have hrd := st838_rd (G trivial) M (M.getMem (X.sp + 1480#64)) (M.getMem (X.at_ 448))
    refine k _ _ (post833 (G trivial) (hKa trivial) hrun (hH trivial) (hTr trivial) (hEL trivial) (hEv trivial) hk1
      (by rw [hret1_17]; simp only [MachineState.code_setMem])
      ((hret1_14 _ (notStk (G trivial) (by norm_num))).trans hrd.1)
      ((hret1_14 _ (notStk (G trivial) (by norm_num))).trans (hrd.2.trans h19.symm))
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..) ?_ (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x22 ..).trans h22.symm)
      (Tactic.rf_get_x23 ..) ((Tactic.rf_get_x24 ..).trans h24.symm) ((Tactic.rf_get_x25 ..).trans h25.symm)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))
    rw [Tactic.rf_get_x10, seg845 (G trivial) (hKa trivial).2.2.2.1 (Ctx.depth12 (hKa trivial).1.1.1)]

end Rv64mc.ProofF.Keccak.VerifyKeccak
