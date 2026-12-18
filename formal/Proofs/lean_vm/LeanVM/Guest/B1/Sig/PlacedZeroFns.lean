/-
  LeanVM.Guest.B1.Sig.PlacedZeroFns

  The signature functions' placed writes into fresh slots: `__loop2_main` (leanXMSS), `__loop3_main`
  (leanSPHINCS) and `sp_layer`, by `PlacedZero`'s dataflow.
-/

module

public import LeanVM.Guest.B1.Sig.PlacedZeroDefs
public import LeanVM.Guest.B1.Sig.PlacedZeroK.X0
public import LeanVM.Guest.B1.Sig.PlacedZeroK.X1
public import LeanVM.Guest.B1.Sig.PlacedZeroK.X2
public import LeanVM.Guest.B1.Sig.PlacedZeroK.X3
public import LeanVM.Guest.B1.Sig.PlacedZeroK.X4
public import LeanVM.Guest.B1.Sig.PlacedZeroK.X5
public import LeanVM.Guest.B1.Sig.PlacedZeroK.Last
public import LeanVM.Guest.B1.Sig.PlacedZeroK.L0
public import LeanVM.Guest.B1.Sig.PlacedZeroK.L1
public import LeanVM.Guest.B1.Sig.PlacedZeroK.SpLayer
public import LeanVM.Guest.B1.Sig.PlacedZeroK.SpPins
public import LeanVM.Guest.B1.Sig.PlacedZeroK.NmX0
public import LeanVM.Guest.B1.Sig.PlacedZeroK.NmX1
public import LeanVM.Guest.B1.Sig.PlacedZeroK.NmL
public import LeanVM.Core.Memory.SizeTotal
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Memory

/-!
# The signature functions' placed writes

The only functions with placed `KECCAK`s are leanXMSS's loop (`main_loop2`), leanSPHINCS's (`main_loop3`) and
`sp_layer`. Each has its bad values (`xBad`, `lBad`, `spBad`: `badOf` after `nPasses` passes): the writes into
the hinted key grids and claim cells, whose indices `badList` lists (`xBad_sub`, `lBad_sub`, `spBad_sub`, by the
kernel, `PlacedZeroK/`). Every other placed write is at byte `0` and its second cell a canonical slot tail (`placed_loop2`,
`placed_loop3`, `placed_spLayer`). `sp_layer` returns its leaf, a fresh slot whose second cell only its caller's
next node checks: its fact asks that of its returned values, which `main_loop3` gives at each call
(`calls_loop3`). `placedZero_insts`: on every instance of a valid tree of `main`, through the instance's caller
(`insts_parent`), `main_loop3` the only caller of `sp_layer` (`SpCallers`). The analysis finds the argument
`sp_layer` reads as a value slot's second cell (`spPins`), so the slots `main_loop3` hands it are not among
`lBad`'s values.
-/

namespace LeanVM.Guest.B1.Sig.PlacedZero

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory
open LeanVM.Core.Value.Keccak (SlotTail)

@[expose] public section

theorem spLayer_found : coreProgram.find? (fn_idx% «sp_layer») = some (fn% «sp_layer») :=
  coreProgram_find?_at (j := idx% «sp_layer») rfl

theorem loop2_found : coreProgram.find? (fn_idx% «main_loop2») = some (fn% «main_loop2») :=
  coreProgram_find?_at (j := idx% «main_loop2») rfl

theorem loop3_found : coreProgram.find? (fn_idx% «main_loop3») = some (fn% «main_loop3») :=
  coreProgram_find?_at (j := idx% «main_loop3») rfl

theorem smOk_noPins (rd : Reader) : SmOk coreProgram rd noPins := fun _ _ _ _ _ h ↦ by cases h

theorem smOk_l3 (rd : Reader) : SmOk coreProgram rd l3Sm := by
  intro t args rets hv k hk w hw
  unfold l3Sm at hk
  split_ifs at hk with hn
  · exact paramPins_sound spLayer_found nPasses (smOk_noPins rd) hv hn k hk w hw
  · cases hk

variable {rd : Reader} {σ : Val} {bufs : List ℕ} {kids : List Tree} {args rets : List E}

/-- **`main_loop2`'s placed writes outside `xBad`** are at byte `0`, their second cells canonical slot tails. -/
theorem placed_loop2 (hv : (Memory.Tree.node (fn_idx% «main_loop2») σ bufs kids).Valid coreProgram rd args rets) :
    PlacedOk σ xBad ((Memory.Tree.node (fn_idx% «main_loop2») σ bufs kids).events coreProgram) :=
  (valid_sound (rp := noPins) (rp0 := []) loop2_found nPasses (smOk_noPins rd) hv fun _ h ↦ by cases h).1

/-- **`main_loop3`'s placed writes outside `lBad`.** -/
theorem placed_loop3 (hv : (Memory.Tree.node (fn_idx% «main_loop3») σ bufs kids).Valid coreProgram rd args rets) :
    PlacedOk σ lBad ((Memory.Tree.node (fn_idx% «main_loop3») σ bufs kids).events coreProgram) :=
  (valid_sound (rp := l3Rp) (rp0 := []) loop3_found nPasses (smOk_l3 rd) hv fun _ h ↦ by cases h).1

/-- **`main_loop3`'s calls of `sp_layer` return a canonical slot**: the second cell, outside `lBad`. -/
theorem calls_loop3 (hv : (Memory.Tree.node (fn_idx% «main_loop3») σ bufs kids).Valid coreProgram rd args rets) :
    CallOk σ l3Rp lBad ((Memory.Tree.node (fn_idx% «main_loop3») σ bufs kids).events coreProgram) :=
  (valid_sound (rp := l3Rp) (rp0 := []) loop3_found nPasses (smOk_l3 rd) hv fun _ h ↦ by cases h).2

/-- **`sp_layer`'s placed writes outside `spBad`**, when its caller pins its returned leaf's second cell. -/
theorem placed_spLayer (hv : (Memory.Tree.node (fn_idx% «sp_layer») σ bufs kids).Valid coreProgram rd args rets)
    (hpre : SlotTail (rets.getD 1 0)) :
    PlacedOk σ spBad ((Memory.Tree.node (fn_idx% «sp_layer») σ bufs kids).events coreProgram) :=
  (valid_sound (rp := noPins) (rp0 := spRet) spLayer_found nPasses (smOk_noPins rd) hv fun k hk w hw ↦ by
    simp only [spRet, List.mem_singleton] at hk
    subst hk
    simpa [List.getD_eq_getElem?_getD, hw] using hpre).1

/-! ## `main_loop2`'s check, from its chunks -/

/-- The analysis' pass over the chunks. -/
theorem x_pass : ∀ i < 30, anL noPins [] (xS1 i) (xCs.getD i []) = (some (xS1 (i + 1)), none)
  | 0, _ => x_pass_0
  | 1, _ => x_pass_1
  | 2, _ => x_pass_2
  | 3, _ => x_pass_3
  | 4, _ => x_pass_4
  | 5, _ => x_pass_5
  | 6, _ => x_pass_6
  | 7, _ => x_pass_7
  | 8, _ => x_pass_8
  | 9, _ => x_pass_9
  | 10, _ => x_pass_10
  | 11, _ => x_pass_11
  | 12, _ => x_pass_12
  | 13, _ => x_pass_13
  | 14, _ => x_pass_14
  | 15, _ => x_pass_15
  | 16, _ => x_pass_16
  | 17, _ => x_pass_17
  | 18, _ => x_pass_18
  | 19, _ => x_pass_19
  | 20, _ => x_pass_20
  | 21, _ => x_pass_21
  | 22, _ => x_pass_22
  | 23, _ => x_pass_23
  | 24, _ => x_pass_24
  | 25, _ => x_pass_25
  | 26, _ => x_pass_26
  | 27, _ => x_pass_27
  | 28, _ => x_pass_28
  | 29, _ => x_pass_29
  | _ + 30, h => absurd h (by omega)

theorem x_passes : passes noPins [] xBody 1 = xP := by
  have h := anL_chain noPins [] xCs xS1 (fun _ ↦ none) xLast (by rw [xCs_length]; exact x_pass)
  have hb : xBody = xCs.flatten ++ xLast := (pieces_flatten xLens xBody).symm
  have h0 : xS1 0 = 0 := rfl
  have hl : xCs.length = xLens.length := pieces_length _ _
  simp only [passes]
  rw [h0] at h
  rw [hb, h]
  have hf : ∀ (l : List ℕ) (x : Option ℕ), List.foldr (fun _ a ↦ a) x l = x := by
    intro l x
    induction l <;> simp_all
  simp [xP, hl, meetO, hf]

theorem x_chk : ∀ i < 30, (chkP noPins noPins [] (xT i) (xNF i) [] (xCs.getD i [])).2 = some (xT (i + 1), xNF (i + 1)) ∧
    ∀ p ∈ (chkP noPins noPins [] (xT i) (xNF i) [] (xCs.getD i [])).1, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n
  | 0, _ => x_chk_0
  | 1, _ => x_chk_1
  | 2, _ => x_chk_2
  | 3, _ => x_chk_3
  | 4, _ => x_chk_4
  | 5, _ => x_chk_5
  | 6, _ => x_chk_6
  | 7, _ => x_chk_7
  | 8, _ => x_chk_8
  | 9, _ => x_chk_9
  | 10, _ => x_chk_10
  | 11, _ => x_chk_11
  | 12, _ => x_chk_12
  | 13, _ => x_chk_13
  | 14, _ => x_chk_14
  | 15, _ => x_chk_15
  | 16, _ => x_chk_16
  | 17, _ => x_chk_17
  | 18, _ => x_chk_18
  | 19, _ => x_chk_19
  | 20, _ => x_chk_20
  | 21, _ => x_chk_21
  | 22, _ => x_chk_22
  | 23, _ => x_chk_23
  | 24, _ => x_chk_24
  | 25, _ => x_chk_25
  | 26, _ => x_chk_26
  | 27, _ => x_chk_27
  | 28, _ => x_chk_28
  | 29, _ => x_chk_29
  | _ + 30, h => absurd h (by omega)

theorem xBad_sub : ∀ p ∈ xBad, p.2 = false ∧ p.1 ∈ xBadIdx.map V.n := by
  have hb : xBody = xCs.flatten ++ xLast := (pieces_flatten xLens xBody).symm
  have hT : xT 0 = xP := by simp [xT, mask]
  have hx : xBad = chkL noPins noPins [] (xT 0) [] [] xBody := by
    rw [hT]
    simp only [xBad, badOf, x_passes]
  rw [hx, hb]
  exact chkL_chain noPins noPins [] [] _ xCs xT xNF xLast
    (by rw [xCs_length]; exact x_chk) (by rw [xCs_length]; exact x_last)

/-! ## `main_loop3`'s check, from its chunks -/

theorem l3Sm_eq : l3Sm = l3SmK := by
  funext g
  simp only [l3Sm, l3SmK, spPins_eq]

theorem l_chunk : ∀ i < 18, lChunk i
  | 0, _ => l_chunk_0
  | 1, _ => l_chunk_1
  | 2, _ => l_chunk_2
  | 3, _ => l_chunk_3
  | 4, _ => l_chunk_4
  | 5, _ => l_chunk_5
  | 6, _ => l_chunk_6
  | 7, _ => l_chunk_7
  | 8, _ => l_chunk_8
  | 9, _ => l_chunk_9
  | 10, _ => l_chunk_10
  | 11, _ => l_chunk_11
  | 12, _ => l_chunk_12
  | 13, _ => l_chunk_13
  | 14, _ => l_chunk_14
  | 15, _ => l_chunk_15
  | 16, _ => l_chunk_16
  | 17, _ => l_chunk_17
  | _ + 18, h => absurd h (by omega)

/-- The analysis' pass over the chunks: no step is `0`, so each chunk falls through and never returns. -/
theorem l_pass (i : ℕ) (hi : i < 18) : anL l3SmK [] (lS i) (lCs.getD i []) = (some (lS (i + 1)), none) :=
  anL_of_passStep _ _ (l_chunk i hi).2.1 (l_chunk i hi).1

/-- The pass returns `lP`. -/
theorem l_passes : passes l3SmK [] lBody 1 = lP := by
  have h := anL_chain l3SmK [] lCs lS (fun _ ↦ none) lLast (by rw [lCs_length]; exact l_pass)
  have hb : lBody = lCs.flatten ++ lLast := (pieces_flatten lLens lBody).symm
  have h0 : lS 0 = 0 := rfl
  have hf : ∀ (l : List ℕ) (x : Option ℕ), List.foldr (fun _ a ↦ a) x l = x := by
    intro l x
    induction l <;> simp_all
  simp only [passes]
  rw [h0] at h
  rw [hb, h, ← l_last.1, lCs_length]
  simp [meetO, hf]

/-- `lBad` from its chunks' checks, each from `lP` (`chkL_chain_from`). -/
theorem lBad_sub : ∀ p ∈ lBad, p.2 = false ∧ p.1 ∈ lBadIdx.map V.n := by
  have hb : lBody = lCs.flatten ++ lLast := (pieces_flatten lLens lBody).symm
  have hx : lBad = chkL l3SmK l3Rp [] lP (lNF 0) [] lBody := by
    rw [lNF_zero]
    simp only [lBad, badOf, l3Sm_eq, l_passes]
  rw [hx, hb]
  exact chkL_chain_from l3SmK l3Rp [] [] lOk lP lCs lNF lLast
    (by rw [lCs_length]; exact fun i hi ↦ (l_chunk i hi).2.2) (by rw [lCs_length]; exact l_last.2) (incl_refl lP)

theorem not_bad {B : List Tag} {L : List V} (h : ∀ p ∈ B, p.2 = false ∧ p.1 ∈ L) {v : V} (hv : v ∉ L) (b : Bool) :
    (v, b) ∉ B := fun hm ↦ hv (h _ hm).2

theorem not_ret_bad {B : List Tag} {L : List V} (h : ∀ p ∈ B, p.2 = false ∧ p.1 ∈ L) (v : V) : (v, true) ∉ B :=
  fun hm ↦ by cases (h _ hm).1

/-- **`sp_layer` is called by `main_loop3` alone.** -/
def SpCallers : Prop :=
  ∀ g fn, coreProgram.find? g = some fn → fn_idx% «sp_layer» ∈ Memory.Stmt.blockCallees fn.body → g = fn_idx% «main_loop3»

/-- **`main_loop3` is `sp_layer`'s only caller.** -/
theorem spCallers_guest : SpCallers := by
  intro g fn hf hm
  unfold Program.find? at hf
  have hid : fn.id = g := by simpa using List.find?_some hf
  have h := List.all_eq_true.mp spCallers_check fn (List.mem_of_find?_eq_some hf)
  have hc : ((Memory.Stmt.blockCallees fn.body).all fun g ↦ !Nat.beq g (fn_idx% «sp_layer»)) = false :=
    List.all_eq_false.mpr ⟨_, hm, by simp⟩
  rw [Memory.calleeOkLR_eq, hc, Bool.or_false, beq_iff_eq] at h
  rw [← hid, h]

/-! ## Bad values named before their writes, from the chunks -/

/-- `main_loop2`'s pass over its chunks. -/
theorem nmx : ∀ k < xCs.length, nmL (bmOf (fn_idx% «main_loop2»)) (xN (0 + k)) (xCs.getD k []) =
    (true, some (xN (0 + k + 1))) := by
  rw [xCs_length]
  intro k hk
  rw [Nat.zero_add]
  match k, hk with
  | 0, _ => exact nmx_0
  | 1, _ => exact nmx_1
  | 2, _ => exact nmx_2
  | 3, _ => exact nmx_3
  | 4, _ => exact nmx_4
  | 5, _ => exact nmx_5
  | 6, _ => exact nmx_6
  | 7, _ => exact nmx_7
  | 8, _ => exact nmx_8
  | 9, _ => exact nmx_9
  | 10, _ => exact nmx_10
  | 11, _ => exact nmx_11
  | 12, _ => exact nmx_12
  | 13, _ => exact nmx_13
  | 14, _ => exact nmx_14
  | 15, _ => exact nmx_15
  | 16, _ => exact nmx_16
  | 17, _ => exact nmx_17
  | 18, _ => exact nmx_18
  | 19, _ => exact nmx_19
  | 20, _ => exact nmx_20
  | 21, _ => exact nmx_21
  | 22, _ => exact nmx_22
  | 23, _ => exact nmx_23
  | 24, _ => exact nmx_24
  | 25, _ => exact nmx_25
  | 26, _ => exact nmx_26
  | 27, _ => exact nmx_27
  | 28, _ => exact nmx_28
  | 29, _ => exact nmx_29
  | _ + 30, h => omega

/-- `main_loop3`'s pass over its chunks. -/
theorem nml : ∀ k < lCs.length, nmL (bmOf (fn_idx% «main_loop3»)) (lN (0 + k)) (lCs.getD k []) =
    (true, some (lN (0 + k + 1))) := by
  rw [lCs_length]
  intro k hk
  rw [Nat.zero_add]
  match k, hk with
  | 0, _ => exact nml_0
  | 1, _ => exact nml_1
  | 2, _ => exact nml_2
  | 3, _ => exact nml_3
  | 4, _ => exact nml_4
  | 5, _ => exact nml_5
  | 6, _ => exact nml_6
  | 7, _ => exact nml_7
  | 8, _ => exact nml_8
  | 9, _ => exact nml_9
  | 10, _ => exact nml_10
  | 11, _ => exact nml_11
  | 12, _ => exact nml_12
  | 13, _ => exact nml_13
  | 14, _ => exact nml_14
  | 15, _ => exact nml_15
  | 16, _ => exact nml_16
  | 17, _ => exact nml_17
  | _ + 18, h => omega

/-- `sp_layer`'s pass over its chunks. -/
theorem nms : ∀ k < spCs.length, nmL (bmOf (fn_idx% «sp_layer»)) (sN (0 + k)) (spCs.getD k []) =
    (true, some (sN (0 + k + 1))) := by
  rw [spCs_length]
  intro k hk
  rw [Nat.zero_add]
  match k, hk with
  | 0, _ => exact nms_0
  | 1, _ => exact nms_1
  | 2, _ => exact nms_2
  | 3, _ => exact nms_3
  | 4, _ => exact nms_4
  | 5, _ => exact nms_5
  | _ + 6, h => omega

/-- **`main_loop2`'s bad values not dead are named before their placed writes.** -/
theorem named_loop2 : nmB (bmOf (fn_idx% «main_loop2»)) (fn% «main_loop2») = true := by
  have hb : xBody = xCs.flatten ++ xLast := (pieces_flatten xLens xBody).symm
  have h0 : putIn (bmOf (fn_idx% «main_loop2»)) 0 (fn% «main_loop2»).params = xN 0 := by decide +kernel
  unfold nmB
  rw [h0, show (fn% «main_loop2»).body = xBody from rfl, hb]
  exact nmL_chain xN xLast xCs 0 nmx (by rw [xCs_length, Nat.zero_add]; exact nmx_last)

/-- **`main_loop3`'s bad values not dead are named before their placed writes.** -/
theorem named_loop3 : nmB (bmOf (fn_idx% «main_loop3»)) (fn% «main_loop3») = true := by
  have hb : lBody = lCs.flatten ++ lLast := (pieces_flatten lLens lBody).symm
  have h0 : putIn (bmOf (fn_idx% «main_loop3»)) 0 (fn% «main_loop3»).params = lN 0 := by decide +kernel
  unfold nmB
  rw [h0, show (fn% «main_loop3»).body = lBody from rfl, hb]
  exact nmL_chain lN lLast lCs 0 nml (by rw [lCs_length, Nat.zero_add]; exact nml_last)

/-- **`sp_layer`'s bad values not dead are named before their placed writes.** -/
theorem named_spLayer : nmB (bmOf (fn_idx% «sp_layer»)) (fn% «sp_layer») = true := by
  have hb : spBody = spCs.flatten ++ spLast := (pieces_flatten spLens spBody).symm
  have h0 : putIn (bmOf (fn_idx% «sp_layer»)) 0 (fn% «sp_layer»).params = sN 0 := by decide +kernel
  unfold nmB
  rw [h0, show (fn% «sp_layer»).body = spBody from rfl, hb]
  exact nmL_chain sN spLast spCs 0 nms (by rw [spCs_length, Nat.zero_add]; exact nms_last)

theorem mem_events_of_calls {es : List Ev} {c : Call} (h : c ∈ calls es) (ht : c.taken = true) :
    Ev.call c.f c.args c.rets ∈ es := by
  obtain ⟨e, he, hc⟩ := List.mem_filterMap.mp h
  cases e with
  | call f args rets => simp only [Ev.call?, Option.some.injEq] at hc; subst hc; exact he
  | skip f args => simp only [Ev.call?, Option.some.injEq] at hc; subst hc; cases ht
  | _ => cases hc

/-- **A placed write of an instance of a signature function outside its bad values** is at byte `0`, its second
cell a canonical slot tail, its cell in the frame's `2^30` words: on every instance of a valid tree of `main`. -/
theorem placedZero_insts {t : Tree} (hv : t.Valid coreProgram rd [] []) (hm : t.name = fn_idx% «main»)
    (hcall : SpCallers) (fs : FnId → ℕ) (H : Inst → ℕ → E × E) (p : ℕ × ℕ) (hdr : E × E) :
    ∀ I ∈ t.insts fs coreProgram.loop H p hdr, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
      f = fn_idx% «main_loop2» ∨ f = fn_idx% «main_loop3» ∨ f = fn_idx% «sp_layer» →
      ∀ ins outs fl c, Ev.atom (.keccak ins outs fl) ∈ I.t.events coreProgram → fl.place = some c →
        ∀ k (hk : k < outs.length), outs[k] ∉ badList f →
          c.val = 0 ∧ (k = 1 → SlotTail (σ outs[k])) ∧ outs[k].idx < 2 ^ 30 := by
  intro I hI f σ bufs kids hIt hf ins outs fl c hmem hpl k hk hnb
  unfold SpCallers at hcall
  have hfar : farBound = 2 ^ 30 := rfl
  rw [← hfar]
  have hok := insts_good t p hdr hv I hI
  rcases hok with ⟨a, r, hval⟩ | ⟨_, _, hph⟩
  swap
  · rw [hIt] at hph; cases hph
  rw [hIt] at hval hmem
  have hget : outs[k]? = some outs[k] := List.getElem?_eq_getElem hk
  rcases hf with rfl | rfl | rfl
  · exact placed_loop2 hval ins outs fl hmem c hpl k _ hget
      (not_bad xBad_sub (by simpa [badList] using hnb) false)
  · exact placed_loop3 hval ins outs fl hmem c hpl k _ hget
      (not_bad lBad_sub (by simpa [badList] using hnb) false)
  · have hnb' : outs[k] ∉ spBadIdx.map V.n := by simpa [badList] using hnb
    rcases insts_parent t p hdr hv I hI ⟨_, σ, bufs, kids, hIt⟩ with he | hpar
    · rw [hIt] at he
      rw [← he] at hm
      simp [Tree.name] at hm
    obtain ⟨J, hJ, g, σ', bufs', kids', args', rets', hJt, hJv, c0, hc0, ht, hname, hIv⟩ := hpar
    rw [hIt] at hname hIv
    simp only [Tree.name] at hname
    rw [hJt] at hJv hc0
    have hg : g = fn_idx% «main_loop3» := by
      obtain ⟨fnJ, hfJ, -, es, vs, hw, -⟩ := hJv
      refine hcall g fnJ hfJ ?_
      rw [events_node hfJ hw] at hc0
      have := walk_callees (σ := σ') fnJ.body (c := c0) (by rw [hw]; exact hc0)
      rw [← hname] at this
      exact this
    subst hg
    have hcl := calls_loop3 hJv c0.f c0.args c0.rets (mem_events_of_calls hc0 ht)
    refine placed_spLayer hIv ?_ ins outs fl hmem c hpl k _ hget (not_bad spBad_sub hnb' false)
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h1 : c0.rets[1]? with
    | none => exact slotTail_zero
    | some v =>
      exact hcl 1 (by rw [← hname]; simp [l3Rp, spRet]) v h1 (not_ret_bad lBad_sub v)

end

end LeanVM.Guest.B1.Sig.PlacedZero
