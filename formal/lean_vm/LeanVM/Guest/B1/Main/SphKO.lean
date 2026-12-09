/-
  LeanVM.Guest.B1.Main.SphKO

  `main_loop3`'s honest trees decorated node by node, each iteration's calls of `sp_layer` by its signature's layers,
  the states its calls pass and return those of the tokens they name.
-/

module

public import LeanVM.Guest.B1.Main.SphTree
public import LeanVM.Guest.B1.Main.SphKNode
public import LeanVM.Guest.B1.Main.XmssKO
public import LeanVM.Guest.B1.Sig.SpLayerOut
import LeanVM.Guest.CoreMode.WalkS
import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.B1.Common.PathKeccak
import LeanVM.Guest.Data.ValNames.main_loop3

/-!
# `main_loop3`'s trees, `KO`

Iteration `j`'s node is decorated by signature `j`'s token states (`sphSpD`) and hinted values (`sphFeD`), the layers'
returned tokens the states its calls return (`slRet`); call `l` by layer `l`'s (`slSpD`, `slFeD`, `slDec`), its
incoming token the state of the token its caller passes: the FORS key's last state, then the layers' returned states.
`sDec D n j`: so for `n` iterations after `j`.

The states' values chain the layers (`slRet_next`, `slRet_top`, `Sig.sph_keyOut`), so the nodes are `KNode`
(`main_loop3_knode`, `sp_layer_knode`); no token is loaded, none but `sp_layer`'s incoming one is a parameter, none but
its returned one is returned, a copy keeps its term (decided). So a valid `SphT` tree is decorated by `sDec`
(`sph_kspec`) and `KO` (`sph_ko`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.EndExec LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Guest.Ref (Tm)
open LeanVM.Guest.Bridge (stmtsOf walk_retS)
open LeanVM.Prover.Exec (hintedValue)

@[expose] public section

variable {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout}

/-! ## The decoration -/

/-- FORS tree `ch`'s secret, zero past the trees. -/
def shSecD (sig : Sphincs.SignatureFields) (ch : ℕ) : HashSig.Digest :=
  if h : ch < Sphincs.forsTreeCount then (sig.forsOpening ⟨ch, h⟩).secret else 0

/-- FORS tree `ch`'s sibling at height `z`, zero past them. -/
def shFsibD (sig : Sphincs.SignatureFields) (ch z : ℕ) : HashSig.Digest :=
  if h : ch < Sphincs.forsTreeCount ∧ z < Sphincs.forsTreeHeight then (sig.forsOpening ⟨ch, h.1⟩).path ⟨z, h.2⟩
  else 0

/-- Layer `L`'s chain `i`'s value, zero past the chains. -/
def slChainD (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) (i : ℕ) : HashSig.Digest :=
  if h : i < 72 then (sig.layers L).chainValues ⟨i, h⟩ else 0

/-- Layer `L`'s counter's cells, as hinted. -/
def ctrCells (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) : List E :=
  Prover.cellsOfBytes (HashSig.bigEndianBytes 4 (sig.layers L).counter ++ List.replicate 28 0)

/-- **`main_loop3`'s entries**: the FORS secrets' and siblings' cells, the top layer's last two siblings'. -/
noncomputable def sphFeD (sig : Sphincs.SignatureFields) : List (List E) :=
  Sig.sphFe (fun ch => Prover.valueCells (shSecD sig ch)) (fun ch z => Prover.valueCells (shFsibD sig ch z))
    (Prover.valueCells (Sphincs.Verification.layerPath sig 2 8))
    (Prover.valueCells (Sphincs.Verification.layerPath sig 2 9))

/-- **Layer `L`'s call's entries** at the valuation `σ`: its counter's, its chains' values', its siblings'. -/
noncomputable def slFeD (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) (σ : Val) : List (List E) :=
  Sig.slFe (Sig.slMap.rho σ) (ctrCells sig L) (fun i => Prover.valueCells (slChainD sig L i))
    (fun r => Prover.valueCells (Sphincs.Verification.layerPath sig L r))

/-- **Iteration `j`'s call of layer `L`'s states** at the valuation `σ`, its incoming token's `Sin`. -/
noncomputable def slSpD (D : RawSData nrs Y X nrx cv tb bb Lin) (j : ℕ) (L : Sphincs.Layer) (Sin : KeccakState)
    (σ : Val) : V → KeccakState :=
  slSp (D.pk j).publicSeed L (Sig.slhT (D.pk j) (D.msg j) (D.sig j) L) (Sig.slhLf (D.pk j) (D.msg j) (D.sig j) L)
    (Sig.slMap.rho σ) Sin (Sig.slhVals (D.sig j) L) (Sig.slhSib (D.sig j) L)

/-- **The state iteration `j`'s call of layer `L` returns** at the valuation `σ`: the window's node `8`. -/
noncomputable def slRet (D : RawSData nrs Y X nrx cv tb bb Lin) (j : ℕ) (L : Sphincs.Layer) (σ : Val) :
    KeccakState :=
  Sig.spNodeState (D.pk j).publicSeed L (Sig.slhT (D.pk j) (D.msg j) (D.sig j) L)
    (Sig.slhLf (D.pk j) (D.msg j) (D.sig j) L) (Sig.xWin (Sig.slMap.rho σ) 0)
    (Sig.spLeafState (D.pk j).publicSeed L (Sig.slhT (D.pk j) (D.msg j) (D.sig j) L)
      (Sig.slhLf (D.pk j) (D.msg j) (D.sig j) L) (Sig.slMap.rho σ) 9) (Sig.slhSib (D.sig j) L) 8

/-- **Iteration `j`'s call of layer `L`'s decoration**, its incoming token's state `Sin`. -/
noncomputable def slDec (D : RawSData nrs Y X nrx cv tb bb Lin) (j : ℕ) (L : Sphincs.Layer) (Sin : KeccakState) :
    Tree → KDec
  | .node _ σ _ _ => .node (slSpD D j L Sin σ) (slFeD (D.sig j) L σ) []
  | .phantom .. => KDec.none

/-- **Iteration `j`'s states** at the valuation `σ`, its calls' returned states `S0`, `S1`, `Sl`. -/
noncomputable def sphSpD (D : RawSData nrs Y X nrx cv tb bb Lin) (j : ℕ) (σ : Val) (S0 S1 Sl : KeccakState) :
    V → KeccakState :=
  sphSp (D.pk j).publicSeed (Sig.shIdx (D.pk j) (D.msg j) (D.sig j)) (Sig.shSecs (D.sig j)) (Sig.shFsib (D.sig j))
    (Sig.sphMap.rho σ) S0 S1 Sl (Sig.shV (D.sig j) 8)

/-- Layer `0`. -/
def lyr0 : Sphincs.Layer := ⟨0, by decide⟩

/-- Layer `1`. -/
def lyr1 : Sphincs.Layer := ⟨1, by decide⟩

/-- Layer `2`. -/
def lyr2 : Sphincs.Layer := ⟨2, by decide⟩

/-- **Iteration `j`'s node's decoration**, its tail's `dt`: its calls' by their layers, each passed the state of the
token its caller passes, its own states taking their returned states. -/
noncomputable def sNode (D : RawSData nrs Y X nrx cv tb bb Lin) (j : ℕ) (dt : KDec) : Tree → KDec
  | .node _ σ _ [k0, k1, k2, _] =>
    .node (sphSpD D j σ (slRet D j lyr0 k0.val) (slRet D j lyr1 k1.val) (slRet D j lyr2 k2.val)) (sphFeD (D.sig j))
      [slDec D j lyr0 (Sig.spKeyState (Sig.sphMap.rho σ) 4) k0, slDec D j lyr1 (slRet D j lyr0 k0.val) k1,
        slDec D j lyr2 (slRet D j lyr1 k1.val) k2, dt]
  | _ => KDec.none

/-- A node's fourth callee. -/
def kid3 : Tree → Tree
  | .node _ _ _ [_, _, _, kt] => kt
  | t => t

/-- **`main_loop3`'s decoration from iteration `j`**, `n` iterations after it. -/
noncomputable def sDec (D : RawSData nrs Y X nrx cv tb bb Lin) : ℕ → ℕ → Tree → KDec
  | 0, j, t => sNode D j KDec.none t
  | n + 1, j, t => sNode D j (sDec D n (j + 1) (kid3 t)) t

/-! ## Decided facts -/

theorem l3_noTokCL : Stmt.atomsAll (tokCLB (guestTk fn_idx% «main_loop3»)) (fn% «main_loop3»).body = true := by
  decide +kernel

theorem l3_params_tk : (fn% «main_loop3»).params.all (fun p => !guestTk fn_idx% «main_loop3» p) = true := by
  decide +kernel

theorem l3_retsNil : (stmtsOf (fn% «main_loop3»).body).all (fun s => match s with
    | .ret [] => true
    | .ret _ => false
    | _ => true) = true := by
  decide +kernel

/-- Call `l`'s fifth argument names the token term `spLayerArgs l` passes; its first returned value `t l`. -/
theorem l3_tokTerms : ((List.range 3).all fun l => (Sig.sphMap.h (.n (l3RetIdx.getD l (0, 0)).1)).eqb (.v (.t l)) &&
    (Sig.sphMap.h ((l3ArgsOf l).getD 4 (.n 0))).eqb ((Sig.spLayerArgs l).getD 4 (.v (.fk 0)))) = true := by
  decide +kernel

/-- A copy into a token keeps its term; no load into a token. -/
noncomputable def slCopyB (a : Atom) : Bool :=
  match a with
  | .copy x y => !guestTk fn_idx% «sp_layer» x ||
      ((Sig.slMap.h x).eqb (Sig.slMap.h y) && guestTk fn_idx% «sp_layer» y)
  | .load x _ _ => !guestTk fn_idx% «sp_layer» x
  | _ => true

theorem sl_copies : Stmt.atomsAll slCopyB (fn% «sp_layer»).body = true := by decide +kernel

theorem sl_leaf : Lift.Stmt.leafOkList Lift.anyAtom (fn% «sp_layer»).body = true := by decide +kernel

theorem sl_params_tk : ((List.range (fn% «sp_layer»).params.length).all fun i =>
    !guestTk fn_idx% «sp_layer» ((fn% «sp_layer»).params.getD i (.n 0)) || i == 4) = true := by
  decide +kernel

theorem sl_retsB : (stmtsOf (fn% «sp_layer»).body).all (fun s => match s with
    | .ret [t, b] => guestTk fn_idx% «sp_layer» t && !guestTk fn_idx% «sp_layer» b &&
        (Sig.slMap.h t).eqb (.v (.tk 19))
    | .ret _ => false
    | _ => true) = true := by
  decide +kernel

theorem l3_cover : coverIn [idx% «main_loop3», idx% «sp_layer»] = true := by decide +kernel

theorem l3_sub : subIn [idx% «main_loop3», idx% «sp_layer»] [idx% «main_loop3», idx% «sp_layer»] = true := by
  decide +kernel

theorem l3_noLoad : noLoadIn [idx% «main_loop3», idx% «sp_layer»] = true := by decide +kernel

/-- `sp_layer` returns its window's token, then a non-token. -/
theorem sl_vs {σ : Val} {es : List Ev} {vs : List V} (hw : walk σ (fn% «sp_layer»).body = .ret es vs) :
    ∃ t b, vs = [t, b] ∧ guestTk fn_idx% «sp_layer» t = true ∧ guestTk fn_idx% «sp_layer» b = false ∧
      Sig.slMap.h t = .v (.tk 19) := by
  have h := List.all_eq_true.mp sl_retsB _ (walk_retS _ hw)
  match vs, h with
  | [t, b], h =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨t, b, rfl, h.1.1, h.1.2, Tm.eqb_sound h.2⟩

theorem l3_vs {σ : Val} {es : List Ev} {vs : List V} (hw : walk σ (fn% «main_loop3»).body = .ret es vs) :
    vs = [] := by
  have h := List.all_eq_true.mp l3_retsNil _ (walk_retS _ hw)
  match vs, h with
  | [], _ => rfl

/-! ## The layers' states -/

/-- The words iteration `j`'s call of layer `L` passes. -/
noncomputable def slArgsD (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j : ℕ) (L : Sphincs.Layer) :
    List E :=
  Sig.slArgs rd.read (D.pk j) (D.msg j) (D.sig j) (l3σ rd j nrs Y cv X nrx tb bb (D.slot j) Sig.sphSigner)
    (l3σ rd j nrs Y cv X nrx tb bb (D.slot j) Sig.sphBb) L

/-- **A call's names' words at its honest valuation** are the layer's honest names'. -/
theorem slHon_rho (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j : ℕ) (L : Sphincs.Layer) :
    ∀ x ∈ Sig.slKNames, Sig.slMap.rho (slHon D rd j L.val) x = Sig.slhRho rd.read (D.pk j) (D.msg j) (D.sig j) L
      ((slArgsD D rd j L).getD 0 0) ((slArgsD D rd j L).getD 1 0) ((slArgsD D rd j L).getD 2 0)
      ((slArgsD D rd j L).getD 3 0) ((slArgsD D rd j L).getD 4 0) x :=
  fun _ hx => rho_slSig hx

theorem verify_j (D : RawSData nrs Y X nrx cv tb bb Lin) {j : ℕ} (hj : j < nrs) :
    Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 (D.pk j) (D.msg j) (D.sig j)) = true :=
  (Sig.sphincs_verifyFields_iff _ _ _).mpr ((Sig.sphincs_verify_iff _ _ _).mp (D.verify j hj))

/-- **A call's honest names carry its layer's data.** -/
theorem slHon_kd (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) {j : ℕ} (hj : j < nrs) (L : Sphincs.Layer) :
    Sig.SpLayerKD (Sig.slMap.rho (slHon D rd j L.val)) (D.pk j).publicSeed L (Sig.slhT (D.pk j) (D.msg j) (D.sig j) L)
      (Sig.slhLf (D.pk j) (D.msg j) (D.sig j) L) ((Sig.slhLf (D.pk j) (D.msg j) (D.sig j) L).val / 256)
      (Sig.slhVin (D.pk j) (D.msg j) (D.sig j) L.val) (Sig.slhCtr (D.sig j) L) (Sig.slhVals (D.sig j) L) :=
  (Sig.sl_kdA (read := rd.read) (p := l3σ rd j nrs Y cv X nrx tb bb (D.slot j) Sig.sphSigner)
    (bb := l3σ rd j nrs Y cv X nrx tb bb (D.slot j) Sig.sphBb) (verify_j D hj) L).congr (slHon_rho D rd j L)

theorem slHon_win (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) {j : ℕ} (hj : j < nrs) (L : Sphincs.Layer) :
    Sig.xWin (Sig.slMap.rho (slHon D rd j L.val)) 0 < 256 := by
  have h := (slHon_kd D rd hj L).leaf
  omega

/-- **Layers `0` and `1` return what the next layer signs.** -/
theorem slRet_next (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) {j : ℕ} (hj : j < nrs) {L : Sphincs.Layer}
    (hL : L.val < 2) :
    outputValue (slRet D j L (slHon D rd j L.val)) = Sig.slhVin (D.pk j) (D.msg j) (D.sig j) (L.val + 1) :=
  Sig.sl_outNext (slHon_rho D rd j L) (slHon_kd D rd hj L).leaf (slHon_win D rd hj L) hL

/-- **Layer `2` returns `shLv`.** -/
theorem slRet_top (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) {j : ℕ} (hj : j < nrs) :
    outputValue (slRet D j lyr2 (slHon D rd j lyr2.val)) = Sig.shLv (D.pk j) (D.msg j) (D.sig j) :=
  Sig.sl_outTop (verify_j D hj) (slHon_rho D rd j lyr2) (slHon_kd D rd hj lyr2).leaf (slHon_win D rd hj lyr2) rfl

/-! ## The calls -/

theorem shSecs_eq (sig : Sphincs.SignatureFields) (ch : ℕ) : Sig.shSecs sig ch = Sig.v18 (shSecD sig ch) := by
  unfold Sig.shSecs shSecD
  by_cases h : ch < Sphincs.forsTreeCount <;> simp only [h, ↓reduceDIte]

theorem shFsib_eq (sig : Sphincs.SignatureFields) (ch z : ℕ) : Sig.shFsib sig ch z = Sig.v18 (shFsibD sig ch z) := by
  unfold Sig.shFsib shFsibD
  by_cases h : ch < Sphincs.forsTreeCount ∧ z < Sphincs.forsTreeHeight <;> simp only [h, and_self, ↓reduceDIte]

theorem slhVals_eq (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) (i : ℕ) :
    Sig.slhVals sig L i = Sig.v18 (slChainD sig L i) := by
  unfold Sig.slhVals slChainD
  by_cases h : i < 72 <;> simp only [h, ↓reduceDIte]

/-- **Iteration `j`'s call of layer `L` is decorated** by `slDec`, from its incoming token's state of the value layer
`L` signs, its caller's states passing that state and taking the returned one. -/
theorem sl_kspec (D : RawSData nrs Y X nrx cv tb bb Lin) {rd : Reader} {j : ℕ} (hj : j < nrs) (L : Sphincs.Layer)
    {k : Tree} {args rets : List E} (hv : k.Valid coreProgram rd args rets) (hn : k.name = fn_idx% «sp_layer»)
    (hk : SlT D rd j L.val k) {Sin : KeccakState}
    (hin : outputValue Sin = Sig.slhVin (D.pk j) (D.msg j) (D.sig j) L.val) (H : K → KeccakState)
    {ins outs : ℕ → KeccakState} (hins : ins 4 = Sin) (houts : outs 0 = slRet D j L k.val) :
    k.KSpec coreProgram guestTk H (slDec D j L Sin k) ins outs := by
  cases k with
  | phantom => exact hv.elim
  | node f σ b kk =>
    simp only [Tree.name] at hn
    subst hn
    have hσ : σ = slHon D rd j L.val := (Tree.every_node.mp hk.2).1
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
    have hfn : fn = fn% «sp_layer» := Option.some.inj (hf.symm.trans find_sp_layer')
    subst hfn
    have hKD : Sig.SpLayerKD (Sig.slMap.rho σ) (D.pk j).publicSeed L (Sig.slhT (D.pk j) (D.msg j) (D.sig j) L)
        (Sig.slhLf (D.pk j) (D.msg j) (D.sig j) L) ((Sig.slhLf (D.pk j) (D.msg j) (D.sig j) L).val / 256)
        (Sig.slhVin (D.pk j) (D.msg j) (D.sig j) L.val) (Sig.slhCtr (D.sig j) L) (Sig.slhVals (D.sig j) L) := by
      rw [hσ]; exact slHon_kd D rd hj L
    have hN := sp_layer_knode (sib := Sig.slhSib (D.sig j) L) (Sin := Sin) hKD hin (eC := ctrCells (D.sig j) L)
      (eV := fun i => Prover.valueCells (slChainD (D.sig j) L i))
      (eS := fun r => Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) L r))
      (hintedValue_ctr _ _) (fun i _ => by rw [hintedValue_v18, slhVals_eq]) (fun r _ => hintedValue_v18 _)
    have hA := walk_atomsAll (σ := σ) sl_copies
    rw [hw] at hA
    have hcl : calls es = [] := by
      have hl := Lift.walk_leafOk (σ := σ) _ sl_leaf
      rw [hw] at hl
      exact Lift.calls_nil_of_leafOk hl
    rw [hcl] at hkv
    obtain rfl : kk = [] := by
      match kk, hkv with
      | [], _ => rfl
      | _ :: _, h => exact h.elim
    rw [slDec, Tree.KSpec]
    refine ⟨hN, fn% «sp_layer», es, vs, find_sp_layer', hw, fun i p hp ht => ?_, fun i p hp ht => ?_,
      fun x y hx ht => ?_, fun x p off hx ht => ?_, by rw [hcl, Tree.KSpecKids]; trivial⟩
    · -- the incoming token, parameter `4`
      have hi : i < (fn% «sp_layer»).params.length := (List.getElem?_eq_some_iff.mp hp).1
      have hpg : ∀ d, (fn% «sp_layer»).params.getD i d = p := fun d => by
        rw [List.getD_eq_getElem?_getD, hp]; rfl
      have h4 := List.all_eq_true.mp sl_params_tk i (List.mem_range.mpr hi)
      rw [hpg, ht] at h4
      have hi4 : i = 4 := by simpa using h4
      subst hi4
      have hP := sl_p4
      simp only [Bool.and_eq_true] at hP
      rw [hins, ← hpg default]
      unfold slSpD slSp
      rw [Tm.eqb_sound hP.2]
      rfl
    · -- the returned token, the window's node `8`
      obtain ⟨t, b', rfl, -, hb, hth⟩ := sl_vs hw
      rcases i with _ | _ | i
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        rw [houts]
        unfold slSpD slSp
        rw [hth]
        rfl
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hp
        subst hp
        rw [hb] at ht
        cases ht
      · simp at hp
    · have h := hA _ hx
      simp only [slCopyB, ht, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
      unfold slSpD slSp
      rw [Tm.eqb_sound h.1]
    · have h := hA _ hx
      simp [slCopyB, ht] at h

/-- `spAt` of a value within the list. -/
theorem spAt_of_lt {sp : V → KeccakState} {vs : List V} {i : ℕ} (h : i < vs.length) :
    spAt sp vs i = sp (vs.getD i (.n 0)) := by
  rw [spAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h]
  rfl

theorem l3_tokTerm {l : ℕ} (hl : l < 3) :
    Sig.sphMap.h (.n (l3RetIdx.getD l (0, 0)).1) = .v (.t l) ∧
      Sig.sphMap.h ((l3ArgsOf l).getD 4 (.n 0)) = (Sig.spLayerArgs l).getD 4 (.v (.fk 0)) := by
  have h := List.all_eq_true.mp l3_tokTerms l (List.mem_range.mpr hl)
  simp only [Bool.and_eq_true] at h
  exact ⟨Tm.eqb_sound h.1, Tm.eqb_sound h.2⟩

/-- **Call `l`'s incoming token's state** under its caller's states: its fifth argument's. -/
theorem l3_ins (D : RawSData nrs Y X nrx cv tb bb Lin) (j : ℕ) (σ : Val) (S0 S1 Sl : KeccakState) {l : ℕ}
    (hl : l < 3) : spAt (sphSpD D j σ S0 S1 Sl) (l3CallOf l).args 4 =
      Sig.sphS (D.pk j).publicSeed (Sig.shIdx (D.pk j) (D.msg j) (D.sig j)) (Sig.shSecs (D.sig j))
        (Sig.shFsib (D.sig j)) (Sig.sphMap.rho σ) S0 S1 Sl (Sig.shV (D.sig j) 8)
        ((Sig.spLayerArgs l).getD 4 (.v (.fk 0))) := by
  rw [spAt_of_lt (by simp [l3CallOf, l3ArgsOf_length l hl]), l3CallOf, List.getD_append _ _ _ _
    (by rw [l3ArgsOf_length l hl]; omega)]
  unfold sphSpD sphSp
  rw [(l3_tokTerm hl).2]

theorem l3_outs (D : RawSData nrs Y X nrx cv tb bb Lin) (j : ℕ) (σ : Val) (S0 S1 Sl : KeccakState) {l : ℕ}
    (hl : l < 3) : spAt (sphSpD D j σ S0 S1 Sl) (l3CallOf l).rets 0 =
      if l = 0 then S0 else if l = 1 then S1 else Sl := by
  rw [spAt_of_lt (by simp [l3CallOf])]
  unfold sphSpD sphSp
  rw [show (l3CallOf l).rets.getD 0 (.n 0) = .n (l3RetIdx.getD l (0, 0)).1 from rfl, (l3_tokTerm hl).1]
  rfl

/-! ## The tree -/

/-- **Iteration `j`'s node is decorated** by `sNode`, its tail by `dt` when entered. -/
theorem sph_kspecN (D : RawSData nrs Y X nrx cv tb bb Lin) {rd : Reader} {j : ℕ} {Tt : Tree → Prop} {dt : KDec}
    {t : Tree} {args rets : List E} (hv : t.Valid coreProgram rd args rets) (hN : SphN D rd j Tt t)
    (htail : ∀ {a r : List E}, j + 1 < nrs → (kid3 t).Valid coreProgram rd a r → Tt (kid3 t) →
      ∀ H ins outs, (kid3 t).KSpec coreProgram guestTk H dt ins outs)
    (H : K → KeccakState) (ins outs : ℕ → KeccakState) : t.KSpec coreProgram guestTk H (sNode D j dt t) ins outs := by
  obtain ⟨hj, ⟨es1, ct, -, hw, hcalls, -⟩, k0, k1, k2, kt, rfl, h0, h1, h2, h3⟩ := hN
  obtain ⟨fn, hf, -, es, vs, hw', -, -, hkv⟩ := hv
  have hfn : fn = fn% «main_loop3» := Option.some.inj (hf.symm.trans find_loop3')
  subst hfn
  rw [hw] at hw'
  cases hw'
  rw [hcalls] at hkv
  obtain ⟨hn0, hv0, hn1, hv1, hn2, hv2, -, hvt, -⟩ := hkv
  simp only [show (l3CallOf 0).taken = true from rfl, show (l3CallOf 1).taken = true from rfl,
    show (l3CallOf 2).taken = true from rfl, ↓reduceIte] at hv0 hv1 hv2
  have hvj := verify_j D hj
  have hval : ∀ (l : ℕ) (k : Tree) {a r : List E}, k.Valid coreProgram rd a r → SlT D rd j l k →
      k.val = slHon D rd j l := by
    intro l k a r hv hk
    cases k with
    | phantom => exact hv.elim
    | node => exact (Tree.every_node.mp hk.2).1
  have e0 := hval 0 k0 hv0 h0
  have e1 := hval 1 k1 hv1 h1
  have e2 := hval 2 k2 hv2 h2
  set σ := l3Hon D rd j with hσ
  have hρ : ∀ x ∈ Sig.sphKNames, Sig.sphMap.rho σ x = l3Rho D rd j x := fun x hx => rho_sphPatch hx
  have hKD : Sig.SphKD (Sig.sphMap.rho σ) (D.pk j).publicSeed (Sig.shIdx (D.pk j) (D.msg j) (D.sig j))
      (Sig.shSecs (D.sig j)) (Sig.shFsib (D.sig j)) (Sig.shLv (D.pk j) (D.msg j) (D.sig j)) (Sig.shV (D.sig j) 8)
      (Sig.shV (D.sig j) 9) := (Sig.sph_kd hvj).congr hρ
  have hN := main_loop3_knode (S0 := slRet D j lyr0 k0.val) (S1 := slRet D j lyr1 k1.val)
    (Sl := slRet D j lyr2 k2.val) hKD
    (by rw [e2]; exact slRet_top D rd hj) (eSec := fun ch => Prover.valueCells (shSecD (D.sig j) ch))
    (eF := fun ch z => Prover.valueCells (shFsibD (D.sig j) ch z))
    (e0 := Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) 2 8))
    (e1 := Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) 2 9))
    (fun ch _ => by rw [hintedValue_v18, shSecs_eq]) (fun ch _ z _ => by rw [hintedValue_v18, shFsib_eq])
    (hintedValue_v18 _) (hintedValue_v18 _)
  have hA := walk_atomsAll (σ := σ) l3_noTokCL
  rw [hw] at hA
  rw [sNode, Tree.KSpec]
  refine ⟨hN, fn% «main_loop3», _, [], find_loop3', hw, fun i p hp ht => ?_, fun i p hp => by simp at hp,
    fun x y hx ht => ?_, fun x p off hx ht => ?_, ?_⟩
  · have := List.all_eq_true.mp l3_params_tk p (List.mem_of_getElem? hp)
    rw [ht] at this
    cases this
  · have := hA _ hx
    simp [tokCLB, ht] at this
  · have := hA _ hx
    simp [tokCLB, ht] at this
  · rw [hcalls]
    simp only [Tree.KSpecKids]
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun htk => ?_, trivial⟩
    · refine sl_kspec D hj lyr0 hv0 hn0 h0 ?_ H (l3_ins D j σ _ _ _ (by decide)) (l3_outs D j σ _ _ _ (by decide))
      exact Sig.sph_keyOut hvj hρ
    · refine sl_kspec D hj lyr1 hv1 hn1 h1 ?_ H (l3_ins D j σ _ _ _ (by decide)) (l3_outs D j σ _ _ _ (by decide))
      rw [e0]; exact slRet_next D rd hj (L := lyr0) (by decide)
    · refine sl_kspec D hj lyr2 hv2 hn2 h2 ?_ H (l3_ins D j σ _ _ _ (by decide)) (l3_outs D j σ _ _ _ (by decide))
      rw [e1]; exact slRet_next D rd hj (L := lyr1) (by decide)
    · have hn : j + 1 < nrs := of_decide_eq_true htk
      simp only [decide_eq_true hn, ↓reduceIte] at hvt
      exact htail hn hvt (h3 hn) H _ _

/-- **`main_loop3`'s honest tree from iteration `j` is decorated** by `sDec`. -/
theorem sph_kspec (D : RawSData nrs Y X nrx cv tb bb Lin) {rd : Reader} :
    ∀ (n j : ℕ) (t : Tree) {args rets : List E}, t.Valid coreProgram rd args rets → SphT D rd n j t →
      ∀ H ins outs, t.KSpec coreProgram guestTk H (sDec D n j t) ins outs
  | 0, _, _, _, _, hv, hT => sph_kspecN D hv hT fun _ _ h => h.elim
  | n + 1, j, _, _, _, hv, hT => sph_kspecN D hv hT fun _ hv' ht => sph_kspec D n (j + 1) _ hv' ht

/-- **A valid honest tree of `main_loop3` is `KO`**, decorated by `sDec`. -/
theorem sph_ko (D : RawSData nrs Y X nrx cv tb bb Lin) {rd : Reader} {n j : ℕ} {t : Tree} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hT : SphT D rd n j t) : KO t := by
  have hn : t.name = fn_idx% «main_loop3» := by
    cases n <;> (obtain ⟨-, -, _, _, _, _, rfl, -⟩ := hT; rfl)
  refine ⟨⟨fun _ => none, fun _ h => by simp at h, fun H _ => ⟨sDec D n j t, sph_kspec D n j t hv hT H⟩⟩,
    Tree.TokCover.of_noLoad l3_cover l3_sub l3_noLoad hv ⟨idx% «main_loop3», List.mem_cons_self, by
      rw [coreProgram_length]; decide, hn⟩⟩

end
end LeanVM.Guest.B1.Main
