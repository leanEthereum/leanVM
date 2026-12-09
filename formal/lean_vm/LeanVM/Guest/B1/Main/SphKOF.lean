/-
  LeanVM.Guest.B1.Main.SphKOF

  `main_loop3`'s honest trees `KOF`: decorated by `sDec`, their free `KECCAK`s after their hints, their filled entries
  the raw leanSPHINCS signatures' hints, stream by stream; `main`'s goal for `main_loop3` in that form.
-/

module

public import LeanVM.Guest.B1.Main.SphFills
public import LeanVM.Guest.B1.Main.MainKOF
public import LeanVM.Guest.B1.Sig.SphincsFree
import LeanVM.Guest.B1.Main.MainLoop3E
import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.ValRef
import Mathlib.Data.List.GetD

/-!
# `main_loop3`'s trees, `KOF`

`sl_kidF`, `sph_fillsN`, `sph_fillsT`: a call's node has its free `KECCAK`s after their hints and fills into
`slFillPops`; iteration `j`'s node into `sphIterFills D rd j`, then its tail's; the tree from iteration `j` into
`sphIterFills` of its iterations. `sph_iterSame`: `sphIterFills D rd j` and iteration `j`'s hints (`l3Hints`) agree
stream by stream: the witness entries as `sph_sameStreams` says, the hinted values' entries in turn (`sph_freeHints`).
`sph_exact`: every node exact. `sph_kof`: a valid honest tree from iteration `0` is `KOF`. `mainGoalsRKF_l4`:
`MainGoalsRR.l4` at `withExact.withKOF`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.EndExec LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef CompleteAtDTBR Returns)

@[expose] public section

variable {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout}

/-- The node predicate of `FillsTo`. -/
abbrev FAdj : FnId → Val → (V → KeccakState) → List (List E) → Prop := fun f σ _ fe => FreeAdj coreProgram f σ fe

/-! ## The calls -/

/-- A call of `sp_layer` sets up no call. -/
theorem sl_calls {σ : Val} {es : List Ev} {vs : List V} (hw : walk σ (fn% «sp_layer»).body = .ret es vs) :
    calls es = [] := by
  have hl := Lift.walk_leafOk (σ := σ) _ sl_leaf
  rw [hw] at hl
  exact Lift.calls_nil_of_leafOk hl

/-- **Iteration `j`'s call of layer `L`**: its free `KECCAK`s after their hints, its fills `slFillPops`. -/
theorem sl_kidF (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) {j : ℕ} (L : Sphincs.Layer) {k : Tree}
    {args rets : List E} (hv : k.Valid coreProgram rd args rets) (hn : k.name = fn_idx% «sp_layer»)
    (hk : SlT D rd j L.val k) (Sin : KeccakState) :
    k.EveryD FAdj (slDec D j L Sin k) ∧ k.fills coreProgram rd (slDec D j L Sin k) = slFillPops D rd j L := by
  cases k with
  | phantom => exact hv.elim
  | node f σ b kk =>
    simp only [Tree.name] at hn
    subst hn
    have hσ : σ = slHon D rd j L.val := (Tree.every_node.mp hk.2).1
    subst hσ
    obtain ⟨fn, hf, -, es, vs, hw, -, -, hkv⟩ := hv
    have hfn : fn = fn% «sp_layer» := Option.some.inj (hf.symm.trans find_sp_layer')
    subst hfn
    have hcl := sl_calls hw
    rw [hcl] at hkv
    obtain rfl : kk = [] := by
      match kk, hkv with
      | [], _ => rfl
      | _ :: _, h => exact h.elim
    have hp : evPops rd (slHon D rd j L.val) es = Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) L.val := by
      have h := hk.1
      rw [Tree.pops_node hf hw, Tree.popsKids, splice_nil_of_calls _ hcl] at h
      exact h
    obtain ⟨hA, -, hF⟩ := sl_fillsOwn D rd j L hw hp
    refine ⟨?_, ?_⟩
    · rw [slDec, Tree.EveryD]
      refine ⟨?_, by rw [Tree.EveryDKids]; trivial⟩
      show FreeAdjL _ 0 _
      rw [events_node hf hw]
      exact hA
    · rw [slDec, Tree.fills, Tree.marksE, LeanVM.Guest.Memory.events_node (bufs := b) (kids := []) hf hw]
      exact hF _ 0

/-! ## An iteration -/

/-- **Iteration `j`'s filled entries**: its own before its calls, its calls', its own after them. -/
noncomputable def sphIterFills (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j : ℕ) : List Pop :=
  l3OF0 D j ++ (slFillPops D rd j lyr0 ++ (slFillPops D rd j lyr1 ++ (slFillPops D rd j lyr2 ++ l3OF1 D j)))

/-- The self-call's event, entered or skipped as its call says. -/
theorem tail_event {ct : Ev} {c : Call} (h : calls [ct] = [c]) :
    (c.taken = true ∧ ct = .call c.f c.args c.rets) ∨ (c.taken = false ∧ ct = .skip c.f c.args) := by
  cases ct with
  | call f a r =>
    have h' : (⟨f, a, r, true⟩ : Call) = c := List.head_eq_of_cons_eq h
    subst h'
    exact .inl ⟨rfl, rfl⟩
  | skip f a =>
    have h' : (⟨f, a, [], false⟩ : Call) = c := List.head_eq_of_cons_eq h
    subst h'
    exact .inr ⟨rfl, rfl⟩
  | atom => cases h
  | inK => cases h

/-- **Iteration `j`'s node**: its free `KECCAK`s after their hints, its fills `sphIterFills` then its tail's `F`
when entered. -/
theorem sph_fillsN (D : RawSData nrs Y X nrx cv tb bb Lin) {rd : Reader} {j : ℕ} {Tt : Tree → Prop} {dt : KDec}
    {t : Tree} {args rets : List E} (hv : t.Valid coreProgram rd args rets) (hN : SphN D rd j Tt t) (F : List Pop)
    (htail : ∀ {a r : List E}, j + 1 < nrs → (kid3 t).Valid coreProgram rd a r → Tt (kid3 t) →
      (kid3 t).EveryD FAdj dt ∧ (kid3 t).fills coreProgram rd dt = F) :
    t.EveryD FAdj (sNode D j dt t) ∧
      t.fills coreProgram rd (sNode D j dt t) = sphIterFills D rd j ++ if j + 1 < nrs then F else [] := by
  obtain ⟨hj, ⟨es1, ct, hw1, hw, hcalls, hsp⟩, k0, k1, k2, kt, rfl, h0, h1, h2, h3⟩ := hN
  obtain ⟨fn, hf, -, es, vs, hw', -, -, hkv⟩ := hv
  have hfn : fn = fn% «main_loop3» := Option.some.inj (hf.symm.trans find_loop3')
  subst hfn
  rw [hw] at hw'
  cases hw'
  rw [hcalls] at hkv
  obtain ⟨hn0, hv0, hn1, hv1, hn2, hv2, -, hvt, -⟩ := hkv
  simp only [show (l3CallOf 0).taken = true from rfl, show (l3CallOf 1).taken = true from rfl,
    show (l3CallOf 2).taken = true from rfl, ↓reduceIte] at hv0 hv1 hv2
  obtain ⟨hA, hF⟩ := l3_fillsOwn D rd hj hw1 hsp
  have hk0 := sl_kidF D rd lyr0 hv0 hn0 h0 (Sig.spKeyState (Sig.sphMap.rho (l3Hon D rd j)) 4)
  have hk1 := sl_kidF D rd lyr1 hv1 hn1 h1 (slRet D j lyr0 k0.val)
  have hk2 := sl_kidF D rd lyr2 hv2 hn2 h2 (slRet D j lyr1 k1.val)
  have hcl1 : calls es1 = [l3CallOf 0, l3CallOf 1, l3CallOf 2] := by
    rw [calls_topOkC _ l3_topOk hw1, l3_calls]
  have hct : calls [ct] = [⟨fn_idx% «main_loop3», l3CallArgs, [], decide (j + 1 < nrs)⟩] := by
    rw [calls_append', hcl1] at hcalls
    exact List.append_cancel_left (as := [l3CallOf 0, l3CallOf 1, l3CallOf 2]) hcalls
  have hT : ∀ e ∈ [Ev.inK (.n (val% «main_loop3» "s5#2")), ct], ∀ a, e ≠ .atom a := by
    intro e he a
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact fun h => by cases h
    · rcases tail_event hct with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact fun h => by cases h
  refine ⟨?_, ?_⟩
  · rw [sNode, Tree.EveryD]
    refine ⟨?_, ?_⟩
    · show FreeAdjL _ 0 _
      rw [events_node hf hw]
      exact hA _ hT
    · simp only [Tree.EveryDKids]
      refine ⟨hk0.1, hk1.1, hk2.1, ?_, trivial⟩
      by_cases hn : j + 1 < nrs
      · have hvt' : kt.Valid coreProgram rd (l3CallArgs.map (l3Hon D rd j)) ([].map (l3Hon D rd j)) := by
          simpa [hn] using hvt
        exact (htail hn hvt' (h3 hn)).1
      · have hvt' : (∃ f σ', kt = .phantom f σ') ∧ Phantom coreProgram kt (l3CallArgs.map (l3Hon D rd j)) := by
          simpa [hn] using hvt
        obtain ⟨⟨f', σ', rfl⟩, -⟩ := hvt'
        trivial
  · rw [sNode, Tree.fills, Tree.marksE, LeanVM.Guest.Memory.events_node (bufs := []) (kids := [k0, k1, k2, kt]) hf hw,
      evMEL_append (B := [.inK _, ct]) (by
      rcases tail_event hct with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl), List.filterMap_append, hF, hcl1]
    have e0 : ((Tree.marksEKids coreProgram rd [k0, k1, k2, kt] [slDec D j lyr0 (Sig.spKeyState
        (Sig.sphMap.rho (l3Hon D rd j)) 4) k0, slDec D j lyr1 (slRet D j lyr0 k0.val) k1,
        slDec D j lyr2 (slRet D j lyr1 k1.val) k2, dt]).getD 0 []).filterMap MarkE.fill =
        slFillPops D rd j lyr0 := hk0.2
    have e1 : ((Tree.marksEKids coreProgram rd [k0, k1, k2, kt] [slDec D j lyr0 (Sig.spKeyState
        (Sig.sphMap.rho (l3Hon D rd j)) 4) k0, slDec D j lyr1 (slRet D j lyr0 k0.val) k1,
        slDec D j lyr2 (slRet D j lyr1 k1.val) k2, dt]).getD 1 []).filterMap MarkE.fill =
        slFillPops D rd j lyr1 := hk1.2
    have e2 : ((Tree.marksEKids coreProgram rd [k0, k1, k2, kt] [slDec D j lyr0 (Sig.spKeyState
        (Sig.sphMap.rho (l3Hon D rd j)) 4) k0, slDec D j lyr1 (slRet D j lyr0 k0.val) k1,
        slDec D j lyr2 (slRet D j lyr1 k1.val) k2, dt]).getD 2 []).filterMap MarkE.fill =
        slFillPops D rd j lyr2 := hk2.2
    rw [e0, e1, e2]
    rcases tail_event hct with ⟨htk, rfl⟩ | ⟨htk, rfl⟩
    · have hn : j + 1 < nrs := of_decide_eq_true htk
      have hvt' : kt.Valid coreProgram rd (l3CallArgs.map (l3Hon D rd j)) ([].map (l3Hon D rd j)) := by
        simpa [hn] using hvt
      simp only [hn, ↓reduceIte]
      rw [← (htail hn hvt' (h3 hn)).2]
      simp only [evMEL, evME, List.length_cons, List.length_nil, List.nil_append, List.append_nil, sphIterFills,
        List.append_assoc]
      rfl
    · have hn : ¬ j + 1 < nrs := fun h => by simp [h] at htk
      simp only [hn, ↓reduceIte]
      simp only [evMEL, evME, List.append_nil, List.filterMap_nil, sphIterFills]

/-! ## The tree -/

/-- **`main_loop3`'s honest tree from iteration `j`**: its free `KECCAK`s after their hints, its fills its
iterations'. -/
theorem sph_fillsT (D : RawSData nrs Y X nrx cv tb bb Lin) {rd : Reader} : ∀ (n j : ℕ) (t : Tree) {args rets : List E},
    j + n < nrs → t.Valid coreProgram rd args rets → SphT D rd n j t →
      t.EveryD FAdj (sDec D n j t) ∧
        t.fills coreProgram rd (sDec D n j t) = (List.range' j (n + 1)).flatMap (sphIterFills D rd)
  | 0, j, t, _, _, _, hv, hT => by
    have hN : SphN D rd j (fun _ => False) t := hT
    have hno : ¬ j + 1 < nrs := by
      obtain ⟨_, _, _, _, _, _, _, _, h⟩ := hN.2.2
      exact h
    obtain ⟨h1, h2⟩ := sph_fillsN D hv hN [] fun _ _ h => h.elim
    refine ⟨h1, ?_⟩
    show t.fills coreProgram rd (sNode D j KDec.none t) = _
    rw [h2, show (0 : ℕ) + 1 = 1 from rfl, List.range'_one, List.flatMap_singleton]
    simp only [hno, ↓reduceIte, List.append_nil]
  | n + 1, j, t, _, _, hjn, hv, hT => by
    have hN : SphN D rd j (SphT D rd n (j + 1)) t := hT
    obtain ⟨h1, h2⟩ := sph_fillsN D hv hN ((List.range' (j + 1) (n + 1)).flatMap (sphIterFills D rd))
      fun _ hv' ht => sph_fillsT D n (j + 1) _ (by omega) hv' ht
    refine ⟨h1, ?_⟩
    show t.fills coreProgram rd (sNode D j (sDec D n (j + 1) (kid3 t)) t) = _
    rw [h2]
    simp only [show j + 1 < nrs by omega, ↓reduceIte]
    conv_rhs => rw [List.range'_succ, List.flatMap_cons]

/-! ## Against the hints -/

/-- Iteration `j`'s hints: its raw index, its signature's (`sphincsHints`). -/
noncomputable def l3Hints (D : RawSData nrs Y X nrx cv tb bb Lin) (j : ℕ) : List Pop :=
  ("sp_raw_index", [gen ^ D.slot j]) :: Prover.sphincsHints (D.pk j) (D.msg j) (D.sig j)

theorem filter_keep_nil {l : List Pop} (h : ∀ p ∈ l, Sig.spFreeStreams.contains p.1 = true) :
    l.filter (fun p => !Sig.spFreeStreams.contains p.1) = [] :=
  List.filter_eq_nil_iff.mpr fun p hp => by rw [h p hp]; decide

theorem filter_keep_self {l : List Pop} (h : ∀ p ∈ l, Sig.spFreeStreams.contains p.1 = false) :
    l.filter (fun p => !Sig.spFreeStreams.contains p.1) = l :=
  List.filter_eq_self.mpr fun p hp => by rw [h p hp]; rfl

theorem filter_free_nil {l : List Pop} (h : ∀ p ∈ l, Sig.spFreeStreams.contains p.1 = false) :
    l.filter (fun p => Sig.spFreeStreams.contains p.1) = [] :=
  List.filter_eq_nil_iff.mpr fun p hp => by rw [h p hp]; decide

theorem filter_free_self {l : List Pop} (h : ∀ p ∈ l, Sig.spFreeStreams.contains p.1 = true) :
    l.filter (fun p => Sig.spFreeStreams.contains p.1) = l :=
  List.filter_eq_self.mpr fun p hp => h p hp

/-- Lists agreeing stream by stream agree on the streams of a part. -/
theorem sameStreams_filterS {a b : List Pop} (r : String → Bool) (h : SameStreams a b) :
    SameStreams (a.filter fun p => r p.1) (b.filter fun p => r p.1) := by
  intro s
  have e : ∀ l : List Pop, (l.filter fun p => r p.1).filter (·.1 == s) =
      if r s then l.filter (·.1 == s) else [] := by
    intro l
    rw [List.filter_filter]
    split
    · next hs => exact List.filter_congr fun p _ => by by_cases e : p.1 = s <;> simp_all
    · next hs => exact List.filter_eq_nil_iff.mpr fun p _ => by by_cases e : p.1 = s <;> simp_all
  rw [e, e]
  split
  · exact h s
  · trivial

theorem range_map_fin {α : Type} {n : ℕ} (f : ℕ → α) (g : Fin n → α) (h : ∀ i : Fin n, f i.val = g i) :
    (List.range n).map f = (List.finRange n).map g := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  exact List.map_congr_left fun i _ => h i

theorem range_flatMap_fin {α : Type} {n : ℕ} (f : ℕ → List α) (g : Fin n → List α) (h : ∀ i : Fin n, f i.val = g i) :
    (List.range n).flatMap f = (List.finRange n).flatMap g := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  exact List.flatMap_congr fun i _ => h i

/-- The FORS trees' filled entries are their pushes. -/
theorem forsF_eq (sig : Sphincs.SignatureFields) :
    ((List.range Sig.spTrees).flatMap fun ch => ("sp_fors", Prover.valueCells (shSecD sig ch)) ::
      (List.range Sig.spHeight).map fun z => ("sp_fors", Prover.valueCells (shFsibD sig ch z))) = Sig.forsH sig := by
  refine range_flatMap_fin _ _ fun c => ?_
  have hc : c.val < Sphincs.forsTreeCount := c.isLt
  rw [List.cons.injEq]
  refine ⟨by simp only [shSecD, hc, ↓reduceDIte]; rfl, range_map_fin _ _ fun z => ?_⟩
  have hz : z.val < Sphincs.forsTreeHeight := z.isLt
  simp only [shFsibD, hc, hz, and_self, ↓reduceDIte]
  rfl

theorem layerPath_lt (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) {z : ℕ} (h : z < Sphincs.layerHeight L) :
    Sphincs.Verification.layerPath sig L z = (sig.layers L).authenticationPath ⟨z, h⟩ := by
  unfold Sphincs.Verification.layerPath
  simp only [h, ↓reduceDIte]

/-- A layer's chains' filled entries match their pushes. -/
theorem chainsF_match (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j : ℕ) (L : Sphincs.Layer) :
    PopsMatch ((List.range 72).map fun i => ("wots_chain",
        if decide (Sig.xDigit (Sig.slMap.rho (slHon D rd j L.val)) i < 3) then
          Prover.valueCells (slChainD (D.sig j) L i) else []))
      ((List.finRange Sphincs.chainCount).map fun i =>
        ("wots_chain", Prover.valueCells (((D.sig j).layers L).chainValues i))) := by
  rw [← range_map_fin (fun i => ("wots_chain", Prover.valueCells (slChainD (D.sig j) L i))) _ fun i => by
    have hi : i.val < 72 := i.isLt
    simp only [slChainD, hi, ↓reduceDIte]]
  refine popsMatch_map fun i _ => ?_
  split
  · exact .inl rfl
  · exact .inr ⟨rfl, rfl, Sig.valueCells_length _⟩

/-- A layer's eight siblings' filled entries are its pushes at layers `0`, `1`. -/
theorem sibsF_eq (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) (hL : Sphincs.layerHeight L = 8) :
    ((List.range 8).map fun r => ("sp_sib", Prover.valueCells (Sphincs.Verification.layerPath sig L r))) =
      (List.finRange (Sphincs.layerHeight L)).map fun z =>
        ("sp_sib", Prover.valueCells ((sig.layers L).authenticationPath z)) := by
  rw [← range_map_fin (fun r => ("sp_sib", Prover.valueCells (Sphincs.Verification.layerPath sig L r))) _
    fun z => by rw [layerPath_lt sig L z.isLt], hL]

/-- **The witness entries of an iteration's fills and of its pops**, at their shapes: the same, the hinted values'
dropped. -/
theorem keep_iter {raw roots junk c0 c1 c2 z0 z1 z2 s8 s9 : Pop}
    {pre F w0 w1 w2 ch0 ch1 ch2 sb0 sb1 sb2 R q0 q1 q2 y0 y1 y2 S2 : List Pop}
    (hraw : Sig.spFreeStreams.contains raw.1 = false) (hroots : Sig.spFreeStreams.contains roots.1 = false)
    (hjunk : Sig.spFreeStreams.contains junk.1 = false)
    (hc0 : Sig.spFreeStreams.contains c0.1 = true) (hc1 : Sig.spFreeStreams.contains c1.1 = true)
    (hc2 : Sig.spFreeStreams.contains c2.1 = true) (hz0 : Sig.spFreeStreams.contains z0.1 = true)
    (hz1 : Sig.spFreeStreams.contains z1.1 = true) (hz2 : Sig.spFreeStreams.contains z2.1 = true)
    (hs8 : Sig.spFreeStreams.contains s8.1 = true) (hs9 : Sig.spFreeStreams.contains s9.1 = true)
    (hn : ∀ l ∈ [pre, w0, w1, w2], ∀ p ∈ l, Sig.spFreeStreams.contains p.1 = false)
    (hf : ∀ l ∈ [F, ch0, ch1, ch2, sb0, sb1, sb2, R, q0, q1, q2, y0, y1, y2, S2], ∀ p ∈ l,
      Sig.spFreeStreams.contains p.1 = true) :
    (((raw :: pre) ++ (roots :: F)) ++ (((c0 :: w0) ++ ch0 ++ sb0) ++ (((c1 :: w1) ++ ch1 ++ sb1) ++
      (((c2 :: w2) ++ ch2 ++ sb2) ++ [s8, s9, junk])))).filter (fun p => !Sig.spFreeStreams.contains p.1) =
    (raw :: (pre ++ (roots :: (R ++ (((z0 :: w0) ++ q0 ++ y0) ++ (((z1 :: w1) ++ q1 ++ y1) ++
      (((z2 :: w2) ++ q2 ++ y2) ++ (S2 ++ [junk])))))))).filter (fun p => !Sig.spFreeStreams.contains p.1) := by
  have kn : ∀ l ∈ [F, ch0, ch1, ch2, sb0, sb1, sb2, R, q0, q1, q2, y0, y1, y2, S2],
      l.filter (fun p => !Sig.spFreeStreams.contains p.1) = [] := fun l hl => filter_keep_nil (hf l hl)
  have ks : ∀ l ∈ [pre, w0, w1, w2], l.filter (fun p => !Sig.spFreeStreams.contains p.1) = l :=
    fun l hl => filter_keep_self (hn l hl)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at kn ks
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15⟩ := kn
  obtain ⟨s1, s2, s3, s4⟩ := ks
  simp only [List.filter_append, List.filter_cons, List.filter_nil, hraw, hroots, hjunk, hc0, hc1, hc2, hz0, hz1, hz2,
    hs8, hs9, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, k1, k2, k3, k4, k5, k6, k7, k8, k9,
    k10, k11, k12, k13, k14, k15, s1, s2, s3, s4, List.nil_append, List.append_assoc, List.cons_append]

/-- **Iteration `j`'s filled entries and hints agree stream by stream.** -/
theorem sph_iterSame (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) {j : ℕ} (hj : j < nrs) :
    SameStreams (sphIterFills D rd j) (l3Hints D j) := by
  have hv := verify_j D hj
  -- the streams of the entries
  have c_raw : Sig.spFreeStreams.contains "sp_raw_index" = false := by decide
  have c_roots : Sig.spFreeStreams.contains "sp_roots" = false := by decide
  have c_junk : Sig.spFreeStreams.contains "sp_junk" = false := by decide
  have c_ctr : Sig.spFreeStreams.contains "sp_ctr" = true := by decide
  have c_sib : Sig.spFreeStreams.contains "sp_sib" = true := by decide
  have hpreS : ∀ p ∈ Sig.spPrePops (D.pk j) (D.msg j) (D.sig j), Sig.spFreeStreams.contains p.1 = false := by
    intro p hp
    simp only [Sig.spPrePops, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hwitS : ∀ l, ∀ p ∈ Sig.spLayerWit (D.pk j) (D.msg j) (D.sig j) l, Sig.spFreeStreams.contains p.1 = false := by
    intro l p hp
    simp only [Sig.spLayerWit, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  have hforsS : ∀ p ∈ ((List.range Sig.spTrees).flatMap fun ch =>
      ("sp_fors", Prover.valueCells (shSecD (D.sig j) ch)) ::
        (List.range Sig.spHeight).map fun z => ("sp_fors", Prover.valueCells (shFsibD (D.sig j) ch z))),
      Sig.spFreeStreams.contains p.1 = true := by
    intro p hp
    obtain ⟨ch, -, hc⟩ := List.mem_flatMap.mp hp
    rcases List.mem_cons.mp hc with rfl | hz
    · rfl
    · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hz; rfl
  have hchS : ∀ L, ∀ p ∈ ((List.range 72).map fun i => ("wots_chain",
      if decide (Sig.xDigit (Sig.slMap.rho (slHon D rd j L.val)) i < 3) then
        Prover.valueCells (slChainD (D.sig j) L i) else [])), Sig.spFreeStreams.contains p.1 = true := by
    intro L p hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp; rfl
  have hsibS : ∀ L, ∀ p ∈ ((List.range 8).map fun r =>
      ("sp_sib", Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) L r))),
      Sig.spFreeStreams.contains p.1 = true := by
    intro L p hp
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp; rfl
  have hrepS : ∀ (n : ℕ) (q : Pop), Sig.spFreeStreams.contains q.1 = true →
      ∀ p ∈ List.replicate n q, Sig.spFreeStreams.contains p.1 = true := by
    intro n q hq p hp
    rw [List.eq_of_mem_replicate hp]; exact hq
  refine Sig.sameStreams_of_split Sig.spFreeStreams ?_ ?_
  · -- the witness entries
    have e1 : (sphIterFills D rd j).filter (fun p => !Sig.spFreeStreams.contains p.1) =
        (("sp_raw_index", [gen ^ D.slot j]) :: Sig.spSegPops (D.pk j) (D.msg j) (D.sig j)).filter
          (fun p => !Sig.spFreeStreams.contains p.1) := by
      refine keep_iter c_raw c_roots c_junk c_ctr c_ctr c_ctr rfl rfl rfl c_sib c_sib ?_ ?_
      · intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact hpreS
        all_goals exact hwitS _
      · intro l hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hforsS
        · exact hchS _
        · exact hchS _
        · exact hchS _
        · exact hsibS _
        · exact hsibS _
        · exact hsibS _
        · exact hrepS _ ("sp_fors", []) rfl
        · exact hrepS _ ("wots_chain", []) rfl
        · exact hrepS _ ("wots_chain", []) rfl
        · exact hrepS _ ("wots_chain", []) rfl
        · exact hrepS _ ("sp_sib", []) c_sib
        · exact hrepS _ ("sp_sib", []) c_sib
        · exact hrepS _ ("sp_sib", []) c_sib
        · exact hrepS _ ("sp_sib", []) c_sib
    rw [e1]
    exact sameStreams_filterS (fun s => !Sig.spFreeStreams.contains s)
      ((SameStreams.refl [("sp_raw_index", [gen ^ D.slot j])]).append (Sig.sph_sameStreams hv))
  · -- the hinted values' entries
    have e1 : (sphIterFills D rd j).filter (fun p => Sig.spFreeStreams.contains p.1) =
        ((List.range Sig.spTrees).flatMap fun ch => ("sp_fors", Prover.valueCells (shSecD (D.sig j) ch)) ::
          (List.range Sig.spHeight).map fun z => ("sp_fors", Prover.valueCells (shFsibD (D.sig j) ch z))) ++
        ((("sp_ctr", ctrCells (D.sig j) lyr0) :: (((List.range 72).map fun i => ("wots_chain",
          if decide (Sig.xDigit (Sig.slMap.rho (slHon D rd j lyr0.val)) i < 3) then
            Prover.valueCells (slChainD (D.sig j) lyr0 i) else [])) ++ (List.range 8).map fun r =>
              ("sp_sib", Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) lyr0 r)))) ++
        ((("sp_ctr", ctrCells (D.sig j) lyr1) :: (((List.range 72).map fun i => ("wots_chain",
          if decide (Sig.xDigit (Sig.slMap.rho (slHon D rd j lyr1.val)) i < 3) then
            Prover.valueCells (slChainD (D.sig j) lyr1 i) else [])) ++ (List.range 8).map fun r =>
              ("sp_sib", Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) lyr1 r)))) ++
        ((("sp_ctr", ctrCells (D.sig j) lyr2) :: (((List.range 72).map fun i => ("wots_chain",
          if decide (Sig.xDigit (Sig.slMap.rho (slHon D rd j lyr2.val)) i < 3) then
            Prover.valueCells (slChainD (D.sig j) lyr2 i) else [])) ++ (List.range 8).map fun r =>
              ("sp_sib", Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) lyr2 r)))) ++
        [("sp_sib", Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) 2 8)),
          ("sp_sib", Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) 2 9))]))) := by
      simp only [sphIterFills, l3OF0, slFillPops, l3OF1, Sig.spRootsPop, Sig.spJunkPop, List.filter_append,
        List.filter_cons, List.filter_nil, c_raw, c_roots, c_junk, c_ctr, c_sib, ↓reduceIte, Bool.false_eq_true,
        filter_free_nil hpreS, filter_free_nil (hwitS _), filter_free_self hforsS, filter_free_self (hchS _),
        filter_free_self (hsibS _), List.nil_append, List.append_assoc, List.cons_append]
    have e2 : (l3Hints D j).filter (fun p => Sig.spFreeStreams.contains p.1) =
        Sig.forsH (D.sig j) ++ (Sig.layerF (D.sig j) lyr0 ++ (Sig.layerF (D.sig j) lyr1 ++
          (Sig.layerF (D.sig j) lyr2 ++ []))) := by
      rw [l3Hints, List.filter_cons, c_raw, Sig.sph_freeHints]
      rfl
    rw [e1, e2, forsF_eq]
    refine (PopsMatch.append (PopsMatch.refl _) ?_).sameStreams
    have hsib01 : ∀ L : Sphincs.Layer, Sphincs.layerHeight L = 8 → PopsMatch
        ((("sp_ctr", ctrCells (D.sig j) L) :: (((List.range 72).map fun i => ("wots_chain",
          if decide (Sig.xDigit (Sig.slMap.rho (slHon D rd j L.val)) i < 3) then
            Prover.valueCells (slChainD (D.sig j) L i) else [])) ++ (List.range 8).map fun r =>
              ("sp_sib", Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) L r)))))
        (Sig.layerF (D.sig j) L) := by
      intro L hL
      refine ⟨.inl rfl, ?_⟩
      rw [sibsF_eq _ L hL]
      exact PopsMatch.append (chainsF_match D rd j L) (PopsMatch.refl _)
    refine PopsMatch.append (hsib01 lyr0 rfl) (PopsMatch.append (hsib01 lyr1 rfl) ?_)
    rw [List.append_nil, List.cons_append, List.append_assoc, Sig.layerF]
    refine ⟨.inl rfl, PopsMatch.append (chainsF_match D rd j lyr2) ?_⟩
    rw [← range_map_fin (fun r => ("sp_sib", Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) lyr2 r))) _
      fun z => by rw [layerPath_lt _ _ z.isLt]]
    rw [show Sphincs.layerHeight lyr2 = 8 + 1 + 1 from rfl, List.range_succ, List.range_succ, List.map_append,
      List.map_append, List.append_assoc]
    exact PopsMatch.refl _

/-! ## Exactness -/

theorem sl_exactK {rd : Reader} {k : Tree} {args rets : List E} (hv : k.Valid coreProgram rd args rets)
    (hn : k.name = fn_idx% «sp_layer») : k.Every (ExactAt coreProgram rd) := by
  cases k with
  | phantom => exact hv.elim
  | node f σ b kk =>
    simp only [Tree.name] at hn
    subst hn
    obtain ⟨fn, hf, -, es, vs, hw, -, hes, hkv⟩ := hv
    have hfn : fn = fn% «sp_layer» := Option.some.inj (hf.symm.trans find_sp_layer')
    subst hfn
    rw [sl_calls hw] at hkv
    obtain rfl : kk = [] := by
      match kk, hkv with
      | [], _ => rfl
      | _ :: _, h => exact h.elim
    exact Tree.every_node.mpr ⟨sp_layer_exactAt hw hes, by rw [Tree.EveryKids]; trivial⟩

/-- **Every node of `main_loop3`'s honest tree is exact.** -/
theorem sph_exact (D : RawSData nrs Y X nrx cv tb bb Lin) {rd : Reader} : ∀ (n j : ℕ) (t : Tree) {args rets : List E},
    t.Valid coreProgram rd args rets → SphT D rd n j t → t.Every (ExactAt coreProgram rd)
  | n, j, t, _, _, hv, hT => by
    have hN : SphN D rd j (match n with | 0 => fun _ => False | n + 1 => SphT D rd n (j + 1)) t := by
      cases n <;> exact hT
    obtain ⟨-, ⟨es1, ct, -, hw, hcalls, -⟩, k0, k1, k2, kt, rfl, -, -, -, h3⟩ := hN
    obtain ⟨fn, hf, -, es, vs, hw', -, hes, hkv⟩ := hv
    have hfn : fn = fn% «main_loop3» := Option.some.inj (hf.symm.trans find_loop3')
    subst hfn
    rw [hw] at hw'
    cases hw'
    rw [hcalls] at hkv
    obtain ⟨hn0, hv0, hn1, hv1, hn2, hv2, -, hvt, -⟩ := hkv
    simp only [show (l3CallOf 0).taken = true from rfl, show (l3CallOf 1).taken = true from rfl,
      show (l3CallOf 2).taken = true from rfl, ↓reduceIte] at hv0 hv1 hv2
    refine Tree.every_node.mpr ⟨main_loop3_exactAt hw hes, ?_⟩
    simp only [Tree.EveryKids]
    refine ⟨sl_exactK hv0 hn0, sl_exactK hv1 hn1, sl_exactK hv2 hn2, ?_, trivial⟩
    by_cases htk : decide (j + 1 < nrs) = true
    · have hn : j + 1 < nrs := of_decide_eq_true htk
      simp only [htk, ↓reduceIte] at hvt
      cases n with
      | zero => exact (h3 hn).elim
      | succ n => exact sph_exact D n (j + 1) kt hvt (h3 hn)
    · simp only [htk, Bool.false_eq_true, ↓reduceIte] at hvt
      obtain ⟨⟨f', σ', rfl⟩, -⟩ := hvt
      exact Tree.every_phantom

/-! ## `KOF` -/

/-- **A valid honest tree of `main_loop3` from iteration `0` is `KOF`** with any entries its iterations' hints match,
stream by stream. -/
theorem sph_kof (D : RawSData nrs Y X nrx cv tb bb Lin) {rd : Reader} {t : Tree} {args rets : List E} {L : List Pop}
    (hpos : 0 < nrs) (hv : t.Valid coreProgram rd args rets) (hT : SphT D rd (nrs - 1) 0 t)
    (hL : SameStreams ((List.range' 0 nrs).flatMap (l3Hints D)) L) : KOF rd L t := by
  obtain ⟨hE, hF⟩ := sph_fillsT D (nrs - 1) 0 t (by omega) hv hT
  rw [show nrs - 1 + 1 = nrs by omega] at hF
  refine ⟨⟨fun _ => none, fun _ h => by simp at h, fun H _ => ⟨sDec D (nrs - 1) 0 t, sph_kspec D _ _ t hv hT H, hE,
    ?_⟩⟩, (sph_ko D hv hT).2⟩
  rw [hF]
  exact (sameStreams_flatMap fun i hi => sph_iterSame D rd (by simp at hi; omega)).trans hL

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- **The raw leanSPHINCS signatures' hints, iteration by iteration**, are `main_loop3`'s segment of the honest
pushes, stream by stream. -/
theorem rawS_hints_sameStreams (fs : FnId → ℕ) (fp : ℕ) (hn : NodeRelation bytecode iv s w)
    (d0 : LeanSphincsClaim × Sphincs.Signature) :
    SameStreams ((List.range' 0 (hRawS s w).length).flatMap (l3Hints (rawSD fs fp hn d0))) (sRawSeg s w) := by
  have hlen := plan_raw_length s.claims.sphincs (w.sphincsSignatures.map (·.1.toClaim))
    (w.children.map (·.statement.claims.sphincs))
  rw [List.length_map] at hlen
  unfold sRawSeg
  rw [flatMap_range_getD _ _ d0 0 _ (show w.sphincsSignatures.length ≤ (sPlan s w).directSlots.length from hlen.ge),
    ← List.range_eq_range']
  refine sameStreams_flatMap fun i hi => ?_
  have hi : i < (hRawS s w).length := List.mem_range.mp hi
  have e : gen ^ (rawSD fs fp hn d0).slot i = Hints.count ((sPlan s w).directSlots.getD i 0) := by
    show gen ^ (slotsOf (sPlan s w)).getD i 0 = _
    rw [rawSD_slot hi, gen_pow_count']
  rw [l3Hints, e]
  exact SameStreams.refl _

/-- **`MainGoalsRR.l4` at `withExact.withKOF`**, `q` popping the raw leanSPHINCS signatures' entries: every node
exact, the tree `KOF` with `main_loop3`'s segment of the honest pushes. -/
theorem mainGoalsRKF_l4 (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SB SK : FnId → ℕ}
    {Bv : ℕ → ℕ} {Pvs : ℕ → Tree → Prop} {q : MainPops} {L2 : List Pop} (hS : MainStaticsMain fs SB SK)
    (hq : ∀ rd, q.p3 rd = sRawPops s w) : (hm fs fp iv s w).nrs ≠ 0 →
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop3» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).a119] (Returns [])
      ((mainPredsHP fs SB SK Bv Pvs iv s w q).withExact.withKOF L2 (sRawSeg s w)).P3
      ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3») := fun h0 => by
  have hpos : 0 < (hRawS s w).length := Nat.pos_of_ne_zero h0
  exact (mainGoalL4T hn hl hS.l4 h0).monoValid fun rd t _ _ hv h =>
    ⟨⟨h.1.trans (by rw [hq, sRawPops_eq ((hRawS s w)[0]'hpos)]; rfl), sph_exact _ _ _ t hv h.2⟩,
      sph_kof _ hpos hv h.2 (rawS_hints_sameStreams fs fp hn _)⟩

end
end LeanVM.Guest.B1.Main
