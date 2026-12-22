/-
  LeanVM.Guest.B1.Main.RawAtSP

  `main_loop3` (leanSPHINCS) placed with its pops: each iteration its raw index, then its
  signature's check's entries (`Sig.spSegPops`), its three calls of `sp_layer` placed with theirs.
-/

module

public import LeanVM.Guest.B1.Main.MainPushes
public import LeanVM.Guest.B1.Main.RelAtInE
public import LeanVM.Guest.B1.Sig.SphincsHonestEnd
public import LeanVM.Guest.B1.Sig.SphincsHonestLayer
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Lift.Loop3Loads
public import LeanVM.Guest.Budget.BoundedR
public import LeanVM.Guest.Memory.LoopPre
public import LeanVM.Guest.B1.Main.IterK
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.Digest.CoverComplete
import LeanVM.Guest.B1.Digest.LoopComplete
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.B1.Main.CompleteP
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD
import LeanVM.Guest.Value.Bits

/-!
# `main_loop3`, placed with its pops

`main_loop3`'s body is its prelude (`l3PreT`: the slot hinted and range-checked, the cover word,
the signer `ls_table · g^(5s)`), the leanSPHINCS check inline (`Sig.sphSeg`), its epilogue
(`l3PostA`, then the self-call `l3Call`). An iteration (`rawS_stepPQ`) starts from `l3σ`, every
value outside the check; the check's completeness (`Sig.verify_lean_sphincs_complete`, the call
relation reading `sp_layer` as `Sig.spLayerR`) changes only its own values, `sphLo ..< sphHi`, and
pops `Sig.sphSegPops` with its three calls' entries spliced in; the calls are `sp_layer`'s at the
honest words (`Sig.sph_seg_calls`), each popping its layer's `Sig.spLayerPops`.

* `spLayer_relAtInPE`: an honest call of `sp_layer`, placed, popping its layer's entries
  (`Sig.sp_layer_honest`);
* `rawS_stepPQ`, `rawS_loopPQ`, `rawS_loopP`: an iteration, the loop from `g^j`, every node
  satisfying `Q`; `rawS_completeAtB`: `main_loop3` within its static bound;
* `rawS_pops_sameStreams`: the loop's entries are the honest pushes' raw leanSPHINCS segment.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef CompleteAtDTB CompleteAtDTBR Returns completeAtDTBR_of_relAtInP_on)
open LeanVM.Guest.B1.Digest
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Da (limb0_gen_pow_mul)
open LeanVM.Guest.Ref (Tm)

@[expose] public section

/-- A self-call's entries: its tail's. -/
theorem splicePops_callIf {rd : Reader} {σ : Val} (c : V) (f : FnId) (args : List V) (k : List Pop) :
    SplicePops rd σ [.callIf c f args] [k] k := by
  refine ⟨[.inK c, if σ c = 0 then .skip f args else .call f args []], ?_, ?_, ?_⟩
  · simp [walk, walk1, Out.seq, Out.pre]
  · split <;> rfl
  · split <;> simp [splice]

/-! ## `main_loop3`'s statements -/

theorem find_loop3' : coreProgram.find? fn_idx% «main_loop3» = some fn% «main_loop3» :=
  coreProgram_find?_at (j := idx% «main_loop3») rfl

theorem find_sp_layer' : coreProgram.find? fn_idx% «sp_layer» = some fn% «sp_layer» :=
  coreProgram_find?_at (j := idx% «sp_layer») rfl

/-- A loop helper's call from `g^i` to `g^e`, `i < e < 2^64 - 1`, satisfies `LoopPre`. -/
theorem loopPre_pow {i e : ℕ} (hie : i < e) (he : e < 2 ^ 64 - 1) (rest : List E) :
    LoopPre (gen ^ i :: gen ^ e :: rest) :=
  ⟨i, e, by simp [gen_pow_eq_ofK], by simp [gen_pow_eq_ofK], hie, he⟩

theorem l3_params : (fn% «main_loop3»).params = (List.range 7).map V.n := by native_decide

theorem main_loop3_loop : coreProgram.loop fn_idx% «main_loop3» = true := by native_decide

/-- `main_loop3`'s prelude: the slot hinted, range-checked below the region, `cover[g^s]` the
counter, the signer `ls_table · g^(5s)`. -/
def l3PreT : List Stmt := [
  .atom (.hint (.witness "sp_raw_index" (.stack [.n (val% «main_loop3» "off_hint")]))),
  .atom (.const (.n (val% «main_loop3» "s1#0")) (word 9223372036854775821 0)),
  .atom (.mul (.n (val% «main_loop3» "s1#1")) (.n (val% «main_loop3» "lean_sphincs_slots_g"))
    (.n (val% «main_loop3» "s1#0"))),
  .atom (.rangeCheck (.n (val% «main_loop3» "off_hint")) (.n (val% «main_loop3» "s1#2"))
    (.n (val% «main_loop3» "s1#3")) (.n (val% «main_loop3» "s1#4")) (.n (val% «main_loop3» "s1#1"))),
  .atom (.mul (.n (val% «main_loop3» "s2#0")) (.n (val% «main_loop3» "n_raw_x_g")) (.n (val% «main_loop3» "xj"))),
  .atom (.mul (.n (val% «main_loop3» "s2#1")) (.n (val% «main_loop3» "sp_cover")) (.n (val% «main_loop3» "off_hint"))),
  .atom (.load (.n (val% «main_loop3» "s2#0")) (.n (val% «main_loop3» "s2#1")) 0),
  .atom (.mul (.n (val% «main_loop3» "s3#0")) (.n (val% «main_loop3» "off_hint")) (.n (val% «main_loop3» "off_hint"))),
  .atom (.mul (.n (val% «main_loop3» "s3#1")) (.n (val% «main_loop3» "s3#0")) (.n (val% «main_loop3» "s3#0"))),
  .atom (.mul (.n (val% «main_loop3» "s3#2")) (.n (val% «main_loop3» "s3#1")) (.n (val% «main_loop3» "off_hint"))),
  .atom (.mul (.n (val% «main_loop3» "s3#3")) (.n (val% «main_loop3» "lean_sphincs_table"))
    (.n (val% «main_loop3» "s3#2")))]

/-- `main_loop3`'s epilogue before its self-call: the next counter and the guard. -/
def l3PostA : List Stmt := [
  .atom (.const (.n (val% «main_loop3» "s5#0")) (word 2 0)),
  .atom (.mul (.n (val% «main_loop3» "s5#1")) (.n (val% «main_loop3» "xj")) (.n (val% «main_loop3» "s5#0"))),
  .atom (.add (.n (val% «main_loop3» "s5#2")) (.n (val% «main_loop3» "s5#1")) (.n (val% «main_loop3» "bound"))),
  .atom (.const (.n (val% «main_loop3» "s5#3")) (word 2 0)),
  .atom (.mul (.n (val% «main_loop3» "s5#4")) (.n (val% «main_loop3» "xj")) (.n (val% «main_loop3» "s5#3")))]

/-- The self-call's arguments. -/
def l3CallArgs : List V :=
  [.n (val% «main_loop3» "s5#4"), .n (val% «main_loop3» "bound"), .n (val% «main_loop3» "lean_sphincs_slots_g"),
    .n (val% «main_loop3» "sp_cover"), .n (val% «main_loop3» "n_raw_x_g"), .n (val% «main_loop3» "lean_sphincs_table"),
    .n (val% «main_loop3» "tabs")]

/-- `main_loop3`'s self-call. -/
def l3Call : Stmt := .callIf (.n (val% «main_loop3» "s5#2")) fn_idx% «main_loop3» l3CallArgs

theorem l3Pre_eq : l3Pre = l3PreT := by kernel_rfl

theorem l3Post_eq : l3Post = l3PostA ++ [l3Call, .ret []] := by kernel_rfl

theorem l3Seg_eq : l3Seg = Sig.sphSeg := by kernel_rfl

theorem l3_body : (fn% «main_loop3»).body = (l3PreT ++ Sig.sphSeg ++ l3PostA) ++ [l3Call, .ret []] := by
  rw [loop3_split, l3Pre_eq, l3Post_eq, l3Seg_eq]
  simp only [List.append_assoc]

/-! ## `sp_layer`, placed -/

/-- **`Q` at `main_loop3`'s valuations** whose body holds. -/
def SphHonestQ (rd : Reader) (Q : FnId → Val → Prop) : Prop :=
  ∀ σ es vs, walk σ (fn% «main_loop3»).body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) → Q fn_idx% «main_loop3» σ

/-- **`Q` at `sp_layer`'s valuations** whose body holds. -/
def SpLayerHonestQ (rd : Reader) (Q : FnId → Val → Prop) : Prop :=
  ∀ σ es vs, walk σ (fn% «sp_layer»).body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) → Q fn_idx% «sp_layer» σ

/-- **An honest call of `sp_layer`, placed, popping its layer's entries**, every node satisfying `Q`: at a
signing layer `l < 3` of a verifying signature, on the window table at `g^tb` (its first `256` words in
`R`), the claim at `p`. -/
theorem spLayer_relAtInPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) {rd : Reader} {Q : FnId → Val → Prop}
    (hm : Sig.MemOK rd 256) {tb : ℕ} {p : E} (hbb : Sig.ByteBits rd (gen ^ tb)) {pk : Sphincs.PublicKey}
    {m : HashSig.Message} {sig : Sphincs.Signature} (hv : Sphincs.OverPermutation.verifyWithKeccak pk m sig = true) {l : ℕ}
    (hl : l < 3) (hqs : SpLayerHonestQ rd Q) {R : ℕ → Prop} (hR : ∀ v < 256, R (tb + v)) (fp : ℕ) :
    RelAtInPE coreProgram fs cert rd Q R (fun _ => False) fp (fs fn_idx% «sp_layer») fn_idx% «sp_layer»
      ((Sig.spLayerArgs l).map (Tm.eval (Sig.sphHonest pk m sig rd (gen ^ tb) p)))
      [Sig.sphHonest pk m sig rd (gen ^ tb) p (.leaf l 0), Sig.sphHonest pk m sig rd (gen ^ tb) p (.leaf l 1)]
      (Sig.spLayerPops pk m sig l) := by
  obtain ⟨σ, hp, hb, es, vs, hw, hc, hpo, hld⟩ :=
    Sig.sp_layer_honest (C := fun _ _ _ => True) (p := p) hm hbb hv hl
  replace hp : (fn% «sp_layer»).params.map σ = _ := hp
  replace hb : Stmt.HoldsList (fun _ _ _ => True) rd σ (fn% «sp_layer»).body False _ := hb
  replace hw : walk σ (fn% «sp_layer»).body = .ret es vs := hw
  have hf := find_sp_layer'
  have hwf := coreProgram_wf _ (List.mem_of_find?_eq_some hf)
  have hpure0 := raw4_pure _ (by simp) _ hf
  have hqs' := hqs σ es vs
  generalize fn% «sp_layer» = fn at hf hwf hpure0 hb hw hp hqs'
  have hsat := walk_sat (P := coreProgram) fn.body hwf hb
  rw [hw] at hsat
  have hpure := walk_pure (σ := σ) fn.body hpure0
  rw [hw] at hpure
  have hal : allocs σ es = [] := allocs_pure hpure
  have hes : ∀ e ∈ es, e.Holds rd σ := fun e he => (hsat.1 e he).1
  have h := relAtInPE_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd) (Q := Q)
    coreProgram_wf (R := R) (D := fun _ => False) (Dk := fun _ => False) (fp := fp) (N := 0) (pss := [])
    (ps := Sig.spLayerPops pk m sig l) hf (Or.inr hc) hp hw hsat.2 hes
    (by rw [allocDsts_pure hpure, hal]; rfl) (fun q hq => by rw [addrs_pure hpure] at hq; simp at hq)
    (by rw [hc]; exact ⟨rfl, fun _ h => h⟩) (fun A hA => ?_) (fun _ h => h.elim)
    (by rw [splice_nil_of_calls es hc]; exact hpo) (hqs' hw hes)
  · rw [hal, List.sum_nil, Nat.add_zero, Nat.add_zero] at h; exact h
  · obtain ⟨v, hv', rfl⟩ := hld A hA
    exact ⟨tb + v, by rw [limb0_gen_pow_mul], Or.inr (Or.inl (hR v hv'))⟩

/-- A call whose function, words and taking are an honest call's satisfies `KidsFromInPE`'s step. -/
theorem call_relAtInPE {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader} {σ : Val} {Q : FnId → Val → Prop}
    {R D : ℕ → Prop} {b n : ℕ} {f : FnId} {A Rs : List E} {ps : List Pop} {c : Call}
    (hc : (c.f, c.args.map σ, c.rets.map σ, c.taken) = (f, A, Rs, true))
    (h : RelAtInPE coreProgram fs cert rd Q R D b n f A Rs ps) :
    (if c.taken then RelAtInPE coreProgram fs cert rd Q R D b n c.f (c.args.map σ) (c.rets.map σ) ps
      else n = fs (tailKey c.f) ∧ ps = []) := by
  simp only [Prod.mk.injEq] at hc
  obtain ⟨h1, h2, h3, h4⟩ := hc
  simp only [h4, ↓reduceIte, h1, h2, h3]
  exact h

/-! ## An iteration -/

/-- The arguments `main` passes `main_loop3` at the counter `g^j`. -/
def l3ArgsAt (j nrs Y cv X nrx tb bb : ℕ) : List E :=
  [gen ^ j, gen ^ nrs, gen ^ Y, gen ^ (cv + X), gen ^ nrx, gen ^ tb, gen ^ bb]

/-- `main_loop3`'s valuation at the counter `g^j`, outside the check (`sphLo ..< sphHi`): its
parameters, its prelude's values, its epilogue's. -/
noncomputable def l3σ (rd : Reader) (j nrs Y cv X nrx tb bb s : ℕ) : Val := fun v =>
  if v.idx < 7 then (l3ArgsAt j nrs Y cv X nrx tb bb).getD v.idx 0
  else if v.idx < Sig.sphLo then
    [gen ^ s, ginvW, gen ^ Y * ginvW, gen ^ (Y - 1 - s), (rd (addressOfIndex s)).getD 0,
      (rd (addressOfIndex (Y - 1 - s))).getD 0, gen ^ nrx * gen ^ j, gen ^ (cv + X) * gen ^ s,
      gen ^ s * gen ^ s, gen ^ s * gen ^ s * (gen ^ s * gen ^ s), gen ^ s * gen ^ s * (gen ^ s * gen ^ s) * gen ^ s,
      gen ^ tb * (gen ^ s * gen ^ s * (gen ^ s * gen ^ s) * gen ^ s)].getD (v.idx - 7) 0
  else if Sig.sphHi ≤ v.idx then
    [word 2 0, gen ^ j * word 2 0, gen ^ j * word 2 0 + gen ^ nrs, word 2 0,
      gen ^ j * word 2 0].getD (v.idx - Sig.sphHi) 0
  else 0

/-- The values of a block lie off the check's, `sphLo ..< sphHi`. -/
def offSeg3 (ss : List Stmt) : Bool :=
  (Stmt.valsList ss).all fun v => decide (v.idx < Sig.sphLo) || decide (Sig.sphHi ≤ v.idx)

/-- **Iteration `j`'s entries**: its raw index, then its signature's check's. -/
noncomputable def l3Pops {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout} (D : RawSData nrs Y X nrx cv tb bb Lin) (j : ℕ) : List Pop :=
  ("sp_raw_index", [gen ^ D.slot j]) :: Sig.sphSegPops (D.pk j) (D.msg j) (D.sig j)

/-- `main_loop3`'s prelude holds at `l3σ`: the slot's range check, the cover word. -/
theorem l3Pre_holds {C : CallRel} {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout}
    (D : RawSData nrs Y X nrx cv tb bb Lin) (hY : Y ≤ 2 ^ 23) {rd : Reader} (hl : LowDef 23 rd)
    (hL : MemL rd Lin) {j : ℕ} (hj : j < nrs) {next : Prop} (hn : next) :
    Stmt.HoldsList C rd (l3σ rd j nrs Y cv X nrx tb bb (D.slot j)) l3PreT next (fun rs => rs = []) := by
  have hs := D.slot_lt j hj
  simp only [l3PreT, Stmt.HoldsList, Stmt.Holds, Atom.Holds, l3σ, l3ArgsAt, Sig.sphLo]
  simp only [Nat.reduceLT, Nat.reduceSub, ite_false, ite_true, List.getD_cons_zero, List.getD_cons_succ,
    true_and]
  refine ⟨⟨low_read hl (by omega), ?_, low_read hl (by omega)⟩, ?_, hn⟩
  · rw [gen_pow_mul_ginv (by omega), ← pow_add]; congr 1; omega
  · rw [show gen ^ (cv + X) * gen ^ D.slot j = gen ^ cv * gen ^ (X + D.slot j) by
        rw [← pow_add, ← pow_add, Nat.add_assoc],
      show gen ^ nrx * gen ^ j = gen ^ (nrx + j) by rw [← pow_add], loadHolds_mul_gen_pow, Nat.add_zero]
    exact D.cover rd hl hL j hj

/-- `main_loop3`'s epilogue holds at `l3σ`, the self-call's next iteration in `C`. -/
theorem l3Post_holds {C : CallRel} {rd : Reader} {j nrs Y cv X nrx tb bb s : ℕ} (hnrs : nrs < 2 ^ 34)
    (hj : j < nrs) (hnext : j + 1 < nrs → C fn_idx% «main_loop3» (l3ArgsAt (j + 1) nrs Y cv X nrx tb bb) []) :
    Stmt.HoldsList C rd (l3σ rd j nrs Y cv X nrx tb bb s) (l3PostA ++ [l3Call, .ret []]) False
      (fun rs => rs = []) := by
  simp only [l3PostA, l3Call, l3CallArgs, List.cons_append, List.nil_append, Stmt.HoldsList, Stmt.Holds,
    Atom.Holds, List.map_cons, List.map_nil, l3σ, l3ArgsAt, Sig.sphLo, Sig.sphHi]
  simp only [Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, ite_false, ite_true,
    List.getD_cons_zero, List.getD_cons_succ, le_refl, true_and, and_true]
  refine ⟨by rw [word_gen, gen_pow_mul_gen]; exact gen_pow_add_isInK _ _, fun hne => ?_⟩
  have hne' := of_decide_eq_true ((guard_taken hnrs (by omega)).symm.trans (decide_eq_true hne))
  have := hnext (by omega)
  rw [l3ArgsAt] at this
  rw [word_gen, gen_pow_mul_gen]
  exact this

theorem l3TabPtrs_eq : Lift.l3TabPtrs = Sig.sphTabPtrs := rfl

/-- **One iteration of `main_loop3`, placed, with its pops, every node satisfying `Q`**: its raw
index and its check's, its three calls of `sp_layer`, then its tail's `pt` (`[]` after the last). -/
theorem rawS_stepPQ (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Q : Reader → FnId → Val → Prop}
    {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout} (D : RawSData nrs Y X nrx cv tb bb Lin) (hY : Y ≤ 2 ^ 23)
    (hnrs : nrs < 2 ^ 34) {rd : Reader} (hl : LowDef 23 rd) (hL : MemL rd Lin)
    (hq : SphHonestQ rd (Q rd)) (hqs : SpLayerHonestQ rd (Q rd)) {j : ℕ} (hj : j < nrs) {fp c Bt m : ℕ}
    {pt : List Pop}
    (htail : if j + 1 < nrs then
        RelAtInCPE coreProgram fs cert rd (Q rd) (RegionL Lin) (RegionL []) (fp + fs fn_idx% «main_loop3»)
          (c + 3 * fs fn_idx% «sp_layer») Bt m fn_idx% «main_loop3» (l3ArgsAt (j + 1) nrs Y cv X nrx tb bb) [] pt
      else Bt = fs (tailKey fn_idx% «main_loop3») ∧ m = 0 ∧ pt = []) :
    RelAtInCPE coreProgram fs cert rd (Q rd) (RegionL Lin) (RegionL []) fp c (fs fn_idx% «main_loop3» + Bt)
      (3 * fs fn_idx% «sp_layer» + m) fn_idx% «main_loop3» (l3ArgsAt j nrs Y cv X nrx tb bb) [] (l3Pops D j ++ pt) := by
  have hs := D.slot_lt j hj
  set s := D.slot j with hsd
  set σ0 := l3σ rd j nrs Y cv X nrx tb bb s with hσ0
  set C' : CallRel := fun f a r => f = fn_idx% «sp_layer» → Sig.spLayerR rd a r with hC'
  have hm : Sig.MemOK rd 256 := fun i hi => hl i (by omega)
  have hv := D.verify j hj
  have hsg : σ0 Sig.sphSigner = gen ^ (tb + claimCells * s) := by
    show gen ^ tb * (gen ^ s * gen ^ s * (gen ^ s * gen ^ s) * gen ^ s) = _
    simp only [← pow_add]
    congr 1; simp only [claimCells]; ring
  have hc : Sig.ClaimAt rd (σ0 Sig.sphSigner)
      (Node.LeanSphincsClaim.toClaim (D.pk j, D.msg j)) := by
    rw [hsg]; exact D.claim rd hl hL j hj
  have hbb : Sig.ByteBits rd (σ0 Sig.sphBb) := D.bytes rd hl hL
  obtain ⟨σ', hext, ⟨hσ', hsplice⟩, hseg⟩ := Sig.verify_lean_sphincs_complete_end (C := C') (σ' := σ0)
    (fun _ _ => ⟨fun h => h rfl, fun h _ => h⟩) hm hbb
    (fun i hi => by rw [← Node.LeanSphincsClaim.toList_toClaim]; exact hc i hi) hv rfl rfl
  have hoff : ∀ ss, offSeg3 ss = true → ∀ v ∈ Stmt.valsList ss, σ0 v = σ' v := by
    intro ss h v hv
    have := List.all_eq_true.mp h v hv
    refine (hext v fun k h1 h2 e => ?_).symm
    subst e
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    simp only [Sig.sphLo, Sig.sphHi] at h1 h2 this
    omega
  have hpar : (fn% «main_loop3»).params.map σ' = l3ArgsAt j nrs Y cv X nrx tb bb := by
    rw [l3_params, List.map_map]
    have e : (List.range 7).map (σ' ∘ V.n) = (List.range 7).map (σ0 ∘ V.n) := List.map_congr_left fun k hk =>
      hext.apply (Or.inl (by simp only [List.mem_range] at hk; simp only [Sig.sphLo]; omega))
    rw [e]
    rfl
  -- the body holds under `C'`
  have hpost := (Sig.holdsList_congr _ (hoff _ (by native_decide)) _ _).mp
    (l3Post_holds (C := C') (rd := rd) (Y := Y) (cv := cv) (X := X) (nrx := nrx) (tb := tb) (bb := bb) (s := s)
      hnrs hj fun _ h => absurd h (by native_decide))
  have hpre := (Sig.holdsList_congr _ (hoff _ (by native_decide)) _ _).mp
    (l3Pre_holds (C := C') D hY hl hL hj
      (next := Stmt.HoldsList C' rd σ' (Sig.sphSeg ++ (l3PostA ++ [l3Call, .ret []])) False (fun rs => rs = []))
      (by rw [holdsList_append]; exact hseg _ _ hpost))
  have hbody : Stmt.HoldsList C' rd σ' (fn% «main_loop3»).body False (fun rs => rs = []) := by
    rw [l3_body, List.append_assoc, List.append_assoc]
    generalize Sig.sphSeg = S at hpre
    rw [holdsList_append]
    exact hpre
  -- the path: the prelude's atoms, the check with its three calls, the epilogue's atoms
  obtain ⟨esP, hwP, hcP, hpP⟩ : FallPops rd σ' l3PreT [("sp_raw_index", [σ' (.n (val% «main_loop3» "off_hint"))])] :=
    ⟨_, rfl, rfl, rfl⟩
  obtain ⟨esQ, hwQ, hcQ, hpQ⟩ : FallPops rd σ' l3PostA [] := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨esS, hwS, hlS, hspS⟩ := hsplice σ' (fun _ _ => rfl)
  have hcs := Sig.sph_seg_calls hσ' rfl hwS
  obtain ⟨c0, c1, c2, hc3⟩ : ∃ c0 c1 c2, calls esS = [c0, c1, c2] := by
    match h : calls esS, hlS with
    | [c0, c1, c2], _ => exact ⟨c0, c1, c2, rfl⟩
  rw [hc3, show List.range 3 = [0, 1, 2] from rfl] at hcs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hcs
  obtain ⟨e0, e1, e2⟩ := hcs
  have hw1 : walk σ' (l3PreT ++ Sig.sphSeg ++ l3PostA) = .fall (esP ++ esS ++ esQ) := by
    rw [walk_append_fall _ (walk_append_fall _ hwP ▸ by rw [hwS]; rfl :
      walk σ' (l3PreT ++ Sig.sphSeg) = .fall (esP ++ esS)), hwQ]
    rfl
  have hc1 : calls (esP ++ esS ++ esQ) = [c0, c1, c2] := by
    rw [calls_append', calls_append', hcP, hc3, hcQ]; rfl
  set ct : Ev := if σ' (.n (val% «main_loop3» "s5#2")) = 0 then .skip fn_idx% «main_loop3» l3CallArgs
    else .call fn_idx% «main_loop3» l3CallArgs [] with hct
  have hw : walk σ' (fn% «main_loop3»).body =
      .ret (esP ++ esS ++ esQ ++ [.inK (.n (val% «main_loop3» "s5#2")), ct]) [] := by
    rw [l3_body, walk_append_fall _ hw1]
    simp [walk, walk1, Out.seq, Out.pre, l3Call, hct]
  have hlok := Lift.loop3_lok
  have hf := find_loop3'
  have hwf := coreProgram_wf _ (List.mem_of_find?_eq_some hf)
  have hpure0 := raw4_pure _ List.mem_cons_self _ hf
  have hq' := hq σ'
  generalize fn% «main_loop3» = fn at hf hwf hpure0 hlok hw hbody hpar hq'
  have hall := Lift.walk_lok Lift.l3Load σ' fn.body hlok
  set es := esP ++ esS ++ esQ ++ [.inK (.n (val% «main_loop3» "s5#2")), ct] with hes
  have hsat := walk_sat (P := coreProgram) fn.body hwf hbody
  rw [hw] at hsat
  have hevs : ∀ e ∈ es, e.Holds rd σ' := fun e he => (hsat.1 e he).1
  have hpure := walk_pure (σ := σ') fn.body hpure0
  rw [hw] at hpure hall
  have hal : allocs σ' es = [] := allocs_pure hpure
  -- values
  have e52 : σ' (.n (val% «main_loop3» "s5#2")) = gen ^ j * word 2 0 + gen ^ nrs := by
    rw [hext.apply (k := val% «main_loop3» "s5#2") (by simp only [Sig.sphHi]; omega)]; rfl
  have htk : decide (σ' (.n (val% «main_loop3» "s5#2")) ≠ 0) = decide (j + 1 < nrs) := by
    rw [e52, guard_taken hnrs (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have hcalls : calls es = [c0, c1, c2] ++
      [⟨fn_idx% «main_loop3», l3CallArgs, [], decide (j + 1 < nrs)⟩] := by
    rw [hes, calls_append', hc1, ← htk, hct]
    by_cases h0 : σ' (.n (val% «main_loop3» "s5#2")) = 0
    · rw [ite_eq_left h0, decide_eq_false (not_not.mpr h0)]; rfl
    · rw [ite_eq_right h0, decide_eq_true h0]; rfl
  have hargs : l3CallArgs.map σ' = l3ArgsAt (j + 1) nrs Y cv X nrx tb bb := by
    have e54 : σ' (.n (val% «main_loop3» "s5#4")) = gen ^ (j + 1) := by
      rw [hext.apply (k := val% «main_loop3» "s5#4") (by simp only [Sig.sphHi]; omega)]
      show gen ^ j * word 2 0 = _
      rw [word_gen, gen_pow_mul_gen]
    have ek : ∀ k < 7, σ' (.n k) = σ0 (.n k) := fun k hk => hext.apply (Or.inl (by simp only [Sig.sphLo]; omega))
    simp only [l3CallArgs, List.map_cons, List.map_nil, e54, ek _ (show val% «main_loop3» "bound" < 7 by native_decide),
      ek _ (show val% «main_loop3» "lean_sphincs_slots_g" < 7 by native_decide),
      ek _ (show val% «main_loop3» "sp_cover" < 7 by native_decide), ek _ (show val% «main_loop3» "n_raw_x_g" < 7 by native_decide),
      ek _ (show val% «main_loop3» "lean_sphincs_table" < 7 by native_decide),
      ek _ (show val% «main_loop3» "tabs" < 7 by native_decide)]
    rfl
  -- the calls of `sp_layer`
  have hlayer : ∀ l < 3, ∀ b, RelAtInPE coreProgram fs cert rd (Q rd) (RegionL Lin) (fun _ => False) b
      (fs fn_idx% «sp_layer») fn_idx% «sp_layer»
      ((Sig.spLayerArgs l).map (Tm.eval (Sig.sphHonest (D.pk j) (D.msg j) (D.sig j) rd (σ0 Sig.sphBb) (σ0 Sig.sphSigner))))
      [Sig.sphHonest (D.pk j) (D.msg j) (D.sig j) rd (σ0 Sig.sphBb) (σ0 Sig.sphSigner) (.leaf l 0),
        Sig.sphHonest (D.pk j) (D.msg j) (D.sig j) rd (σ0 Sig.sphBb) (σ0 Sig.sphSigner) (.leaf l 1)]
      (Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) l) := fun l hl3 b =>
    spLayer_relAtInPE fs cert hm hbb hv hl3 hqs D.regBytes b
  have hps : splice rd σ' es ([Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 0,
      Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 1, Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 2] ++ [pt]) =
      l3Pops D j ++ pt := by
    have e7 : σ' (.n (val% «main_loop3» "off_hint")) = gen ^ D.slot j := by
      rw [hext.apply (k := val% «main_loop3» "off_hint") (by simp only [Sig.sphLo]; omega)]; rfl
    have hsp1 : splice rd σ' (esP ++ esS ++ esQ) [Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 0,
        Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 1, Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 2] =
        [("sp_raw_index", [σ' (.n (val% «main_loop3» "off_hint"))])] ++
          Sig.sphSegPops (D.pk j) (D.msg j) (D.sig j) := by
      have h1 := splice_append (rd := rd) (σ := σ') (esP ++ esS) esQ
        [Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 0, Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 1,
          Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 2] [] (by rw [calls_append', hcP, hc3]; rfl)
      have h2 := splice_append (rd := rd) (σ := σ') esP esS []
        [Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 0, Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 1,
          Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 2] (by rw [hcP]; rfl)
      rw [List.append_nil] at h1
      rw [List.nil_append] at h2
      rw [h1, h2, splice_nil_of_calls _ hcP, splice_nil_of_calls _ hcQ, hpP, hspS, hpQ, List.append_nil]
    rw [hes, splice_append _ _ _ _ (by rw [hc1]; rfl), hsp1, e7]
    have : splice rd σ' [.inK (.n (val% «main_loop3» "s5#2")), ct] [pt] = pt := by
      rw [hct]; split <;> simp [splice]
    rw [this]
    simp [l3Pops]
  have h := relAtInPE_of_walk_loop (P := coreProgram) (fs := fs) (cert := cert) (σ := σ') (rd := rd) (Q := Q rd)
    coreProgram_wf (R := RegionL Lin) (D := RegionL []) (Dk := fun _ => False) (Rt := RegionL Lin)
    (Dt := RegionL []) (fp := fp) (c := c) (Bt := Bt) (m := m) (N := 3 * fs fn_idx% «sp_layer»)
    (pss := [Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 0, Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 1,
      Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 2]) (pt := pt)
    hf main_loop3_loop hpar hw rfl hevs hcalls ?_
    (by rw [allocDsts_pure hpure, hal]; rfl)
    (fun q hq => by rw [addrs_pure hpure] at hq; simp at hq)
    ⟨fs fn_idx% «sp_layer», 2 * fs fn_idx% «sp_layer», RegionL Lin, fun _ => False, by ring, fun _ h => Or.inl (Or.inl h),
      call_relAtInPE e0 (hlayer 0 (by native_decide) _),
      fs fn_idx% «sp_layer», fs fn_idx% «sp_layer», RegionL Lin, fun _ => False, by ring, fun _ h => Or.inl (Or.inl h),
      call_relAtInPE e1 (hlayer 1 (by native_decide) _),
      fs fn_idx% «sp_layer», 0, RegionL Lin, fun _ => False, rfl, fun _ h => Or.inl (Or.inl h),
      call_relAtInPE e2 (hlayer 2 (by native_decide) _), rfl, fun _ h => h.elim⟩
    (fun i hi => Or.inl hi) ?_ (fun i hi => by simp [RegionL] at hi) hps (hq' _ _ hw hevs)
  · simp only [hal, List.sum_nil, Nat.zero_add] at h; exact h
  · rw [hal, List.sum_nil, Nat.add_zero, hargs]
    by_cases hn : j + 1 < nrs
    · simp only [hn, ↓reduceIte] at htail
      simp only [hn, decide_true, ↓reduceIte, List.map_nil]
      exact htail
    · simp only [hn, ↓reduceIte] at htail
      simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact htail
  · -- the loads: the cover word, the claim, the window table
    intro A hA
    obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
    have hok := hall e he
    cases e with
    | atom a =>
      cases a with
      | load d p off =>
        simp only [Ev.loadAddr?, Option.some.injEq] at hea
        subst hea
        rcases Lift.l3Load_load hok with ⟨rfl, rfl⟩ | ⟨rfl, hoff'⟩ | ⟨k, hk, rfl, rfl⟩
        · have e1 : σ' (.n (val% «main_loop3» "s2#1")) = gen ^ (cv + (X + s)) := by
            rw [hext.apply (k := val% «main_loop3» "s2#1") (by simp only [Sig.sphLo]; omega)]
            show gen ^ (cv + X) * gen ^ s = _
            rw [← pow_add, Nat.add_assoc]
          refine ⟨cv + (X + s), ?_, Or.inr (Or.inl (D.regCover j hj))⟩
          rw [e1, limb0_gen_pow_mul]; rfl
        · have e1 : σ' (.n (val% «main_loop3» "s3#3")) = gen ^ (tb + claimCells * s) := by
            rw [hext.apply (k := val% «main_loop3» "s3#3") (by simp only [Sig.sphLo]; omega)]
            exact hsg
          exact ⟨_, by rw [e1, limb0_gen_pow_mul], Or.inr (Or.inl (D.regClaim j hj off hoff'))⟩
        · have hk' : Sig.sphLo ≤ k ∧ k < Sig.sphHi := by
            simp only [Lift.l3TabPtrs, List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl | rfl <;> native_decide
          obtain ⟨v, hv', ev⟩ := Sig.sphHonest_tab (rd := rd) (bb := σ0 Sig.sphBb) (p := σ0 Sig.sphSigner)
            (pk := D.pk j) (m := D.msg j) (σ := D.sig j) k (by rwa [← l3TabPtrs_eq])
          have e1 : σ' (.n k) = gen ^ (bb + v) := by
            rw [hσ', Sig.sphPatch, ite_eq_left ⟨rfl, rfl, hk'.1, hk'.2⟩, ev, pow_add]
            rfl
          exact ⟨bb + v, by rw [e1, ← Nat.add_zero (bb + v), ← limb0_gen_pow_mul, Nat.add_zero],
            Or.inr (Or.inl (D.regBytes v hv'))⟩
      | _ => simp [Ev.loadAddr?] at hea
    | _ => simp [Ev.loadAddr?] at hea

/-- **`main_loop3` from the counter `g^j`, placed, with its pops, every node satisfying `Q`**:
iterations `j ..< nrs`' entries in order. -/
theorem rawS_loopPQ (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Q : Reader → FnId → Val → Prop}
    {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout} (D : RawSData nrs Y X nrx cv tb bb Lin) (hY : Y ≤ 2 ^ 23)
    (hnrs : nrs < 2 ^ 34) {rd : Reader} (hl : LowDef 23 rd) (hL : MemL rd Lin)
    (hq : SphHonestQ rd (Q rd)) (hqs : SpLayerHonestQ rd (Q rd)) :
    ∀ j < nrs, ∀ fp c, RelAtInCPE coreProgram fs cert rd (Q rd) (RegionL Lin) (RegionL []) fp c
      ((nrs - j) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»)) ((nrs - j) * (3 * fs fn_idx% «sp_layer»))
      fn_idx% «main_loop3» (l3ArgsAt j nrs Y cv X nrx tb bb) [] ((List.range' j (nrs - j)).flatMap (l3Pops D)) := by
  suffices key : ∀ t j, j + 1 + t = nrs → ∀ fp c, RelAtInCPE coreProgram fs cert rd (Q rd) (RegionL Lin)
      (RegionL []) fp c ((nrs - j) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»))
      ((nrs - j) * (3 * fs fn_idx% «sp_layer»)) fn_idx% «main_loop3» (l3ArgsAt j nrs Y cv X nrx tb bb) []
      ((List.range' j (nrs - j)).flatMap (l3Pops D)) from
    fun j hj => key (nrs - j - 1) j (by omega)
  intro t
  induction t with
  | zero =>
    intro j hj fp c
    have h := rawS_stepPQ fs cert D hY hnrs hl hL hq hqs (j := j) (fp := fp) (c := c)
      (Bt := fs (tailKey fn_idx% «main_loop3»)) (m := 0) (pt := []) (by omega)
      (by rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact ⟨rfl, rfl, rfl⟩)
    rw [show nrs - j = 1 by omega, List.range'_one, List.flatMap_singleton, Nat.one_mul, Nat.one_mul]
    rw [List.append_nil, Nat.add_zero] at h
    exact h
  | succ t ih =>
    intro j hj fp c
    have h := rawS_stepPQ fs cert D hY hnrs hl hL hq hqs (j := j) (fp := fp) (c := c) (by omega)
      (by rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
          exact ih (j + 1) (by omega) (fp + fs fn_idx% «main_loop3») (c + 3 * fs fn_idx% «sp_layer»))
    rw [show nrs - j = nrs - (j + 1) + 1 by omega, List.range'_succ, List.flatMap_cons,
      show (nrs - (j + 1) + 1) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3») =
        fs fn_idx% «main_loop3» + ((nrs - (j + 1)) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»)) by ring,
      show (nrs - (j + 1) + 1) * (3 * fs fn_idx% «sp_layer») =
        3 * fs fn_idx% «sp_layer» + (nrs - (j + 1)) * (3 * fs fn_idx% «sp_layer») by ring]
    exact h

/-- **`main_loop3` from the counter `g^j`, placed, with its pops.** -/
theorem rawS_loopP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout}
    (D : RawSData nrs Y X nrx cv tb bb Lin) (hY : Y ≤ 2 ^ 23) (hnrs : nrs < 2 ^ 34) {rd : Reader}
    (hl : LowDef 23 rd) (hL : MemL rd Lin) :
    ∀ j < nrs, ∀ fp c, RelAtInCP coreProgram fs cert rd (RegionL Lin) (RegionL []) fp c
      ((nrs - j) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»)) ((nrs - j) * (3 * fs fn_idx% «sp_layer»))
      fn_idx% «main_loop3» (l3ArgsAt j nrs Y cv X nrx tb bb) [] ((List.range' j (nrs - j)).flatMap (l3Pops D)) :=
  fun j hj fp c => (rawS_loopPQ fs cert (Q := fun _ _ _ => True) D hY hnrs hl hL
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) j hj fp c).toP

/-- **`main_loop3` within its static bound**, from every counter below the count. -/
theorem rawS_completeAtB (fs : FnId → ℕ) (cert : FnId → V → ℕ) {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout}
    (D : RawSData nrs Y X nrx cv tb bb Lin) (hY : Y ≤ 2 ^ 23) (hnrs : nrs < 2 ^ 34) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)) :
    ∀ j < nrs, CompleteAtDTB fs cert 23 fn_idx% «main_loop3» Lin (l3ArgsAt j nrs Y cv X nrx tb bb) (Returns [])
      (fun _ => True) (nrs * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3») := fun j hj =>
  (completeAtDTBR_of_relAtInP_on (ps := fun _ => (List.range' j (nrs - j)).flatMap (l3Pops D))
    (fun fp' => ⟨_, fun rd hlow hL => (rawS_loopP fs cert D hY hnrs hlow hL j hj fp'
      (fp' + ((nrs - j) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»)))).relAtInP⟩) hT
    (loopPre_pow hj (by omega) _) (by
      simp [l3ArgsAt, logG_gen_pow (show nrs < 2 ^ 64 - 1 by omega)])).toDTB fun _ _ _ => trivial

/-! ## Against the honest pushes -/

variable {fs : FnId → ℕ} {fp : ℕ} {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

/-- **Raw leanSPHINCS signature `j`'s slot is `coveragePlan`'s direct slot.** -/
theorem rawSD_slot {j : ℕ} (hj : j < (hRawS s w).length) :
    (slotsOf (sPlan s w)).getD j 0 = (sPlan s w).directSlots.getD j 0 := by
  obtain ⟨hk', hs, e, -⟩ := plan_raw s.claims.sphincs ((hRawS s w).map (·.1))
    (w.children.map (·.statement.claims.sphincs)) (k := j) (by simpa using hj)
  exact (List.getD_eq_getElem _ _ hs).trans (e.trans (List.getD_eq_getElem _ _ hk').symm)

/-- **`main_loop3`'s entries are the honest pushes' raw leanSPHINCS segment**, stream by stream. -/
theorem rawS_pops_sameStreams (fs : FnId → ℕ) (fp : ℕ) (hn : NodeRelation bytecode iv s w)
    (d0 : LeanSphincsClaim × Sphincs.Signature) :
    SameStreams ((List.range' 0 ((hRawS s w).length - 0)).flatMap (l3Pops (rawSD fs fp hn d0)))
      ((w.sphincsSignatures.zip (Coverage.coveragePlan s.claims.sphincs (w.sphincsSignatures.map (·.1))
          (w.children.map (·.statement.claims.sphincs))).directSlots).flatMap
        (fun (c, slot) ↦ ("sp_raw_index", [Hints.count slot]) ::
            Hints.sphincsHints c.1.1 c.1.2 c.2)) := by
  have hlen := plan_raw_length s.claims.sphincs (w.sphincsSignatures.map (·.1))
    (w.children.map (·.statement.claims.sphincs))
  rw [List.length_map] at hlen
  rw [flatMap_range_getD _ _ d0 0 _ hlen.ge, Nat.sub_zero, ← List.range_eq_range']
  refine Memory.sameStreams_flatMap fun j hj => ?_
  have hj : j < (hRawS s w).length := List.mem_range.mp hj
  have e : gen ^ (rawSD fs fp hn d0).slot j = Hints.count ((sPlan s w).directSlots.getD j 0) := by
    show gen ^ (slotsOf (sPlan s w)).getD j 0 = _
    rw [rawSD_slot hj, gen_pow_count']
  rw [l3Pops, e]
  exact (SameStreams.refl [_]).append (SameStreams.refl _)

end
end LeanVM.Guest.B1.Main
