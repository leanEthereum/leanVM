/-
  LeanVM.Guest.B1.Main.SphTree

  `main_loop3` placed with its pops by trees whose iteration `j`'s node is the check's honest valuation of signature
  `j` and whose calls of `sp_layer` are its layers' honest calls.
-/

module

public import LeanVM.Guest.B1.Main.RawAtSP
public import LeanVM.Guest.B1.Main.MainLoop3E
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Sig.SphincsVerify
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Memory.GuestWf
import Mathlib.Tactic.Ring
import LeanVM.Guest.Value.Bits

/-!
# `main_loop3`'s honest trees

`l3Hon D rd j`: iteration `j`'s valuation, `sphPatch` of its prelude's and epilogue's values (`l3σ`) by the check's
honest names of signature `j` (`l3Rho`); `slHon D rd j l`: its call of layer `l`'s (`slSigma` at the call's words).
`SphN D rd j Tt t`: `t` is iteration `j`'s node at `l3Hon`, its path as `SphW` says, its three calls' trees each
popping its layer's entries at `slHon` (`SlT`), its tail's satisfying `Tt` when taken; `SphT D rd n j`: so for `n`
iterations after `j`.

`rawS_stepT`, `rawS_loopT`: `rawS_stepPQ`, `rawS_loopPQ` by such trees (the tail's and the calls' trees exposed,
`relAtInWT_of_walk_loop`). `mainGoalL4T`: `main_loop3` on an honest run by them.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (LowDef CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Digest
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Da (limb0_gen_pow_mul)
open LeanVM.Guest.Ref (Tm)

@[expose] public section

variable {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout}

/-! ## The honest valuations -/

/-- **Iteration `j`'s check's honest names**: signature `j`'s, at its signer's and the byte table's words. -/
noncomputable def l3Rho (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j : ℕ) : Sig.SphName → E :=
  Sig.sphHonest rd.read (Sig.shData (D.pk j) (D.msg j) (D.sig j))
    (l3σ rd j nrs Y cv X nrx tb bb (D.slot j) Sig.sphSigner) (l3σ rd j nrs Y cv X nrx tb bb (D.slot j) Sig.sphBb)

/-- **Iteration `j`'s honest valuation**: its prelude's and epilogue's values, the check's honest names. -/
noncomputable def l3Hon (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j : ℕ) : Val :=
  Sig.sphPatch (l3σ rd j nrs Y cv X nrx tb bb (D.slot j)) (l3Rho D rd j)

/-- **Iteration `j`'s call of layer `l`'s honest valuation**, at the words of the call's argument terms. -/
noncomputable def slHon (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j l : ℕ) : Val :=
  slSigma rd.read (D.pk j) (D.msg j) (D.sig j) l ((Sig.spLayerArgs l).map (Tm.eval (l3Rho D rd j)))

/-- A node at iteration `j`'s call of layer `l`'s honest valuation. -/
def SlQ (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j l : ℕ) (_ : FnId) (σ : Val) : Prop :=
  σ = slHon D rd j l

/-- **Iteration `j`'s call of layer `l`'s tree**: popping the layer's entries, at its honest valuation. -/
def SlT (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j l : ℕ) (k : Tree) : Prop :=
  k.pops coreProgram rd = Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) l ∧ k.Every (SlQ D rd j l)

/-- **Iteration `j`'s path at `σ`**: the block before the self-call falls through, popping the raw index and the
check's entries around its calls' (`l3_calls`), and the body returns setting up those calls and the self-call, entered
when there is a next iteration. -/
def SphW (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j : ℕ) (σ : Val) : Prop :=
  ∃ es1 ct, walk σ (l3PreT ++ Sig.sphSeg ++ l3PostA) = .fall es1 ∧
    walk σ (fn% «main_loop3»).body = .ret (es1 ++ [.inK (.n (val% «main_loop3» "s5#2")), ct]) [] ∧
    calls (es1 ++ [.inK (.n (val% «main_loop3» "s5#2")), ct]) =
      [l3CallOf 0, l3CallOf 1, l3CallOf 2, ⟨fn_idx% «main_loop3», l3CallArgs, [], decide (j + 1 < nrs)⟩] ∧
    splice rd σ es1 [Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 0, Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 1,
      Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 2] =
      ("sp_raw_index", [gen ^ D.slot j]) :: Sig.spSegPops (D.pk j) (D.msg j) (D.sig j)

/-- **Iteration `j`'s node**: at its honest valuation, its path `SphW`, its calls' trees `SlT`, its tail call's
satisfying `Tt` when taken. -/
def SphN (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j : ℕ) (Tt : Tree → Prop) (t : Tree) : Prop :=
  j < nrs ∧ SphW D rd j (l3Hon D rd j) ∧
    ∃ k0 k1 k2 kt, t = .node fn_idx% «main_loop3» (l3Hon D rd j) [] [k0, k1, k2, kt] ∧
    SlT D rd j 0 k0 ∧ SlT D rd j 1 k1 ∧ SlT D rd j 2 k2 ∧ (j + 1 < nrs → Tt kt)

/-- **`main_loop3`'s honest tree from iteration `j`**, `n` iterations after it, the last's tail not entered. -/
def SphT (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) : ℕ → ℕ → Tree → Prop
  | 0, j => SphN D rd j fun _ => False
  | n + 1, j => SphN D rd j (SphT D rd n (j + 1))

/-! ## An iteration -/

/-- **One iteration of `main_loop3`, placed, with its pops, by its honest node** (`rawS_stepPQ`): its calls' trees
`SlT`, its tail's `Tt`. -/
theorem rawS_stepT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (D : RawSData nrs Y X nrx cv tb bb Lin) (hY : Y ≤ 2 ^ 23)
    (hnrs : nrs < 2 ^ 34) {rd : Reader} (hl : LowDef 23 rd) (hL : MemL rd Lin) {j : ℕ} (hj : j < nrs)
    {fp c Bt m : ℕ} {pt : List Pop} {Tt : Tree → Prop}
    (htail : if j + 1 < nrs then
        RelAtInCT coreProgram fs cert rd (RegionL Lin) (RegionL []) (fp + fs fn_idx% «main_loop3»)
          (c + 3 * fs fn_idx% «sp_layer») Bt m fn_idx% «main_loop3» (l3ArgsAt (j + 1) nrs Y cv X nrx tb bb) []
          (fun t => t.pops coreProgram rd = pt ∧ Tt t)
      else Bt = fs (tailKey fn_idx% «main_loop3») ∧ m = 0 ∧ pt = []) :
    RelAtInCT coreProgram fs cert rd (RegionL Lin) (RegionL []) fp c (fs fn_idx% «main_loop3» + Bt)
      (3 * fs fn_idx% «sp_layer» + m) fn_idx% «main_loop3» (l3ArgsAt j nrs Y cv X nrx tb bb) []
      (fun t => t.pops coreProgram rd = l3Pops D j ++ pt ∧ SphN D rd j Tt t) := by
  have hs := D.slot_lt j hj
  set s := D.slot j with hsd
  set σ0 := l3σ rd j nrs Y cv X nrx tb bb s with hσ0
  set C' : CallRel := fun f a r => f = fn_idx% «sp_layer» → Sig.spLayerR (Reader.freeOf rd.read) a r with hC'
  have hfree : Reader.freeOf rd.read = rd := hl.free.symm
  have hm : ∀ i < 256, (rd.read (addressOfIndex i)).isSome = true := fun i hi => hl i (by omega)
  have hv := (Sig.sphincs_verifyFields_iff _ _ _).mpr ((Sig.sphincs_verify_iff _ _ _).mp (D.verify j hj))
  have hsg : σ0 Sig.sphSigner = gen ^ (tb + claimCells * s) := by
    show gen ^ tb * (gen ^ s * gen ^ s) = _
    rw [← pow_add, ← pow_add, claimCells_two, two_mul]
  have hc : Sig.ClaimAt rd.read (σ0 Sig.sphSigner) (Node.LeanSphincsClaim.toClaim ((D.pk j).toPublicKey, D.msg j)) := by
    rw [hsg]; exact D.claim rd hl hL j hj
  have hbb : Sig.ByteBits rd.read (σ0 Sig.sphBb) := D.bytes rd hl hL
  obtain ⟨σ', hext, ⟨hσ', hsplice⟩, hseg⟩ := Sig.verify_lean_sphincs_complete (C := C') (σ := σ0)
    (fun _ _ => ⟨fun h => h rfl, fun h _ => h⟩) hm hbb hc hv
  rw [hfree] at hseg
  set ρ := Sig.sphHonest rd.read (Sig.shData (D.pk j) (D.msg j) (D.sig j)) (σ0 Sig.sphSigner) (σ0 Sig.sphBb) with hρ
  have hD := Sig.shData_ok hv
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
  have hpost := (Sig.holdsList_congr _ (hoff _ (by decide +kernel)) _ _).mp
    (l3Post_holds (C := C') (rd := rd) (Y := Y) (cv := cv) (X := X) (nrx := nrx) (tb := tb) (bb := bb) (s := s)
      hnrs hj fun _ h => absurd h (by decide))
  have hpre := (Sig.holdsList_congr _ (hoff _ (by decide +kernel)) _ _).mp
    (l3Pre_holds (C := C') D hY hl hL hj
      (next := Stmt.HoldsList C' rd σ' (Sig.sphSeg ++ (l3PostA ++ [l3Call, .ret []])) False (fun rs => rs = []))
      (by rw [holdsList_append]; exact hseg _ _ hpost))
  have hbody : Stmt.HoldsList C' rd σ' (fn% «main_loop3»).body False (fun rs => rs = []) := by
    rw [l3_body, List.append_assoc, List.append_assoc]
    generalize Sig.sphSeg = S at hpre
    rw [holdsList_append]
    exact hpre
  -- the path
  have hF1 : FallPops rd σ' l3PreT [("sp_raw_index", [σ' (.n (val% «main_loop3» "off_hint"))])] :=
    ⟨_, rfl, rfl, rfl⟩
  have hF3 : FallPops rd σ' l3PostA [] := ⟨_, rfl, rfl, rfl⟩
  have hS2 := hsplice σ' (fun _ _ => rfl)
  rw [hfree] at hS2
  obtain ⟨es1, hw1, hcl1, hsp1⟩ := ((SplicePops.of_fallPops hF1).append hS2).append (SplicePops.of_fallPops hF3)
  simp only [List.nil_append, List.append_nil] at hsp1 hcl1
  have hc1 : calls es1 = [l3CallOf 0, l3CallOf 1, l3CallOf 2] := by
    rw [calls_topOkC _ l3_topOk hw1, l3_calls]
  set ct : Ev := if σ' (.n (val% «main_loop3» "s5#2")) = 0 then .skip fn_idx% «main_loop3» l3CallArgs
    else .call fn_idx% «main_loop3» l3CallArgs [] with hct
  have hw : walk σ' (fn% «main_loop3»).body = .ret (es1 ++ [.inK (.n (val% «main_loop3» "s5#2")), ct]) [] := by
    rw [l3_body, walk_append_fall' _ hw1]
    simp [walk, walk1, Out.seq, Out.pre, l3Call, hct]
  have hlok := Lift.loop3_lok
  have hwF := hw
  have hf := find_loop3'
  have hwf := coreProgram_wf _ (List.mem_of_find?_eq_some hf)
  have hpure0 := raw4_pure _ List.mem_cons_self _ hf
  generalize fn% «main_loop3» = fn at hf hwf hpure0 hlok hw hbody hpar
  have hall := Lift.walk_lok Lift.l3Load σ' fn.body hlok
  set es := es1 ++ [.inK (.n (val% «main_loop3» "s5#2")), ct] with hes
  have hsat := walk_sat (P := coreProgram) fn.body hwf hbody
  rw [hw] at hsat
  have hevs : ∀ e ∈ es, e.Holds rd σ' := fun e he => (hsat.1 e he).1
  have hpure := walk_pure (σ := σ') fn.body hpure0
  rw [hw] at hpure hall
  have hal : allocs σ' es = [] := allocs_pure hpure
  -- values
  have hval : ∀ k t, (k, t) ∈ l3Terms → σ' (.n k) = t.eval ρ := fun k t h => by rw [hσ']; exact l3_term h
  have e52 : σ' (.n (val% «main_loop3» "s5#2")) = gen ^ j * word 2 0 + gen ^ nrs := by
    rw [hext.apply (k := val% «main_loop3» "s5#2") (by simp only [Sig.sphHi]; omega)]; rfl
  have htk : decide (σ' (.n (val% «main_loop3» "s5#2")) ≠ 0) = decide (j + 1 < nrs) := by
    rw [e52, guard_taken hnrs (by omega)]
    exact decide_eq_decide.mpr (by omega)
  have hcalls : calls es = [l3CallOf 0, l3CallOf 1, l3CallOf 2] ++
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
    simp only [l3CallArgs, List.map_cons, List.map_nil, e54, ek _ (show val% «main_loop3» "bound" < 7 by decide),
      ek _ (show val% «main_loop3» "lean_sphincs_slots_g" < 7 by decide),
      ek _ (show val% «main_loop3» "sp_cover" < 7 by decide), ek _ (show val% «main_loop3» "n_raw_x_g" < 7 by decide),
      ek _ (show val% «main_loop3» "lean_sphincs_table" < 7 by decide),
      ek _ (show val% «main_loop3» "byte_bits" < 7 by decide)]
    rfl
  -- the calls of `sp_layer`
  have hlayer : ∀ l < 3, ∀ b, RelAtInPE coreProgram fs cert rd (SlQ D rd j l) (fun _ => False) (fun _ => False) b
      (fs fn_idx% «sp_layer») fn_idx% «sp_layer» ((l3CallOf l).args.map σ') ((l3CallOf l).rets.map σ')
      (Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) l) := by
    intro l hl3 b
    have hmem := fun {x : ℕ × Tm Sig.SphName} (hx : x ∈ [(Sig.sphvWin + l, .v (.win l)),
        ((l3RetIdx.getD l (0, 0)).1, .v (.t l)), ((l3RetIdx.getD l (0, 0)).2, .v (.b l))]) =>
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl3, hx⟩) : x ∈ l3Terms)
    have hw' : σ' (.n (Sig.sphvWin + l)) = gen ^ (Sig.shData (D.pk j) (D.msg j) (D.sig j)).byte (38 - l) :=
      hval _ (.v (.win l)) (hmem List.mem_cons_self)
    have ht : σ' (.n (l3RetIdx.getD l (0, 0)).1) = 0 :=
      hval _ (.v (.t l)) (hmem (List.mem_cons_of_mem _ List.mem_cons_self))
    have hb : σ' (.n (l3RetIdx.getD l (0, 0)).2) = word ((Sig.shData (D.pk j) (D.msg j) (D.sig j)).byte (38 - l)) 0 :=
      hval _ (.v (.b l)) (hmem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    have h := spLayer_relAtInPE fs cert (Q := SlQ D rd j l) hfree hm hv (l := l) (lt_of_lt_of_le hl3 (by decide))
      (as := (l3ArgsOf l).map σ') (by rw [List.length_map, l3ArgsOf_length l hl3])
      (fun σl _ _ hσl _ _ => by
        rw [hσl, hσ', l3_args hl3, List.map_take, slSigma_take]
        rfl) (fun _ => False) b
    simp only [l3CallOf, List.map_append, List.map_cons, List.map_nil, hw', ht, hb]
    exact h
  have e7 : σ' (.n (val% «main_loop3» "off_hint")) = gen ^ D.slot j := by
    rw [hext.apply (k := val% «main_loop3» "off_hint") (by simp only [Sig.sphLo]; omega)]; rfl
  have hW : SphW D rd j σ' := ⟨es1, ct, hw1, hwF, hcalls, by rw [hsp1, e7]; rfl⟩
  have hps : splice rd σ' es ([Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 0,
      Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 1, Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 2] ++ [pt]) =
      l3Pops D j ++ pt := by
    rw [hes, splice_append _ _ _ _ (by rw [hc1]; rfl), hsp1, e7]
    have : splice rd σ' [.inK (.n (val% «main_loop3» "s5#2")), ct] [pt] = pt := by
      rw [hct]; split <;> simp [splice]
    rw [this]
    simp [l3Pops]
  have h := relAtInWT_of_walk_loop (P := coreProgram) (fs := fs) (cert := cert) (σ := σ') (rd := rd)
    coreProgram_wf (R := RegionL Lin) (D := RegionL []) (Dk := fun _ => False) (Rt := RegionL Lin)
    (Dt := RegionL []) (fp := fp) (c := c) (Bt := Bt) (m := m) (N := 3 * fs fn_idx% «sp_layer»)
    (Ts := [SlT D rd j 0, SlT D rd j 1, SlT D rd j 2]) (Tt := fun t => t.pops coreProgram rd = pt ∧ Tt t)
    hf main_loop3_loop hpar hw rfl hevs hcalls ?_
    (by rw [allocDsts_pure hpure, hal]; rfl)
    (fun q hq => by rw [addrs_pure hpure] at hq; simp at hq) rfl
    ⟨fs fn_idx% «sp_layer», 2 * fs fn_idx% «sp_layer», fun _ => False, fun _ => False, by ring, fun _ h => h.elim,
      hlayer 0 (by decide) _,
      fs fn_idx% «sp_layer», fs fn_idx% «sp_layer», fun _ => False, fun _ => False, by ring, fun _ h => h.elim,
      hlayer 1 (by decide) _,
      fs fn_idx% «sp_layer», 0, fun _ => False, fun _ => False, rfl, fun _ h => h.elim,
      hlayer 2 (by decide) _, rfl, fun _ h => h.elim⟩
    (fun i hi => Or.inl hi) ?_ (fun i hi => by simp [RegionL] at hi)
  · rw [hal] at h
    simp only [List.sum_nil, Nat.zero_add] at h
    obtain ⟨t, ht, ks, rfl, hT⟩ := h
    refine ⟨_, ht, ?_⟩
    obtain ⟨fn', hf', -, es', vs', hw', -, -, hkv⟩ := ht.2.1
    rw [hf] at hf'; cases hf'
    rw [hw] at hw'; cases hw'
    rw [hcalls] at hT hkv
    obtain ⟨k0, k1, k2, kt, rfl⟩ : ∃ k0 k1 k2 kt, ks = [k0, k1, k2, kt] := by
      match ks, hkv with
      | [k0, k1, k2, kt], _ => exact ⟨k0, k1, k2, kt, rfl⟩
      | [], h => exact h.elim
      | [_], ⟨_, _, h⟩ => exact h.elim
      | [_, _], ⟨_, _, _, _, h⟩ => exact h.elim
      | [_, _, _], ⟨_, _, _, _, _, _, h⟩ => exact h.elim
      | _ :: _ :: _ :: _ :: _ :: _, ⟨_, _, _, _, _, _, _, _, h⟩ => exact h.elim
    obtain ⟨h0, h1, h2, h3, -⟩ := hT
    have hk0 := h0 rfl
    have hk1 := h1 rfl
    have hk2 := h2 rfl
    have hpt : kt.pops coreProgram rd = pt := by
      by_cases hn : j + 1 < nrs
      · exact (h3 (decide_eq_true hn)).1
      · obtain ⟨-, -, -, -, -, -, -, hkt, -⟩ := hkv
        rw [show decide (j + 1 < nrs) = false from decide_eq_false hn] at hkt
        obtain ⟨⟨f', σk, rfl⟩, -⟩ := hkt
        rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at htail
        rw [htail.2.2, Tree.pops]
    refine ⟨?_, hj, by rw [hσ'] at hW; exact hW, k0, k1, k2, kt, by rw [hσ']; rfl, hk0, hk1, hk2,
      fun hn => (h3 (decide_eq_true hn)).2⟩
    rw [Tree.pops_node hf hw, Tree.popsKids, Tree.popsKids, Tree.popsKids, Tree.popsKids, Tree.popsKids, hk0.1,
      hk1.1, hk2.1, hpt]
    exact hps
  · rw [hal, List.sum_nil, Nat.add_zero, hargs]
    by_cases hn : j + 1 < nrs
    · simp only [hn, ↓reduceIte] at htail
      simp only [hn, decide_true, ↓reduceIte, List.map_nil]
      exact htail
    · simp only [hn, ↓reduceIte] at htail
      simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨htail.1, htail.2.1⟩
  · -- the loads: the cover word, the claim, the byte table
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
        · have e1 : σ' (.n (val% «main_loop3» "s3#1")) = gen ^ (tb + claimCells * s) := by
            rw [hext.apply (k := val% «main_loop3» "s3#1") (by simp only [Sig.sphLo]; omega)]
            exact hsg
          exact ⟨_, by rw [e1, limb0_gen_pow_mul], Or.inr (Or.inl (D.regClaim j hj off hoff'))⟩
        · have hbound : ∀ x : ℕ, x < 256 → ∃ i, (gen ^ bb * gen ^ x).limb 0 * addressOfIndex 0 =
              addressOfIndex i ∧ RegionL Lin i := fun x hx =>
            ⟨bb + x, by rw [← pow_add, limb0_gen_pow_mul]; rfl, D.regBytes x hx⟩
          have hbb0 : σ0 Sig.sphBb = gen ^ bb := rfl
          rw [l3TabPtrs_eq] at hk
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
          rcases hk with rfl | rfl | rfl
          · rw [hval _ (.mul (.v .bb) (.v (.rt 0))) (List.mem_append_right _ List.mem_cons_self), hρ, sph_tab_rt,
              hbb0]
            obtain ⟨i, hi, hr⟩ := hbound (((Sig.shData (D.pk j) (D.msg j) (D.sig j)).r.getD (16 + 0) 0).toNat)
              (UInt8.toBitVec _).isLt
            exact ⟨i, hi, Or.inr (Or.inl hr)⟩
          · rw [hval _ (.mul (.v .bb) (.v (.rt 1)))
              (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)), hρ, sph_tab_rt, hbb0]
            obtain ⟨i, hi, hr⟩ := hbound (((Sig.shData (D.pk j) (D.msg j) (D.sig j)).r.getD (16 + 1) 0).toNat)
              (UInt8.toBitVec _).isLt
            exact ⟨i, hi, Or.inr (Or.inl hr)⟩
          · rw [hval _ (.mul (.v .bb) (.v (.junk 0)))
              (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), hρ,
              sph_tab_junk, hbb0]
            obtain ⟨i, hi, hr⟩ := hbound _ (hD.byte_lt 39)
            exact ⟨i, hi, Or.inr (Or.inl hr)⟩
      | _ => simp [Ev.loadAddr?] at hea
    | _ => simp [Ev.loadAddr?] at hea

/-- **`main_loop3` from the counter `g^j`, placed, with its pops, by its honest tree** (`rawS_loopPQ`). -/
theorem rawS_loopT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (D : RawSData nrs Y X nrx cv tb bb Lin) (hY : Y ≤ 2 ^ 23)
    (hnrs : nrs < 2 ^ 34) {rd : Reader} (hl : LowDef 23 rd) (hL : MemL rd Lin) :
    ∀ j < nrs, ∀ fp c, RelAtInCT coreProgram fs cert rd (RegionL Lin) (RegionL []) fp c
      ((nrs - j) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»))
      ((nrs - j) * (3 * fs fn_idx% «sp_layer»)) fn_idx% «main_loop3» (l3ArgsAt j nrs Y cv X nrx tb bb) []
      (fun t => t.pops coreProgram rd = (List.range' j (nrs - j)).flatMap (l3Pops D) ∧
        SphT D rd (nrs - j - 1) j t) := by
  suffices key : ∀ t j, j + 1 + t = nrs → ∀ fp c, RelAtInCT coreProgram fs cert rd (RegionL Lin)
      (RegionL []) fp c ((nrs - j) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»))
      ((nrs - j) * (3 * fs fn_idx% «sp_layer»)) fn_idx% «main_loop3» (l3ArgsAt j nrs Y cv X nrx tb bb) []
      (fun t' => t'.pops coreProgram rd = (List.range' j (nrs - j)).flatMap (l3Pops D) ∧ SphT D rd t j t') from
    fun j hj fp c => by
      have h := key (nrs - j - 1) j (by omega) fp c
      exact h
  intro t
  induction t with
  | zero =>
    intro j hj fp c
    have h := rawS_stepT fs cert D hY hnrs hl hL (j := j) (fp := fp) (c := c)
      (Bt := fs (tailKey fn_idx% «main_loop3»)) (m := 0) (pt := []) (Tt := fun _ => False) (by omega)
      (by rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact ⟨rfl, rfl, rfl⟩)
    rw [show nrs - j = 1 by omega, List.range'_one, List.flatMap_singleton, Nat.one_mul, Nat.one_mul]
    rw [List.append_nil, Nat.add_zero] at h
    exact h
  | succ t ih =>
    intro j hj fp c
    have h := rawS_stepT fs cert D hY hnrs hl hL (j := j) (fp := fp) (c := c) (Tt := SphT D rd t (j + 1)) (by omega)
      (by rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
          exact ih (j + 1) (by omega) (fp + fs fn_idx% «main_loop3») (c + 3 * fs fn_idx% «sp_layer»))
    rw [show nrs - j = nrs - (j + 1) + 1 by omega, List.range'_succ, List.flatMap_cons,
      show (nrs - (j + 1) + 1) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3») =
        fs fn_idx% «main_loop3» +
          ((nrs - (j + 1)) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»)) by ring,
      show (nrs - (j + 1) + 1) * (3 * fs fn_idx% «sp_layer») =
        3 * fs fn_idx% «sp_layer» + (nrs - (j + 1)) * (3 * fs fn_idx% «sp_layer») by ring]
    exact h

/-! ## `main`'s goal -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {fp : ℕ} {iv : Digest256} {s : NodeStatement}
  {w : NodeWitness} {bytecode : List K}

/-- **`main_loop3` on an honest run, by its honest trees popping its iterations' entries.** -/
theorem mainGoalL4T (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»))
    (h0 : (hm fs fp iv s w).nrs ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop3» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).a119] (Returns [])
      (fun rd t => t.pops coreProgram rd =
        (List.range' 0 (hRawS s w).length).flatMap (l3Pops (rawSD fs fp hn ((hRawS s w)[0]'(Nat.pos_of_ne_zero h0))))
        ∧ SphT (rawSD fs fp hn ((hRawS s w)[0]'(Nat.pos_of_ne_zero h0))) rd ((hRawS s w).length - 1) 0 t)
      ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3») := by
  have hpos : 0 < (hRawS s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawS s w).length ≤ rY s w := sRaw_le hl.signatureClaimsHeld hl.noOtherCells
  have hY : s.claims.sphincs.length ≤ rY s w := Nat.le_add_right _ _
  have hr : (hRawS s w).length < 2 ^ 34 := by omega
  have e : ([gen ^ 0, gen ^ (hRawS s w).length, gen ^ rY s w, gen ^ (hPos iv s w fs fp 2 + rX s w),
      gen ^ (hRawX s w).length, gen ^ hPos iv s w fs fp 1, gen ^ hPos iv s w fs fp 3] : List E) =
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).a119] := by
    rw [pow_zero, pow_add (a := gen) (hPos iv s w fs fp 2)]
    rfl
  rw [← e]
  refine B1.completeAtDTBR_of_relAtInT_on (fun fp' => ⟨_, fun rd hlow hL =>
    RelAtInCT.relAtInT (rawS_loopT fs cert (rawSD fs fp hn (hRawS s w)[0]) (by omega) hr hlow hL 0 hpos fp'
      (fp' + (((hRawS s w).length - 0) * fs fn_idx% «main_loop3» + fs (tailKey fn_idx% «main_loop3»))))⟩) hT
    (loopPre_pow hpos (by omega) _) ?_
  simp [logG_gen_pow (show (hRawS s w).length < 2 ^ 64 - 1 by omega)]
  rfl

end
end LeanVM.Guest.B1.Main
