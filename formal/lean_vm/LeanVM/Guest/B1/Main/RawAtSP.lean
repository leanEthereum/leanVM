/-
  LeanVM.Guest.B1.Main.RawAtSP

  `main_loop3` (leanSPHINCS) placed with its pops: each iteration its raw index, then its
  signature's check's entries (`Sig.spSegPops`), its three calls of `sp_layer` placed with theirs.
-/

module

public import LeanVM.Guest.B1.Main.MainPushes
public import LeanVM.Guest.B1.Main.RelAtInE
public import LeanVM.Guest.B1.Sig.SphincsPops
public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Lift.Loop3Loads
public import LeanVM.Guest.Budget.BoundedR
public import LeanVM.Guest.Memory.LoopPre
public import LeanVM.Guest.B1.Main.IterK
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Sig.SphincsVerify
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
the signer `ls_table · g^(2s)`), the leanSPHINCS check inline (`Sig.sphSeg`), its epilogue
(`l3PostA`, then the self-call `l3Call`). An iteration (`rawS_stepPQ`) starts from `l3σ`, every
value outside the check; the check's completeness (`Sig.verify_lean_sphincs_complete`, the call
relation reading `sp_layer` as `Sig.spLayerR`) changes only its own values, `sphLo ..< sphHi`, and
pops `Sig.spSegPops`, each call of `sp_layer` its layer's `Sig.spLayerPops`.

* `topCallsC`, `calls_topOkC`: the calls of a block of atoms, `match`es of atom arms and calls;
  `l3_calls`: the body's first three, at the words `l3Terms` names (`l3_terms`);
* `spLayer_relAtInPE`: an honest call of `sp_layer`, placed, popping its layer's entries;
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

/-! ## The calls of a block -/

/-- The calls of a block's top level, each entered. -/
def topCallsC : List Stmt → List Call
  | [] => []
  | .call f a r :: ss => ⟨f, a, r, true⟩ :: topCallsC ss
  | _ :: ss => topCallsC ss

section Calls

variable {σ : Val}

theorem walkArms_fall {x : V} {es : List Ev} :
    ∀ (arms : List (List Stmt)) (j : ℕ), walkArms σ x j arms = .fall es → ∃ b ∈ arms, walk σ b = .fall es
  | [], _, h => by rw [walkArms] at h; cases h
  | a :: as, j, h => by
    rw [walkArms] at h
    split_ifs at h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hw⟩ := walkArms_fall as (j + 1) h
      exact ⟨b, List.mem_cons_of_mem _ hb, hw⟩

theorem calls_armItems : ∀ (ss : List Stmt) {l : List (String × Dest)} {es : List Ev},
    Sig.armItems ss = some l → walk σ ss = .fall es → calls es = []
  | [], _, _, _, hw => by rw [walk] at hw; cases hw; rfl
  | .atom a :: ss, l, es, h, hw => by
    simp only [Sig.armItems, Option.map_eq_some_iff] at h
    obtain ⟨l', h', -⟩ := h
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    rw [calls_append', calls_armItems ss h' h2]
    rfl
  | .ite .. :: _, _, _, h, _ | .match_ .. :: _, _, _, h, _ | .call .. :: _, _, _, h, _
  | .callIf .. :: _, _, _, h, _ | .dispatch .. :: _, _, _, h, _ | .ret .. :: _, _, _, h, _ => by
    simp [Sig.armItems] at h

/-- **The calls of a block of atoms, `match`es of atom arms and calls** that falls through. -/
theorem calls_topOkC : ∀ (ss : List Stmt) {es : List Ev}, Sig.topOkC ss = true → walk σ ss = .fall es →
    calls es = topCallsC ss
  | [], _, _, hw => by rw [walk] at hw; cases hw; rfl
  | .atom a :: ss, es, h, hw => by
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    rw [calls_append', calls_topOkC ss h h2]
    rfl
  | .match_ x arms :: ss, es, h, hw => by
    simp only [Sig.topOkC, Bool.and_eq_true] at h
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    obtain ⟨b, hb, hwb⟩ := walkArms_fall arms 0 h1
    have hs : (Sig.armItems b).isSome = true := by
      rcases arms with _ | ⟨a, as⟩
      · cases hb
      simp only [Sig.armsAlike, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact h.1.1
      · rw [h.1.2 b hb']; exact h.1.1
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hs
    rw [calls_append', calls_armItems b hl hwb, calls_topOkC ss h.2 h2]
    rfl
  | .call f a r :: ss, es, h, hw => by
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    rw [calls_append', calls_topOkC ss h h2]
    rfl
  | .ite .. :: _, _, h, _ | .callIf .. :: _, _, h, _ | .dispatch .. :: _, _, h, _ | .ret .. :: _, _, h, _ => by
    simp [Sig.topOkC] at h

end Calls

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

theorem l3_params : (fn% «main_loop3»).params = (List.range 7).map V.n := by decide +kernel

theorem main_loop3_loop : coreProgram.loop fn_idx% «main_loop3» = true := by decide +kernel

/-- `main_loop3`'s prelude: the slot hinted, range-checked below the region, `cover[g^s]` the
counter, the signer `ls_table · g^(2s)`. -/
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
  .atom (.mul (.n (val% «main_loop3» "s3#1")) (.n (val% «main_loop3» "lean_sphincs_table"))
    (.n (val% «main_loop3» "s3#0")))]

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
    .n (val% «main_loop3» "byte_bits")]

/-- `main_loop3`'s self-call. -/
def l3Call : Stmt := .callIf (.n (val% «main_loop3» "s5#2")) fn_idx% «main_loop3» l3CallArgs

theorem l3Pre_eq : l3Pre = l3PreT := by kernel_rfl

theorem l3Post_eq : l3Post = l3PostA ++ [l3Call, .ret []] := by kernel_rfl

theorem l3Seg_eq : l3Seg = Sig.sphSeg := by kernel_rfl

theorem l3_body : (fn% «main_loop3»).body = (l3PreT ++ Sig.sphSeg ++ l3PostA) ++ [l3Call, .ret []] := by
  rw [loop3_split, l3Pre_eq, l3Post_eq, l3Seg_eq]
  simp only [List.append_assoc]

theorem l3_topOk : Sig.topOkC (l3PreT ++ Sig.sphSeg ++ l3PostA) = true := by decide +kernel

/-- The values `main_loop3`'s calls of `sp_layer` return into, a layer's token and byte. -/
def l3RetIdx : List (ℕ × ℕ) :=
  [(val% «main_loop3» "t0", val% «main_loop3» "b0"), (val% «main_loop3» "t1", val% «main_loop3» "b1"),
    (val% «main_loop3» "t2", val% «main_loop3» "b2")]

/-- Call `l`'s first five arguments. -/
noncomputable def l3ArgsOf (l : ℕ) : List V := (((topCallsC Sig.sphSeg).map Call.args).getD l []).take 5

/-- **Call `l` of `sp_layer`**: five arguments, then the window `wins[l]`; it returns into `l3RetIdx`. -/
noncomputable def l3CallOf (l : ℕ) : Call :=
  ⟨fn_idx% «sp_layer», l3ArgsOf l ++ [.n (Sig.sphvWin + l)],
    [.n (l3RetIdx.getD l (0, 0)).1, .n (l3RetIdx.getD l (0, 0)).2], true⟩

theorem l3_calls : topCallsC (l3PreT ++ Sig.sphSeg ++ l3PostA) = [l3CallOf 0, l3CallOf 1, l3CallOf 2] := by
  kernel_rfl

theorem l3ArgsOf_length : ∀ l < 3, (l3ArgsOf l).length = 5 := by decide +kernel

/-- The words `l3_calls`' windows and returns, and the byte table's pointers, take: the names' terms. -/
def l3Terms : List (ℕ × Tm Sig.SphName) :=
  (List.range 3).flatMap (fun l => [(Sig.sphvWin + l, .v (.win l)), ((l3RetIdx.getD l (0, 0)).1, .v (.t l)),
    ((l3RetIdx.getD l (0, 0)).2, .v (.b l))]) ++
  [(Lift.l3TabPtrs.getD 0 0, .mul (.v .bb) (.v (.rt 0))), (Lift.l3TabPtrs.getD 1 0, .mul (.v .bb) (.v (.rt 1))),
    (Lift.l3TabPtrs.getD 2 0, .mul (.v .bb) (.v (.junk 0)))]

theorem l3_terms : Sig.termsOk Sig.sphMap l3Terms = true := by decide +kernel

theorem l3_terms_range : (l3Terms.all fun p => Sig.sphLo ≤ p.1 && p.1 < Sig.sphHi) = true := by decide

theorem l3TabPtrs_eq : Lift.l3TabPtrs = [Lift.l3TabPtrs.getD 0 0, Lift.l3TabPtrs.getD 1 0, Lift.l3TabPtrs.getD 2 0] :=
  rfl

/-- A value `l3Terms` names takes its term's word at the check's honest valuation. -/
theorem l3_term {σ : Val} {ρ : Sig.SphName → E} {k : ℕ} {t : Tm Sig.SphName} (h : (k, t) ∈ l3Terms) :
    Sig.sphPatch σ ρ (.n k) = t.eval ρ := by
  have hb : Sig.sphLo ≤ k ∧ k < Sig.sphHi := by simpa using List.all_eq_true.mp l3_terms_range _ h
  rw [Sig.sphPatch, ite_eq_left ⟨rfl, rfl, hb.1, hb.2⟩]
  exact Sig.termsOk_sound l3_terms ρ h

/-- The byte table's pointers' words at the check's honest names, over any data (no hash evaluated). -/
theorem sph_tab_rt (rd : K → Option E) (SD : Sig.SphData) (p bb' : E) (i : ℕ) :
    Tm.eval (Sig.sphHonest rd SD p bb') (.mul (.v .bb) (.v (.rt i))) = bb' * gen ^ (SD.r.getD (16 + i) 0).toNat :=
  rfl

theorem sph_tab_junk (rd : K → Option E) (SD : Sig.SphData) (p bb' : E) :
    Tm.eval (Sig.sphHonest rd SD p bb') (.mul (.v .bb) (.v (.junk 0))) = bb' * gen ^ SD.byte 39 := rfl

/-! ## `sp_layer`, placed -/

theorem sp_layer_quiet : Stmt.quietList [] (fn% «sp_layer»).body = true := by decide +kernel

/-- `sp_layer`'s honest valuation at layer `l` of a signature, on the arguments `as`: the map's at the
layer's honest names. -/
noncomputable def slSigma (read : K → Option E) (pk : Sphincs.PublicKeyFields) (m : HashSig.Message)
    (sig : Sphincs.SignatureFields) (l : ℕ) (as : List E) : Val :=
  Sig.slMap.sig (Sig.slHonest read ((Sig.shData pk m sig).lbyte l)
    (fun k => ((Sig.shData pk m sig).lstream l).getD k 0) ((Sig.shData pk m sig).byte (38 - l))
    (as.getD 0 0) (as.getD 1 0) (as.getD 2 0) (as.getD 3 0) (as.getD 4 0))

/-- `slSigma` reads the first five arguments only. -/
theorem slSigma_take (read : K → Option E) (pk : Sphincs.PublicKeyFields) (m : HashSig.Message)
    (sig : Sphincs.SignatureFields) (l : ℕ) (as : List E) :
    slSigma read pk m sig l (as.take 5) = slSigma read pk m sig l as := by
  simp only [slSigma, List.getD_eq_getElem?_getD, List.getElem?_take]
  rfl

/-- **An honest call of `sp_layer`, placed, popping its layer's entries**, every node satisfying `Q`: at a
signing layer `l` of a verifying signature, any five arguments and the layer's window; `Q` asked at the
honest valuation `slSigma` only. -/
theorem spLayer_relAtInPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) {rd : Reader} {Q : FnId → Val → Prop}
    (hfree : Reader.freeOf rd.read = rd) (hm : ∀ i < 256, (rd.read (addressOfIndex i)).isSome = true)
    {pk : Sphincs.PublicKeyFields} {m : HashSig.Message} {sig : Sphincs.SignatureFields}
    (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true)
    {l : ℕ} (hl : l < Sphincs.layerCount) {as : List E} (has : as.length = 5)
    (hqs : ∀ σ es vs, σ = slSigma rd.read pk m sig l as → walk σ (fn% «sp_layer»).body = .ret es vs →
      (∀ e ∈ es, e.Holds rd σ) → Q fn_idx% «sp_layer» σ) (R : ℕ → Prop) (fp : ℕ) :
    RelAtInPE coreProgram fs cert rd Q R (fun _ => False) fp (fs fn_idx% «sp_layer») fn_idx% «sp_layer»
      (as ++ [gen ^ (Sig.shData pk m sig).byte (38 - l)]) [0, word ((Sig.shData pk m sig).byte (38 - l)) 0]
      (Sig.spLayerPops pk m sig l) := by
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨kc, _ | ⟨cell, _ | ⟨tok, _ | ⟨_, _⟩⟩⟩⟩⟩⟩ <;> simp at has
  obtain ⟨σ, hσ, hp, hb, es, vs, hw, hc, hpo⟩ :=
    Sig.sp_layer_honest (C := fun _ _ _ => True) (read := rd.read) hm hv hl a0 a1 kc cell tok
  rw [hfree] at hb hpo
  replace hb : Stmt.HoldsList (fun _ _ _ => True) rd σ (fn% «sp_layer»).body False
      (· = [0, word ((Sig.shData pk m sig).byte (38 - l)) 0]) := hb
  replace hw : walk σ (fn% «sp_layer»).body = .ret es vs := hw
  replace hp : (fn% «sp_layer»).params.map σ = [a0, a1, kc, cell, tok, gen ^ (Sig.shData pk m sig).byte (38 - l)] :=
    hp
  have hall := walk_quiet (σ := σ) (S := []) (fn% «sp_layer»).body sp_layer_quiet
  have hf := find_sp_layer'
  have hwf := coreProgram_wf _ (List.mem_of_find?_eq_some hf)
  have hpure0 := raw4_pure _ (by simp) _ hf
  have hqs' := hqs σ es vs hσ
  generalize fn% «sp_layer» = fn at hf hwf hpure0 hall hb hw hp hqs'
  have hsat := walk_sat (P := coreProgram) fn.body hwf hb
  rw [hw] at hsat
  have hpure := walk_pure (σ := σ) fn.body hpure0
  rw [hw] at hpure hall
  have hal : allocs σ es = [] := allocs_pure hpure
  have hes : ∀ e ∈ es, e.Holds rd σ := fun e he => (hsat.1 e he).1
  have h := relAtInPE_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd) (Q := Q)
    coreProgram_wf (R := R) (D := fun _ => False) (Dk := fun _ => False) (fp := fp) (N := 0) (pss := [])
    (ps := Sig.spLayerPops pk m sig l) hf (Or.inr hc) hp hw hsat.2 hes
    (by rw [allocDsts_pure hpure, hal]; rfl) (fun q hq => by rw [addrs_pure hpure] at hq; simp at hq)
    (by rw [hc]; exact ⟨rfl, fun _ h => h⟩) (fun A hA => ?_) (fun _ h => h.elim)
    (by rw [splice_nil_of_calls es hc]; exact hpo) (hqs' hw hes)
  · rw [hal, List.sum_nil, Nat.add_zero, Nat.add_zero] at h; exact h
  · obtain ⟨e, he, hea⟩ := List.mem_filterMap.mp hA
    have hq := hall e he
    cases e with
    | atom a =>
      cases a with
      | load => simp [Ev.quiet, atomQuiet] at hq
      | _ => simp [Ev.loadAddr?] at hea
    | _ => simp [Ev.loadAddr?] at hea

/-! ## The honest valuations -/

/-- The words layer `l`'s call of `sp_layer` passes, at the check's names `ρ`: its first five arguments. -/
noncomputable def l3ArgPairs (l : ℕ) : List (ℕ × Tm Sig.SphName) := ((l3ArgsOf l).map V.idx).zip ((Sig.spLayerArgs l).take 5)

theorem l3_argsOk : ∀ l < 3, (l3ArgsOf l).map (fun v => V.n v.idx) = l3ArgsOf l ∧
    Sig.termsOk Sig.sphMap (l3ArgPairs l) = true ∧
    ((l3ArgPairs l).all fun p => Sig.sphLo ≤ p.1 && p.1 < Sig.sphHi) = true ∧
    ((Sig.spLayerArgs l).take 5).length = 5 := by
  decide +kernel

/-- A list of values that are frame cells, paired with terms whose words they take, maps to those words. -/
theorem map_of_pairs {σ : Val} {ρ : Sig.SphName → E} :
    ∀ {A : List V} {B : List (Tm Sig.SphName)}, A.length = B.length → A.map (fun v => V.n v.idx) = A →
      (∀ k t, (k, t) ∈ (A.map V.idx).zip B → σ (.n k) = t.eval ρ) → A.map σ = B.map (Tm.eval ρ)
  | [], [], _, _, _ => rfl
  | a :: A, b :: B, hl, hn, hv => by
    simp only [List.map_cons, List.cons.injEq, List.zip_cons_cons, List.mem_cons] at hn hv ⊢
    refine ⟨?_, map_of_pairs (by simpa using hl) hn.2 fun k t h => hv k t (Or.inr h)⟩
    rw [← hn.1]
    exact hv _ _ (Or.inl rfl)
  | [], _ :: _, hl, _, _ | _ :: _, [], hl, _, _ => by simp at hl

/-- **Layer `l`'s call's first five words at the check's honest valuation** are its argument terms'. -/
theorem l3_args {σ : Val} {ρ : Sig.SphName → E} {l : ℕ} (hl : l < 3) :
    (l3ArgsOf l).map (Sig.sphPatch σ ρ) = ((Sig.spLayerArgs l).take 5).map (Tm.eval ρ) := by
  obtain ⟨hn, hok, hr, hlen⟩ := l3_argsOk l hl
  have hl5 := l3ArgsOf_length l hl
  unfold l3ArgPairs at hok hr
  generalize l3ArgsOf l = A at hn hok hr hl5 ⊢
  generalize (Sig.spLayerArgs l).take 5 = B at hok hr hlen ⊢
  refine map_of_pairs (by rw [hl5, hlen]) hn fun k t h => ?_
  have hb : Sig.sphLo ≤ k ∧ k < Sig.sphHi := by simpa using List.all_eq_true.mp hr _ h
  rw [Sig.sphPatch, ite_eq_left ⟨rfl, rfl, hb.1, hb.2⟩]
  exact Sig.termsOk_sound hok ρ h

/-- **`Q` at `main_loop3`'s honest valuations**: those of its iterations on a verifying signature, the
check's names honest. -/
def SphHonestQ (rd : Reader) (Q : FnId → Val → Prop) : Prop :=
  ∀ (σ0 : Val) (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields),
    Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true →
    ∀ p bb σ, σ = Sig.sphPatch σ0 (Sig.sphHonest rd.read (Sig.shData pk m sig) p bb) → ∀ es vs,
      walk σ (fn% «main_loop3»).body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) → Q fn_idx% «main_loop3» σ

/-- **`Q` at `sp_layer`'s honest valuations**: those of `main_loop3`'s calls, layer `l` of a verifying
signature on the words of its arguments' terms at the check's honest names. -/
def SpLayerHonestQ (rd : Reader) (Q : FnId → Val → Prop) : Prop :=
  ∀ (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (sig : Sphincs.SignatureFields),
    Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true →
    ∀ (p bb : E) (l : ℕ), l < 3 → ∀ σ es vs,
      σ = slSigma rd.read pk m sig l ((Sig.spLayerArgs l).map (Tm.eval (Sig.sphHonest rd.read (Sig.shData pk m sig) p bb))) →
      walk σ (fn% «sp_layer»).body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) → Q fn_idx% «sp_layer» σ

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
      gen ^ s * gen ^ s, gen ^ tb * (gen ^ s * gen ^ s)].getD (v.idx - 7) 0
  else if Sig.sphHi ≤ v.idx then
    [word 2 0, gen ^ j * word 2 0, gen ^ j * word 2 0 + gen ^ nrs, word 2 0,
      gen ^ j * word 2 0].getD (v.idx - Sig.sphHi) 0
  else 0

/-- The values of a block lie off the check's, `sphLo ..< sphHi`. -/
def offSeg3 (ss : List Stmt) : Bool :=
  (Stmt.valsList ss).all fun v => decide (v.idx < Sig.sphLo) || decide (Sig.sphHi ≤ v.idx)

/-- **Iteration `j`'s entries**: its raw index, then its signature's check's. -/
noncomputable def l3Pops {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout} (D : RawSData nrs Y X nrx cv tb bb Lin) (j : ℕ) : List Pop :=
  ("sp_raw_index", [gen ^ D.slot j]) :: Sig.spSegPops (D.pk j) (D.msg j) (D.sig j)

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
  have hf := find_loop3'
  have hwf := coreProgram_wf _ (List.mem_of_find?_eq_some hf)
  have hpure0 := raw4_pure _ List.mem_cons_self _ hf
  have hq' := hq σ0 _ _ _ hv (σ0 Sig.sphSigner) (σ0 Sig.sphBb) σ' hσ'
  generalize fn% «main_loop3» = fn at hf hwf hpure0 hlok hw hbody hpar hq'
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
  have hlayer : ∀ l < 3, ∀ b, RelAtInPE coreProgram fs cert rd (Q rd) (fun _ => False) (fun _ => False) b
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
    have h := spLayer_relAtInPE fs cert (Q := Q rd) hfree hm hv (l := l) (lt_of_lt_of_le hl3 (by decide))
      (as := (l3ArgsOf l).map σ') (by rw [List.length_map, l3ArgsOf_length l hl3])
      (fun σl es vs hσl => hqs _ _ _ hv (σ0 Sig.sphSigner) (σ0 Sig.sphBb) l hl3 σl es vs
        (by rw [hσl, hσ', l3_args hl3, List.map_take, slSigma_take, hρ])) (fun _ => False) b
    simp only [l3CallOf, List.map_append, List.map_cons, List.map_nil, hw', ht, hb]
    exact h
  have hps : splice rd σ' es ([Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 0,
      Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 1, Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 2] ++ [pt]) =
      l3Pops D j ++ pt := by
    have e7 : σ' (.n (val% «main_loop3» "off_hint")) = gen ^ D.slot j := by
      rw [hext.apply (k := val% «main_loop3» "off_hint") (by simp only [Sig.sphLo]; omega)]; rfl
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
    ⟨fs fn_idx% «sp_layer», 2 * fs fn_idx% «sp_layer», fun _ => False, fun _ => False, by ring, fun _ h => h.elim,
      hlayer 0 (by decide) _,
      fs fn_idx% «sp_layer», fs fn_idx% «sp_layer», fun _ => False, fun _ => False, by ring, fun _ h => h.elim,
      hlayer 1 (by decide) _,
      fs fn_idx% «sp_layer», 0, fun _ => False, fun _ => False, rfl, fun _ h => h.elim,
      hlayer 2 (by decide) _, rfl, fun _ h => h.elim⟩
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
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) j hj fp c).toP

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
  obtain ⟨hk', hs, e, -⟩ := plan_raw s.claims.sphincs ((hRawS s w).map (·.1.toClaim))
    (w.children.map (·.statement.claims.sphincs)) (k := j) (by simpa using hj)
  exact (List.getD_eq_getElem _ _ hs).trans (e.trans (List.getD_eq_getElem _ _ hk').symm)

/-- **`main_loop3`'s entries are the honest pushes' raw leanSPHINCS segment**, stream by stream. -/
theorem rawS_pops_sameStreams (fs : FnId → ℕ) (fp : ℕ) (hn : NodeRelation bytecode iv s w)
    (d0 : LeanSphincsClaim × Sphincs.Signature) :
    SameStreams ((List.range' 0 ((hRawS s w).length - 0)).flatMap (l3Pops (rawSD fs fp hn d0)))
      ((w.sphincsSignatures.zip (Coverage.coveragePlan s.claims.sphincs (w.sphincsSignatures.map (·.1.toClaim))
          (w.children.map (·.statement.claims.sphincs))).directSlots).flatMap
        (fun (c, slot) ↦ ("sp_raw_index", [Hints.count slot]) ::
            Hints.sphincsHints c.1.1.fields c.1.2 c.2.fields)) := by
  have hlen := plan_raw_length s.claims.sphincs (w.sphincsSignatures.map (·.1.toClaim))
    (w.children.map (·.statement.claims.sphincs))
  rw [List.length_map] at hlen
  rw [flatMap_range_getD _ _ d0 0 _ hlen.ge, Nat.sub_zero, ← List.range_eq_range']
  refine sameStreams_flatMap fun j hj => ?_
  have hj : j < (hRawS s w).length := List.mem_range.mp hj
  have e : gen ^ (rawSD fs fp hn d0).slot j = Hints.count ((sPlan s w).directSlots.getD j 0) := by
    show gen ^ (slotsOf (sPlan s w)).getD j 0 = _
    rw [rawSD_slot hj, gen_pow_count']
  have hv := (Sig.sphincs_verifyFields_iff _ _ _).mpr ((Sig.sphincs_verify_iff _ _ _).mp
    ((rawSD fs fp hn d0).verify j hj))
  rw [l3Pops, e]
  exact (SameStreams.refl [_]).append (Sig.sph_sameStreams hv)

end
end LeanVM.Guest.B1.Main
