/-
  Guest.Functions.Place.LqProofP

  `level_queries` complete placed at every specialization, with its pops: the cap's and the flags' words, the distinct positions' count, its opened positions' entries and its repeats'.
-/

module

import Guest.Functions.Place.LqProof
public import Guest.Functions.Place.LqAtOP
public import Guest.Functions.Place.LqWords
import Guest.Functions.Opening.CapPlacedE
public import Guest.Functions.Opening.LeafPops
import Guest.Functions.Common.NoWitMute
import Guest.StmtsAppend
public import Guest.Functions.Whir.HelperT
public import Guest.Functions.Place.OsMean
public import Guest.Memory.NoWitness
import Guest.Functions.Place.LpProof
public import Guest.Functions.Place.HelperAtPE
import Guest.Memory.GuestWf
import Guest.Functions.Whir.HelperAll
import Guest.Functions.Whir.LqSound
import Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# `level_queries`, placed with its pops

`LqProof`'s walk with `kidsFromInP_of_kidsEP` and `relAtInP_of_walk`: `verify_merkle_cap` pops nothing (`mc_noWit`), `opening_queries` its opened positions' entries (`OqCompleteDEP`), `level_repeats` its repeats' (`level_repeats_completeAtEP`), the final level's `final_folds` nothing, and the body the cap's and the flags' heap words and the hinted count (`lq_splice`, `words_heap_of_reads`).

* `OqCompleteDEPE`: `OqCompleteDEP` by a tree every node of which satisfies a node predicate `Qn`
  (`OqCompleteDEP.toDEPE`: at the true one);
* `LqAtEP`: `level_queries` at an entry of `lqTable`, placed, popping `lqPopsE`, by a tree of exactly `lqN` words (`toE`);
  `LqAtEPE`: by a tree every node of which satisfies a node predicate `Qn`;
* `lq_placedEPE`: one specialization, from its callees' placed statements, `Qn` at its node and at every valid tree
  of `verify_merkle_cap` on its meaning, of `level_repeats` and of `final_folds`.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash Common
open Common.Parameters
open LeanVM.Protocol.Verifier hiding Layout
open Pcs.Verifier

@[expose] public section

/-- **`OqCompleteDEP` by a tree every node of which satisfies `Qn`.** -/
def OqCompleteDEPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (name loop first : FnId) (s : Oq)
    (Qn : FnId → Val → Prop) : Prop :=
  ∀ (κ : ℕ) (Lin : Main.Layout) (N cd n odd z : ℕ) (ecap eflags ecoefs equeries etabs : ℕ)
    (zeros : E) (rounds : List FoldRound) (slot tie qs eb : ℕ → ℕ) (rows : ℕ → List K)
    (sibs : ℕ → List Digest256), 8 ≤ κ → 1 ≤ n → n ≤ 2 ^ κ → cd ≤ 8 → odd ≤ s.base →
    2 * N + 2 < ordG → rounds.length = s.folds →
    (s.base = 1 → z < l0Zeros ∧ zeros = gen ^ z ∧
      ∀ k < oqCount odd s.base N, (rows k).take z = List.replicate z 0) →
    OqStatic s cd n slot tie qs rows sibs (oqCount odd s.base N) →
    OqLinReg (RegionL Lin) s cd ecap eflags ecoefs equeries etabs slot tie qs eb
      (oqCount odd s.base N) →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      OqLinMem rd s cd (ofK (Common.Parameters.addressOfIndex ecap))
        (ofK (Common.Parameters.addressOfIndex eflags)) (ofK (Common.Parameters.addressOfIndex ecoefs))
        (ofK (Common.Parameters.addressOfIndex equeries)) (ofK (Common.Parameters.addressOfIndex etabs)) rounds
        slot tie qs rows sibs eb (oqCount odd s.base N)) →
    CompleteAtEPE fs cert κ name Lin
      [ofK (Common.Parameters.addressOfIndex ecap), ofK (Common.Parameters.addressOfIndex eflags),
        ofK (Common.Parameters.addressOfIndex ecoefs), ofK (Common.Parameters.addressOfIndex equeries),
        ofK (Common.Parameters.addressOfIndex etabs), gen ^ N, gen ^ odd, gen ^ (n - 1), zeros]
      (Returns []) (oqBound fs name loop s.base N + oqRowsB fs first s.base z odd N)
      (fun _ => oqPops s z slot tie (oqQW qs rows sibs) odd N) Qn

theorem OqCompleteDEP.toDEPE {fs : FnId → ℕ} {cert : FnId → V → ℕ} {name loop first : FnId} {s : Oq}
    (h : OqCompleteDEP fs cert name loop first s) : OqCompleteDEPE fs cert name loop first s fun _ _ ↦ True :=
  fun κ Lin N cd n odd z ecap eflags ecoefs equeries etabs zeros rounds slot tie qs eb rows sibs h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11 ↦
  (h κ Lin N cd n odd z ecap eflags ecoefs equeries etabs zeros rounds slot tie qs eb rows sibs h1 h2 h3 h4 h5 h6 h7
    h8 h9 h10 h11).withEvery fun _ _ _ t _ _ _ _ _ ↦ Tree.every_true t


/-! ## Callees that pop nothing -/

/-- **A function without witness hints in its subtree, placed by exactly `n` words, pops nothing.** -/
theorem completeAtEP_of_noWit {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {n : ℕ} (hg : NoWitG f)
    (h : CompleteAtE fs cert κ f Lin args Out n) :
    CompleteAtEP fs cert κ f Lin args Out n (fun _ ↦ []) := fun fp ↦
  let ⟨Lown, rets, Lout, ho, hw, hd, hr⟩ := h fp
  ⟨Lown, rets, Lout, ho, hw, hd, fun rd hl hm ↦ by
    obtain ⟨t, ht, -⟩ := (hr rd hl hm).relAtInT
    exact ⟨t, ht, pops_nil_of_noWitness hg ht.2.1 ht.1 rd⟩⟩

/-- Function `j`, named `g`, has neither a witness hint nor a callee, by the recursors (`noWitLR`, `calleeOkLR`). -/
private noncomputable def leafNoWitB (j : ℕ) (g : FnId) : Bool :=
  match coreProgram[j]? with
  | none => false
  | some fn => Nat.beq fn.id g && noWitLR fn.body && calleeOkLR (fun _ ↦ false) fn.body && (Data.calleesJ j).isEmpty

private theorem noWitG_of_leafB {j : ℕ} {g : FnId} (h : leafNoWitB j g = true) : NoWitG g := by
  unfold leafNoWitB at h
  rcases hj : coreProgram[j]? with _ | fn
  · rw [hj] at h; cases h
  rw [hj] at h
  simp only [Bool.and_eq_true, Nat.beq_eq, noWitLR_eq, calleeOkLR_eq, List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨rfl, hw⟩, hc⟩, hk⟩ := h
  refine ⟨1, j, by rw [hj]; rfl, ?_⟩
  rw [noWitJ, hj]
  simp only [hw, hk, Bool.true_and, List.all_nil, Bool.and_true, List.all_eq_true]
  exact fun g' hg' ↦ absurd (hc g' hg') Bool.false_ne_true

/-- **`verify_merkle_cap` has no witness hint**, at every deployed depth. -/
theorem mc_noWit : ∀ p ∈ merkleCapNames, NoWitG p.1 := by
  intro p hp
  simp only [merkleCapNames, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L2») (by decide +kernel)
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L3») (by decide +kernel)
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L4») (by decide +kernel)
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L5») (by decide +kernel)
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L6») (by decide +kernel)
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L7») (by decide +kernel)
  · exact noWitG_of_leafB (j := idx% «verify_merkle_cap__L8») (by decide +kernel)

theorem mc_noWit_of_kind {cd : ℕ} (hK : osKindOf (merkleCapName cd) = some (.cap cd)) :
    NoWitG (merkleCapName cd) := by
  have he := osKindEntry_ok hK
  simp only [osKindEntryOk, decide_eq_true_eq] at he
  exact mc_noWit _ he

/-! ## The body's entries -/

section
variable {rd : Reader} {σ : Val}

theorem osPowSteps_noWit (x : ℕ) : ∀ (ds : List Bool) (acc k : ℕ), noWit (osPowSteps x ds acc k).1 = true
  | [], _, _ => rfl
  | d :: ds, acc, k => by
    unfold osPowSteps
    split
    · show noWit ([osMul k acc acc, osMul (k + 1) k x] ++ _) = true
      rw [noWit_append, osPowSteps_noWit x ds]; rfl
    · show noWit ([osMul k acc acc] ++ _) = true
      rw [noWit_append, osPowSteps_noWit x ds]; rfl

/-- **A heap hint's words are the memory's** at its pointer. -/
theorem words_heap_of_reads {p : V} {P : E} {ws : List E} (hp : σ p = P)
    (hr : ReadsAt rd P ws) : Dest.words rd σ (.heap p 0 ws.length) = ws :=
  List.ext_getElem (by simp [Dest.words]) fun k _ h2 => by simp [Dest.words, hp, (hr k h2).2]

/-- The distinct positions' count's entry, as the head hints it. -/
def lqCountE (σ : Val) (base : ℕ) : List Pop :=
  [("merkle_distinct", if base = 1 then [σ (.n 10), σ (.n 11)] else [σ (.n 10)])]

/-- `level_queries`' head pops the count, then its cap check's entries. -/
theorem lqHead_splice (q base cd : ℕ) (kc : List Pop) :
    SplicePops rd σ (lqHead q base cd) [kc] (lqCountE σ base ++ kc) := by
  by_cases hb : base = 1
  · simp only [lqHead, lqCountE, hb, ↓reduceIte]
    exact SplicePops.congr_pops (SplicePops.congr_ks
      ((((SplicePops.of_fallPops (FallPops.atom _)).append
        (SplicePops.of_fallPops (ss := [osMul 12 10 10, osMul 13 12 11, osCst 14 (gw (ligPosCap - 1)),
          .atom (.rangeCheck (.n 10) (.n 15) (.n 16) (.n 17) (.n 14))]) (fallPops_noWit σ rfl))).append
        (SplicePops.call _ _ _ kc)).append
        (SplicePops.of_fallPops (ss := [osCst 20 (gw (2 ^ (cd + 1))), osMul 21 7 20, osCst 22 (gw (2 ^ cd)),
          osMul 23 9 22, osCst 24 (gw (q - 1))]) (fallPops_noWit σ rfl))) (by simp)) (by simp [Atom.pops, Hint.pops, Dest.words])
  · simp only [lqHead, lqCountE, hb, ↓reduceIte]
    exact SplicePops.congr_pops (SplicePops.congr_ks
      ((((SplicePops.of_fallPops (FallPops.atom _)).append
        (SplicePops.of_fallPops (ss := [osCst 11 (gw (ligPosCap - 1)),
          .atom (.rangeCheck (.n 10) (.n 12) (.n 13) (.n 14) (.n 11))]) (fallPops_noWit σ rfl))).append
        (SplicePops.call _ _ _ kc)).append
        (SplicePops.of_fallPops (ss := [osCst 17 (gw (2 ^ (cd + 1))), osMul 18 7 17, osCst 19 (gw (2 ^ cd)),
          osMul 20 9 19, osCst 21 (gw 0), osCst 22 (gw (q - 1))]) (fallPops_noWit σ rfl))) (by simp)) (by simp [Atom.pops, Hint.pops, Dest.words])

/-- `level_queries`' calls after its head pop their callees' entries, the final level's last. -/
theorem lqCalls_splice (q base folds leaf d cd mu nhs hbits fin : ℕ) (ko kr : List Pop)
    (kfs : List (List Pop)) (hk : kfs.length = if fin = 1 then 1 else 0) :
    SplicePops rd σ (lqCalls q base folds leaf d cd mu nhs hbits fin) (ko :: kr :: kfs)
      (ko ++ kr ++ kfs.flatten) := by
  have h1 : SplicePops rd σ
      ([.call (oqName base folds leaf (d - cd))
          [.n (lqCapL base), .n (lqFlagsL base), .n 1, .n 3, .n 5, .n lqItersG, .n (lqOddG base),
            .n (lqLast base), .n 4] []] ++
        [osCst (lqAll base) (gw q), osMul (lqAll base) (lqAll base + 1) (lqDistinct base),
          osCst (lqAll base + 2) (gw (q - 1))] ++
        [.call levelRepeatsName [.n 3, .n (lqAll base + 1), .n (lqAll base + 2)] []])
      ([ko] ++ [] ++ [kr]) (ko ++ [] ++ kr) :=
    ((SplicePops.call _ _ _ ko).append (SplicePops.of_fallPops (fallPops_noWit σ rfl))).append
      (SplicePops.call _ _ _ kr)
  by_cases hfin : fin = 1
  · obtain ⟨kf, rfl⟩ : ∃ kf, kfs = [kf] := by
      rw [ite_eq_left hfin] at hk
      match kfs, hk with
      | [kf], _ => exact ⟨kf, rfl⟩
    have h2 := (h1.append (SplicePops.of_fallPops (ss := [osCst (lqAll base + 3) (gw q)])
      (fallPops_noWit σ rfl))).append
      (SplicePops.call (finalFoldsName mu nhs hbits) [.n 3, .n 2, .n (lqAll base + 3)] [] kf)
    simp only [lqCalls, hfin, ↓reduceIte]
    exact SplicePops.congr_pops (SplicePops.congr_ks (by simpa using h2) (by simp)) (by simp)
  · obtain rfl : kfs = [] := List.length_eq_zero_iff.mp (by rw [hk, ite_eq_right hfin])
    simp only [lqCalls, hfin, ↓reduceIte]
    exact SplicePops.congr_pops (SplicePops.congr_ks (by simpa using h1) (by simp)) (by simp)

/-- The cap's and the flags' entries: `4·2^cd` cells at the cap's pointer `.n 7`, `2·2^cd` at the flags' `.n 9`. -/
def capPops (rd : Reader) (σ : Val) (cd : ℕ) : List Pop :=
  [("merkle_caps", Dest.words rd σ (.heap (.n lqCap) 0 (4 * 2 ^ cd))),
    ("merkle_cap_active", Dest.words rd σ (.heap (.n 9) 0 (2 ^ (cd + 1))))]

/-- **`level_queries`' events pop the cap, its flags and the count, then its callees' entries.** -/
theorem lq_splice {q base folds leaf d cd mu nhs hbits fin : ℕ} {fn : Fn}
    (hb : fn.body = lqBody q base folds leaf d cd mu nhs hbits fin) {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (kc ko kr : List Pop) (kfs : List (List Pop))
    (hk : kfs.length = if fin = 1 then 1 else 0) :
    splice rd σ es (kc :: ko :: kr :: kfs) =
      capPops rd σ cd ++ lqCountE σ base ++ kc ++ ko ++ kr ++ kfs.flatten := by
  have h := ((((((SplicePops.of_fallPops (ss := osHeap (4 * 2 ^ cd) 6) (rd := rd) (fallPops_noWit σ rfl)).append
      (SplicePops.of_fallPops (FallPops.atom
        (.hint (.witness "merkle_caps" (.heap (.n lqCap) 0 (4 * 2 ^ cd))))))).append
      (SplicePops.of_fallPops (ss := osHeap (2 ^ (cd + 1)) 8) (fallPops_noWit σ rfl))).append
      (SplicePops.of_fallPops (FallPops.atom
        (.hint (.witness "merkle_cap_active" (.heap (.n 9) 0 (2 ^ (cd + 1)))))))).append
      (lqHead_splice q base cd kc)).append
      (lqCalls_splice q base folds leaf d cd mu nhs hbits fin ko kr kfs hk)).append
      (SplicePops.of_fallPops (ss := [osCp (lqAll base + 3 + fin) (lqRoot base),
          osCp (lqAll base + 3 + fin + 1) (lqRoot base + 1)] ++
        (osPowSteps 0 (osPowDigits q) 0 (lqAll base + 3 + fin + 2)).1 ++
        [osCp (lqAll base + 3 + fin + 2 + osPowLen q)
          (osPowSteps 0 (osPowDigits q) 0 (lqAll base + 3 + fin + 2)).2])
        (fallPops_noWit σ (by rw [noWit_append, noWit_append, osPowSteps_noWit]; rfl)))
  have h' := SplicePops.congr_pops (SplicePops.congr_ks h (ks' := kc :: ko :: kr :: kfs) (by simp))
    (q := capPops rd σ cd ++ lqCountE σ base ++ kc ++ ko ++ kr ++ kfs.flatten)
    (by simp [capPops, Atom.pops, Hint.pops])
  rw [splice_of_body (ys := [.ret [.n (lqAll base + 3 + fin), .n (lqAll base + 4 + fin),
      .n (lqAll base + 5 + fin + osPowLen q)]]) (es' := [])
    (vs' := [.n (lqAll base + 3 + fin), .n (lqAll base + 4 + fin), .n (lqAll base + 5 + fin + osPowLen q)])
    (by rw [hb, lqBody, lqBodyA]; simp [List.append_assoc]) h' (by simp [walk, walk1, Out.seq]) rfl hw]
  exact List.append_nil _

end

/-! ## The statement -/

/-- **`level_queries` at an entry of `lqTable`, placed, popping `lqPopsE`, by a tree of exactly `lqN` words.** -/
def LqAtEP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId)
    (q base folds leaf d cd mu nhs hbits fin : ℕ) : Prop :=
  let s := lqOqS base folds leaf d cd
  ∀ (Lin : Layout) (lam : E) (ecoefs ehs equeries etabs : ℕ) (rounds : List FoldRound)
    (hsv : List E) (eb pq : ℕ → ℕ) (mk fd : ℕ → E) (D : ℕ) (slot tie qs : ℕ → ℕ)
    (rows : ℕ → List K) (sibs : ℕ → List Digest256) (other opener : ℕ → ℕ)
    (capW flW : List E) (r0 r1 : E) (z : ℕ) (zeros : E),
    rounds.length = s.folds →
    (s.base = 1 → z < l0Zeros ∧ zeros = gen ^ z ∧ ∀ j < D, (rows j).take z = List.replicate z 0) →
    LqStatic s cd q mu nhs hbits fin rounds hsv pq mk fd D slot tie qs rows sibs other opener →
    LqCaps s cd D capW flW r0 r1 qs rows sibs →
    LqReg (RegionL Lin) s cd q nhs fin ecoefs ehs equeries etabs eb →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      LqMem rd s cd q fin ecoefs ehs equeries etabs rounds hsv eb pq mk fd) →
    CompleteAtEP fs cert κ name Lin
      [lam, ofK (addressOfIndex ecoefs), ofK (addressOfIndex ehs), ofK (addressOfIndex equeries),
        zeros, ofK (addressOfIndex etabs)]
      (Returns [r0, r1, lam ^ q]) (lqN fs name q base folds leaf d cd mu nhs hbits fin z D)
      (fun _ => lqPopsE s q z capW flW D slot tie qs rows sibs other opener)

/-- **`LqAtEP` by a tree every node of which satisfies `Qn`.** -/
def LqAtEPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId)
    (q base folds leaf d cd mu nhs hbits fin : ℕ) (Qn : FnId → Val → Prop) : Prop :=
  let s := lqOqS base folds leaf d cd
  ∀ (Lin : Layout) (lam : E) (ecoefs ehs equeries etabs : ℕ) (rounds : List FoldRound)
    (hsv : List E) (eb pq : ℕ → ℕ) (mk fd : ℕ → E) (D : ℕ) (slot tie qs : ℕ → ℕ)
    (rows : ℕ → List K) (sibs : ℕ → List Digest256) (other opener : ℕ → ℕ)
    (capW flW : List E) (r0 r1 : E) (z : ℕ) (zeros : E),
    rounds.length = s.folds →
    (s.base = 1 → z < l0Zeros ∧ zeros = gen ^ z ∧ ∀ j < D, (rows j).take z = List.replicate z 0) →
    LqStatic s cd q mu nhs hbits fin rounds hsv pq mk fd D slot tie qs rows sibs other opener →
    LqCaps s cd D capW flW r0 r1 qs rows sibs →
    LqReg (RegionL Lin) s cd q nhs fin ecoefs ehs equeries etabs eb →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      LqMem rd s cd q fin ecoefs ehs equeries etabs rounds hsv eb pq mk fd) →
    CompleteAtEPE fs cert κ name Lin
      [lam, ofK (addressOfIndex ecoefs), ofK (addressOfIndex ehs), ofK (addressOfIndex equeries),
        zeros, ofK (addressOfIndex etabs)]
      (Returns [r0, r1, lam ^ q]) (lqN fs name q base folds leaf d cd mu nhs hbits fin z D)
      (fun _ => lqPopsE s q z capW flW D slot tie qs rows sibs other opener) Qn

theorem LqAtEPE.toEP {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {name : FnId}
    {q base folds leaf d cd mu nhs hbits fin : ℕ} {Qn : FnId → Val → Prop}
    (h : LqAtEPE fs cert κ name q base folds leaf d cd mu nhs hbits fin Qn) :
    LqAtEP fs cert κ name q base folds leaf d cd mu nhs hbits fin :=
  fun Lin lam ecoefs ehs equeries etabs rounds hsv eb pq mk fd D slot tie qs rows sibs other opener capW flW r0 r1
    z zeros h1 h2 h3 h4 h5 h6 ↦
  (h Lin lam ecoefs ehs equeries etabs rounds hsv eb pq mk fd D slot tie qs rows sibs other opener capW flW r0 r1 z
    zeros h1 h2 h3 h4 h5 h6).toEP

/-! ## The honest values -/

/-- `level_queries`' honest values before `λ`'s powers, after its parameters `pre`: the buffers'
sizes and pointers, the hinted counts `g^N` (and `g^odd` at level 0), the range check's words `rc`,
the root, the cap's leaves' and their flags' pointers, the repeats' count `g^R`, the root again. -/
noncomputable def lqVals (base fin cd q N odd R : ℕ) (pre : List E) (rc : E × E × E)
    (CAP FL r0 r1 : E) : List E :=
  pre ++ [gw (4 * 2 ^ cd), CAP, gw (2 ^ (cd + 1)), FL, gen ^ N] ++
    (if base = 1 then [gen ^ odd, gen ^ N * gen ^ N, gen ^ N * gen ^ N * gen ^ odd] else []) ++
    [gw (ligPosCap - 1), rc.1, rc.2.1, rc.2.2, r0, r1, gw (2 ^ (cd + 1)), CAP * gw (2 ^ (cd + 1)),
      gw (2 ^ cd), FL * gw (2 ^ cd)] ++
    (if base = 1 then [] else [gw 0]) ++ [gw (q - 1), gw q, gen ^ R, gw (q - 1)] ++
    (if fin = 1 then [gw q] else []) ++ [r0, r1]

/-- **The honest values, where the body and its calls read them.** -/
theorem lqVals_look {base fin : ℕ} (hb : base ≤ 1) (hf : fin ≤ 1) (cd q N odd R : ℕ)
    (lam cP hP qP zeros tP : E) (rc : E × E × E) (CAP FL r0 r1 : E) (T : List E) :
    (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1).length =
        lqAll base + 3 + fin + 2 ∧
      Val.ofArgs (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1 ++ T) (.n 0) = lam ∧
      Val.ofArgs (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1 ++ T) (.n 6) =
        gw (4 * 2 ^ cd) ∧
      Val.ofArgs (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1 ++ T) (.n lqCap) = CAP ∧
      Val.ofArgs (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1 ++ T) (.n 8) =
        gw (2 ^ (cd + 1)) ∧
      Val.ofArgs (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1 ++ T) (.n 9) = FL ∧
      (osParams 6).map (Val.ofArgs (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1 ++ T)) =
        [lam, cP, hP, qP, zeros, tP] ∧
      [V.n (lqRoot base), .n (lqRoot base + 1)].map
        (Val.ofArgs (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1 ++ T)) = [r0, r1] ∧
      [V.n (lqCapL base), .n (lqFlagsL base), .n 1, .n 3, .n 5, .n lqItersG, .n (lqOddG base),
          .n (lqLast base), .n 4].map
        (Val.ofArgs (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1 ++ T)) =
        [CAP * gw (2 ^ (cd + 1)), FL * gw (2 ^ cd), cP, qP, tP, gen ^ N,
          if base = 1 then gen ^ odd else gw 0, gw (q - 1), zeros] ∧
      [V.n 3, .n (lqAll base + 1), .n (lqAll base + 2)].map
        (Val.ofArgs (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1 ++ T)) =
        [qP, gen ^ R, gw (q - 1)] ∧
      (fin = 1 → [V.n 3, .n 2, .n (lqAll base + 3)].map
        (Val.ofArgs (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1 ++ T)) =
        [qP, hP, gw q]) ∧
      [V.n (lqAll base + 3 + fin), .n (lqAll base + 4 + fin)].map
        (Val.ofArgs (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1 ++ T)) = [r0, r1] ∧
      lqCountE (Val.ofArgs (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1 ++ T)) base =
        [("merkle_distinct", if base = 1 then [gen ^ N, gen ^ odd] else [gen ^ N])] := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with rfl | rfl <;>
    simp [ofArgs_n, lqVals, lqAll, lqRoot, lqCapL, lqFlagsL, lqOddG, lqLast, lqCap, lqItersG, lqCountE,
      osParams, List.range_succ]

/-- **The body up to `λ`'s powers holds at the honest values**: the count `g^N` in range (its
check's words `rc`), and `g^q = g^R·g^D`. -/
theorem lq_prefix_ok {base fin : ℕ} (hb : base ≤ 1) (hf : fin ≤ 1) {rd : Reader}
    (q folds leaf d cd mu nhs hbits N odd R : ℕ)
    (lam cP hP qP zeros tP : E) (rc : E × E × E) (CAP FL r0 r1 : E) (T : List E)
    (c1 : LoadHolds rd (gen ^ N) 0 rc.2.1) (c2 : gw (ligPosCap - 1) = gen ^ N * rc.1)
    (c3 : LoadHolds rd rc.1 0 rc.2.2)
    (hdiv : gw q = gen ^ R * (if base = 1 then gen ^ N * gen ^ N * gen ^ odd else gen ^ N)) :
    AllOk (fun _ _ _ ↦ True) rd
      (Val.ofArgs (lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] rc CAP FL r0 r1 ++ T))
      (osHeap (4 * 2 ^ cd) 6 ⧺
        [.atom (.hint (.witness "merkle_caps" (.heap (.n lqCap) 0 (4 * 2 ^ cd))))] ⧺
        osHeap (2 ^ (cd + 1)) 8 ⧺
        [.atom (.hint (.witness "merkle_cap_active" (.heap (.n 9) 0 (2 ^ (cd + 1)))))] ⧺
        lqHead q base cd ⧺ lqCalls q base folds leaf d cd mu nhs hbits fin ⧺
        [osCp (lqAll base + 3 + fin) (lqRoot base), osCp (lqAll base + 3 + fin + 1) (lqRoot base + 1)]) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with rfl | rfl <;>
    simp [osHeap, lqHead, lqCalls, lqAll, lqRoot, lqCapL, lqFlagsL, lqOddG, lqLast, lqDistinct, lqCap,
      lqItersG, allOk_cons, allOk_nil, Whir.StmtOk, Atom.Holds, osCst, osCp, osMul,
      ofArgs_n, lqVals] <;> exact ⟨⟨c1, c2, c3⟩, by simpa using hdiv⟩

/-- **`level_queries` at one specialization, placed, with its pops, by exactly `lqN` words, every node satisfying
`Qn`**, from its callees' placed statements: `Qn` at its node, and at every node of a valid tree of
`verify_merkle_cap` on its meaning, of `level_repeats` and of `final_folds`. -/
theorem lq_placedEPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} (hκ : 11 ≤ κ) {name : FnId}
    {q base folds leaf d cd mu nhs hbits fin : ℕ} {Qn : FnId → Val → Prop}
    (hlq : FnIs name (osParams 6) (lqBody q base folds leaf d cd mu nhs hbits fin))
    (hoq : OqCompleteDEPE fs cert (lqOqN base folds leaf d cd) (oqLoopOf (lqOqN base folds leaf d cd))
      (oqFirstOf (lqOqN base folds leaf d cd)) (lqOqS base folds leaf d cd) Qn)
    (hqn : ∀ σ, Qn name σ)
    (hqc : ∀ rd args rets, MeaningVerifyMerkleCap cd rd args rets → ∀ t : Tree, t.name = merkleCapName cd →
      t.Valid coreProgram rd args rets → t.Every Qn)
    (hqr : ∀ rd args rets (t : Tree), t.name = levelRepeatsName → t.Valid coreProgram rd args rets → t.Every Qn)
    (hqf : fin = 1 → ∀ rd args rets (t : Tree), t.name = finalFoldsName mu nhs hbits →
      t.Valid coreProgram rd args rets → t.Every Qn)
    (hff : fin = 1 → FnIs (finalFoldsName mu nhs hbits) (osParams 3) (Whir.ffBody (ffLoopK mu nhs hbits)) ∧
      FnIs (ffLoopK mu nhs hbits) (osParams 4) (Whir.ffLoopBody mu nhs hbits (ffLoopK mu nhs hbits)) ∧
      1 ≤ nhs ∧ hbits ≤ mu + 1 ∧ finalFoldsName mu nhs hbits ≠ levelRepeatsName)
    (hbase : (lqOqS base folds leaf d cd).base = base) (hb01 : base ≤ 1)
    (hcd8 : cd ≤ 8) (hK : osKindOf (merkleCapName cd) = some (.cap cd))
    (hpw : digitsVal (osPowDigits q) 1 = q) (hq1 : 1 ≤ q) (hqc : q < ligPosCap) (hfin01 : fin ≤ 1) :
    LqAtEPE fs cert κ name q base folds leaf d cd mu nhs hbits fin Qn := by
  unfold LqAtEPE
  simp only [lqOqS, lqOqN] at hoq hbase ⊢
  generalize hsh : (oqShapeOf (oqName base folds leaf (d - cd))).oq = s at hoq hbase ⊢
  intro Lin lam ecoefs ehs equeries etabs rounds hsv eb pq mk fd D slot tie qs rows sibs other opener
    capW flW r0 r1 z zeros hrl hz hst hcaps hreg hmem
  refine CompleteAtEPE.of_eq fun fp ↦ ?_
  obtain ⟨fn, hf, hps, hb⟩ := hlq
  have hnl : coreProgram.loop name = false := lq_notLoop hf hb
  obtain ⟨hD1, hDq, hOst, hslot, hrep, hfinS⟩ := hst
  obtain ⟨hcapL, hflL, hvmc, hcells⟩ := hcaps
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hreg
  obtain ⟨N, hNdef⟩ : ∃ N, N = lqIters base D := ⟨_, rfl⟩
  obtain ⟨odd, hodddef⟩ : ∃ o, o = lqOdd base D := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R, R = q - D := ⟨_, rfl⟩
  have hcnt : oqCount odd s.base N = D := by rw [hbase, hNdef, hodddef]; exact oqCount_lq hb01 D
  have hND : N + N * base + odd = D := by
    rw [hNdef, hodddef, lqIters, lqOdd]
    have := Nat.div_add_mod D (1 + base)
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm]; omega
  have hoddle : odd ≤ s.base := by
    rw [hbase, hodddef, lqOdd]
    have := Nat.mod_lt D (show 0 < 1 + base by omega)
    omega
  have hcap11 : ligPosCap ≤ 2 ^ 11 := by decide
  have hκ2 : (2 : ℕ) ^ 11 ≤ 2 ^ κ := Nat.pow_le_pow_right (by omega) hκ
  have hNle : N ≤ D := by
    have : N * base ≥ 0 := Nat.zero_le _
    omega
  set oqn := oqName base folds leaf (d - cd) with hoqn
  set vmcN := merkleCapName cd with hvmcN
  set ffn := finalFoldsName mu nhs hbits with hffn
  set capE := fp + fs name with hcapE
  set flE := capE + 4 * 2 ^ cd with hflE
  set b := flE + 2 * 2 ^ cd with hbdef
  set ecap := capE + 2 ^ (cd + 1) with hecap
  set eflags := flE + 2 ^ cd with heflags
  set CAP : E := ofK (addressOfIndex capE) with hCAP
  set FL : E := ofK (addressOfIndex flE) with hFL
  set cP : E := ofK (addressOfIndex ecoefs) with hcP
  set hP : E := ofK (addressOfIndex ehs) with hhP
  set qP : E := ofK (addressOfIndex equeries) with hqP
  set tP : E := ofK (addressOfIndex etabs) with htP
  set capsL : Layout := [(capE, capW), (flE, flW)] with hcapsL
  have h2cd : 2 ^ cd ≤ 256 := by
    have : 2 ^ cd ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hcd8
    omega
  have hc1 : 2 ^ (cd + 1) = 2 * 2 ^ cd := by rw [pow_succ]; ring
  have hO : ordG = 2 ^ 64 - 1 := rfl
  have hU : u128Bound = 2 ^ 128 := rfl
  have hCAPm : ofK (addressOfIndex ecap) = CAP * gen ^ (2 ^ (cd + 1)) := by
    rw [hCAP, ofK_addr_mul_gen_pow]
  have hFLm : ofK (addressOfIndex eflags) = FL * gen ^ (2 ^ cd) := by rw [hFL, ofK_addr_mul_gen_pow]
  have hgcap : gw (2 ^ (cd + 1)) = gen ^ (2 ^ (cd + 1)) := Whir.gw_eq (by rw [hU]; omega)
  have hgfl : gw (2 ^ cd) = gen ^ (2 ^ cd) := Whir.gw_eq (by rw [hU]; omega)
  have hgq1 : gw (q - 1) = gen ^ (q - 1) := Whir.gw_eq (by rw [hU]; omega)
  have hgq : gw q = gen ^ q := Whir.gw_eq (by rw [hU]; omega)
  have hgK : gw (ligPosCap - 1) = gen ^ (ligPosCap - 1) := Whir.gw_eq (by rw [hU]; omega)
  have hg0 : gw 0 = gen ^ odd ∨ base = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb01 with rfl | rfl
    · left
      have : odd = 0 := by omega
      rw [this]; exact Whir.gw_eq (by decide)
    · exact Or.inr rfl
  -- the callees
  set kv : Kid := ⟨vmcN, true, [CAP, FL], capsL, Returns [r0, r1]⟩ with hkv
  set ko : Kid := ⟨oqn, true, [ofK (addressOfIndex ecap), ofK (addressOfIndex eflags), cP, qP, tP,
    gen ^ N, gen ^ odd, gen ^ (q - 1), zeros], Lin ++ capsL, Returns []⟩ with hko
  set kr : Kid := ⟨levelRepeatsName, true, [qP, gen ^ R, gen ^ (q - 1)], Lin, Returns []⟩ with hkr
  set kf : Kid := ⟨ffn, true, [qP, hP, gen ^ q], Lin, Returns []⟩ with hkf
  have hkvDP : CompleteAtEPE fs cert κ vmcN capsL [CAP, FL] (Returns [r0, r1]) (fs vmcN) (fun _ => []) Qn := by
    refine CompleteAtEP.withEvery ?_ fun rd _ hm t rets' Lout ho hn hv ↦ ?_
    · refine completeAtEP_of_noWit (mc_noWit_of_kind hK)
        (verify_merkle_cap_completeAtE_of_kind (fs := fs) (cert := cert) hK κ [CAP, FL] [r0, r1] capsL ?_ ?_)
      · intro p hp t ht
        simp only [merkleCapSpec, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨capE + t, Main.addr_ofK _ _, (capE, capW), List.mem_cons_self, by omega, ?_⟩
          simp only at ht ⊢; rw [hcapL]; rw [pow_add] at ht; omega
        · refine ⟨flE + t, Main.addr_ofK _ _, (flE, flW), by simp [hcapsL], by omega, ?_⟩
          simp only at ht ⊢; rw [hflL]; omega
      · intro rd _ hm
        exact hvmc rd CAP FL (hm (capE, capW) List.mem_cons_self)
          (hm (flE, flW) (List.mem_cons_of_mem _ List.mem_cons_self))
    · obtain ⟨rfl, -⟩ := ho
      exact hqc rd _ _ (hvmc rd CAP FL (hm (capE, capW) List.mem_cons_self)
        (hm (flE, flW) (List.mem_cons_of_mem _ List.mem_cons_self))) t hn hv
  have hkoDP : CompleteAtEPE fs cert κ oqn (Lin ++ capsL)
      [ofK (addressOfIndex ecap), ofK (addressOfIndex eflags), cP, qP, tP, gen ^ N, gen ^ odd,
        gen ^ (q - 1), zeros] (Returns [])
      (oqBound fs oqn (oqLoopOf oqn) s.base N + oqRowsB fs (oqFirstOf oqn) s.base z odd N)
      (fun _ => oqPops s z slot tie (oqQW qs rows sibs) odd N) Qn := by
    refine hoq κ (Lin ++ capsL) N cd q odd z ecap eflags ecoefs equeries etabs zeros rounds slot tie qs
      (fun j ↦ eb (slot j)) rows sibs (by omega) hq1 (by omega) hcd8 hoddle (by omega) hrl
      (by rw [hcnt]; exact hz) (by rw [hcnt]; exact hOst) ?_ ?_
    · rw [hcnt]
      have hL : ∀ i, RegionL Lin i → RegionL (Lin ++ capsL) i := fun i ⟨q', hq, h1, h2⟩ ↦
        ⟨q', List.mem_append_left _ hq, h1, h2⟩
      refine ⟨fun l hl ↦ hL _ (hr1 l hl), fun e he ↦ hL _ (hr3 e he), fun j hj ↦ ?_⟩
      obtain ⟨hsl, hqj, -, -⟩ := hOst.1 j hj
      obtain ⟨p1, p2, p3, p4, p5⟩ := hr4 (slot j) hsl
      refine ⟨hL _ p1, hL _ p2, hL _ p3, hL _ p4, fun i hi ↦ hL _ (p5 i hi), fun _ ↦ ⟨?_, fun e he ↦ ?_⟩⟩
      · refine ⟨(flE, flW), List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self),
          Nat.le_add_right_of_le (Nat.le_add_right flE _), ?_⟩
        have := lq_flag_lt (pd := s.pd) (cd := cd) hqj
        simp only [heflags]; rw [hflL]; omega
      · refine ⟨(capE, capW), List.mem_append_right _ List.mem_cons_self,
          Nat.le_add_right_of_le (Nat.le_add_right capE _), ?_⟩
        have := lq_cap_lt (pd := s.pd) (cd := cd) hqj he
        simp only [hecap]; rw [hcapL]; omega
    · intro rd hl hm
      obtain ⟨hmL, hmC⟩ := Main.memL_append.mp hm
      have hC : ReadsAt rd CAP capW := hmC (capE, capW) List.mem_cons_self
      have hF : ReadsAt rd FL flW := hmC (flE, flW) (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨m1, -, m3, m4⟩ := hmem rd hl hmL
      rw [hcnt]
      refine ⟨m1, m3, fun j hj ↦ ?_⟩
      obtain ⟨hsl, hqj, -, hsb⟩ := hOst.1 j hj
      obtain ⟨n1, n2, n3, n4, n5⟩ := m4 (slot j) hsl
      obtain ⟨e1, e2, e3⟩ := hslot j hj
      obtain ⟨c1, c2, c3⟩ := hcells j hj
      rw [e1] at n1 n3; rw [e2] at n4; rw [e3] at n5
      have hnode : qwNode (oqQW qs rows sibs j) s.pd =
          climbD (merkleLeafDigest (rows j)) (qs j) (sibs j) := by
        simp only [qwNode, climbNode, oqQW]
        rw [← hsb, List.take_length]
      have hx0 := lq_cap_lt (pd := s.pd) (cd := cd) hqj (e := 0) (by omega)
      have hx1 := lq_cap_lt (pd := s.pd) (cd := cd) hqj (e := 1) (by omega)
      have hxf := lq_flag_lt (pd := s.pd) (cd := cd) hqj
      refine ⟨n1, n2, n3, n4, n5, fun _ ↦ ⟨?_, ?_, ?_⟩⟩
      · show LoadHolds rd (ofK (addressOfIndex ecap)) (2 * (qs j / 2 ^ s.pd)) _
        rw [hnode, hCAPm, loadHolds_mul_gen_pow, ← c1,
          show 2 ^ (cd + 1) + 2 * (qs j / 2 ^ s.pd) = 2 * (2 ^ cd + qs j / 2 ^ s.pd) by omega,
          List.getD_eq_getElem _ _ (by rw [hcapL]; omega)]
        exact hC _ _
      · show LoadHolds rd (ofK (addressOfIndex ecap)) (2 * (qs j / 2 ^ s.pd) + 1) _
        rw [hnode, hCAPm, loadHolds_mul_gen_pow, ← c2,
          show 2 ^ (cd + 1) + (2 * (qs j / 2 ^ s.pd) + 1) =
            2 * (2 ^ cd + qs j / 2 ^ s.pd) + 1 by omega,
          List.getD_eq_getElem _ _ (by rw [hcapL]; omega)]
        exact hC _ _
      · show LoadHolds rd (ofK (addressOfIndex eflags)) (qs j / 2 ^ s.pd) 1
        rw [hFLm, loadHolds_mul_gen_pow]
        have := hF (2 ^ cd + qs j / 2 ^ s.pd) (by rw [hflL]; exact hxf)
        rw [List.getElem_eq_getD 0, c3] at this
        exact this
  have hkrDP : CompleteAtEPE fs cert κ levelRepeatsName Lin [qP, gen ^ R, gen ^ (q - 1)] (Returns [])
      (lrpN fs R) (fun _ ↦ lrpPops R other opener) Qn := by
    refine CompleteAtEP.withEvery ?_ fun rd _ _ t rets' _ _ hn hv ↦ hqr rd _ rets' t hn hv
    · refine level_repeats_completeAtEP fs cert (n := q) (by omega) (by omega)
        (fun r hr ↦ ⟨(hrep r (hRdef ▸ hr)).1, (hrep r (hRdef ▸ hr)).2.1⟩) (fun rd hl hm r hr ↦ ?_)
        (fun r hr off hoff ↦ ?_)
      · obtain ⟨ho, hp, hmo, hmr, hpe, hfe⟩ := hrep r (hRdef ▸ hr)
        obtain ⟨-, -, -, m4⟩ := hmem rd hl hm
        obtain ⟨a1, -, -, a4, a5⟩ := m4 (opener r) hp
        obtain ⟨b1, -, -, b4, b5⟩ := m4 (other r) ho
        rw [hmo] at a4; rw [hmr] at b4; rw [hpe] at b1; rw [hfe] at b5
        exact ⟨a4, b4, ⟨_, a1, b1⟩, _, a5, b5⟩
      · obtain ⟨ho, hp, -⟩ := hrep r (hRdef ▸ hr)
        obtain ⟨a1, -, a3, a4, -⟩ := hr4 (opener r) hp
        obtain ⟨b1, -, b3, b4, -⟩ := hr4 (other r) ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        rcases hoff with rfl | rfl | rfl
        · exact ⟨a1, b1⟩
        · exact ⟨by rw [Nat.add_assoc, Nat.add_comm (opener r)]; exact a3,
            by rw [Nat.add_assoc, Nat.add_comm (other r)]; exact b3⟩
        · exact ⟨by rw [Nat.add_assoc, Nat.add_comm (opener r)]; exact a4,
            by rw [Nat.add_assoc, Nat.add_comm (other r)]; exact b4⟩
  have hkfDP : fin = 1 → CompleteAtEPE fs cert κ ffn Lin [qP, hP, gen ^ q] (Returns [])
      (lqFfN fs q mu nhs hbits fin) (fun _ ↦ []) Qn := by
    intro hfin
    obtain ⟨hf1, hf2, hnhs, hbits', -⟩ := hff hfin
    obtain ⟨hlen, hfd⟩ := hfinS hfin
    rw [lqFfN, ite_eq_left hfin]
    refine CompleteAtEP.withEvery ?_ fun rd _ _ t rets' _ _ hn hv ↦ hqf hfin rd _ rets' t hn hv
    · refine final_folds_completeAtEP fs cert hf1 hf2 hnhs hbits' (n := q) (by omega) hlen
        (Pos := fun k ↦ eOfNat (pq k)) (fun rd hl hm ↦ ?_) ⟨fun k hk ↦ ?_, fun c hc ↦ hr2 hfin c hc⟩
      · obtain ⟨-, m2, -, m4⟩ := hmem rd hl hm
        refine ⟨fun k hk ↦ (m4 k hk).1, fun k hk ↦ ?_, fun c hc ↦ m2 hfin c (by rw [hlen]; exact hc)⟩
        rw [← hfd k hk]; exact (m4 k hk).2.2.2.2
      · obtain ⟨a1, -, -, a4, -⟩ := hr4 k hk
        exact ⟨a1, by rw [Nat.add_assoc, Nat.add_comm k]; exact a4⟩
  -- the callees placed
  set nsK : Kid → ℕ := fun k ↦ if k.args.length = 2 then fs vmcN
    else if k.args.length = 9 then
      oqBound fs oqn (oqLoopOf oqn) s.base N + oqRowsB fs (oqFirstOf oqn) s.base z odd N
    else if k.f = levelRepeatsName then lrpN fs R else lqFfN fs q mu nhs hbits fin with hnsK
  have en3 : nsK kr = lrpN fs R := by simp [hnsK, hkr]
  have en4 : fin = 1 → nsK kf = lqFfN fs q mu nhs hbits fin := fun hfin ↦ by
    simp [hnsK, hkf, (hff hfin).2.2.2.2]
  obtain ⟨kfs, hkfs⟩ : ∃ l : List Kid, l = if fin = 1 then [kf] else [] := ⟨_, rfl⟩
  obtain ⟨pfs, hpfs⟩ : ∃ l : List (Reader → List Pop), l = if fin = 1 then [fun _ ↦ []] else [] :=
    ⟨_, rfl⟩
  have hKE : KidsEPE fs cert κ nsK Qn (kv :: ko :: kr :: kfs)
      ((fun _ => []) :: (fun _ => oqPops s z slot tie (oqQW qs rows sibs) odd N) ::
        (fun _ ↦ lrpPops R other opener) :: pfs) := by
    refine ⟨fun _ ↦ hkvDP, fun _ _ ↦ rfl, fun _ ↦ hkoDP, fun h ↦ by simp [hko] at h,
      fun _ ↦ en3 ▸ hkrDP, fun h ↦ by simp [hkr] at h, ?_⟩
    by_cases hfin : fin = 1
    · rw [hkfs, hpfs, ite_eq_left hfin, ite_eq_left hfin]
      exact ⟨fun _ ↦ en4 hfin ▸ hkfDP hfin, fun _ _ ↦ rfl, trivial⟩
    · rw [hkfs, hpfs, ite_eq_right hfin, ite_eq_right hfin]
      trivial
  obtain ⟨LK, outs, hOk, hWK, hDK, -, hKK⟩ := kidsFromInPE_of_kidsEPE (fs := fs) (cert := cert) κ nsK
    _ _ hKE b
  obtain ⟨NK, hNKd⟩ : ∃ n, n = kidsN fs nsK (kv :: ko :: kr :: kfs) := ⟨_, rfl⟩
  rw [← hNKd] at hWK hKK
  have hNK : NK = fs vmcN + ((oqBound fs oqn (oqLoopOf oqn) s.base N +
      oqRowsB fs (oqFirstOf oqn) s.base z odd N) + (lrpN fs R + lqFfN fs q mu nhs hbits fin)) := by
    rw [hNKd]
    by_cases hfin : fin = 1
    · rw [hkfs, ite_eq_left hfin]
      simp only [kidsN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, en3, en4 hfin]
      simp [hnsK, hkv, hko, hkr, hkf]
    · rw [hkfs, ite_eq_right hfin]
      simp only [kidsN, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, en3]
      simp [hnsK, hkv, hko, hkr, lqFfN, hfin]
  have hn : lqN fs name q base folds leaf d cd mu nhs hbits fin z D =
      fs name + (4 * 2 ^ cd + 2 * 2 ^ cd) + NK := by
    rw [hNK, hvmcN]
    unfold lqN
    simp only [lqOqN]
    rw [← hoqn, ← hNdef, ← hodddef, ← hRdef, hbase]
    ring
  obtain ⟨o1, o2, o3, os, rfl⟩ : ∃ o1 o2 o3 os, outs = o1 :: o2 :: o3 :: os := by
    match outs, hOk with
    | o1 :: o2 :: o3 :: os, _ => exact ⟨o1, o2, o3, os, rfl⟩
  obtain ⟨ho1, ho2, ho3, hos⟩ := hOk
  obtain ⟨e11, e12⟩ := ho1 rfl
  obtain ⟨e21, e22⟩ := ho2 rfl
  obtain ⟨e31, e32⟩ := ho3 rfl
  refine ⟨fs name + (4 * 2 ^ cd + 2 * 2 ^ cd) + NK, capsL ++ LK, [r0, r1, lam ^ q], [],
    ⟨rfl, rfl⟩, ?_, ?_, hn.symm, fun rd hlow hLm ↦ ?_⟩
  · intro q' hq'
    simp only [List.nil_append, List.mem_append, hcapsL, List.mem_cons, List.not_mem_nil,
      or_false] at hq'
    rcases hq' with (rfl | rfl) | hq'
    · simp only; omega
    · simp only; omega
    · have := hWK q' hq'; omega
  · have hc : DisjL (capsL ++ LK) := by
      unfold DisjL
      refine List.pairwise_append.mpr ⟨?_, hDK, fun x hx y hy ↦ Or.inl ?_⟩
      · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, List.pairwise_singleton _ _⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy
        left; simp only; omega
      · have := hWK y hy
        simp only [hcapsL, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> simp only <;> omega
    simpa using hc
  -- the honest values
  have hNlt : N < ligPosCap := by omega
  obtain ⟨c1, c2, c3⟩ := rc_complete_low hlow (K := ligPosCap) (e := N) (by omega) hNlt
  rw [← gen_pow_eq_ofK] at c1
  rw [← gen_pow_eq_ofK, ← gen_pow_eq_ofK, ← hgK] at c2
  have hdiv : gw q = gen ^ R * (if base = 1 then gen ^ N * gen ^ N * gen ^ odd else gen ^ N) := by
    rw [hgq]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb01 with rfl | rfl
    · rw [ite_eq_right (by decide), ← pow_add]; congr 1; omega
    · rw [ite_eq_left rfl, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  set L := osPowLen q with hL
  set PV := lqPowVals lam (osPowDigits q) 1 with hPV
  obtain ⟨hAl, hv0, h6, h7, h8, h9, hpar, hretsV, hargsO, hargsR, hargsF, hretsB, hcountE⟩ :=
    lqVals_look hb01 hfin01 cd q N odd R lam cP hP qP zeros tP (rcLow rd N ligPosCap) CAP FL r0 r1
      (PV ++ [lam ^ q])
  have hprefix := lq_prefix_ok hb01 hfin01 q folds leaf d cd mu nhs hbits N odd R lam cP hP qP zeros tP
    (rcLow rd N ligPosCap) CAP FL r0 r1 (PV ++ [lam ^ q]) c1 c2 c3 hdiv
  set A := lqVals base fin cd q N odd R [lam, cP, hP, qP, zeros, tP] (rcLow rd N ligPosCap) CAP FL r0 r1
    with hA
  set σ : Val := Val.ofArgs (A ++ (PV ++ [lam ^ q])) with hσ
  have hpl : PV.length = L := by rw [hPV, lqPowVals_length, hL, osPowLen]
  have hvP : ∀ j < L, σ (.n (lqAll base + 3 + fin + 2 + j)) = PV.getD j 0 := fun j hj ↦ by
    rw [hσ, ← hAl, ForwardEval.ofArgs_new, List.getD_append _ _ _ _ (by rw [hpl]; exact hj)]
  have hvk : σ (.n (lqAll base + 3 + fin + 2 + L)) = lam ^ q := by
    rw [hσ, ← hAl, ForwardEval.ofArgs_new, List.getD_append_right _ _ _ _ (by rw [hpl]), hpl, Nat.sub_self]
    rfl
  have hpow : AllOk (fun _ _ _ ↦ True) rd σ (osPowSteps 0 (osPowDigits q) 0 (lqAll base + 3 + fin + 2)).1 ∧
      σ (.n (osPowSteps 0 (osPowDigits q) 0 (lqAll base + 3 + fin + 2)).2) = lam ^ q := by
    have h := lq_powSteps_complete (C := fun _ _ _ ↦ True) (rd := rd) (σ := σ) 0
      (osPowDigits q) 0 (lqAll base + 3 + fin + 2) 1 (by rw [pow_one]) (fun j hj ↦ by
        rw [hv0] at hj ⊢; exact hvP j (by rw [← hpl]; exact hj))
    rw [hv0, hpw] at h
    exact h
  have hos' : (fin = 1 → ∃ o4, os = [o4] ∧ o4.1 = [] ∧ o4.2 = []) ∧ (¬ fin = 1 → os = []) := by
    refine ⟨fun hfin ↦ ?_, fun hfin ↦ ?_⟩
    · rw [hkfs, ite_eq_left hfin] at hos
      match os, hos with
      | [o4], h => exact ⟨o4, rfl, h.1 rfl⟩
    · rw [hkfs, ite_eq_right hfin] at hos
      match os, hos with
      | [], _ => rfl
  have hodd0 : (if base = 1 then gen ^ odd else gw 0) = gen ^ odd := by
    rcases hg0 with h | h
    · split
      · rfl
      · exact h
    · rw [ite_eq_left h]
  have hretsAll : [V.n (lqAll base + 3 + fin), .n (lqAll base + 4 + fin),
      .n (lqAll base + 5 + fin + osPowLen q)].map σ = [r0, r1, lam ^ q] := by
    have e : lqAll base + 5 + fin + osPowLen q = lqAll base + 3 + fin + 2 + L := by omega
    simp only [List.map_cons, List.map_nil]
    rw [e, hvk]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hretsB
    rw [hretsB.1, hretsB.2]
  -- the body holds
  have hholds : Stmt.HoldsList (fun _ _ _ ↦ True) rd σ fn.body False
      (fun r ↦ r = [r0, r1, lam ^ q]) := by
    rw [hb, lqBody, holdsList_flat_ret _ (lqBodyA_flat _ _ _ _ _ _ _ _ _ _)]
    refine ⟨?_, hretsAll⟩
    rw [lqBodyA]
    rw [allOk_append, allOk_append]
    refine ⟨⟨hprefix, hpow.1⟩, ?_⟩
    simp only [allOk_cons, allOk_nil, and_true, Whir.StmtOk, Atom.Holds, osCp]
    rw [hpow.2, ← hvk]
  -- the walk
  have hst' := lqPreB_straight q base folds leaf d cd mu nhs hbits fin
  have hwalk : walk σ fn.body = .ret ((lqPreB q base folds leaf d cd mu nhs hbits fin).flatMap
      (Main.slEvs σ)) [.n (lqAll base + 3 + fin), .n (lqAll base + 4 + fin),
        .n (lqAll base + 5 + fin + osPowLen q)] := by
    rw [hb, lqBody_pre]; exact Main.walk_straight σ _ _ hst'
  set es := (lqPreB q base folds leaf d cd mu nhs hbits fin).flatMap (Main.slEvs σ) with hes_def
  obtain ⟨i1, i2, i3, i4⟩ := Main.straight_parts σ _ hst'
  have hal : allocs σ es = [4 * 2 ^ cd, 2 * 2 ^ cd] := by
    rw [i2, lqPreB_allocs]
    simp only [List.map_cons, List.map_nil, Sum.elim_inr, h6, h8]
    rw [lp_logG_gw (by omega), lp_logG_gw (by omega), hc1]
  have hcalls : calls es =
      ⟨vmcN, [.n lqCap, .n 9], [.n (lqRoot base), .n (lqRoot base + 1)], true⟩ ::
      ⟨oqn, [.n (lqCapL base), .n (lqFlagsL base), .n 1, .n 3, .n 5, .n lqItersG, .n (lqOddG base),
        .n (lqLast base), .n 4], [], true⟩ ::
      ⟨levelRepeatsName, [.n 3, .n (lqAll base + 1), .n (lqAll base + 2)], [], true⟩ ::
      (lqFfCall base mu nhs hbits fin).map (Main.mkCall σ) := by
    rw [i4, lqPreB_calls]
    rfl
  have hLm' : MemL rd (capsL ++ LK ++ Lin) := by simpa using hLm
  have hLin : MemL rd Lin := fun q' hq' ↦ hLm' q' (List.mem_append_right _ hq')
  have hCaps : MemL rd capsL := fun q' hq' ↦ hLm' q' (List.mem_append_left _
    (List.mem_append_left _ hq'))
  have hLK : MemL rd LK := fun q' hq' ↦ hLm' q' (List.mem_append_left _ (List.mem_append_right _ hq'))
  have hes : ∀ e ∈ es, e.Holds rd σ := by
    have := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf))
      hholds
    rw [hwalk] at this
    exact fun e he => (this.1 e he).1
  have hown : ∀ i, RegionL capsL i → ownData cert fp (fp + fs name) name (allocs σ es) es i := by
    intro i ⟨q', hq', h1, h2⟩
    rw [hal]
    simp only [hcapsL, List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · exact Or.inl ⟨(4 * 2 ^ cd, fp + fs name), by simp [bases], by simp only at h1; omega,
        by simp only at h2 ⊢; omega⟩
    · exact Or.inl ⟨(2 * 2 ^ cd, fp + fs name + 4 * 2 ^ cd), by simp [bases], by simp only at h1; omega,
        by simp only at h2 ⊢; omega⟩
  have hK' := hKK rd σ (calls es) (fun i ↦ RegionL Lin i ∨ ownData cert fp (fp + fs name) name
      (allocs σ es) es i) (fun _ ↦ False) (by
      rw [hcalls]
      refine ⟨rfl, rfl, fun _ ↦ ⟨by show [σ (.n lqCap), σ (.n 9)] = _; rw [h7, h9], by rw [e11]; exact hretsV⟩, rfl, rfl,
        fun _ ↦ ⟨?_, by rw [e21]; rfl⟩, rfl, rfl, fun _ ↦ ⟨?_, by rw [e31]; rfl⟩, ?_⟩
      · refine hargsO.trans ?_
        rw [hodd0, hgcap, hgfl, hgq1, ← hCAPm, ← hFLm]
      · refine hargsR.trans ?_
        rw [hgq1]
      · by_cases hfin : fin = 1
        · obtain ⟨o4, rfl, e41, -⟩ := hos'.1 hfin
          rw [hkfs, ite_eq_left hfin, lqFfCall, ite_eq_left hfin]
          refine ⟨rfl, rfl, fun _ ↦ ⟨?_, by rw [e41]; rfl⟩, trivial⟩
          refine (hargsF hfin).trans ?_
          rw [hgq]
        · rw [hos'.2 hfin, hkfs, ite_eq_right hfin, lqFfCall, ite_eq_right hfin]
          trivial) hlow hLK (by
      have hkl : MemL rd (Kid.lins kfs) := by
        by_cases hfin : fin = 1
        · rw [hkfs, ite_eq_left hfin]; simpa [Kid.lins] using hLin
        · rw [hkfs, ite_eq_right hfin]; intro q' hq'; simp [Kid.lins] at hq'
      simp only [Kid.lins, List.flatMap_cons] at hkl ⊢
      exact Main.memL_append.mpr ⟨hCaps, Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨hLin, hCaps⟩,
        Main.memL_append.mpr ⟨hLin, hkl⟩⟩⟩) (by
      refine ⟨fun _ i hi ↦ Or.inl (Or.inr (hown i hi)), fun _ i hi ↦ ?_,
        fun _ i hi ↦ Or.inl (Or.inl hi), ?_⟩
      · obtain ⟨q', hq', h1, h2⟩ := hi
        rcases List.mem_append.mp hq' with hq' | hq'
        · exact Or.inl (Or.inl ⟨q', hq', h1, h2⟩)
        · exact Or.inl (Or.inr (hown i ⟨q', hq', h1, h2⟩))
      · by_cases hfin : fin = 1
        · obtain ⟨o4, rfl, -, -⟩ := hos'.1 hfin
          rw [hkfs, ite_eq_left hfin]
          exact ⟨fun _ i hi ↦ Or.inl (Or.inl hi), trivial⟩
        · rw [hos'.2 hfin, hkfs, ite_eq_right hfin]
          trivial)
  have hC : ReadsAt rd CAP capW := hCaps (capE, capW) List.mem_cons_self
  have hF : ReadsAt rd FL flW := hCaps (flE, flW) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpops : splice rd σ es ([] :: oqPops s z slot tie (oqQW qs rows sibs) odd N ::
      lrpPops R other opener :: pfs.map (· rd)) =
      lqPopsE s q z capW flW D slot tie qs rows sibs other opener := by
    have hpl' : (pfs.map (· rd)).length = if fin = 1 then 1 else 0 := by rw [hpfs]; split <;> rfl
    have hpf : (pfs.map (· rd)).flatten = [] := by rw [hpfs]; split <;> rfl
    rw [lq_splice hb hwalk _ _ _ _ hpl', hpf, capPops, hc1, ← hcapL, ← hflL, words_heap_of_reads h7 hC,
      words_heap_of_reads h9 hF, hcountE, lqPopsE, lqCapE, hbase, ← hNdef, ← hodddef, ← hRdef]
    simp
  have hrel := relAtInPE_of_walk (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd) (Q := Qn)
    (R := RegionL Lin) (D := RegionL [])
    (Dk := fun i ↦ False ∨ outRegion (kv :: ko :: kr :: kfs) (o1 :: o2 :: o3 :: os) i)
    (N := NK) (fp := fp) (args := [lam, cP, hP, qP, zeros, tP]) (rets := [r0, r1, lam ^ q])
    coreProgram_wf hf (Or.inl hnl) (by rw [hps]; exact hpar) hwalk hretsAll hes
    (by rw [hal, i1, lqPreB_allocs]; simp [bases, h7, h9, hCAP, hFL, hcapE, hflE])
    (fun q' hq' => by rw [i3, lqPreB_addrs] at hq'; simp at hq')
    (by
      have hb' : fp + fs name + (allocs σ es).sum = b := by
        rw [hal]; simp [hbdef, hflE, hcapE]; omega
      rw [hb']
      exact hK')
    (fun A' hA' => by
      rw [loadAddrs_straight σ _ hst', lqPreB_loads] at hA'
      simp at hA')
    (fun i hi => absurd hi (by simp [RegionL])) hpops (hqn σ)
  rw [hal, List.sum_cons, List.sum_cons, List.sum_nil, Nat.add_zero] at hrel
  exact hrel

/-- **`level_queries` is complete placed with its pops at every specialization, by exactly `lqN`
words, every node satisfying `Qn`**, its `opening_queries` placed so: `Qn` at its nodes, and at every node of a
valid tree of `verify_merkle_cap` on its meaning, of `level_repeats` and of `final_folds`. -/
theorem level_queries_completeAtEPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} (hκ : 11 ≤ κ)
    {Qn : FnId → Val → Prop}
    (hOQ : ∀ p ∈ openingQueriesLoops, OqCompleteDEPE fs cert p.1 p.2.1 p.2.2.1 p.2.2.2.oq Qn)
    (hqn : ∀ e ∈ lqTable, ∀ σ, Qn e.1 σ)
    (hqc : ∀ p ∈ merkleCapNames, ∀ rd args rets, MeaningVerifyMerkleCap p.2 rd args rets → ∀ t : Tree,
      t.name = p.1 → t.Valid coreProgram rd args rets → t.Every Qn)
    (hqr : ∀ rd args rets (t : Tree), t.name = levelRepeatsName → t.Valid coreProgram rd args rets → t.Every Qn)
    (hqf : ∀ e ∈ lqTable, e.2.2.2.2.2.2.2.2.2.2 = 1 → ∀ rd args rets (t : Tree),
      t.name = finalFoldsName e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 →
      t.Valid coreProgram rd args rets → t.Every Qn) :
    ∀ e ∈ lqTable,
      LqAtEPE fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 Qn := by
  intro e he
  obtain ⟨hoq, hbase, hb01, -, hcd8, hK, hpw, hq1, hqc', hfin01, hF⟩ := lqTable_facts e he
  have hcm := osKindEntry_ok hK
  simp only [osKindEntryOk, decide_eq_true_eq] at hcm
  refine lq_placedEPE fs cert hκ (lqTable_ok e he) (hOQ _ (oq_mem_of_entry hoq)) (hqn e he) (hqc _ hcm)
    hqr (hqf e he) (fun hfin ↦ ?_) hbase hb01 hcd8 hK hpw hq1 hqc' hfin01
  obtain ⟨hm, h1, h2, h3⟩ := hF hfin
  exact ⟨(lq_ff_fn hm).1, (lq_ff_fn hm).2, h1, h2, h3⟩

/-- **`level_queries` is complete placed with its pops at every specialization, by exactly `lqN`
words**, its `opening_queries` placed. -/
theorem level_queries_completeAtEP (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ : ℕ} (hκ : 11 ≤ κ)
    (hOQ : ∀ p ∈ openingQueriesLoops, OqCompleteDEP fs cert p.1 p.2.1 p.2.2.1 p.2.2.2.oq) :
    ∀ e ∈ lqTable,
      LqAtEP fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1
        e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.2 := fun e he ↦
  (level_queries_completeAtEPE fs cert hκ (fun p hp ↦ (hOQ p hp).toDEPE) (fun _ _ _ ↦ trivial)
    (fun _ _ _ _ _ _ t _ _ ↦ Tree.every_true t)
    (fun _ _ _ t _ _ ↦ Tree.every_true t) (fun _ _ _ _ _ _ t _ _ ↦ Tree.every_true t) e he).toEP

end
end LeanVM.Guest.Functions
