/-
  LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.SlotWalk

  The gap walk over whole slots: from an honest run's hinted gaps, every record of a frame loop holds a slot's offset.
-/

module

public import LeanVM.Guest.CoreMode.Fam.SlotPops
public import LeanVM.Guest.CoreMode.Fam.FamDefs
public import LeanVM.Guest.CoreMode.Fn.child_claim_list_mono.Data
public import LeanVM.Guest.B1.Digest.MonoWalk
public import LeanVM.Guest.B1.Digest.MonoLoop
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.CoreMode.Fam.ResT
import LeanVM.Guest.CoreMode.Fam.LoopTree
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Common.Find
import LeanVM.Core.Value.FieldBits
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Ring

/-!
# The gap walk over whole slots

The guest checks a gap to be an address and no more, so its walk may stand at any cell; the core route reads the table by
slots. An honest run's gaps are whole slots at every node (`EndExec.SlotQ`), so a frame moves the walk from a slot to a
slot (`slotW_slots`), and from a record at a slot every later record of a frame loop is at one (`loop_slots`, down the
loop's calls, `KidE`). `gapHints` reads the values the gaps are hinted into off the code.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Ref
open LeanVM.Core.Value (gen_pow_inj e_add_eq_zero_iff)
open LeanVM.Guest.B1 (loadHolds_unique loadHolds_mul_gen_pow)
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.CoreMode (slotStride)
open LeanVM.Guest.CoreMode.Own.child_claim_list_mono (cmSlot cmGap cmStride)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **Calls as trees of whole slots**: a valid tree of the callee, every node's hinted offsets whole slots. -/
def KidE (rd : Reader) : CallRel :=
  fun g args rets => ∃ t : Tree, t.Valid coreProgram rd args rets ∧ t.name = g ∧ t.Every SlotQ

theorem KidE.rel {rd : Reader} {g : FnId} {args rets : List E} (h : KidE rd g args rets) :
    coreProgram.Rel rd g args rets := by
  obtain ⟨t, hv, rfl, -⟩ := h
  exact Tree.Valid.rel t hv

theorem kidsValid_kidE {rd : Reader} : ∀ (σ : Val) (ks : List Tree) (cs : List Call),
    Tree.KidsValid coreProgram rd σ cs ks → Tree.EveryKids SlotQ ks → ∀ c ∈ cs, c.taken = true →
      KidE rd c.f (c.args.map σ) (c.rets.map σ)
  | _, [], [], _, _, _, hc, _ => (List.not_mem_nil hc).elim
  | σ, k :: ks, c :: cs, ⟨hn, hk, hks⟩, hE, c', hc', ht => by
      rw [Tree.EveryKids] at hE
      rcases List.mem_cons.mp hc' with rfl | hc'
      · rw [ite_eq_left ht] at hk
        exact ⟨k, hk, hn, hE.1⟩
      · exact kidsValid_kidE σ ks cs hks hE.2 c' hc' ht
  | _, [], _ :: _, h, _, _, _, _ => h.elim
  | _, _ :: _, [], h, _, _, _, _ => h.elim

/-- The value a gap is hinted into. -/
def gapHint : Atom → Option V
  | .hint (.witness s (.stack [v])) => if s = "child_claim_gap" then some v else none
  | _ => none

/-- **The values a body hints gaps into**, on every returning path, in order. -/
noncomputable def gapHints (fn : Fn) : List V := (Res.topAtoms fn.body).filterMap gapHint

/-- **A hinted gap is of whole slots.** -/
theorem gap_slots {f : FnId} {σ : Val} {fn : Fn} (hf : coreProgram.find? f = some fn) (hQ : SlotQ f σ) {es : List Ev}
    {vs : List V} (hw : walk σ fn.body = .ret es vs) {v : V} (hv : v ∈ gapHints fn) :
    ∃ e < 2 ^ 32, σ v = gen ^ (slotCells * e) := by
  obtain ⟨a, ha, hav⟩ := List.mem_filterMap.mp hv
  unfold gapHint at hav
  split at hav
  · next s v' =>
    split at hav
    · next hs =>
      cases hav; subst hs
      exact hQ fn hf es vs hw _ _ (topAtoms_on_path hw ha) (Or.inl rfl) _ (by simp)
    · cases hav
  · cases hav

/-! ## The walk's slots -/

theorem slotW_prod (slot0 : E) (gaps : List E) : ∀ n,
    slotW slot0 gaps n = slot0 * ((List.range n).map fun i => gaps.getD i 0).prod
  | 0 => by simp [slotW]
  | n + 1 => by
    rw [slotW, slotW_prod slot0 gaps n, List.range_succ, List.map_append, List.prod_append]
    simp [mul_assoc]

/-- **A walk of whole slots**: from the slot `s`, past `k` gaps of whole slots, the walk stands at slots `S j`,
increasing, `S k < s + k·2^32 + 1`. -/
theorem slotW_slots {slot0 entries : E} {gaps : List E} {k s : ℕ} (h0 : slot0 = entries * gen ^ (slotCells * s))
    (hg : ∀ j < k, ∃ e < 2 ^ 32, gaps.getD j 0 = gen ^ (slotCells * e)) :
    ∃ S : ℕ → ℕ, (∀ j ≤ k, slotW slot0 gaps j = entries * gen ^ (slotCells * S j)) ∧
      (∀ i j, i ≤ j → j ≤ k → S i ≤ S j) ∧ S k ≤ s + k * 2 ^ 32 := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ s, fun j hj ↦ ?_, fun _ _ _ _ ↦ le_rfl, by simp⟩
    obtain rfl : j = 0 := by omega
    exact h0
  | succ k ih =>
    obtain ⟨S, h1, h2, h3⟩ := ih fun j hj ↦ hg j (by omega)
    obtain ⟨e, he, hge⟩ := hg k (by omega)
    refine ⟨fun j ↦ if j ≤ k then S j else S k + e, fun j hj ↦ ?_, fun i j hij hj ↦ ?_, ?_⟩
    · dsimp only
      rcases Nat.lt_or_ge k j with h | h
      · obtain rfl : j = k + 1 := by omega
        rw [ite_eq_right (by omega), slotW, h1 k le_rfl, hge, mul_assoc, ← pow_add, ← Nat.mul_add]
      · rw [ite_eq_left h]; exact h1 j h
    · dsimp only
      split_ifs with hi hj'
      · exact h2 i j hij hj'
      · have := h2 i k hi le_rfl; omega
      · omega
      · exact le_rfl
    · dsimp only
      rw [ite_eq_right (by omega), Nat.succ_mul]
      omega

/-- **A walk's reads below its end**: `k` claims from the slot `s` of the table `entries`, their gaps whole slots, end at
the slot `P` past their own `k`; claim `jj` reads the slot `o < P + k`; and the table is nonzero. -/
theorem walk_reads {rd : Reader} (hm : MemOk rd) {k s : ℕ} {slot0 mark entries : E} {gaps cells : List E}
    (hcl : ∀ j < k, MonoClaimAt rd slot0 mark gaps j cells) (h0 : slot0 = entries * gen ^ (slotCells * s))
    (hg : ∀ j < k, ∃ e < 2 ^ 32, gaps.getD j 0 = gen ^ (slotCells * e)) (hk : 0 < k) :
    ∃ P ≤ s + k * 2 ^ 32, slotW slot0 gaps k = entries * gen ^ (slotCells * P) ∧ entries ≠ 0 ∧
      ∀ jj < k, ∃ o < P + k, slot0 * ((List.range (jj + 1)).map fun i => gaps.getD i 0).prod *
        gen ^ (slotCells * jj) = entries * gen ^ (slotCells * o) := by
  obtain ⟨S, h1, h2, h3⟩ := slotW_slots h0 hg
  refine ⟨S k, h3, h1 k le_rfl, ?_, fun jj hjj ↦ ⟨S (jj + 1) + jj, ?_, ?_⟩⟩
  · have := ne_zero_of_load hm (hcl 0 hk).2.1
    rw [h1 1 (by omega)] at this
    exact left_ne_zero_of_mul this
  · have := h2 (jj + 1) k (by omega) le_rfl; omega
  · rw [← slotW_prod, h1 (jj + 1) (by omega), mul_assoc, ← pow_add, ← Nat.mul_add]

/-! ## The frame loops -/

/-- **A frame loop's records at slots**: at a valid tree of the loop of whole slots, from the counter `g^q` to `g^n` over
the chain `ch`, whose records `q` to `n` all hold offsets at most `slotCells·N`, a record `q` at a slot puts every one
at a slot at most `N`. -/
theorem loop_slots {rd : Reader} (hm : MemOk rd) {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {m : Map MlName} {G nb : ℕ} {cS : E} (hcS : cS = gen ^ (slotCells * G)) (hG : 0 < G) (hGb : G ≤ 256)
    (hB : 17 * nb ≤ 2 * (claimCells * G)) {R : Reader → List E → List E → Prop} (hlink : m.checkC fn (mlpRef G nb cS f R) = true)
    (hpos : ownersAt m ((List.range G).map fun i => (cmGap + cmStride * i, .gap i)) = true)
    (hgap : gapHints fn = (List.range G).map fun i => .n (cmGap + cmStride * i)) {n N : ℕ} {ch mk entries : E}
    (hn : n < 2 ^ 32) (hN : N < 2 ^ 33) :
    ∀ (d q : ℕ), n = q + d → (∀ q', q ≤ q' → q' ≤ n → ∃ O ≤ slotCells * N, RecOk rd (monoRecAt ch q') entries O) →
      (∃ s ≤ N, RecOk rd (monoRecAt ch q) entries (slotCells * s)) → (0 < d → KidE rd f [gen ^ q, gen ^ n, ch, mk] []) →
      ∀ q', q ≤ q' → q' ≤ n → ∃ s ≤ N, RecOk rd (monoRecAt ch q') entries (slotCells * s) := by
  intro d
  induction d with
  | zero =>
    intro q hq _ h0 _ q' h1 h2
    obtain rfl : q' = q := by omega
    exact h0
  | succ d ih =>
    intro q hq hrec h0 hkid
    obtain ⟨t, hv, hname, hE⟩ := hkid (Nat.succ_pos d)
    cases t with
    | phantom g σ => exact hv.elim
    | node g σ bufs kids =>
    obtain rfl : g = f := hname
    obtain ⟨fn', hf', hp, es, vs, hw, hr, hes, hk⟩ := hv
    obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
    rw [Tree.every_node] at hE
    have hb : Stmt.HoldsList (KidE rd) rd σ fn.body False (· = []) := by
      refine holdsList_of_walk fn.body ?_
      rw [hw]
      refine ⟨fun e he => ⟨hes e he, fun g' a r hg => ?_⟩, hr⟩
      subst hg
      exact kidsValid_kidE σ kids (calls es) hk hE.2 _ (mem_calls_of_call he) rfl
    -- the body through its link
    obtain ⟨hd, K, hu, hpm, hbd⟩ := Map.checkC_parts hlink
    obtain ⟨hK, ep⟩ := Map.uses_fwd (σ := σ) hu ⟨fun _ _ => Map.rho_owner hd σ, fun k hk => by simp at hk⟩
    obtain ⟨hsat, -⟩ := Map.body_fwd _ _ _ _ hbd hK hb
    set ρ := m.rho σ
    have e2 : [gen ^ q, gen ^ n, ch, mk] = (mlpRef G nb cS g R).params.map ρ := by
      rw [← hp, ep, hpm, List.map_map]; exact List.map_congr_left fun _ _ => by simp only [Function.comp_apply, Tm.eval]
    simp only [mlpRef, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e2
    obtain ⟨hx, hnn, hch, hmk⟩ := e2
    rw [mlpRef, Cmd.satListC_append, Cmd.satListC_iff _ (mlFrame_callsOk G nb cS)] at hsat
    obtain ⟨hfr, hc⟩ := hsat
    simp only [Cmd.satListC_cons, Cmd.satListC_nil, and_true, Cmd.SatC] at hc
    obtain ⟨-, -, hcall⟩ := hc
    have hnx : Tm.eval ρ mlNext = gen ^ (q + 1) := by rw [mlNext_eval, ← hx, pow_succ]
    -- the frame moves the walk from a slot to a slot
    obtain ⟨h1, cells, -, -, hcl, hcv, -⟩ := mlFrame_fwdAt hB hfr
    rw [← hx, ← hch] at h1 hcv
    change LoadHolds rd (monoRecAt ch q) _ _ at h1 hcv
    obtain ⟨s, hs, hr0⟩ := h0
    have hgaps : ∀ j < G, ∃ e < 2 ^ 32, (mlGaps ρ G).getD j 0 = gen ^ (slotCells * e) := fun j hj ↦ by
      have hown : m.e (cmGap + cmStride * j) = (.v (.gap j), true) := by
        have := List.all_eq_true.mp hpos (cmGap + cmStride * j, .gap j)
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
        dsimp only at this
        split at this
        · next z hz => rw [hz, of_decide_eq_true this]
        · cases this
      obtain ⟨e, he, hge⟩ := gap_slots hf hE.1 hw (v := .n (cmGap + cmStride * j))
        (by rw [hgap]; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      refine ⟨e, he, ?_⟩
      rw [← hge, ← Map.rho_owner hd σ hown]
      simp [mlGaps, List.getD_eq_getElem?_getD, hj, ρ]
    obtain ⟨P, hP, hcvP, hent, -⟩ := walk_reads hm hcl (loadHolds_unique h1 hr0) hgaps hG
    rw [hcvP, hcS, mul_assoc, ← pow_add] at hcv
    have hnext := (loadHolds_mul_gen_pow _ _ _ _ _).mpr hcv
    rw [← monoRecAt_succ] at hnext
    obtain ⟨O, hO, hr1⟩ := hrec (q + 1) (by omega) (by omega)
    have hkb : G * 2 ^ 32 ≤ 256 * 2 ^ 32 := Nat.mul_le_mul_right _ hGb
    have hPO : slotCells * P + slotCells * G = O :=
      gen_pow_inj (by simp only [slotCells]; omega) (by simp only [slotCells] at hO; omega)
        (mul_left_cancel₀ hent (loadHolds_unique hnext hr1))
    have hs1 : ∃ s' ≤ N, RecOk rd (monoRecAt ch (q + 1)) entries (slotCells * s') :=
      ⟨P + G, by simp only [slotCells] at hO hPO; omega, by rw [Nat.mul_add, hPO]; exact hr1⟩
    have hrest := ih (q + 1) (by omega) (fun q' h1 h2 ↦ hrec q' (by omega) h2) hs1 fun hd0 ↦ by
      have hne : Tm.eval ρ (.add mlNext (.v .n)) ≠ 0 := by
        show Tm.eval ρ mlNext + ρ .n ≠ 0
        rw [hnx, ← hnn]
        intro h
        have := gen_pow_inj (by omega) (by omega) (e_add_eq_zero_iff.mp h)
        omega
      have := hcall hne
      simp only [List.map_cons, List.map_nil, hnx, Tm.eval, ← hnn, ← hch, ← hmk] at this
      exact this
    intro q' h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h
    · exact ⟨s, hs, hr0⟩
    · exact hrest q' h h2

set_option maxRecDepth 100000 in
/-- The gaps the frame loops hint. -/
theorem loop0_gaps : gapHints Fn.«child_claim_list_mono_loop0».core =
    (List.range claimBig).map fun i => .n (cmGap + cmStride * i) := by decide +kernel

set_option maxRecDepth 100000 in
theorem loop1_gaps : gapHints Fn.«child_claim_list_mono_loop1».core =
    (List.range claimGroup).map fun i => .n (cmGap + cmStride * i) := by decide +kernel

/-- **`child_claim_list_mono_loop0`'s records at slots** (`loop_slots`), from its first call. -/
theorem loop0_slots {rd : Reader} (hm : MemOk rd) {n N : ℕ} {ch mk entries : E} (hn : n < 2 ^ 32) (hN : N < 2 ^ 33)
    (hrec : ∀ q, q ≤ n → ∃ O ≤ slotCells * N, RecOk rd (monoRecAt ch q) entries O)
    (h0 : ∃ s ≤ N, RecOk rd (monoRecAt ch 0) entries (slotCells * s))
    (hk : 0 < n → KidE rd fn_idx% «child_claim_list_mono_loop0» [1, gen ^ n, ch, mk] []) :
    ∀ q, q ≤ n → ∃ s ≤ N, RecOk rd (monoRecAt ch q) entries (slotCells * s) := fun q hq ↦
  loop_slots hm (find% «child_claim_list_mono_loop0») cBig_eq (by decide) (by decide) (by decide)
    mlp_linked0 (by decide +kernel) loop0_gaps hn hN n 0 (by omega) (fun q' _ h ↦ hrec q' h) h0
    (by rw [pow_zero]; exact hk) q (Nat.zero_le _) hq

/-- **`child_claim_list_mono_loop1`'s records at slots** (`loop_slots`), from its first call. -/
theorem loop1_slots {rd : Reader} (hm : MemOk rd) {n N : ℕ} {ch mk entries : E} (hn : n < 2 ^ 32) (hN : N < 2 ^ 33)
    (hrec : ∀ q, q ≤ n → ∃ O ≤ slotCells * N, RecOk rd (monoRecAt ch q) entries O)
    (h0 : ∃ s ≤ N, RecOk rd (monoRecAt ch 0) entries (slotCells * s))
    (hk : 0 < n → KidE rd fn_idx% «child_claim_list_mono_loop1» [1, gen ^ n, ch, mk] []) :
    ∀ q, q ≤ n → ∃ s ≤ N, RecOk rd (monoRecAt ch q) entries (slotCells * s) := fun q hq ↦
  loop_slots hm (find% «child_claim_list_mono_loop1») cGroup_eq (by decide) (by decide) (by decide)
    mlp_linked1 (by decide +kernel) loop1_gaps hn hN n 0 (by omega) (fun q' _ h ↦ hrec q' h) h0
    (by rw [pow_zero]; exact hk) q (Nat.zero_le _) hq

end

end LeanVM.Guest.EndExec
