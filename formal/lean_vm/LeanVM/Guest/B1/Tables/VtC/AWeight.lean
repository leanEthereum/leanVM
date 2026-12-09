/-
  LeanVM.Guest.B1.Tables.VtC.AWeight

  **`verify_tables` is complete, placed, within its bound, by a tree within its weights**: its
  callees' weights by their certificates (`WeightLe`), `shared_selector_tables`' on its run length,
  the rounds loop's at the honest round count (at most `32`).
-/

module

public import LeanVM.Guest.Budget.Weighs
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
public import LeanVM.Guest.B1.Tables.VtC.Calls
public import LeanVM.Guest.B1.Tables.FlatLiftT
public import LeanVM.Guest.Memory.LoopPre
public import LeanVM.Guest.B1.Tables.VtC.ARelIn
import LeanVM.Guest.B1.Tables.VtC.Lift
public import LeanVM.Guest.B1.Tables.VtC.AMain
public import LeanVM.Guest.Budget.Static
public import LeanVM.Guest.B1.Tables.VtC.Kids
import LeanVM.Guest.Value.FieldBits

/-!
# `verify_tables` within its weights

For weights `ω i` (one per index `i`, an opcode's instructions per frame): `vtKidW ω Wss W10`,
a callee's tree, if `shared_selector_tables`', within `Wss i`, if `verify_tables_loop0`'s, within
`W10 i`, on every valid run (`Budget.WeighsLe`). `verify_tables`
complete, placed, within its bound (`ABound`), by a node of honest shape (`Budget.NodeHonest`) whose entered callees
are `vtKidW`, the shared tables' within `Wss` on every run length `g^n`, `n < 64`, the rounds loop
`K10w` an iteration (`Budget.LoopW`) at the honest round count `H.n ≤ 32`.
`vt_weight_le`: such a node, valid, weighs at most its frame's weight and
`vtBs (Kw i) (Wss i) (32 · K10w i)`, its other callees within their certificates'
`Kw i`. `verify_tables_completeAtTBWR`, `verify_tables_completeAtTBWR'`: by a tree within those weights, by a node whose valuation is the honest one at its own buffers, which the memory holds (`vtQn`: the group order's pointer, the round count), for what it pops.
-/

/-!
# `verify_tables`, placed

`VtBases.at B o`: the caller's buffers of `B`, the own buffers from `o`. `forall₂_length_le`: words
fit buffers of their lengths.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- The caller's buffers of `B`, the own buffers from `o`. -/
def VtBases.at (B : VtBases) (o : ℕ) : VtBases := { B with own := o }

theorem forall₂_length_le : ∀ l : List (List E),
    List.Forall₂ (fun c s => c.length ≤ s) l (l.map List.length)
  | [] => .nil
  | _ :: l => .cons le_rfl (forall₂_length_le l)

end
end LeanVM.Guest.B1.Tables

/-!
# `verify_tables`, placed, within its bound

The callees' words come as hypotheses in G7's forms: every statically bounded callee `g` of
`vtKidS` within a constant `Kf g` (`TotalLe`), `shared_selector_tables` within `Ksh` on a run
length `g^n`, `n < 64` (`TotalLeOn`), `verify_tables_loop0`'s run within `K10` words an iteration
and its one phantom frame (`TotalLeOn … LoopPre`). Call by call (`vtCallBnd`): a call's callee's
constant (`Ksh` for the shared tables), a dispatch's largest arm's, the rounds loop's run `vtRunB` at
the honest round count `n`. Here: a call of the body by its statement (`flatCalls_getElem`), and
the honest values around the rounds loop's call (`vt_loopVals`); `AWeight` proves the bound,
`fs fn_idx% «verify_tables» + Σ sizes + Σ vtBs + ifFrames`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- A statement other than a call sets up no frame. -/
theorem callSF_eq_none_of_callB {σ : Val} {s : Stmt} (h : callB s = false) : Stmt.callSF σ s = none := by
  cases s <;> first | rfl | simp [callB] at h

/-- A statement that sets up a frame is a call. -/
theorem callB_of_callSF {σ : Val} {s : Stmt} {tup : Option V × FnId × List V × List V}
    (h : Stmt.callSF σ s = some tup) : callB s = true := by
  cases s <;> first | rfl | simp [Stmt.callSF, Main.Stmt.callS] at h

/-- A call sets up a frame. -/
theorem exists_callSF_of_callB {σ : Val} {s : Stmt} (h : callB s = true) :
    ∃ tup, Stmt.callSF σ s = some tup := by
  cases s <;> first | exact ⟨_, rfl⟩ | simp [callB] at h

/-- A call's frame under `σ`, by its statement among the body's calls. -/
theorem flatCalls_getElem {σ : Val} : ∀ (pre : List Stmt) (i : ℕ) (c : Call),
    (flatCalls pre σ)[i]? = some c → ∃ s, (pre.filter callB)[i]? = some s ∧
      ∃ tup, Stmt.callSF σ s = some tup ∧ c = mkCall σ tup
  | [], _, _, h => by simp [flatCalls] at h
  | s :: ss, i, c, h => by
    cases hs : callB s
    · have hn : Stmt.callSF σ s = none := callSF_eq_none_of_callB hs
      have h' : (flatCalls ss σ)[i]? = some c := by
        simpa [flatCalls, List.filterMap_cons, hn] using h
      obtain ⟨s', h1, h2⟩ := flatCalls_getElem ss i c h'
      exact ⟨s', by simpa [List.filter_cons, hs] using h1, h2⟩
    · obtain ⟨tup, ht⟩ := exists_callSF_of_callB (σ := σ) hs
      rcases i with _ | i
      · simp only [flatCalls, List.filterMap_cons, ht, List.map_cons, List.getElem?_cons_zero,
          Option.some.injEq] at h
        exact ⟨s, by simp [hs], tup, ht, h.symm⟩
      · have h' : (flatCalls ss σ)[i]? = some c := by
          simpa [flatCalls, List.filterMap_cons, ht] using h
        obtain ⟨s', h1, h2⟩ := flatCalls_getElem ss i c h'
        exact ⟨s', by simpa [List.filter_cons, hs] using h1, h2⟩

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem getElem?_filter_mem {l : List Stmt} {p : Stmt → Bool} {i : ℕ} {s : Stmt}
    (h : (l.filter p)[i]? = some s) : s ∈ l ∧ p s = true := by
  have hm := List.mem_of_getElem? h
  exact ⟨List.mem_of_mem_filter hm, (List.mem_filter.mp hm).2⟩

/-- **The honest values around the rounds loop's call**: the round count `g^n`, the call's
condition `1 + g^n` and its counter's start `1`. -/
theorem vt_loopVals (H : VtHonest) (B B' : VtBases) (rd : Reader) :
    vtσ rd (vtW H B') (H.args B) (.n (val% «verify_tables» "g_zc_n")) = gen ^ H.n ∧
      vtσ rd (vtW H B') (H.args B) (.n (val% «verify_tables» "s67#1")) = 1 + gen ^ H.n ∧
      vtσ rd (vtW H B') (H.args B) (.n (val% «verify_tables» "s67#2")) = 1 := by
  have hl : (H.args B).length = 18 := rfl
  have g1 := vt_goodL (rd := rd) (w := vtW H B') hl (pos% «verify_tables» "g_zc_n")
    [.atom (.hint (.witness "zc_tau_max" (.stack [.n (val% «verify_tables» "g_zc_n")])))] (by decide +kernel)
  have g2 := vt_goodL (rd := rd) (w := vtW H B') hl (pos% «verify_tables» "s67#0")
    [.atom (.const (.n (val% «verify_tables» "s67#0")) (word 1 0)), .atom (.add (.n (val% «verify_tables» "s67#1")) (.n (val% «verify_tables» "s67#0")) (.n (val% «verify_tables» "g_zc_n"))),
      .atom (.const (.n (val% «verify_tables» "s67#2")) (word 1 0))] (by decide +kernel)
  have wn := (vtW_misc H B').2.1
  generalize vtW H B' = w at g1 g2 wn
  generalize vtσ rd w (H.args B) = σ' at g1 g2 ⊢
  simp only [GoodL, GoodS, fixNe, Good, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, and_true] at g1 g2
  obtain ⟨c0, a0, c1⟩ := g2
  have w : σ' (.n (val% «verify_tables» "g_zc_n")) = gen ^ H.n := by rw [g1]; exact wn
  exact ⟨w, by rw [a0, c0, w, word_one], by rw [c1, word_one]⟩

/-- **A callee of `verify_tables` within its weights**: the shared tables' within `Wss i`, the
rounds loop's within `W10 i`, on every valid run. -/
def vtKidW {ι : Type} (ω : ι → FnId → ℕ) (Wss W10 : ι → ℕ) (t : Tree) : Prop :=
  ∀ i, (t.name = fn_idx% «shared_selector_tables» → Budget.WeighsLe coreProgram (ω i) (Wss i) t) ∧
    (t.name = fn_idx% «verify_tables_loop0» → Budget.WeighsLe coreProgram (ω i) (W10 i) t)

/-- **The honest valuation at its own buffers from `o`, which the memory holds**: its group order's pointer
(`block_group_order`), its round count (`zc_tau_max`). -/
def vtQn (H : VtHonest) (B : VtBases) (rd : Reader) (σ : Val) : Prop :=
  ∃ o, σ = vtσ rd (vtW H (B.at o)) (H.args B) ∧ MemL rd (bufL o H.sizes (H.ownW B)) ∧
    σ (.n (val% «verify_tables» "group_order")) = ofK (addressOfIndex (o + 24 + 24 + 24)) ∧ σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ H.n

theorem nodeHonest_monoQ {P : Program} {f : FnId} {Q Q' : Val → Prop} {cs : Val → List Call} {bs : Val → List ℕ}
    {Ts : List (Tree → Prop)} {t : Tree} (h : Budget.NodeHonest P f Q cs bs Ts t) (hQ : ∀ σ, Q σ → Q' σ) :
    Budget.NodeHonest P f Q' cs bs Ts t :=
  let ⟨σ, ks, e, hq, h1, h2, h3⟩ := h
  ⟨σ, ks, e, hQ σ hq, h1, h2, h3⟩

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`verify_tables`' honest valuation at its own buffers from `fp + fs verify_tables`**, which the memory holds, its
loads in its buffers but the round records' or the records' first words (`VtLoadsX`). -/
def VtAtFp (fs : FnId → ℕ) (H : VtHonest) (B : VtBases) (fp : ℕ) (rd : Reader) (σ : Val) : Prop :=
  σ = vtσ rd (vtW H (B.at (fp + fs fn_idx% «verify_tables»))) (H.args B) ∧
    MemL rd (bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownW B)) ∧
    VtLoadsX H (B.at (fp + fs fn_idx% «verify_tables»)) σ

/-- **The regions `verify_tables`' callees load from**, its own buffers from `o`: the table sumcheck's loop the
caller's and the own buffers, every other callee those but the round records'. -/
def vtRk (H : VtHonest) (B : VtBases) (o : ℕ) (g : FnId) : ℕ → Prop :=
  if g = fn_idx% «verify_tables_loop0» then H.reg (B.at o) else H.regX (B.at o)

theorem vtRk_reg {H : VtHonest} {B : VtBases} {o : ℕ} {g : FnId} {i : ℕ} (h : vtRk H B o g i) :
    H.reg (B.at o) i := by
  unfold vtRk at h
  split at h
  · exact h
  · exact regX_reg h

set_option maxRecDepth 20000 in
/-- **`verify_tables` is complete, placed, within its bound, by a node of honest shape whose
callees are within their weights**, its valuation the honest one at its own buffers from the frame pointer `fp`
(`vtQn`), its callees' trees placed loading from `vtRk H B fp` of their functions (`Tree.PlacedIn`). -/
theorem verify_tables_completeAtTBWRK {κ : ℕ} (hκ : 14 ≤ κ) {H : VtHonest} (h : H.Ok)
    (hs : VtShape H) (B : VtBases) (Kf : FnId → ℕ) (Ksh K10 : ℕ)
    (hKf : ∀ g ∈ vtKidS, g ≠ fn_idx% «verify_tables_loop0» →
        g ≠ fn_idx% «shared_selector_tables_loop0» → g ≠ fn_idx% «shared_selector_tables» →
      TotalLe coreProgram fs g (fun _ ↦ Kf g))
    (hsh : TotalLeOn coreProgram fs fn_idx% «shared_selector_tables»
      (fun a ↦ ∃ n < 64, a.getD 5 0 = gen ^ n) (fun _ ↦ Ksh))
    (h10 : TotalLeOn coreProgram fs fn_idx% «verify_tables_loop0» LoopPre
      (fun a ↦ logG (a.getD 1 0) * K10 + fs fn_idx% «verify_tables_loop0»))
    {ι : Type} (ω : ι → FnId → ℕ) (Wss K10w : ι → ℕ)
    (hssw : ∀ i (rd : Reader) (t : Tree) (args rets : List E), t.name = fn_idx% «shared_selector_tables» →
      (∃ n < 64, args.getD 5 0 = gen ^ n) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → t.weight (ω i) ≤ Wss i)
    (h10w : ∀ i, Budget.LoopW (ω i) fn_idx% «verify_tables_loop0» (K10w i)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_tables» (H.linL B) (H.args B) (Returns (H.retsH B))
      (fun rd t ↦ ∃ fp, Budget.NodeHonest coreProgram fn_idx% «verify_tables»
        (fun σ ↦ ((∀ s ∈ vtPre, DispOk σ s) ∧ vtQn H B rd σ) ∧
          VtAtFp fs H B fp rd σ)
        (flatCalls vtPre) (fun _ ↦ H.sizes) ((List.replicate 94 (vtKidW ω Wss fun i ↦ 32 * K10w i)).map
          fun T k ↦ T k ∧ k.PlacedIn coreProgram fs cert (vtRk H B (fp + fs fn_idx% «verify_tables») k.name)) t)
      (fs fn_idx% «verify_tables» + H.sizes.sum + ((vtBs Kf Ksh (vtRunB fs K10 H.n)).sum + ifFrames fs vtPre)) := by
  have hrun : ∀ fp rd, LowDef κ rd → MemL rd (vtL (H.linL B) H.sizes (fun _ ↦ H.ownW B) fs fp) →
      (∀ s ∈ vtPre, VSH (coreProgram.RelIn rd (RegionL (vtL (H.linL B) H.sizes
        (fun _ ↦ H.ownW B) fs fp))) rd (vtσ rd (vtW H (B.at (fp + fs fn_idx% «verify_tables»)))
          (H.args B)) s) ∧
      LoadsInBuf (vtσ rd (vtW H (B.at (fp + fs fn_idx% «verify_tables»))) (H.args B))
        (H.bufs (B.at (fp + fs fn_idx% «verify_tables»))) vtPre ∧
      (vtPre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG
        (vtσ rd (vtW H (B.at (fp + fs fn_idx% «verify_tables»))) (H.args B) s)) = H.sizes ∧
      ((vtPre.filterMap Main.Stmt.allocSz).map Prod.fst).map
        (vtσ rd (vtW H (B.at (fp + fs fn_idx% «verify_tables»))) (H.args B)) =
        (bases (fp + fs fn_idx% «verify_tables») H.sizes).map (fun b => ofK (addressOfIndex b)) ∧
      vtRets.map (vtσ rd (vtW H (B.at (fp + fs fn_idx% «verify_tables»))) (H.args B)) = H.retsH B := by
    intro fp rd hlow hL
    have hlow14 : LowDef 14 rd := hlow.mono hκ
    have hm : MemLay rd (H.linL (B.at (fp + fs fn_idx% «verify_tables»)) ++
        H.ownL (B.at (fp + fs fn_idx% «verify_tables»))) := hL
    obtain ⟨⟨-, h2, h3, h4, h5⟩, -⟩ :=
      vt_rel_completeF h hs (B.at (fp + fs fn_idx% «verify_tables»)) hlow14 hm
    have hn34 : H.n ≤ 34 := by
      have hn31 : H.n < 31 := by
        obtain ⟨t, ht', e⟩ := vt_n_ex hs.hr
        rw [← e]; exact hs.hτ31 t ht'
      omega
    exact ⟨vt_relIn_complete h hs _ hlow14 hm, vt_loadsInBuf h2 hn34, h3, h4, h5⟩
  -- the honest values around the rounds loop's call
  have hvals : ∀ fp rd, LowDef κ rd →
      MemL rd (vtL (H.linL B) H.sizes (fun _ ↦ H.ownW B) fs fp) →
      let σ := vtσ rd (vtW H (B.at (fp + fs fn_idx% «verify_tables»))) (H.args B)
      σ (.n (val% «verify_tables» "g_zc_n")) = gen ^ H.n ∧ σ (.n (val% «verify_tables» "s67#1")) = 1 + gen ^ H.n ∧ σ (.n (val% «verify_tables» "s67#2")) = 1 :=
    fun fp rd _ _ ↦ vt_loopVals H B (B.at (fp + fs fn_idx% «verify_tables»)) rd
  have hn32 : H.n < 33 := by
    obtain ⟨t, ht, e⟩ := vt_n_ex hs.hr
    have := hs.hτ31 t ht
    rw [← e]; show vtHt H.rows t < 33; omega
  -- a callee within its weights
  have hkw : ∀ fp rd, LowDef κ rd → MemL rd (vtL (H.linL B) H.sizes (fun _ ↦ H.ownW B) fs fp) →
      ∀ (i : ℕ) (c : Call), (flatCalls vtPre (vtσ rd (vtW H (B.at (fp + fs fn_idx% «verify_tables»)))
        (H.args B)))[i]? = some c → c.taken = true → ∀ (t : Tree) (r : List E), t.name = c.f →
        t.Valid coreProgram rd (c.args.map (vtσ rd (vtW H (B.at (fp + fs fn_idx% «verify_tables»)))
          (H.args B))) r → t.BufsOk coreProgram → vtKidW ω Wss (fun i ↦ 32 * K10w i) t := by
    intro fp rd hlow hL i c hc ht t r hn hv hbo j
    obtain ⟨hvsh, -⟩ := hrun fp rd hlow hL
    obtain ⟨v17, v20, v21⟩ := hvals fp rd hlow hL
    set σ := vtσ rd (vtW H (B.at (fp + fs fn_idx% «verify_tables»))) (H.args B)
    clear_value σ
    obtain ⟨s, hs', tup, hst, rfl⟩ := flatCalls_getElem vtPre i c hc
    obtain ⟨hsm, -⟩ := getElem?_filter_mem hs'
    have hkind := List.all_eq_true.mp vt_callKinds s hsm
    have hvs := hvsh s hsm
    cases s with
    | call f a rr =>
      simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
      subst hst
      simp only [mkCall] at hn hv ⊢
      simp only [vtCallKindB, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true,
        beq_iff_eq, List.isEmpty_iff] at hkind
      obtain ⟨⟨h10', -⟩, hsh'⟩ := hkind
      refine ⟨fun hfs ↦ ?_, fun hfs ↦ absurd (hn.symm.trans hfs) h10'⟩
      have hf : f = fn_idx% «shared_selector_tables» := hn.symm.trans hfs
      subst hf
      obtain ⟨ha6, hr0⟩ := hsh'.resolve_left (by simp)
      subst hr0
      have hrel : coreProgram.Rel rd fn_idx% «shared_selector_tables» (a.map σ) [] :=
        Program.RelIn.rel hvs
      have hout := shared_selector_tables_holds rd _ _ hrel
      obtain ⟨a0, a1, a2, a3, a4, a5, rfl⟩ : ∃ a0 a1 a2 a3 a4 a5, a = [a0, a1, a2, a3, a4, a5] := by
        match a, ha6 with
        | [a0, a1, a2, a3, a4, a5], _ => exact ⟨a0, a1, a2, a3, a4, a5, rfl⟩
      simp only [List.map_cons, List.map_nil, SharedSelOut] at hout
      obtain ⟨m, hm, hlen, -⟩ := hout
      exact Budget.weighsLe_of_on (hssw j) hn hv ⟨m, hm, by simpa using hlen⟩
    | callIf cnd f a =>
      simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
      subst hst
      simp only [mkCall, decide_eq_true_eq] at hn hv ht ⊢
      simp only [vtCallKindB, Bool.and_eq_true, beq_iff_eq] at hkind
      have hn0 : ∀ c : V, σ c = 1 + gen ^ H.n → σ c ≠ 0 → H.n ≠ 0 := fun c hc ht h0 ↦ by
        apply ht; rw [hc, h0, pow_zero]; exact e_add_eq_zero_iff.mpr rfl
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hkind
      refine ⟨fun hfs ↦ absurd (hn.symm.trans hfs) (by decide), fun _ ↦ ?_⟩
      refine Budget.weighsLe_of_on (Pre := fun args ↦ ∃ e, e ≠ 0 ∧ e ≤ 32 ∧ args.getD 0 0 = 1 ∧
        args.getD 1 0 = gen ^ e) (fun rd' t' args' rets' hn' ⟨e, he0, he, h0, h1⟩ hv' hb' ↦ ?_)
        hn hv ⟨H.n, hn0 _ v20 ht, by omega, by simp [v21], by simp [v17]⟩
      have := (h10w j).at hn' hv' hb' h0 h1 he0 (by omega)
      exact this.trans (Nat.mul_le_mul_right _ he)
    | dispatch x fs' a rr =>
      simp only [Stmt.callSF, Option.some.injEq] at hst
      subst hst
      obtain ⟨jj, hj, hxj, -⟩ := hvs
      have hok := List.all_eq_true.mp vtFlat.hcall _ hsm
      simp only [callOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [vtCallKindB, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
      have hlog : logG (σ x) = jj := by rw [hxj]; exact logG_spec (hj.trans hok.2)
      simp only [mkCall, hlog, List.getD_eq_getElem _ _ hj] at hn
      obtain ⟨⟨k1, -⟩, k2⟩ := hkind _ (List.getElem_mem hj)
      exact ⟨fun hfs ↦ absurd (hn.symm.trans hfs) k2, fun hfs ↦ absurd (hn.symm.trans hfs) k1⟩
    | _ => simp [Stmt.callSF, Main.Stmt.callS] at hst
  refine (flat_completeAtTBRK vtFlat (H.linL B) (H.args B) (H.retsH B) rfl H.sizes
    (fun _ ↦ H.ownW B) (fun _ ↦ by rw [← ownW_lengths H B]; exact forall₂_length_le _)
    (fun fp ↦ vtW H (B.at (fp + fs fn_idx% «verify_tables»)))
    (fun fp ↦ H.bufs (B.at (fp + fs fn_idx% «verify_tables»))) ?hbufs
    (fun fp ↦ vtRk H B (fp + fs fn_idx% «verify_tables»)) (fun fp g i hi ↦ vtRk_reg hi) ?hrun
    (fun fp rd σ ↦ ((∀ s ∈ vtPre, DispOk σ s) ∧ vtQn H B rd σ) ∧
      VtAtFp fs H B fp rd σ)
    (List.replicate 94 (vtKidW ω Wss fun i ↦ 32 * K10w i)) ?hQ
    (by change (vtPre.filter callB).length ≤ _; rw [vt_ncalls]; simp)
    (fun fp rd hlow hL i c hc ht t r hn hv hbo ↦ by
      have hk := hkw fp rd hlow hL i c hc ht t r hn hv hbo
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> simp_all)
    (vtBs Kf Ksh (vtRunB fs K10 H.n)) _ ?hB
    (fun σ ↦ callsBound_le vtPre σ (vtBs Kf Ksh (vtRunB fs K10 H.n)))).mono le_rfl fun _ _ h ↦ h
  case hQ =>
    intro fp rd hlow hL
    refine ⟨⟨fun s hs ↦ ?_, fp + fs fn_idx% «verify_tables», rfl, (Main.memL_append.mp hL).2, ?_,
      (hvals fp rd hlow hL).1⟩, rfl, (Main.memL_append.mp hL).2,
      (vt_rel_completeF h hs (B.at (fp + fs fn_idx% «verify_tables»)) (hlow.mono hκ) hL).1.2.1⟩
    swap
    · have e := congrArg (fun l ↦ l[3]?) (hrun fp rd hlow hL).2.2.2.1
      rw [show (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map Prod.fst =
        vtAllocVars.map V.n from vt_allocs] at e
      simp only [List.getElem?_map] at e
      rw [show vtAllocVars[3]? = some (val% «verify_tables» "group_order") from rfl,
        show (bases (fp + fs fn_idx% «verify_tables») H.sizes)[3]? = some (fp + fs fn_idx% «verify_tables» + 24 + 24 + 24)
          from rfl] at e
      simp only [Option.map_some, Option.some.injEq] at e
      exact e
    cases s with
    | dispatch x fs' a rr =>
      obtain ⟨jj, hj, hxj, -⟩ := (hrun fp rd hlow hL).1 _ hs
      have hok := List.all_eq_true.mp vtFlat.hcall _ hs
      simp only [callOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact ⟨jj, hj, by omega, hxj⟩
    | _ => trivial
  case hbufs =>
    intro fp q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    refine ⟨q'.1, rfl, fun i hi ↦ ?_⟩
    unfold RegionL
    exact ⟨q', hq', by omega, by omega⟩
  case hrun =>
    intro fp rd hlow hL
    have h' := hrun fp rd hlow hL
    have hm : MemLay rd (H.linL (B.at (fp + fs fn_idx% «verify_tables»)) ++
        H.ownL (B.at (fp + fs fn_idx% «verify_tables»))) := hL
    exact ⟨vt_relIn_completeX h hs _ (hlow.mono hκ) hm regOk_regX (fun _ ↦ regX_reg),
      fun d p off hm ↦ h'.2.1 d p off (vtEvL_load_mem hm), h'.2.2⟩
  case hB =>
    intro fp rd hlow hL i c hc ht rd' hlow' hL' t r hn hv hbo
    obtain ⟨hvsh, -⟩ := hrun fp rd hlow hL
    obtain ⟨v17, v20, v21⟩ := hvals fp rd hlow hL
    change (flatCalls vtPre (vtσ rd (vtW H (B.at (fp + fs fn_idx% «verify_tables»))) (H.args B)))[i]? =
      some c at hc
    change t.Valid coreProgram rd'
      (c.args.map (vtσ rd (vtW H (B.at (fp + fs fn_idx% «verify_tables»))) (H.args B))) r at hv
    set σ := vtσ rd (vtW H (B.at (fp + fs fn_idx% «verify_tables»))) (H.args B)
    clear_value σ
    obtain ⟨s, hs, tup, hst, rfl⟩ := flatCalls_getElem vtPre i c hc
    obtain ⟨hsm, -⟩ := getElem?_filter_mem hs
    have hbi : (vtBs Kf Ksh (vtRunB fs K10 H.n)).getD i 0 =
        vtCallBnd Kf Ksh (vtRunB fs K10 H.n) s := by
      simp [vtBs, List.getD_eq_getElem?_getD, hs]
    rw [hbi]
    have hok := List.all_eq_true.mp vtFlat.hcall s hsm
    have hkind := List.all_eq_true.mp vt_callKinds s hsm
    have hvs := hvsh s hsm
    cases s with
    | call f a rr =>
      simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
      subst hst
      simp only [mkCall] at hn hv ⊢
      simp only [callOk, List.contains_iff_mem] at hok
      simp only [vtCallKindB, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true,
        beq_iff_eq, List.isEmpty_iff] at hkind
      obtain ⟨⟨h10', h9'⟩, hsh'⟩ := hkind
      simp only [vtCallBnd]
      split
      · rename_i hfs
        subst hfs
        obtain ⟨ha6, hr0⟩ := hsh'.resolve_left (by simp)
        subst hr0
        have hrel : coreProgram.Rel rd fn_idx% «shared_selector_tables» (a.map σ) [] :=
          Program.RelIn.rel hvs
        have hout := shared_selector_tables_holds rd _ _ hrel
        obtain ⟨a0, a1, a2, a3, a4, a5, rfl⟩ : ∃ a0 a1 a2 a3 a4 a5, a = [a0, a1, a2, a3, a4, a5] := by
          match a, ha6 with
          | [a0, a1, a2, a3, a4, a5], _ => exact ⟨a0, a1, a2, a3, a4, a5, rfl⟩
        simp only [List.map_cons, List.map_nil, SharedSelOut] at hout
        obtain ⟨m, hm, hlen, -⟩ := hout
        exact hsh rd' t _ r hn ⟨m, hm, by simpa using hlen⟩ hv hbo
      · rename_i hfs
        exact hKf f hok h10' h9' hfs rd' t _ r hn hv hbo
    | callIf cnd f a =>
      simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
      subst hst
      simp only [mkCall, decide_eq_true_eq] at hn hv ht ⊢
      simp only [vtCallKindB, Bool.and_eq_true, beq_iff_eq] at hkind
      have hn0 : ∀ c : V, σ c = 1 + gen ^ H.n → σ c ≠ 0 → 0 < H.n := fun c hc ht ↦ by
        rcases Nat.eq_zero_or_pos H.n with h0 | h0
        · exfalso; apply ht; rw [hc, h0, pow_zero]; exact e_add_eq_zero_iff.mpr rfl
        · exact h0
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hkind
      rw [vtCallBnd_callIf]
      have hn0 := hn0 _ v20 ht
      have hpre : LoopPre ([V.n (val% «verify_tables» "s67#2"), V.n (val% «verify_tables» "g_zc_n"), V.n (val% «verify_tables» "zc_rounds"), V.n (val% «verify_tables» "tabs"), V.n (val% «verify_tables» "zc_rk"), V.n (val% «verify_tables» "zc_cprod")].map σ) := by
        simp only [List.map_cons, List.map_nil, v21, v17]
        exact loopPre_gen hn0 (by omega) _
      have := h10 rd' t _ r hn hpre hv hbo
      simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, v17,
        gen_pow_eq_ofK] at this
      rw [logG_spec (by omega)] at this
      unfold vtRunB
      rw [ite_neg' (show ¬H.n = 0 by omega)]
      exact this
    | dispatch x fs' a rr =>
      simp only [Stmt.callSF, Option.some.injEq] at hst
      subst hst
      obtain ⟨j, hj, hxj, -⟩ := hvs
      simp only [callOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
        decide_eq_true_eq] at hok
      simp only [vtCallKindB, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
      have hlog : logG (σ x) = j := by rw [hxj]; exact logG_spec (by omega)
      simp only [mkCall, hlog, List.getD_eq_getElem _ _ hj] at hn hv ⊢
      simp only [vtCallBnd]
      obtain ⟨⟨k1, k9⟩, k2⟩ := hkind _ (List.getElem_mem hj)
      exact (hKf _ (hok.1 _ (List.getElem_mem hj)) k1 k9 k2 rd' t _ r hn hv hbo).trans
        (le_foldr_max (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩))
    | _ => simp [Stmt.callSF, Main.Stmt.callS] at hst

set_option maxRecDepth 20000 in
/-- **`verify_tables` is complete, placed, within its bound, by a node of honest shape whose
callees are within their weights**, its valuation the honest one at its own buffers (`vtQn`). -/
theorem verify_tables_completeAtTBWR {κ : ℕ} (hκ : 14 ≤ κ) {H : VtHonest} (h : H.Ok)
    (hs : VtShape H) (B : VtBases) (Kf : FnId → ℕ) (Ksh K10 : ℕ)
    (hKf : ∀ g ∈ vtKidS, g ≠ fn_idx% «verify_tables_loop0» →
        g ≠ fn_idx% «shared_selector_tables_loop0» → g ≠ fn_idx% «shared_selector_tables» →
      TotalLe coreProgram fs g (fun _ ↦ Kf g))
    (hsh : TotalLeOn coreProgram fs fn_idx% «shared_selector_tables»
      (fun a ↦ ∃ n < 64, a.getD 5 0 = gen ^ n) (fun _ ↦ Ksh))
    (h10 : TotalLeOn coreProgram fs fn_idx% «verify_tables_loop0» LoopPre
      (fun a ↦ logG (a.getD 1 0) * K10 + fs fn_idx% «verify_tables_loop0»))
    {ι : Type} (ω : ι → FnId → ℕ) (Wss K10w : ι → ℕ)
    (hssw : ∀ i (rd : Reader) (t : Tree) (args rets : List E), t.name = fn_idx% «shared_selector_tables» →
      (∃ n < 64, args.getD 5 0 = gen ^ n) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → t.weight (ω i) ≤ Wss i)
    (h10w : ∀ i, Budget.LoopW (ω i) fn_idx% «verify_tables_loop0» (K10w i)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_tables» (H.linL B) (H.args B) (Returns (H.retsH B))
      (fun rd ↦ Budget.NodeHonest coreProgram fn_idx% «verify_tables» (fun σ ↦ (∀ s ∈ vtPre, DispOk σ s) ∧ vtQn H B rd σ)
        (flatCalls vtPre) (fun _ ↦ H.sizes) (List.replicate 94 (vtKidW ω Wss fun i ↦ 32 * K10w i)))
      (fs fn_idx% «verify_tables» + H.sizes.sum + ((vtBs Kf Ksh (vtRunB fs K10 H.n)).sum + ifFrames fs vtPre)) :=
  (verify_tables_completeAtTBWRK hκ h hs B Kf Ksh K10 hKf hsh h10 ω Wss K10w hssw h10w).mono le_rfl
    fun _ _ ⟨_, σ, ks, e, hq, hc, hlen, hk⟩ ↦
      ⟨σ, ks, e, hq.1, hc, by simpa using hlen, kidsT_map_drop (fun _ _ h ↦ h.1) hk⟩

/-- **A call's weight bound by its callee**: the shared tables' `Wss`, the rounds loop's `W10`, the
others' `Kw`. -/
def vtCallW (Kw : FnId → ℕ) (Wss W10 : ℕ) (f : FnId) : ℕ :=
  if f = fn_idx% «shared_selector_tables» then Wss else if f = fn_idx% «verify_tables_loop0» then W10 else
    Kw f

/-- **The entered calls of a flat body weigh at most** the bounds of their statements. -/
theorem callsW_flatCalls_le {σ : Val} (W : Call → ℕ) (bnd : Stmt → ℕ) : ∀ (pre : List Stmt),
    (∀ s ∈ pre, ∀ tup, Stmt.callSF σ s = some tup → W (Main.mkCall σ tup) ≤ bnd s) →
    Budget.callsW W (flatCalls pre σ) ≤ ((pre.filter callB).map bnd).sum
  | [], _ => by simp [flatCalls, Budget.callsW]
  | s :: ss, h => by
    have ih := callsW_flatCalls_le W bnd ss fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
    unfold Budget.callsW flatCalls at ih ⊢
    rcases hs : Stmt.callSF σ s with _ | tup
    · simp only [List.filterMap_cons, hs]
      refine ih.trans ?_
      rw [List.filter_cons]
      split <;> simp
    · have hb : callB s = true := callB_of_callSF hs
      have := h s List.mem_cons_self tup hs
      simp only [List.filterMap_cons, hs, List.map_cons, List.sum_cons, List.filter_cons, hb,
        ↓reduceIte]
      split <;> omega

/-- **`verify_tables`' node of honest shape weighs at most** its frame's weight and its calls'
bounds: the shared tables' `Wss i`, the rounds loop's `32 · K10w i`, the others' `Kw i`. -/
theorem vt_weight_le {ι : Type} (ω : ι → FnId → ℕ) (Kw : ι → FnId → ℕ) (Wss K10w : ι → ℕ)
    (hKw : ∀ i, ∀ g ∈ vtKidS, g ≠ fn_idx% «verify_tables_loop0» →
        g ≠ fn_idx% «shared_selector_tables_loop0» → g ≠ fn_idx% «shared_selector_tables» →
      WeightLe coreProgram (ω i) g (fun _ ↦ Kw i g))
    {sizes : List ℕ} {t : Tree} {rd : Reader} {args rets : List E}
    (h : Budget.NodeHonest coreProgram fn_idx% «verify_tables» (fun σ ↦ ∀ s ∈ vtPre, DispOk σ s)
      (flatCalls vtPre) (fun _ ↦ sizes) (List.replicate 94 (vtKidW ω Wss fun i ↦ 32 * K10w i)) t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) (i : ι) :
    t.weight (ω i) ≤ ω i fn_idx% «verify_tables» + (vtBs (Kw i) (Wss i) (32 * K10w i)).sum := by
  have hB : ∀ σ', (∀ s ∈ vtPre, DispOk σ' s) → ∀ c T,
      (c, T) ∈ (flatCalls vtPre σ').zip (List.replicate 94 (vtKidW ω Wss fun i ↦ 32 * K10w i)) →
      c.taken = true → ∀ (t' : Tree) (rets' : List E), t'.name = c.f →
      t'.Valid coreProgram rd (c.args.map σ') rets' → t'.BufsOk coreProgram → T t' →
      t'.weight (ω i) ≤ vtCallW (Kw i) (Wss i) (32 * K10w i) c.f := by
    intro σ' hQ' c T hc ht t' rets' hn hv' hb' hT
    have hTe : T = vtKidW ω Wss fun i ↦ 32 * K10w i :=
      List.eq_of_mem_replicate (List.of_mem_zip hc).2
    subst hTe
    have hcm := (List.of_mem_zip hc).1
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hcm
    obtain ⟨s, hs', tup, hst, rfl⟩ := flatCalls_getElem vtPre k c hk
    obtain ⟨hsm, -⟩ := getElem?_filter_mem hs'
    have hkind := List.all_eq_true.mp vt_callKinds s hsm
    have hok := List.all_eq_true.mp vtFlat.hcall s hsm
    simp only [vtCallW]
    split
    · exact (hT i).1 (by rwa [hn]) rd _ _ hv' hb'
    split
    · exact (hT i).2 (by rwa [hn]) rd _ _ hv' hb'
    rename_i hsh h10
    have hf : ∀ g, (Main.mkCall σ' tup).f = g → g ∈ vtKidS ∧ g ≠
        fn_idx% «shared_selector_tables_loop0» := by
      intro g hg
      cases s with
      | call f a rr =>
        simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
        subst hst
        simp only [Main.mkCall] at hg
        subst hg
        simp only [callOk, List.contains_iff_mem] at hok
        simp only [vtCallKindB, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
        exact ⟨hok, hkind.1.2⟩
      | callIf cnd f a =>
        simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
        subst hst
        simp only [vtCallKindB, Bool.and_eq_true, beq_iff_eq] at hkind
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hkind
        simp [Main.mkCall] at h10
      | dispatch x fs' a rr =>
        simp only [Stmt.callSF, Option.some.injEq] at hst
        subst hst
        obtain ⟨jj, hj, hjb, hxj⟩ := hQ' _ hsm
        have hlog : logG (σ' x) = jj := by rw [hxj]; exact logG_spec hjb
        simp only [Main.mkCall, hlog, List.getD_eq_getElem _ _ hj] at hg
        subst hg
        simp only [callOk, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
          decide_eq_true_eq] at hok
        simp only [vtCallKindB, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
        exact ⟨hok.1 _ (List.getElem_mem hj), (hkind _ (List.getElem_mem hj)).1.2⟩
      | _ => simp [Stmt.callSF, Main.Stmt.callS] at hst
    obtain ⟨hmem, h9⟩ := hf _ rfl
    exact hKw i _ hmem h10 h9 hsh rd t' _ rets' hn hv' hb'
  obtain ⟨σ, hQ, hle⟩ := Budget.NodeHonest.weight_le (ω i)
    (fun _ c ↦ vtCallW (Kw i) (Wss i) (32 * K10w i) c.f) h hv hb hB
  · refine hle.trans (Nat.add_le_add_left (callsW_flatCalls_le _ _ vtPre ?_) _)
    intro s hs tup hst
    have hkind := List.all_eq_true.mp vt_callKinds s hs
    cases s with
    | call f a rr =>
      simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
      subst hst
      simp only [vtCallKindB, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
      show vtCallW (Kw i) (Wss i) (32 * K10w i) f ≤ vtCallBnd (Kw i) (Wss i) (32 * K10w i) (.call f a rr)
      by_cases h1 : f = fn_idx% «shared_selector_tables» <;>
        simp [vtCallW, vtCallBnd, h1, hkind.1.1]
    | callIf cnd f a =>
      simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
      subst hst
      simp only [vtCallKindB, Bool.and_eq_true, beq_iff_eq] at hkind
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hkind
      simp [Main.mkCall, vtCallW, vtCallBnd]
    | dispatch x fs' a rr =>
      simp only [Stmt.callSF, Option.some.injEq] at hst
      subst hst
      obtain ⟨jj, hj, hjb, hxj⟩ := hQ _ hs
      simp only [vtCallKindB, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
      have hlog : logG (σ x) = jj := by rw [hxj]; exact logG_spec hjb
      show vtCallW (Kw i) (Wss i) (32 * K10w i) (fs'.getD (logG (σ x)) 0) ≤
        vtCallBnd (Kw i) (Wss i) (32 * K10w i) (.dispatch x fs' a rr)
      rw [hlog, List.getD_eq_getElem _ _ hj]
      obtain ⟨⟨k1, -⟩, k2⟩ := hkind _ (List.getElem_mem hj)
      simp only [vtCallW, vtCallBnd, k1, k2, ↓reduceIte]
      exact le_foldr_max (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
    | _ => simp [Stmt.callSF, Main.Stmt.callS] at hst

/-- **`verify_tables` within its bound, by a tree within its weights, by its honest node**: its valuation the honest one at its own buffers, which the
memory holds (`vtQn`). -/
theorem verify_tables_completeAtTBWR' {κ : ℕ} (hκ : 14 ≤ κ) {H : VtHonest} (h : H.Ok)
    (hs : VtShape H) (B : VtBases) (Kf : FnId → ℕ) (Ksh K10 : ℕ)
    (hKf : ∀ g ∈ vtKidS, g ≠ fn_idx% «verify_tables_loop0» →
        g ≠ fn_idx% «shared_selector_tables_loop0» → g ≠ fn_idx% «shared_selector_tables» →
      TotalLe coreProgram fs g (fun _ ↦ Kf g))
    (hsh : TotalLeOn coreProgram fs fn_idx% «shared_selector_tables»
      (fun a ↦ ∃ n < 64, a.getD 5 0 = gen ^ n) (fun _ ↦ Ksh))
    (h10 : TotalLeOn coreProgram fs fn_idx% «verify_tables_loop0» LoopPre
      (fun a ↦ logG (a.getD 1 0) * K10 + fs fn_idx% «verify_tables_loop0»))
    {ι : Type} (ω : ι → FnId → ℕ) (Kw : ι → FnId → ℕ) (Wss K10w : ι → ℕ)
    (hKw : ∀ i, ∀ g ∈ vtKidS, g ≠ fn_idx% «verify_tables_loop0» →
        g ≠ fn_idx% «shared_selector_tables_loop0» → g ≠ fn_idx% «shared_selector_tables» →
      WeightLe coreProgram (ω i) g (fun _ ↦ Kw i g))
    (hssw : ∀ i (rd : Reader) (t : Tree) (args rets : List E), t.name = fn_idx% «shared_selector_tables» →
      (∃ n < 64, args.getD 5 0 = gen ^ n) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → t.weight (ω i) ≤ Wss i)
    (h10w : ∀ i, Budget.LoopW (ω i) fn_idx% «verify_tables_loop0» (K10w i)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_tables» (H.linL B) (H.args B) (Returns (H.retsH B))
      (fun rd t ↦ (∀ i, Budget.WeighsLe coreProgram (ω i)
        (ω i fn_idx% «verify_tables» + (vtBs (Kw i) (Wss i) (32 * K10w i)).sum) t) ∧
        ∃ σ ks, t = .node fn_idx% «verify_tables» σ H.sizes ks ∧ vtQn H B rd σ)
      (fs fn_idx% «verify_tables» + H.sizes.sum + ((vtBs Kf Ksh (vtRunB fs K10 H.n)).sum + ifFrames fs vtPre)) :=
  (verify_tables_completeAtTBWR hκ h hs B Kf Ksh K10 hKf hsh h10 ω Wss K10w hssw h10w).mono le_rfl
    fun _ _ ht ↦ ⟨fun i _ _ _ hv hb ↦ vt_weight_le ω Kw Wss K10w hKw (nodeHonest_monoQ ht fun _ h ↦ h.1) hv hb i,
      let ⟨σ, ks, e, hq, _⟩ := ht; ⟨σ, ks, e, hq.2⟩⟩


/-- **`verify_tables`' honest node at a frame pointer, its callees placed loading from their regions**
(`vtRk`, `Tree.PlacedIn`). -/
def VtPlacedK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (H : VtHonest) (B : VtBases) (rd : Reader) (t : Tree) :
    Prop :=
  ∃ fp, Budget.NodeHonest coreProgram fn_idx% «verify_tables»
    (fun σ ↦ ((∀ s ∈ vtPre, DispOk σ s) ∧ vtQn H B rd σ) ∧
      VtAtFp fs H B fp rd σ)
    (flatCalls vtPre) (fun _ ↦ H.sizes)
    (List.replicate 94 fun k ↦ k.PlacedIn coreProgram fs cert (vtRk H B (fp + fs fn_idx% «verify_tables») k.name)) t

set_option maxRecDepth 20000 in
/-- **`verify_tables_completeAtTBWR'` with its callees placed loading from their regions** (`VtPlacedK`). -/
theorem verify_tables_completeAtTBWR'K {κ : ℕ} (hκ : 14 ≤ κ) {H : VtHonest} (h : H.Ok)
    (hs : VtShape H) (B : VtBases) (Kf : FnId → ℕ) (Ksh K10 : ℕ)
    (hKf : ∀ g ∈ vtKidS, g ≠ fn_idx% «verify_tables_loop0» →
        g ≠ fn_idx% «shared_selector_tables_loop0» → g ≠ fn_idx% «shared_selector_tables» →
      TotalLe coreProgram fs g (fun _ ↦ Kf g))
    (hsh : TotalLeOn coreProgram fs fn_idx% «shared_selector_tables»
      (fun a ↦ ∃ n < 64, a.getD 5 0 = gen ^ n) (fun _ ↦ Ksh))
    (h10 : TotalLeOn coreProgram fs fn_idx% «verify_tables_loop0» LoopPre
      (fun a ↦ logG (a.getD 1 0) * K10 + fs fn_idx% «verify_tables_loop0»))
    {ι : Type} (ω : ι → FnId → ℕ) (Kw : ι → FnId → ℕ) (Wss K10w : ι → ℕ)
    (hKw : ∀ i, ∀ g ∈ vtKidS, g ≠ fn_idx% «verify_tables_loop0» →
        g ≠ fn_idx% «shared_selector_tables_loop0» → g ≠ fn_idx% «shared_selector_tables» →
      WeightLe coreProgram (ω i) g (fun _ ↦ Kw i g))
    (hssw : ∀ i (rd : Reader) (t : Tree) (args rets : List E), t.name = fn_idx% «shared_selector_tables» →
      (∃ n < 64, args.getD 5 0 = gen ^ n) → t.Valid coreProgram rd args rets →
      t.BufsOk coreProgram → t.weight (ω i) ≤ Wss i)
    (h10w : ∀ i, Budget.LoopW (ω i) fn_idx% «verify_tables_loop0» (K10w i)) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_tables» (H.linL B) (H.args B) (Returns (H.retsH B))
      (fun rd t ↦ ((∀ i, Budget.WeighsLe coreProgram (ω i)
        (ω i fn_idx% «verify_tables» + (vtBs (Kw i) (Wss i) (32 * K10w i)).sum) t) ∧
        ∃ σ ks, t = .node fn_idx% «verify_tables» σ H.sizes ks ∧ vtQn H B rd σ) ∧ VtPlacedK fs cert H B rd t)
      (fs fn_idx% «verify_tables» + H.sizes.sum + ((vtBs Kf Ksh (vtRunB fs K10 H.n)).sum + ifFrames fs vtPre)) :=
  (verify_tables_completeAtTBWRK hκ h hs B Kf Ksh K10 hKf hsh h10 ω Wss K10w hssw h10w).mono le_rfl
    fun _ t ⟨fp, σ, ks, e, hq, hc, hlen, hk⟩ ↦
      have ht : Budget.NodeHonest coreProgram fn_idx% «verify_tables» (fun σ ↦ (∀ s ∈ vtPre, DispOk σ s))
          (flatCalls vtPre) (fun _ ↦ H.sizes) (List.replicate 94 (vtKidW ω Wss fun i ↦ 32 * K10w i)) t :=
        ⟨σ, ks, e, hq.1.1, hc, by simpa using hlen, kidsT_map_drop (fun _ _ h ↦ h.1) hk⟩
      ⟨⟨fun i _ _ _ hv hb ↦ vt_weight_le ω Kw Wss K10w hKw ht hv hb i, σ, ks, e, hq.1.2⟩,
        fp, σ, ks, e, hq, hc, by simpa using hlen, by
          simpa using kidsT_map_imp (h := fun _ k ↦ k.PlacedIn coreProgram fs cert
            (vtRk H B (fp + fs fn_idx% «verify_tables») k.name)) (fun _ _ h ↦ h.2) hk⟩
end
end LeanVM.Guest.B1.Tables
