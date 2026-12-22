/-
  LeanVM.Guest.B1.Pcs.GluedLeaves

  The callees of `pcs_glued`, complete, placed, each within its leaf's words.
-/

module

public import LeanVM.Guest.B1.Pcs.Glued
public import LeanVM.Guest.Budget.Shape
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Budget.LiftB
public import LeanVM.Guest.Memory.GuestWords
public import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.Memory.NoWitness
public import LeanVM.Guest.B1.Place.OsFinal
public import LeanVM.Guest.B1.Place.ArmFinal
public import LeanVM.Guest.B1.Terminal.TermCompleteB
public import LeanVM.Guest.B1.Tables.FlatAtT
public import LeanVM.Guest.B1.Digest.PlacedPops
public import LeanVM.Guest.B2C.RunsFit
public import LeanVM.Guest.B2C.RunsConsec
import LeanVM.Guest.B1.Fwd.PureIn
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.NoWitMute
import LeanVM.Guest.Lift.OsCallees
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.StmtsAppend
import LeanVM.KernelRfl

/-!
# The callees of `pcs_glued`, placed

`pcs_glued` is a node of the count's shapes, and each of its five callees a leaf, counted by its
words certificate at the exponents the node gives it. Each is complete placed within that bound
(`shpW`, its leaf's words at the deployed certificates and frame sizes), on a layout holding the
caller's words it reads and writes:

* `vanishInvs_placed`: `pcs_vanish_invs__L{m + 6}`, a pure function, on the cells it writes;
* `basisRow_placed`: `pcs_basis_row`, a node of its two loops and `is_zero`, with its two chains'
  buffers, within `basisRowWords`, the sum of its frame, its buffers and its callees' bounds;
* `levelResidual_placed`: `level_residual__L{m + 6}`, by `level_residual_completeAtB`;
* `residualSlow_placed`: `pcs_residual_slow__L{m + 6}_L{yr}`, a node of the `level_residual_slow`
  it calls (`level_residual_slow_completeAt`), within its frame and that callee's leaf;
* `eq_prefix_chain` is `eqc_kid_completeB`.

`glued_noWit`, `glued_exactOk`: no function under `pcs_glued` pops a witness entry, and every valid
tree of `pcs_glued` is exact at every node: `is_zero`'s limbs hint is pinned by its body
(`iz_events_exact`), no other function under it has a computed hint.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Guest.Budget
open LeanVM.Protocol
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Whir
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-! ## Layouts and words -/

/-- A word of a layout's entry, read at its pointer. -/
theorem load_of_memL {rd : Reader} {L : Layout} (h : MemL rd L) {b : ℕ} {ws : List E}
    (hq : (b, ws) ∈ L) {k : ℕ} (hk : k < ws.length) {v : E} (hv : ws.getD k 0 = v) :
    LoadHolds rd (ofK (addressOfIndex b)) k v := by
  rw [← hv, List.getD_eq_getElem _ _ hk]
  exact h (b, ws) hq k hk

/-- A load through the pointer `j` cells on is the load `j` offsets on. -/
theorem load_ptr_add {rd : Reader} {b j k : ℕ} {w : E} :
    LoadHolds rd (ofK (addressOfIndex (b + j))) k w ↔
      LoadHolds rd (ofK (addressOfIndex b)) (j + k) w := by
  rw [← ofK_addr_mul_gen_pow, loadHolds_mul_gen_pow]

/-- A word of a layout's entry `j` cells past a pointer, read at the pointer. -/
theorem load_of_memL_add {rd : Reader} {L : Layout} (h : MemL rd L) {b j : ℕ} {ws : List E}
    (hq : (b + j, ws) ∈ L) {k : ℕ} (hk : k < ws.length) {v : E} (hv : ws.getD k 0 = v) :
    LoadHolds rd (ofK (addressOfIndex b)) (j + k) v :=
  load_ptr_add.mp (load_of_memL h hq hk hv)

/-- A cell of a layout's entry is in its region. -/
theorem regionL_entry {L : Layout} {b : ℕ} {ws : List E} (h : (b, ws) ∈ L) {i : ℕ} (h1 : b ≤ i)
    (h2 : i < b + ws.length) : RegionL L i :=
  ⟨(b, ws), h, h1, h2⟩

/-- A region of two layouts is one's or the other's. -/
theorem regionL_of_append {L L' : Layout} {i : ℕ} (h : RegionL (L ++ L') i) :
    RegionL L' i ∨ RegionL L i := by
  obtain ⟨q, hq, h⟩ := h
  rcases List.mem_append.mp hq with h1 | h1
  · exact Or.inr ⟨q, h1, h⟩
  · exact Or.inl ⟨q, h1, h⟩

/-- The first buffer of a function's own. -/
theorem mem_bufL_head (B s : ℕ) (ss : List ℕ) (c : List E) (cs : List (List E)) :
    (B, c) ∈ bufL B (s :: ss) (c :: cs) := by
  simp [bufL, bases]

/-- The buffers after the first. -/
theorem mem_bufL_tail {B s : ℕ} {ss : List ℕ} {c : List E} {cs : List (List E)} {q : ℕ × List E}
    (h : q ∈ bufL (B + s) ss cs) : q ∈ bufL B (s :: ss) (c :: cs) := by
  simp only [bufL, bases, List.zip_cons_cons, List.mem_cons] at h ⊢
  exact Or.inr h

theorem getD_map_range (f : ℕ → E) {n t : ℕ} (ht : t < n) :
    ((List.range n).map f).getD t 0 = f t := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact ht),
    List.getElem_map, List.getElem_range]

theorem mem_getD {l : List FnId} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- A guard `1 + g^a` is not zero at `a ≠ 0`. -/
theorem one_add_gen_ne {a : ℕ} (ha : a < 2 ^ 64 - 1) (h0 : a ≠ 0) : (1 : E) + gen ^ a ≠ 0 := by
  rw [Ne, e_add_eq_zero_iff, eq_comm, gen_pow_eq_one_iff ha]
  exact h0

/-- **A shape's words** at the deployed certificates and frame sizes, `0` if it has no bound. -/
noncomputable def shpW (s : Shp) : ℕ := (s.eval true wcertOf B2C.fs).getD 0

theorem shpW_eval {s : Shp} (h : (s.eval true wcertOf B2C.fs).isSome = true) :
    s.eval true wcertOf B2C.fs = some (shpW s) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rw [shpW, hv, Option.getD_some]

/-- **A leaf's valid trees take at most its words.** -/
theorem leaf_words_le {f : FnId} {es : List (ℕ × ℕ)}
    (h : ((Shp.leaf f es).eval true wcertOf B2C.fs).isSome = true) {rd : Reader} {t : Tree}
    {args rets : List E} (hn : t.name = f) (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) (ha : ∀ q ∈ es, args.getD q.1 0 = ofK (addressOfIndex q.2)) :
    t.total B2C.fs ≤ shpW (.leaf f es) :=
  Shp.leaf_total_le B2C.fs_tailKey_le w_checked w_handOk (shpW_eval h) hn hv hb ha

/-- **A loop's valid runs from `g^a` to `g^e` take at most its words.** -/
theorem loop_words_le {f : FnId} {a e : ℕ}
    (h : ((Shp.loop f a e).eval true wcertOf B2C.fs).isSome = true) {rd : Reader} {t : Tree}
    {args rets : List E} (hn : t.name = f) (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) (ha : args.getD 0 0 = ofK (addressOfIndex a))
    (he : args.getD 1 0 = ofK (addressOfIndex e)) : t.total B2C.fs ≤ shpW (.loop f a e) :=
  Shp.loop_total_le B2C.fs_tailKey_le w_checked w_handOk (shpW_eval h) hn hv hb ha he

/-! ## Callees and their results -/

theorem outsOk_cons {k : Kid} {ks : List Kid} : ∀ {outs : List (List E × Layout)},
    OutsOk (k :: ks) outs → ∃ o os, outs = o :: os ∧ (k.taken = true → k.Out o.1 o.2) ∧ OutsOk ks os
  | [], h => False.elim h
  | o :: os, h => ⟨o, os, rfl, h⟩

theorem outsOk_nil : ∀ {outs : List (List E × Layout)}, OutsOk [] outs → outs = []
  | [], _ => rfl
  | _ :: _, h => False.elim h

/-- **The entered callees' trees give their relations.** -/
theorem kidsFromInT_rel {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader} {σ : Val}
    {R : ℕ → Prop} : ∀ {cs : List Call} {Dacc : ℕ → Prop} {Ts : List (Tree → Prop)} {b n : ℕ}
      {Dend : ℕ → Prop}, KidsFromInT coreProgram fs cert rd σ R Dacc cs Ts b n Dend →
      ∀ c ∈ cs, c.taken = true → coreProgram.Rel rd c.f (c.args.map σ) (c.rets.map σ)
  | [], _, _, _, _, _, _, _, hc, _ => absurd hc List.not_mem_nil
  | c0 :: cs, _, _, _, _, _, ⟨_, _, _, _, _, _, h1, h2⟩, c, hc, ht => by
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [ht, ↓reduceIte] at h1
      obtain ⟨t, ⟨hn, hv, -⟩, -⟩ := h1
      exact hn ▸ Tree.Valid.rel t hv
    · exact kidsFromInT_rel h2 c hc ht

/-- **A block's dispatches find their callees** when each one's selector is a power of `g` below
its list's length. -/
theorem dispOk_of_dispatches {σ : Val} {l : List Stmt}
    (h : ∀ y fs a r, Stmt.dispatch y fs a r ∈ l →
      ∃ j < fs.length, j < 2 ^ 64 - 1 ∧ σ y = ofK (addressOfIndex j)) : ∀ t ∈ l, DispOk σ t := by
  intro t ht
  cases t with
  | dispatch y fs a r => exact h y fs a r ht
  | _ => trivial

/-- **A node of honest shape is a node of flat shape.** -/
theorem flatShape_of_nodeHonest {P : Core.Program} {f : FnId} {Q : Val → Prop}
    {cs : Val → List Call} {bs : Val → List ℕ} {Ts : List (Tree → Prop)} {t : Tree}
    (h : NodeHonest P f Q cs bs Ts t) : FlatShape P f Ts t := by
  obtain ⟨σ, ks, rfl, -, hc, hl, hT⟩ := h
  exact ⟨σ, bs σ, ks, rfl, fun fn es vs hf hw ↦ by rw [hc fn es vs hf hw]; exact ⟨hl, hT⟩⟩

/-! ## No witness entry, exact at every node -/

/-- No function under `pcs_glued` pops a witness entry. -/
theorem glued_noWit : NoWitG fn_idx% «pcs_glued» :=
  ⟨8, idx% «pcs_glued», by decide +kernel, by decide +kernel⟩

theorem find_basisRow :
    coreProgram.find? fn_idx% «pcs_basis_row» = some Fn.«pcs_basis_row».core :=
  find% «pcs_basis_row»

theorem find_glued : coreProgram.find? fn_idx% «pcs_glued» = some Fn.«pcs_glued».core :=
  find% «pcs_glued»

/-- A function whose paths are exact and whose callees `cs` are exact on every valid tree is. -/
theorem exactOk_node {g : FnId} {fn : Fn} (hf : coreProgram.find? g = some fn)
    (hp : PathExactFn fn) {cs : List FnId} (hc : Stmt.blockCallees fn.body = cs)
    (h : ∀ g' ∈ cs, ExactOk g') : ExactOk g :=
  .node hf hp fun g' hg' _ ↦ h g' (hc ▸ hg')

/-- Every valid tree of `is_zero` is exact: its limbs hint is its word's low limbs. -/
theorem isZero_exactOk : ExactOk fn_idx% «is_zero» :=
  exactOk_node find_is_zero (fun _ _ _ _ hw hes ↦ iz_events_exact hw hes) (cs := [])
    (by decide +kernel) fun _ hg' ↦ absurd hg' List.not_mem_nil

/-- Every valid tree of `pcs_basis_row` is exact: its own body and its loops' have no computed
hint. -/
theorem basisRow_exactOk : ExactOk fn_idx% «pcs_basis_row» :=
  exactOk_node find_basisRow
    (fun rd _ _ _ hw hes ↦ exact_of_pinned (by decide +kernel) hw hes rd)
    (cs := [fn_idx% «pcs_basis_row_loop0», fn_idx% «is_zero», fn_idx% «pcs_basis_row_loop1»])
    (by decide +kernel) fun g' hg' ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
      rcases hg' with rfl | rfl | rfl
      · exact .free (exactFreeG_of (j := idx% «pcs_basis_row_loop0») (by decide +kernel))
      · exact isZero_exactOk
      · exact .free (exactFreeG_of (j := idx% «pcs_basis_row_loop1») (by decide +kernel))

private theorem vanish_exact :
    vanishInvsNames.all (fun g ↦ exactCallee idx% «pcs_glued» g) = true := by decide +kernel

private theorem lr_exact : lrNames.all (fun g ↦ exactCallee idx% «pcs_glued» g) = true := by
  decide +kernel

private theorem slow_exact : slowNames.all (fun g ↦ exactCallee idx% «pcs_glued» g) = true := by
  decide +kernel

/-- **Every valid tree of `pcs_glued` is exact at every node.** -/
theorem glued_exactOk : ExactOk fn_idx% «pcs_glued» :=
  exactOk_node find_glued
    (fun rd _ _ _ hw hes ↦ exact_of_pinned (by decide +kernel) hw hes rd)
    (cs := vanishInvsNames ++ [fn_idx% «pcs_basis_row»] ++ lrNames ++ slowNames ++
      [fn_idx% «eq_prefix_chain»])
    (by decide +kernel) fun g' hg' ↦ by
      simp only [List.mem_append, List.mem_singleton] at hg'
      rcases hg' with (((h | rfl) | h) | h) | rfl
      · exact .free (exactFreeG_of_callee (List.all_eq_true.mp vanish_exact g' h))
      · exact basisRow_exactOk
      · exact .free (exactFreeG_of_callee (List.all_eq_true.mp lr_exact g' h))
      · exact .free (exactFreeG_of_callee (List.all_eq_true.mp slow_exact g' h))
      · exact .free (exactFreeG_of (j := idx% «eq_prefix_chain») (by decide +kernel))

/-! ## `pcs_vanish_invs` -/

theorem vanish_pure : coreProgram.PureIn vanishInvsNames :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- The cells `pcs_vanish_invs__L{mu}` writes: the `mu` vanishing inverses. -/
def vanishW (mu : ℕ) : List E := (List.range mu).map fun t ↦ word (vanishInv (lrVo mu + t)) 0

/-- **`pcs_vanish_invs__L{m + 6}` is complete, placed, within its leaf's words**, on a layout
holding the cells it writes at `g^b`. -/
theorem vanishInvs_placed {m : ℕ} (hm : m < 21) (κ : ℕ) {Lin : Layout} {b : ℕ}
    (hin : (b, vanishW (m + 6)) ∈ Lin)
    (hW : ((Shp.leaf (vanishInvsNames.getD m 0) []).eval true wcertOf B2C.fs).isSome = true) :
    CompleteAtDTB B2C.fs B2C.cert κ (vanishInvsNames.getD m 0) Lin [ofK (addressOfIndex b)]
      (Returns [0]) (fun _ ↦ True) (shpW (.leaf (vanishInvsNames.getD m 0) [])) :=
  (completeAt_of_rel_pureBat vanish_pure (mem_getD (l := vanishInvsNames) hm)
    (fun rd hL ↦ vanishInvs_complete hm fun t ht ↦
      load_of_memL hL hin (by rw [vanishW, List.length_map, List.length_range]; exact ht)
        (getD_map_range _ ht)) κ
    fun rd t hn hv hb ↦ leaf_words_le hW hn hv hb fun q hq ↦ absurd hq List.not_mem_nil).toDTB

/-! ## `pcs_basis_row` -/

/-- `pcs_basis_row`'s body before its `ret`: its two chains' buffers of `mu + 1` cells, the first
loop, `is_zero` of the challenges' product, the second loop. -/
def basisRowPre : List Stmt :=
  [osCst 5 (gw 1), osMul 6 4 5, .atom (.hint (.allocDyn (.n 7) (.n 6))),
    osCst 8 (gw 1), osMul 9 4 8, .atom (.hint (.allocDyn (.n 10) (.n 9))),
    osCst 11 (word 1 0), osLd 11 7 0, osCst 12 (word 1 0), osAdd 13 12 4, osCst 14 (word 1 0),
    .callIf (.n 13) fn_idx% «pcs_basis_row_loop0» [.n 14, .n 4, .n 7, .n 0],
    osMul 15 7 4, osLd 16 15 0, .call fn_idx% «is_zero» [.n 16] [.n 17],
    osCst 18 (word 1 0), osAdd 19 18 17, osLd 3 10 0,
    osCst 20 (word 1 0), osAdd 21 20 4, osCst 22 (word 1 0),
    .callIf (.n 21) fn_idx% «pcs_basis_row_loop1»
      [.n 22, .n 4, .n 0, .n 2, .n 1, .n 19, .n 17, .n 10],
    osMul 23 10 4, osLd 24 23 0, .atom (.copy (.n 25) (.n 16)), .atom (.copy (.n 26) (.n 17))]

/-- **`pcs_basis_row` is its template.** -/
theorem basisRow_is : FnIs fn_idx% «pcs_basis_row» (osParams 5)
    (basisRowPre ⧺ [.ret [.n 24, .n 25, .n 26]]) :=
  ⟨_, find% «pcs_basis_row», rfl, by kernel_rfl⟩

/-- The frames `pcs_basis_row` sets up. -/
theorem basisRowPre_calls (σ : Val) : flatCalls basisRowPre σ =
    [Main.mkCall σ (some (.n 13), fn_idx% «pcs_basis_row_loop0», [.n 14, .n 4, .n 7, .n 0], []),
      Main.mkCall σ (none, fn_idx% «is_zero», [.n 16], [.n 17]),
      Main.mkCall σ (some (.n 21), fn_idx% «pcs_basis_row_loop1»,
        [.n 22, .n 4, .n 0, .n 2, .n 1, .n 19, .n 17, .n 10], [])] := rfl

theorem brLoop0_pure : coreProgram.PureIn [fn_idx% «pcs_basis_row_loop0»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

theorem brLoop1_pure : coreProgram.PureIn [fn_idx% «pcs_basis_row_loop1»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- `pcs_basis_row`'s first chain: the challenges' prefix products. -/
noncomputable def acW (mu : ℕ) (X : ℕ → E) : List E :=
  (List.range (mu + 1)).map fun j ↦ ∏ t ∈ Finset.range j, X t

/-- `pcs_basis_row`'s second chain: the scale times the prefix products of the challenges and the
inverses. -/
noncomputable def scW (mu : ℕ) (scale : E) (X I : ℕ → E) : List E :=
  (List.range (mu + 1)).map fun j ↦ scale * ∏ t ∈ Finset.range j, (X t * I t)

/-- **`pcs_basis_row`'s honest valuation**, its buffers from `g^b`. -/
noncomputable def basisRowVal (pts row invs scale : E) (mu b : ℕ) (P S : E) : Val := fun v ↦
  [pts, row, invs, scale, gen ^ mu, gw 1, gen ^ (mu + 1), ofK (addressOfIndex b), gw 1,
    gen ^ (mu + 1), ofK (addressOfIndex (b + (mu + 1))), 1, 1, 1 + gen ^ mu, 1,
    ofK (addressOfIndex (b + mu)), P, zeroOf P, 1, 1 + zeroOf P, 1, 1 + gen ^ mu, 1,
    ofK (addressOfIndex (b + (mu + 1) + mu)), S, P, zeroOf P].getD v.idx 0

/-- `pcs_basis_row`'s callees, reading the words `L`. -/
noncomputable abbrev basisRowKids (L : Layout) (pts row invs : E) (mu b : ℕ) (P : E) : List Kid :=
  [⟨fn_idx% «pcs_basis_row_loop0», true, [1, gen ^ mu, ofK (addressOfIndex b), pts], L,
      Returns []⟩,
    ⟨fn_idx% «is_zero», true, [P], [], Returns [zeroOf P]⟩,
    ⟨fn_idx% «pcs_basis_row_loop1», true,
      [1, gen ^ mu, pts, invs, row, 1 + zeroOf P, zeroOf P, ofK (addressOfIndex (b + (mu + 1)))],
      L, Returns []⟩]

/-- **`pcs_basis_row`'s words** on `mu` challenges: its frame, its two buffers of `mu + 1` cells,
its two loops' runs and `is_zero`. -/
noncomputable def basisRowWords (mu : ℕ) : ℕ :=
  B2C.fs fn_idx% «pcs_basis_row» + 2 * (mu + 1) +
    (shpW (.loop fn_idx% «pcs_basis_row_loop0» 0 mu) + (shpW (.leaf fn_idx% «is_zero» []) +
      shpW (.loop fn_idx% «pcs_basis_row_loop1» 0 mu)))

/-- **`pcs_basis_row` is complete, placed, within `basisRowWords`**, `0 < mu`, on a layout holding
the challenges `X` at `pts`, nonzero inverses `I` at `invs` and the row's cells `dZv` at `row`: it
returns `scale` times the challenges and the inverses, the challenges' product and its zero flag. -/
theorem basisRow_placed {mu : ℕ} (hmu0 : 0 < mu) (hmu : mu < 2 ^ 32) (κ : ℕ) {Lin : Layout}
    {pts row invs scale : E} {X I : ℕ → E} (hI0 : ∀ t < mu, I t ≠ 0)
    (hmem : ∀ rd, MemL rd Lin → (∀ t < mu, LoadHolds rd pts t (X t)) ∧
      (∀ t < mu, LoadHolds rd invs t (I t)) ∧
      ∀ t < mu, LoadHolds rd row t (dZv (X t) (I t) (zeroOf (∏ s ∈ Finset.range mu, X s))))
    (hW0 : ((Shp.loop fn_idx% «pcs_basis_row_loop0» 0 mu).eval true wcertOf B2C.fs).isSome = true)
    (hWz : ((Shp.leaf fn_idx% «is_zero» []).eval true wcertOf B2C.fs).isSome = true)
    (hW1 : ((Shp.loop fn_idx% «pcs_basis_row_loop1» 0 mu).eval true wcertOf B2C.fs).isSome = true) :
    CompleteAtDTB B2C.fs B2C.cert κ fn_idx% «pcs_basis_row» Lin [pts, row, invs, scale, gen ^ mu]
      (Returns [scale * ∏ t ∈ Finset.range mu, (X t * I t), ∏ t ∈ Finset.range mu, X t,
        zeroOf (∏ t ∈ Finset.range mu, X t)]) (fun _ ↦ True) (basisRowWords mu) := by
  obtain ⟨fn, hf, hps, hb⟩ := basisRow_is
  have hlt : mu < 2 ^ 64 - 1 := lt_of_lt_of_le hmu (by decide)
  have hne : (1 : E) + gen ^ mu ≠ 0 := one_add_gen_ne hlt (by omega)
  have hone : (1 : E) = ofK (addressOfIndex 0) := by rw [← gen_pow_eq_ofK, pow_zero]
  -- the buffers' words on a memory holding them
  have hbuf : ∀ (B : ℕ) (rd : Reader),
      MemL rd (bufL B [mu + 1, mu + 1] [acW mu X, scW mu scale X I]) →
      (∀ j ≤ mu, LoadHolds rd (ofK (addressOfIndex B)) j (∏ t ∈ Finset.range j, X t)) ∧
      ∀ j ≤ mu, LoadHolds rd (ofK (addressOfIndex (B + (mu + 1)))) j
        (scale * ∏ t ∈ Finset.range j, (X t * I t)) := fun B rd hB ↦
    ⟨fun j hj ↦ load_of_memL hB (mem_bufL_head _ _ _ _ _)
        (by rw [acW, List.length_map, List.length_range]; omega) (getD_map_range _ (by omega)),
      fun j hj ↦ load_of_memL hB (mem_bufL_tail (mem_bufL_head _ _ _ _ _))
        (by rw [scW, List.length_map, List.length_range]; omega) (getD_map_range _ (by omega))⟩
  have hloops : ∀ (B : ℕ) (rd : Reader),
      MemL rd (bufL B [mu + 1, mu + 1] [acW mu X, scW mu scale X I] ++ Lin) → _ :=
    fun B rd hL ↦
      basisRow_loops hmu0 (hmem rd (Main.memL_append.mp hL).2).1
        (hmem rd (Main.memL_append.mp hL).2).2.1 hI0 (hmem rd (Main.memL_append.mp hL).2).2.2
        (hbuf B rd (Main.memL_append.mp hL).1).1 (hbuf B rd (Main.memL_append.mp hL).1).2
  refine (completeAt_flatDTB (fs := B2C.fs) (cert := B2C.cert) hf (by decide +kernel) κ Lin
    [pts, row, invs, scale, gen ^ mu]
    [scale * ∏ t ∈ Finset.range mu, (X t * I t), ∏ t ∈ Finset.range mu, X t,
      zeroOf (∏ t ∈ Finset.range mu, X t)] hb rfl rfl [mu + 1, mu + 1]
    (fun _ ↦ [acW mu X, scW mu scale X I])
    (fun _ ↦ .cons (by rw [acW, List.length_map, List.length_range])
      (.cons (by rw [scW, List.length_map, List.length_range]) .nil))
    (fun fp ↦ basisRowKids (bufL (fp + B2C.fs fn_idx% «pcs_basis_row») [mu + 1, mu + 1]
      [acW mu X, scW mu scale X I] ++ Lin) pts row invs mu (fp + B2C.fs fn_idx% «pcs_basis_row»)
      (∏ t ∈ Finset.range mu, X t))
    (fun _ ↦ True) [fun _ ↦ True, fun _ ↦ True, fun _ ↦ True]
    [shpW (.loop fn_idx% «pcs_basis_row_loop0» 0 mu), shpW (.leaf fn_idx% «is_zero» []),
      shpW (.loop fn_idx% «pcs_basis_row_loop1» 0 mu)]
    (shpW (.loop fn_idx% «pcs_basis_row_loop0» 0 mu) + (shpW (.leaf fn_idx% «is_zero» []) +
      shpW (.loop fn_idx% «pcs_basis_row_loop1» 0 mu)))
    (fun fp ↦ ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, trivial⟩)
    (fun _ ↦ by simp [kidsBoundL]) (fun _ ↦ by simp)
    (fun fp k hk _ i hi ↦ ?_) (fun fp rd hB hLin k hk ↦ ?_)
    (fun fp outs ho rd _ hB hLin ↦ ?_)).mono ?_ (fun _ _ ↦ trivial)
  · -- the first loop
    exact (completeAt_of_rel_pureBat brLoop0_pure (List.mem_singleton_self _)
      (fun rd hL ↦ (hloops _ rd hL).1.2 hne) κ
      fun rd t hn hv hb' ↦ loop_words_le hW0 hn hv hb' hone (gen_pow_eq_ofK mu)).toDTB
  · -- `is_zero`
    exact completeRelRegDB_of_iff iz_leafSpec (fun rd a r ↦ is_zero_iff rd a r) κ
      (fun rd t args rets hn hv hb' ↦ leaf_words_le hWz hn hv hb'
        fun q hq ↦ absurd hq List.not_mem_nil) _ _ []
      (fun p hp ↦ absurd hp List.not_mem_nil) fun _ _ _ ↦ rfl
  · -- the second loop
    exact (completeAt_of_rel_pureBat brLoop1_pure (List.mem_singleton_self _)
      (fun rd hL ↦ (hloops _ rd hL).2.2 hne) κ
      fun rd t hn hv hb' ↦ loop_words_le hW1 hn hv hb' hone (gen_pow_eq_ofK mu)).toDTB
  · simp only [basisRowKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact regionL_of_append hi
    · obtain ⟨q, hq, -⟩ := hi
      exact absurd hq List.not_mem_nil
    · exact regionL_of_append hi
  · simp only [basisRowKids, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact Main.memL_append.mpr ⟨hB, hLin⟩
    · exact fun q hq ↦ absurd hq List.not_mem_nil
    · exact Main.memL_append.mpr ⟨hB, hLin⟩
  · -- the valuation
    obtain ⟨hac, hsc⟩ := hbuf _ rd hB
    obtain ⟨c0, c1⟩ := hloops _ rd (Main.memL_append.mpr ⟨hB, hLin⟩)
    match outs, ho with
    | [o0, o1, o2], ⟨h0, h1, h2, _⟩ =>
    have hcm : CallsMatch (basisRowVal pts row invs scale mu (fp + B2C.fs fn_idx% «pcs_basis_row»)
        (∏ t ∈ Finset.range mu, X t) (scale * ∏ t ∈ Finset.range mu, (X t * I t)))
        (flatCalls basisRowPre (basisRowVal pts row invs scale mu
          (fp + B2C.fs fn_idx% «pcs_basis_row») (∏ t ∈ Finset.range mu, X t)
          (scale * ∏ t ∈ Finset.range mu, (X t * I t))))
        (basisRowKids (bufL (fp + B2C.fs fn_idx% «pcs_basis_row») [mu + 1, mu + 1]
          [acW mu X, scW mu scale X I] ++ Lin) pts row invs mu
          (fp + B2C.fs fn_idx% «pcs_basis_row») (∏ t ∈ Finset.range mu, X t)) [o0, o1, o2] := by
      rw [basisRowPre_calls]
      exact ⟨rfl, decide_eq_true hne, fun _ ↦ ⟨rfl, (h0 rfl).1.symm⟩, rfl, rfl,
        fun _ ↦ ⟨rfl, (h1 rfl).1.symm⟩, rfl, decide_eq_true hne,
        fun _ ↦ ⟨rfl, (h2 rfl).1.symm⟩, trivial⟩
    refine ⟨_, by rw [hps]; rfl,
      dispOk_of_dispatches fun y fs a r hm ↦ by
        simp [basisRowPre, osCst, osMul, osLd, osAdd] at hm,
      ?_, ?_, rfl, hcm, fun q hq ↦ ?_, trivial⟩
    · rw [hb]
      refine (holdsList_flat_ret basisRowPre rfl _ _).mpr ⟨?_, rfl⟩
      simp only [basisRowPre, allOk_cons, allOk_nil, and_true, true_and, StmtOk, Atom.Holds,
        osMul, osLd, osAdd, osCst, word_one, List.map_cons, List.map_nil]
      refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, rfl, rfl, rfl, c0, (ofK_addr_mul_gen_pow _ _).symm, ?_,
        (is_zero_iff rd _ _).mpr rfl, rfl, rfl, ?_, rfl, rfl, rfl, c1,
        (ofK_addr_mul_gen_pow _ _).symm, ?_, rfl, rfl⟩
      · show gen ^ (mu + 1) = gen ^ mu * gw 1
        rw [Whir.gw_eq (by decide), pow_succ, pow_one]
      · show gen ^ (mu + 1) = gen ^ mu * gw 1
        rw [Whir.gw_eq (by decide), pow_succ, pow_one]
      · have h := hac 0 (Nat.zero_le _)
        rw [Finset.prod_range_zero] at h
        exact h
      · exact load_ptr_add.mpr (hac mu le_rfl)
      · have h := hsc 0 (Nat.zero_le _)
        rw [Finset.prod_range_zero, mul_one] at h
        exact h
      · exact load_ptr_add.mpr (hsc mu le_rfl)
    · show [logG (gen ^ (mu + 1)), logG (gen ^ (mu + 1))] = [mu + 1, mu + 1]
      rw [logG_gen_pow (by omega)]
    · rw [flatMap_loadsEv _ _ rfl, show basisRowPre.filterMap Stmt.loadS =
        [(.n 7, 0), (.n 15, 0), (.n 10, 0), (.n 23, 0)] from rfl] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have hla : (acW mu X).length = mu + 1 := by rw [acW, List.length_map, List.length_range]
      have hls : (scW mu scale X I).length = mu + 1 := by
        rw [scW, List.length_map, List.length_range]
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨_, Main.addr_ofK _ 0, Or.inr (regionL_entry (mem_bufL_head _ _ _ _ _) (by omega)
          (by rw [hla]; omega))⟩
      · exact ⟨_, Main.addr_ofK _ 0, Or.inr (regionL_entry (mem_bufL_head _ _ _ _ _) (by omega)
          (by rw [hla]; omega))⟩
      · exact ⟨_, Main.addr_ofK _ 0, Or.inr (regionL_entry
          (mem_bufL_tail (mem_bufL_head _ _ _ _ _)) (by omega) (by rw [hls]; omega))⟩
      · exact ⟨_, Main.addr_ofK _ 0, Or.inr (regionL_entry
          (mem_bufL_tail (mem_bufL_head _ _ _ _ _)) (by omega) (by rw [hls]; omega))⟩
  · simp only [basisRowWords, List.sum_cons, List.sum_nil]
    omega

/-! ## `level_residual` -/

/-- `level_residual`'s two returns are the chains `resAllN` at folds that are a function of the
positions. -/
theorem lrRet_eq_resAllN {Q mu : ℕ} {D p Fold : ℕ → E} {fo : E → E} {M : E}
    (h : ∀ k < Q, Fold k = fo (p k)) :
    lrRet Q mu D p fo M = resAllN Q mu (lrVo mu) D p Fold M := by
  unfold lrRet resAllN
  rw [List.map_congr_left (g := fun k ↦ (p k, Fold k))
    fun k hk ↦ by rw [h k (List.mem_range.mp hk)]]
  rfl

/-- **`level_residual__L{m + 6}` is complete, placed, within its leaf's words**, at `Q` queries,
`resBatch ≤ Q ≤ 2^20`, on a layout holding the positions `p` and their folds `fo` at `g^qE` and
the row `D` at `g^rowE`. -/
theorem levelResidual_placed {m : ℕ} (hm : m < 21) {Q : ℕ} (hQ8 : resBatch ≤ Q)
    (hQ20 : Q ≤ 2 ^ 20) (κ : ℕ) {Lin : Layout} {qE rowE : ℕ} {M : E} {D p : ℕ → E} {fo : E → E}
    (hq : ∀ t < Q, RegionL Lin (qE + t)) (hfr : ∀ t < Q, RegionL Lin (qE + (qFold + t)))
    (hrow : ∀ t < m + 6, RegionL Lin (rowE + t))
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin →
      (∀ i < Q, LoadHolds rd (ofK (addressOfIndex qE)) i (p i)) ∧
      (∀ i < Q, LoadHolds rd (ofK (addressOfIndex qE)) (qFold + i) (fo (p i))) ∧
      ∀ s < m + 6, LoadHolds rd (ofK (addressOfIndex rowE)) s (D s))
    (hW : ((Shp.leaf (lrNames.getD m 0) [(3, Q / resBatch), (4, Q % resBatch)]).eval true wcertOf
      B2C.fs).isSome = true) :
    CompleteAtDTB B2C.fs B2C.cert κ (lrNames.getD m 0) Lin
      [ofK (addressOfIndex qE), ofK (addressOfIndex rowE), M, gen ^ (Q / resBatch),
        gen ^ (Q % resBatch)]
      (Returns [(lrRet Q (m + 6) D p fo M).1, (lrRet Q (m + 6) D p fo M).2]) (fun _ ↦ True)
      (shpW (.leaf (lrNames.getD m 0) [(3, Q / resBatch), (4, Q % resBatch)])) := by
  obtain ⟨e, he, e1, e2⟩ := lr_table hm
  have h := level_residual_completeAtB B2C.fs B2C.cert κ
    (fun f ↦ lt_trans (B2C.fs_lt f) (by norm_num)) e he Q hQ8 hQ20
    (shpW (.leaf (lrNames.getD m 0) [(3, Q / resBatch), (4, Q % resBatch)]))
    fun rd t args rets hn ha hv hb ↦ leaf_words_le hW (hn.trans e1) hv hb fun s hs ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      exacts [ha.1, ha.2]
  rw [e1, e2] at h
  refine (h Lin (ofK (addressOfIndex qE)) (ofK (addressOfIndex rowE)) M D p fo
    (fun s hs t ht ↦ ?_) (fun t ht ↦ ⟨_, Main.addr_ofK qE _, hfr t ht⟩) hmem).toB.toDTB
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨_, Main.addr_ofK qE t, hq t ht⟩
  · exact ⟨_, Main.addr_ofK rowE t, hrow t ht⟩

/-! ## `pcs_residual_slow` -/

/-- `pcs_residual_slow`'s body before its `ret`. -/
def slowPre (pre : ℕ) (lrs : FnId) : List Stmt :=
  [.atom (.const (.n 6) (gw pre)), .atom (.mul (.n 7) (.n 1) (.n 6)),
    .call lrs [.n 0, .n 1, .n 7, .n 2, .n 3, .n 4, .n 5] [.n 8]]

theorem slowWrapBody_eq (pre : ℕ) (lrs : FnId) :
    slowWrapBody pre lrs = slowPre pre lrs ⧺ [.ret [.n 8]] := rfl

/-- The frame `pcs_residual_slow` sets up. -/
theorem slowPre_calls (pre : ℕ) (lrs : FnId) (σ : Val) : flatCalls (slowPre pre lrs) σ =
    [⟨lrs, [.n 0, .n 1, .n 7, .n 2, .n 3, .n 4, .n 5], [.n 8], true⟩] := rfl

/-- `pcs_residual_slow`'s honest valuation. -/
def slowWrapVal (q pts lam z qb qr c t r : E) : Val := fun v ↦
  [q, pts, lam, z, qb, qr, c, t, r].getD v.idx 0

private theorem slow_notLoop : slowNames.all (fun g ↦ !coreProgram.loop g) = true := by
  decide +kernel

/-- **`pcs_residual_slow__L{m + 6}_L{yr}` is complete, placed, within its frame and the words of
the `level_residual_slow` it calls**, at `Q` queries, `resBatch ≤ Q ≤ 2^20`, a flag `z ∈ {0, 1}`,
on a layout holding the positions `p` at `g^qE` and the challenges `cs` at `g^ptsE`. -/
theorem residualSlow_placed {m : ℕ} (hm : m < 21) {Q : ℕ} (hQ8 : resBatch ≤ Q)
    (hQ20 : Q ≤ 2 ^ 20) {κ : ℕ} (hκ : 11 ≤ κ) {Lin : Layout} {qE ptsE : ℕ} {lam z : E}
    {p cs : ℕ → E} (hz : z = 0 ∨ z = 1) (hq : ∀ t < Q, RegionL Lin (qE + t))
    (hpts : ∀ t < m + 6, RegionL Lin (ptsE + t))
    (hmem : ∀ rd, LowDef κ rd → MemL rd Lin →
      (∀ k < Q, LoadHolds rd (ofK (addressOfIndex qE)) k (p k)) ∧
      ∀ t < m + 6, LoadHolds rd (ofK (addressOfIndex ptsE)) t (cs t))
    (hW : ((Shp.leaf (lrsNames.getD m 0) [(5, Q / resBatch), (6, Q % resBatch)]).eval true wcertOf
      B2C.fs).isSome = true) :
    CompleteAtDTB B2C.fs B2C.cert κ (slowNames.getD m 0) Lin
      [ofK (addressOfIndex qE), ofK (addressOfIndex ptsE), lam, z, gen ^ (Q / resBatch),
        gen ^ (Q % resBatch)]
      (Returns [slowVal Q (m + 6) (lrVo (m + 6)) p cs lam z]) (fun _ ↦ True)
      (B2C.fs (slowNames.getD m 0) +
        shpW (.leaf (lrsNames.getD m 0) [(5, Q / resBatch), (6, Q % resBatch)])) := by
  obtain ⟨fn, hf, hps, hb⟩ := slowWrap_is hm
  obtain ⟨e, he, e1, e2, e3, e4⟩ := slow_lrs_mem hm
  have hy : slowYr m ≤ m + 6 := by unfold slowYr; omega
  have hpre : m + 6 - slowYr m < u128Bound := lt_of_le_of_lt (Nat.sub_le _ _)
    (lt_of_lt_of_le (show m + 6 < 27 by omega) (by decide))
  have hl : coreProgram.loop (slowNames.getD m 0) = false := by
    have := List.all_eq_true.mp slow_notLoop _ (mem_getD (l := slowNames) hm)
    simpa using this
  -- the callee, within its leaf's words
  have hk := level_residual_slow_completeAt B2C.fs B2C.cert κ B2C.runsFit B2C.runsConsec hκ e he Q
    hQ8 hQ20 (some (shpW (.leaf (lrsNames.getD m 0) [(5, Q / resBatch), (6, Q % resBatch)])))
    (fun B hB ↦ by
      cases hB
      exact ⟨fun f ↦ lt_trans (B2C.fs_lt f) (by norm_num),
        fun rd t args rets hn ha hv hb' ↦ leaf_words_le hW (hn.trans e1) hv hb' fun s hs ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          exacts [ha.1, ha.2]⟩)
    Lin (ofK (addressOfIndex qE)) (ofK (addressOfIndex ptsE))
    (ofK (addressOfIndex (ptsE + (m + 6 - slowYr m)))) lam z p cs hz
    (fun s hs t ht ↦ by
      rw [e2, e3] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨_, Main.addr_ofK qE t, hq t ht⟩
      · dsimp only at ht
        exact ⟨_, Main.addr_ofK ptsE t, hpts t (by omega)⟩
      · dsimp only at ht
        exact ⟨_, Main.addr_ofK (ptsE + (m + 6 - slowYr m)) t, by
          rw [Nat.add_assoc]
          exact hpts _ (by omega)⟩)
    (fun rd hlow hL ↦ by
      rw [e2, e3]
      exact ⟨(hmem rd hlow hL).1, fun t ht ↦ (hmem rd hlow hL).2 t (by omega),
        fun j hj ↦ load_ptr_add.mpr ((hmem rd hlow hL).2 _ (by omega))⟩)
  rw [e1, e2, e3, e4, Nat.sub_add_cancel hy] at hk
  refine ((Digest.completeAt_selDTBRK (fs := B2C.fs) (cert := B2C.cert) hf hl κ Lin
    [ofK (addressOfIndex qE), ofK (addressOfIndex ptsE), lam, z, gen ^ (Q / resBatch),
      gen ^ (Q % resBatch)]
    [slowVal Q (m + 6) (lrVo (m + 6)) p cs lam z]
    (pre := slowPre (m + 6 - slowYr m) (lrsNames.getD m 0)) (vs := [.n 8]) rfl rfl []
    (fun _ ↦ []) (fun _ ↦ .nil)
    (fun _ ↦ [⟨lrsNames.getD m 0, true,
      [ofK (addressOfIndex qE), ofK (addressOfIndex ptsE),
        ofK (addressOfIndex (ptsE + (m + 6 - slowYr m))), lam, z, gen ^ (Q / resBatch),
        gen ^ (Q % resBatch)], Lin, Returns [slowVal Q (m + 6) (lrVo (m + 6)) p cs lam z]⟩])
    (fun _ _ ↦ True) (fun _ ↦ [fun _ ↦ True])
    [shpW (.leaf (lrsNames.getD m 0) [(5, Q / resBatch), (6, Q % resBatch)])]
    (shpW (.leaf (lrsNames.getD m 0) [(5, Q / resBatch), (6, Q % resBatch)]))
    (fun _ ↦ ⟨fun _ ↦ hk.toB.toDTB.toR, trivial⟩) (fun _ ↦ by simp [kidsBoundL])
    (fun _ _ ↦ le_rfl)
    (fun _ k hk' _ i hi ↦ by
      rw [List.mem_singleton.mp hk'] at hi
      exact Or.inl hi)
    (fun _ rd _ hLin k hk' ↦ by
      rw [List.mem_singleton.mp hk']
      exact hLin)
    (fun fp outs ho rd _ _ hLin hKF ↦ ?_)).toDTB fun _ _ _ ↦ trivial).mono
      (by simp only [List.sum_nil]; omega) (fun _ h ↦ h)
  match outs, ho with
  | [o], ⟨h0, _⟩ =>
  let σ : Val := slowWrapVal (ofK (addressOfIndex qE)) (ofK (addressOfIndex ptsE)) lam z
    (gen ^ (Q / resBatch)) (gen ^ (Q % resBatch)) (gw (m + 6 - slowYr m))
    (ofK (addressOfIndex (ptsE + (m + 6 - slowYr m)))) (slowVal Q (m + 6) (lrVo (m + 6)) p cs lam z)
  have hcm : CallsMatch σ (flatCalls (slowPre (m + 6 - slowYr m) (lrsNames.getD m 0)) σ)
      [⟨lrsNames.getD m 0, true,
        [ofK (addressOfIndex qE), ofK (addressOfIndex ptsE),
          ofK (addressOfIndex (ptsE + (m + 6 - slowYr m))), lam, z, gen ^ (Q / resBatch),
          gen ^ (Q % resBatch)], Lin, Returns [slowVal Q (m + 6) (lrVo (m + 6)) p cs lam z]⟩]
      [o] := by
    rw [slowPre_calls]
    exact ⟨rfl, rfl, fun _ ↦ ⟨rfl, (h0 rfl).1.symm⟩, trivial⟩
  obtain ⟨R, Dacc, Dk, b', N', hkf⟩ := hKF σ hcm
  have hrel := kidsFromInT_rel hkf
    ⟨lrsNames.getD m 0, [.n 0, .n 1, .n 7, .n 2, .n 3, .n 4, .n 5], [.n 8], true⟩
    (by rw [slowPre_calls]; exact List.mem_cons_self) rfl
  refine ⟨σ, by rw [hps]; rfl, ?_, ?_, rfl, rfl, hcm, fun q hq ↦ ?_, trivial⟩
  · rw [hb, slowWrapBody_eq]
    exact walk_flat _ _ _ rfl (dispOk_of_dispatches fun y fs a r hm' ↦ by
      simp [slowPre] at hm')
  · rw [hb, slowWrapBody_eq]
    refine (holdsList_flat_ret (slowPre _ _) rfl _ _).mpr ⟨?_, rfl⟩
    simp only [slowPre, allOk_cons, allOk_nil, and_true, StmtOk, Atom.Holds, List.map_cons,
      List.map_nil]
    refine ⟨rfl, ?_, hrel⟩
    show ofK (addressOfIndex (ptsE + (m + 6 - slowYr m))) =
      ofK (addressOfIndex ptsE) * gw (m + 6 - slowYr m)
    rw [Whir.gw_eq hpre, ofK_addr_mul_gen_pow]
  · rw [flatMap_loadsEv _ _ rfl] at hq
    exact absurd hq List.not_mem_nil

end
end LeanVM.Guest.B1.Pcs
