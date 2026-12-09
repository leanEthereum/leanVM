/-
  LeanVM.Guest.B1.Gkr.GlsEvery

  Every node of `gkr_layers__L{o}`'s re-chosen tree, from its layers' re-chosen subtrees.
-/

module

public import LeanVM.Guest.B1.Gkr.GlCLayers
public import LeanVM.Guest.B1.KeccakGkr.Reout
public import LeanVM.Guest.B1.Common.KSpecHeap
public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
import LeanVM.Guest.Memory.RetokCheck
import LeanVM.Guest.B1.Gkr.GlsWords
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Data.ValNames.gkr_last_layers__L
import LeanVM.Guest.Data.ValNames.gkr_layers__L
import LeanVM.Guest.Data.ValNames.gkr_layers__L_loop0
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.IntervalCases

/-!
# The radix-four layers' dispatch, node by node

`gkr_layers__L{o}` calls its loop and `gkr_last_layers__L{r}_L{o}`, which call the layers
`gkr_layer__L{j % 4}_L{o}` at `x_m = g^(j / 4)`, `x_j = g^j`, `j < 4n + r` (`GlCLayers`).

* `everyKids_reout_of`, `flat_every`: a flat node's re-chosen tree satisfies `Φ` when its node does and each
  entered callee's re-chosen tree does;
* `gls_every`: every node of `gkr_layers__L{o}`'s re-chosen tree satisfies `Φ`, given `Φ` at every node of
  `gkr_layers__L{o}`, its loop and `gkr_last_layers__L{r}_L{o}`, and every layer's re-chosen subtree;
* `gls_nodeKH`: those three functions' nodes are decorated on their own over any heap: they have no token value
  and no `KECCAK`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {rd : Reader} {Q Φ : FnId → Val → Prop} {U : FnId → List V} {ν : FnId → Val → V → E}

/-! ## A flat node -/

/-- **The callees' re-chosen trees satisfy `Φ`** when each entered one's does, valid on its call's words. -/
theorem everyKids_reout_of {σ : Val} : ∀ (cs : List Call) (ks : List Memory.Tree),
    Memory.Tree.KidsValid coreProgram rd σ cs ks → Memory.Tree.EveryKids Q ks →
    (∀ c ∈ cs, c.taken = true → ∀ k : Memory.Tree, k.name = c.f →
      k.Valid coreProgram rd (c.args.map σ) (c.rets.map σ) → k.Every Q → (k.reout U ν).Every Φ) →
    Memory.Tree.EveryKids Φ (Memory.Tree.reoutKids U ν ks)
  | [], [], _, _, _ => by rw [Memory.Tree.reoutKids, Memory.Tree.EveryKids]; trivial
  | c :: cs, k :: ks, ⟨hn, hkv, hv⟩, hE, h => by
    rw [Memory.Tree.EveryKids] at hE
    rw [Memory.Tree.reoutKids, Memory.Tree.EveryKids]
    refine ⟨?_, everyKids_reout_of cs ks hv hE.2 fun c' hc' => h c' (List.mem_cons_of_mem _ hc')⟩
    cases ht : c.taken
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hkv
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hkv
      rw [reout_phantom]
      exact Memory.Tree.every_phantom
    · simp only [ht, ↓reduceIte] at hkv
      exact h c List.mem_cons_self ht k hn hkv hE.1
  | [], _ :: _, hv, _, _ => hv.elim
  | _ :: _, [], hv, _, _ => hv.elim

/-- **A flat node's re-chosen tree satisfies `Φ`**: `Φ` at its re-chosen valuation, and each entered callee's
re-chosen tree, given the node's parameters and atoms. -/
theorem flat_every {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {pre : List Stmt} {vr : List V}
    (hbody : fn.body = pre ⧺ [.ret vr]) (hfl : pre.all Stmt.flat = true) {σ : Val} {bufs : List ℕ}
    {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) (hd : ∀ s ∈ pre, DispOk σ s)
    (hQ : (Memory.Tree.node f σ bufs ks).Every Q) (hΦ : Φ f (reoutVal U ν f σ))
    (hk : fn.params.map σ = args → (∀ a, Stmt.atom a ∈ pre → a.Holds rd σ) →
      ∀ c ∈ flatCalls pre σ, c.taken = true → ∀ k : Memory.Tree, k.name = c.f →
        k.Valid coreProgram rd (c.args.map σ) (c.rets.map σ) → k.Every Q → (k.reout U ν).Every Φ) :
    ((Memory.Tree.node f σ bufs ks).reout U ν).Every Φ := by
  obtain ⟨fn', hf', hpar, es, vs, hw, -, hes, hkv⟩ := hv
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  rw [hbody, walk_flat σ vr pre hfl hd, Out.ret.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  rw [(flat_parts σ pre hfl).2.2.2.1] at hkv
  rw [Memory.Tree.every_node] at hQ
  rw [reout_node', Memory.Tree.every_node]
  exact ⟨hΦ, everyKids_reout_of _ ks hkv hQ.2 (hk hpar fun a ha => hes (.atom a) (List.mem_flatMap.mpr
    ⟨.atom a, ha, by rw [show flEvs σ (.atom a) = [.atom a] from rfl]; exact List.mem_singleton_self _⟩))⟩

/-! ## The chain of layer calls -/

theorem glcChain_mem {o : ℕ} {hd : List V} {x0 c0 r p : ℕ} (hp : p < r) {s : Stmt}
    (hs : s ∈ glcStep o hd x0 c0 p) : s ∈ glcChain o hd x0 c0 r :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩, hs⟩

/-- **Call `p`'s `x_j`**: `X g^p`, the chain's atoms holding and its first `x_j` `X`. -/
theorem glcChain_xj {o : ℕ} {hd : List V} {x0 c0 r : ℕ} {σ : Val} {X : E} (hX : σ (.n x0) = X)
    (hat : ∀ a, Stmt.atom a ∈ glcChain o hd x0 c0 r → a.Holds rd σ) :
    ∀ p < r, σ (.n (glcXj x0 c0 p)) = X * gen ^ p
  | 0, _ => by simp [glcXj, hX]
  | p + 1, hp => by
    have ih := glcChain_xj hX hat p (by omega)
    have h1 := hat _ (glcChain_mem hp (s := .atom (.const (.n (c0 + 2 * (p + 1) - 2)) (word 2 0)))
      (by simp [glcStep]))
    have h2 := hat _ (glcChain_mem hp (s := .atom (.mul (.n (c0 + 2 * (p + 1) - 1))
      (.n (glcXj x0 c0 (p + 1 - 1))) (.n (c0 + 2 * (p + 1) - 2)))) (by simp [glcStep]))
    simp only [Atom.Holds] at h1 h2
    rw [show glcXj x0 c0 (p + 1) = c0 + 2 * (p + 1) - 1 by simp [glcXj], h2, h1, word_gen, Nat.add_sub_cancel,
      ih, pow_succ, mul_assoc]

/-- **The layer calls' re-chosen trees satisfy `Φ`**: call `p` is layer `4m + p`, at `x_m = g^m`. -/
private theorem glcCalls_every {o m r : ℕ} {h0 h1 h2 h3 : V} {x0 c0 : ℕ} {σ : Val}
    {layers rounds pts start gmu tabs stream : E}
    (hhd : [σ h0, σ h1, σ h2, σ h3, σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 8)] =
      [layers, rounds, pts, gen ^ m, start, gmu, tabs, stream])
    (hxj : ∀ p < r, σ (.n (glcXj x0 c0 p)) = gen ^ (4 * m + p))
    (hL : ∀ p < r, ∀ (t : Memory.Tree) (rets : List E), t.name = glLayerName p o →
      t.Valid coreProgram rd [layers, rounds, pts, gen ^ m, gen ^ (4 * m + p), start, gmu, tabs, stream] rets →
      t.Every Q → (t.reout U ν).Every Φ) :
    ∀ c ∈ (glcCalls o [h0, h1, h2, h3] x0 c0 r).map (Main.mkCall σ), c.taken = true → ∀ k : Memory.Tree,
      k.name = c.f → k.Valid coreProgram rd (c.args.map σ) (c.rets.map σ) → k.Every Q →
        (k.reout U ν).Every Φ := by
  intro c hc _ k hn hv hQ
  simp only [glcCalls, List.map_map, List.mem_map, List.mem_range] at hc
  obtain ⟨p, hp, rfl⟩ := hc
  simp only [Function.comp, Main.mkCall, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hn hv
  simp only [List.cons.injEq, and_true] at hhd
  obtain ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ := hhd
  rw [e0, e1, e2, e3, hxj p hp, e5, e6, e7, e8] at hv
  exact hL p hp k _ hn hv hQ

/-! ## The three functions -/

theorem par9_val {σ : Val} {args : List E} (h : glcPar9.map σ = args) (i : ℕ) (hi : i < 9) :
    σ (.n i) = args.getD i 0 := by
  subst h
  rw [glcPar9, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- **`gkr_last_layers__L{r}_L{o}`'s re-chosen tree** at `x_m = g^n`: layers `4n + p`, `p < r`. -/
private theorem glLast_every {o r n : ℕ} (ho : o < 2) (hr : r < 4) {layers rounds pts start gmu tabs stream : E}
    (hΦ : ∀ σ, Φ (glcLastN r o) σ)
    (hL : ∀ p < r, ∀ (t : Memory.Tree) (rets : List E), t.name = glLayerName p o →
      t.Valid coreProgram rd [layers, rounds, pts, gen ^ n, gen ^ (4 * n + p), start, gmu, tabs, stream] rets →
      t.Every Q → (t.reout U ν).Every Φ)
    {t : Memory.Tree} {rets : List E} (hnm : t.name = glcLastN r o)
    (hv : t.Valid coreProgram rd [layers, rounds, pts, gen ^ n, gen ^ (4 * n), start, gmu, tabs, stream] rets)
    (hQ : t.Every Q) : (t.reout U ν).Every Φ := by
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs ks =>
  simp only [Memory.Tree.name] at hnm
  subst hnm
  obtain ⟨fn, hf, hps, hbody⟩ := glcFnCheck_sound ((glc_layers_check o ho).2.2 r hr)
  have hc := (gl_last_chk o ho).1 r hr
  simp only [glLastChk, Bool.and_eq_true] at hc
  obtain ⟨hsplit, hfl, -, hcs, -⟩ := gwChk_sound hc.1
  refine flat_every hf (hbody.trans hsplit) hfl hv (gw_dispOk hc.2) hQ (hΦ _) fun hpar hat => ?_
  rw [hps] at hpar
  have p0 : σ (.n 0) = layers := par9_val hpar 0 (by norm_num)
  have p1 : σ (.n 1) = rounds := par9_val hpar 1 (by norm_num)
  have p2 : σ (.n 2) = pts := par9_val hpar 2 (by norm_num)
  have p3 : σ (.n 3) = gen ^ n := par9_val hpar 3 (by norm_num)
  have p4 : σ (.n 4) = gen ^ (4 * n) := par9_val hpar 4 (by norm_num)
  have p5 : σ (.n 5) = start := par9_val hpar 5 (by norm_num)
  have p6 : σ (.n 6) = gmu := par9_val hpar 6 (by norm_num)
  have p7 : σ (.n 7) = tabs := par9_val hpar 7 (by norm_num)
  have p8 : σ (.n 8) = stream := par9_val hpar 8 (by norm_num)
  have hin : ∀ s ∈ glcChain o [.n (valf% «gkr_last_layers» "layers"), .n (valf% «gkr_last_layers» "rounds"),
      .n (valf% «gkr_last_layers» "gkr_pts"), .n (valf% «gkr_last_layers» "n_four")] 4 9 r,
      s ∈ (glcLastBody r o).dropLast := fun s hs => by
    rw [glcLastBody, List.dropLast_append_of_ne_nil (by simp)]
    exact List.mem_append_left _ hs
  rw [flatCalls, gw_callSF hc.2, hcs]
  refine glcCalls_every (by simp [p0, p1, p2, p3, p5, p6, p7, p8]) (fun p hp => ?_) hL
  rw [glcChain_xj p4 (fun a ha => hat a (hin _ ha)) p hp, pow_add]

/-- **`gkr_layers__L{o}`'s loop's re-chosen tree** from `g^c` below `g^n`, `k` iterations left. -/
private theorem glsl_every {o n : ℕ} (ho : o < 2) {layers rounds pts start gmu tabs stream : E}
    (hΦ : ∀ σ, Φ (glcLsLN o) σ)
    (hL : ∀ j < 4 * n, ∀ (t : Memory.Tree) (rets : List E), t.name = glLayerName (j % 4) o →
      t.Valid coreProgram rd [layers, rounds, pts, gen ^ (j / 4), gen ^ j, start, gmu, tabs, stream] rets →
      t.Every Q → (t.reout U ν).Every Φ) :
    ∀ k c (t : Memory.Tree) (rets : List E), c + k = n → 0 < k → t.name = glcLsLN o →
      t.Valid coreProgram rd [gen ^ c, gen ^ n, layers, rounds, pts, start, gmu, tabs, stream] rets →
      t.Every Q → (t.reout U ν).Every Φ := by
  obtain ⟨fn, hf, hps, hbody⟩ := glcFnCheck_sound (glc_layers_check o ho).2.1
  have hc := (gl_last_chk o ho).2
  simp only [glslChk, Bool.and_eq_true] at hc
  obtain ⟨hsplit, hfl, -, hcs, has⟩ := gwChk_sound hc.1
  have hnd := hc.2
  have hin : ∀ s, s ∈ [Stmt.atom (.mul (.n (valf% «gkr_layers» «_loop0» "x4~0"))
        (.n (valf% «gkr_layers» «_loop0» "x_m"))
        (.n (valf% «gkr_layers» «_loop0» "x_m"))), .atom (.mul (.n (valf% «gkr_layers» «_loop0» "x4"))
        (.n (valf% «gkr_layers» «_loop0» "x4~0")) (.n (valf% «gkr_layers» «_loop0» "x4~0")))] ⧺
      glcChain o [.n (valf% «gkr_layers» «_loop0» "layers"), .n (valf% «gkr_layers» «_loop0» "rounds"),
        .n (valf% «gkr_layers» «_loop0» "gkr_pts"), .n (valf% «gkr_layers» «_loop0» "x_m")] 10 11 4 →
      s ∈ (glcLsLBody o).dropLast := fun s hs => by
    rw [glcLsLBody, List.dropLast_append_of_ne_nil (by simp)]
    exact List.mem_append_left _ hs
  intro k
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k ih =>
  intro c t rets hck _ hnm hv hQ
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs ks =>
  simp only [Memory.Tree.name] at hnm
  subst hnm
  refine flat_every hf (hbody.trans hsplit) hfl hv (gw_dispOk hnd) hQ (hΦ _) fun hpar hat => ?_
  rw [hps] at hpar
  have p0 : σ (.n 0) = gen ^ c := par9_val hpar 0 (by norm_num)
  have p1 : σ (.n 1) = gen ^ n := par9_val hpar 1 (by norm_num)
  have p2 : σ (.n 2) = layers := par9_val hpar 2 (by norm_num)
  have p3 : σ (.n 3) = rounds := par9_val hpar 3 (by norm_num)
  have p4 : σ (.n 4) = pts := par9_val hpar 4 (by norm_num)
  have p5 : σ (.n 5) = start := par9_val hpar 5 (by norm_num)
  have p6 : σ (.n 6) = gmu := par9_val hpar 6 (by norm_num)
  have p7 : σ (.n 7) = tabs := par9_val hpar 7 (by norm_num)
  have p8 : σ (.n 8) = stream := par9_val hpar 8 (by norm_num)
  simp only [List.forall_mem_cons] at has
  obtain ⟨a17, a18, a19, a20, a21, -⟩ := has
  have e17 := hat _ a17
  have e18 := hat _ a18
  have e19 := hat _ a19
  have e20 := hat _ a20
  have e21 := hat _ a21
  have e9 := hat _ (hin _ (List.mem_append_left _ (List.mem_cons_self ..)))
  have e10 := hat _ (hin _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  simp only [Atom.Holds, word_gen] at e9 e10 e17 e18 e19 e20 e21
  have e21' : σ (.n (valf% «gkr_layers» «_loop0» "s6#4")) = gen ^ (c + 1) := by rw [e21, e20, p0, pow_succ]
  have e19' : σ (.n (valf% «gkr_layers» «_loop0» "s6#2")) = gen ^ (c + 1) + gen ^ n := by
    rw [e19, e18, e17, p0, p1, pow_succ]
  have eX : σ (.n (valf% «gkr_layers» «_loop0» "x4")) = gen ^ (4 * c) := by rw [e10, e9, p0, glc_pow4]
  rw [flatCalls, gw_callSF hnd, hcs, List.map_append]
  intro cl hcl
  rcases List.mem_append.mp hcl with hcl | hcl
  · refine glcCalls_every (m := c) (layers := layers) (rounds := rounds) (pts := pts) (start := start)
      (gmu := gmu) (tabs := tabs) (stream := stream) (by simp [p0, p2, p3, p4, p5, p6, p7, p8]) (fun p hp => ?_)
      (fun p hp t rets' htn htv htQ => ?_) cl hcl
    · rw [glcChain_xj eX (fun a ha => hat a (hin _ (List.mem_append_right _ ha))) p hp, pow_add]
    · have := hL (4 * c + p) (by omega) t rets' (by rw [show (4 * c + p) % 4 = p by omega]; exact htn)
        (by rw [show (4 * c + p) / 4 = c by omega]; exact htv) htQ
      exact this
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hcl
    subst hcl
    intro ht t' htn htv htQ
    have ht' : σ (.n (valf% «gkr_layers» «_loop0» "s6#2")) ≠ 0 := by simpa [Main.mkCall] using ht
    have hc1 : c + 1 ≠ n := fun h => ht' (by rw [e19', h]; exact e_add_self _)
    simp only [Main.mkCall, List.map_cons, List.map_nil] at htn htv
    rw [e21', p1, p2, p3, p4, p5, p6, p7, p8] at htv
    exact ih (c + 1) t' _ (by omega) (by omega) htn htv htQ

/-- **`gkr_layers__L{o}`'s re-chosen tree satisfies `Φ`** at `n_four = g^n`, `rem_g = g^r`, given `Φ` at every
node of `gkr_layers__L{o}`, its loop and `gkr_last_layers__L{r}_L{o}`, and every layer `j < 4n + r`'s re-chosen
subtree. -/
theorem gls_every {o n r : ℕ} (ho : o < 2) (hr : r < 4) {layers rounds pts start gmu tabs stream : E}
    (hΦ : ∀ σ, Φ (glcLsN o) σ ∧ Φ (glcLsLN o) σ ∧ ∀ r < 4, Φ (glcLastN r o) σ)
    (hL : ∀ j < 4 * n + r, ∀ (t : Memory.Tree) (rets : List E), t.name = glLayerName (j % 4) o →
      t.Valid coreProgram rd [layers, rounds, pts, gen ^ (j / 4), gen ^ j, start, gmu, tabs, stream] rets →
      t.Every Q → (t.reout U ν).Every Φ)
    {t : Memory.Tree} {rets : List E} (hnm : t.name = glcLsN o)
    (hv : t.Valid coreProgram rd [layers, rounds, pts, gen ^ n, gen ^ r, start, gmu, tabs, stream] rets)
    (hQ : t.Every Q) : (t.reout U ν).Every Φ := by
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs ks =>
  simp only [Memory.Tree.name] at hnm
  subst hnm
  obtain ⟨fn, hf, hps, hbody⟩ := glcFnCheck_sound (glc_layers_check o ho).1
  have hv' := hv
  obtain ⟨fn', hf', hpar0, -⟩ := hv'
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  rw [hps] at hpar0
  have p0 : σ (.n 0) = layers := par9_val hpar0 0 (by norm_num)
  have p1 : σ (.n 1) = rounds := par9_val hpar0 1 (by norm_num)
  have p2 : σ (.n 2) = pts := par9_val hpar0 2 (by norm_num)
  have p3 : σ (.n 3) = gen ^ n := par9_val hpar0 3 (by norm_num)
  have p4 : σ (.n 4) = gen ^ r := par9_val hpar0 4 (by norm_num)
  have p5 : σ (.n 5) = start := par9_val hpar0 5 (by norm_num)
  have p6 : σ (.n 6) = gmu := par9_val hpar0 6 (by norm_num)
  have p7 : σ (.n 7) = tabs := par9_val hpar0 7 (by norm_num)
  have p8 : σ (.n 8) = stream := par9_val hpar0 8 (by norm_num)
  have hd : ∀ s ∈ (glcLsBody o).dropLast, DispOk σ s := by
    intro s hs
    simp only [glcLsBody, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try trivial
    exact ⟨r, by simp only [List.length_cons, List.length_nil]; omega, by omega,
      by rw [p4, gen_pow_eq_ofK]⟩
  refine flat_every hf (hbody.trans (gls_split o)) (gls_flat o ho) hv hd hQ (hΦ _).1 fun _ hat => ?_
  have hm : ∀ a, Stmt.atom a ∈ (glcLsBody o).dropLast → a.Holds rd σ := hat
  have e9 := hm (.const (.n (valf% «gkr_layers» "s0#0")) (word 1 0)) (by simp [glcLsBody])
  have e10 := hm (.add (.n (valf% «gkr_layers» "s0#1")) (.n (valf% «gkr_layers» "s0#0"))
    (.n (valf% «gkr_layers» "n_four"))) (by simp [glcLsBody])
  have e11 := hm (.const (.n (valf% «gkr_layers» "s0#2")) (word 1 0)) (by simp [glcLsBody])
  have e12 := hm (.mul (.n (valf% «gkr_layers» "m4~0")) (.n (valf% «gkr_layers» "n_four"))
    (.n (valf% «gkr_layers» "n_four"))) (by simp [glcLsBody])
  have e13 := hm (.mul (.n (valf% «gkr_layers» "m4")) (.n (valf% «gkr_layers» "m4~0"))
    (.n (valf% «gkr_layers» "m4~0"))) (by simp [glcLsBody])
  simp only [Atom.Holds, word_one] at e9 e10 e11 e12 e13
  have hlog : logG (σ (.n (valf% «gkr_layers» "rem_g"))) = r := by
    rw [p4, gen_pow_eq_ofK, logG_spec (by omega)]
  have hlast : [glcLastN 0 o, glcLastN 1 o, glcLastN 2 o, glcLastN 3 o].getD r 0 = glcLastN r o := by
    interval_cases r <;> rfl
  rw [gls_flatCalls]
  intro cl hcl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
  rcases hcl with rfl | rfl
  · intro ht t' htn htv htQ
    simp only [decide_eq_true_eq] at ht
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exfalso; apply ht
        rw [e10, e9, p3, h0, pow_zero]; exact e_add_self 1
      · exact h0
    simp only [List.map_cons, List.map_nil] at htv
    rw [e11, p3, p0, p1, p2, p5, p6, p7, p8, ← pow_zero gen] at htv
    exact glsl_every ho (hΦ · |>.2.1) (fun j hj => hL j (by omega)) n 0 t' _ (by omega) hn0 htn htv htQ
  · intro _ t' htn htv htQ
    have htn' : t'.name = glcLastN r o := by rw [htn]; dsimp only; rw [hlog, hlast]
    simp only [List.map_cons, List.map_nil] at htv
    rw [e13, e12, p0, p1, p2, p3, p5, p6, p7, p8, glc_pow4] at htv
    exact glLast_every ho hr (hΦ · |>.2.2 r hr) (fun p hp t rets' htn htv htQ => by
      have := hL (4 * n + p) (by omega) t rets' (by rw [show (4 * n + p) % 4 = p by omega]; exact htn)
        (by rw [show (4 * n + p) / 4 = n by omega]; exact htv) htQ
      exact this) htn' htv htQ

/-! ## The nodes, decorated on their own -/

/-- A function without token values and `KECCAK`s: its nodes are decorated on their own over any heap. -/
theorem nodeKH_of_noTok {f : FnId} (ht : tokBits f = 0) (hk : f ∉ keccakFns) (H : K → KeccakState) (σ : Val) :
    NodeKH coreProgram guestTk H f σ := by
  have htk : ∀ v, guestTk f v = false := fun v => by simp only [guestTk, tkOf, tb, ht, Nat.zero_testBit]
  exact ⟨fun _ => zeroState, KNode.of_free hk, fun _ _ _ _ _ => ⟨by simp [htk], by simp [htk], by simp [htk],
    by simp [htk]⟩⟩

theorem gls_noTok : ∀ o < 2, (tokBits (glcLsN o) = 0 ∧ glcLsN o ∉ keccakFns) ∧
    (tokBits (glcLsLN o) = 0 ∧ glcLsLN o ∉ keccakFns) ∧
    ∀ r < 4, tokBits (glcLastN r o) = 0 ∧ glcLastN r o ∉ keccakFns := by
  decide +kernel

/-- **`gkr_layers__L{o}`, its loop and `gkr_last_layers__L{r}_L{o}` are decorated on their own** over any heap. -/
theorem gls_nodeKH {o : ℕ} (ho : o < 2) (H : K → KeccakState) (σ : Val) :
    NodeKH coreProgram guestTk H (glcLsN o) σ ∧ NodeKH coreProgram guestTk H (glcLsLN o) σ ∧
      ∀ r < 4, NodeKH coreProgram guestTk H (glcLastN r o) σ :=
  have h := gls_noTok o ho
  ⟨nodeKH_of_noTok h.1.1 h.1.2 H σ, nodeKH_of_noTok h.2.1.1 h.2.1.2 H σ,
    fun r hr => nodeKH_of_noTok (h.2.2 r hr).1 (h.2.2 r hr).2 H σ⟩

end
end LeanVM.Guest.B1.Tables
