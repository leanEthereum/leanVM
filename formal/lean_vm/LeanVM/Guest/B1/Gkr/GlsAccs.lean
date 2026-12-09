/-
  LeanVM.Guest.B1.Gkr.GlsAccs

  A chain of token cells' accesses, and the token accesses of `gkr_layers__L{o}`'s tree: its layers', in order.
-/

module

public import LeanVM.Guest.B1.Gkr.GlCLayers
public import LeanVM.Guest.B1.Common.ChainAccs
public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
import LeanVM.Guest.B1.Gkr.GlsWords
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.gkr_last_layers__L
import LeanVM.Guest.Data.ValNames.gkr_layers__L
import LeanVM.Guest.Data.ValNames.gkr_layers__L_loop0
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import LeanVM.Guest.Value.FieldBits

/-!
# The radix-four layers' dispatch, its token accesses

* `stepAccs x ys`: from cell `x`, each next cell of `ys` read at the previous one and stored; `cellChain x ys`: `x`
  stored, the moves, the last cell read. On distinct cells it agrees and reads each cell once (`cellChain_ok`).
  A run of moves each starting where the last ended is one (`stepAccs_flatten`).
* `noTok_flat_accs`: a flat node of a function without token values accesses its callees' accesses, in order.
* `gls_accs`: `gkr_layers__L{o}`'s tree at `n_four = g^n`, `rem_g = g^r` accesses its layers' accesses, layer `0`
  to `4n + r - 1`.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters

@[expose] public section

/-! ## A chain of cells -/

/-- **Moves from `x` along `ys`**: each cell of `ys` read at the previous cell and stored. -/
def stepAccs : K → List K → List TokAcc
  | _, [] => []
  | x, y :: ys => (false, x) :: (true, y) :: stepAccs y ys

/-- **A chain through `x :: ys`**: `x` stored, the moves, the last cell read. -/
def cellChain (x : K) (ys : List K) : List TokAcc :=
  (true, x) :: (stepAccs x ys ++ [(false, (x :: ys).getLast (by simp))])

theorem stepAccs_append : ∀ (x : K) (l1 l2 : List K),
    stepAccs x (l1 ++ l2) = stepAccs x l1 ++ stepAccs ((x :: l1).getLast (by simp)) l2
  | _, [], _ => rfl
  | x, y :: l1, l2 => by
    rw [List.cons_append, stepAccs, stepAccs, stepAccs_append y l1 l2, List.getLast_cons_cons, List.cons_append,
      List.cons_append]

theorem stepAccs_ok : ∀ (ys : List K) (x : K) (L0 : List TokAcc), (true, x) ∈ L0 →
    (∀ y ∈ ys, (true, y) ∉ L0) → (x :: ys).Nodup →
      AccsOk L0 (stepAccs x ys ++ [(false, (x :: ys).getLast (by simp))])
  | [], x, L0, hx, _, _ => by simpa [stepAccs, AccsOk] using hx
  | y :: ys, x, L0, hx, hy, hn => by
    rw [List.nodup_cons] at hn
    have hxy : x ≠ y := fun h => hn.1 (h ▸ List.mem_cons_self)
    simp only [stepAccs, List.cons_append, AccsOk, Bool.false_eq_true, ↓reduceIte, ↓reduceIte, hx, true_and]
    refine ⟨fun h => ?_, ?_⟩
    · rcases List.mem_append.mp h with h | h
      · exact hy y List.mem_cons_self h
      · simp at h
    · rw [List.getLast_cons (by simp)]
      refine stepAccs_ok ys y _ (by simp) (fun z hz h => ?_) hn.2
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
        Prod.mk.injEq, Bool.true_eq_false, false_and, true_and, List.not_mem_nil, or_false, false_or] at h
      rcases h with h | rfl
      · exact hy z (List.mem_cons_of_mem _ hz) h
      · exact (List.nodup_cons.mp hn.2).1 hz

theorem readAddrs_stepAccs : ∀ (ys : List K) (x : K),
    readAddrs (stepAccs x ys ++ [(false, (x :: ys).getLast (by simp))]) = x :: ys
  | [], x => by simp [stepAccs, readAddrs]
  | y :: ys, x => by
    rw [stepAccs, List.cons_append, List.cons_append, readAddrs_false, readAddrs_true, List.getLast_cons (by simp),
      readAddrs_stepAccs ys y]

/-- **A chain through distinct cells agrees and reads each cell once.** -/
theorem cellChain_ok {x : K} {ys : List K} (h : (x :: ys).Nodup) :
    AccsOk [] (cellChain x ys) ∧ (readAddrs (cellChain x ys)).Nodup := by
  refine ⟨?_, ?_⟩
  · simp only [cellChain, AccsOk, ↓reduceIte, List.not_mem_nil, not_false_eq_true, true_and, List.nil_append]
    refine stepAccs_ok ys x _ (by simp) (fun y hy hm => ?_) h
    simp only [List.mem_singleton, Prod.mk.injEq, true_and] at hm
    exact (List.nodup_cons.mp h).1 (hm ▸ hy)
  · rw [cellChain, readAddrs_true, readAddrs_stepAccs]
    exact h

theorem mem_stepAccs : ∀ {ys : List K} {x : K} {a : TokAcc}, a ∈ stepAccs x ys → a.2 ∈ x :: ys
  | [], _, _, h => by simp [stepAccs] at h
  | y :: ys, x, a, h => by
    simp only [stepAccs, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_stepAccs h)

/-- **A chain's accesses are at its cells.** -/
theorem mem_cellChain {x : K} {ys : List K} {a : TokAcc} (h : a ∈ cellChain x ys) : a.2 ∈ x :: ys := by
  simp only [cellChain, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
  rcases h with rfl | h | rfl
  · exact List.mem_cons_self
  · exact mem_stepAccs h
  · exact List.getLast_mem _

/-- **Moves in sequence**: run `j` from `s j` along `c j`, which ends at `s (j + 1)`, are one run from `s 0`. -/
theorem stepAccs_flatten {s : ℕ → K} {c : ℕ → List K} :
    ∀ L : ℕ, (∀ j < L, ∃ h : c j ≠ [], (c j).getLast h = s (j + 1)) →
      ((List.range L).map fun j => stepAccs (s j) (c j)).flatten = stepAccs (s 0) ((List.range L).map c).flatten ∧
        (s 0 :: ((List.range L).map c).flatten).getLast (by simp) = s L
  | 0, _ => ⟨rfl, rfl⟩
  | L + 1, h => by
    obtain ⟨ih1, ih2⟩ := stepAccs_flatten L fun j hj => h j (by omega)
    obtain ⟨hne, hl⟩ := h L (by omega)
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    refine ⟨by rw [ih1, stepAccs_append, ih2], ?_⟩
    rw [← hl]
    exact List.getLast_append_of_ne_nil (l := s 0 :: ((List.range L).map c).flatten) (by simp) hne

/-- `rndAccs` as moves. -/
theorem rndAccs_eq_step {a : ℕ → K} :
    ∀ (m j : ℕ), rndAccs a j m = stepAccs (a j) ((List.range' (j + 1) m).map a)
  | 0, _ => rfl
  | m + 1, j => by rw [rndAccs_succ, List.range'_succ, List.map_cons, stepAccs, rndAccs_eq_step m (j + 1)]

/-- **Records `0` to `m`, then a cell `z`**: moves from `x`. -/
theorem stepAccs_recs (a : ℕ → K) (m : ℕ) (x z : K) :
    stepAccs x ((List.range (m + 1)).map a ++ [z]) =
      (false, x) :: (true, a 0) :: (rndAccs a 0 m ++ [(false, a m), (true, z)]) := by
  have hl : (a 0 :: (List.range' (0 + 1) m).map a).getLast (by simp) = a m := by
    rcases m with _ | m
    · rfl
    · simp [List.getLast_map, List.getLast_range']
  rw [List.range_eq_range', List.range'_succ, List.map_cons, List.cons_append, stepAccs, stepAccs_append,
    rndAccs_eq_step, hl]
  rfl

end

end LeanVM.Guest.Memory

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {rd : Reader}

/-- A function whose token bits are none has no token value. -/
theorem tk_none {f : FnId} (h : tokBits f = 0) (v : V) : guestTk f v = false := by
  simp [guestTk, tkOf, tb, h]

/-! ## A flat node without token values -/

/-- **The callees' accesses**: each entered one's as given, a phantom's none. -/
theorem kids_accs {σ : Val} : ∀ (cs : List Call) (ks : List Memory.Tree) (Ls : List (List TokAcc)),
    Memory.Tree.KidsValid coreProgram rd σ cs ks →
    List.Forall₂ (fun c L => (c.taken = true → ∀ k : Memory.Tree, k.name = c.f →
      k.Valid coreProgram rd (c.args.map σ) (c.rets.map σ) → k.accs coreProgram guestTk = L) ∧
        (c.taken = false → L = [])) cs Ls →
    (ks.map (Memory.Tree.accs coreProgram guestTk)).flatten = Ls.flatten
  | [], [], [], _, _ => rfl
  | c :: cs, k :: ks, L :: Ls, ⟨hn, hc, hks⟩, .cons hL h2 => by
    rw [List.map_cons, List.flatten_cons, List.flatten_cons, kids_accs cs ks Ls hks h2]
    congr 1
    cases ht : c.taken
    · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hc
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hc
      rw [accs_phantom, hL.2 ht]
    · simp only [ht, ↓reduceIte] at hc
      exact hL.1 ht k hn hc
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim

/-- **A flat node of a function without token values** accesses its callees' accesses, in order. -/
theorem noTok_flat_accs {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {pre : List Stmt}
    {vr : List V} (hbody : fn.body = pre ⧺ [.ret vr]) (hfl : pre.all Stmt.flat = true)
    (htk : ∀ v, guestTk f v = false) {σ : Val} {bufs : List ℕ} {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) (hd : ∀ s ∈ pre, DispOk σ s)
    (Ls : List (List TokAcc))
    (hk : fn.params.map σ = args → (∀ a, Stmt.atom a ∈ pre → a.Holds rd σ) →
      List.Forall₂ (fun c L => (c.taken = true → ∀ k : Memory.Tree, k.name = c.f →
        k.Valid coreProgram rd (c.args.map σ) (c.rets.map σ) → k.accs coreProgram guestTk = L) ∧
          (c.taken = false → L = [])) (flatCalls pre σ) Ls) :
    (Memory.Tree.node f σ bufs ks).accs coreProgram guestTk = Ls.flatten := by
  rw [accs_noLoad hv fun e _ => by
    cases e with
    | atom a =>
      cases a with
      | load d p off => exact htk d
      | _ => trivial
    | _ => trivial]
  obtain ⟨fn', hf', hpar, es, vs, hw, -, hes, hkv⟩ := hv
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  rw [hbody, walk_flat σ vr pre hfl hd, Out.ret.injEq] at hw
  obtain ⟨rfl, -⟩ := hw
  rw [(flat_parts σ pre hfl).2.2.2.1] at hkv
  exact kids_accs _ ks Ls hkv (hk hpar fun a ha => hes (.atom a) (List.mem_flatMap.mpr
    ⟨.atom a, ha, by rw [show flEvs σ (.atom a) = [.atom a] from rfl]; exact List.mem_singleton_self _⟩))

/-! ## The chain of layer calls -/

private theorem f2_append {α β : Type} {R : α → β → Prop} : ∀ {l1 l2 : List α} {m1 m2 : List β},
    List.Forall₂ R l1 m1 → List.Forall₂ R l2 m2 → List.Forall₂ R (l1 ++ l2) (m1 ++ m2)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 t, h => .cons h1 (f2_append t h)

private theorem gaChain_mem {o : ℕ} {hd : List V} {x0 c0 r p : ℕ} (hp : p < r) {s : Stmt}
    (hs : s ∈ glcStep o hd x0 c0 p) : s ∈ glcChain o hd x0 c0 r :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩, hs⟩

private theorem gaChain_xj {o : ℕ} {hd : List V} {x0 c0 r : ℕ} {σ : Val} {X : E} (hX : σ (.n x0) = X)
    (hat : ∀ a, Stmt.atom a ∈ glcChain o hd x0 c0 r → a.Holds rd σ) :
    ∀ p < r, σ (.n (glcXj x0 c0 p)) = X * gen ^ p
  | 0, _ => by simp [glcXj, hX]
  | p + 1, hp => by
    have ih := gaChain_xj hX hat p (by omega)
    have h1 := hat _ (gaChain_mem hp (s := .atom (.const (.n (c0 + 2 * (p + 1) - 2)) (word 2 0)))
      (by simp [glcStep]))
    have h2 := hat _ (gaChain_mem hp (s := .atom (.mul (.n (c0 + 2 * (p + 1) - 1))
      (.n (glcXj x0 c0 (p + 1 - 1))) (.n (c0 + 2 * (p + 1) - 2)))) (by simp [glcStep]))
    simp only [Atom.Holds] at h1 h2
    rw [show glcXj x0 c0 (p + 1) = c0 + 2 * (p + 1) - 1 by simp [glcXj], h2, h1, word_gen, Nat.add_sub_cancel,
      ih, pow_succ, mul_assoc]

/-- The layer calls `p < r` of a chain at `x_m = g^m`: layer `4m + p`'s accesses each. -/
private theorem gaCalls {o m r : ℕ} {h0 h1 h2 h3 : V} {x0 c0 : ℕ} {σ : Val}
    {layers rounds pts start gmu tabs stream : E} {F : ℕ → List TokAcc}
    (hhd : [σ h0, σ h1, σ h2, σ h3, σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 8)] =
      [layers, rounds, pts, gen ^ m, start, gmu, tabs, stream])
    (hxj : ∀ p < r, σ (.n (glcXj x0 c0 p)) = gen ^ (4 * m + p))
    (hL : ∀ p < r, ∀ (t : Memory.Tree) (rets : List E), t.name = glLayerName p o →
      t.Valid coreProgram rd [layers, rounds, pts, gen ^ m, gen ^ (4 * m + p), start, gmu, tabs, stream] rets →
      t.accs coreProgram guestTk = F (4 * m + p)) :
    List.Forall₂ (fun c L => (c.taken = true → ∀ k : Memory.Tree, k.name = c.f →
        k.Valid coreProgram rd (c.args.map σ) (c.rets.map σ) → k.accs coreProgram guestTk = L) ∧
          (c.taken = false → L = []))
      ((glcCalls o [h0, h1, h2, h3] x0 c0 r).map (Main.mkCall σ)) ((List.range' (4 * m) r).map F) := by
  rw [List.range'_eq_map_range]
  simp only [glcCalls, List.map_map]
  refine gw_f2_map _ fun p hp => ⟨fun _ k hn hv => ?_, fun h => by simp [Main.mkCall] at h⟩
  rw [List.mem_range] at hp
  simp only [Function.comp, Main.mkCall, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hn hv
  simp only [List.cons.injEq, and_true] at hhd
  obtain ⟨e0, e1, e2, e3, e5, e6, e7, e8⟩ := hhd
  rw [e0, e1, e2, e3, hxj p hp, e5, e6, e7, e8] at hv
  exact hL p hp k _ hn hv

theorem glcFns_noTok : ∀ o < 2, tokBits (glcLsN o) = 0 ∧ tokBits (glcLsLN o) = 0 ∧
    ∀ r < 4, tokBits (glcLastN r o) = 0 := by
  decide +kernel

/-! ## The three functions -/

/-- **`gkr_last_layers__L{r}_L{o}`'s accesses** at `x_m = g^n`: layers `4n + p`, `p < r`. -/
theorem glLast_accs {o r n : ℕ} (ho : o < 2) (hr : r < 4) {layers rounds pts start gmu tabs stream : E}
    {F : ℕ → List TokAcc}
    (hL : ∀ p < r, ∀ (t : Memory.Tree) (rets : List E), t.name = glLayerName p o →
      t.Valid coreProgram rd [layers, rounds, pts, gen ^ n, gen ^ (4 * n + p), start, gmu, tabs, stream] rets →
      t.accs coreProgram guestTk = F (4 * n + p))
    {t : Memory.Tree} {rets : List E} (hnm : t.name = glcLastN r o)
    (hv : t.Valid coreProgram rd [layers, rounds, pts, gen ^ n, gen ^ (4 * n), start, gmu, tabs, stream] rets) :
    t.accs coreProgram guestTk = ((List.range' (4 * n) r).map F).flatten := by
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs ks =>
  simp only [Memory.Tree.name] at hnm
  subst hnm
  obtain ⟨fn, hf, hps, hbody⟩ := glcFnCheck_sound ((glc_layers_check o ho).2.2 r hr)
  have hc := (gl_last_chk o ho).1 r hr
  simp only [glLastChk, Bool.and_eq_true] at hc
  obtain ⟨hsplit, hfl, -, hcs, -⟩ := gwChk_sound hc.1
  refine noTok_flat_accs hf (hbody.trans hsplit) hfl (tk_none ((glcFns_noTok o ho).2.2 r hr)) hv
    (gw_dispOk hc.2) _ fun hpar hat => ?_
  rw [hps] at hpar
  have hpar' : [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 8)] =
      _ := hpar
  simp only [List.cons.injEq, and_true] at hpar'
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := hpar'
  have hin : ∀ s ∈ glcChain o [.n (valf% «gkr_last_layers» "layers"), .n (valf% «gkr_last_layers» "rounds"),
      .n (valf% «gkr_last_layers» "gkr_pts"), .n (valf% «gkr_last_layers» "n_four")] 4 9 r,
      s ∈ (glcLastBody r o).dropLast := fun s hs => by
    rw [glcLastBody, List.dropLast_append_of_ne_nil (by simp)]
    exact List.mem_append_left _ hs
  rw [flatCalls, gw_callSF hc.2, hcs]
  refine gaCalls (m := n) (layers := layers) (rounds := rounds) (pts := pts) (start := start) (gmu := gmu)
    (tabs := tabs) (stream := stream) (by simp [p0, p1, p2, p3, p5, p6, p7, p8]) (fun p hp => ?_) hL
  rw [gaChain_xj p4 (fun a ha => hat a (hin _ ha)) p hp, pow_add]

/-- **`gkr_layers__L{o}`'s loop's accesses** from `g^c` below `g^n`, `k` iterations left: layers `4c` to
`4n - 1`. -/
theorem glsl_accs {o n : ℕ} (ho : o < 2) (hn : n < 2 ^ 30) {layers rounds pts start gmu tabs stream : E}
    {F : ℕ → List TokAcc}
    (hL : ∀ j < 4 * n, ∀ (t : Memory.Tree) (rets : List E), t.name = glLayerName (j % 4) o →
      t.Valid coreProgram rd [layers, rounds, pts, gen ^ (j / 4), gen ^ j, start, gmu, tabs, stream] rets →
      t.accs coreProgram guestTk = F j) :
    ∀ k c (t : Memory.Tree) (rets : List E), c + k = n → 0 < k → t.name = glcLsLN o →
      t.Valid coreProgram rd [gen ^ c, gen ^ n, layers, rounds, pts, start, gmu, tabs, stream] rets →
      t.accs coreProgram guestTk = ((List.range' (4 * c) (4 * k)).map F).flatten := by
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
  intro c t rets hck _ hnm hv
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs ks =>
  simp only [Memory.Tree.name] at hnm
  subst hnm
  have hsp : List.range' (4 * c) (4 * (k + 1)) = List.range' (4 * c) 4 ++ List.range' (4 * (c + 1)) (4 * k) := by
    rw [show 4 * (c + 1) = 4 * c + 4 by ring]
    rw [List.range'_append_1]
    congr 1
    ring
  rw [hsp, List.map_append, List.flatten_append,
    show ((List.range' (4 * (c + 1)) (4 * k)).map F).flatten =
      [if k = 0 then [] else ((List.range' (4 * (c + 1)) (4 * k)).map F).flatten].flatten by
        by_cases hk : k = 0 <;> simp [hk]]
  rw [← List.flatten_append]
  refine noTok_flat_accs hf (hbody.trans hsplit) hfl (tk_none ((glcFns_noTok o ho).2.1)) hv (gw_dispOk hnd)
    _ fun hpar hat => ?_
  rw [hps] at hpar
  have hpar' : [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 8)] =
      _ := hpar
  simp only [List.cons.injEq, and_true] at hpar'
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := hpar'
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
  refine f2_append ?_ (.cons ⟨fun ht t' htn htv => ?_, fun ht => ?_⟩ .nil)
  · refine gaCalls (m := c) (layers := layers) (rounds := rounds) (pts := pts) (start := start) (gmu := gmu)
      (tabs := tabs) (stream := stream) (by simp [p0, p2, p3, p4, p5, p6, p7, p8]) (fun p hp => ?_)
      (fun p hp t rets' htn htv => ?_)
    · rw [gaChain_xj eX (fun a ha => hat a (hin _ (List.mem_append_right _ ha))) p hp, pow_add]
    · have := hL (4 * c + p) (by omega) t rets' (by rw [show (4 * c + p) % 4 = p by omega]; exact htn)
        (by rw [show (4 * c + p) / 4 = c by omega]; exact htv)
      exact this
  · have ht' : σ (.n (valf% «gkr_layers» «_loop0» "s6#2")) ≠ 0 := by simpa [Main.mkCall] using ht
    have hc1 : c + 1 ≠ n := fun h => ht' (by rw [e19', h]; exact e_add_self _)
    simp only [Main.mkCall, List.map_cons, List.map_nil] at htn htv
    rw [e21', p1, p2, p3, p4, p5, p6, p7, p8] at htv
    have hk0 : k ≠ 0 := by omega
    simp only [hk0, ↓reduceIte]
    exact ih (c + 1) t' _ (by omega) (by omega) htn htv
  · have ht' : σ (.n (valf% «gkr_layers» «_loop0» "s6#2")) = 0 := by simpa [Main.mkCall] using ht
    rw [e19'] at ht'
    have := gen_pow_inj (by omega) (by omega) (e_add_eq_zero_iff.mp ht')
    have hk0 : k = 0 := by omega
    simp only [hk0, ↓reduceIte]

/-- **`gkr_layers__L{o}`'s accesses** at `n_four = g^n`, `rem_g = g^r`: its layers' accesses, layer `0` to
`4n + r - 1`. -/
theorem gls_accs {o n r : ℕ} (ho : o < 2) (hr : r < 4) (hn : n < 2 ^ 30) {layers rounds pts start gmu tabs stream : E}
    {F : ℕ → List TokAcc}
    (hL : ∀ j < 4 * n + r, ∀ (t : Memory.Tree) (rets : List E), t.name = glLayerName (j % 4) o →
      t.Valid coreProgram rd [layers, rounds, pts, gen ^ (j / 4), gen ^ j, start, gmu, tabs, stream] rets →
      t.accs coreProgram guestTk = F j)
    {t : Memory.Tree} {rets : List E} (hnm : t.name = glcLsN o)
    (hv : t.Valid coreProgram rd [layers, rounds, pts, gen ^ n, gen ^ r, start, gmu, tabs, stream] rets) :
    t.accs coreProgram guestTk = ((List.range (4 * n + r)).map F).flatten := by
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
  have hpar' : [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 8)] =
      _ := hpar0
  simp only [List.cons.injEq, and_true] at hpar'
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := hpar'
  have hd : ∀ s ∈ (glcLsBody o).dropLast, DispOk σ s := by
    intro s hs
    simp only [glcLsBody, List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try trivial
    exact ⟨r, by simp only [List.length_cons, List.length_nil]; omega, by omega,
      by rw [p4, gen_pow_eq_ofK]⟩
  have hsp : List.range (4 * n + r) = List.range' 0 (4 * n) ++ List.range' (4 * n) r := by
    rw [List.range_eq_range', ← List.range'_append_1, Nat.zero_add]
  rw [hsp, List.map_append, List.flatten_append,
    show ((List.range' 0 (4 * n)).map F).flatten =
        [if n = 0 then [] else ((List.range' 0 (4 * n)).map F).flatten].flatten
      by by_cases hn0 : n = 0 <;> simp [hn0],
    show ((List.range' (4 * n) r).map F).flatten = [((List.range' (4 * n) r).map F).flatten].flatten by simp,
    ← List.flatten_append]
  refine noTok_flat_accs hf (hbody.trans (gls_split o)) (gls_flat o ho) (tk_none (glcFns_noTok o ho).1) hv hd
    _ fun _ hat => ?_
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
  refine .cons ⟨fun ht t' htn htv => ?_, fun ht => ?_⟩
    (.cons ⟨fun _ t' htn htv => ?_, fun h => by simp at h⟩ .nil)
  · simp only [decide_eq_true_eq] at ht
    have hn0 : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · exfalso; apply ht
        rw [e10, e9, p3, h0, pow_zero]; exact e_add_self 1
      · exact h0
    simp only [List.map_cons, List.map_nil] at htv
    rw [e11, p3, p0, p1, p2, p5, p6, p7, p8, ← pow_zero gen] at htv
    have hn0' : n ≠ 0 := by omega
    simp only [hn0', ↓reduceIte]
    have := glsl_accs ho hn (fun j hj => hL j (by omega)) n 0 t' _ (by omega) hn0 htn htv
    rwa [Nat.mul_zero] at this
  · have ht' : σ (.n (valf% «gkr_layers» "s0#1")) = 0 := by simpa using ht
    rw [e10, e9, p3] at ht'
    have := gen_pow_inj (a := 0) (b := n) (by omega) (by omega) (by rw [pow_zero]; exact e_add_eq_zero_iff.mp ht')
    have hn0' : n = 0 := by omega
    simp only [hn0', ↓reduceIte]
  · have htn' : t'.name = glcLastN r o := by rw [htn]; dsimp only; rw [hlog, hlast]
    simp only [List.map_cons, List.map_nil] at htv
    rw [e13, e12, p0, p1, p2, p3, p5, p6, p7, p8, glc_pow4] at htv
    rw [glLast_accs ho hr (fun p hp t rets' htn htv => by
      have := hL (4 * n + p) (by omega) t rets' (by rw [show (4 * n + p) % 4 = p by omega]; exact htn)
        (by rw [show (4 * n + p) / 4 = n by omega]; exact htv)
      exact this) htn' htv]

end
end LeanVM.Guest.B1.Tables
