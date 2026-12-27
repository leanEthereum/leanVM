/-
  LeanVM.Guest.B1.LeanPcs.PathHonest

  What the converses of `lean_pcs_path`'s shapes share: the body from its statements, a frame of the
  function, a range check, and the walk at its honest values.
-/

module

public import LeanVM.Guest.B1.LeanPcs.Loads
public import LeanVM.Guest.B1.LeanPcs.PathSound
public import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.B1.Opening.WalkTie
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits

/-!
# `lean_pcs_path` at its honest values: what the shapes share

The converse of each shape of `lean_pcs_path` gives a valuation of the body, a function of the honest
data and of the words its callees return, and shows that the body holds at it, its loads entries
of a list (`BlockIn`).

* `leanPcsPathT_complete`: the body from its statements before the return;
* `ppFrame`: a frame of `lean_pcs_path`, its arguments then values by their number;
* `rangeCheck_holds`: a range check at a power of `g` below its bound, on a memory defined below
  the bound (`LowDef`);
* `WinsHeld`: a position's windows, held at a pointer;
* `pwWinV`, `PwHonest`: the walk's honest values, a window at a time, and a valuation that holds
  them; `pwV`, `pwHonest_of`: the same by the offset from the walk's first value;
* `pwLoads`: the walk's loads;
* **`leanPcsWalk_in`**: the walk's statements hold at such a valuation, each window's call given;
  `PwHonest.top_eq`, `PwHonest.topV_eq`: the pointer to the node above the walked windows.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {L : Loads}

/-! ## Atoms -/

/-- An atom that is not a load holds as in a block with calls. -/
theorem stmtIn_atom {a : Atom} (hs : Stmt.loadS (.atom a) = none) (h : a.Holds rd σ) :
    StmtIn C rd σ L (.atom a) := stmtIn_of hs h

/-- An equality check holds where its two values are one. -/
theorem assertEq_holds {a b : V} (h : σ a = σ b) : (Atom.assertEq a b).Holds rd σ :=
  e_add_eq_zero_iff.mpr h

/-- A load whose pointer and word are known is in a list that has its entry. -/
theorem stmtIn_load_of {d p : V} {off : ℕ} {pe ve : E} (hp : σ p = pe) (hd : σ d = ve)
    (h : (pe, off, ve) ∈ L) : StmtIn C rd σ L (.atom (.load d p off)) := by
  rw [stmtIn_load, hp, hd]
  exact h

/-- A product whose factors and value are known holds. -/
theorem stmtIn_mul_of {d a b : V} {ae be : E} (ha : σ a = ae) (hb : σ b = be)
    (hd : σ d = ae * be) : StmtIn C rd σ L (.atom (.mul d a b)) := by
  show σ d = σ a * σ b
  rw [hd, ha, hb]

/-- A dispatch on a selector `g^j` holds where its arm `j` does, on the argument's and the
result's words. -/
theorem stmtIn_dispatch_of {x a r : V} {fs : List FnId} {j : ℕ} {ae re : E} (hj : j < fs.length)
    (hx : σ x = gen ^ j) (ha : σ a = ae) (hr : σ r = re) (hc : C (fs.getD j 0) [ae] [re]) :
    StmtIn C rd σ L (.dispatch x fs [a] [r]) := by
  show ∃ (i : ℕ) (h : i < fs.length), σ x = ofK (addressOfIndex i) ∧ C fs[i] [σ a] [σ r]
  refine ⟨j, hj, by rw [hx, gen_pow_eq_ofK], ?_⟩
  rw [← List.getD_eq_getElem fs 0 hj, ha, hr]
  exact hc

/-- A node's cell, loaded. -/
theorem NodeAt.load {p : E} {d : Digest320} (h : NodeAt rd p d) {j : ℕ} (hj : j < 3) :
    LoadHolds rd p j ((digestOdd d).getD j 0) := by
  have hl : j < (digestOdd d).length := hj
  rw [List.getD_eq_getElem _ _ hl]
  exact h j hl

/-! ## The body and the frame -/

/-- **`lean_pcs_path`'s body holds, returning `0`**, where its statements before the return do. -/
theorem leanPcsPathT_complete {c w : ℕ} (hB : BlockOkC C rd σ (leanPcsPathA c w))
    (hret : σ (.n (ppRet c w)) = word 0 0) :
    Stmt.HoldsList C rd σ (leanPcsPathT c w) False (fun rs ↦ rs = [0]) := by
  unfold leanPcsPathT
  rw [holdsList_append, holdsList_flatC (leanPcsPathA_flat c w)]
  refine ⟨hB, And.intro hret ?_⟩
  show [σ (.n (ppRet c w))] = [0]
  rw [hret, word_zero]

/-- The body is its statements before the return, `leanPcsPathA` and the returned constant, then the
return. -/
theorem leanPcsPathT_eq (c w : ℕ) :
    leanPcsPathT c w = (leanPcsPathA c w ⧺ [.atom (.const (.n (ppRet c w)) (word 0 0))]) ⧺
      [.ret [.n (ppRet c w)]] := by
  unfold leanPcsPathT
  exact (List.append_assoc (leanPcsPathA c w) [Stmt.atom (Atom.const (V.n (ppRet c w)) (word 0 0))]
    [Stmt.ret [V.n (ppRet c w)]]).symm

/-- The statements before the return, their loads entries of the list. -/
theorem leanPcsPathPre_in {c w : ℕ} (hB : BlockIn C rd σ L (leanPcsPathA c w))
    (hret : σ (.n (ppRet c w)) = word 0 0) :
    BlockIn C rd σ L (leanPcsPathA c w ⧺ [.atom (.const (.n (ppRet c w)) (word 0 0))]) :=
  blockIn_append.mpr ⟨hB, blockIn_cons.mpr ⟨stmtIn_atom rfl hret, blockIn_nil⟩⟩

/-- **A frame of `lean_pcs_path`**: its arguments, then the values `f`, by their number, from the
windows pointer on. -/
def ppFrame (args : List E) (f : ℕ → E) : Val := fun x ↦
  if x.path = [] ∧ x.tag = 0 ∧ ppF ≤ x.idx + 1 then f x.idx else Val.ofArgs args x

theorem ppFrame_val {args : List E} {f : ℕ → E} {i : ℕ} (h : ppF ≤ i + 1) :
    ppFrame args f (.n i) = f i := by
  unfold ppFrame
  exact ite_eq_left ⟨rfl, rfl, h⟩

theorem ppFrame_arg {args : List E} {f : ℕ → E} {i : ℕ} (h : i + 1 < ppF) :
    ppFrame args f (.n i) = args.getD i 0 := by
  unfold ppFrame
  split
  · rename_i h'
    exact absurd h'.2.2 (by show ¬ ppF ≤ i + 1; omega)
  · rfl

/-- A frame takes the parameters to its eight arguments. -/
theorem ppFrame_params (a0 a1 a2 a3 a4 a5 a6 a7 : E) (f : ℕ → E) :
    ppParams.map (ppFrame [a0, a1, a2, a3, a4, a5, a6, a7] f) =
      [a0, a1, a2, a3, a4, a5, a6, a7] := by
  have h0 : ppFrame [a0, a1, a2, a3, a4, a5, a6, a7] f ppLeaf = a0 := ppFrame_arg (by decide)
  have h1 : ppFrame [a0, a1, a2, a3, a4, a5, a6, a7] f ppRec = a1 := ppFrame_arg (by decide)
  have h2 : ppFrame [a0, a1, a2, a3, a4, a5, a6, a7] f ppPrev = a2 := ppFrame_arg (by decide)
  have h3 : ppFrame [a0, a1, a2, a3, a4, a5, a6, a7] f ppLinks = a3 := ppFrame_arg (by decide)
  have h4 : ppFrame [a0, a1, a2, a3, a4, a5, a6, a7] f ppXi = a4 := ppFrame_arg (by decide)
  have h5 : ppFrame [a0, a1, a2, a3, a4, a5, a6, a7] f ppTabs = a5 := ppFrame_arg (by decide)
  have h6 : ppFrame [a0, a1, a2, a3, a4, a5, a6, a7] f ppCap = a6 := ppFrame_arg (by decide)
  have h7 : ppFrame [a0, a1, a2, a3, a4, a5, a6, a7] f ppFlags = a7 := ppFrame_arg (by decide)
  show [ppFrame _ _ ppLeaf, ppFrame _ _ ppRec, ppFrame _ _ ppPrev, ppFrame _ _ ppLinks,
    ppFrame _ _ ppXi, ppFrame _ _ ppTabs, ppFrame _ _ ppCap, ppFrame _ _ ppFlags] = _
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ## A range check -/

/-- **A range check holds** at `x = g^e`, `e < n`, against the bound `g^(n - 1)`, on a memory
defined below `2^κ ≥ n`: the complement and the two words the memory holds (`rcLow`). -/
theorem rangeCheck_holds {κ : ℕ} (hlow : LowDef κ rd) {x y t1 t2 k : V} {e n : ℕ}
    (hn : n ≤ 2 ^ κ) (he : e < n) (hx : σ x = gen ^ e) (hk : σ k = gen ^ (n - 1))
    (hy : σ y = (rcLow rd e n).1) (h1 : σ t1 = (rcLow rd e n).2.1)
    (h2 : σ t2 = (rcLow rd e n).2.2) : (Atom.rangeCheck x y t1 t2 k).Holds rd σ := by
  obtain ⟨la, hm, lb⟩ := rc_complete_low hlow hn he
  show LoadHolds rd (σ x) 0 (σ t1) ∧ σ k = σ x * σ y ∧ LoadHolds rd (σ y) 0 (σ t2)
  rw [hx, hk, hy, h1, h2, gen_pow_eq_ofK e, gen_pow_eq_ofK (n - 1)]
  exact ⟨la, hm, lb⟩

/-- `g^n / g = g^(n - 1)`, `n` positive. -/
theorem gen_pow_mul_oqGInv {n : ℕ} (hn : 0 < n) : gen ^ n * oqGInv = gen ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, mul_assoc, gen_mul_oqGInv, mul_one, Nat.add_sub_cancel]

/-! ## The walk's honest values -/

/-- A position's windows lie at `wins`: the `w` windows below a cap of depth `cd`, then the cap
leaf's index, each in the exponent. -/
def WinsHeld (rd : Reader) (wins : E) (q w cd : ℕ) : Prop :=
  ∀ i ≤ w, LoadHolds rd wins i (gen ^ qwVal (qw * w + cd) cd q i)

theorem pwAt_zero (c : ℕ) : pwAt c 0 = c := ite_eq_left rfl

theorem pwAt_pos (c : ℕ) {v : ℕ} (hv : v ≠ 0) : pwAt c v = c + 8 * v - 2 := ite_eq_right hv

theorem pwRun_zero (c : ℕ) : pwRun c 0 = pwAt c 0 + 5 := by
  have := pwAt_zero c
  unfold pwRun
  omega

theorem pwRun_pos (c : ℕ) {v : ℕ} (hv : v ≠ 0) : pwRun c v = pwAt c v + 7 := by
  have := pwAt_pos c hv
  unfold pwRun
  omega

/-- The count of a walk's values, of `w` windows. -/
def pwLen (w : ℕ) : ℕ := if w = 0 then 0 else 8 * w - 2

theorem pwEnd_eq (c w : ℕ) : pwEnd c w = c + pwLen w := by
  unfold pwEnd pwAt pwLen
  split_ifs <;> omega

/-- **Window `v`'s honest value `k` values after its first**, at the position `q`, the windows'
runs the words `run`: the window's order bits `g^(window)`, the range check's bound `g^63`, its
complement and the two words the memory holds, then, from the second window on, `g^LEAN_PCS_TOP` and
the pointer to the node above the window before, and the window's run. The first window computes
no pointer: its run is its sixth value. -/
noncomputable def pwWinV (rd : Reader) (q : ℕ) (run : ℕ → E) (v : ℕ) : ℕ → E
  | 0 => gen ^ pathWindow q v
  | 1 => word (2 ^ 63) 0
  | 2 => (rcLow rd (pathWindow q v) 64).1
  | 3 => (rcLow rd (pathWindow q v) 64).2.1
  | 4 => (rcLow rd (pathWindow q v) 64).2.2
  | 5 => if v = 0 then run 0 else leanPcsTopW
  | 6 => run (v - 1) * gen ^ leanPcsTop
  | _ => run v

/-- **The valuation holds a walk's honest values**, the walk from the value `c`, of `w` windows at
the position `q`, window `v`'s run the word `run v`. -/
def PwHonest (rd : Reader) (σ : Val) (c w q : ℕ) (run : ℕ → E) : Prop :=
  ∀ v < w, ∀ k < 8, (v = 0 → k < 6) → σ (.n (pwAt c v + k)) = pwWinV rd q run v k

/-- **The walk's honest value `o` values after its first.** -/
noncomputable def pwV (rd : Reader) (q : ℕ) (run : ℕ → E) (o : ℕ) : E :=
  if o < 6 then pwWinV rd q run 0 o else pwWinV rd q run ((o + 2) / 8) ((o + 2) % 8)

/-- A valuation that is `pwV` from `c` on holds the walk's honest values. -/
theorem pwHonest_of {c w q : ℕ} {run : ℕ → E}
    (h : ∀ o < pwLen w, σ (.n (c + o)) = pwV rd q run o) : PwHonest rd σ c w q run := by
  intro v hv k hk h0
  have hw : ¬ w = 0 := by omega
  by_cases hv0 : v = 0
  · subst hv0
    have hk6 := h0 rfl
    have h1 := h k (by unfold pwLen; rw [ite_eq_right hw]; omega)
    rw [pwAt_zero, h1, pwV, ite_eq_left hk6]
  · have e : pwAt c v + k = c + (8 * v - 2 + k) := by
      rw [pwAt_pos c hv0]
      omega
    have h1 := h (8 * v - 2 + k) (by unfold pwLen; rw [ite_eq_right hw]; omega)
    have e1 : (8 * v - 2 + k + 2) / 8 = v := by omega
    have e2 : (8 * v - 2 + k + 2) % 8 = k := by omega
    rw [e, h1, pwV, ite_eq_right (by omega), e1, e2]

section Walk

variable {c w q : ℕ} {run : ℕ → E}

/-- A window's order bits: its dispatch's selector. -/
theorem PwHonest.win_eq (h : PwHonest rd σ c w q run) {v : ℕ} (hv : v < w) :
    σ (.n (pwAt c v)) = gen ^ pathWindow q v :=
  h v hv 0 (by omega) (fun _ ↦ by omega)

/-- A window's run: what its call returns. -/
theorem PwHonest.run_eq (h : PwHonest rd σ c w q run) {v : ℕ} (hv : v < w) :
    σ (.n (pwRun c v)) = run v := by
  by_cases h0 : v = 0
  · subst h0
    rw [pwRun_zero]
    exact (h 0 hv 5 (by omega) (fun _ ↦ by omega)).trans (ite_eq_left rfl)
  · rw [pwRun_pos c h0]
    exact h v hv 7 (by omega) (fun h' ↦ absurd h' h0)

/-- The word a window's call starts from: the leaf's pointer, or the pointer to the node above
the window before. -/
theorem PwHonest.up_eq (h : PwHonest rd σ c w q run) (leaf : V) {v : ℕ} (hv : v < w) :
    σ (pwUp leaf c v) = if v = 0 then σ leaf else run (v - 1) * gen ^ leanPcsTop := by
  unfold pwUp
  by_cases h0 : v = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0]
    exact h v hv 6 (by omega) (fun h' ↦ absurd h' h0)

/-- **The pointer to the node above the walked windows.** -/
theorem PwHonest.top_eq (h : PwHonest rd σ c w q run) (leaf : V) :
    pwTop σ leaf c w = if w = 0 then σ leaf else run (w - 1) * gen ^ leanPcsTop := by
  unfold pwTop
  by_cases h0 : w = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0, h.run_eq (by omega)]

/-- The value through which the node above the walked windows is loaded: the leaf's pointer for
no window, else the last window's run. -/
theorem PwHonest.topV_eq (h : PwHonest rd σ c w q run) (leaf : V) :
    σ (pwTopV leaf c w) = if w = 0 then σ leaf else run (w - 1) := by
  unfold pwTopV
  by_cases h0 : w = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  · rw [ite_eq_right h0, ite_eq_right h0, h.run_eq (by omega)]

/-- **The walk's loads**: each window's order bits through the windows pointer, and its run
stored in the record. -/
def pwLoads (wins rec : E) (q w : ℕ) (run : ℕ → E) : Loads :=
  (List.range w).flatMap fun v ↦ [(wins, v, gen ^ pathWindow q v), (rec, v, run v)]

theorem mem_pwLoads_win {wins rec : E} {v : ℕ} (hv : v < w) :
    (wins, v, gen ^ pathWindow q v) ∈ pwLoads wins rec q w run :=
  List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.Mem.head _⟩

theorem mem_pwLoads_run {wins rec : E} {v : ℕ} (hv : v < w) :
    (rec, v, run v) ∈ pwLoads wins rec q w run :=
  List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, List.Mem.tail _ (List.Mem.head _)⟩

/-- The walk's loads, held: the windows through the windows pointer, the runs in the record. -/
theorem loadsHeld_pwLoads {wins rec : E}
    (hwins : ∀ v < w, LoadHolds rd wins v (gen ^ pathWindow q v))
    (hrec : ∀ v < w, LoadHolds rd rec v (run v)) : LoadsHeld rd (pwLoads wins rec q w run) := by
  intro x hx
  obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hx
  have hv := List.mem_range.mp hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact hwins v hv
  · exact hrec v hv

theorem shakeWindowNames_length : shakeWindowNames.length = 64 := rfl

/-- **A window of the walk holds at its honest values**, its call given. -/
theorem pwWin_in {κ : ℕ} (hκ : 6 ≤ κ) (hlow : LowDef κ rd) {leaf wins rec : V}
    (hσ : PwHonest rd σ c w q run) {v : ℕ} (hv : v < w)
    (hwin : (σ wins, v, gen ^ pathWindow q v) ∈ L) (hrec : (σ rec, v, run v) ∈ L)
    (hcall : C (shakeWindowNames.getD (pathWindow q v) 0)
      [if v = 0 then σ leaf else run (v - 1) * gen ^ leanPcsTop] [run v]) :
    BlockIn C rd σ L (pwWinT leaf wins rec c v) := by
  have hk64 := pathWindow_lt q v
  have w0 := hσ.win_eq hv
  have w1 : σ (.n (pwAt c v + 1)) = word (2 ^ 63) 0 := hσ v hv 1 (by omega) (fun _ ↦ by omega)
  have w2 : σ (.n (pwAt c v + 2)) = (rcLow rd (pathWindow q v) 64).1 :=
    hσ v hv 2 (by omega) (fun _ ↦ by omega)
  have w3 : σ (.n (pwAt c v + 3)) = (rcLow rd (pathWindow q v) 64).2.1 :=
    hσ v hv 3 (by omega) (fun _ ↦ by omega)
  have w4 : σ (.n (pwAt c v + 4)) = (rcLow rd (pathWindow q v) 64).2.2 :=
    hσ v hv 4 (by omega) (fun _ ↦ by omega)
  have hr := hσ.run_eq hv
  have h64 : 64 ≤ 2 ^ κ := le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) hκ)
  show BlockIn C rd σ L (([.atom (.load (.n (pwAt c v)) wins v),
      .atom (.const (.n (pwAt c v + 1)) (word (2 ^ 63) 0)),
      .atom (.rangeCheck (.n (pwAt c v)) (.n (pwAt c v + 2)) (.n (pwAt c v + 3))
        (.n (pwAt c v + 4)) (.n (pwAt c v + 1)))] ⧺
    (if v = 0 then []
      else [.atom (.const (.n (pwAt c v + 5)) leanPcsTopW),
        .atom (.mul (.n (pwAt c v + 6)) (.n (pwRun c (v - 1))) (.n (pwAt c v + 5)))])) ⧺
    [.dispatch (.n (pwAt c v)) shakeWindowNames [pwUp leaf c v] [.n (pwRun c v)],
      .atom (.load (.n (pwRun c v)) rec v)])
  refine blockIn_append.mpr ⟨blockIn_append.mpr ⟨?_, ?_⟩, ?_⟩
  · refine blockIn_cons.mpr ⟨stmtIn_load_of rfl w0 hwin, blockIn_cons.mpr ⟨?_, blockIn_cons.mpr
      ⟨?_, blockIn_nil⟩⟩⟩
    · exact stmtIn_atom rfl w1
    · exact stmtIn_atom rfl (rangeCheck_holds hlow h64 hk64 w0
        (by rw [w1]; exact word_two_pow (by decide)) w2 w3 w4)
  · by_cases h0 : v = 0
    · rw [ite_eq_left h0]
      exact blockIn_nil
    · have c5 : σ (.n (pwAt c v + 5)) = leanPcsTopW :=
        (hσ v hv 5 (by omega) (fun h' ↦ absurd h' h0)).trans (ite_eq_right h0)
      have c6 : σ (.n (pwAt c v + 6)) = run (v - 1) * gen ^ leanPcsTop :=
        hσ v hv 6 (by omega) (fun h' ↦ absurd h' h0)
      rw [ite_eq_right h0]
      exact blockIn_cons.mpr ⟨stmtIn_atom rfl c5, blockIn_cons.mpr
        ⟨stmtIn_mul_of (hσ.run_eq (show v - 1 < w by omega)) c5 (c6.trans (by rw [leanPcsTopW_eq])),
          blockIn_nil⟩⟩
  · have hlen : pathWindow q v < shakeWindowNames.length := by
      rw [shakeWindowNames_length]
      exact hk64
    exact blockIn_cons.mpr ⟨stmtIn_dispatch_of hlen w0 (hσ.up_eq leaf hv) hr hcall,
      blockIn_cons.mpr ⟨stmtIn_load_of rfl hr hrec, blockIn_nil⟩⟩

/-- **The walk holds at its honest values**: on a memory defined below `2^κ`, `6 ≤ κ`, at a
valuation holding the walk's honest values, the windows loaded through the windows pointer and the
runs stored in the record entries of the loads' list, and each window's call given: the arm of the
window's order bits, from the leaf's pointer or the node above the window before, returning the
window's run. -/
theorem leanPcsWalk_in {κ : ℕ} (hκ : 6 ≤ κ) (hlow : LowDef κ rd) {leaf wins rec : V}
    (hσ : PwHonest rd σ c w q run)
    (hwins : ∀ v < w, (σ wins, v, gen ^ pathWindow q v) ∈ L)
    (hrec : ∀ v < w, (σ rec, v, run v) ∈ L)
    (hcall : ∀ v < w, C (shakeWindowNames.getD (pathWindow q v) 0)
      [if v = 0 then σ leaf else run (v - 1) * gen ^ leanPcsTop] [run v]) :
    BlockIn C rd σ L (leanPcsWalkT leaf wins rec w c) :=
  blockIn_blocks fun v hv ↦ pwWin_in hκ hlow hσ hv (hwins v hv) (hrec v hv) (hcall v hv)

/-- **The node above the walked windows is loaded through `pwTopV` from `pwTopOff`**: an entry of
the list at that pointer and offset. -/
theorem pwTop_in (hσ : PwHonest rd σ c w q run) {leaf d : V} {j : ℕ} {x : E} (hd : σ d = x)
    (h : ((if w = 0 then σ leaf else run (w - 1)), pwTopOff w + j, x) ∈ L) :
    StmtIn C rd σ L (.atom (.load d (pwTopV leaf c w) (pwTopOff w + j))) := by
  rw [stmtIn_load, hσ.topV_eq leaf, hd]
  exact h

end Walk

end

end LeanVM.Guest.B1.LeanPcs
