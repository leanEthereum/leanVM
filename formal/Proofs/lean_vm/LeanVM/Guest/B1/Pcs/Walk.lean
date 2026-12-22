/-
  LeanVM.Guest.B1.Pcs.Walk

  `pcs_walk`: a path's windows from its leaf's node, from the walk's template.
-/

module

public import LeanVM.Guest.B1.Pcs.WalkT
public import LeanVM.Guest.B1.Pcs.Shake
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.B1.Bits.QueryWindows
import LeanVM.Guest.Value.Bits

/-!
# A path's windows (`pcs_walk`)

* `climbNode_window`: a path's nodes above its first levels are a climb from the node there, at the
  position's bits from there on, read through a window of them;
* `walkedIf_of`: the walk's statements, each window's call leaving a run of given siblings, walk the
  path's windows along those siblings (`WalkedIf`), the node above them read through `pwTop`;
* `pwSibs`: the walk's siblings read off the frames of its windows' calls, the arm of a window the
  one its order bits pick (`winArm`);
* **`pcsWalk_walked`**: under a call relation unfolding at a frame map, the walk's statements walk
  the path's windows along `pwSibs`; **`pcsWalk_sound`**: so they have the walk's meaning
  (`MeaningPcsWalkIf`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest
open LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

/-! ## A path's nodes, window by window -/

/-- A bit of a number read through its low `m` bits. -/
theorem bit_mod_two_pow (x : ℕ) {r m : ℕ} (hr : r < m) : x % 2 ^ m / 2 ^ r % 2 = x / 2 ^ r % 2 := by
  have e : 2 ^ m = 2 ^ r * 2 ^ (m - r) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega : m - r ≠ 0))]

/-- **A path's nodes above its first levels**: after the siblings `s1`, the next `r` levels along
`s2` are a climb from the node above `s1`, at the bits of the position from there on, read through
`m ≥ r` of them. -/
theorem climbNode_window (d : Digest320) (q : ℕ) (s1 s2 : List Digest320) {m : ℕ} :
    ∀ r, r ≤ s2.length → r ≤ m →
      climbNode d q (s1 ++ s2) (s1.length + r) =
        climbNode (climbNode d q s1 s1.length) (q / 2 ^ s1.length % 2 ^ m) s2 r
  | 0, _, _ => by
    rw [climbNode_zero, Nat.add_zero]
    exact climbNode_congr d q (by rw [List.take_left' rfl, List.take_length])
  | r + 1, hr, hm => by
    have hlt : s1.length + r < (s1 ++ s2).length := by rw [List.length_append]; omega
    rw [← Nat.add_assoc, climbNode_succ d q hlt, climbNode_succ _ _ (show r < s2.length from hr),
      climbNode_window d q s1 s2 (m := m) r (by omega) (by omega),
      List.getElem_append_right (Nat.le_add_right _ _), bit_mod_two_pow _ (show r < m from hm),
      Nat.div_div_eq_div_mul, ← pow_add]
    simp only [Nat.add_sub_cancel_left]

/-! ## The walk -/

variable {C : CallRel} {rd : Reader} {σ : Val}

theorem pcsTopW_eq : pcsTopW = gen ^ pcsTop := gw_eq (by decide)

theorem mem_pcsWalkT {leaf wins rec : V} {w c v : ℕ} (hv : v < w) {s : Stmt}
    (h : s ∈ pwWinT leaf wins rec c v) : s ∈ pcsWalkT leaf wins rec w c :=
  List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩, h⟩

/-- The pointer a window starts from is the pointer to the node above the windows before it. -/
theorem pwUp_eq {leaf wins rec : V} {c v : ℕ}
    (h : BlockOkC C rd σ (pwWinT leaf wins rec c v)) : σ (pwUp leaf c v) = pwTop σ leaf c v := by
  unfold pwUp pwTop
  by_cases hv : v = 0
  · rw [ite_eq_left hv, ite_eq_left hv]
  · rw [ite_eq_right hv, ite_eq_right hv]
    have c5 : σ (.n (pwAt c v + 5)) = pcsTopW := h.atom (a := .const _ _) (by simp [pwWinT, hv])
    have m6 : σ (.n (pwAt c v + 6)) = σ (.n (pwRun c (v - 1))) * σ (.n (pwAt c v + 5)) :=
      h.atom (a := .mul _ _ _) (by simp [pwWinT, hv])
    rw [m6, c5, pcsTopW_eq]

theorem pathWindow_lt (q i : ℕ) : pathWindow q i < 64 :=
  Nat.mod_lt _ (by decide)

/-- **The walk along given siblings**: where the call of window `v`, on the arm `k` its order bits
pick, leaves a run of the siblings `S v` from any node read through its pointer, a walk of `w`
windows from the node read through `leaf`, at a position whose windows lie at `wins`, walks them
along the windows' siblings. -/
theorem walkedIf_of {leaf wins rec : V} {c : ℕ} (S : ℕ → List Digest320) :
    ∀ {w : ℕ}, BlockOkC C rd σ (pcsWalkT leaf wins rec w c) →
      (∀ v < w, ∀ k < 64, σ (.n (pwAt c v)) = gen ^ k →
        C (shakeWindowNames.getD k 0) [σ (pwUp leaf c v)] [σ (.n (pwRun c v))] →
        ∀ d' : Digest320, NodeIf rd (σ (pwUp leaf c v)) d' →
          (S v).length = qw ∧ RunIf rd (σ (.n (pwRun c v))) d' k (S v)) →
      ∀ (d : Digest320) (q : ℕ), NodeIf rd (σ leaf) d →
        (∀ i < w, LoadHolds rd (σ wins) i (gen ^ pathWindow q i)) →
        WalkedIf rd w d q (σ rec) (pwTop σ leaf c w) ((List.range w).flatMap S)
  | 0, _, _ => fun _ _ hd _ ↦ ⟨rfl, hd, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | w + 1, h, hS => fun d q hd hwins ↦ by
    have hW : BlockOkC C rd σ (pwWinT leaf wins rec c w) :=
      h.mono fun s hs ↦ mem_pcsWalkT (Nat.lt_succ_self w) hs
    obtain ⟨hlen, htop, hruns⟩ := walkedIf_of S (w := w)
      (h.mono fun s hs ↦ by
        obtain ⟨_, hl, hs⟩ := List.mem_flatten.mp hs
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
        exact mem_pcsWalkT (Nat.lt_succ_of_lt (List.mem_range.mp hv)) hs)
      (fun v hv ↦ hS v (Nat.lt_succ_of_lt hv)) d q hd fun i hi ↦ hwins i (Nat.lt_succ_of_lt hi)
    have hfm : (List.range (w + 1)).flatMap S = (List.range w).flatMap S ++ S w := by
      simp [List.range_succ]
    rw [hfm]
    generalize (List.range w).flatMap S = sibs at hlen htop hruns
    -- the window's order bits pick its arm
    have hl : LoadHolds rd (σ wins) w (σ (.n (pwAt c w))) :=
      hW.atom (a := .load _ _ _) (by simp [pwWinT])
    have hx := loadHolds_unique hl (hwins w (Nat.lt_succ_self w))
    obtain ⟨j, hj, hxj, hcall⟩ := hW.dispatch (x := .n (pwAt c w)) (fs := shakeWindowNames)
      (args := [pwUp leaf c w]) (rets := [.n (pwRun c w)]) (by simp [pwWinT])
    have hj64 : j < 64 := hj
    obtain rfl : j = pathWindow q w :=
      match_arm_of_gen_pow (by omega) (by have := pathWindow_lt q w; omega) hxj hx
    -- its run, from the node above the windows before
    rw [← List.getD_eq_getElem _ 0 hj] at hcall
    obtain ⟨hsw, hR⟩ := hS w (Nat.lt_succ_self w) _ hj64 hx hcall _ (by rw [pwUp_eq hW]; exact htop)
    generalize S w = sw at hsw hR
    have hst : LoadHolds rd (σ rec) w (σ (.n (pwRun c w))) :=
      hW.atom (a := .load _ _ _) (by simp [pwWinT])
    have hqw : qw = 6 := rfl
    have hcl : ∀ r ≤ qw, climbNode d q (sibs ++ sw) (qw * w + r) =
        climbNode (climbNode d q sibs (qw * w)) (pathWindow q w) sw r := fun r hr ↦ by
      have := climbNode_window d q sibs sw (m := qw) r (by omega) hr
      rwa [hlen] at this
    have hpre : ∀ r ≤ qw * w, climbNode d q (sibs ++ sw) r = climbNode d q sibs r := fun r hr ↦
      climbNode_congr d q (List.take_append_of_le_length (by omega))
    refine ⟨by rw [List.length_append, hlen, hsw]; ring, ?_, fun i hi ↦ ?_⟩
    · have hn := hR.1 qw (by omega)
      rw [← hcl qw le_rfl] at hn
      have e : pwTop σ leaf c (w + 1) = σ (.n (pwRun c w)) * gen ^ (pcsBlk * qw) := by
        rw [pwTop, ite_eq_right (Nat.succ_ne_zero w), Nat.add_sub_cancel]
        rfl
      rw [e, show qw * (w + 1) = qw * w + qw by ring]
      exact hn
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · obtain ⟨r, hr, hrun⟩ := hruns i hi
        have hle : qw * i + qw ≤ sibs.length := by
          rw [hlen, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
        refine ⟨r, hr, ?_⟩
        rw [hpre _ (by rw [← hlen]; omega), List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        exact hrun
      · refine ⟨_, hst, ?_⟩
        have e : ((sibs ++ sw).drop (qw * i)).take qw = sw := by
          rw [← hlen, List.drop_left' rfl, ← hsw, List.take_length]
        rw [hpre _ le_rfl, e]
        exact hR

/-! ## The siblings in the frames -/

/-- The arm a window's order bits `x = g^k`, `k < 64`, pick: `k`. -/
def winArm (x : E) : ℕ := ((List.range 64).find? fun j ↦ decide (x = gen ^ j)).getD 0

theorem winArm_gen_pow {k : ℕ} (hk : k < 64) : winArm (gen ^ k) = k := by
  unfold winArm
  cases h : (List.range 64).find? fun j ↦ decide (gen ^ k = gen ^ j) with
  | none =>
    have := List.find?_eq_none.mp h k (List.mem_range.mpr hk)
    simp at this
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hp := List.find?_some h
    rw [Option.getD_some]
    exact (gen_pow_inj (by omega) (by omega) (of_decide_eq_true hp)).symm

/-- **A walk's siblings, read off the frames**: window `v`'s are those in the frame of its call, on
the arm its order bits pick. -/
def pwSibs (F : FrameMap) (σ : Val) (leaf : V) (c w : ℕ) : List Digest320 :=
  (List.range w).flatMap fun v ↦
    shakeSibs (winArm (σ (.n (pwAt c v)))) 6
      (F (shakeWindowNames.getD (winArm (σ (.n (pwAt c v)))) 0) [σ (pwUp leaf c v)]
        [σ (.n (pwRun c v))])

/-- **The walk, its siblings named**: under a call relation unfolding at the frame map `F`, a walk
of `w` windows from the node `d` read through `leaf`, at a position `q` whose windows lie at
`wins`, walks them along the siblings in the frames of its windows' calls. -/
theorem pcsWalk_walked {F : FrameMap} (hU : UnfoldsVP coreProgram rd C F) {leaf wins rec : V}
    {w c : ℕ} (h : BlockOkC C rd σ (pcsWalkT leaf wins rec w c)) {d : Digest320} {q : ℕ}
    (hd : NodeIf rd (σ leaf) d)
    (hwins : ∀ i < w, LoadHolds rd (σ wins) i (gen ^ pathWindow q i)) :
    WalkedIf rd w d q (σ rec) (pwTop σ leaf c w) (pwSibs F σ leaf c w) :=
  walkedIf_of _ h (fun v _ k hk hx hc d' hd' ↦ by
    obtain ⟨_, hf, hp, hb⟩ := shake_window_fn hk
    obtain ⟨node, run, ha, hr, hrun⟩ := shakeLevels_call hU (by decide) (by decide) hf hp hb hc
    cases ha
    cases hr
    simp only [hx, winArm_gen_pow hk]
    exact ⟨length_shakeSibs _ _ _, hrun d' hd'⟩) d q hd hwins

/-- **The walk's meaning**: under a call relation unfolding at a frame map, the walk's statements
walk a path's windows along some siblings, the node above them read through `pwTop`. -/
theorem pcsWalk_sound {F : FrameMap} (hU : UnfoldsVP coreProgram rd C F) {leaf wins rec : V}
    {w c : ℕ} (h : BlockOkC C rd σ (pcsWalkT leaf wins rec w c)) :
    MeaningPcsWalkIf w rd (σ leaf) (σ wins) (σ rec) (pwTop σ leaf c w) :=
  fun _ _ hd hwins ↦ ⟨_, pcsWalk_walked hU h hd hwins⟩

end
end LeanVM.Guest.B1.Pcs
