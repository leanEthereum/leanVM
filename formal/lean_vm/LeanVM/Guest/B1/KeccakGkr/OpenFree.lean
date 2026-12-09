/-
  LeanVM.Guest.B1.KeccakGkr.OpenFree

  The opening's loop and the plain rounds on a free reader.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.OpenLoop
public import LeanVM.Guest.B1.KeccakGkr.PackFree
import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
import LeanVM.Guest.B1.KeccakGkr.VkSpec
import Mathlib.Tactic.Ring

/-!
# The opening's loop and the plain rounds on a free reader

On a free reader a permutation holds whatever words it writes. `OpenFree`: an iteration of
`verify_keccak_loop0` as memory holds it (the record, the stream words, the challenge at
`z_pack·x`, the coordinates at `last_point·x` and `point·x`, the next record); `openLoop_rel`: the
loop's relation from its iterations. `plainRunR_free`: plain rounds whose stream words and
challenges the memory holds run (`PlainRunR`) to `plainRun`'s claim, the token `0` after a round.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {rd : Reader}

/-! ## The opening's loop -/

/-- The loop's atoms. -/
def openPre : List Stmt :=
  [.atom (.mul (.n 7) (.n 0) (.n 0)), .atom (.mul (.n 8) (.n 7) (.n 7)),
    .atom (.mul (.n 9) (.n 8) (.n 0)), .atom (.mul (.n 10) (.n 2) (.n 9)),
    .atom (.load (.n 11) (.n 10) 0), .atom (.load (.n 12) (.n 10) 1)] ⧺
  fsNextT (.n 12) 0 13 ⧺ fsNextT (.n 12) 1 16 ⧺ padRunT 19 ⧺
  [permA (permIns 2 [.n 14, .n 15, .n 17, .n 18] 20) (.n 11) [.n 22, .n 23, .n 24],
    .atom (.mul (.n 25) (.n 4) (.n 0)), .atom (.load (.n 22) (.n 25) 0),
    .atom (.const (.n 26) (word 1 0)), .atom (.add (.n 27) (.n 26) (.n 22)),
    .atom (.load (.n 24) (.n 10) 5), .atom (.const (.n 28) (word 4 0)),
    .atom (.mul (.n 29) (.n 12) (.n 28)), .atom (.load (.n 29) (.n 10) 6),
    .atom (.load (.n 30) (.n 10) 2), .atom (.mul (.n 31) (.n 27) (.n 16)),
    .atom (.add (.n 32) (.n 30) (.n 31)), .atom (.mul (.n 33) (.n 22) (.n 32)),
    .atom (.add (.n 34) (.n 13) (.n 33)), .atom (.load (.n 34) (.n 10) 7),
    .atom (.load (.n 35) (.n 10) 3), .atom (.mul (.n 36) (.n 5) (.n 0)),
    .atom (.load (.n 37) (.n 36) 0), .atom (.add (.n 38) (.n 27) (.n 37)),
    .atom (.mul (.n 39) (.n 35) (.n 38)), .atom (.load (.n 39) (.n 10) 8),
    .atom (.load (.n 40) (.n 10) 4), .atom (.mul (.n 41) (.n 6) (.n 0)),
    .atom (.load (.n 42) (.n 41) 0), .atom (.add (.n 43) (.n 27) (.n 42)),
    .atom (.mul (.n 44) (.n 40) (.n 43)), .atom (.load (.n 44) (.n 10) 9),
    .atom (.const (.n 45) (word 2 0)), .atom (.mul (.n 46) (.n 0) (.n 45)),
    .atom (.add (.n 47) (.n 46) (.n 1)), .atom (.const (.n 48) (word 2 0)),
    .atom (.mul (.n 49) (.n 0) (.n 48))]

theorem openLoopT_eq : openLoopT = openPre ⧺
    [.callIf (.n 47) fn_idx% «verify_keccak_loop0» [.n 49, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6],
      .ret []] := rfl

theorem openPre_atoms : openPre.all isAtom = true := by decide +kernel

/-- **An iteration at `x`, as memory holds it**: the record `rounds·x⁵` (token, cursor, claim,
`eq_pack`, `eq_inst`), the two stream words at its cursor, any challenge at `z_pack·x`, the
coordinates at `last_point·x` and `point·x`, and the next record with any token, the cursor `2`
words on, the round's claim and the two products. -/
def OpenFree (rd : Reader) (R zp lp pt x : E) : Prop :=
  ∃ t cur cl ep ei c0 c2 ch lv pv t' : E,
    LoadHolds rd (R * x ^ 5) 0 t ∧ LoadHolds rd (R * x ^ 5) 1 cur ∧
    LoadHolds rd (R * x ^ 5) 2 cl ∧ LoadHolds rd (R * x ^ 5) 3 ep ∧
    LoadHolds rd (R * x ^ 5) 4 ei ∧ LoadHolds rd cur 0 c0 ∧ LoadHolds rd cur 1 c2 ∧
    LoadHolds rd (zp * x) 0 ch ∧ LoadHolds rd (lp * x) 0 lv ∧ LoadHolds rd (pt * x) 0 pv ∧
    LoadHolds rd (R * x ^ 5) 5 t' ∧ LoadHolds rd (R * x ^ 5) 6 (cur * gen ^ 2) ∧
    LoadHolds rd (R * x ^ 5) 7 (c0 + ch * (cl + (1 + ch) * c2)) ∧
    LoadHolds rd (R * x ^ 5) 8 (ep * (1 + ch + lv)) ∧
    LoadHolds rd (R * x ^ 5) 9 (ei * (1 + ch + pv))

/-- The oracle: the challenge at `22`, the next token at `24`. -/
def openW (ch t' : E) (i : ℕ) : E := if i = 22 then ch else if i = 24 then t' else 0

/-- The loop's stores: the challenge, the next record. -/
def openS : List Atom :=
  [.load (.n 22) (.n 25) 0, .load (.n 24) (.n 10) 5, .load (.n 29) (.n 10) 6,
    .load (.n 34) (.n 10) 7, .load (.n 39) (.n 10) 8, .load (.n 44) (.n 10) 9]

theorem open_chk : Fwd.chk 7 openPre = some 50 := by decide +kernel

theorem open_stores : storesOf 7 openPre = openS := by decide +kernel

/-- **The loop's block on a free reader**: from an iteration as memory holds it, the honest
valuation makes every atom hold; its guard and next counter. -/
theorem openBlock_free (hf : rd.free = true) {x N R tb zp lp pt : E}
    (hs : OpenFree rd R zp lp pt x) :
    ∃ σ : Val, [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6)] =
        [x, N, R, tb, zp, lp, pt] ∧
      (∀ a, Stmt.atom a ∈ openPre → a.Holds rd σ) ∧ σ (.n 47) = x * gen + N ∧
      σ (.n 49) = x * gen := by
  obtain ⟨t, cur, cl, ep, ei, c0, c2, ch, lv, pv, t', l0, l1, l2, l3, l4, lc0, lc2, lch, llv, lpv,
    n0, n1, n2, n3, n4⟩ := hs
  set l : List E := [x, N, R, tb, zp, lp, pt] with hl
  have g := (ev_spec rd (openW ch t') openPre l open_chk).2.2
  have pq : ∀ i (hi : i < 7), Val.ofArgs (ev rd (openW ch t') l openPre) (.n i) = l.getD i 0 :=
    fun i hi ↦ ev_params rd (openW ch t') (l := l) open_chk (by simpa [hl] using hi)
  rw [show l.length = 7 from rfl, open_stores] at g
  generalize Val.ofArgs (ev rd (openW ch t') l openPre) = σ at g pq
  have p0 : σ (.n 0) = x := pq 0 (by omega)
  have p1 : σ (.n 1) = N := pq 1 (by omega)
  have p2 : σ (.n 2) = R := pq 2 (by omega)
  have p3 : σ (.n 3) = tb := pq 3 (by omega)
  have p4 : σ (.n 4) = zp := pq 4 (by omega)
  have p5 : σ (.n 5) = lp := pq 5 (by omega)
  have p6 : σ (.n 6) = pt := pq 6 (by omega)
  have G : ∀ a, Stmt.atom a ∈ openPre → Good rd openS (openW ch t') σ a :=
    fun a ha ↦ g (.atom a) ha
  have e7 : σ (.n 7) = σ (.n 0) * σ (.n 0) := good_mul (by decide) (G _ (by simp [openPre]))
  have e8 : σ (.n 8) = σ (.n 7) * σ (.n 7) := good_mul (by decide) (G _ (by simp [openPre]))
  have e9 : σ (.n 9) = σ (.n 8) * σ (.n 0) := good_mul (by decide) (G _ (by simp [openPre]))
  have e10 : σ (.n 10) = σ (.n 2) * σ (.n 9) := good_mul (by decide) (G _ (by simp [openPre]))
  have v10 : σ (.n 10) = R * x ^ 5 := by rw [e10, e9, e8, e7, p2, p0]; ring
  have v12 : σ (.n 12) = cur :=
    load_val (G (.load (.n 12) (.n 10) 1) (by simp [openPre])) (by decide) (by rw [v10]; exact l1)
  have v13 : σ (.n 13) = c0 :=
    load_val (G (.load (.n 13) (.n 12) 0) (by simp [openPre, fsNextT])) (by decide)
      (by rw [v12]; exact lc0)
  have v16 : σ (.n 16) = c2 :=
    load_val (G (.load (.n 16) (.n 12) 1) (by simp [openPre, fsNextT])) (by decide)
      (by rw [v12]; exact lc2)
  have gk := G (.keccak (permIns 2 [.n 14, .n 15, .n 17, .n 18] 20) (.n 11) [.n 22, .n 23, .n 24] 0
    fsFlags) (by simp [openPre, permA])
  have v22 : σ (.n 22) = ch := by rw [gk.2.2 _ (by simp)]; rfl
  have v24 : σ (.n 24) = t' := by rw [gk.2.2 _ (by simp)]; rfl
  have e25 : σ (.n 25) = σ (.n 4) * σ (.n 0) := good_mul (by decide) (G _ (by simp [openPre]))
  have e26 : σ (.n 26) = word 1 0 := G (.const (.n 26) (word 1 0)) (by simp [openPre])
  have e27 : σ (.n 27) = σ (.n 26) + σ (.n 22) :=
    G (.add (.n 27) (.n 26) (.n 22)) (by simp [openPre])
  have e28 : σ (.n 28) = word 4 0 := G (.const (.n 28) (word 4 0)) (by simp [openPre])
  have e29 : σ (.n 29) = σ (.n 12) * σ (.n 28) := good_mul (by decide) (G _ (by simp [openPre]))
  have v30 : σ (.n 30) = cl :=
    load_val (G (.load (.n 30) (.n 10) 2) (by simp [openPre])) (by decide) (by rw [v10]; exact l2)
  have e31 : σ (.n 31) = σ (.n 27) * σ (.n 16) := good_mul (by decide) (G _ (by simp [openPre]))
  have e32 : σ (.n 32) = σ (.n 30) + σ (.n 31) :=
    G (.add (.n 32) (.n 30) (.n 31)) (by simp [openPre])
  have e33 : σ (.n 33) = σ (.n 22) * σ (.n 32) := good_mul (by decide) (G _ (by simp [openPre]))
  have e34 : σ (.n 34) = σ (.n 13) + σ (.n 33) :=
    G (.add (.n 34) (.n 13) (.n 33)) (by simp [openPre])
  have v35 : σ (.n 35) = ep :=
    load_val (G (.load (.n 35) (.n 10) 3) (by simp [openPre])) (by decide) (by rw [v10]; exact l3)
  have e36 : σ (.n 36) = σ (.n 5) * σ (.n 0) := good_mul (by decide) (G _ (by simp [openPre]))
  have v37 : σ (.n 37) = lv :=
    load_val (G (.load (.n 37) (.n 36) 0) (by simp [openPre])) (by decide)
      (by rw [e36, p5, p0]; exact llv)
  have e38 : σ (.n 38) = σ (.n 27) + σ (.n 37) :=
    G (.add (.n 38) (.n 27) (.n 37)) (by simp [openPre])
  have e39 : σ (.n 39) = σ (.n 35) * σ (.n 38) := good_mul (by decide) (G _ (by simp [openPre]))
  have v40 : σ (.n 40) = ei :=
    load_val (G (.load (.n 40) (.n 10) 4) (by simp [openPre])) (by decide) (by rw [v10]; exact l4)
  have e41 : σ (.n 41) = σ (.n 6) * σ (.n 0) := good_mul (by decide) (G _ (by simp [openPre]))
  have v42 : σ (.n 42) = pv :=
    load_val (G (.load (.n 42) (.n 41) 0) (by simp [openPre])) (by decide)
      (by rw [e41, p6, p0]; exact lpv)
  have e43 : σ (.n 43) = σ (.n 27) + σ (.n 42) :=
    G (.add (.n 43) (.n 27) (.n 42)) (by simp [openPre])
  have e44 : σ (.n 44) = σ (.n 40) * σ (.n 43) := good_mul (by decide) (G _ (by simp [openPre]))
  have e45 : σ (.n 45) = word 2 0 := G (.const (.n 45) (word 2 0)) (by simp [openPre])
  have e46 : σ (.n 46) = σ (.n 0) * σ (.n 45) := good_mul (by decide) (G _ (by simp [openPre]))
  have e47 : σ (.n 47) = σ (.n 46) + σ (.n 1) :=
    G (.add (.n 47) (.n 46) (.n 1)) (by simp [openPre])
  have e48 : σ (.n 48) = word 2 0 := G (.const (.n 48) (word 2 0)) (by simp [openPre])
  have e49 : σ (.n 49) = σ (.n 0) * σ (.n 48) := good_mul (by decide) (G _ (by simp [openPre]))
  have v27 : σ (.n 27) = 1 + ch := by rw [e27, e26, v22, word_one]
  have v29 : σ (.n 29) = cur * gen ^ 2 := by rw [e29, e28, v12, word_g2']
  have v34 : σ (.n 34) = c0 + ch * (cl + (1 + ch) * c2) := by
    rw [e34, e33, e32, e31, v27, v13, v16, v22, v30]
  have v39 : σ (.n 39) = ep * (1 + ch + lv) := by rw [e39, e38, v27, v35, v37]
  have v44 : σ (.n 44) = ei * (1 + ch + pv) := by rw [e44, e43, v27, v40, v42]
  refine ⟨σ, by rw [p0, p1, p2, p3, p4, p5, p6], ?_, by rw [e47, e46, e45, p0, p1, word_gen],
    by rw [e49, e48, p0, word_gen]⟩
  intro a ha
  have hm := ha
  simp only [openPre, fsNextT, fsPackT, padRunT, permA, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  any_goals exact holds_mul (by decide) (G _ hm)
  any_goals exact holds_of_pure rfl (G _ hm)
  · exact holds_read (by decide) (G _ hm) (by rw [v10]; exact l0)
  · exact holds_read (by decide) (G _ hm) (by rw [v10]; exact l1)
  · exact holds_read (by decide) (G _ hm) (by rw [v12]; exact lc0)
  · exact holds_read (by decide) (G _ hm) (by rw [v12]; exact lc2)
  · exact keccakA_complete hf (G _ hm)
  · exact holds_store (by decide) (G _ hm) (by rw [e25, p4, p0, v22]; exact lch)
  · exact holds_store (by decide) (G _ hm) (by rw [v10, v24]; exact n0)
  · exact holds_store (by decide) (G _ hm) (by rw [v10, v29]; exact n1)
  · exact holds_read (by decide) (G _ hm) (by rw [v10]; exact l2)
  · exact holds_store (by decide) (G _ hm) (by rw [v10, v34]; exact n2)
  · exact holds_read (by decide) (G _ hm) (by rw [v10]; exact l3)
  · exact holds_read (by decide) (G _ hm) (by rw [e36, p5, p0]; exact llv)
  · exact holds_store (by decide) (G _ hm) (by rw [v10, v39]; exact n3)
  · exact holds_read (by decide) (G _ hm) (by rw [v10]; exact l4)
  · exact holds_read (by decide) (G _ hm) (by rw [e41, p6, p0]; exact lpv)
  · exact holds_store (by decide) (G _ hm) (by rw [v10, v44]; exact n4)

/-- **An iteration on a free reader**, and the next iteration's relation when the guard is not
zero, give the loop's relation at `x`. -/
theorem open_free (hf : rd.free = true) {d : ℕ} {x N R tb zp lp pt : E}
    (hs : OpenFree rd R zp lp pt x) (hK : IsInK (x * gen + N))
    (hnext : x * gen + N ≠ 0 →
      coreProgram.relN rd d fn_idx% «verify_keccak_loop0» [x * gen, N, R, tb, zp, lp, pt] []) :
    coreProgram.relN rd (d + 1) fn_idx% «verify_keccak_loop0» [x, N, R, tb, zp, lp, pt] [] := by
  obtain ⟨σ, hpar, H, e47, e49⟩ := openBlock_free (N := N) (tb := tb) hf hs
  refine ⟨_, find_openLoop, σ, ?_, ?_⟩
  · rw [show (fn% «verify_keccak_loop0»).params = (List.range 7).map V.n from rfl]; exact hpar
  · rw [openLoop_body, openLoopT_eq, holdsList_append]
    refine (holdsList_atoms (allAtoms_of_all openPre_atoms) _ _).2 ⟨H, ?_⟩
    simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
    have hpar' := hpar
    simp only [List.cons.injEq, and_true] at hpar'
    obtain ⟨-, r1, r2, r3, r4, r5, r6⟩ := hpar'
    refine ⟨by rw [e47]; exact hK, fun hne ↦ ?_, trivial⟩
    rw [e49, r1, r2, r3, r4, r5, r6]
    exact hnext (by rw [← e47]; exact hne)

/-- **The loop on a free reader**, from iteration `j` of `m`. -/
theorem openLoop_free (hf : rd.free = true) {m : ℕ} {R tb zp lp pt : E}
    (hs : ∀ j < m, OpenFree rd R zp lp pt (gen ^ j)) :
    ∀ k j, j + k + 1 = m →
      coreProgram.relN rd (k + 1) fn_idx% «verify_keccak_loop0»
        [gen ^ j, gen ^ m, R, tb, zp, lp, pt] [] := by
  intro k
  induction k with
  | zero =>
    intro j hj
    exact open_free hf (hs j (by omega))
      (isInK_add (by rw [← pow_succ]; exact isInK_gen_pow _) (isInK_gen_pow _))
      (fun hne ↦ absurd (loop_last (by omega)) hne)
  | succ k ih =>
    intro j hj
    refine open_free hf (hs j (by omega))
      (isInK_add (by rw [← pow_succ]; exact isInK_gen_pow _) (isInK_gen_pow _)) fun _ ↦ ?_
    rw [← pow_succ]
    exact ih (j + 1) (by omega)

/-- **The loop on a free reader**, from its first iteration (`x = 1`) to `m > 0`. -/
theorem openLoop_rel (hf : rd.free = true) {m : ℕ} (h0 : 0 < m) {R tb zp lp pt : E}
    (hs : ∀ j < m, OpenFree rd R zp lp pt (gen ^ j)) :
    coreProgram.Rel rd fn_idx% «verify_keccak_loop0» [1, gen ^ m, R, tb, zp, lp, pt] [] :=
  ⟨m, by simpa [show m - 1 + 1 = m by omega] using openLoop_free hf hs (m - 1) 0 (by omega)⟩

/-! ## Plain rounds -/

/-- **Plain rounds on a free reader**: with the stream words at `cur·g^(2i)` and `plainRun`'s
challenges at `point·g^i`, the rounds run from `t`, `v` to `plainRun`'s claim, the token `0` after
a round. -/
theorem plainRunR_free (hf : rd.free = true) {cur point : E} (ms : List (E × E)) :
    ∀ (i : ℕ) (v : E) (s : Fs) (t : E) (k : E → E → Prop),
      ReadsAt rd (cur * gen ^ (2 * i)) (ms.flatMap fun m ↦ [m.1, m.2]) →
      ReadsAt rd (point * gen ^ i) (plainRun ms v s).1 →
      k (if ms = [] then t else 0) (plainRun ms v s).2.1 →
      PlainRunR rd cur point ms.length [] i t v k := by
  induction ms with
  | nil => intro i v s t k _ _ hk; simpa [plainRun, PlainRunR] using hk
  | cons m ms ih =>
    intro i v s t k hc hp hk
    obtain ⟨c0, c2⟩ := m
    obtain ⟨r, s', hq⟩ : ∃ r s', ((s.absorb c0 dsObserve).absorb c2 dsObserve).squeeze = (r, s') :=
      ⟨_, _, rfl⟩
    have e : plainRun ((c0, c2) :: ms) v s = (r :: (plainRun ms (c0 + r * ((v + c2) + r * c2)) s').1,
        (plainRun ms (c0 + r * ((v + c2) + r * c2)) s').2.1,
        (plainRun ms (c0 + r * ((v + c2) + r * c2)) s').2.2) := by
      simp only [plainRun, hq]
    rw [e] at hp hk
    rw [List.flatMap_cons, readsAt_append] at hc
    obtain ⟨hc01, hc⟩ := hc
    rw [show r :: (plainRun ms (c0 + r * ((v + c2) + r * c2)) s').1 =
      [r] ++ (plainRun ms (c0 + r * ((v + c2) + r * c2)) s').1 from rfl, readsAt_append] at hp
    obtain ⟨hp0, hp⟩ := hp
    have l0 : LoadHolds rd cur (2 * i) c0 := by
      have := hc01 0 (by simp); rw [loadHolds_mul_gen_pow] at this; simpa using this
    have l2 : LoadHolds rd cur (2 * i + 1) c2 := by
      have := hc01 1 (by simp); rw [loadHolds_mul_gen_pow] at this; simpa using this
    have lr : LoadHolds rd point i r := by
      have := hp0 0 (by simp); rw [loadHolds_mul_gen_pow] at this; simpa using this
    refine ⟨c0, c2, l0, l2, r, 0, 0, PermR.free hf _ _ _ _ _, lr, ?_⟩
    refine ih (i + 1) _ s' 0 k ?_ ?_ (by simpa using hk)
    · rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add, ← mul_assoc]
      simpa using hc
    · rw [pow_succ, ← mul_assoc]
      simpa using hp

end
end LeanVM.Guest.B1.VerifySub
