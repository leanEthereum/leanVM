module

public import ProverAsm.Commit.X64.Absorb.AComplete
public import ProverAsm.Runtime.MerkleInst.Complete

/-!
# `absorb`'s `complete` is safe, from the model's run

What `absorb`'s run asks of the model in place of the entry's flags is `Absorb.HashedOk`: `complete` of the
block's hashed builder keeps every written node and is safe. In a concurrent dispatch the flags do not give it
(other claims are mid-block), the model's run does:

- `grows_complete`: a safe `complete` (`CompleteOk`) of an aligned power-of-two group keeps every written node;
- `absorbStep_claimed`: the claimed block's step is the block's hashed builder (`Absorb.hashedSt`), then the
  climb from the cut;
- `hashedOk_of_run`: a task of a run holding its block claimed, `complete` of the next step's group is
  `GroupOk` (`MerkleInst.groupOk_of_run`), so `HashedOk`;
- `hashedOk_of_start`: at the block's first step (a sink call's entry), after the claim step.
-/

namespace ProverAsm.Commit.X64.Keep

open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- `2^a ∣ 2^b` when `2^a ≤ 2^b`. -/
theorem pow_dvd_of_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : 2 ^ a ∣ 2 ^ b :=
  Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp h)

/-- **A safe `complete` of an aligned power-of-two group keeps every written node**: its climbs are of
written groups, aligned to their heights (`climb_written`), and its counts change no node. -/
theorem grows_complete (π : KeccakState → KeccakState) {h : Nat} :
    ∀ (fuel : Nat) (st : Builder) (L F n : Nat), st.numLeaves = 2 ^ h → 0 < st.lanes → (∃ k, n = 2 ^ k) →
      F % n = 0 → F + n ≤ st.width L → CompleteOk π fuel st L F n → Grows st (complete π fuel st L F n)
  | 0, st, _, _, _, _, _, _, _, _, _ => Grows.refl st
  | fuel + 1, st, L, F, n, hN, hl, ⟨k, hk⟩, hF, hW, hok => by
    obtain ⟨hin, hok⟩ := hok
    have hn0 : 0 < n := hk ▸ Nat.two_pow_pos k
    unfold complete
    by_cases hw : n = st.width L
    · rw [ite_eq_left hw]
      obtain rfl : F = 0 := by omega
      refine (climb_written (π := π) _ L 0 n st (Nat.dvd_zero _) ?_ fun i h1 h2 ↦ hin i h1 h2).1
      rw [hk, Nat.log2_two_pow]
    · rw [ite_eq_right hw] at ⊢
      simp only [hw, ↓reduceIte] at hok
      simp only at hok ⊢
      generalize hH : Nat.log2 (max (n / st.lanes) 1) = height at hok ⊢
      have hHn : 2 ^ height ∣ n := by
        rw [hk]
        refine pow_dvd_of_le ?_
        rw [← hk, ← hH]
        refine (Nat.log2_self_le (by omega)).trans ?_
        exact Nat.max_le.mpr ⟨Nat.div_le_self _ _, hn0⟩
      have hHF : 2 ^ height ∣ F := Nat.dvd_trans hHn (Nat.dvd_of_mod_eq_zero hF)
      obtain ⟨hg1, -⟩ := climb_written (π := π) height L F n st hHF hHn fun i h1 h2 ↦ hin i h1 h2
      generalize hst1 : st.climb π L F n height = st1 at hg1 hok ⊢
      have hN1 : st1.numLeaves = 2 ^ h := by rw [← hst1, climb_numLeaves]; exact hN
      have hl1 : st1.lanes = st.lanes := by rw [← hst1, climb_lanes]
      have hg2 : ∀ us, Grows st1 { st1 with units := us } := fun _ _ _ h ↦ h
      -- the climbed group, `F' = a`, `n' = b`, inside level `L + height`, of `2^(h - (L + height))` nodes
      obtain ⟨b, hb⟩ := hHn
      obtain ⟨a, ha⟩ := hHF
      have hpH : 0 < 2 ^ height := Nat.two_pow_pos _
      have hF' : F >>> height = a := by rw [Nat.shiftRight_eq_div_pow, ha, Nat.mul_div_cancel_left _ hpH]
      have hn' : n >>> height = b := by rw [Nat.shiftRight_eq_div_pow, hb, Nat.mul_div_cancel_left _ hpH]
      have hb0 : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.mul_zero] at hb; omega
      have hwid : st1.width (L + height) = st.width L / 2 ^ height := by
        rw [Builder.width, Builder.width, hN1, hN, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow (2 ^ h >>> L)]
      have hab : a + b ≤ st1.width (L + height) := by
        rw [hwid, Nat.le_div_iff_mul_le hpH, Nat.add_mul, Nat.mul_comm a, Nat.mul_comm b, ← ha, ← hb]
        exact hW
      have hle : L + height ≤ h := by
        refine Nat.le_of_not_lt fun hlt ↦ ?_
        rw [Builder.width, hN1, Nat.shiftRight_eq_div_pow,
          Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlt)] at hab
        omega
      have e : st1.width (L + height) = 2 ^ (h - (L + height)) := by
        rw [Builder.width, hN1, Nat.shiftRight_eq_div_pow, Nat.pow_div hle (by decide)]
      have hu : ∃ j, min unitNodes (st1.width (L + height)) = 2 ^ j := by
        rw [e]
        rcases Nat.le_total 10 (h - (L + height)) with h10 | h10
        · exact ⟨10, Nat.min_eq_left (Nat.pow_le_pow_right (by decide) h10)⟩
        · exact ⟨_, Nat.min_eq_right (Nat.pow_le_pow_right (by decide) h10)⟩
      have hud : min unitNodes (st1.width (L + height)) ∣ st1.width (L + height) := by
        obtain ⟨j, hj⟩ := hu
        rw [hj, e]
        exact pow_dvd_of_le (hj ▸ e ▸ Nat.min_le_right _ _)
      rw [hF', hn'] at hok ⊢
      split
      · rename_i hc
        refine hg1.trans ((hg2 _).trans (grows_complete π fuel _ _ _ _ hN1 (hl1 ▸ hl) hu ?_ ?_ (hok.2 hc)))
        · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub_mod _)
        · -- the unit's group, a multiple of the unit below `a`, inside the level
          show a - a % min unitNodes (st1.width (L + height)) + min unitNodes (st1.width (L + height)) ≤
            st1.width (L + height)
          generalize min unitNodes (st1.width (L + height)) = u at hud ⊢
          obtain ⟨r, hr⟩ := hud
          have hu0 : 0 < u := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.zero_mul] at hr; omega
          rw [Nat.sub_eq_of_eq_add (Nat.div_add_mod a u).symm, hr]
          have : a / u < r := (Nat.div_lt_iff_lt_mul hu0).mpr (by rw [Nat.mul_comm, ← hr]; omega)
          calc u * (a / u) + u = u * (a / u + 1) := by rw [Nat.mul_succ]
            _ ≤ u * r := Nat.mul_le_mul_left _ this
      · exact hg1.trans (hg2 _)

/-- **The claimed block's step** is the block's hashed builder (`Absorb.hashedSt`), then `complete` of its nodes of
the cut. -/
theorem absorbStep_claimed (st : Builder) (f : Nat) (xs : List K) :
    absorbStep keccakF1600 (.claimed f (rowsOf st.leaves.rowBytes xs)) st =
      (Absorb.hashedSt st f xs,
        .node 64 st.cut (f >>> st.cut) ((rowsOf st.leaves.rowBytes xs).length >>> st.cut)) := by
  unfold absorbStep Absorb.hashedSt
  simp only [hashLeaves_cut]
  split
  · rename_i hc0
    simp only [hc0, Nat.shiftRight_zero]
  · have hc : ∀ (c : Nat) (ks : List Nat) (st' : Builder),
        (ks.foldl (fun st k ↦ st.climb keccakF1600 0 (f + k * c) c st.cut) st').cut = st'.cut :=
      fun c ks st' ↦ by have := congrArg Builder.cut (scratch_with (π := keccakF1600) f c ks st'); exact this
    simp only [hc, hashLeaves_cut]
    rfl

/-- **`HashedOk` from the model's run**: a task `t` of a run (`π` Keccak's) holding its block claimed, from row
`f` with the rows of `xs`: the next step's group is `GroupOk` (`MerkleInst.groupOk_of_run`), aligned, a power of
two, inside its level, so its `complete` keeps every written node (`grows_complete`) and is safe. -/
theorem hashedOk_of_run {cx : Ctx} {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ) (hπ : cx.π = keccakF1600) {t f : Nat} {xs : List K}
    (hx : x.2 t = .claimed f (rowsOf x.1.leaves.rowBytes xs)) : Absorb.HashedOk x.1 f xs := by
  obtain ⟨B', φ', hR'⟩ := hR.step t
  have hstep : cx.advStep t x = (Absorb.hashedSt x.1 f xs, upd x.2 t
      (.node 64 x.1.cut (f >>> x.1.cut) ((rowsOf x.1.leaves.rowBytes xs).length >>> x.1.cut))) := by
    unfold Ctx.advStep
    rw [hx, hπ, absorbStep_claimed]
  rw [hstep] at hR'
  have hpc : (upd x.2 t (.node 64 x.1.cut (f >>> x.1.cut)
      ((rowsOf x.1.leaves.rowBytes xs).length >>> x.1.cut))) t =
      .node 64 x.1.cut (f >>> x.1.cut) ((rowsOf x.1.leaves.rowBytes xs).length >>> x.1.cut) := ite_eq_left rfl
  have hg := groupOk_of_run hR' hpc
  obtain ⟨hok, -, -, hpow, hal, hin, -⟩ := hg
  rw [hπ] at hok
  have hN : (Absorb.hashedSt x.1 f xs).numLeaves = 2 ^ cx.sh.h := hR'.inv.numLeaves
  have hl : 0 < (Absorb.hashedSt x.1 f xs).lanes := by rw [hR'.inv.lanes]; exact cx.sh.lanes_pos
  have hW : f >>> x.1.cut + (rowsOf x.1.leaves.rowBytes xs).length >>> x.1.cut ≤
      (Absorb.hashedSt x.1 f xs).width x.1.cut := by
    rw [Builder.width, hN]; exact hin
  exact ⟨grows_complete _ 64 _ _ _ _ hN hl hpow hal hW hok, hok⟩

/-- **`HashedOk` at a block's first step**: a task of a run at its first step on the rows of `xs` (a sink call's
entry, `MerklePre`), whose claim step holds the block claimed (`hashedOk_of_run`). -/
theorem hashedOk_of_start {cx : Ctx} {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool}
    {φ : Nat → Nat → GS} (hR : cx.Run x B0 C B φ) (hπ : cx.π = keccakF1600) {t f : Nat} {xs : List K}
    (hx : x.2 t = .start f (rowsOf x.1.leaves.rowBytes xs)) : Absorb.HashedOk x.1 f xs := by
  obtain ⟨B', φ', hR'⟩ := hR.step t
  have hstep : cx.advStep t x = (x.1, upd x.2 t (.claimed f (rowsOf x.1.leaves.rowBytes xs))) := by
    unfold Ctx.advStep; rw [hx]; rfl
  rw [hstep] at hR'
  exact hashedOk_of_run hR' hπ (t := t) (ite_eq_left rfl)

end

#guard_axioms grows_complete
#guard_axioms hashedOk_of_run
#guard_axioms hashedOk_of_start

end ProverAsm.Commit.X64.Keep
