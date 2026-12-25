/-
  LeanVM.Guest.Budget.L5Count

  The children's loops' instructions, per opcode, iteration by iteration: each child's claim lists'
  digests and statement digest by their static counts, its `verify_sub` within a bound `V c`.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Budget.VsCount
public import LeanVM.Guest.Budget.CcCount
public import LeanVM.Guest.Budget.Chain
import LeanVM.Guest.Budget.Static
public import LeanVM.Guest.B1.Main.MainHonestBudgetB
public import LeanVM.Guest.Budget.Instrs
import LeanVM.Guest.Count.VsMax
import LeanVM.Guest.Count.VsBound
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.KeccakGkr.VkCW
import LeanVM.Guest.B1.Main.MainWords
import Clean.Circuit.Explicit
import LeanVM.Guest.B1.Main.Loop4

/-!
# The children's loops' instructions

`ccW op n mono`: a child's claim list's digest's instructions (`Budget/CcCount`).
`l5B op X S MX MS c`: iteration `c` of `main_loop4`: its frame's weight, the two claim lists' digests
(`X c`, `S c` claims) and `statement_digest`. `l5_weight_le`: the iterations from `c` (`L5From`) weigh at most
the sum of their `l5B`. `l5B_le`: `l5B` is at most a constant `l5C op` and `ccS op` per claim (`ccW_le`).
`l6_weight_le`: the iterations of `main_loop5` from `c` (`L6From`) weigh at most its frame's weight and
`verify_sub`'s bound `V c` each.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Core LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest
open LeanVM.Guest.Count
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Main (ccHonest L5From l5CallList l5Ts l5Ts3 l5Evs l5Pre l5Tail l5Body
  l5Body_split l5Pre_straight l5_body l5_idx l5_calls L6From l6CallList l6Ts l6Evs l6_walk find_l6 l6_calls)

@[expose] public section

/-- **Iteration `c` of `main_loop4`**: its frame, the claim lists' digests on `X c` and `S c` claims,
the statement's digest. -/
def l5B (op : Opcode) (X S : ℕ → ℕ) (MX MS : ℕ → Bool) (c : ℕ) : ℕ :=
  (omT op).getD 2 0 + ccW op (X c) (MX c) + ccW op (S c) (MS c) + kcSd op

theorem l5_walk {σ : Val} {fn : Fn} {es : List Ev} {vs : List V}
    (hf : coreProgram.find? (fn_idx% main_loop4) = some fn) (hw : walk σ fn.body = .ret es vs) :
    es = l5Evs σ := by
  rw [l5_idx, Option.some.injEq] at hf
  subst hf
  have hw' := walk_straight σ [] (l5Pre ++ [l5Tail]) l5Pre_straight
  rw [← l5Body_split, l5Body, ← l5_body] at hw'
  rw [hw'] at hw
  injection hw with h1
  exact h1.symm

set_option maxRecDepth 10000 in
/-- **The children loop's instructions**: the iterations from child `c` weigh at most the sum of
their `l5B`. -/
theorem l5_weight_le (op : Opcode) {ex es X S : ℕ → ℕ} {MX MS : ℕ → Bool}
    (hX : ∀ c, X c / 17 < 2 ^ 64 - 1) (hS : ∀ c, S c / 17 < 2 ^ 64 - 1) :
    ∀ m c (rd : Reader) (t : Tree) (args rets : List E),
      L5From ex es (fun c => ccHonest (X c) (MX c)) (fun c => ccHonest (S c) (MS c)) m c t →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
        t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ iterSum (l5B op X S MX MS) c m
  | 0, _, _, _, _, _, h, _, _ => h.elim
  | m + 1, c, rd, t, args, rets, h, hv, hb => by
    obtain ⟨σ, bufs, ks, rfl, -, -, hKT⟩ := h
    have hv' := hv
    obtain ⟨fn, hf, -, es', vs', hw, -, hes, hk⟩ := hv'
    have he := l5_walk hf hw
    subst he
    rw [l5_calls σ] at hk
    have hk' := kids_weight_leL (Deployed.ωArm Deployed.xmssArmC op) (l5CallList σ)
      (l5Ts (ccHonest (X c) (MX c)) (ccHonest (S c) (MS c))
        (L5From ex es (fun c => ccHonest (X c) (MX c)) (fun c => ccHonest (S c) (MS c)) m (c + 1)))
      [ccW op (X c) (MX c), ccW op (S c) (MS c), kcSd op, iterSum (l5B op X S MX MS) (c + 1) m]
      ks hk hb.2 hKT
      (by simp [l5CallList, l5Ts, l5Ts3]) (by simp [l5CallList])
      (fun i hi _ _ ht t' rets' hn hv'' hb'' hT' => by
        have hi4 : i < 4 := by simpa [l5CallList] using hi
        interval_cases i <;>
          simp only [l5CallList, l5Ts, l5Ts3, List.cons_append, List.nil_append,
            List.getElem_cons_zero, List.getElem_cons_succ] at ht hn hv'' hT' ⊢
        · exact ccl_weight_le op (hX c) hT' hv'' hb''
        · exact ccl_weight_le op (hS c) hT' hv'' hb''
        · exact kcSd_weightLe op rd t' _ rets' hn hv'' hb''
        · exact l5_weight_le op hX hS m (c + 1) rd t' _ rets' hT' hv'' hb'')
    have hom := om_eq op (i := 2) (by norm_num)
    simp only [omNames, List.getD_cons_succ, List.getD_cons_zero] at hom
    rw [Tree.weight, iterSum_succ, hom]
    simp only [List.sum_cons, List.sum_nil] at hk'
    have hl5 : l5B op X S MX MS c =
        (omT op).getD 2 0 + ccW op (X c) (MX c) + ccW op (S c) (MS c) + kcSd op := rfl
    omega

/-- **An iteration's constant**: all but the claims' slope. -/
def l5C (op : Opcode) : ℕ := (omT op).getD 2 0 + 2 * ccA op + kcSd op

theorem l5B_le (op : Opcode) (X S : ℕ → ℕ) (MX MS : ℕ → Bool) (c : ℕ) :
    l5B op X S MX MS c ≤ l5C op + ccS op * (X c + S c) := by
  have h1 := ccW_le op (X c) (MX c); have h2 := ccW_le op (S c) (MS c)
  unfold l5B l5C
  have : ccS op * (X c + S c) = X c * ccS op + S c * ccS op := by ring
  omega

/-- **The children loop's instructions, linearly**: `m` iterations from `c` within `m` constants and
the slope on their claims. -/
theorem iterSum_l5B_le (op : Opcode) (X S : ℕ → ℕ) (MX MS : ℕ → Bool) : ∀ c m,
    iterSum (l5B op X S MX MS) c m ≤ m * l5C op + ccS op * iterSum (fun i => X i + S i) c m
  | _, 0 => by simp [iterSum]
  | c, m + 1 => by
    rw [iterSum_succ, iterSum_succ]
    have := iterSum_l5B_le op X S MX MS (c + 1) m
    have := l5B_le op X S MX MS c
    have e : (m + 1) * l5C op = l5C op + m * l5C op := by ring
    have e2 : ccS op * (X c + S c + iterSum (fun i => X i + S i) (c + 1) m) =
      ccS op * (X c + S c) + ccS op * iterSum (fun i => X i + S i) (c + 1) m := by ring
    omega

/-- **The children's proofs' loop's instructions**: the iterations from child `c` weigh at most
`main_loop5`'s frame and `verify_sub`'s bound `V c` each. -/
theorem l6_weight_le (op : Opcode) {Pvs : ℕ → Tree → Prop} (V : ℕ → ℕ) (N : ℕ)
    (hV : ∀ c, c < N → ∀ (rd : Reader) (t : Tree) (args rets : List E), Pvs c t →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
        t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ V c) :
    ∀ m c (rd : Reader) (t : Tree) (args rets : List E), c + m ≤ N → L6From Pvs m c t →
      t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
        t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ iterSum (fun c => (omT op).getD 5 0 + V c) c m
  | 0, _, _, _, _, _, _, h, _, _ => h.elim
  | m + 1, c, rd, t, args, rets, hN, h, hv, hb => by
    obtain ⟨σ, bufs, ks, rfl, hKT⟩ := h
    have hv' := hv
    obtain ⟨fn, hf, -, es', vs', hw, -, hes, hk⟩ := hv'
    rw [find_l6, Option.some.injEq] at hf
    subst hf
    have hw' : walk σ (coreProgram.getD idx% «main_loop5» default).body = .ret (l6Evs σ) [] := l6_walk σ
    rw [hw'] at hw
    injection hw with he
    subst he
    rw [l6_calls σ] at hk
    have hk' := kids_weight_leL (Deployed.ωArm Deployed.xmssArmC op) (l6CallList σ)
      (l6Ts (Pvs c) (L6From Pvs m (c + 1)))
      [V c, iterSum (fun c => (omT op).getD 5 0 + V c) (c + 1) m]
      ks hk hb.2 hKT (by simp [l6CallList, l6Ts]) (by simp [l6CallList])
      (fun i hi _ _ ht t' rets' hn hv'' hb'' hT' => by
        have hi2 : i < 2 := by simpa [l6CallList] using hi
        interval_cases i <;>
          simp only [l6CallList, l6Ts, List.getElem_cons_zero, List.getElem_cons_succ] at ht hn hv'' hT' ⊢
        · exact hV c (by omega) rd t' _ rets' hT' hv'' hb''
        · exact l6_weight_le op V N hV m (c + 1) rd t' _ rets' (by omega) hT' hv'' hb'')
    have hom := om_eq op (i := 5) (by norm_num)
    simp only [omNames, List.getD_cons_succ, List.getD_cons_zero] at hom
    rw [Tree.weight, iterSum_succ, hom]
    simp only [List.sum_cons, List.sum_nil] at hk'
    omega

/-! ## The honest children's loops -/

/-- **`verify_sub`'s instructions of `op` on a child of announced stack log `μ` and rate `r`**:
`vsCountT op` at its arm `μ - 20`, whatever the rate. -/
def vsCnt (op : Opcode) (μ _r : ℕ) : ℕ := (vsCountT op).getD (μ - 20) 0

/-- **`verify_sub`'s instructions of `op` on B1-d's tree at the deployed bounds** (`vsTs` at
`Count.vsWordsOs` and `vkBound`): at most `vsCnt op μ r`. -/
theorem vs_weight_le_deployed (op : Opcode) {μ r : ℕ} (hμ1 : 20 ≤ μ) (hμ2 : μ ≤ 30)
    {rd : Reader} {t : Tree} {args rets : List E}
    (h : FlatShape coreProgram fn_idx% «verify_sub»
      (B1.VerifySub.vsTs Deployed.fs Count.vsWordsOs B1.VerifySub.vkBound μ r) t)
    (hv : t.Valid coreProgram rd args rets) (hb : t.BufsOk coreProgram) :
    t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ vsCnt op μ r :=
  vs_weight_le_vsTs op hμ1 hμ2 (vbgMax_eq.trans_le (by decide))
    (by rw [Count.vs_frames.2.2.2.2.2.2]; decide) (vkBound_eq.trans_le (by decide))
    h hv hb

theorem iterSum_le {A B : ℕ → ℕ} (h : ∀ i, A i ≤ B i) : ∀ c m, iterSum A c m ≤ iterSum B c m
  | _, 0 => by simp [iterSum]
  | c, m + 1 => by
    rw [iterSum_succ, iterSum_succ]
    have := iterSum_le h (c + 1) m
    have := h c
    omega

theorem iterSum_getD : ∀ (l : List ℕ) (c : ℕ) (f : ℕ → ℕ),
    (∀ i (hi : i < l.length), f (c + i) = l[i]) → iterSum f c l.length = l.sum
  | [], _, _, _ => by simp [iterSum]
  | a :: l, c, f, h => by
    rw [List.length_cons, iterSum_succ, List.sum_cons]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rw [h0, iterSum_getD l (c + 1) f fun i hi => by
      have := h (i + 1) (by simp; omega)
      rw [show c + (i + 1) = c + 1 + i by omega] at this
      simpa using this]

theorem hEx_lt {s : NodeStatement} {w : NodeWitness}
    (hl : GuestLimits s w) (c : ℕ) : B1.Main.hEx w c < 2 ^ 23 := by
  unfold B1.Main.hEx
  by_cases hc : c < w.children.length
  · rw [B1.Main.getD_map_lt _ _ _ hc]
    exact (hl.childClaimListsBelow2Pow23 _ (List.getElem_mem hc)).1
  · rw [List.getD_eq_default _ _ (by simpa using hc)]
    norm_num

theorem hEs_lt {s : NodeStatement} {w : NodeWitness}
    (hl : GuestLimits s w) (c : ℕ) : B1.Main.hEs w c < 2 ^ 23 := by
  unfold B1.Main.hEs
  by_cases hc : c < w.children.length
  · rw [B1.Main.getD_map_lt _ _ _ hc]
    exact (hl.childClaimListsBelow2Pow23 _ (List.getElem_mem hc)).2
  · rw [List.getD_eq_default _ _ (by simpa using hc)]
    norm_num

/-- **The honest children's loop's instructions of `op`**: on the tree `main`'s completeness gives
it (`mainPredsH`'s `T5`), at most `l5C op` per child and `ccS op` per child's claim. -/
theorem l5_honest_weight_le (op : Opcode) {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    {Pd : Tree → Prop} {Pvs : ℕ → Tree → Prop} (hl : GuestLimits s w)
    {rd : Reader} {t : Tree} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) (hT : (B1.Main.mainPredsH iv s w Pd Pvs).T5 t) :
    t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ l5Lin (l5C op) (ccS op) (End.work s w) := by
  have h1 := l5_weight_le op (X := fun c => (B1.Main.hKid s w c).ex)
    (S := fun c => (B1.Main.hKid s w c).es) (MX := B1.Main.hMonoX s w) (MS := B1.Main.hMonoS s w)
    (fun c => by have := hEx_lt hl c; show B1.Main.hEx w c / 17 < _; omega)
    (fun c => by have := hEs_lt hl c; show B1.Main.hEs w c / 17 < _; omega)
    w.children.length 0 rd t args rets hT hv hb
  have h2 := iterSum_l5B_le op (fun c => (B1.Main.hKid s w c).ex) (fun c => (B1.Main.hKid s w c).es)
    (B1.Main.hMonoX s w) (B1.Main.hMonoS s w) 0 w.children.length
  let C : List ℕ := w.children.map fun ch => ch.statement.claims.xmss.length +
    ch.statement.claims.sphincs.length
  have hXS : iterSum (fun i => (B1.Main.hKid s w i).ex + (B1.Main.hKid s w i).es) 0
      w.children.length ≤ (End.work s w).childClaims := by
    have hle := iterSum_le (A := fun i => (B1.Main.hKid s w i).ex + (B1.Main.hKid s w i).es)
      (B := fun i => C.getD i 0) (fun i => by
        have := B1.Main.kid_counts w i
        show B1.Main.hEx w i + B1.Main.hEs w i ≤ _
        simp only [C]
        omega) 0 w.children.length
    have := iterSum_getD C 0 (fun i => C.getD i 0) (fun i _ => by
      simp only [Nat.zero_add]; rw [List.getD_eq_getElem])
    simp only [C, List.length_map] at this
    rw [this] at hle
    exact hle
  have e : (End.work s w).children = w.children.length := rfl
  unfold l5Lin
  rw [e]
  have := Nat.mul_le_mul_left (ccS op) hXS
  rw [Nat.mul_comm (l5C op)]
  omega

/-- **An iteration of `main_loop5` of `op`** on a child of announced stack log `μ` and rate `r`: its
frame and `verify_sub`'s `vsCnt op μ r`. -/
def l6V (op : Opcode) (μ r : ℕ) : ℕ := (omT op).getD 5 0 + vsCnt op μ r

/-- **The honest children's proofs' loop's instructions of `op`**: on the tree `main`'s completeness
gives it (`mainPredsH`'s `T6`), each child's `verify_sub` within `vsCnt op` at its announced stack log
and rate, at most `l6V op μ r` per child of announced shape `(μ, r)`. -/
theorem l6_honest_weight_le (op : Opcode) {iv : Digest256} {s : NodeStatement} {w : NodeWitness}
    {Pd : Tree → Prop} {Pvs : ℕ → Tree → Prop}
    (hPv : ∀ c (hc : c < w.children.length) (rd : Reader) (t : Tree) (args rets : List E),
      Pvs c t → t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
        t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤
          vsCnt op (childShape End.bytecode w.children[c]).1 (childShape End.bytecode w.children[c]).2)
    {rd : Reader} {t : Tree} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    (hb : t.BufsOk coreProgram) (hT : (B1.Main.mainPredsH iv s w Pd Pvs).T6 t) :
    t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ l6Lin (l6V op) (End.work s w) := by
  let L : List ℕ := w.children.map fun ch =>
    vsCnt op (childShape End.bytecode ch).1 (childShape End.bytecode ch).2
  let V : ℕ → ℕ := fun c => L.getD c 0
  have hV : ∀ c, c < w.children.length → ∀ (rd : Reader) (t : Tree) (args rets : List E),
      Pvs c t → t.Valid coreProgram rd args rets → t.BufsOk coreProgram →
        t.weight (Deployed.ωArm Deployed.xmssArmC op) ≤ V c := by
    intro c hc rd t args rets hP hv hb
    have := hPv c hc rd t args rets hP hv hb
    simp only [V, L]
    rw [B1.Main.getD_map_lt _ _ _ hc]
    exact this
  have h1 := l6_weight_le op V w.children.length hV w.children.length 0 rd t args rets (by omega) hT hv hb
  have hVs : iterSum (fun c => (omT op).getD 5 0 + V c) 0 w.children.length =
      ((End.work s w).childShapes.map fun p => l6V op p.1 p.2).sum := by
    let L6 : List ℕ := w.children.map fun ch =>
      l6V op (childShape End.bytecode ch).1 (childShape End.bytecode ch).2
    have := iterSum_getD L6 0 (fun c => (omT op).getD 5 0 + V c) (fun i hi => by
      simp only [L6, List.length_map] at hi
      simp only [V, L, L6, Nat.zero_add, List.getElem_map, l6V]
      rw [B1.Main.getD_map_lt _ _ _ hi])
    simp only [L6, List.length_map] at this
    rw [this]
    simp only [End.work, List.map_map]
    rfl
  unfold l6Lin
  rw [← hVs]
  exact h1

end
end LeanVM.Guest.Budget
