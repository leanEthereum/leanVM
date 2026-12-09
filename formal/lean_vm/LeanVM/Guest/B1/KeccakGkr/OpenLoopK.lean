/-
  LeanVM.Guest.B1.KeccakGkr.OpenLoopK

  The opening's loop complete by trees whose permutations write the Spec's words.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkKids
public import LeanVM.Guest.B1.KeccakGkr.VkKD
public import LeanVM.Guest.B1.KeccakGkr.Reout
import LeanVM.Guest.B1.KeccakGkr.VkSpec
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.CoreLemmas
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# The opening's loop, its words the Spec's

`loop0_complete` (`VkKids.lean`) builds `verify_keccak_loop0`'s trees from its relation: their permutations' second
cells hold words nobody chose. Its body reads that cell nowhere (`loop0U`, `loop0U_outOnly`), so `Tree.reout`
re-chooses it in every iteration as the Spec's (`loop0Nu`): iteration `j`, at the counter `g^j`, permutes the Spec's
sponge after the opening's first `4 + j` rounds (`openState`), the rounds the pack's first four and the iterations
before it absorb. Its challenge cell holds the opening's coordinate `4 + j` (the memory's), which is that sponge's
challenge (`point_getD_squeeze`), so the chain writes its sponge's words (`loop0_kd`) at every iteration
(`loop0_every`). `VkData.loop0_completeK`: `loop0_complete` by trees of `exKT`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-! ## The value re-chosen -/

/-- `verify_keccak_loop0`'s value its body reads only as its permutation's output: the second cell. -/
def loop0U (g : FnId) : List V := if g = fn_idx% «verify_keccak_loop0» then [.n 23] else []

/-- The loop's permutation (`vkLoop0Chains`). -/
def loop0P : PermSpec := ⟨[(.n 14, .n 15, 1), (.n 17, .n 18, 1)], [.n 20, .n 20, .n 20, .n 21, .n 20], .n 11, .n 22,
  .n 23, .n 24⟩

theorem vkLoop0Chains_eq : vkLoop0Chains = [[loop0P]] := by decide +kernel

theorem loop0U_outOnly : ∀ g fn, coreProgram.find? g = some fn → outOnly (loop0U g) fn = true := by
  intro g fn hf
  unfold loop0U
  split_ifs with hg
  · subst hg
    rw [find_openLoop, Option.some.injEq] at hf
    subst hf
    unfold outOnly
    rw [openLoop_body, show (fn% «verify_keccak_loop0»).params = (List.range 7).map V.n from rfl]
    decide +kernel
  · exact outOnly_nil fn

theorem loop0_dataOk : dataOk vkLoop0Chains (loop0U fn_idx% «verify_keccak_loop0») = true := by decide +kernel

theorem kChains_loop0 :
    kChains fn_idx% «verify_keccak_loop0» = vkLoop0Chains ∧ kExt fn_idx% «verify_keccak_loop0» = [] := by
  have hq : (⟨fn_idx% «verify_keccak_loop0», fn% «verify_keccak_loop0», [], vkLoop0Chains, vkLoop0Need⟩ : ChainFn) ∈
      vkChainFns := by
    unfold vkChainFns
    exact List.mem_cons_of_mem _ List.mem_cons_self
  exact kChains_of_mem _ hq

/-! ## The Spec's sponge -/

theorem loadHolds_unique {rd : K → Option E} {p : E} {off : ℕ} {a b : E} (ha : LoadHolds rd p off a)
    (hb : LoadHolds rd p off b) : a = b :=
  Option.some.inj (ha.2.symm.trans hb.2)

/-- Plain rounds leave nothing waiting. -/
theorem plainRun_pend : ∀ (ms : List (E × E)) (v : E) (s : Fs), s.pend = [] ∨ ms ≠ [] →
    (plainRun ms v s).2.2.pend = []
  | [], _, _, h => h.resolve_right fun h' => h' rfl
  | (c0, c2) :: rest, v, s, _ => by
      simp only [plainRun]
      exact plainRun_pend rest _ _ (Or.inl rfl)

/-- Two scalars absorbed into a sponge with nothing waiting wait together. -/
theorem absorb2_of_pend {s : Fs} (hs : s.pend = []) (a b : E) (t : ℕ) :
    (s.absorb a t).absorb b t = ⟨s.state, [(a, t), (b, t)]⟩ := by
  simp [Fs.absorb, hs, rateScalars]

namespace VkData

variable {D : VkData}

/-- **The opening's coordinate `n`** is the challenge of round `n`: the sponge after the first `n` rounds, its two
words absorbed, squeezed. -/
theorem point_getD_squeeze (h : D.Ok) {n : ℕ} (hn : n < D.τ + 6) :
    D.point.getD n 0 = (((plainRun (D.ms.take n) D.v0 D.g.2).2.2.absorb (D.ms.getD n (0, 0)).1 dsObserve).absorb
      (D.ms.getD n (0, 0)).2 dsObserve).squeeze.1 := by
  have hml := ms_length h
  have e1 : D.ms.take (n + 1) = D.ms.take n ++ [D.ms.getD n (0, 0)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
    rfl
  have hs := (run_succ h hn).1
  rw [e1, plainRun_append] at hs
  generalize D.ms.getD n (0, 0) = m at hs ⊢
  obtain ⟨c0, c2⟩ := m
  simp only [plainRun, List.append_cancel_left_eq, List.cons.injEq, and_true] at hs
  exact hs.symm

/-- **The Spec's sponge state iteration `j` of the opening's loop permutes**: after the opening's first `4 + j`
rounds. -/
noncomputable def openState (j : ℕ) : KeccakState := (plainRun (D.ms.take (4 + j)) D.v0 D.g.2).2.2.state

/-- The loop's chain state on a node: its counter `g^j` names iteration `j`. -/
noncomputable def loop0S (σ : Val) : ℕ → KeccakState := fun _ => D.openState (Memory.logG (σ (.n 0)))

/-- **The Spec's words of the loop's permutation**, on a node. -/
noncomputable def loop0Nu (_ : FnId) (σ : Val) : V → E := specOut σ (D.loop0S σ) vkLoop0Chains

/-- **The words iteration `j` reads**: its cursor in the record, the round's two stream words there, the
coordinate `4 + j` at `z_pack·g^j`. -/
theorem open_words_at (h : D.Ok) {rd : Reader} {OB curE rhoE zvE LB j : ℕ}
    (hm : MemL rd [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
      (LB, (D.layer 11).chs (firstOf 11))]) (hj : j < D.τ - 4) :
    LoadHolds rd (ptr OB * (gen ^ j) ^ 5) 1 (ptr (curE + D.lcur 12 + 8 + 2 * j)) ∧
      LoadHolds rd (ptr (curE + D.lcur 12 + 8 + 2 * j)) 0 (D.ms.getD (4 + j) (0, 0)).1 ∧
      LoadHolds rd (ptr (curE + D.lcur 12 + 8 + 2 * j)) 1 (D.ms.getD (4 + j) (0, 0)).2 ∧
      LoadHolds rd (ptr zvE * gen ^ 4 * gen ^ j) 0 (D.point.getD (4 + j) 0) := by
  have hτ := h.1
  have hml := ms_length h
  have hR := memL_entry hm (b := OB) (ws := D.openW curE) (by simp)
  have hX := memL_entry hm (b := curE) (ws := D.xs) (by simp)
  have hZ := memL_entry hm (b := zvE) (ws := D.point) (by simp)
  have hpl := point_length h
  have hpairs := (pairs_split (k := 4 + j) (by omega) (xs_ms h hX).1).2
  rw [List.drop_eq_getElem_cons (by omega), List.flatMap_cons, readsAt_append] at hpairs
  have hm4 : D.ms[4 + j]'(by omega) = D.ms.getD (4 + j) (0, 0) :=
    (List.getD_eq_getElem _ _ (by omega)).symm
  rw [hm4] at hpairs
  have hcur : ptr (curE + D.lcur 12) * gen ^ (2 * (4 + j)) = ptr (curE + D.lcur 12 + 8 + 2 * j) := by
    rw [ptr_gen_pow]; congr 1; omega
  rw [hcur] at hpairs
  have lc0 := hpairs.1 0 (by simp)
  have lc2 := hpairs.1 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at lc0 lc2
  refine ⟨?_, lc0, lc2, ?_⟩
  · rw [← pow_mul, mul_comm j 5]
    exact openW_load hR (by omega) (by norm_num)
  · rw [mul_assoc, ← pow_add]
    exact readsAt_load hZ (by omega)

end VkData

/-! ## An iteration -/

/-- The loop's tail call. -/
def loop0Call : Stmt :=
  .callIf (.n 47) fn_idx% «verify_keccak_loop0» [.n 49, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6]

theorem loop0_body_eq : (fn% «verify_keccak_loop0»).body = (openPre ++ [loop0Call]) ++ [.ret []] := by
  rw [openLoop_body, openLoopT_eq]
  exact (List.append_assoc openPre [loop0Call] [.ret []]).symm

theorem loop0_straight : (openPre ++ [loop0Call]).all Stmt.straight = true := by decide +kernel

theorem loop0_callS : (openPre ++ [loop0Call]).filterMap Stmt.callS =
    [(some (.n 47), fn_idx% «verify_keccak_loop0», [.n 49, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6], [])] := by
  decide +kernel

/-- **What an iteration's path gives**: its record pointer, the cursor, the two scalars it absorbs, the challenge
it stores, its guard and next counter. -/
theorem loop0_facts {rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (fn% «verify_keccak_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 5) 1 (σ (.n 12)) ∧ LoadHolds rd (σ (.n 12)) 0 (σ (.n 14)) ∧
      LoadHolds rd (σ (.n 12)) 1 (σ (.n 17)) ∧ LoadHolds rd (σ (.n 4) * σ (.n 0)) 0 (σ (.n 22)) ∧
      σ (.n 47) = σ (.n 0) * gen + σ (.n 1) ∧ σ (.n 49) = σ (.n 0) * gen := by
  have hbody : Stmt.HoldsList (fun _ _ _ => True) rd σ (fn% «verify_keccak_loop0»).body False (fun _ => True) :=
    holdsList_of_walk _ (by rw [hw]; exact ⟨fun e he => ⟨hes e he, fun _ _ _ _ => trivial⟩, trivial⟩)
  rw [openLoop_body, openLoopT, holdsList_append, holdsList_append, holdsList_append,
    holdsList_append] at hbody
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at hbody
  obtain ⟨e7, e8, e9, e10, -, l12, hbody⟩ := hbody
  obtain ⟨⟨l13, p13⟩, hbody⟩ := (holds_fsNextT _ _ _ _ _).1 hbody
  obtain ⟨⟨l16, p16⟩, hbody⟩ := (holds_fsNextT _ _ _ _ _).1 hbody
  obtain ⟨-, hbody⟩ := (holds_padRunT _ _ _).1 hbody
  obtain ⟨-, hbody⟩ := (holds_permA (C := fun _ _ _ => True) (rd := rd) (σ := σ)
    (msgs := permIns 2 [.n 14, .n 15, .n 17, .n 18] 20) (tok := .n 11) (c := .n 22) (d := .n 23)
    (t' := .n 24) (by simp [permIns]) _ _).1 hbody
  obtain ⟨e25, l22, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e45, e46, e47, e48,
    e49, -⟩ := hbody
  have hR : σ (.n 10) = σ (.n 2) * σ (.n 0) ^ 5 := by rw [e10, e9, e8, e7]; ring
  refine ⟨by rw [← hR]; exact l12, by rw [p13.1]; exact l13, by rw [p16.1]; exact l16,
    by rw [← e25]; exact l22, by rw [e47, e46, e45, word_gen], by rw [e49, e48, word_gen]⟩

namespace VkData

variable {D : VkData}

/-- **An iteration's chain writes its sponge's words** once re-chosen: at the counter `g^j`, from the Spec's sponge
after the opening's first `4 + j` rounds. -/
theorem loop0_cd (h : D.Ok) {rd : Reader} {OB curE rhoE zvE LB : ℕ}
    (hm : MemL rd [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
      (LB, (D.layer 11).chs (firstOf 11))]) {j : ℕ} (hj : j < D.τ - 4) {σ : Val} {es : List Memory.Ev} {vs : List V}
    (h0 : σ (.n 0) = gen ^ j) (h2 : σ (.n 2) = ptr OB) (h4 : σ (.n 4) = ptr zvE * gen ^ 4)
    (hw : walk σ (fn% «verify_keccak_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    ChainsData (reoutVal loop0U D.loop0Nu fn_idx% «verify_keccak_loop0» σ) (D.loop0S σ) vkLoop0Chains := by
  have hτ := h.1
  obtain ⟨l12, l14, l17, l22, -, -⟩ := loop0_facts hw hes
  obtain ⟨m1, m2, m3, m4⟩ := D.open_words_at h hm hj
  rw [h2, h0] at l12
  have v12 := loadHolds_unique l12 m1
  rw [v12] at l14 l17
  have v14 := loadHolds_unique l14 m2
  have v17 := loadHolds_unique l17 m3
  rw [h4, h0] at l22
  have v22 := loadHolds_unique l22 m4
  have hτ2 := h.2.1
  have hlt : j < 2 ^ 64 - 1 := by omega
  refine chainsData_reoutVal loop0_dataOk (fun _ _ => rfl) fun q hq hu => ?_
  rw [vkLoop0Chains_eq] at hq
  simp only [specWords, specWordsFrom, chainSpecWords, List.append_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl
  · show σ (.n 22) = challengeOf (loop0P.out σ (D.loop0S σ 0))
    have hne : D.ms.take (4 + j) ≠ [] := by
      have := ms_length h
      intro he
      have hl := congrArg List.length he
      simp only [List.length_take, List.length_nil] at hl
      omega
    rw [v22, D.point_getD_squeeze h (by omega), absorb2_of_pend (plainRun_pend _ _ _ (Or.inr hne)), Fs.squeeze]
    simp only [PermSpec.out, PermSpec.pend, loop0P, loop0S, openState, List.map_cons, List.map_nil, h0,
      Memory.logG_gen_pow hlt, v14, v17]
    rfl
  · exact absurd (by simp [loop0U, loop0P]) hu

/-- **An iteration's chain writes its sponge's words** once re-chosen (`loop0_cd`), as `KD`. -/
theorem loop0_kd (h : D.Ok) {rd : Reader} {OB curE rhoE zvE LB : ℕ}
    (hm : MemL rd [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
      (LB, (D.layer 11).chs (firstOf 11))]) {j : ℕ} (hj : j < D.τ - 4) {σ : Val} {es : List Memory.Ev} {vs : List V}
    (h0 : σ (.n 0) = gen ^ j) (h2 : σ (.n 2) = ptr OB) (h4 : σ (.n 4) = ptr zvE * gen ^ 4)
    (hw : walk σ (fn% «verify_keccak_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    KD fn_idx% «verify_keccak_loop0» (reoutVal loop0U D.loop0Nu fn_idx% «verify_keccak_loop0» σ) :=
  ⟨⟨D.loop0S σ, by rw [kChains_loop0.1]; exact D.loop0_cd h hm hj h0 h2 h4 hw hes⟩,
    fun _ a ha => by rw [kChains_loop0.2] at ha; exact absurd ha List.not_mem_nil⟩

/-- **Every iteration's chain writes its sponge's words** once re-chosen: the loop's tree from iteration `j` on,
`d + 1` iterations left. -/
theorem loop0_every (h : D.Ok) {rd : Reader} {OB curE rhoE zvE tbE LB : ℕ}
    (hm : MemL rd [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
      (LB, (D.layer 11).chs (firstOf 11))]) :
    ∀ (d j : ℕ) (t : Tree) {rets : List E}, j + d + 1 = D.τ - 4 → t.name = fn_idx% «verify_keccak_loop0» →
      t.Valid coreProgram rd [gen ^ j, gen ^ (D.τ - 4), ptr OB, ptr tbE, ptr zvE * gen ^ 4, ptr LB,
        ptr rhoE * gen ^ 4] rets → (t.reout loop0U D.loop0Nu).Every KD := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [find_openLoop, Option.some.injEq] at hf
    subst hf
    rw [show (fn% «verify_keccak_loop0»).params = (List.range 7).map V.n from rfl] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hp
    have hkd := D.loop0_kd h hm (j := j) (by omega) p0 p2 p4 hw hes
    obtain ⟨-, -, -, -, e47, e49⟩ := loop0_facts hw hes
    have hw' := hw
    rw [loop0_body_eq, walk_straight σ [] _ loop0_straight, Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [(straight_parts σ _ loop0_straight).2.2.2, loop0_callS] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    rw [reout_node', Tree.every_node]
    refine ⟨hkd, ?_⟩
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Tree.reoutKids, Tree.reoutKids, Tree.EveryKids, Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h47 : σ (.n 47) = 0
      · simp only [h47, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        rw [reout_phantom]
        exact Tree.every_phantom
      · simp only [h47, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e49, p0, ← pow_succ, p1, p2, p3, p4, p5, p6] at hkv
        first
          | exact ih (j + 1) k (by omega) hkn hkv
          | exact absurd (by rw [e47, p0, p1]; exact loop_last (by omega)) h47
    · exact hk.2.2.elim

/-! ## The loop complete -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The opening's loop, complete**, within `KC` an iteration and its frame, by trees whose permutations write the
Spec's words (`exKT`). -/
theorem loop0_completeK (h : D.Ok) {KC : ℕ}
    (hC : TotalLeOn coreProgram fs fn_idx% «verify_keccak_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * KC + fs fn_idx% «verify_keccak_loop0»)
    (κ OB curE rhoE zvE tbE LB : ℕ) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak_loop0»
      [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
        (LB, (D.layer 11).chs (firstOf 11))]
      [1, gen ^ (D.τ - 4), ptr OB, ptr tbE, ptr zvE * gen ^ 4, ptr LB, ptr rhoE * gen ^ 4]
      (Returns []) exKT ((D.τ - 4) * KC + fs fn_idx% «verify_keccak_loop0») := by
  have hτ := h.1
  refine (D.loop0_complete (cert := cert) h hC κ OB curE rhoE zvE tbE LB).reout (U := loop0U) (ν := D.loop0Nu)
    loop0U_outOnly fun rd t rets _ hm hn hv hT => ⟨exT_reout loop0U_outOnly hT, ?_⟩
  exact D.loop0_every h hm (D.τ - 5) 0 t (by omega) hn (by rw [pow_zero]; exact hv)

end VkData

end
end LeanVM.Guest.B1.VerifySub
