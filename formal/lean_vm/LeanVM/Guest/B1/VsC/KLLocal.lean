/-
  LeanVM.Guest.B1.VsC.KLLocal

  `keccak_layer`'s position rounds, completely (the archive's `LayerCD`).
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LocalRounds
public import LeanVM.Guest.B1.VsC.KLBlock
public import LeanVM.Guest.B1.Bits.GrindFwd

/-!
# The position rounds, completely

`localRound_complete`: on an evaluated valuation, a round's three words and its nonce read from
memory, the nonce passing the grind of `grindBits3 = 2` bits, the inlined `grind_check`'s range
checks passing, its tables at `tabs`, no store into its values and the oracle at its windows the
honest ones, the round's values are the words, its challenge and capacity the grind's squeeze, its
claim the round polynomial's value, and its statements hold once the challenge's slot of the local
point holds it. `localRounds_complete`: the `n` rounds compute `localRunF` of the messages the
memory holds, their grinds passing, and hold once the local point holds `localRunF`'s challenges;
round `i`'s `grind_check` reads `localGw`, the permutation's output `1` of its nonce.
-/

namespace LeanVM.Guest.B1.VerifySub.KL

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section


variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- The word a grind's `grind_check` reads: the permutation's output `1` of the nonce `n` on the
sponge `s`. -/
noncomputable def nonceW (s : Fs) (n : E) : E := cellsOfState (s.nonceState n) false ⟨1, by omega⟩

/-- **A grind's permutation's output `1`**, from the `KECCAK` atom on the waiting scalars' and the
nonce's rate cells and the capacity. -/
theorem nonce_out1 {ins : List V} {o : ℕ} {s : Fs} {n : E} (hlen : s.pend.length ≠ rateScalars)
    (hk : (Atom.keccak ins ((List.range 13).map fun k ↦ .n (o + k)) false false).Holds rd σ)
    (hin : ins.map σ = rateOf (s.pend ++ [(n, dsPowNonce)]) ++ s.cap) :
    σ (.n (o + 1)) = nonceW s n := by
  obtain ⟨-, -, hout⟩ := keccak_outs hk
  have hst : s.nonceState n = permOf (ins.map σ) := by
    rw [Fs.nonceState, hin]
    simp only [Fs.absorb, hlen, ↓reduceIte]
    rfl
  rw [nonceW, hst]
  have := hout 1 (by omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range] using this

/-- The grind passing gives `grind_check`'s condition on the permutation's output `1`. -/
theorem nonceW_pow {s : Fs} {bits : ℕ} (hb : bits ≠ 0) {n : E} (hok : s.GrindOk bits n) :
    ((nonceW s n).limb 0).lane.toNat % 2 ^ bits = 0 :=
  (grindOk_iff hb n).mp hok

/-- **A position round, completely.** -/
theorem localRound_complete {cur loc vIn tabs : V} {capV : List V} {i a : ℕ}
    (hg : ∀ s ∈ localRoundT cur loc vIn tabs capV i a, GoodS rd S w σ s)
    (hS : ∀ d off, Atom.load d cur off ∉ S) (htab : tabs.idx < a + 25) {c0 c2 c3 n : E}
    (h0 : LoadHolds rd (σ cur) (4 * i) c0) (h2 : LoadHolds rd (σ cur) (4 * i + 1) c2)
    (h3 : LoadHolds rd (σ cur) (4 * i + 2) c3) (hn : LoadHolds rd (σ cur) (4 * i + 3) n)
    (hok : ((⟨capV.map σ, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve).GrindOk grindBits3 n)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (σ tabs))
    (hSg : ∀ x ∈ S, loadInto (a + 25) (a + 25 + (gcLen 2 - 2)) x = false)
    (hwin : ∀ j ≤ gcW 2, w (a + 25 + j) =
      gcWin 2 (nonceW ((⟨capV.map σ, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve) n) j) :
    σ (.n a) = c0 ∧ σ (.n (a + 3)) = c2 ∧ σ (.n (a + 6)) = c3 ∧ σ (.n (a + 9)) = n ∧
      σ (.n (a + 13)) = nonceW ((⟨capV.map σ, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve) n ∧
      ((⟨capV.map σ, []⟩ : Fs).absorbAll [c0, c2, c3] dsObserve).grindSqueeze grindBits3 n =
        (σ (.n (a + 12)), ⟨(cap5 (a + 20)).map σ, []⟩) ∧
      σ (.n (a + 96)) = polyEval [c0, σ vIn + sumE [c2, c3], c2, c3] (σ (.n (a + 12))) ∧
      ∀ {next : Prop} {kret : List E → Prop}, LoadHolds rd (σ loc) i (σ (.n (a + 12))) → next →
        Stmt.HoldsList C rd σ (localRoundT cur loc vIn tabs capV i a) next kret := by
  have mem : ∀ s, s ∈ localRoundT cur loc vIn tabs capV i a → GoodS rd S w σ s := hg
  unfold localRoundT at mem
  have g0 : ∀ s ∈ fsNextT cur (4 * i) a, GoodS rd S w σ s := fun s hs ↦ mem s
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hs))))))
  have g2 : ∀ s ∈ fsNextT cur (4 * i + 1) (a + 3), GoodS rd S w σ s := fun s hs ↦ mem s
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _ hs))))))
  have g3 : ∀ s ∈ fsNextT cur (4 * i + 2) (a + 6), GoodS rd S w σ s := fun s hs ↦ mem s
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hs)))))
  have gn : ∀ s ∈ fsNonceT cur (4 * i + 3) (a + 9), GoodS rd S w σ s := fun s hs ↦ mem s
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hs))))
  have gk : GoodS rd S w σ (keccakA ([.n (a + 1), .n (a + 2), .n (a + 4), .n (a + 5), .n (a + 7),
      .n (a + 8), .n (a + 10), .n (a + 11)] ++ capV) ((List.range 13).map fun k ↦ .n (a + 12 + k))) :=
    mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_singleton_self _))))
  have ggc : ∀ s ∈ gcInlineT 2 (a + 25) (.n (a + 13)) tabs, GoodS rd S w σ s := fun s hs ↦ mem s
    (List.mem_append_left _ (List.mem_append_right _ hs))
  have gt := fun s hs ↦ mem s (List.mem_append_right _ hs)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at gt
  obtain ⟨-, g89, g90, g91, g92, g93, g94, g95, g96⟩ := gt
  obtain ⟨e0, -, f0⟩ := fsNext_complete (C := C) g0 (hS _ _) h0
  obtain ⟨e2, -, f2⟩ := fsNext_complete (C := C) g2 (hS _ _) h2
  obtain ⟨e3, -, f3⟩ := fsNext_complete (C := C) g3 (hS _ _) h3
  have en : σ (.n (a + 9)) = n := load_val (w := w) (gn _ List.mem_cons_self) (hS _ _) hn
  have pk0 := fsPack_vals_of_good (fun s hs ↦ g0 s (List.mem_cons_of_mem _ hs))
  have pk2 := fsPack_vals_of_good (fun s hs ↦ g2 s (List.mem_cons_of_mem _ hs))
  have pk3 := fsPack_vals_of_good (fun s hs ↦ g3 s (List.mem_cons_of_mem _ hs))
  have pkn := fsPack_vals_of_good (fun s hs ↦ gn s (List.mem_cons_of_mem _ hs))
  have kc := keccakA_complete (show Good rd S w σ (.keccak _ ((List.range 13).map fun k ↦
    .n (a + 12 + k)) false false) from gk)
  rw [← e0, ← e2, ← e3, ← en] at hok hwin
  have hin : ([V.n (a + 1), .n (a + 2), .n (a + 4), .n (a + 5), .n (a + 7), .n (a + 8),
      .n (a + 10), .n (a + 11)] ++ capV).map σ =
      rateOf (((⟨capV.map σ, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3)), σ (.n (a + 6))]
        dsObserve).pend ++ [(σ (.n (a + 9)), dsPowNonce)]) ++
        ((⟨capV.map σ, []⟩ : Fs).absorbAll [σ (.n a), σ (.n (a + 3)), σ (.n (a + 6))]
          dsObserve).cap := by
    show _ = rateOf [(σ (.n a), dsObserve), (σ (.n (a + 3)), dsObserve), (σ (.n (a + 6)), dsObserve),
      (σ (.n (a + 9)), dsPowNonce)] ++ capV.map σ
    rw [rateOf_four, ← fsNext_scalar pk0, ← fsNext_scalar pk2, ← fsNext_scalar pk3,
      ← fsNonce_scalar pkn]
    rfl
  have hcell := nonce_out1 (o := a + 12) (by simp [Fs.absorbAll, Fs.absorb, rateScalars]) kc hin
  have hpow : ((σ (.n (a + 12 + 1))).limb 0).lane.toNat % 2 ^ 2 = 0 := by
    rw [hcell]
    rw [grindBits3_eq] at hok
    exact nonceW_pow (by decide) hok
  have q := grind3_atoms (rd := rd) (a := a) (o := a + 12) (capV := capV) (cap := capV.map σ)
    pk0 pk2 pk3 pkn kc hpow rfl
  simp only [GoodS, Good] at g89 g90 g92 g94 g96
  have e91 := mul_good (by omega) (by omega) g91
  have e93 := mul_good (by omega) (by omega) g93
  have e95 := mul_good (by omega) (by omega) g95
  have ev : σ (.n (a + 96)) = σ (.n a) + σ (.n (a + 12)) * (σ vIn + (1 + σ (.n (a + 12))) *
      (σ (.n (a + 3)) + (1 + σ (.n (a + 12))) * σ (.n (a + 6)))) := by
    rw [g96, e95, g94, e93, g92, e91, g90, g89, word_one]
  refine ⟨e0, e2, e3, en, ?_, ?_, ?_, ?_⟩
  · rw [← e0, ← e2, ← e3, ← en, show a + 13 = a + 12 + 1 by omega, hcell]
  · rw [← e0, ← e2, ← e3, ← en, q.2]
    simp only [cap5, List.map_cons, List.map_nil, Nat.add_assoc, Nat.reduceAdd]
  · rw [ev, ← e0, ← e2, ← e3, local_value]
  · intro next kret hst hnx
    have HG : Stmt.HoldsList C rd σ (gcInlineT 2 (a + 25) (.n (a + 13)) tabs)
        ((Atom.load (.n (a + 12)) loc i).Holds rd σ ∧ (Atom.const (.n (a + 89)) (word 1 0)).Holds rd σ ∧
          (Atom.add (.n (a + 90)) (.n (a + 89)) (.n (a + 12))).Holds rd σ ∧
          (Atom.mul (.n (a + 91)) (.n (a + 90)) (.n (a + 6))).Holds rd σ ∧
          (Atom.add (.n (a + 92)) (.n (a + 3)) (.n (a + 91))).Holds rd σ ∧
          (Atom.mul (.n (a + 93)) (.n (a + 90)) (.n (a + 92))).Holds rd σ ∧
          (Atom.add (.n (a + 94)) vIn (.n (a + 93))).Holds rd σ ∧
          (Atom.mul (.n (a + 95)) (.n (a + 12)) (.n (a + 94))).Holds rd σ ∧
          (Atom.add (.n (a + 96)) (.n a) (.n (a + 95))).Holds rd σ ∧ next) kret :=
      gcInline_holds_of_good (by decide) (show a + 13 < a + 25 by omega) htab ggc hSg hrc ht
        (fun j hj ↦ by rw [show a + 13 = a + 12 + 1 by omega, hcell]; exact hwin j hj)
        (by rw [show a + 13 = a + 12 + 1 by omega]; exact hpow)
        ⟨hst, g89, g90, e91, g92, e93, g94, e95, g96, hnx⟩
    simp only [localRoundT, holdsList_append]
    refine f0 (f2 (f3 ((holds_fsNonceT cur (4 * i + 3) (a + 9) _ kret).2
      ⟨⟨by rw [en]; exact hn, pkn⟩, ?_⟩)))
    simp only [keccakA, Stmt.HoldsList, Stmt.Holds]
    exact ⟨kc, HG⟩

/-- Round `i`'s `grind_check` word on the honest run: the permutation's output `1` of its nonce,
on the sponge the earlier rounds leave. -/
noncomputable def localGw (ms : List (E × E × E × E)) (v : E) (s : Fs) (i : ℕ) : E :=
  nonceW (((localRunF (ms.take i) v s).2).absorbAll [(ms.getD i default).1,
    (ms.getD i default).2.1, (ms.getD i default).2.2.1] dsObserve) (ms.getD i default).2.2.2

theorem localGw_append {ms : List (E × E × E × E)} {m : E × E × E × E} {v : E} {s : Fs} {i : ℕ}
    (hi : i < ms.length) : localGw (ms ++ [m]) v s i = localGw ms v s i := by
  unfold localGw
  rw [List.take_append_of_le_length (by omega), List.getD_eq_getElem?_getD,
    List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]

theorem localGw_last {ms : List (E × E × E × E)} {m : E × E × E × E} {v : E} {s : Fs} :
    localGw (ms ++ [m]) v s ms.length =
      nonceW (((localRunF ms v s).2).absorbAll [m.1, m.2.1, m.2.2.1] dsObserve) m.2.2.2 := by
  unfold localGw
  rw [List.take_left' rfl, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
  simp

theorem readsAt_quad_flat {p : E} {ms : List (E × E × E × E)} {m : E × E × E × E}
    (h : ReadsAt rd p ((ms ++ [m]).flatMap fun m ↦ [m.1, m.2.1, m.2.2.1, m.2.2.2])) :
    ReadsAt rd p (ms.flatMap fun m ↦ [m.1, m.2.1, m.2.2.1, m.2.2.2]) ∧
      LoadHolds rd p (4 * ms.length) m.1 ∧ LoadHolds rd p (4 * ms.length + 1) m.2.1 ∧
      LoadHolds rd p (4 * ms.length + 2) m.2.2.1 ∧ LoadHolds rd p (4 * ms.length + 3) m.2.2.2 := by
  rw [List.flatMap_append, readsAt_append, flatMap_quads_length] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_, ?_, ?_, ?_⟩
  · have := h2 0 (by simp)
    rwa [loadHolds_mul_gen_pow, Nat.add_zero] at this
  · have := h2 1 (by simp)
    rwa [loadHolds_mul_gen_pow] at this
  · have := h2 2 (by simp)
    rwa [loadHolds_mul_gen_pow] at this
  · have := h2 3 (by simp)
    rwa [loadHolds_mul_gen_pow] at this

theorem grindsOk3_split {ms : List (E × E × E × E)} {m : E × E × E × E} {v : E} {s : Fs}
    (h : GrindsOk grindBits3 (grinds3 (ms ++ [m])) s) :
    GrindsOk grindBits3 (grinds3 ms) s ∧
      ((localRunF ms v s).2.absorbAll [m.1, m.2.1, m.2.2.1] dsObserve).GrindOk grindBits3 m.2.2.2 := by
  induction ms generalizing v s with
  | nil => exact ⟨trivial, h.1⟩
  | cons d ms ih =>
    obtain ⟨d0, d2, d3, dn⟩ := d
    obtain ⟨h0, hr⟩ := h
    exact ⟨⟨h0, (ih (v := polyEval [d0, v + sumE [d2, d3], d2, d3]
      ((s.absorbAll [d0, d2, d3] dsObserve).grindSqueeze grindBits3 dn).1) hr).1⟩,
      (ih hr).2⟩

/-- **The position rounds, completely.** -/
theorem localRounds_complete {cur loc vIn tabs : V} {capV : List V} {a0 : ℕ}
    (hS : ∀ d off, Atom.load d cur off ∉ S) (htab : tabs.idx < a0)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (σ tabs)) :
    ∀ (n : ℕ) (msgs : List (E × E × E × E)), msgs.length = n → 1 ≤ n →
      (∀ s ∈ localRoundsT cur loc vIn tabs capV a0 n, GoodS rd S w σ s) →
      ReadsAt rd (σ cur) (msgs.flatMap fun m ↦ [m.1, m.2.1, m.2.2.1, m.2.2.2]) →
      GrindsOk grindBits3 (grinds3 msgs) ⟨capV.map σ, []⟩ →
      (∀ x ∈ S, ∀ i < n, loadInto (a0 + 97 * i + 25) (a0 + 97 * i + 25 + (gcLen 2 - 2)) x = false) →
      (∀ i < n, ∀ j ≤ gcW 2, w (a0 + 97 * i + 25 + j) =
        gcWin 2 (localGw msgs (σ vIn) ⟨capV.map σ, []⟩ i) j) →
      (∀ i < n, σ (.n (a0 + 97 * i + 13)) = localGw msgs (σ vIn) ⟨capV.map σ, []⟩ i) ∧
      (localRunF msgs (σ vIn) ⟨capV.map σ, []⟩).1.2 = σ (.n (a0 + 97 * (n - 1) + 96)) ∧
      (localRunF msgs (σ vIn) ⟨capV.map σ, []⟩).2 =
        ⟨(localRoundsT.capV' (a0 + 97 * (n - 1) + 20)).map σ, []⟩ ∧
      ∀ {next : Prop} {kret : List E → Prop},
        ReadsAt rd (σ loc) (localRunF msgs (σ vIn) ⟨capV.map σ, []⟩).1.1 → next →
        Stmt.HoldsList C rd σ (localRoundsT cur loc vIn tabs capV a0 n) next kret
  | 0, _, _, h, _, _, _, _, _ => absurd h (by omega)
  | n + 1, msgs, hl, _, hg, hr, hgr, hSg, hwin => by
    obtain ⟨ms, m, rfl⟩ : ∃ ms m, msgs = ms ++ [m] := by
      refine ⟨msgs.dropLast, msgs.getLast (by rintro rfl; simp at hl), ?_⟩
      exact (List.dropLast_append_getLast _).symm
    have hl' : ms.length = n := by simpa using hl
    obtain ⟨hr0, l0, l2, l3, ln⟩ := readsAt_quad_flat hr
    rw [hl'] at l0 l2 l3 ln
    obtain ⟨hgr0, hgrm⟩ := grindsOk3_split (v := σ vIn) hgr
    rw [localRoundsT_succ] at hg
    have hgP := fun s hs ↦ hg s (List.mem_append_left _ hs)
    have hgR := fun s hs ↦ hg s (List.mem_append_right _ hs)
    -- the earlier rounds' run, as the round's input
    have pre : ∃ (vI : V) (cV : List V),
        (∀ i < n, σ (.n (a0 + 97 * i + 13)) = localGw ms (σ vIn) ⟨capV.map σ, []⟩ i) ∧
        (localRunF ms (σ vIn) ⟨capV.map σ, []⟩).1.2 = σ vI ∧
        (localRunF ms (σ vIn) ⟨capV.map σ, []⟩).2 = ⟨cV.map σ, []⟩ ∧
        (if n = 0 then vIn else .n (a0 + 97 * (n - 1) + 96)) = vI ∧
        (if n = 0 then capV else localRoundsT.capV' (a0 + 97 * (n - 1) + 20)) = cV ∧
        ∀ {next : Prop} {kret : List E → Prop},
          ReadsAt rd (σ loc) (localRunF ms (σ vIn) ⟨capV.map σ, []⟩).1.1 → next →
          Stmt.HoldsList C rd σ (localRoundsT cur loc vIn tabs capV a0 n) next kret := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain rfl : ms = [] := List.eq_nil_of_length_eq_zero hl'
        refine ⟨vIn, capV, fun i hi ↦ absurd hi (by omega), rfl, rfl, rfl, rfl, fun _ hn ↦ ?_⟩
        simp only [localRoundsT, List.range_zero, List.map_nil, List.flatten_nil, Stmt.HoldsList]
        exact hn
      · obtain ⟨hgw, hv, hc, hh⟩ := localRounds_complete hS htab hrc ht n ms hl' hn hgP hr0 hgr0
          (fun x hx i hi ↦ hSg x hx i (by omega))
          (fun i hi j hj ↦ by rw [hwin i (by omega) j hj, localGw_append (by omega)])
        have hn0 : n ≠ 0 := by omega
        exact ⟨_, _, hgw, hv, hc, by simp [hn0], by simp [hn0], hh⟩
    obtain ⟨vI, cV, hgw, hv, hc, evI, ecV, hh⟩ := pre
    rw [evI, ecV] at hgR
    rw [hc] at hgrm
    obtain ⟨-, -, -, -, e13, hsq, e96, hround⟩ :=
      localRound_complete (C := C) (cur := cur) (loc := loc) hgR hS (by omega) l0 l2 l3 ln hgrm hrc
        ht (fun x hx ↦ hSg x hx n (by omega)) (fun j hj ↦ by
          rw [hwin n (by omega) j hj, ← hl', localGw_last, hc])
    refine ⟨fun i hi ↦ ?_, ?_, ?_, fun {next kret} hloc hn ↦ ?_⟩
    · rcases (show i < n ∨ i = n by omega) with hi | rfl
      · rw [hgw i hi, localGw_append (by omega)]
      · rw [e13, ← hl', localGw_last, hc]
    · rw [localRunF_snoc, hv, hc, show a0 + 97 * (n + 1 - 1) + 96 = a0 + 97 * n + 96 by omega, e96]
      simp only
      rw [hsq]
    · rw [localRunF_snoc, hc]
      simp only
      rw [hsq]
      simp only [show n + 1 - 1 = n by omega, localRoundsT.capV', cap5]
    · rw [localRunF_snoc, hc, readsAt_append, localRunF_length, hl'] at hloc
      obtain ⟨hloc0, hloc1⟩ := hloc
      rw [localRoundsT_succ, evI, ecV, holdsList_append]
      refine hh hloc0 (hround ?_ hn)
      have := hloc1 0 (by simp)
      rw [loadHolds_mul_gen_pow, Nat.add_zero] at this
      simp only [List.getElem_cons_zero] at this
      rw [hsq] at this
      exact this

end
end LeanVM.Guest.B1.VerifySub.KL
