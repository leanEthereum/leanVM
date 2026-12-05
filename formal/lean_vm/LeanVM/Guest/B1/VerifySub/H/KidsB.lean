/-
  LeanVM.Guest.B1.VerifySub.H.KidsB

  `verify_sub`'s callees but the tables, the Keccak reduction, the opening and the terminal,
  placed within their bounds, on an honest child's words.
-/

module

public import LeanVM.Guest.B1.VerifySub.H.Runs
public import LeanVM.Guest.B1.VerifySub.BoundsB
public import LeanVM.Guest.B1.Bits.GrindPlaced
public import LeanVM.Guest.B1.Bits.BusGrindPlaced
public import LeanVM.Guest.B1.Fs.SqueezePoint
public import LeanVM.Guest.B1.Fs.MessageComplete
public import LeanVM.Guest.B1.Bits.Log2PlacedAll
public import LeanVM.Guest.B1.Ring.CompleteB
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.B1.Bits.GPower
public import LeanVM.Guest.B1.Fwd.PureIn
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Fs.LeafPlaced
public import LeanVM.Guest.B1.Gkr.VbgWords
public import LeanVM.Guest.B1.Gkr.VbgAt
public import LeanVM.Guest.B1.Gkr.VbgBound
public import LeanVM.Guest.Memory.LoopPre
public import LeanVM.Guest.B1.Tables.FlatLiftT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_bus_gkr»
public import LeanVM.Guest.B1.Gkr.VbgMem

/-!
# The plain callees, bounded

`winTabs_vsExp`: the caller's exponent tables (`vsExpLin`) hold the window table. The callees,
each `CompleteAtB` within its `vsBsWith` entry: `g_power_of_word` (`vs_gpw_completeAtB`), a
`bus_grind_check` arm,
`squeeze_point_from` (`spf_kidB`), `opening_message__L1_L1` (`om_kidB`); on an honest child's
segments, `verify_bus_gkr` (`vbg_kidB`).
-/

/-!
# `verify_bus_gkr`'s callees, within their words

`verify_bus_gkr_completeAtTB`: `verify_bus_gkr` placed within `vbgBound`: its frame, its buffers,
the radix-four layers' tree (`gkr_layers__L{o}` at `n_four = g^n`, `n ≤ 3`, `rem_g = g^r`,
`r < 4`: at most `KL` words), `verify_bus_gkr_loop0`'s words (`depth · K8` and its run's phantom
frame), and the frames of its conditional calls (`flat_completeAtOutTB`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ}

/-- `verify_bus_gkr`'s frames: the dispatch to `gkr_layers__L{o}`, then
`verify_bus_gkr_loop0`'s. -/
theorem vbg_flatCalls (σ : Val) : flatCalls vbgPre σ =
    [⟨[glcLsN 0, glcLsN 1].getD (logG (σ (.n (val% «verify_bus_gkr» "odd_g")))) 0, [.n (val% «verify_bus_gkr» "layers"), .n (val% «verify_bus_gkr» "rounds"), .n (val% «verify_bus_gkr» "gkr_pts"), .n (val% «verify_bus_gkr» "n_four"), .n (val% «verify_bus_gkr» "rem_g"),
        .n (val% «verify_bus_gkr» "start_g"), .n (val% «verify_bus_gkr» "g_bus_mu"), .n (val% «verify_bus_gkr» "tabs"), .n (val% «verify_bus_gkr» "stream")], [.n (val% «verify_bus_gkr» "done")], true⟩,
      ⟨fn_idx% «verify_bus_gkr_loop0», [.n (val% «verify_bus_gkr» "s36#2"), .n (val% «verify_bus_gkr» "g_bus_mu"), .n (val% «verify_bus_gkr» "zeta"), .n (val% «verify_bus_gkr» "final_point_row")], [],
          decide (σ (.n (val% «verify_bus_gkr» "s36#1")) ≠ 0)⟩] := by
  unfold flatCalls
  rw [vbgPre_eq']
  rfl

variable {cert : FnId → V → ℕ}

/-- **`verify_bus_gkr` is complete, placed, within `vbgBound` words**, given the
words of the radix-four layers' trees (`gkr_layers__L{o}` at `n_four = g^n`, `n ≤ 3`,
`rem_g = g^r`, `r < 4`: `KL`) and of `verify_bus_gkr_loop0`'s runs (linear in their ends'
exponents, `K8`, and their phantom frame once), on every reader. -/
theorem verify_bus_gkr_completeAtTB {κ depth : ℕ} (hd2 : 2 ≤ depth) (hd : depth ≤ 32)
    (hκ : 6 ≤ κ) {cap0 xs : List E} {r : E × List E × List E} {cap' : List E}
    (hrun : RunsTo (gkrPhase depth) ⟨cap0, []⟩ xs r ⟨cap', []⟩)
    (hc : ∃ sp, (⟨cap0, []⟩ : Fs).Carries sp) (tabs stream : E) (ec ez : ℕ) {KL K8 : ℕ}
    (hL : ∀ o < 2, TotalLeOn coreProgram fs (glcLsN o)
      (fun a ↦ ∃ n ≤ 3, ∃ r < 4, a.getD 3 0 = gen ^ n ∧ a.getD 4 0 = gen ^ r) (fun _ ↦ KL))
    (h8 : TotalLeOn coreProgram fs fn_idx% «verify_bus_gkr_loop0» LoopPre
      (fun a ↦ logG (a.getD 1 0) * K8 + fs fn_idx% «verify_bus_gkr_loop0»)) :
    CompleteAtDTB fs cert κ fn_idx% «verify_bus_gkr» [(ec, xs), (ez, r.2.1)]
      (cap0 ++ [ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs, stream])
      (VbgOut cap' (ofK (addressOfIndex ec) * gen ^ xs.length) r.2.2) (fun _ ↦ True)
      (vbgBound fs KL K8 depth) := by
  have hcl : cap0.length = 5 := by
    obtain ⟨sp, hsp⟩ := hc
    have hsc : capOf sp.state = cap0 := hsp.1
    rw [← hsc]; simp [capOf]
  have hvals : vbgValsW depth cap0 xs = r.2.2 := by
    obtain ⟨-, -, -, -, -, -, hr, -⟩ := gk_walk hrun hc
    rw [hr]; rfl
  obtain ⟨hown, hbufs, hfacts⟩ := vbg_lift_facts (fs := fs) hd2 hd hκ hrun hc tabs stream ec ez
  refine (flat_completeAtOutTB (cert := cert) vbgFlat [(ec, xs), (ez, r.2.1)] _
    (fun fp ↦ cap' ++ [ofK (addressOfIndex ec) * gen ^ xs.length,
      ofK (addressOfIndex (vbgEV fs depth fp))]) _
    (by simp [vbgFlat, hcl]) (vbgSizes depth)
    (fun _ ↦ vbgOwnW depth cap0 xs (ofK (addressOfIndex ec))) hown
    (fun fp ↦ ⟨vbgEV fs depth fp, rfl, by
      rw [show fp + fs vbgFlat.name = fp + fs fn_idx% «verify_bus_gkr» from rfl, vbg_bufL, ← hvals]
      simp⟩)
    (fun fp ↦ vbgW (ofK (addressOfIndex (vbgEL fs fp))) (ofK (addressOfIndex (vbgES fs depth fp)))
      (ofK (addressOfIndex (vbgER fs depth fp))) (ofK (addressOfIndex (vbgEP fs depth fp)))
      (ofK (addressOfIndex (vbgEO fs depth fp))) (ofK (addressOfIndex (vbgEB fs depth fp)))
      (ofK (addressOfIndex (vbgEM fs depth fp))) (ofK (addressOfIndex (vbgEV fs depth fp))))
    (vbgBufs fs depth xs ec) hbufs (fun fp rd hlow hL ↦ (hfacts fp rd hlow hL).1)
    (fun _ ↦ True) [fun _ ↦ True, fun _ ↦ True] (fun _ _ _ _ ↦ trivial)
    (by show (vbgPre.filter callB).length ≤ 2; decide +kernel)
    (fun _ _ _ _ i _ _ _ _ _ _ _ _ ↦ by rcases i with _ | _ | _ <;> trivial)
    [KL, depth * K8 + fs fn_idx% «verify_bus_gkr_loop0»] _
    (fun fp rd hlow hLm i c hci ht rd' hlow' hL' t rr hn hv hb ↦ ?_)
    (fun σ ↦ callsBound_le vbgPre σ _)).mono le_rfl (fun _ _ ↦ trivial)
  obtain ⟨-, hV, -⟩ := hfacts fp rd hlow hLm
  have hV' : VbgVals (vbgFlat.σ rd (vbgW (ofK (addressOfIndex (vbgEL fs fp)))
      (ofK (addressOfIndex (vbgES fs depth fp))) (ofK (addressOfIndex (vbgER fs depth fp)))
      (ofK (addressOfIndex (vbgEP fs depth fp))) (ofK (addressOfIndex (vbgEO fs depth fp)))
      (ofK (addressOfIndex (vbgEB fs depth fp))) (ofK (addressOfIndex (vbgEM fs depth fp)))
      (ofK (addressOfIndex (vbgEV fs depth fp))))
      (cap0 ++ [ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs, stream]))
      depth (vbgEL fs fp) (vbgER fs depth fp) (vbgEP fs depth fp) tabs stream := hV
  obtain ⟨v167, v400, v402, v169, v426, v6, v16, v17, v18, v8, v9, v425⟩ := hV'
  have hc' := hci
  rw [show vbgFlat.pre = vbgPre from rfl, vbg_flatCalls] at hc'
  rcases i with _ | _ | i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc'
    subst hc'
    have hf : [glcLsN 0, glcLsN 1].getD (logG (gen ^ (depth % 2))) 0 = glcLsN (depth % 2) := by
      rw [gen_pow_eq_ofK, logG_spec (by omega)]
      rcases Nat.mod_two_eq_zero_or_one depth with h0 | h0 <;> simp [h0]
    simp only [v167, hf] at hn
    simp only [List.map_cons, List.map_nil] at hv
    rw [v400, v402] at hv
    exact hL (depth % 2) (by omega) rd' t _ rr hn ⟨(depth - 1) / 8, by omega,
      (depth - 1) / 2 % 4, by omega, by simp, by simp⟩ hv hb
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hc'
    subst hc'
    simp only [List.map_cons, List.map_nil] at hv
    rw [v426, v6] at hv
    have hb' := h8 rd' t _ rr hn (loopPre_gen (by omega) (by omega) _) hv hb
    simp only [List.getD_cons_succ, List.getD_cons_zero, gen_pow_eq_ofK,
      logG_spec (show depth < 2 ^ 64 - 1 by omega)] at hb'
    simpa using hb'
  · simp at hc'

end
end LeanVM.Guest.B1.Tables

/-!
# `squeeze_point_from`, placed

A leaf (`spf_leafLoads`, a kernel check) loading only the `n` coordinates at `point` (`spfLoads`),
which its meaning fixes (`spf_pin`): `completeRelB_of_leaf` with `squeeze_point_from_holds`, on the
meaning itself (`MeaningSqueezePointFrom n`): `squeeze_point_from_completeB_of`, within any bound
of its trees.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- `squeeze_point_from__L{n}`'s loads: the `n` coordinates at `point` (argument 6). -/
def spfLoads (n : ℕ) : List (ℕ × ℕ) := [(6, n)]

theorem spf_leafLoads : (spfDeployed.all fun n => leafSpecB (spfName n) (spfLoads n)) = true := by
  decide +kernel

theorem spf_leafSpecOk : ∀ n ∈ spfDeployed, LeafSpecOk (spfName n) (spfLoads n) := fun n hn =>
  leafSpecOk_of (List.all_eq_true.mp spf_leafLoads n hn)

theorem spf_squeezeN_length : ∀ (m : ℕ) (s : Fs), (s.squeezeN m).1.length = m
  | 0, _ => rfl
  | m + 1, s => by simp only [Fs.squeezeN, List.length_cons, spf_squeezeN_length m]

/-- The meaning fixes the words at `point`. -/
theorem spf_pin (n : ℕ) : ∀ args rets, ∀ q ∈ spfLoads n, ∀ t < q.2, ∃ w, ∀ rd,
    MeaningSqueezePointFrom n rd args rets → LoadHolds rd (args.getD q.1 0) t w := by
  intro args rets q hq t ht
  simp only [spfLoads, List.mem_singleton] at hq
  subst hq
  by_cases hex : ∃ rd, MeaningSqueezePointFrom n rd args rets
  · obtain ⟨rd0, h0⟩ := hex
    obtain ⟨f0, f1, f2, f3, f4, first, point, rfl⟩ : ∃ f0 f1 f2 f3 f4 first point,
        args = [f0, f1, f2, f3, f4, first, point] := by
      match args, h0 with
      | [a, b, c, d, e, g, k], _ => exact ⟨a, b, c, d, e, g, k, rfl⟩
    have hl : t < (first :: ((⟨[f0, f1, f2, f3, f4], []⟩ : Fs).squeezeN (n - 1)).1).length := by
      simp only [List.length_cons, spf_squeezeN_length]
      simp only at ht
      omega
    exact ⟨_, fun rd h => h.1 t hl⟩
  · exact ⟨0, fun rd h => absurd ⟨rd, h⟩ hex⟩

/-- **`squeeze_point_from__L{n}`, placed, within any bound on its trees.** -/
theorem squeeze_point_from_completeB_of {n : ℕ} (hn : n ∈ spfDeployed) (κ : ℕ) {B : ℕ}
    (hT : TotalLe coreProgram fs (spfName n) fun _ => B) :
    CompleteRelB fs cert κ (spfName n) (MeaningSqueezePointFrom n) B :=
  completeRelB_of_leaf (spf_leafSpecOk n hn) (squeeze_point_from_holds n hn) (fun _ _ _ h => h)
    (spf_pin n) κ hT

end
end LeanVM.Guest.B1

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`verify_bus_gkr` is complete, placed, within `vbgMax`**, at a depth `2 ≤ depth < 32`, given its words facts. -/
theorem verify_bus_gkr_completeAtW {κ depth : ℕ} (hd2 : 2 ≤ depth) (hd : depth < 32)
    (hκ : 6 ≤ κ) {cap0 xs : List E} {r : E × List E × List E} {cap' : List E}
    (hrun : RunsTo (gkrPhase depth) ⟨cap0, []⟩ xs r ⟨cap', []⟩)
    (hc : ∃ sp, (⟨cap0, []⟩ : Fs).Carries sp) (tabs stream : E) (ec ez : ℕ) (W : VbgWords fs) :
    CompleteAtB fs cert κ fn_idx% «verify_bus_gkr» [(ec, xs), (ez, r.2.1)]
      (cap0 ++ [ofK (addressOfIndex ec), gen ^ depth, ofK (addressOfIndex ez), tabs, stream])
      (VbgOut cap' (ofK (addressOfIndex ec) * gen ^ xs.length) r.2.2) (vbgMax fs W) :=
  (verify_bus_gkr_completeAtTB hd2 hd.le hκ hrun hc tabs stream ec ez W.hL W.h8).toCompleteAtB.mono le_rfl
    (vbgBound_le_vbgMax W hd)

end
end LeanVM.Guest.B1.Tables

/-!
# `opening_message`, placed

A leaf (`om_leafSpec`, a kernel check) loading the `n + nonce` words at the cursor and the `n` at
`out` (`omSpec`). Its meaning leaves the words free, so its precondition names them: `omPre n nonce
ws`, the stream words `ws` (the nonce last when `nonce = 1`) at the cursor, their first `n` at
`out`, and the meaning, which fixes every word the leaf loads (`om_pin`), as `completeRelB_of_leaf`
asks.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- `opening_message__L{n}_L{nonce}`'s loads: `n + nonce` words at the cursor (argument 5), `n` at
`out` (argument 6). -/
def omSpec (n nonce : ℕ) : List (ℕ × ℕ) := [(5, n + nonce), (6, n)]

/-- What `opening_message__L{n}_L{nonce}`'s completeness asks of its call: the stream words `ws`
(`n` words, then the nonce when `nonce = 1`) at the cursor, the first `n` at `out`, and its
meaning. -/
def omPre (n nonce : ℕ) (ws : List E) (rd : Reader) (args rets : List E) : Prop :=
  ws.length = n + nonce ∧ ReadsAt rd (args.getD 5 0) ws ∧ ReadsAt rd (args.getD 6 0) (ws.take n) ∧
    MeaningOpeningMessage n nonce rd args rets

theorem om_leafSpec : (omDeployed.all fun p => leafSpecB (omName p) (omSpec p.1 p.2)) = true := by
  decide +kernel

theorem om_leafSpecOk : ∀ p ∈ omDeployed, LeafSpecOk (omName p) (omSpec p.1 p.2) := fun p hp =>
  leafSpecOk_of (List.all_eq_true.mp om_leafSpec p hp)

/-- The precondition fixes the words the message loads. -/
theorem om_pin (n nonce : ℕ) (ws : List E) : ∀ args rets, ∀ q ∈ omSpec n nonce, ∀ t < q.2, ∃ w,
    ∀ rd, omPre n nonce ws rd args rets → LoadHolds rd (args.getD q.1 0) t w := by
  intro args rets q hq t ht
  by_cases hl : ws.length = n + nonce
  · simp only [omSpec, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have ht' : t < ws.length := by rw [hl]; exact ht
      exact ⟨_, fun rd h => h.2.1 t ht'⟩
    · have ht' : t < (ws.take n).length := by
        simp only [List.length_take]
        simp only at ht
        omega
      exact ⟨_, fun rd h => h.2.2.1 t ht'⟩
  · exact ⟨0, fun rd h => absurd h.1 hl⟩

end
end LeanVM.Guest.B1

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The exponent tables hold the window table.** -/
theorem winTabs_vsExp {rd : Reader} {sqE : ℕ} (h : Main.MemL rd (vsExpLin sqE)) :
    WinTabs rd (ptr sqE * gen ^ winTabAt) := by
  have hr : ∀ o < 3052, LoadHolds rd (ptr sqE) o (expTabWord o) := by
    intro o ho
    have := h _ List.mem_cons_self o (by rw [length_expTabAllWords]; exact ho)
    simpa [expTabAllWords] using this
  have hw := ((expTabAll_iff rd _).2 hr).2.1
  exact fun n hn ↦ (loadHolds_mul_gen_pow rd _ _ _ _).2 (hw n hn)

theorem vs_gpw_pure : coreProgram.PureIn [fn_idx% «g_power_of_word»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- **`g_power_of_word`, placed, within its words.** -/
theorem vs_gpw_completeAtB (κ : ℕ) (Lin : Main.Layout) {n : ℕ} (hn : n < 2 ^ 6) {Bg : ℕ}
    (hg : TotalLe coreProgram fs fn_idx% «g_power_of_word» fun _ ↦ Bg) :
    CompleteAtB fs cert κ fn_idx% «g_power_of_word» Lin [eOfNat n] (Returns [gen ^ n]) Bg :=
  completeAt_of_rel_pureB (B := fun _ ↦ Bg) vs_gpw_pure (List.mem_singleton_self _)
    (fun rd _ ↦ (g_power_of_word_holds rd [eOfNat n] [gen ^ n]).2
      (show ∃ m < 2 ^ 6, eOfNat n = eOfNat m ∧ [gen ^ n] = [gen ^ m] from ⟨n, hn, rfl, rfl⟩)) κ hg

theorem le_busGrindMax {d : ℕ} (hd : d < 14) : fs (busGrindName d) ≤ busGrindMax fs :=
  le_lmax (List.mem_map.2 ⟨d, List.mem_range.2 hd, rfl⟩)

/-- **`squeeze_point_from__L{n}`** from a permutation's challenge and capacity. -/
theorem spf_kidB {n : ℕ} (hn : n ∈ spfDeployed) (κ : ℕ) {B : ℕ}
    (hT : TotalLe coreProgram fs (spfName n) fun _ ↦ B) (S0 : KeccakState) (b : ℕ) :
    CompleteAtB fs cert κ (spfName n)
      [(b, challengeOf S0 :: ((⟨capOf S0, []⟩ : Fs).squeezeN (n - 1)).1)]
      (capOf S0 ++ [challengeOf S0, ptr b])
      (Returns ((⟨capOf S0, []⟩ : Fs).squeezeN (n - 1)).2.cap) B :=
  squeeze_point_from_completeB_of hn κ hT _ _ _ fun _ _ hL ↦ ⟨hL (b, _) List.mem_cons_self, rfl⟩

/-- **`opening_message__L1_L1`**: one value, then the nonce, at the cursor `b + 11`; the value
stored at `o`. -/
theorem om_kidB (κ : ℕ) {B : ℕ} (hT : TotalLe coreProgram fs fn_idx% «opening_message__L1_L1» fun _ ↦ B)
    (cap : List E) (hcap : cap.length = 5) (v nn : E) (b o : ℕ) :
    CompleteAtB fs cert κ fn_idx% «opening_message__L1_L1» [(b + 11, [v, nn]), (o, [v])]
      (cap ++ [ptr b * gen ^ 11, ptr o])
      (Returns ([cellsOfState (omState cap [v] (some nn)) false 0,
        cellsOfState (omState cap [v] (some nn)) false 1] ++ capOf (omState cap [v] (some nn)) ++
        [ptr b * gen ^ 11 * gen ^ 2])) B := by
  match cap, hcap with
  | [f0, f1, f2, f3, f4], _ =>
  refine completeRelB_of_leaf (om_leafSpecOk (1, 1) (by simp [omDeployed]))
    (opening_message_holds (1, 1) (by simp [omDeployed])) (fun _ _ _ h ↦ h.2.2.2)
    (om_pin 1 1 [v, nn]) κ hT _ _ _ fun rd _ hL ↦ ?_
  have hc : ReadsAt rd (ptr b * gen ^ 11) [v, nn] := by
    rw [ofK_addr_mul_gen_pow]; exact hL (_, _) List.mem_cons_self
  have ho : ReadsAt rd (ptr o) [v] := hL (_, _) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hc1 : ReadsAt rd (ptr b * gen ^ 11) [v] := fun k hk ↦ by
    obtain rfl : k = 0 := by simpa using hk
    exact hc 0 (by simp)
  exact ⟨rfl, hc, ho, [v], rfl, hc1, ho, nn, fun _ ↦ hc 1 (by simp), rfl⟩

namespace ChildSegs

variable {bytecode : List K} {iv : Digest256} {c : Child} (S : ChildSegs bytecode iv c)

/-- **`verify_bus_gkr` on an honest child, within `vbgMax`.** -/
theorem vbg_kidB (hbl : bytecode.length = 2 ^ 23) {κ : ℕ} (hκ : 6 ≤ κ) (W : VsWordsOs fs)
    (bs : List ℕ) (sqE : ℕ) :
    CompleteAtB fs cert κ fn_idx% «verify_bus_gkr» [(cG bs, S.xsG), (vb bs 5, S.rG.2.1)]
      (S.s3.cap ++ [ptr (cG bs), gen ^ S.d, ptr (vb bs 5), ptr sqE * gen ^ winTabAt,
        ptr (vb bs 1)])
      (Tables.VbgOut S.s4.cap (ptr (cG bs) * gen ^ S.xsG.length) S.rG.2.2)
      (Tables.vbgMax fs W.vbg) := by
  have hd := S.d_bounds hbl
  obtain ⟨h3, h4, -⟩ := S.gkr_inv hbl
  have hrun : RunsTo (Tables.gkrPhase S.d) ⟨S.s3.cap, []⟩ S.xsG S.rG ⟨S.s4.cap, []⟩ := by
    rw [← h3, ← h4]; exact S.runG
  have hc : ∃ sp, (⟨S.s3.cap, []⟩ : Fs).Carries sp := by rw [← h3]; exact S.c3
  exact Tables.verify_bus_gkr_completeAtW (by omega) (by omega) hκ hrun hc
    (ptr sqE * gen ^ winTabAt) (ptr (vb bs 1)) (cG bs) (vb bs 5) W.vbg

end ChildSegs

end
end LeanVM.Guest.B1.VerifySub
