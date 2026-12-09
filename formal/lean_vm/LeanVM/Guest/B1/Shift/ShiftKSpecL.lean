/-
  LeanVM.Guest.B1.Shift.ShiftKSpecL

  The shift sumcheck's rounds, re-chosen, decorated over a heap holding the Spec's states at the round records.
-/

module

public import LeanVM.Guest.B1.Tables.VtKSpec
public import LeanVM.Guest.B1.Shift.Complete
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.B1.Tables.Kids.Loop9
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.KernelLit
import LeanVM.KernelRfl
import LeanVM.Guest.Bridge.Pair

/-!
# The shift sumcheck's rounds over a heap

Round `j`'s `shift_round` loads record `j`'s token at `R·g^(6j)` (`recCell R (6j)`), runs `opening_tail_round` on it
and stores the returned token into record `j + 1`. On a heap whose record cells hold the Spec's states (`vshSt`),
each round is decorated, its tail round re-chosen at its second cell (`otr_kid_kspec`).

* `vshSt`: the sponge's state after `j` rounds; `vsh_tStep`, `vsh_rStep`: a round's state and challenge are the tail
  round's on it.
* `sr_kspec`: `shift_round`'s tree, re-chosen, decorated on round `j`'s memory.
* `vl_kspec`: `verify_shift_loop0`'s tree from round `j` on, re-chosen, decorated.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Tables (recCell recCell_gen_pow otr_kid_kspec path_atoms_all)

@[expose] public section

/-! ## The Spec's states -/

theorem squeezeN_pend : ∀ (n : ℕ) (s : Fs), (s.squeezeN (n + 1)).2.pend = []
  | 0, s => by simp only [Fs.squeezeN, Fs.squeeze]
  | n + 1, s => by rw [Fs.squeezeN]; exact squeezeN_pend n s.squeeze.2

theorem fs_eta_pend {s : Fs} (h : s.pend = []) : s = ⟨s.state, []⟩ := by
  cases s
  simp_all

/-- **The sponge's state after `j` rounds.** -/
noncomputable def vshSt (S : KeccakState) (xs out input prev : List E) (j : ℕ) : KeccakState :=
  (vshRun S xs out input prev j).2.2.state

variable {S : KeccakState} {xs out input prev : List E}

/-- After a round nothing waits. -/
theorem vshRun_zero : vshRun S xs out input prev 0 = ([], vshClaimOf (vshRs S) out input prev, vshSw S) := by
  simp [vshRun, vshMs, VerifySub.plainRun]

theorem vshSt_zero : vshSt S xs out input prev 0 = (vshSw S).state := by rw [vshSt, vshRun_zero]

/-- After a round nothing waits. -/
theorem vshRun_eta (j : ℕ) : (vshRun S xs out input prev j).2.2 = ⟨vshSt S xs out input prev j, []⟩ := by
  cases j with
  | zero =>
    have h : (vshSw S).pend = [] := by
      rw [vshSw, show shiftWordBits = 6 + 1 from by decide]; exact squeezeN_pend 6 _
    rw [vshSt, vshRun_zero]
    exact fs_eta_pend h
  | succ j => rw [vshSt, vshRun_succ]; rfl

theorem vsh_tStep (j : ℕ) : vshSt S xs out input prev (j + 1) =
    (otrS (vshSt S xs out input prev j) (xs.getD (2 * j) 0) (xs.getD (2 * j + 1) 0)).squeeze.2.state := by
  rw [vshSt, vshRun_succ]
  dsimp only
  rw [vshRun_eta]
  rfl

theorem vsh_rStep (j : ℕ) : vshR S xs out input prev j =
    (otrS (vshSt S xs out input prev j) (xs.getD (2 * j) 0) (xs.getD (2 * j + 1) 0)).squeeze.1 := by
  rw [vshR, vshRun_eta]
  rfl

/-! ## `shift_round` -/

/-- A decoration at every pair of states. -/
theorem kspec_all_of_true {P : Core.Program} {tk : FnId → V → Bool} {H : K → KeccakState} {t : Memory.Tree}
    (h : ∃ d, ∀ ins outs, (fun _ _ => True : (ℕ → KeccakState) → (ℕ → KeccakState) → Prop) ins outs →
      t.KSpec P tk H d ins outs) : ∃ d, ∀ ins outs, t.KSpec P tk H d ins outs :=
  let ⟨d, hd⟩ := h
  ⟨d, fun ins outs => hd ins outs trivial⟩

theorem find_sr : coreProgram.find? fn_idx% «shift_round» = some fn% «shift_round» :=
  coreProgram_find?_at (j := idx% «shift_round») rfl

/-- `shift_round`'s statements before its `ret`. -/
noncomputable def srPre : List Stmt := (fn% «shift_round»).body.dropLast

theorem sr_body : (fn% «shift_round»).body = srPre ⧺ [.ret []] := by kernel_rfl

theorem sr_params : (fn% «shift_round»).params = [.n 0, .n 1, .n 2, .n 3, .n 4] := by decide +kernel

theorem sr_flat : srPre.all Stmt.flat = true := by decide +kernel

theorem sr_noDisp : srPre.all Tables.noDispB = true := by decide +kernel

theorem sr_calls : srPre.filterMap Main.Stmt.callS =
    [(none, fn_idx% «opening_tail_round», [.n 5, .n 6, .n 7, .n 4], [.n 8, .n 9, .n 10, .n 11])] := by
  decide +kernel

/-- The atoms of `shift_round` its decoration reads. -/
def srAtoms : List Atom :=
  [.load (.n 5) (.n 0) 0, .load (.n 6) (.n 0) 1, .mul (.n 33) (.n 2) (.n 3), .load (.n 11) (.n 33) 0]

theorem sr_spine : ∀ a ∈ srAtoms, a ∈ Bridge.spine (fn% «shift_round»).body := by decide +kernel

theorem sr_not_keccak : fn_idx% «shift_round» ∉ keccakFns := by decide +kernel

/-- No parameter of `shift_round` is a token value. -/
theorem sr_params_tok : ∀ p ∈ (fn% «shift_round»).params, guestTk fn_idx% «shift_round» p = false := by
  decide +kernel

/-- Its copies copy no token; its token loads are the record's two. -/
theorem sr_atoms_tok : (B2C.lAtoms (fn% «shift_round»).body).all (fun a => match a with
    | .copy x _ => !guestTk fn_idx% «shift_round» x
    | .load x p off => !guestTk fn_idx% «shift_round» x || (x == .n 5 && p == .n 0 && off == 0) ||
        (x == .n 8 && p == .n 0 && off == 6)
    | _ => true) = true := by decide +kernel

/-- **`shift_round`'s decoration**: the record's token `S`, the stored one `S'`. -/
def srSp (S S' : KeccakState) (v : V) : KeccakState := if v = .n 5 then S else S'

section Round

variable {rd : Reader} {U : FnId → List V} {ν : FnId → Val → V → E}

/-- **Round `j`'s `shift_round`, re-chosen, is decorated** over a heap whose records `j`, `j + 1` hold the states
before and after the round: its record at `R·g^(6j)`, its cursor `x` there, the words `c0`, `c2` at the cursor and the
round's challenge at `rho·g^j`, its tail round re-chosen as its permutation's at the cursor's state. -/
theorem sr_kspec (hU : ∀ g fn, coreProgram.find? g = some fn → outOnly (U g) fn = true) (hfree : rd.free = true)
    (hUs : U fn_idx% «shift_round» = []) (hUt : U fn_idx% «opening_tail_round» = [.n 14])
    {R x c0 c2 rho : E} {j : ℕ} {Sj : KeccakState}
    (hν : ∀ σ : Val, σ (.n 1) = x → σ (.n 4) = c0 → σ (.n 7) = c2 →
      ν fn_idx% «opening_tail_round» σ (.n 14) = powCell (otrS Sj c0 c2).perm)
    (hcur : LoadHolds rd (R * gen ^ (6 * j)) 1 x) (h0 : LoadHolds rd x 0 c0) (h1 : LoadHolds rd x 1 c2)
    (hr : LoadHolds rd (rho * gen ^ j) 0 (otrS Sj c0 c2).squeeze.1) {Hx : K → KeccakState}
    (hH0 : Hx (recCell R (6 * j)) = Sj) (hH1 : Hx (recCell R (6 * j + 6)) = (otrS Sj c0 c2).squeeze.2.state)
    {k : Memory.Tree} {c tabs : E} {rets : List E} (hn : k.name = fn_idx% «shift_round»)
    (hk : k.Valid coreProgram rd [R * gen ^ (6 * j), c, rho, gen ^ j, tabs] rets) :
    ∃ d, ∀ ins outs, (k.reout U ν).KSpec coreProgram guestTk Hx d ins outs := by
  cases k with
  | phantom => exact hk.elim
  | node f σ bufs kids =>
    simp only [Memory.Tree.name] at hn
    subst hn
    have hv' := valid_reout (ν := ν) hU hfree _ hk
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hkv⟩ := hk
    rw [find_sr, Option.some.injEq] at hf
    subst hf
    have hσ : reoutVal U ν fn_idx% «shift_round» σ = σ := funext fun v => reoutVal_eq (by simp [hUs])
    rw [reout_node', hσ] at hv' ⊢
    rw [sr_params] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨p0, -, p2, p3, -⟩ := hp
    have hdo : ∀ s ∈ srPre, DispOk σ s := fun s hs => Tables.dispOk_of_noDisp (List.all_eq_true.mp sr_noDisp s hs)
    have hcs : calls es = [⟨fn_idx% «opening_tail_round», [.n 5, .n 6, .n 7, .n 4], [.n 8, .n 9, .n 10, .n 11],
        true⟩] := by
      rw [calls_of_walk_flat find_sr sr_body sr_flat hdo _ es vs find_sr hw, flatCalls,
        Tables.filterMap_callSF sr_noDisp, sr_calls]
      rfl
    have A : ∀ a ∈ srAtoms, a.Holds rd σ := fun a ha => hes (.atom a) (Bridge.spine_on_path _ hw a (sr_spine a ha))
    have l5 : LoadHolds rd (σ (.n 0)) 0 (σ (.n 5)) := A (.load (.n 5) (.n 0) 0) (by simp [srAtoms])
    have l6 : LoadHolds rd (σ (.n 0)) 1 (σ (.n 6)) := A (.load (.n 6) (.n 0) 1) (by simp [srAtoms])
    have m33 : σ (.n 33) = σ (.n 2) * σ (.n 3) := A (.mul (.n 33) (.n 2) (.n 3)) (by simp [srAtoms])
    have l11 : LoadHolds rd (σ (.n 33)) 0 (σ (.n 11)) := A (.load (.n 11) (.n 33) 0) (by simp [srAtoms])
    rw [p0] at l5 l6
    rw [m33, p2, p3] at l11
    have v6 : σ (.n 6) = x := loadHolds_unique l6 hcur
    have v11 : σ (.n 11) = (otrS Sj c0 c2).squeeze.1 := loadHolds_unique l11 hr
    have hat := path_atoms_all hw sr_atoms_tok
    refine kspec_all_of_true (Tree.KSpec.of_nodeP hv' (sp := srSp Sj (otrS Sj c0 c2).squeeze.2.state)
      (KNode.of_free sr_not_keccak) _ fun fn' es' vs' hf' hw' => ?_)
    rw [find_sr, Option.some.injEq] at hf'
    subst hf'
    rw [hw, Memory.Out.ret.injEq] at hw'
    obtain ⟨rfl, rfl⟩ := hw'
    have hvs : vs = [] := by
      rw [sr_body, walk_flat σ [] srPre sr_flat hdo, Memory.Out.ret.injEq] at hw
      exact hw.2.symm
    refine ⟨fun _ _ _ => ⟨fun i p hp ht => ?_, fun i p hp ht => ?_⟩, fun x' y hx ht => ?_, fun x' p off hx ht => ?_,
      fun ck k' hck htk => ?_⟩
    · rw [sr_params_tok p (List.mem_of_getElem? hp)] at ht; cases ht
    · rw [hvs] at hp; simp at hp
    · have := hat _ hx
      simp only [ht, Bool.not_true] at this
      exact absurd this Bool.false_ne_true
    · have := hat _ hx
      simp only [ht, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
      rcases this with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
      · rw [p0, recCell_gen_pow, Nat.add_zero, hH0]; simp [srSp]
      · rw [p0, recCell_gen_pow, hH1]; simp [srSp]
    · rw [reoutKids_eq_map, List.zip_map_right] at hck
      obtain ⟨⟨c1, k0⟩, hmem, he⟩ := List.mem_map.mp hck
      simp only [Prod.map, id, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hkn, hkv0⟩ := kidsValid_zip hkv hmem htk
      have hc1 : c1 = ⟨fn_idx% «opening_tail_round», [.n 5, .n 6, .n 7, .n 4], [.n 8, .n 9, .n 10, .n 11], true⟩ := by
        have := (List.of_mem_zip hmem).1
        rw [hcs] at this
        exact List.mem_singleton.mp this
      subst hc1
      exact otr_kid_kspec hUt hν hkv0 hkn
        (by simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]; exact v6) h0 h1
        (by simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero]; exact v11)
        (by simp [spAt, srSp]) (by simp [spAt, srSp])

end Round

/-! ## The rounds' loop -/

theorem find_vl : coreProgram.find? fn_idx% «verify_shift_loop0» = some fn% «verify_shift_loop0» :=
  coreProgram_find?_at (j := idx% «verify_shift_loop0») rfl

/-- `verify_shift_loop0`'s statements before its `ret`. -/
noncomputable def vlPre : List Stmt := (fn% «verify_shift_loop0»).body.dropLast

theorem vl_body : (fn% «verify_shift_loop0»).body = vlPre ⧺ [.ret []] := by kernel_rfl

theorem vl_params : (fn% «verify_shift_loop0»).params = (List.range 6).map V.n := by decide +kernel

theorem vl_flat : vlPre.all Stmt.flat = true := by decide +kernel

theorem vl_noDisp : vlPre.all Tables.noDispB = true := by decide +kernel

theorem vl_calls : vlPre.filterMap Main.Stmt.callS =
    [(none, fn_idx% «shift_round», [.n 9, .n 11, .n 4, .n 0, .n 5], []),
      (some (.n 14), fn_idx% «verify_shift_loop0», [.n 16, .n 1, .n 2, .n 3, .n 4, .n 5], [])] := by
  decide +kernel

/-- The atoms of the loop's iteration its decoration reads. -/
def vlAtoms : List Atom :=
  [.mul (.n 6) (.n 0) (.n 0), .mul (.n 7) (.n 6) (.n 0), .mul (.n 8) (.n 7) (.n 7), .mul (.n 9) (.n 2) (.n 8),
    .const (.n 12) (word 2 0), .mul (.n 13) (.n 0) (.n 12), .add (.n 14) (.n 13) (.n 1),
    .const (.n 15) (word 2 0), .mul (.n 16) (.n 0) (.n 15)]

theorem vl_spine : ∀ a ∈ vlAtoms, a ∈ Bridge.spine (fn% «verify_shift_loop0»).body := by decide +kernel

theorem vl_not_keccak : fn_idx% «verify_shift_loop0» ∉ keccakFns := by decide +kernel

/-- The loop has no token value. -/
theorem vl_noTok : ∀ v ∈ (fn% «verify_shift_loop0»).params ++ Stmt.keptList (fn% «verify_shift_loop0»).body,
    guestTk fn_idx% «verify_shift_loop0» v = false := by decide +kernel

theorem vl_atoms_tok : (B2C.lAtoms (fn% «verify_shift_loop0»).body).all (fun a => match a with
    | .copy x _ => !guestTk fn_idx% «verify_shift_loop0» x
    | .load x _ _ => !guestTk fn_idx% «verify_shift_loop0» x
    | _ => true) = true := by decide +kernel

theorem vl_rets_tok : ∀ i, guestTr fn_idx% «verify_shift_loop0» i = false := by
  have h : trS EndExec.sigOf fn_idx% «verify_shift_loop0» = 0 := by decide +kernel
  intro i
  simp only [trOf, h, Nat.zero_testBit]

section Loop

variable {rd : Reader} {U : FnId → List V} {ν : FnId → Val → V → E}

/-- **The rounds' loop from round `j` on, re-chosen, is decorated** over a heap whose round records hold the Spec's
states, when every round `i < τ` meets `sr_kspec`'s memory: record `i` at `R·g^(6i)`, its cursor `cur·g^(2i)`, the
round's words there, its challenge at `rho·g^i`, its tail round re-chosen as its permutation's. -/
theorem vl_kspec (hU : ∀ g fn, coreProgram.find? g = some fn → outOnly (U g) fn = true) (hfree : rd.free = true)
    (hUl : U fn_idx% «verify_shift_loop0» = []) (hUs : U fn_idx% «shift_round» = [])
    (hUt : U fn_idx% «opening_tail_round» = [.n 14]) {τ : ℕ} {R cur rho chi tabs : E}
    {st : ℕ → KeccakState} {w : ℕ → E}
    (hν : ∀ i < τ, ∀ σ : Val, σ (.n 1) = cur * gen ^ (2 * i) → σ (.n 4) = w (2 * i) → σ (.n 7) = w (2 * i + 1) →
      ν fn_idx% «opening_tail_round» σ (.n 14) = powCell (otrS (st i) (w (2 * i)) (w (2 * i + 1))).perm)
    (hcur : ∀ i < τ, LoadHolds rd (R * gen ^ (6 * i)) 1 (cur * gen ^ (2 * i)))
    (hx : ∀ i < 2 * τ, LoadHolds rd cur i (w i))
    (hr : ∀ i < τ, LoadHolds rd (rho * gen ^ i) 0 (otrS (st i) (w (2 * i)) (w (2 * i + 1))).squeeze.1)
    (hst : ∀ i < τ, st (i + 1) = (otrS (st i) (w (2 * i)) (w (2 * i + 1))).squeeze.2.state)
    {Hx : K → KeccakState} (hH : ∀ i ≤ τ, Hx (recCell R (6 * i)) = st i) :
    ∀ (d j : ℕ) (t : Memory.Tree) {rets : List E}, j + d + 1 = τ → t.name = fn_idx% «verify_shift_loop0» →
      t.Valid coreProgram rd [gen ^ j, gen ^ τ, R, chi, rho, tabs] rets →
      ∃ dd, ∀ ins outs, (t.reout U ν).KSpec coreProgram guestTk Hx dd ins outs := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn' hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    simp only [Memory.Tree.name] at hn'
    subst hn'
    have hv' := valid_reout (ν := ν) hU hfree _ hv
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hkv⟩ := hv
    rw [find_vl, Option.some.injEq] at hf
    subst hf
    have hσ : reoutVal U ν fn_idx% «verify_shift_loop0» σ = σ := funext fun v => reoutVal_eq (by simp [hUl])
    rw [reout_node', hσ] at hv' ⊢
    rw [vl_params] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
    have hdo : ∀ s ∈ vlPre, DispOk σ s := fun s hs => Tables.dispOk_of_noDisp (List.all_eq_true.mp vl_noDisp s hs)
    have hcs : calls es = [⟨fn_idx% «shift_round», [.n 9, .n 11, .n 4, .n 0, .n 5], [], true⟩,
        ⟨fn_idx% «verify_shift_loop0», [.n 16, .n 1, .n 2, .n 3, .n 4, .n 5], [], decide (σ (.n 14) ≠ 0)⟩] := by
      rw [calls_of_walk_flat find_vl vl_body vl_flat hdo _ es vs find_vl hw, flatCalls,
        Tables.filterMap_callSF vl_noDisp, vl_calls]
      rfl
    have A : ∀ a ∈ vlAtoms, a.Holds rd σ := fun a ha => hes (.atom a) (Bridge.spine_on_path _ hw a (vl_spine a ha))
    have m6 : σ (.n 6) = σ (.n 0) * σ (.n 0) := A (.mul (.n 6) (.n 0) (.n 0)) (by simp [vlAtoms])
    have m7 : σ (.n 7) = σ (.n 6) * σ (.n 0) := A (.mul (.n 7) (.n 6) (.n 0)) (by simp [vlAtoms])
    have m8 : σ (.n 8) = σ (.n 7) * σ (.n 7) := A (.mul (.n 8) (.n 7) (.n 7)) (by simp [vlAtoms])
    have m9 : σ (.n 9) = σ (.n 2) * σ (.n 8) := A (.mul (.n 9) (.n 2) (.n 8)) (by simp [vlAtoms])
    have c12 : σ (.n 12) = word 2 0 := A (.const (.n 12) (word 2 0)) (by simp [vlAtoms])
    have m13 : σ (.n 13) = σ (.n 0) * σ (.n 12) := A (.mul (.n 13) (.n 0) (.n 12)) (by simp [vlAtoms])
    have a14 : σ (.n 14) = σ (.n 13) + σ (.n 1) := A (.add (.n 14) (.n 13) (.n 1)) (by simp [vlAtoms])
    have c15 : σ (.n 15) = word 2 0 := A (.const (.n 15) (word 2 0)) (by simp [vlAtoms])
    have m16 : σ (.n 16) = σ (.n 0) * σ (.n 15) := A (.mul (.n 16) (.n 0) (.n 15)) (by simp [vlAtoms])
    have e9 : σ (.n 9) = R * gen ^ (6 * j) := by rw [m9, m8, m7, m6, p2, p0]; ring
    have e16 : σ (.n 16) = gen ^ (j + 1) := by rw [m16, c15, B1.word_gen, p0, pow_succ]
    have e14 : σ (.n 14) = gen ^ (j + 1) + gen ^ τ := by rw [a14, m13, c12, B1.word_gen, p0, p1, pow_succ]
    have hat := path_atoms_all hw vl_atoms_tok
    have hnt : ∀ v, guestTk fn_idx% «verify_shift_loop0» v = true →
        v ∉ (fn% «verify_shift_loop0»).params ++ Stmt.keptList (fn% «verify_shift_loop0»).body :=
      fun v ht hm => by rw [vl_noTok v hm] at ht; cases ht
    refine kspec_all_of_true (Tree.KSpec.of_nodeP hv' (sp := fun _ => zeroState) (KNode.of_free vl_not_keccak)
      _ fun fn' es' vs' hf' hw' => ?_)
    rw [find_vl, Option.some.injEq] at hf'
    subst hf'
    rw [hw, Memory.Out.ret.injEq] at hw'
    obtain ⟨rfl, rfl⟩ := hw'
    have hvs : vs = [] := by
      rw [vl_body, walk_flat σ [] vlPre vl_flat hdo, Memory.Out.ret.injEq] at hw
      exact hw.2.symm
    refine ⟨fun _ _ _ => ⟨fun i p hp ht => ?_, fun i p hp ht => ?_⟩, fun x' y hx ht => ?_, fun x' p off hx ht => ?_,
      fun ck k' hck htk => ?_⟩
    · exact absurd (List.mem_append_left _ (List.mem_of_getElem? hp)) (hnt p ht)
    · rw [hvs] at hp; simp at hp
    · have := hat _ hx
      simp only [ht, Bool.not_true] at this
      exact absurd this Bool.false_ne_true
    · have := hat _ hx
      simp only [ht, Bool.not_true] at this
      exact absurd this Bool.false_ne_true
    · rw [reoutKids_eq_map, List.zip_map_right] at hck
      obtain ⟨⟨c1, k0⟩, hmem, he⟩ := List.mem_map.mp hck
      simp only [Prod.map, id, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hkn, hkv0⟩ := kidsValid_zip hkv hmem htk
      have hc1 := (List.of_mem_zip hmem).1
      rw [hcs] at hc1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc1
      rcases hc1 with rfl | rfl
      · -- round `j`
        simp only [List.map_cons, List.map_nil, e9, p4, p0, p5] at hkv0
        have hj : j < τ := by omega
        obtain ⟨dd, hdd⟩ := sr_kspec hU hfree hUs hUt (hν j hj) (hcur j hj)
          ((loadHolds_mul_gen_pow _ _ _ _ _).mpr (by rw [Nat.add_zero]; exact hx _ (by omega)))
          ((loadHolds_mul_gen_pow _ _ _ _ _).mpr (hx _ (by omega))) (hr j hj) (hH j hj.le)
          (by rw [show 6 * j + 6 = 6 * (j + 1) by ring, hH (j + 1) (by omega), hst j hj]) hkn hkv0
        exact ⟨dd, hdd _ _⟩
      · -- the next iteration
        simp only [decide_eq_true_eq, e14] at htk
        simp only [List.map_cons, List.map_nil, e16, p1, p2, p3, p4, p5] at hkv0
        first
          | (obtain ⟨dd, hdd⟩ := ih (j + 1) k0 (by omega) hkn hkv0; exact ⟨dd, hdd _ _⟩)
          | exact absurd (by rw [show j + 1 = τ by omega]; exact e_add_eq_zero_iff.mpr rfl) htk

end Loop

end
end LeanVM.Guest.B1
