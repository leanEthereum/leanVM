/-
  LeanVM.Guest.B1.Whir.CHonCall

  open_stacked's named callees at their honest arguments, from `OsHA`.
-/

module

public import LeanVM.Guest.B1.Place.OsProtoSpec
public import LeanVM.Guest.B1.Place.OsMean
public import LeanVM.Guest.B1.Whir.CTail
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.B1.Whir.CAtoms

/-!
# The named callees, honestly

Under `OsHA C rd c b own cur tabs xs`, a named callee holds in `C` on its meaning when its loads
are fixed (`OsFixedA`): `FixedAt p m`, the `m` words at `p` the same on every memory holding the
caller's words, from the cursor's words (`fixedAt_cur`) or a buffer's (`fixedAt_buf`).

Per kind, its meaning at the guest's honest arguments and returns: `spf_pre`, `tail_pre`, `ffm_pre`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {c : OsCfg} {b : ℕ} {own : List (List E)} {cur tabs : E}
  {xs : List E} {Sp : OsSpD}

/-! ## Reads -/

theorem readsAt_shift {rd : K → Option E} {p : E} {ys : List E} (h : ReadsAt rd p ys) (o m : ℕ)
    (hm : o + m ≤ ys.length) : ReadsAt rd (p * gen ^ o) ((ys.drop o).take m) := fun k hk ↦ by
  simp only [List.length_take, List.length_drop] at hk
  rw [loadHolds_mul_gen_pow, List.getElem_take, List.getElem_drop]
  exact h _ (by omega)

/-! ## Fixed loads -/

/-- **`m` words at `p` fixed** on every memory holding the caller's words. -/
def FixedAt (c : OsCfg) (b : ℕ) (own : List (List E)) (cur tabs : E) (xs : List E) (p : E) (m : ℕ) :
    Prop :=
  ∃ ws : List E, ws.length = m ∧ ∀ rd' : K → Option E, ReadsAt rd' cur xs → WinTabs rd' tabs → OsMemA rd' c b own →
    ReadsAt rd' p ws

theorem fixedAt_cur {o m : ℕ} (h : o + m ≤ xs.length) : FixedAt c b own cur tabs xs (cur * gen ^ o) m :=
  ⟨(xs.drop o).take m, by simp only [List.length_take, List.length_drop]; omega, fun _ hr _ _ ↦ readsAt_shift hr o m h⟩

theorem fixedAt_buf {j o m : ℕ} (hj : j < (osSizesL c).length) (hne : j ≠ osIxQposA)
    (h : o + m ≤ (own.getD j []).length) : FixedAt c b own cur tabs xs (osPtrA c b j * gen ^ o) m :=
  ⟨((own.getD j []).drop o).take m, by simp only [List.length_take, List.length_drop]; omega, fun _ _ _ hm ↦ readsAt_shift (fun k hk ↦ by
      have := hm j hj k hk fun hc ↦ hne hc.1
      rwa [osOwnA, List.getD_eq_getElem _ _ hk] at this) o m h⟩

theorem fixedAt_buf0 {j m : ℕ} (hj : j < (osSizesL c).length) (hne : j ≠ osIxQposA)
    (h : m ≤ (own.getD j []).length) : FixedAt c b own cur tabs xs (osPtrA c b j) m := by
  have := fixedAt_buf (own := own) (cur := cur) (tabs := tabs) (xs := xs) (b := b) (o := 0) (m := m) hj hne (by omega)
  simpa using this

/-- **`m` words at `p` fixed** on every memory holding the caller's words and the sponge's. -/
def FixedAtS (c : OsCfg) (b : ℕ) (own : List (List E)) (cur tabs : E) (xs : List E) (Sp : OsSpD) (p : E)
    (m : ℕ) : Prop :=
  ∃ ws : List E, ws.length = m ∧ ∀ rd', OsMemQ c b own cur tabs xs Sp rd' → ReadsAt rd' p ws

theorem FixedAt.toS {p : E} {m : ℕ} (h : FixedAt c b own cur tabs xs p m) :
    FixedAtS c b own cur tabs xs Sp p m :=
  let ⟨ws, hl, hw⟩ := h
  ⟨ws, hl, fun rd' hm ↦ hw rd' hm.1 hm.2.1 hm.2.2.1⟩

/-- A run held at `p` is its thirteen cells there. -/
theorem RunHeld.readsAt {p : E} {S : KeccakState} (h : RunHeld rd p S) : ReadsAt rd p (cellsList S) :=
  fun k hk ↦ by
    have hk' : k < 13 := by simpa [cellsList] using hk
    have := h k hk'
    interval_cases k <;> exact this

/-- **A run the sponge's memory holds is fixed.** -/
theorem fixedAtS_run {p : E} {S : KeccakState}
    (h : ∀ rd', OsMemQ c b own cur tabs xs Sp rd' → RunHeld rd' p S) :
    FixedAtS c b own cur tabs xs Sp p 13 :=
  ⟨cellsList S, rfl, fun rd' hm ↦ (h rd' hm).readsAt⟩

/-- **The capacity cells at `p` fixed** on every memory holding the caller's words and the
sponge's. -/
def CapAtS (c : OsCfg) (b : ℕ) (own : List (List E)) (cur tabs : E) (xs : List E) (Sp : OsSpD) (p : E) :
    Prop :=
  ∃ ws : List E, ws.length = 5 ∧ ∀ rd', OsMemQ c b own cur tabs xs Sp rd' →
    ∀ j < 5, LoadHolds rd' p (8 + j) (ws.getD j 0)

/-- **A pointer the sponge's memory names a state at** has its capacity cells fixed. -/
theorem capAtS_ptr {p : E} {S : KeccakState}
    (h : ∀ rd', OsMemQ c b own cur tabs xs Sp rd' → PtrAt rd' p S) : CapAtS c b own cur tabs xs Sp p :=
  ⟨capOf S, by simp [capOf], fun rd' hm j hj ↦ h rd' hm j hj⟩

/-- **A named callee holds** on its meaning, its loads and its sponge pointers' capacity fixed. -/
theorem osH_named (hH : OsHA C rd c b own cur tabs xs Sp) {f : FnId} {K : OsKind}
    (hK : osKindOf f = some K) {a r : List E} (hp : K.Pre rd a r)
    (hx : ∀ q ∈ K.spec, FixedAtS c b own cur tabs xs Sp (a.getD q.1 0) q.2)
    (hc : ∀ i ∈ K.capArgs, CapAtS c b own cur tabs xs Sp (a.getD i 0)) : C f a r :=
  hH.2.1 f K hK a r hp ⟨hx, hc⟩

/-- **A special callee holds**. -/
theorem osH_special (hH : OsHA C rd c b own cur tabs xs Sp) {f : FnId} (hK : osKindOf f = none)
    (a r : List E) : C f a r :=
  hH.2.2 f a r hK

/-- **`is_zero` holds on every word**, a named callee of no loads. -/
theorem osHA_iz : IsZeroC (fun C rd ↦ OsHA C rd c b own cur tabs xs Sp) := fun _ _ hH w ↦
  osH_named hH osKindOf_isZero (show MeaningIsZero [w] [zeroOf w] from rfl)
    (fun q hq ↦ by simp [OsKind.spec] at hq) fun i hi ↦ by simp [OsKind.capArgs] at hi

/-- **The memory facts of `OsHA`**, the call relation trivial. -/
abbrev OsM (c : OsCfg) (b : ℕ) (own : List (List E)) (cur tabs : E) (xs : List E) (Sp : OsSpD) :
    Reader → Prop :=
  fun rd ↦ OsHA (fun _ _ _ ↦ True) rd c b own cur tabs xs Sp

/-- `OsHA` on `HM` of its memory facts and a relation within `OsHA`. -/
theorem osHA_of_hm {H : CallRel → Reader → Prop} (hH : ∀ C rd, H C rd → OsHA C rd c b own cur tabs xs Sp)
    (h : HM (OsM c b own cur tabs xs Sp) H C rd) : OsHA C rd c b own cur tabs xs Sp :=
  h.elim (hH C rd) fun h ↦ by rw [h.2.1]; exact h.1

theorem osHA_izHM {H : CallRel → Reader → Prop} (hH : ∀ C rd, H C rd → OsHA C rd c b own cur tabs xs Sp) :
    IsZeroC (HM (OsM c b own cur tabs xs Sp) H) := fun C rd h w ↦ osHA_iz C rd (osHA_of_hm hH h) w

/-! ## The meanings at the honest arguments -/

/-- A named `squeeze_point_from` squeezes at least twice. -/
theorem spf_two {f : FnId} {n : ℕ} (hK : osKindOf f = some (.spf n)) : 2 ≤ n := by
  have he := osKindEntry_ok hK
  simp only [osKindEntryOk, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨hn, -⟩ := he
  simp only [spfDeployed, List.mem_map, List.mem_range] at hn
  omega

/-- **`opening_message` with a nonce** through a pointer naming `S`, returning a run `t'` of the
state it leaves. -/
theorem omN_pre {S : KeccakState} {ms : List E} {t p out nn t' : E} {n : ℕ} (hS : PtrAt rd t S)
    (hl : ms.length = n) (hr : ReadsAt rd p ms) (hn : LoadHolds rd p n nn) (ho : ReadsAt rd out ms)
    (ht : StateAt rd t' (omState ⟨S, []⟩ ms (some nn))) :
    MeaningOpeningMessage n 1 rd [t, p, out] (omRets S ms (some nn) p (n + 1) t') := by
  have e : omState (Fs.ofWords (capOf S)) ms (if (1 : ℕ) = 1 then some nn else none) =
      omState ⟨S, []⟩ ms (some nn) := by
    rw [show (if (1 : ℕ) = 1 then some nn else none) = some nn from rfl, (sim_ofWords S).omState]
  exact ⟨ms, hl, hr, ho, nn, fun _ ↦ hn, capOf S, hS.capAt, t', by rw [e]; exact ht, by rw [e]; rfl⟩

/-- **`squeeze_point_from`**, `n ≥ 2`, through a pointer naming `S`, returning a run `t'` of the
state after its squeezes. -/
theorem spf_pre {S : KeccakState} {n : ℕ} (hn : 2 ≤ n) {t t' first p : E} (hS : PtrAt rd t S)
    (hr : ReadsAt rd p (first :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1))
    (ht : StateAt rd t' ((⟨S, []⟩ : Fs).squeezeN (n - 1)).2.state) :
    MeaningSqueezePointFrom n rd [t, first, p] [t'] := by
  obtain ⟨m, hm⟩ : ∃ m, n - 1 = m + 1 := ⟨n - 2, by omega⟩
  rw [hm] at hr ht
  refine ⟨capOf S, hS.capAt, ?_, t', ?_, rfl⟩ <;> rw [hm, (sim_ofWords S).squeezeN_succ] <;> assumption

/-- **`plain_round`** through a pointer naming `S`, returning a run `t'` of the state after it. -/
theorem tail_pre {S : KeccakState} {t p cl t' : E} {pr : E × E} (hS : PtrAt rd t S)
    (hr : ReadsAt rd p [pr.1, pr.2]) (ht : StateAt rd t' (tailState S pr)) :
    MeaningPlainRound rd [t, p, cl] (tailRets S p cl pr t') := by
  have e := ((sim_ofWords S).absorbAll [pr.1, pr.2] dsObserve).squeeze
  exact ⟨pr.1, pr.2, hr, capOf S, hS.capAt, t', by rw [e]; exact ht, by rw [e]; rfl⟩

/-- `fold_final_msg`. -/
theorem ffm_pre {n : ℕ} {m ps : List E} {pm pp : E} (hm : m.length = 2 ^ n) (hp : ps.length = n)
    (hrm : ReadsAt rd pm m) (hrp : ReadsAt rd pp ps) :
    MeaningFoldFinalMsg n rd [pm, pp] [multilinearEval m ps] :=
  ⟨m, ps, hm, hp, hrm, hrp, rfl⟩

/-! ## The fold rounds -/

theorem mul_gen_pow_add (p : E) (a b : ℕ) : p * gen ^ a * gen ^ b = p * gen ^ (a + b) := by
  rw [mul_assoc, ← pow_add]

end
end LeanVM.Guest.B1.Whir
