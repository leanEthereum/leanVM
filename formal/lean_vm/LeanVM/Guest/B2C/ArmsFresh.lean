/-
  LeanVM.Guest.B2C.ArmsFresh

  No table selector is a temporary of its function, so the checker's `keep` holds outright.
-/

module

public import LeanVM.Guest.B2C.KRetemp
import LeanVM.Guest.Memory.GuestFresh
public import LeanVM.Guest.Memory.GuestMem.Data
import LeanVM.Guest.Memory.GuestMem

/-!
# The table selectors are not temporaries

The compiled functions with table jumps (`armsCheck`, by the kernel over `Data.plumbs`: at leanVM
`1a379148`, `verify_lean_xmss`, `sp_wots`, the `opening_queries` variants and their window loops)
(and the chained `match`es) have their selectors outside their temporaries: a function's temporaries are the memory
check's list for the large functions (`Data.bigTemps`, by `bigTemps_spec`; `bigTemps`), and computed
from its body for the others (`armTemps`). So `ArmsFresh` holds (`armsFresh`), and with it `keep`
(`kfacts_keep_all`).
-/

namespace LeanVM.Guest.B2C

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

variable {al : String → Bool}

/-- Every arm `a` of the plumbs `l`, the first of index `k`, passes `q`. -/
def armsCheck (q : ℕ → ℕ × ℕ × ℕ → Bool) : List Plumb → ℕ → Bool
  | [], _ => true
  | p :: ps, k => p.arms.all (q k) && armsCheck q ps (k + 1)

theorem armsCheck_spec {q : ℕ → ℕ × ℕ × ℕ → Bool} : ∀ {l : List Plumb} {k : ℕ},
    armsCheck q l k = true → ∀ j, ∀ a ∈ (listElementOrDefault l j {}).arms, q (j + k) a = true
  | [], _, _, j, a, ha => by cases j <;> simp [listElementOrDefault] at ha
  | p :: ps, k, h, j, a, ha => by
    simp only [armsCheck, Bool.and_eq_true, List.all_eq_true] at h
    cases j with
    | zero => simpa using h.1 a ha
    | succ j =>
      have := armsCheck_spec h.2 j a ha
      rwa [show j + (k + 1) = j + 1 + k by omega] at this

/-- The large functions' temporaries, from the memory check's data (`Memory/GuestMem/Data.lean`), by
compiled function index (core index `+ 1`). -/
def bigTemps : List (ℕ × List ℕ) :=
  Data.bigTemps.map fun p ↦ (p.1 + 1, p.2)

/-- The entry of index `j`, if any. -/
def tempsFind : List (ℕ × List ℕ) → ℕ → Option (List ℕ)
  | [], _ => none
  | (k, t) :: l, j => if j = k then some t else tempsFind l j

theorem tempsFind_ok {P : ℕ → List ℕ → Prop} : ∀ {l : List (ℕ × List ℕ)},
    (∀ p ∈ l, P p.1 p.2) → ∀ {j : ℕ} {t : List ℕ}, tempsFind l j = some t → P j t
  | [], _, _, _, h => by simp [tempsFind] at h
  | (k, s) :: l, hl, j, t, h => by
    unfold tempsFind at h
    split_ifs at h with hj
    · subst hj; cases h; exact hl _ List.mem_cons_self
    · exact tempsFind_ok (fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)) h

private theorem listElementOrDefault_eq : ∀ (l : List Fn) (n : ℕ),
    listElementOrDefault l n default = l.getD n default
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => by simp [listElementOrDefault, listElementOrDefault_eq l n]

theorem bigTemps_ok :
    ∀ p ∈ bigTemps, (Stmt.tmpsList (coreOf p.1).body).map V.idx = p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  rw [coreOf, Nat.add_sub_cancel, listElementOrDefault_eq]
  exact bigTemps_spec q hq

/-- Compiled function `j`'s temporaries, by index (`tmpsR`, the kernel's form of `Stmt.tmpsList`; `coreOf j` read by
`elemR`). -/
noncomputable def armTemps (j : ℕ) : List ℕ :=
  (tempsFind bigTemps j).getD (tmpsR (elemR coreProgram (j - 1) default).body)

theorem armTemps_eq (j : ℕ) : (Stmt.tmpsList (coreOf j).body).map V.idx = armTemps j := by
  unfold armTemps
  cases h : tempsFind bigTemps j with
  | none => rw [Option.getD_none, elemR_eq]; exact (tmpsR_eq _).symm
  | some t =>
    exact tempsFind_ok (P := fun j t ↦ (Stmt.tmpsList (coreOf j).body).map V.idx = t) bigTemps_ok h

/-- `l.contains x` by the recursor, on `Nat.beq` (`memK_eq`). -/
noncomputable def memK (x : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ ↦ Bool) false (fun y _ r ↦ Bool.rec r true (Nat.beq x y)) l

theorem memK_eq (x : ℕ) : ∀ l : List ℕ, memK x l = l.contains x
  | [] => rfl
  | y :: l => by
    show Bool.rec (motive := fun _ ↦ Bool) (memK x l) true (Nat.beq x y) = _
    rw [memK_eq x l, List.contains_cons]
    cases h : Nat.beq x y
    · simp [Nat.ne_of_beq_eq_false h]
    · simp [Nat.eq_of_beq_eq_true h]

/-- The arms' check: no arm's selector is a temporary of its function. -/
noncomputable def armOk (k : ℕ) (a : ℕ × ℕ × ℕ) : Bool := !memK a.1 (armTemps k)

/-- Every chained `match` of the plumbs `l`, the first of index `k`, passes `q`. -/
def chainsCheck (q : ℕ → ℕ × ℕ × List ℕ × ℕ × ℕ → Bool) : List Plumb → ℕ → Bool
  | [], _ => true
  | p :: ps, k => p.chains.all (q k) && chainsCheck q ps (k + 1)

theorem chainsCheck_spec {q : ℕ → ℕ × ℕ × List ℕ × ℕ × ℕ → Bool} : ∀ {l : List Plumb} {k : ℕ},
    chainsCheck q l k = true → ∀ j, ∀ ch ∈ (listElementOrDefault l j {}).chains, q (j + k) ch = true
  | [], _, _, j, a, ha => by cases j <;> simp [listElementOrDefault] at ha
  | p :: ps, k, h, j, a, ha => by
    simp only [chainsCheck, Bool.and_eq_true, List.all_eq_true] at h
    cases j with
    | zero => simpa using h.1 a ha
    | succ j =>
      have := chainsCheck_spec h.2 j a ha
      rwa [show j + (k + 1) = j + 1 + k by omega] at this

/-- The chains' check: neither selector of a chained `match` is a temporary of its function. -/
noncomputable def chainFreshOk (k : ℕ) (ch : ℕ × ℕ × List ℕ × ℕ × ℕ) : Bool :=
  !memK ch.2.1 (armTemps k) && !memK ch.2.2.2.1 (armTemps k)

/-- Both checks, in one declaration: they read the same functions' temporaries. -/
theorem plumbs_checks :
    armsCheck armOk Data.plumbs 0 = true ∧ chainsCheck chainFreshOk Data.plumbs 0 = true := by
  decide +kernel

private theorem not_tmp {body : List Stmt} {ts : List ℕ} (h : (Stmt.tmpsList body).map V.idx = ts)
    {x : ℕ} (hx : ts.contains x = false) : V.n x ∉ Stmt.tmpsList body := fun hm ↦ by
  have : x ∈ ts := h ▸ List.mem_map_of_mem (f := V.idx) hm
  simp [this] at hx

/-- **No table selector is a temporary of its function.** -/
theorem armsFresh : ArmsFresh := by
  refine ⟨fun j a ha ↦ ?_, fun j ch hc ↦ ?_⟩
  · have h := armsCheck_spec plumbs_checks.1 j a ha
    simp only [armOk, memK_eq, Nat.add_zero, Bool.not_eq_true'] at h
    exact not_tmp (armTemps_eq j) h
  · have h := chainsCheck_spec plumbs_checks.2 j ch hc
    simp only [chainFreshOk, memK_eq, Nat.add_zero, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨not_tmp (armTemps_eq j) h.1, not_tmp (armTemps_eq j) h.2⟩

/-- **The checker's `keep`**, outright. -/
theorem kfacts_keep_all (hdr : E × E) (T : Tree) :
    ∀ ν, ∀ I ∈ honestInstsA coreProgram fs al H hdr T,
      ∀ I' ∈ honestInstsA coreProgram fs al H hdr (T.retempA coreProgram fs al ν (0, T.block fs coreProgram.loop)),
        I'.fp = I.fp → I'.t = I.t.retempA coreProgram fs al ν (I.fp, I.cur) → ∀ q ∈ I'.cells C,
          ¬ TmpOff coreProgram cert I.t q.1 → q ∈ I.cells C :=
  kfacts_keep coreProgram_fresh armsFresh hdr T

end
end LeanVM.Guest.B2C
