/-
  LeanVM.Guest.B1.Common.TokOnce

  Token accesses stored then read once per cell read each cell at most once; straight code's `HeapBuf` pointers.
-/

module

public import LeanVM.Guest.Memory.RetokScope
public import LeanVM.Guest.Memory.Straight

/-!
# Read once

`readsNodup_of_once`: when at each cell the accesses are none, or one store then one read, the reads' addresses are
distinct (`Tree.TokOwn`'s last conjunct). `allocDsts_straight`: the `HeapBuf` pointers of straight code are its
allocation atoms' (`sAllocsSt`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

theorem count_readAddrs_accsAt (A : K) : ∀ L : List TokAcc,
    (readAddrs L).count A = (readAddrs (accsAt A L)).count A
  | [] => rfl
  | a :: L => by
    have ih := count_readAddrs_accsAt A L
    rcases a with ⟨b, B⟩
    by_cases hB : B = A
    · subst hB
      cases b <;> simp_all [readAddrs, accsAt]
    · cases b <;> simp_all [readAddrs, accsAt]

/-- **Accesses stored then read once per cell read each cell at most once.** -/
theorem readsNodup_of_once {L : List TokAcc}
    (h : ∀ A, accsAt A L = [] ∨ accsAt A L = [(true, A), (false, A)]) : (readAddrs L).Nodup := by
  refine List.nodup_iff_count_le_one.mpr fun A => ?_
  rw [count_readAddrs_accsAt]
  rcases h A with h | h <;> rw [h] <;> simp [readAddrs]

/-- Straight code's `HeapBuf` pointers. -/
def sAllocsSt (l : List Stmt) : List V :=
  l.filterMap fun s => match s with
    | .atom a => (Ev.atom a).allocDst?
    | _ => none

/-- **Straight code's `HeapBuf` pointers are its allocation atoms'.** -/
theorem allocDsts_straight {σ : Val} : ∀ {l : List Stmt}, l.all Stmt.straight = true →
    allocDsts (l.flatMap (slEvs σ)) = sAllocsSt l
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := allocDsts_straight (σ := σ) h.2
    simp only [allocDsts] at ih ⊢
    rw [List.flatMap_cons, List.filterMap_append, ih]
    simp only [sAllocsSt, List.filterMap_cons]
    cases s with
    | atom a =>
      show List.filterMap Ev.allocDst? [Ev.atom a] ++ _ = _
      cases ha : (Ev.atom a).allocDst? <;> simp [ha]
    | call => rfl
    | callIf c g args => simp only [slEvs]; split <;> rfl
    | _ => simp [Stmt.straight] at h

/-- **A straight function's node's `HeapBuf` pointers** are its allocation atoms'. -/
theorem allocDsts_events_straight {P : Core.Program} {f : FnId} {fn : Fn} {pre : List Stmt} {vs0 : List V}
    (hf : P.find? f = some fn) (hb : fn.body = pre ++ [.ret vs0]) (hs : pre.all Stmt.straight = true) (σ : Val)
    (bufs : List ℕ) (kids : List Tree) :
    allocDsts ((Tree.node f σ bufs kids).events P) = sAllocsSt pre := by
  simp only [Tree.events, Tree.name, Tree.val, hf, hb, walk_straight σ vs0 pre hs]
  exact allocDsts_straight hs

theorem mem_zip_of {α β : Type} {x : α} {y : β} : ∀ {l1 : List α} {l2 : List β} {i : ℕ}, l1[i]? = some x →
    l2[i]? = some y → (x, y) ∈ l1.zip l2
  | _ :: _, _ :: _, 0, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    exact List.mem_cons_self
  | _ :: _, _ :: _, i + 1, h1, h2 =>
    List.mem_cons_of_mem _ (mem_zip_of (i := i) (by simpa using h1) (by simpa using h2))
  | [], _, _, h1, _ => by simp at h1
  | _ :: _, [], _, _, h2 => by simp at h2

end

end LeanVM.Guest.Memory
