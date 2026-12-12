/-
  LeanVM.Guest.CoreMode.FaCall

  The frame run cells at a call or a read (`HCert.fac`, `HCert.far`): each of a `frameAddr` the path ran before it.
-/

module

public import LeanVM.Guest.CoreMode.WalkS
public import LeanVM.Guest.Renumber

/-!
# Frame runs before a call or a read

A heap certificate may name, at a call on the values numbered `ks`, cell `k` of a `frameAddr (V.n kp) run`
(`HCert.fac`, `(ks, kp, k)`), and at a read into `V.n d` likewise (`HCert.far`, `(d, kp, k)`): the frame walk's state at
the call's `JUMP` or the read's `DEREF` has that frame cell written, and the run's pointer is the address of its first
value's cell on a path that ran the `frameAddr` (`HonB.fa`). `facDomL` checks the second on the body: every call or read
naming such a cell comes after its `frameAddr` in its block or an enclosing one. So on every path, the `frameAddr` of
each frame run cell at a call or a read on the path is on the path (`facDom_ret`, `farDom_ret`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Bridge (evsC)

@[expose] public section

/-- The frame run a statement takes the address of, by its pointer's number: a `frameAddr (V.n kp)` of a nonempty
run. -/
def faSeen : Stmt → List ℕ
  | .atom (.frameAddr p (_ :: _)) => bif p.path.isEmpty && Nat.beq p.tag 0 then [p.idx] else []
  | _ => []

/-- **The frame run cells at a call on `args`** are of runs seen before it (`seen`). -/
def facSeen (fac : List (List ℕ × ℕ × ℕ)) (seen : List ℕ) (args : List V) : Bool :=
  fac.all fun q ↦ !(q.1 == args.map V.idx) || seen.contains q.2.1

/-- **The frame run cells at a read into `d`** are of runs seen before it (`seen`). -/
def farSeen (far : List (ℕ × ℕ × ℕ)) (seen : List ℕ) (d : V) : Bool :=
  far.all fun q ↦ !(Nat.beq q.1 d.idx) || seen.contains q.2.1

mutual
/-- **Every call and read of a statement after the `frameAddr`s of its frame run cells**, those of `seen` before it. -/
def facDom (fac : List (List ℕ × ℕ × ℕ)) (far : List (ℕ × ℕ × ℕ)) (seen : List ℕ) : Stmt → Bool
  | .atom (.load d _ _) => farSeen far seen d
  | .ite _ z n => facDomL fac far seen z && facDomL fac far seen n
  | .match_ _ arms => facDomA fac far seen arms
  | .call _ args _ => facSeen fac seen args
  | .callIf _ _ args => facSeen fac seen args
  | .dispatch _ _ args _ => facSeen fac seen args
  | _ => true

/-- `facDom` along a block, each statement's `frameAddr` seen by the statements after it. -/
def facDomL (fac : List (List ℕ × ℕ × ℕ)) (far : List (ℕ × ℕ × ℕ)) (seen : List ℕ) : List Stmt → Bool
  | [] => true
  | s :: ss => facDom fac far seen s && facDomL fac far (faSeen s ++ seen) ss

/-- `facDom` in each arm of a `match`. -/
def facDomA (fac : List (List ℕ × ℕ × ℕ)) (far : List (ℕ × ℕ × ℕ)) (seen : List ℕ) : List (List Stmt) → Bool
  | [] => true
  | a :: as => facDomL fac far seen a && facDomA fac far seen as
end

/-- The `frameAddr (V.n kp)` of a nonempty run among the events `es`. -/
def FaIn (kp : ℕ) (es : List Ev) : Prop := ∃ r rs, Ev.atom (.frameAddr (V.n kp) (r :: rs)) ∈ es

/-- An event naming a cell of the frame run `V.n kp`: a call on `args` with `(args, kp, k)` in `fac`, a read into `d`
with `(d, kp, k)` in `far`. -/
def EvFa (fac : List (List ℕ × ℕ × ℕ)) (far : List (ℕ × ℕ × ℕ)) (kp : ℕ) : Ev → Prop
  | .call _ args _ => ∃ k, (args.map V.idx, kp, k) ∈ fac
  | .atom (.load d _ _) => ∃ k, (d.idx, kp, k) ∈ far
  | _ => False

/-- The frame runs the events `es` name have their `frameAddr` among `P ++ es`. -/
def FacPath (fac : List (List ℕ × ℕ × ℕ)) (far : List (ℕ × ℕ × ℕ)) (P es : List Ev) : Prop :=
  ∀ e ∈ es, ∀ kp, EvFa fac far kp e → FaIn kp (P ++ es)

section

variable {fac : List (List ℕ × ℕ × ℕ)} {far : List (ℕ × ℕ × ℕ)} {σ : Val}

theorem FaIn.mono {kp : ℕ} {a b : List Ev} (h : FaIn kp a) (hs : ∀ e ∈ a, e ∈ b) : FaIn kp b :=
  let ⟨r, rs, hm⟩ := h
  ⟨r, rs, hs _ hm⟩

theorem FacPath.mono {P P' es es' : List Ev} (h : FacPath fac far P es) (hs : ∀ e ∈ P ++ es, e ∈ P' ++ es')
    (he : ∀ e ∈ es', e ∈ es) : FacPath fac far P' es' := fun e hm kp hk ↦
  (h e (he e hm) kp hk).mono hs

theorem facSeen_spec {seen : List ℕ} {args : List V} (h : facSeen fac seen args = true) {kp k : ℕ}
    (hq : (args.map V.idx, kp, k) ∈ fac) : kp ∈ seen := by
  have := List.all_eq_true.mp h _ hq
  simpa using this

theorem farSeen_spec {seen : List ℕ} {d : V} (h : farSeen far seen d = true) {kp k : ℕ}
    (hq : (d.idx, kp, k) ∈ far) : kp ∈ seen := by
  have := List.all_eq_true.mp h _ hq
  simpa using this

/-- One event naming frame runs all seen before it. -/
theorem facPath_one {seen : List ℕ} {P : List Ev} {e : Ev} (hP : ∀ kp ∈ seen, FaIn kp P)
    (h : ∀ kp, EvFa fac far kp e → kp ∈ seen) : FacPath fac far P [e] := fun e' he kp hk ↦ by
  rw [List.mem_singleton] at he
  subst he
  exact (hP kp (h kp hk)).mono fun x hx ↦ List.mem_append_left _ hx

theorem pick_facPath {seen : List ℕ} {P : List Ev} {x : V} {args rets : List V}
    (h : facSeen fac seen args = true) (hP : ∀ kp ∈ seen, FaIn kp P) :
    ∀ (fs : List FnId) (j : ℕ), FacPath fac far P (evsC (pick σ x args rets j fs))
  | [], _ => by simp [FacPath, pick, evsC]
  | g :: fs, j => by
    unfold pick
    split_ifs
    · exact facPath_one hP fun kp ⟨k, hq⟩ ↦ facSeen_spec h hq
    · exact pick_facPath h hP fs (j + 1)

mutual
theorem facDom1_path : ∀ (s : Stmt) {seen : List ℕ} {P : List Ev}, facDom fac far seen s = true →
    (∀ kp ∈ seen, FaIn kp P) → FacPath fac far P (evsC (walk1 σ s))
  | .atom a, seen, P, h, hP => by
    rw [walk1]
    refine facPath_one hP fun kp hk ↦ ?_
    cases a with
    | load d p off =>
      obtain ⟨k, hq⟩ := hk
      exact farSeen_spec h hq
    | _ => exact hk.elim
  | .ite c z n, seen, P, h, hP => by
    simp only [facDom, Bool.and_eq_true] at h
    have key : ∀ (o : Out), FacPath fac far P (evsC o) → FacPath fac far P (evsC (o.pre [.inK c])) := by
      intro o ho
      cases o with
      | stuck => intro e he; simp [Out.pre, evsC] at he
      | fall es | ret es _ =>
        intro e he kp hk
        simp only [Out.pre, evsC, List.singleton_append, List.mem_cons] at he ⊢
        rcases he with rfl | he
        · exact hk.elim
        · exact (ho e he kp hk).mono fun x hx ↦ by
            rcases List.mem_append.mp hx with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    rw [walk1]
    split_ifs
    · exact key _ (facDomL_path z h.1 hP)
    · exact key _ (facDomL_path n h.2 hP)
  | .match_ x arms, seen, P, h, hP => facDomA_path x arms 0 h hP
  | .call g args rets, seen, P, h, hP => by
    rw [walk1]
    exact facPath_one hP fun kp ⟨k, hq⟩ ↦ facSeen_spec h hq
  | .callIf c g args, seen, P, h, hP => by
    simp only [walk1, evsC]
    intro e he kp hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hk.elim
    · by_cases hc : σ c = 0
      · simp [hc, EvFa] at hk
      · simp only [hc, ↓reduceIte] at hk
        obtain ⟨k, hq⟩ := hk
        exact (hP kp (facSeen_spec h hq)).mono fun x hx ↦ List.mem_append_left _ hx
  | .dispatch x fs args rets, seen, P, h, hP => pick_facPath h hP fs 0
  | .ret _, _, _, _, _ => fun e he ↦ by simp [walk1, evsC] at he

theorem facDomL_path : ∀ (ss : List Stmt) {seen : List ℕ} {P : List Ev}, facDomL fac far seen ss = true →
    (∀ kp ∈ seen, FaIn kp P) → FacPath fac far P (evsC (walk σ ss))
  | [], _, _, _, _ => fun e he ↦ by simp [walk, evsC] at he
  | s :: ss, seen, P, h, hP => by
    simp only [facDomL, Bool.and_eq_true] at h
    have h1 := facDom1_path s h.1 hP
    rw [walk]
    cases hw : walk1 σ s with
    | stuck => intro e he; simp [Out.seq, evsC] at he
    | ret es vs =>
      rw [hw] at h1
      simpa [Out.seq, evsC] using h1
    | fall es =>
      rw [hw] at h1
      -- the statements after `s` see its `frameAddr`
      have hP' : ∀ kp ∈ faSeen s ++ seen, FaIn kp (P ++ es) := by
        intro kp hkp
        rcases List.mem_append.mp hkp with hkp | hkp
        · cases s with
          | atom a =>
            cases a with
            | frameAddr p run =>
              cases run with
              | nil => simp [faSeen] at hkp
              | cons r rs =>
                simp only [faSeen] at hkp
                cases hb : (p.path.isEmpty && Nat.beq p.tag 0)
                · simp [hb] at hkp
                · simp only [hb, Bool.cond_true, List.mem_singleton] at hkp
                  simp only [Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq] at hb
                  simp only [walk1, Out.fall.injEq] at hw
                  subst hw hkp
                  refine ⟨r, rs, List.mem_append_right _ ?_⟩
                  obtain ⟨path, tag, idx⟩ := p
                  simp only at hb
                  obtain ⟨rfl, rfl⟩ := hb
                  exact List.mem_singleton_self _
            | _ => simp [faSeen] at hkp
          | _ => simp [faSeen] at hkp
        · exact (hP kp hkp).mono fun e he ↦ List.mem_append_left _ he
      have h2 := facDomL_path ss h.2 hP'
      intro e he kp hk
      cases hk2 : walk σ ss with
      | stuck => simp [hk2, Out.seq, Out.pre, evsC] at he
      | fall es2 | ret es2 _ =>
        rw [hk2] at h2
        simp only [hk2, Out.seq, Out.pre, evsC, List.mem_append] at he ⊢
        rcases he with he | he
        · exact (h1 e he kp hk).mono fun x hx ↦ by
            rcases List.mem_append.mp hx with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (List.mem_append_left _ h)
        · exact (h2 e he kp hk).mono fun x hx ↦ by simpa [List.append_assoc, evsC] using hx

theorem facDomA_path (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {seen : List ℕ} {P : List Ev},
    facDomA fac far seen arms = true → (∀ kp ∈ seen, FaIn kp P) → FacPath fac far P (evsC (walkArms σ x j arms))
  | [], _, _, _, _, _ => fun e he ↦ by simp [walkArms, evsC] at he
  | b :: as, j, seen, P, h, hP => by
    simp only [facDomA, Bool.and_eq_true] at h
    unfold walkArms
    split_ifs
    · exact facDomL_path b h.1 hP
    · exact facDomA_path x as (j + 1) h.2 hP
end

theorem facDom_path {body : List Stmt} (h : facDomL fac far [] body = true) {es : List Ev} {vs : List V}
    (hw : walk σ body = .ret es vs) : FacPath fac far [] es := by
  have h2 := facDomL_path (σ := σ) body h (P := []) (fun kp hk ↦ by cases hk)
  rw [hw] at h2
  exact h2

/-- **On a returning path, each frame run cell at a call has its `frameAddr` on the path.** -/
theorem facDom_ret {body : List Stmt} (h : facDomL fac far [] body = true) {es : List Ev} {vs : List V}
    (hw : walk σ body = .ret es vs) {f : FnId} {args rets : List V} (he : Ev.call f args rets ∈ es) {kp k : ℕ}
    (hq : (args.map V.idx, kp, k) ∈ fac) : FaIn kp es := by
  simpa using facDom_path h hw _ he kp ⟨k, hq⟩

/-- **On a returning path, each frame run cell at a read has its `frameAddr` on the path.** -/
theorem farDom_ret {body : List Stmt} (h : facDomL fac far [] body = true) {es : List Ev} {vs : List V}
    (hw : walk σ body = .ret es vs) {d p : V} {off : ℕ} (he : Ev.atom (.load d p off) ∈ es) {kp k : ℕ}
    (hq : (d.idx, kp, k) ∈ far) : FaIn kp es := by
  simpa using facDom_path h hw _ he kp ⟨k, hq⟩

end

end

end LeanVM.Guest.CoreMode
