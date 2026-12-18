/-
  LeanVM.Guest.CoreMode.FaOrd

  The frame run cells at a call or a read (`HCert.fac`, `HCert.far`) on the core semantics: each of a `frameAddr` the
  path ran before it, its values named by then, so the moded memory has the cell written (`Memory.Avail`).
-/

module

public import LeanVM.Guest.CoreMode.FaCall
public import LeanVM.Guest.CoreMode.Defs
public import LeanVM.Core.Memory.ModedCompose
public import LeanVM.Compiler.StoresNamed

/-!
# Frame run cells, in order

A heap certificate may name, at a call on the values numbered `ks`, cell `k` of a `frameAddr (V.n kp) run`
(`HCert.fac`, `(ks, kp, k)`), and at a read into `V.n d` likewise (`HCert.far`, `(d, kp, k)`). The moded memory
(`Memory.Written`, `Memory.Avail`) has that cell written once the `frameAddr` ran in the instance and `run[k]` is named.
`faOrdB` checks it on the body: every call or read naming such a cell comes after a `frameAddr (V.n kp) run` of its
block or an enclosing one, `k < run.length`, `run[k]` named before it on every path (`Compiler.snS`'s names, every
load a store). So on every path, each event naming a frame run cell has such a `frameAddr` among the events before it,
`run[k]` named by them (`faOrd_ret`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Core LeanVM.Guest LeanVM.Core.Memory
open LeanVM.Guest.Bridge (evsC)

@[expose] public section

/-- An event naming cell `k` of the frame run `V.n kp`: a call on `args` with `(args, kp, k)` in `fac`, a read into
`d` with `(d, kp, k)` in `far`. -/
def EvFaK (fac : List (List ℕ × ℕ × ℕ)) (far : List (ℕ × ℕ × ℕ)) (kp k : ℕ) : Ev → Prop
  | .call _ args _ => (args.map V.idx, kp, k) ∈ fac
  | .atom (.load d _ _) => (d.idx, kp, k) ∈ far
  | _ => False

/-- **The frame run cells `e` names are of `frameAddr`s among `P`**, within their runs, their values named by `P`. -/
def GoodFa (fac : List (List ℕ × ℕ × ℕ)) (far : List (ℕ × ℕ × ℕ)) (params : List V) (P : List Ev) (e : Ev) : Prop :=
  ∀ kp k, EvFaK fac far kp k e → ∃ run v, Ev.atom (.frameAddr (V.n kp) run) ∈ P ∧ run[k]? = some v ∧
    NamedBy params P v

/-- **Each event of `es` names frame run cells of `frameAddr`s before it** (after the events `P`). -/
def FaOrd (fac : List (List ℕ × ℕ × ℕ)) (far : List (ℕ × ℕ × ℕ)) (params : List V) : List Ev → List Ev → Prop
  | _, [] => True
  | P, e :: es => GoodFa fac far params P e ∧ FaOrd fac far params (P ++ [e]) es

/-- The values a pass names (`Compiler.snS`), every load a store. -/
abbrev snT : Compiler.VMap Unit → Stmt → Bool × List V := Compiler.snS (fun _ _ _ ↦ true)

/-- Cell `k` of a frame run `kp` seen, its value named (`N`). -/
def faHas (seen : List (ℕ × List V)) (N : Compiler.VMap Unit) (kp k : ℕ) : Bool :=
  seen.any fun s ↦ Nat.beq s.1 kp && match s.2[k]? with
    | some v => N.contains v
    | none => false

/-- The values numbered by the reads that name frame run cells, as a map (one evaluation for every read of a body). -/
def farKeys (far : List (ℕ × ℕ × ℕ)) : Compiler.VMap Unit := Compiler.nameAll {} (far.map fun q ↦ V.n q.1)

/-- The frame run cells at a read into `d` are of runs seen, their values named: none unless `farKeys` has it. -/
def farSeenK (far : List (ℕ × ℕ × ℕ)) (seen : List (ℕ × List V)) (N : Compiler.VMap Unit) (d : V) : Bool :=
  !((farKeys far).contains (V.n d.idx)) || far.all fun q ↦ !(Nat.beq q.1 d.idx) || faHas seen N q.2.1 q.2.2

/-- The frame run cells at a call on `args` are of runs seen, their values named. -/
def facSeenK (fac : List (List ℕ × ℕ × ℕ)) (seen : List (ℕ × List V)) (N : Compiler.VMap Unit) (args : List V) :
    Bool :=
  fac.all fun q ↦ !(q.1 == args.map V.idx) || faHas seen N q.2.1 q.2.2

/-- The frame run a statement takes the address of: a `frameAddr (V.n kp) run`. -/
def faAdd : Stmt → List (ℕ × List V)
  | .atom (.frameAddr p run) => bif p.path.isEmpty && Nat.beq p.tag 0 then [(p.idx, run)] else []
  | _ => []

mutual
/-- **Every call and read of a statement names cells of frame runs `seen` whose values `N` names.** -/
def faOrdS (fac : List (List ℕ × ℕ × ℕ)) (far : List (ℕ × ℕ × ℕ)) (seen : List (ℕ × List V))
    (N : Compiler.VMap Unit) : Stmt → Bool
  | .atom (.load d _ _) => farSeenK far seen N d
  | .ite _ z n => faOrdL fac far seen N z && faOrdL fac far seen N n
  | .match_ _ arms => faOrdA fac far seen N arms
  | .call _ args _ => facSeenK fac seen N args
  | .callIf _ _ args => facSeenK fac seen N args
  | .dispatch _ _ args _ => facSeenK fac seen N args
  | _ => true

/-- `faOrdS` along a block, each statement's frame run and the values it names (`snT`) seen by the statements after
it. -/
def faOrdL (fac : List (List ℕ × ℕ × ℕ)) (far : List (ℕ × ℕ × ℕ)) (seen : List (ℕ × List V))
    (N : Compiler.VMap Unit) : List Stmt → Bool
  | [] => true
  | s :: ss => faOrdS fac far seen N s && (snT N s).1 &&
      faOrdL fac far (faAdd s ++ seen) (Compiler.nameAll N (snT N s).2) ss

/-- `faOrdS` in each arm of a `match`. -/
def faOrdA (fac : List (List ℕ × ℕ × ℕ)) (far : List (ℕ × ℕ × ℕ)) (seen : List (ℕ × List V))
    (N : Compiler.VMap Unit) : List (List Stmt) → Bool
  | [] => true
  | a :: as => faOrdL fac far seen N a && faOrdA fac far seen N as
end

/-- **A certificate's frame run cells in order** on the body (`faOrd_ret`); no walk when it names none. -/
def faOrdB (H : HCert) (fn : Fn) : Bool :=
  (H.fac.isEmpty && H.far.isEmpty) || faOrdL H.fac H.far [] (Compiler.nameAll {} fn.params) fn.body

/-- What the statements before see: the frame runs `seen` ran among `P`, the values `N` named by them. -/
def FaInv (params : List V) (P : List Ev) (seen : List (ℕ × List V)) (N : Compiler.VMap Unit) : Prop :=
  (∀ q ∈ seen, Ev.atom (.frameAddr (V.n q.1) q.2) ∈ P) ∧ Compiler.NInv N params P

section

variable {fac : List (List ℕ × ℕ × ℕ)} {far : List (ℕ × ℕ × ℕ)} {params : List V} {σ : Val}

theorem namedBy_mono {P P' : List Ev} (hs : ∀ e ∈ P, e ∈ P') {v : V} : NamedBy params P v → NamedBy params P' v
  | .inl h => .inl h
  | .inr ⟨e, he, hv⟩ => .inr ⟨e, hs e he, hv⟩

theorem GoodFa.mono {P P' : List Ev} (hs : ∀ e ∈ P, e ∈ P') {e : Ev} (h : GoodFa fac far params P e) :
    GoodFa fac far params P' e := fun kp k hk ↦
  let ⟨run, v, hm, hv, hn⟩ := h kp k hk
  ⟨run, v, hs _ hm, hv, namedBy_mono hs hn⟩

theorem FaInv.app {P : List Ev} {seen : List (ℕ × List V)} {N : Compiler.VMap Unit} (h : FaInv params P seen N)
    (es : List Ev) : FaInv params (P ++ es) seen N :=
  ⟨fun q hq ↦ List.mem_append_left _ (h.1 q hq), h.2.append es⟩

theorem faHas_spec {seen : List (ℕ × List V)} {N : Compiler.VMap Unit} {kp k : ℕ} (h : faHas seen N kp k = true) :
    ∃ q ∈ seen, q.1 = kp ∧ ∃ v, q.2[k]? = some v ∧ N.contains v = true := by
  obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨q, hq, h1, ?_⟩
  cases hv : q.2[k]? with
  | none => rw [hv] at h2; simp at h2
  | some v => rw [hv] at h2; exact ⟨v, rfl, h2⟩

theorem goodFa_of {P : List Ev} {seen : List (ℕ × List V)} {N : Compiler.VMap Unit} (hI : FaInv params P seen N)
    {e : Ev} (h : ∀ kp k, EvFaK fac far kp k e → faHas seen N kp k = true) : GoodFa fac far params P e := by
  intro kp k hk
  obtain ⟨q, hq, rfl, v, hv, hc⟩ := faHas_spec (h kp k hk)
  exact ⟨q.2, v, hI.1 q hq, hv, hI.2 v hc⟩

theorem goodFa_load {P : List Ev} {seen : List (ℕ × List V)} {N : Compiler.VMap Unit} (hI : FaInv params P seen N)
    {d p : V} {off : ℕ} (h : farSeenK far seen N d = true) : GoodFa fac far params P (.atom (.load d p off)) :=
  goodFa_of hI fun kp k hk ↦ by
    have hk' : (d.idx, kp, k) ∈ far := hk
    have hc : (farKeys far).contains (V.n d.idx) = true :=
      (Compiler.contains_nameAll _ _ _).mpr (Or.inl (List.mem_map.mpr ⟨_, hk', rfl⟩))
    simp only [farSeenK, hc, Bool.not_true, Bool.false_or] at h
    have := List.all_eq_true.mp h _ hk'
    simpa using this

theorem goodFa_call {P : List Ev} {seen : List (ℕ × List V)} {N : Compiler.VMap Unit} (hI : FaInv params P seen N)
    {g : FnId} {args rets : List V} (h : facSeenK fac seen N args = true) :
    GoodFa fac far params P (.call g args rets) :=
  goodFa_of hI fun kp k hk ↦ by
    have := List.all_eq_true.mp h _ (show (args.map V.idx, kp, k) ∈ fac from hk)
    simpa using this

theorem goodFa_none {P : List Ev} {e : Ev} (h : ∀ kp k, ¬ EvFaK fac far kp k e) : GoodFa fac far params P e :=
  fun kp k hk ↦ (h kp k hk).elim

theorem faOrd_append : ∀ {P : List Ev} (a b : List Ev),
    FaOrd fac far params P (a ++ b) ↔ FaOrd fac far params P a ∧ FaOrd fac far params (P ++ a) b
  | P, [], b => by simp [FaOrd]
  | P, e :: a, b => by
    simp only [List.cons_append, FaOrd, faOrd_append a b, List.append_assoc, List.nil_append, and_assoc]

/-- **The event after `pre`** names frame run cells of `frameAddr`s among `P ++ pre`. -/
theorem faOrd_at {P es : List Ev} (h : FaOrd fac far params P es) {pre rest : List Ev} {e : Ev}
    (he : es = pre ++ e :: rest) : GoodFa fac far params (P ++ pre) e := by
  subst he
  exact ((faOrd_append pre (e :: rest)).mp h).2.1

theorem faOrd_inK {P : List Ev} {c : V} {o : Out} (h : FaOrd fac far params (P ++ [.inK c]) (evsC o)) :
    FaOrd fac far params P (evsC (o.pre [.inK c])) := by
  cases o with
  | stuck => simp [Out.pre, evsC, FaOrd]
  | fall es | ret es _ =>
    simp only [Out.pre, evsC, List.singleton_append, FaOrd] at h ⊢
    exact ⟨goodFa_none fun _ _ h ↦ h, h⟩

theorem pick_faOrd {P : List Ev} {seen : List (ℕ × List V)} {N : Compiler.VMap Unit} (hI : FaInv params P seen N)
    {x : V} {args rets : List V} (h : facSeenK fac seen N args = true) :
    ∀ (fs : List FnId) (j : ℕ), FaOrd fac far params P (evsC (pick σ x args rets j fs))
  | [], _ => by simp [pick, evsC, FaOrd]
  | g :: fs, j => by
    unfold pick
    split_ifs
    · exact ⟨goodFa_call hI h, trivial⟩
    · exact pick_faOrd hI h fs (j + 1)

/-- A statement falling through after `P` leaves the frame run it ran and the values it names seen. -/
theorem faInv_step {P : List Ev} {seen : List (ℕ × List V)} {N : Compiler.VMap Unit} (hI : FaInv params P seen N)
    (s : Stmt) (hs : (snT N s).1 = true) {es : List Ev} (hw : walk1 σ s = .fall es) :
    FaInv params (P ++ es) (faAdd s ++ seen) (Compiler.nameAll N (snT N s).2) := by
  refine ⟨fun q hq ↦ ?_, (Compiler.walk1_sn (σ := σ) s hs hI.2 (by rw [hw]; rfl)).2 es hw⟩
  rcases List.mem_append.mp hq with hq | hq
  · cases s with
    | atom a =>
      simp only [walk1, Out.fall.injEq] at hw
      subst hw
      cases a with
      | frameAddr p run =>
        simp only [faAdd] at hq
        cases hb : (p.path.isEmpty && Nat.beq p.tag 0)
        · simp [hb] at hq
        · simp only [hb, Bool.cond_true, List.mem_singleton] at hq
          subst hq
          simp only [Bool.and_eq_true, List.isEmpty_iff, Nat.beq_eq] at hb
          obtain ⟨hpath, htag⟩ := hb
          obtain ⟨path, tag, idx⟩ := p
          simp only at hpath htag
          subst hpath htag
          exact List.mem_append_right _ (List.mem_singleton_self _)
      | _ => simp [faAdd] at hq
    | _ => simp [faAdd] at hq
  · exact (hI.app _).1 q hq

mutual
theorem faOrd1_path : ∀ (s : Stmt) {seen : List (ℕ × List V)} {N : Compiler.VMap Unit} {P : List Ev},
    faOrdS fac far seen N s = true → FaInv params P seen N → FaOrd fac far params P (evsC (walk1 σ s))
  | .atom a, seen, N, P, h, hI => by
    simp only [walk1, evsC, FaOrd, and_true]
    cases a with
    | load d p off => exact goodFa_load hI h
    | _ => exact goodFa_none fun _ _ h ↦ h
  | .ite c z n, seen, N, P, h, hI => by
    simp only [faOrdS, Bool.and_eq_true] at h
    rw [walk1]
    split_ifs
    · exact faOrd_inK (faOrdL_path z h.1 (hI.app _))
    · exact faOrd_inK (faOrdL_path n h.2 (hI.app _))
  | .match_ x arms, seen, N, P, h, hI => faOrdA_path x arms 0 h hI
  | .call g args rets, seen, N, P, h, hI => by
    simp only [walk1, evsC, FaOrd, and_true]
    exact goodFa_call hI h
  | .callIf c g args, seen, N, P, h, hI => by
    simp only [walk1, evsC, FaOrd, and_true]
    refine ⟨goodFa_none fun _ _ h ↦ h, ?_⟩
    split_ifs
    · exact goodFa_none fun _ _ h ↦ h
    · exact goodFa_call (hI.app _) h
  | .dispatch x fs args rets, seen, N, P, h, hI => pick_faOrd hI h fs 0
  | .ret _, _, _, _, _, _ => by simp [walk1, evsC, FaOrd]

theorem faOrdL_path : ∀ (ss : List Stmt) {seen : List (ℕ × List V)} {N : Compiler.VMap Unit} {P : List Ev},
    faOrdL fac far seen N ss = true → FaInv params P seen N → FaOrd fac far params P (evsC (walk σ ss))
  | [], _, _, _, _, _ => by simp [walk, evsC, FaOrd]
  | s :: ss, seen, N, P, h, hI => by
    simp only [faOrdL, Bool.and_eq_true] at h
    obtain ⟨⟨h0, hs⟩, h2'⟩ := h
    have h1 := faOrd1_path s h0 hI
    rw [walk]
    cases hw : walk1 σ s with
    | stuck => simp [Out.seq, evsC, FaOrd]
    | ret es vs =>
      rw [hw] at h1
      simpa [Out.seq, evsC] using h1
    | fall es =>
      rw [hw] at h1
      have h2 := faOrdL_path ss h2' (faInv_step hI s hs hw)
      simp only [evsC] at h1
      cases hk : walk σ ss with
      | stuck => simp [Out.seq, Out.pre, evsC, FaOrd]
      | fall es2 | ret es2 _ =>
        rw [hk] at h2
        simp only [Out.seq, Out.pre, evsC] at h2 ⊢
        exact (faOrd_append es es2).mpr ⟨h1, h2⟩

theorem faOrdA_path (x : V) : ∀ (arms : List (List Stmt)) (j : ℕ) {seen : List (ℕ × List V)}
    {N : Compiler.VMap Unit} {P : List Ev}, faOrdA fac far seen N arms = true → FaInv params P seen N →
      FaOrd fac far params P (evsC (walkArms σ x j arms))
  | [], _, _, _, _, _, _ => by simp [walkArms, evsC, FaOrd]
  | b :: as, j, seen, N, P, h, hI => by
    simp only [faOrdA, Bool.and_eq_true] at h
    unfold walkArms
    split_ifs
    · exact faOrdL_path b h.1 hI
    · exact faOrdA_path x as (j + 1) h.2 hI
end

/-- **On a returning path, each event naming a frame run cell comes after its `frameAddr`**, the run's values named
before it. -/
theorem faOrd_ret {H : HCert} {fn : Fn} (h : faOrdB H fn = true) {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) {pre rest : List Ev} {e : Ev} (he : es = pre ++ e :: rest) :
    GoodFa H.fac H.far fn.params pre e := by
  rcases Bool.or_eq_true _ _ ▸ h with h | h
  · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    refine goodFa_none fun kp k hk ↦ ?_
    rw [h.1, h.2] at hk
    unfold EvFaK at hk
    split at hk <;> simp at hk
  have h2 := faOrdL_path (σ := σ) (params := fn.params) fn.body h (P := [])
    ⟨fun q hq ↦ (by cases hq), fun v hv ↦ by
      rcases (Compiler.contains_nameAll fn.params {} v).mp hv with hv | hv
      · exact Or.inl hv
      · simp [Compiler.KMap.contains] at hv⟩
  rw [hw] at h2
  simpa using faOrd_at h2 he

end

end

end LeanVM.Guest.CoreMode
