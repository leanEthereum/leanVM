/-
  LeanVM.Guest.Bridge.Marks

  The entries a call tree pops flagged by the `KECCAK` taking a hinted value that follows them (`Tree.fpops`), and
  its marks (`Tree.marks`): those entries and its `KECCAK` atoms, in the order of their events; the tree track keeps
  the flagged entries done (`TrackF`).
-/

module

public import LeanVM.Guest.Bridge.Track

/-!
# Flagged entries and marks

An entry an atom pops is **flagged** when the events after the atom begin with a `KECCAK` atom taking a hinted
value (`nextFree`). `Tree.fpops` lists a tree's flagged entries, `Tree.marks` its entries with their flags and its
`KECCAK` atoms (`Mark.kec`, with whether it takes a hinted value), each by its events in order, an entered call's
callee's at its call event (`evFL`, `evML`), as `B2C.treeOccs` lists the `KECCAK` atoms; a phantom has none. The
marks' entries are the flagged entries (`marks_popF`), and a flagged entry's mark is followed at once by a `KECCAK`
taking a hinted value (`marks_flagOk`).

`TrackF T done doneF st`: the flagged entries done `doneF` are the entries done `done` flagged, and followed by the
frames' flagged remainders (`Ent.remF`) they are the tree's. Every move keeps it (`TrackF.move`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-- Whether events begin with a `KECCAK` atom taking a hinted value. -/
def nextFree : List Ev → Bool
  | .atom (.keccak _ _ _ _ flags) :: _ => flags.free
  | _ => false

/-- **The flagged entries one event pops**: an atom's, flagged when the events `es` after it begin with a `KECCAK`
atom taking a hinted value; an entered call's callee's (`Dk n`, `n` its call index); none for another. -/
def evF (rd : Reader) (σ : Val) (Dk : ℕ → List (Pop × Bool)) (n : ℕ) (es : List Ev) : Ev → List (Pop × Bool)
  | .atom a => (a.pops rd σ).map (·, nextFree es)
  | .call .. => Dk n
  | _ => []

/-- `evF` of events in order, the call index advancing at each frame set up. -/
def evFL (rd : Reader) (σ : Val) (Dk : ℕ → List (Pop × Bool)) : ℕ → List Ev → List (Pop × Bool)
  | _, [] => []
  | n, e :: es => evF rd σ Dk n es e ++ evFL rd σ Dk (n + (calls [e]).length) es

mutual
/-- **The flagged entries a call instance pops**, its callees' at their calls; a phantom pops nothing. -/
noncomputable def Tree.fpops (P : Core.Program) (rd : Reader) : Tree → List (Pop × Bool)
  | t@(.node _ σ _ kids) => evFL rd σ (fun i ↦ (Tree.fpopsKids P rd kids).getD i []) 0 (t.events P)
  | .phantom .. => []

/-- `Tree.fpops` of each callee. -/
noncomputable def Tree.fpopsKids (P : Core.Program) (rd : Reader) : List Tree → List (List (Pop × Bool))
  | [] => []
  | k :: ks => k.fpops P rd :: Tree.fpopsKids P rd ks
end

/-- **A mark**: an entry popped, with its flag; or a `KECCAK` atom, with whether it takes a hinted value. -/
inductive Mark where
  | pop (p : Pop) (fl : Bool)
  | kec (free : Bool)

/-- A `KECCAK` atom's mark. -/
def kecM : Atom → List Mark
  | .keccak _ _ _ _ flags => [.kec flags.free]
  | _ => []

/-- **The marks of one event**: an atom's entries flagged as `evF` flags them, then its `KECCAK` mark; an entered
call's callee's (`Dk n`); none for another. -/
def evM (rd : Reader) (σ : Val) (Dk : ℕ → List Mark) (n : ℕ) (es : List Ev) : Ev → List Mark
  | .atom a => (a.pops rd σ).map (fun p ↦ .pop p (nextFree es)) ++ kecM a
  | .call .. => Dk n
  | _ => []

/-- `evM` of events in order, the call index advancing at each frame set up. -/
def evML (rd : Reader) (σ : Val) (Dk : ℕ → List Mark) : ℕ → List Ev → List Mark
  | _, [] => []
  | n, e :: es => evM rd σ Dk n es e ++ evML rd σ Dk (n + (calls [e]).length) es

mutual
/-- **The marks of a call instance**, its callees' at their calls; a phantom has none. -/
noncomputable def Tree.marks (P : Core.Program) (rd : Reader) : Tree → List Mark
  | t@(.node _ σ _ kids) => evML rd σ (fun i ↦ (Tree.marksKids P rd kids).getD i []) 0 (t.events P)
  | .phantom .. => []

/-- `Tree.marks` of each callee. -/
noncomputable def Tree.marksKids (P : Core.Program) (rd : Reader) : List Tree → List (List Mark)
  | [] => []
  | k :: ks => k.marks P rd :: Tree.marksKids P rd ks
end

/-- A mark's entry and flag. -/
def Mark.popF : Mark → Option (Pop × Bool)
  | .pop p fl => some (p, fl)
  | .kec _ => none

/-- A `KECCAK` mark's flag. -/
def Mark.kecF : Mark → Option Bool
  | .pop .. => none
  | .kec b => some b

/-- **Each flagged entry's mark is followed at once by a `KECCAK` taking a hinted value.** -/
def FlagOk (M : List Mark) : Prop :=
  ∀ M1 p M2, M = M1 ++ .pop p true :: M2 → ∃ M3, M2 = .kec true :: M3

end

public section

variable {P : Core.Program} {rd : Reader}

/-! ## The marks' entries -/

theorem fpopsKids_getD (P : Core.Program) (rd : Reader) :
    ∀ (ks : List Tree) (i : ℕ), (Tree.fpopsKids P rd ks).getD i [] = (ks[i]?.map (Tree.fpops P rd)).getD []
  | [], _ => by simp [Tree.fpopsKids]
  | k :: ks, 0 => by simp [Tree.fpopsKids]
  | k :: ks, i + 1 => by
    simp only [Tree.fpopsKids, List.getD_cons_succ, List.getElem?_cons_succ]
    exact fpopsKids_getD P rd ks i

theorem popF_atom (rd : Reader) (σ : Val) (a : Atom) (fl : Bool) :
    ((a.pops rd σ).map (fun p ↦ Mark.pop p fl) ++ kecM a).filterMap Mark.popF = (a.pops rd σ).map (·, fl) := by
  rw [List.filterMap_append]
  have h2 : (kecM a).filterMap Mark.popF = [] := by cases a <;> rfl
  rw [h2, List.append_nil]
  induction a.pops rd σ <;> simp_all [Mark.popF]

theorem evML_popF {σ : Val} {DkM : ℕ → List Mark} {DkF : ℕ → List (Pop × Bool)}
    (h : ∀ i, (DkM i).filterMap Mark.popF = DkF i) :
    ∀ (n : ℕ) (es : List Ev), (evML rd σ DkM n es).filterMap Mark.popF = evFL rd σ DkF n es
  | _, [] => rfl
  | n, e :: es => by
    rw [evML, evFL, List.filterMap_append, evML_popF h _ es]
    congr 1
    cases e with
    | atom a => exact popF_atom rd σ a _
    | call => exact h n
    | inK | skip => rfl

mutual
/-- **The marks' entries are the flagged entries.** -/
theorem marks_popF : ∀ t : Tree, (t.marks P rd).filterMap Mark.popF = t.fpops P rd
  | t@(.node f σ bufs kids) => by
    rw [Tree.marks, Tree.fpops]
    exact evML_popF (fun i ↦ marksKids_popF kids i) 0 _
  | .phantom .. => by rw [Tree.marks, Tree.fpops]; rfl

theorem marksKids_popF : ∀ (ks : List Tree) (i : ℕ),
    ((Tree.marksKids P rd ks).getD i []).filterMap Mark.popF = (Tree.fpopsKids P rd ks).getD i []
  | [], _ => by simp [Tree.marksKids, Tree.fpopsKids]
  | k :: ks, 0 => by simp only [Tree.marksKids, Tree.fpopsKids, List.getD_cons_zero]; exact marks_popF k
  | k :: ks, i + 1 => by
    simp only [Tree.marksKids, Tree.fpopsKids, List.getD_cons_succ]; exact marksKids_popF ks i
end

/-! ## The flags -/

theorem flagOk_nil : FlagOk [] := fun M1 p M2 h ↦ by
  have := congrArg List.length h; simp at this

/-- Marks with no flagged entry. -/
theorem flagOk_of_none {M : List Mark} (h : ∀ p, Mark.pop p true ∉ M) : FlagOk M := fun M1 p M2 hM ↦
  absurd (by rw [hM]; simp) (h p)

theorem FlagOk.append {A B : List Mark} (hA : FlagOk A) (hB : FlagOk B) : FlagOk (A ++ B) := by
  intro M1 p M2 h
  rcases List.append_eq_append_iff.mp h with ⟨a', -, hB'⟩ | ⟨c', hA', hB'⟩
  · exact hB a' p M2 hB'
  · cases c' with
    | nil =>
      simp only [List.nil_append] at hB'
      exact hB [] p M2 (by rw [← hB']; rfl)
    | cons x c'' =>
      simp only [List.cons_append, List.cons.injEq] at hB'
      obtain ⟨rfl, rfl⟩ := hB'
      obtain ⟨M3, hM3⟩ := hA M1 p c'' hA'
      exact ⟨M3 ++ B, by rw [hM3]; rfl⟩

theorem flagOk_cons_kec {p : Pop} {M : List Mark} (h : FlagOk (.kec true :: M)) :
    FlagOk (.pop p true :: .kec true :: M) := by
  intro M1 q M2 hM
  cases M1 with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hM
    exact ⟨M, hM.2.symm⟩
  | cons x M1 =>
    simp only [List.cons_append, List.cons.injEq] at hM
    exact h M1 q M2 hM.2

theorem pops_length_le (rd : Reader) (σ : Val) : ∀ a : Atom, (a.pops rd σ).length ≤ 1
  | .hint (.witness ..) | .hint (.keccakFree _) => by simp [Atom.pops, Core.Hint.pops]
  | .hint (.bits ..) | .hint (.bitsExp ..) | .hint (.digitsExp ..) | .hint (.windowsExp ..) | .hint (.limbs ..)
  | .hint (.log2Ceil ..) | .hint (.inverse ..) | .hint (.alloc ..) | .hint (.allocDyn ..) => by
    simp [Atom.pops, Core.Hint.pops]
  | .const .. | .add .. | .mul .. | .copy .. | .load .. | .assertEq .. | .assertNe .. | .rangeCheck ..
  | .assertInK .. | .keccak .. | .frameAddr .. | .touch .. => by simp [Atom.pops]

theorem evML_flagOk {σ : Val} {Dk : ℕ → List Mark} (h : ∀ i, FlagOk (Dk i)) :
    ∀ (n : ℕ) (es : List Ev), FlagOk (evML rd σ Dk n es)
  | _, [] => flagOk_nil
  | n, e :: es => by
    rw [evML]
    have ih := evML_flagOk (σ := σ) h (n + (calls [e]).length) es
    cases e with
    | call => exact (h n).append ih
    | inK | skip => exact flagOk_nil.append ih
    | atom a =>
      simp only [evM]
      cases hf : nextFree es with
      | false =>
        refine (flagOk_of_none fun p hp ↦ ?_).append ih
        rcases List.mem_append.mp hp with hp | hp
        · obtain ⟨q, -, hq⟩ := List.mem_map.mp hp; cases hq
        · cases a <;> simp [kecM] at hp
      | true =>
        match es, hf with
        | .atom (.keccak msgs tok outs imm flags) :: es', hf =>
          simp only [nextFree] at hf
          have hk : evML rd σ Dk (n + (calls [Ev.atom a]).length) (.atom (.keccak msgs tok outs imm flags) :: es') =
              .kec true :: evML rd σ Dk (n + (calls [Ev.atom a]).length) es' := by
            simp [evML, evM, Atom.pops, kecM, hf, calls, Ev.call?, List.filterMap_cons]
          rw [hk] at ih ⊢
          have hle := pops_length_le rd σ a
          cases hp : a.pops rd σ with
          | nil =>
            refine (flagOk_of_none fun p hp' ↦ ?_).append ih
            cases a <;> simp_all [kecM]
          | cons q qs =>
            rw [hp] at hle
            match qs, hle with
            | [], _ =>
              have hkm : kecM a = [] := by cases a <;> simp_all [Atom.pops, kecM]
              rw [hkm]
              exact flagOk_cons_kec ih

mutual
/-- **A flagged entry's mark is followed at once by a `KECCAK` taking a hinted value.** -/
theorem marks_flagOk : ∀ t : Tree, FlagOk (t.marks P rd)
  | .node f σ bufs kids => by
    rw [Tree.marks]
    exact evML_flagOk (fun i ↦ marksKids_flagOk kids i) 0 _
  | .phantom .. => by rw [Tree.marks]; exact flagOk_nil

theorem marksKids_flagOk : ∀ (ks : List Tree) (i : ℕ), FlagOk ((Tree.marksKids P rd ks).getD i [])
  | [], _ => by simp only [Tree.marksKids, List.getD_nil]; exact flagOk_nil
  | k :: ks, 0 => by simp only [Tree.marksKids, List.getD_cons_zero]; exact marks_flagOk k
  | k :: ks, i + 1 => by simp only [Tree.marksKids, List.getD_cons_succ]; exact marksKids_flagOk ks i
end

end

end LeanVM.Guest.Memory

namespace LeanVM.Guest.Bridge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

variable (P : Core.Program) (rd : Reader)

/-- **What is left of a frame's flagged entries**: its events left, its callees by call index. -/
noncomputable def Ent.remF (e : Ent) : List (Pop × Bool) :=
  evFL rd e.σ (fun i ↦ (e.I.t.kids[i]?.map (Tree.fpops P rd)).getD []) e.nc e.es

/-- What is left of the stack's flagged entries, top first. -/
noncomputable def remSF (st : List Ent) : List (Pop × Bool) := st.flatMap (Ent.remF P rd)

/-- **The flagged track**: the flagged entries done are the entries done flagged, and followed by the frames'
flagged remainders they are the tree's. -/
def TrackF (T : Tree) (done : List Pop) (doneF : List (Pop × Bool)) (st : List Ent) : Prop :=
  doneF.map Prod.fst = done ∧ doneF ++ remSF P rd st = T.fpops P rd

end

public section

variable {P : Core.Program} {rd : Reader} {Is : List Inst}

@[simp] theorem calls_atom1 (a : Atom) : calls [Ev.atom a] = [] := rfl

@[simp] theorem calls_inK1 (c : V) : calls [Ev.inK c] = [] := rfl

theorem adv_nc' (e : Ent) (ps : List Stmt) {δ rest : List Ev} (hes : e.es = δ ++ rest) :
    (e.adv ps δ.length).nc = e.nc + (calls δ).length := by
  simp only [Ent.nc, Ent.adv, hes, List.take_left, calls_append', List.length_append]

/-- Atoms that pop nothing have no flagged entries. -/
theorem evFL_atoms_nil {as : List Atom} (has : ∀ a ∈ as, ∀ rd σ, a.pops rd σ = []) (σ : Val)
    (Dk : ℕ → List (Pop × Bool)) : ∀ n, evFL rd σ Dk n (as.map Ev.atom) = [] := by
  induction as with
  | nil => intro n; rfl
  | cons a as ih =>
    intro n
    rw [List.map_cons, evFL, ih (fun b hb ↦ has b (List.mem_cons_of_mem _ hb))]
    simp [evF, has a List.mem_cons_self]

theorem evFL_cons (σ : Val) (Dk : ℕ → List (Pop × Bool)) (n : ℕ) (e : Ev) (es : List Ev) :
    evFL rd σ Dk n (e :: es) = evF rd σ Dk n es e ++ evFL rd σ Dk (n + (calls [e]).length) es := rfl

/-- Events with no atom and no call entered pop nothing, their skips advancing the call index. -/
theorem evFL_quiet (σ : Val) (Dk : ℕ → List (Pop × Bool)) : ∀ (evs rest : List Ev) (n : ℕ),
    (∀ x ∈ evs, (∀ a, x ≠ .atom a) ∧ ∀ f args rets, x ≠ .call f args rets) →
      evFL rd σ Dk n (evs ++ rest) = evFL rd σ Dk (n + (calls evs).length) rest
  | [], rest, n, _ => by simp [calls]
  | x :: evs, rest, n, h => by
    rw [List.cons_append, evFL_cons, evFL_quiet σ Dk evs rest _ fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]
    obtain ⟨h1, h2⟩ := h x List.mem_cons_self
    have hx : evF rd σ Dk n (evs ++ rest) x = [] := by
      cases x with
      | atom a => exact absurd rfl (h1 a)
      | call f a r => exact absurd rfl (h2 f a r)
      | inK | skip => rfl
    rw [hx, List.nil_append, show calls (x :: evs) = calls [x] ++ calls evs from calls_append' [x] evs,
      List.length_append, Nat.add_assoc]

/-- The frame's flagged remainder from its events. -/
theorem Ent.remF_eq (e : Ent) :
    e.remF P rd = evFL rd e.σ (fun i ↦ (e.I.t.kids[i]?.map (Tree.fpops P rd)).getD []) e.nc e.es := rfl

/-- **Past events with no atom and no call entered**, the frame's flagged remainder is unchanged. -/
theorem Ent.remF_quiet (e : Ent) (ps : List Stmt) {evs : List Ev} (he : e.es = evs ++ e.es.drop evs.length)
    (hq : ∀ x ∈ evs, (∀ a, x ≠ .atom a) ∧ ∀ f args rets, x ≠ .call f args rets) :
    e.remF P rd = (e.adv ps evs.length).remF P rd := by
  rw [Ent.remF_eq, Ent.remF_eq, adv_nc' e ps he, he, evFL_quiet _ _ _ _ _ hq]
  simp only [Ent.adv, Ent.σ]

/-- **Past an atom**, the frame's flagged remainder less the atom's entries. -/
theorem Ent.remF_atom (e : Ent) (ps : List Stmt) {a : Atom} {rest : List Ev} (he : e.es = .atom a :: rest) :
    e.remF P rd = (a.pops rd e.σ).map (·, nextFree rest) ++ (e.adv ps 1).remF P rd := by
  have hnc := adv_nc' e ps (δ := [.atom a]) (rest := rest) he
  simp only [List.length_singleton, calls, List.filterMap_cons, Ev.call?, List.filterMap_nil,
    List.length_nil, Nat.add_zero] at hnc
  rw [Ent.remF_eq, Ent.remF_eq, hnc, he, evFL_cons]
  simp [Ent.adv, Ent.σ, he, evF]

/-- **At a call entered**, past events with no atom and no call entered: the callee's flagged entries, then the
frame's past the call. -/
theorem Ent.remF_call (e : Ent) (ps : List Stmt) {evs rest : List Ev} {f : FnId} {args rets : List V}
    (he : e.es = evs ++ .call f args rets :: rest)
    (hq : ∀ x ∈ evs, (∀ a, x ≠ .atom a) ∧ ∀ f args rets, x ≠ .call f args rets) :
    e.remF P rd = (e.I.t.kids[e.nc + (calls evs).length]?.map (Tree.fpops P rd)).getD [] ++
      (e.adv ps (evs.length + 1)).remF P rd := by
  have he' : e.es = (evs ++ [.call f args rets]) ++ rest := by rw [he]; simp
  have hnc := adv_nc' e ps he'
  rw [List.length_append, List.length_singleton] at hnc
  rw [Ent.remF_eq, Ent.remF_eq, hnc, he, evFL_quiet _ _ _ _ _ hq, evFL_cons]
  have hr : (e.adv ps (evs.length + 1)).es = rest := by
    simp [Ent.adv, he']
  rw [hr, calls_append' evs [.call f args rets]]
  simp [evF, calls, Ev.call?, Ent.adv, Ent.σ, Nat.add_assoc]

/-- **A callee entered**: its frame's flagged remainder is its flagged entries. -/
theorem Ent.remF_enter {J : Inst} {fn : Fn} (hJ : ∃ f σ bufs kids, J.t = .node f σ bufs kids) :
    (Ent.enter P J fn).remF P rd = J.t.fpops P rd := by
  obtain ⟨f, σ, bufs, kids, hJt⟩ := hJ
  rw [Ent.remF_eq]
  simp only [Ent.enter, Ent.nc, Ent.σ, calls, List.filterMap_nil, List.length_nil]
  rw [hJt, Tree.fpops]
  congr 1
  funext i
  rw [fpopsKids_getD]
  rfl

/-- **An atom moved past**: its entries done, flagged by the events after it. -/
theorem TrackF.atom {T : Tree} {done : List Pop} {doneF : List (Pop × Bool)} {e : Ent} {st : List Ent} {a : Atom}
    {rest : List Ev} (h : TrackF P rd T done doneF (e :: st)) (ps : List Stmt) (hes : e.es = .atom a :: rest) :
    TrackF P rd T (done ++ a.pops rd e.σ) (doneF ++ (a.pops rd e.σ).map (·, nextFree rest)) (e.adv ps 1 :: st) := by
  obtain ⟨hd, hr⟩ := h
  refine ⟨by simp [hd, List.map_map, Function.comp_def], ?_⟩
  simp only [remSF, List.flatMap_cons] at hr ⊢
  rw [← hr, Ent.remF_atom e ps hes, List.append_assoc, List.append_assoc]

/-- **The moves keep the flagged track**, its flagged entries done extended. -/
theorem TrackF.move {T : Tree} {s s' : List Pop × List Ent} {doneF : List (Pop × Bool)}
    (hT : TrackOk P rd Is T s.1 s.2) (h : TrackF P rd T s.1 doneF s.2) (hm : Move P rd Is s s') :
    ∃ D, TrackF P rd T s'.1 (doneF ++ D) s'.2 := by
  obtain ⟨hd, hr⟩ := h
  have keep : ∀ {e e' : Ent} {st : List Ent}, s.2 = e :: st → e.remF P rd = e'.remF P rd →
      TrackF P rd T s.1 (doneF ++ []) (e' :: st) := fun {e e' st} hs he ↦ by
    refine ⟨by simpa using hd, ?_⟩
    rw [hs] at hr
    simp only [remSF, List.flatMap_cons, List.append_nil] at hr ⊢
    rwa [← he]
  have ents := hT.ents
  have path : ∀ {e : Ent} {st : List Ent}, s.2 = e :: st → ∃ vs, walk e.σ e.pos = .ret e.es vs := fun hs ↦ by
    obtain ⟨vs, -, h2⟩ := (ents _ (by rw [hs]; exact List.mem_cons_self)).path
    exact ⟨vs, h2⟩
  have taken : ∀ {e : Ent} {st : List Ent} {J : Inst} {evs rest : List Ev} {f : FnId} {args rets : List V},
      s.2 = e :: st → e.es = evs ++ .call f args rets :: rest → calls evs = [] → e.I.t.kids[e.nc]? = some J.t →
      ∃ f σ bufs kids, J.t = .node f σ bufs kids := fun {e st J evs rest f args rets} hs he hc hk ↦ by
    have hc' : calls e.es = ⟨f, args, rets, true⟩ :: calls rest := by
      rw [he, calls_append', hc]; rfl
    obtain ⟨k, -, hk', rv, hv⟩ := (ents _ (by rw [hs]; exact List.mem_cons_self)).head_kid hc'
    rw [hk] at hk'
    obtain rfl := Option.some.inj hk'
    simp only [ite_true] at hv
    rcases hJt : J.t with ⟨f', σ', bufs', kids'⟩ | ⟨f', σ'⟩
    · exact ⟨f', σ', bufs', kids', rfl⟩
    · rw [hJt] at hv; exact hv.elim
  cases hm with
  | @atom done e st a ps hpos =>
    obtain ⟨vs, hw⟩ := path rfl
    rw [hpos, walk_atom_cons] at hw
    obtain ⟨rest, -, hes⟩ := pre_eq_ret hw
    refine ⟨(a.pops rd e.σ).map (·, nextFree rest), ?_, ?_⟩
    · simp only [List.map_append, hd, List.map_map]
      congr 1
      exact List.map_id'' (fun _ ↦ rfl) _ |>.trans rfl
    · simp only [remSF, List.flatMap_cons] at hr ⊢
      rw [← hr, Ent.remF_atom e ps (hes ▸ rfl : e.es = .atom a :: rest), List.append_assoc, List.append_assoc]
  | @ite done e st c z n ps hpos =>
    obtain ⟨vs, hw⟩ := path rfl
    rw [hpos, walk_ite_cons] at hw
    obtain ⟨rest, -, hes⟩ := pre_eq_ret hw
    exact ⟨[], keep rfl (Ent.remF_quiet e _ (evs := [.inK c]) (by rw [hes]; rfl)
      (by simp))⟩
  | @arm done e st x arms ps k hk hpos hwa =>
    exact ⟨[], keep rfl (Ent.remF_quiet e _ (evs := []) (by simp) (by simp))⟩
  | @skip done e st c f args ps hpos h0 =>
    obtain ⟨vs, hw⟩ := path rfl
    rw [hpos, walk_callIf_cons, ite_eq_left h0] at hw
    obtain ⟨rest, -, hes⟩ := pre_eq_ret hw
    exact ⟨[], keep rfl (Ent.remF_quiet e _ (evs := [.inK c, .skip f args]) (by rw [hes]; rfl) (by simp))⟩
  | @call done e st f args rets ps J fn hpos hJ hk _ hf =>
    obtain ⟨vs, hw⟩ := path rfl
    rw [hpos, walk_call_cons] at hw
    obtain ⟨rest, -, hes⟩ := pre_eq_ret hw
    have he : e.es = [] ++ .call f args rets :: rest := hes
    have hn := taken rfl he rfl hk
    refine ⟨[], by simpa using hd, ?_⟩
    simp only [remSF, List.flatMap_cons, List.append_nil] at hr ⊢
    rw [Ent.remF_enter hn, ← List.append_assoc, ← hr, Ent.remF_call e ps he (by simp)]
    simp [hk, calls, List.filterMap]
  | @callIf done e st c f args ps J fn hpos h0 hJ hk _ hf =>
    obtain ⟨vs, hw⟩ := path rfl
    rw [hpos, walk_callIf_cons, ite_eq_right h0] at hw
    obtain ⟨rest, -, hes⟩ := pre_eq_ret hw
    have he : e.es = [.inK c] ++ .call f args [] :: rest := hes
    have hn := taken rfl he rfl hk
    refine ⟨[], by simpa using hd, ?_⟩
    simp only [remSF, List.flatMap_cons, List.append_nil] at hr ⊢
    rw [Ent.remF_enter hn, ← List.append_assoc, ← hr, Ent.remF_call e ps he (by simp)]
    simp [hk, calls, List.filterMap, Ev.call?]
  | @tail done e st c f args ps J fn hpos h0 hnil hJ hk _ hf =>
    obtain ⟨vs, hw⟩ := path rfl
    have hw0 := hw
    rw [hpos, walk_callIf_cons, ite_eq_right h0] at hw
    obtain ⟨rest, hps, hes⟩ := pre_eq_ret hw
    have he : e.es = [.inK c] ++ .call f args [] :: rest := hes
    have hn := taken rfl he rfl hk
    obtain ⟨as, has, rfl⟩ := hnil
    rw [walk_atoms_ret] at hps
    obtain rfl : as.map Ev.atom = rest := (Out.ret.inj hps).1
    refine ⟨[], by simpa using hd, ?_⟩
    simp only [remSF, List.flatMap_cons, List.append_nil] at hr ⊢
    rw [Ent.remF_enter hn, ← hr, Ent.remF_call e (as.map Stmt.atom ⧺ [.ret []]) he (by simp)]
    have hz : (e.adv (as.map Stmt.atom ⧺ [.ret []]) ([Ev.inK c].length + 1)).remF P rd = [] := by
      have hr' : (e.adv (as.map Stmt.atom ⧺ [.ret []]) ([Ev.inK c].length + 1)).es = as.map Ev.atom := by
        simp [Ent.adv, he]
      rw [Ent.remF_eq, hr']
      exact evFL_atoms_nil has _ _ _
    rw [hz]
    simp [hk, calls, List.filterMap, Ev.call?]
  | @dispatch done e st x fs args rets ps i J fn hi hpos hp hJ hk _ hf =>
    obtain ⟨vs, hw⟩ := path rfl
    rw [hpos, walk_dispatch_cons, hp, Out.seq] at hw
    obtain ⟨rest, -, hes⟩ := pre_eq_ret hw
    have he : e.es = [] ++ .call fs[i] args rets :: rest := hes
    have hn := taken rfl he rfl hk
    refine ⟨[], by simpa using hd, ?_⟩
    simp only [remSF, List.flatMap_cons, List.append_nil] at hr ⊢
    rw [Ent.remF_enter hn, ← List.append_assoc, ← hr, Ent.remF_call e ps he (by simp)]
    simp [hk, calls, List.filterMap]
  | @ret done e st vs ps hpos =>
    obtain ⟨vs', hw⟩ := path rfl
    rw [hpos, walk_ret_cons] at hw
    have hnil : e.es = [] := (Out.ret.inj hw).1.symm
    refine ⟨[], by simpa using hd, ?_⟩
    simp only [remSF, List.flatMap_cons, List.append_nil] at hr ⊢
    rwa [Ent.remF_eq, hnil, evFL, List.nil_append] at hr
  | @alloc done e st => exact ⟨[], keep rfl rfl⟩

/-- **Moves in turn keep the flagged track**, its flagged entries done extended. -/
theorem TrackF.moves {T : Tree} {s s' : List Pop × List Ent} {doneF : List (Pop × Bool)}
    (hT : TrackOk P rd Is T s.1 s.2) (h : TrackF P rd T s.1 doneF s.2)
    (hm : Relation.ReflTransGen (Move P rd Is) s s') : ∃ D, TrackF P rd T s'.1 (doneF ++ D) s'.2 := by
  induction hm with
  | refl => exact ⟨[], by simpa using h⟩
  | tail hm1 hm2 ih =>
    obtain ⟨D, hD⟩ := ih
    obtain ⟨D', hD'⟩ := TrackF.move (hT.moves hm1) hD hm2
    exact ⟨D ++ D', by simpa [List.append_assoc] using hD'⟩

/-- **The flagged track starts at `main`'s body**, nothing done. -/
theorem trackF_init {I : Inst} {fn : Fn} (hI : ∃ f σ bufs kids, I.t = .node f σ bufs kids) :
    TrackF P rd I.t [] [] [Ent.enter P I fn] := by
  refine ⟨rfl, ?_⟩
  simp only [remSF, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  exact Ent.remF_enter hI

end

end LeanVM.Guest.Bridge
