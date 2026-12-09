/-
  LeanVM.Guest.B2C.CplSpecT

  What B2's completeness check of one compiled function gives of a run's trace: every step a step of
  the function's code or of a callee's run, every `KECCAK` atom of the path executed.
-/

module

public import LeanVM.Guest.B2C.CplSpec
public import LeanVM.Guest.B2C.CountT

/-!
# The completeness check's trace

`CplRunT j` strengthens `CplRun j` (`CplRunT.cplRun`) to a traced run (`RunT`): for any predicate `P`
on registers that the function's offsets at its frame satisfy and that its callees' runs satisfy
(`KidsRunT`, each entered callee's `KECCAK` steps its occurrences `Dk i`), the instance's run satisfies
`P` and its `KECCAK` steps are, in order, its path's `KECCAK` atom occurrences, an entered call's callee's
at its call (`evOccs`), each at its instruction with its values' words at their cells (`KOcc.At`).
-/

namespace LeanVM.Guest.B2C

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- **`ins` is function `j`'s instruction for the `KECCAK` atom `.keccak msgs tok outs imm flags`**:
the offset `KECCAK` with the atom's immediate and flags, its nine message cells, its token cell (when
linked) and its output cells the atom's values' cells, the cells it writes among its outputs'. -/
def KeccakOf (j : ℕ) (msgs : List V) (tok : V) (outs : List V) (imm : ℕ) (flags : KeccakFlags)
    (ins : OffsetInstruction) : Prop :=
  ∃ m0 m1 m2 m3 m4 m5 run b8 tok' out : ℕ, ins = .keccak m0 m1 m2 m3 m4 m5 run b8 tok' out imm flags ∧
    msgs.length = 9 ∧ (∀ c : Fin 9, keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c = cellJ j (msgs.getD c default)) ∧
    (flags.linked = true → tok' = cellJ j tok) ∧
    (∀ n < outs.length, out + n = cellJ j (outs.getD n default)) ∧
    ((flags.sw.isSome || flags.w0) = true → 1 ≤ outs.length) ∧
    ((flags.sw.isSome || flags.w1) = true → 2 ≤ outs.length) ∧ (flags.more = true → 3 ≤ outs.length)

/-- **A `KECCAK` atom occurrence**: an instance of function `j` at frame `fp` with valuation `σ`, and
the atom's fields. -/
structure KOcc where
  j : ℕ
  fp : ℕ
  σ : Val
  msgs : List V
  tok : V
  outs : List V
  imm : ℕ
  flags : KeccakFlags

/-- **The registers of an occurrence's instruction**, the program's at its offset, its values' words at their
cells of `L`. -/
def KOcc.At {κ : ℕ} (L : MemoryImage κ) (o : KOcc) (r : Registers K) : Prop :=
  (∃ p ins, (fnOf o.j).code[p]? = some ins ∧
    guestProgram.fetch (addressOfIndex ((fnOf o.j).entryPc + p)) = some ins.toLeanIsaInstruction ∧
    KeccakOf o.j o.msgs o.tok o.outs o.imm o.flags ins ∧
    r = ⟨addressOfIndex ((fnOf o.j).entryPc + p), addressOfIndex o.fp⟩) ∧
  ∀ v ∈ o.msgs ++ o.tok :: o.outs, L.read (addressOfIndex (o.fp + cellJ o.j v)) = some (o.σ v)

/-- The occurrences of one event of function `j`'s instance: a `KECCAK` atom its own, an entered call
its callee's, `Dk n` for its call index `n`. -/
def evOcc (j fp : ℕ) (σ : Val) (Dk : ℕ → List KOcc) (n : ℕ) : Ev → List KOcc
  | .atom (.keccak msgs tok outs imm flags) => [⟨j, fp, σ, msgs, tok, outs, imm, flags⟩]
  | .call .. => Dk n
  | _ => []

/-- **The occurrences of events**, their calls from the `n`-th on. -/
def evOccs (j fp : ℕ) (σ : Val) (Dk : ℕ → List KOcc) : ℕ → List Ev → List KOcc
  | _, [] => []
  | n, e :: es => evOcc j fp σ Dk n e ++ evOccs j fp σ Dk (n + (calls [e]).length) es

/-- The demands of one event of function `j`'s instance on `L`: a `KECCAK` atom its occurrence's
(`KOcc.At`), an entered call its callee's, `Dk n` for its call index `n`. -/
def evDem {κ : ℕ} (L : MemoryImage κ) (j fp : ℕ) (σ : Val) (Dk : ℕ → List (Registers K → Prop)) (n : ℕ) :
    Ev → List (Registers K → Prop)
  | .atom (.keccak msgs tok outs imm flags) => [KOcc.At L ⟨j, fp, σ, msgs, tok, outs, imm, flags⟩]
  | .call .. => Dk n
  | _ => []

/-- **The demands of events**, their calls from the `n`-th on. -/
def evDems {κ : ℕ} (L : MemoryImage κ) (j fp : ℕ) (σ : Val) (Dk : ℕ → List (Registers K → Prop)) :
    ℕ → List Ev → List (Registers K → Prop)
  | _, [] => []
  | n, e :: es => evDem L j fp σ Dk n e ++ evDems L j fp σ Dk (n + (calls [e]).length) es

section

variable {j fp : ℕ} {σ : Val} {Dk : ℕ → List KOcc}

theorem evDems_append {κ : ℕ} {L : MemoryImage κ} {Dk : ℕ → List (Registers K → Prop)} : ∀ (n : ℕ) (e1 e2 : List Ev),
    evDems L j fp σ Dk n (e1 ++ e2) = evDems L j fp σ Dk n e1 ++ evDems L j fp σ Dk (n + (calls e1).length) e2
  | n, [], e2 => by simp [evDems, calls]
  | n, e :: e1, e2 => by
    rw [List.cons_append, evDems, evDems, evDems_append _ e1 e2, List.append_assoc]
    congr 3
    have h := List.filterMap_append (f := Ev.call?) (l := [e]) (l' := e1)
    simp only [List.singleton_append] at h
    simp only [calls, h, List.length_append]
    omega

theorem evDems_single {κ : ℕ} {L : MemoryImage κ} {Dk : ℕ → List (Registers K → Prop)} (n : ℕ) (e : Ev) :
    evDems L j fp σ Dk n [e] = evDem L j fp σ Dk n e := by
  simp [evDems]

theorem evDems_inK {κ : ℕ} {L : MemoryImage κ} {Dk : ℕ → List (Registers K → Prop)} (n : ℕ) (cv : V)
    (es : List Ev) : evDems L j fp σ Dk n (.inK cv :: es) = evDems L j fp σ Dk n es := by
  rw [evDems, show (calls [Ev.inK cv]).length = 0 from rfl, Nat.add_zero]
  rfl

theorem calls_inK (pre : List Ev) (cv : V) : (calls (pre ++ [.inK cv])).length = (calls pre).length := by
  simp [calls, Ev.call?]

/-- The occurrences' demands are the events' demands, a callee's its occurrences'. -/
theorem evOccs_map {κ : ℕ} (L : MemoryImage κ) : ∀ (n : ℕ) (es : List Ev),
    (evOccs j fp σ Dk n es).map (KOcc.At L) = evDems L j fp σ (fun i ↦ (Dk i).map (KOcc.At L)) n es
  | n, [] => rfl
  | n, e :: es => by
    rw [evOccs, evDems, List.map_append, evOccs_map L _ es]
    congr 1
    cases e with
    | atom a => cases a <;> rfl
    | _ => rfl

theorem evOccs_append : ∀ (n : ℕ) (e1 e2 : List Ev),
    evOccs j fp σ Dk n (e1 ++ e2) = evOccs j fp σ Dk n e1 ++ evOccs j fp σ Dk (n + (calls e1).length) e2
  | n, [], e2 => by simp [evOccs, calls]
  | n, e :: e1, e2 => by
    rw [List.cons_append, evOccs, evOccs, evOccs_append _ e1 e2, List.append_assoc]
    congr 3
    have h := List.filterMap_append (f := Ev.call?) (l := [e]) (l' := e1)
    simp only [List.singleton_append] at h
    simp only [calls, h, List.length_append]
    omega

theorem evOccs_single (n : ℕ) (e : Ev) : evOccs j fp σ Dk n [e] = evOcc j fp σ Dk n e := by
  simp [evOccs]

/-- **An occurrence of events** is one of their `KECCAK` atoms or a callee's. -/
theorem mem_evOccs : ∀ (n : ℕ) (es : List Ev) {o : KOcc}, o ∈ evOccs j fp σ Dk n es →
    (o.j = j ∧ o.fp = fp ∧ o.σ = σ ∧ Ev.atom (.keccak o.msgs o.tok o.outs o.imm o.flags) ∈ es) ∨ ∃ i, o ∈ Dk i
  | n, [], o, h => by simp [evOccs] at h
  | n, e :: es, o, h => by
    rw [evOccs, List.mem_append] at h
    rcases h with h | h
    · cases e with
      | atom a =>
        cases a with
        | keccak msgs tok outs imm flags =>
          simp only [evOcc, List.mem_singleton] at h
          subst h
          exact Or.inl ⟨rfl, rfl, rfl, List.mem_cons_self⟩
        | _ => simp [evOcc] at h
      | call f args rets => exact Or.inr ⟨n, h⟩
      | inK _ => simp [evOcc] at h
      | skip _ _ => simp [evOcc] at h
    · rcases mem_evOccs _ es h with ⟨h1, h2, h3, h4⟩ | h
      · exact Or.inl ⟨h1, h2, h3, List.mem_cons_of_mem _ h4⟩
      · exact Or.inr h

/-- A `KECCAK` atom of the events is an occurrence. -/
theorem evOccs_mem_atom {msgs : List V} {tok : V} {outs : List V} {imm : ℕ} {flags : KeccakFlags} :
    ∀ (n : ℕ) (es : List Ev), Ev.atom (.keccak msgs tok outs imm flags) ∈ es →
      ⟨j, fp, σ, msgs, tok, outs, imm, flags⟩ ∈ evOccs j fp σ Dk n es
  | n, [], h => by simp at h
  | n, e :: es, h => by
    rw [evOccs, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (by simp [evOcc])
    · exact Or.inr (evOccs_mem_atom _ es h)

/-- An entered call's callee's occurrences are occurrences. -/
theorem evOccs_mem_kid {o : KOcc} : ∀ (n : ℕ) (es : List Ev) (i : ℕ) (c : Call), (calls es)[i]? = some c →
    c.taken = true → o ∈ Dk (n + i) → o ∈ evOccs j fp σ Dk n es
  | n, [], i, c, h, _, _ => by simp [calls] at h
  | n, e :: es, i, c, h, ht, ho => by
    rw [evOccs, List.mem_append]
    cases e with
    | atom a =>
      have e1 : calls (Ev.atom a :: es) = calls es := rfl
      have e2 : (calls [Ev.atom a]).length = 0 := rfl
      rw [e1] at h
      rw [e2, Nat.add_zero]
      exact Or.inr (evOccs_mem_kid _ es i c h ht ho)
    | inK v =>
      have e1 : calls (Ev.inK v :: es) = calls es := rfl
      have e2 : (calls [Ev.inK v]).length = 0 := rfl
      rw [e1] at h
      rw [e2, Nat.add_zero]
      exact Or.inr (evOccs_mem_kid _ es i c h ht ho)
    | call f args rets =>
      cases i with
      | zero => exact Or.inl (by simpa [evOcc] using ho)
      | succ i =>
        refine Or.inr (evOccs_mem_kid _ es i c (by simpa [calls, Ev.call?] using h) ht ?_)
        simpa [calls, Ev.call?, Nat.add_assoc, Nat.add_comm 1 i] using ho
    | skip f args =>
      cases i with
      | zero =>
        simp only [calls, Ev.call?, List.filterMap_cons, List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        simp at ht
      | succ i =>
        refine Or.inr (evOccs_mem_kid _ es i c (by simpa [calls, Ev.call?] using h) ht ?_)
        simpa [calls, Ev.call?, Nat.add_assoc, Nat.add_comm 1 i] using ho

end

/-- **The callees on a path run, traced**: `KidsRun` with each entered callee's run a `RunT` by `P`,
its `KECCAK` steps meeting the demands `Dk i`. -/
def KidsRunT {κ : ℕ} (L : MemoryImage κ) (P : Registers K → Prop) (Dk : ℕ → List (Registers K → Prop)) (σ : Val)
    (es : List Ev) (kfps : List ℕ) (ck : List (Opcode → ℕ)) : Prop :=
  ck.length = (calls es).length ∧ ∀ (i : ℕ) (c : Call) (kfp : ℕ), (calls es)[i]? = some c → kfps[i]? = some kfp →
    c.taken = true → (∃ r, retRegs L (addressOfIndex kfp) = some r ∧
      RunT guestProgram L P (Dk i) ⟨addressOfIndex (entryOf c.f), addressOfIndex kfp⟩ r
        (ck.getD i 0)) ∧
      ∀ k (hk : k < c.rets.length), L.read (addressOfIndex (kfp + (2 + c.args.length + k))) = some (σ c.rets[k])

/-- **What the completeness check gives of function `j`'s trace**: `CplRun`'s run, for any `P` the
function's offsets at its frame and its callees' runs satisfy, satisfying `P`, its `KECCAK` steps the
path's occurrences (`evOccs`). -/
def CplRunT (j : ℕ) : Prop :=
  ∀ {P : Registers K → Prop} {Dk : ℕ → List (Registers K → Prop)} {κ : ℕ} (L : MemoryImage κ), κ ≤ 32 →
    JTHolds glob L → (∀ q ∈ Memory.tableCells, L.read (addressOfIndex q.1) = some q.2) → ∀ (fp : ℕ), (j = 1 →
        fp = 0) →
    ∀ (σ : Val) (es : List Ev) (vs : List V), walk σ (coreOf j).body = .ret es vs →
    (∀ e ∈ es, e.Holds (Reader.freeOf L.read) σ) → ∀ (kfps : List ℕ) (hdr : E × E),
    FrameHolds L j fp σ es vs kfps hdr → ∀ ck : List (Opcode → ℕ), KidsRunT L P Dk σ es kfps ck →
    (∀ p < (fnOf j).code.length, P ⟨addressOfIndex ((fnOf j).entryPc + p), addressOfIndex fp⟩) →
    ∃ (r : Registers K) (c : Opcode → ℕ), (if j = 1 then r = Registers.final guestProgram else
        retRegs L (addressOfIndex fp) = some r) ∧
      RunT guestProgram L P (evDems L j fp σ Dk 0 es)
        ⟨addressOfIndex (fnOf j).entryPc, addressOfIndex fp⟩ r c ∧
      (∀ op, c op ≤ pathCount j σ op + (ck.map (· op)).sum) ∧
      ∀ k (hk : k < vs.length),
        L.read (addressOfIndex (fp + (2 + (coreOf j).params.length + k))) = some (σ vs[k])

/-- A counted run is traced by `True`, its `KECCAK` steps demanding themselves. -/
theorem RunC.runT {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {s t : Registers K} {c : Opcode → ℕ}
    (h : RunC prog L s t c) : ∃ D, RunT prog L (fun _ ↦ True) D s t c := by
  obtain ⟨n, h1, h2⟩ := h
  refine ⟨(keccakStepsInRun prog L n s).map fun r' r ↦ r = r', n, h1, h2, fun _ _ _ _ ↦ trivial, ?_⟩
  rw [List.forall₂_map_left_iff]
  exact List.forall₂_same.mpr fun _ _ ↦ rfl

/-- **`CplRunT` gives `CplRun`.** -/
theorem CplRunT.cplRun {j : ℕ} (h : CplRunT j) : CplRun j := by
  intro κ L hκ hjt htab fp hfp σ es vs hw hev kfps hdr hfh ck hk
  have hD : ∀ i, ∃ D : List (Registers K → Prop), ∀ (c : Call) (kfp : ℕ), (calls es)[i]? = some c →
      kfps[i]? = some kfp → c.taken = true → ∃ r, retRegs L (addressOfIndex kfp) = some r ∧
        RunT guestProgram L (fun _ ↦ True) D ⟨addressOfIndex (entryOf c.f), addressOfIndex kfp⟩ r (ck.getD i 0) := by
    intro i
    by_cases hx : ∃ c kfp, (calls es)[i]? = some c ∧ kfps[i]? = some kfp ∧ c.taken = true
    · obtain ⟨c, kfp, hc, hkf, ht⟩ := hx
      obtain ⟨⟨r, hr, hrun⟩, -⟩ := hk.2 i c kfp hc hkf ht
      obtain ⟨D, hD⟩ := hrun.runT
      refine ⟨D, fun c' kfp' hc' hkf' _ ↦ ?_⟩
      obtain rfl := Option.some.inj (hc.symm.trans hc')
      obtain rfl := Option.some.inj (hkf.symm.trans hkf')
      exact ⟨r, hr, hD⟩
    · exact ⟨[], fun c kfp hc hkf ht ↦ absurd ⟨c, kfp, hc, hkf, ht⟩ hx⟩
  choose Dk hDk using hD
  obtain ⟨r, c, hr, hrun, hc, hv⟩ := h (Dk := Dk) L hκ hjt htab fp hfp σ es vs hw hev kfps hdr hfh ck
    ⟨hk.1, fun i c kfp hc hkf ht ↦ ⟨hDk i c kfp hc hkf ht, (hk.2 i c kfp hc hkf ht).2⟩⟩ fun _ _ ↦ trivial
  exact ⟨r, c, hr, hrun.runC, hc, hv⟩

end
end LeanVM.Guest.B2C
