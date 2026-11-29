module

public import X86.Cfg.SimAt

/-!
# Symbolic cuts, phase 2: dirty ranges, born regions, outer ranges, inferred ghosts

`At2 k m0 fsz O c P g st` is `At` with the frame decided: memory differs from the entry's only in the cut's dirty
ranges (`Cut2.dirty`, in its own regions' coordinates) or in the function's outer ranges `O` (fixed from the entry: the
stack below the frame, the allocator's registry; the only abstract part, for symbolic lengths). Every region is apart
from every outer range; a born region (`Cut2.born`, allocated inside the function) was not data memory at the entry;
a label region's base is its label (`Cut2.labels`).

An edge (`edgeOk2`) infers the target's ghosts from the leaf where `B` names them directly (`infer`: a register holding
`.var j`, a region pointer, a word `.var j`), so `σ` lists only genuinely new values; it checks that the source's dirty
ranges and the leaf's writes lie in the target's (`covered`), and the born and label regions carry over. A region
from index `p` on is new at the edge (`Fresh2`).
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-- A cut with its frame: dirty ranges `(r, lo, hi)` in its regions, born regions, label regions. -/
structure Cut2 extends Cut where
  dirty : List (Nat × Nat × Nat) := []
  born : List Nat := []
  labels : List (Label × Nat) := []

/-- The cut's symbolic state, its label regions placed. -/
def Cut2.S (c : Cut2) : SState := { init (c.rs.map (·.2)) c.regs c.labels [] c.aliases with known := c.words }

/-- An address in one of the outer ranges. -/
def InOuter (O : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop := ∃ o ∈ O, InRange o.1 o.2 a

theorem Cut2.match_of [Labels] {c : Cut2} {g : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64}
    (hr : ∀ p ∈ c.regs, d.regs.get64 p.1 = p.2.eval (c.env g d ret))
    (hk : ∀ w ∈ c.words, ∀ i < w.n, d.dmem.get? ((c.env g d ret).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (c.env g d ret)) i))
    (hl : ∀ p ∈ c.labels, (c.env g d ret).base p.2 = (Labels.label p.1).toBitVec)
    (ha : ∀ p ∈ c.aliases, p.1.eval (c.env g d ret) = (c.env g d ret).base p.2.1 + BitVec.ofInt 64 p.2.2) :
    Match (c.env g d ret) c.S d :=
  { match_ofMachine (bounds := []) (regionsOk_map c.rs g) (allOf_of_forall hr) (allOf_of_forall hl) trivial
      (allOf_of_forall ha) with
    known := hk }

/-- The template without its labels. -/
theorem Cut2.match_cut [Labels] {c : Cut2} {env : Env} {d : MachineData} (h : Match env c.S d) :
    Match env c.toCut.S d :=
  ⟨h.regs, h.flags, h.regions, h.mem, fun _ _ hl => (by cases hl), h.bounds, h.aliases, h.outside, h.vregs, h.aligned,
    h.df, h.known⟩

/-! ## Inferred ghosts -/

/-- Ghosts `B`'s registers name directly: `.var j` the leaf's value, a pointer's base ghost the source's. -/
def inferRegs (A B : Cut) (S : SState) : List (Reg64 × Sym) → List (Nat × Sym)
  | [] => []
  | (r, .var j) :: ps => (match S.reg r with
      | some v => [(j, v)]
      | none => []) ++ inferRegs A B S ps
  | (r, .ptr rb o) :: ps => (match B.rs[rb]?, S.reg r with
      | some (v, _), some (.ptr ra o') => if o' = o then (match A.rs[ra]? with
          | some (u, _) => [(v, .var u)]
          | none => []) else []
      | _, _ => []) ++ inferRegs A B S ps
  | _ :: ps => inferRegs A B S ps

/-- Ghosts `B`'s words name directly, its regions mapped by `σ`. -/
def inferWords (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (S : SState) : List Write → List (Nat × Sym)
  | [] => []
  | w :: ws => (match w.v, rmap σ ex A B w.r with
      | .var j, some r' => (match findWrite r' w.off (S.mem ++ S.known) with
        | some (v, 0) => [(j, v)]
        | _ => [])
      | _, _ => []) ++ inferWords σ ex A B S ws

/-- Keep the pairs for ghosts from 18 on, outside `ex` and not yet given. -/
def newPairs (ex : List Nat) (σ l : List (Nat × Sym)) : List (Nat × Sym) :=
  l.filter fun q => decide (18 ≤ q.1) && !ex.contains q.1 && !σ.any (·.1 == q.1)

/-- `σ0`, then the ghosts `B` names directly. -/
def infer (σ0 : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (S : SState) : List (Nat × Sym) :=
  let σ1 := σ0 ++ newPairs ex σ0 (inferRegs A B S B.regs)
  σ1 ++ newPairs ex σ1 (inferWords σ1 ex A B S B.words)

/-! ## The checks -/

/-- `A`'s range `q` is empty or lies in a dirty range of `B` over the region `B` inherits from `q`'s. -/
def covered (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) (q : Nat × Nat × Nat) : Bool :=
  decide (q.2.2 ≤ q.2.1) || B.dirty.any fun d => rmap σ ex A.toCut B.toCut d.1 == some q.1 &&
    decide (d.2.1 ≤ q.2.1) && decide (q.2.2 ≤ d.2.2)

/-- `B`'s born regions: below `p`, inherited from a born region; from `p` on, new. -/
def bornOk (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) (p : Nat) : Bool :=
  B.born.all fun r => decide (p ≤ r) || match rmap σ ex A.toCut B.toCut r with
    | some r' => A.born.contains r'
    | none => false

/-- `B`'s label regions, inherited from the same label's. -/
def labelsOk (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) : Bool :=
  B.labels.all fun q => match rmap σ ex A.toCut B.toCut q.2 with
    | some r' => A.labels.lookup q.1 == some r'
    | none => false

/-- A walk's leaf `S` at `B`: the ghosts `infer` gives, registers, words, inherited regions, the frame. -/
def edgeOk2 (σ0 : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  let σ := infer σ0 [] A.toCut B.toCut S
  σ.all (fun q => decide (18 ≤ q.1)) && B.regs.all (regOk σ [] A.toCut B.toCut S) &&
    B.words.all (wordOk σ [] A.toCut B.toCut S) && inherits σ [] A.toCut B.toCut p && writesWithin S lim &&
    (A.dirty ++ lim).all (covered σ [] A B) && bornOk σ [] A B p && labelsOk σ [] A B

/-- `B`'s regions from `p` on, new at the edge: data memory now, not wrapping, apart from `B`'s others and the outer
ranges; a born one not data memory at the entry. -/
def Fresh2 (m0 d : MachineData) (O : List (BitVec 64 × Nat)) (B : Cut2) (g' : Nat → BitVec 64) (p : Nat) : Prop :=
  ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → Mapped d.dmem b n ∧ NoWrap b n ∧
    (∀ r2 b2 n2, r2 ≠ r → (B.regions g')[r2]? = some (b2, n2) → Apart b n b2 n2) ∧ (∀ o ∈ O, Apart b n o.1 o.2) ∧
    (r ∈ B.born → ∀ i < n, m0.dmem.get? (b + BitVec.ofNat 64 i) = none)

theorem fresh2_none {m0 d : MachineData} {O : List (BitVec 64 × Nat)} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}
    (h : B.rs.length ≤ p) : Fresh2 m0 d O B g' p := by
  intro r hr b n hb
  rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb
  cases hb

/-! ## Lemmas on ranges -/

theorem inLim_append {env : Env} {l1 l2 : List (Nat × Nat × Nat)} {a : BitVec 64} :
    InLim env (l1 ++ l2) a ↔ InLim env l1 a ∨ InLim env l2 a := by
  unfold InLim
  simp only [List.mem_append]
  constructor
  · rintro ⟨q, hq | hq, h⟩
    · exact .inl ⟨q, hq, h⟩
    · exact .inr ⟨q, hq, h⟩
  · rintro (⟨q, hq, h⟩ | ⟨q, hq, h⟩)
    · exact ⟨q, .inl hq, h⟩
    · exact ⟨q, .inr hq, h⟩

section
variable [Labels] {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut2} {g g' : Nat → BitVec 64} {d d' : MachineData}
  {ret ret' : BitVec 64}

/-- A covered range's bytes are in `B`'s dirty ranges. -/
theorem covered_spec (hv : GOk σ ex (A.env g d ret) g') {q : Nat × Nat × Nat} (h : covered σ ex A B q = true)
    {a : BitVec 64} (ha : InLim (A.env g d ret) [q] a) : InLim (B.env g' d' ret') B.dirty a := by
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := ha
  rw [List.mem_singleton] at hq'
  subst hq'
  simp only [covered, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨dd, hd, ⟨hr, hlo⟩, hhi⟩
  · omega
  · obtain ⟨b', nB, nA, hB, hA⟩ := rmap_spec hv hr
    have hA' : (A.regions g)[q'.1]? = some (b, sz) := hb
    rw [hA', Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨rfl, -⟩ := hA
    exact ⟨dd, hd, b, nB, hB, by omega, by omega⟩

theorem covered_all (hv : GOk σ ex (A.env g d ret) g') {l : List (Nat × Nat × Nat)}
    (h : l.all (covered σ ex A B) = true) {a : BitVec 64} (ha : InLim (A.env g d ret) l a) :
    InLim (B.env g' d' ret') B.dirty a := by
  obtain ⟨q, hq, hrest⟩ := ha
  exact covered_spec hv (List.all_eq_true.mp h q hq) ⟨q, List.mem_singleton_self _, hrest⟩

/-- An inherited region of `B` is a region of `A` at the same base, no larger. -/
theorem inherited (hv : GOk σ ex (A.env g d ret) g') {p : Nat} (hinh : inherits σ ex A.toCut B.toCut p = true)
    {r : Nat} (hr : r < p) {b : BitVec 64} {n : Nat} (hb : (B.regions g')[r]? = some (b, n)) :
    ∃ r' nA, rmap σ ex A.toCut B.toCut r = some r' ∧ (A.regions g)[r']? = some (b, nA) ∧ n ≤ nA := by
  obtain ⟨h1, -⟩ := inherits_spec hinh
  obtain ⟨r', hr', hs⟩ := h1 r hr
  obtain ⟨b', nB, nA, hB, hA⟩ := rmap_spec hv hr'
  rw [hB, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [sizeAt_of hB, sizeAt_of hA] at hs
  exact ⟨r', nA, hr', hA, hs⟩

/-- **`B`'s environment is well formed** when its inherited regions are data memory in `d'`. -/
theorem wf_inherit2 (hv : GOk σ ex (A.env g d ret) g') (hwf : (A.env g d ret).WF) {m0 : MachineData}
    {O : List (BitVec 64 × Nat)} {p : Nat} (hinh : inherits σ ex A.toCut B.toCut p = true)
    (hmap : ∀ r' b nA, (A.regions g)[r']? = some (b, nA) → (∀ r < p, rmap σ ex A.toCut B.toCut r ≠ some r') ∨
      Mapped d'.dmem b nA)
    (hf : Fresh2 m0 d' O B g' p) : (B.env g' d' ret').WF := by
  obtain ⟨-, h2⟩ := inherits_spec hinh
  refine ⟨fun r b n hb => ?_, fun r b n hb i hi => ?_, fun r1 r2 b1 b2 n1 n2 hne hb1 hb2 => ?_⟩
  · by_cases hr : r < p
    · obtain ⟨r', nA, -, hA, hs⟩ := inherited hv hinh hr hb
      have := hwf.noWrap r' b nA hA
      omega
    · exact (hf r (by omega) b n hb).2.1
  · by_cases hr : r < p
    · obtain ⟨r', nA, hm, hA, hs⟩ := inherited hv hinh hr hb
      rcases hmap r' b nA hA with h | h
      · exact absurd hm (h r hr)
      · exact h i (by omega)
    · exact (hf r (by omega) b n hb).1 i hi
  · by_cases hr1 : r1 < p
    · by_cases hr2 : r2 < p
      · obtain ⟨r1', nA1, hm1, hA1, hs1⟩ := inherited hv hinh hr1 hb1
        obtain ⟨r2', nA2, hm2, hA2, hs2⟩ := inherited hv hinh hr2 hb2
        have hne' : r1' ≠ r2' := fun he => h2 r1 hr1 r2 hr2 hne (by rw [hm1, hm2, he])
        have := hwf.disjoint r1' r2' b1 b2 nA1 nA2 hne' hA1 hA2
        omega
      · have := (hf r2 (by omega) b2 n2 hb2).2.2.1 r1 b1 n1 hne hb1
        unfold Apart at this
        omega
    · exact (hf r1 (by omega) b1 n1 hb1).2.2.1 r2 b2 n2 (Ne.symm hne) hb2

/-- `B`'s regions apart from the outer ranges. -/
theorem outer_inherit (hv : GOk σ ex (A.env g d ret) g') {O : List (BitVec 64 × Nat)}
    (hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ o ∈ O, Apart b n o.1 o.2)
    {m0 d2 : MachineData} {p : Nat}
    (hinh : inherits σ ex A.toCut B.toCut p = true) (hf : Fresh2 m0 d2 O B g' p) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.regions g')[r]? = some (b, n) → ∀ o ∈ O, Apart b n o.1 o.2 := by
  intro r b n hb o ho
  by_cases hr : r < p
  · obtain ⟨r', nA, -, hA, hs⟩ := inherited hv hinh hr hb
    exact (hout r' b nA hA o ho).mono hs (Nat.le_refl _)
  · exact (hf r (by omega) b n hb).2.2.2.1 o ho

/-- `B`'s born regions were not data memory at the entry. -/
theorem born_inherit (hv : GOk σ ex (A.env g d ret) g') {m0 d2 : MachineData} {O : List (BitVec 64 × Nat)}
    (hborn : ∀ r ∈ A.born, ∀ b n, (A.regions g)[r]? = some (b, n) → ∀ i < n,
      m0.dmem.get? (b + BitVec.ofNat 64 i) = none) {p : Nat}
    (hinh : inherits σ ex A.toCut B.toCut p = true) (hb : bornOk σ ex A B p = true) (hf : Fresh2 m0 d2 O B g' p) :
    ∀ r ∈ B.born, ∀ b n, (B.regions g')[r]? = some (b, n) → ∀ i < n, m0.dmem.get? (b + BitVec.ofNat 64 i) = none := by
  intro r hr b n hbr i hi
  have h := List.all_eq_true.mp hb r hr
  by_cases hp : p ≤ r
  · exact (hf r hp b n hbr).2.2.2.2 hr i hi
  · rw [show decide (p ≤ r) = false from decide_eq_false hp, Bool.false_or] at h
    obtain ⟨r', nA, hm, hA, hs⟩ := inherited hv hinh (by omega) hbr
    rw [hm] at h
    exact hborn r' (by simpa using h) b nA hA i (by omega)

/-- `B`'s labels at their regions' bases. -/
theorem labels_inherit (hv : GOk σ ex (A.env g d ret) g')
    (hl : ∀ l r, A.labels.lookup l = some r → (A.env g d ret).base r = (Labels.label l).toBitVec)
    (h : labelsOk σ ex A B = true) : ∀ p ∈ B.labels, (B.env g' d' ret').base p.2 = (Labels.label p.1).toBitVec := by
  intro q hq
  have h1 := List.all_eq_true.mp h q hq
  split at h1
  · rename_i r' hr
    obtain ⟨b, nB, nA, hB, hA⟩ := rmap_spec hv hr
    rw [Env.base_eq (env := B.env g' d' ret') hB, ← Env.base_eq (env := A.env g d ret) hA]
    exact hl q.1 r' (beq_iff_eq.mp h1)
  · cases h1

end

/-! ## `At2` -/

section
variable [Host]

/-- **At cut `c`** of a function entered from `m0`, outer ranges `O`, with ghosts `g`. -/
structure At2 (k : Nat) (m0 : MachineData) (fsz : Nat) (O : List (BitVec 64 × Nat)) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + c.i)
  fixed : Fixed m0 fsz g
  wf : (c.envAt k g st.data).WF
  m : Match (c.envAt k g st.data) c.S st.data
  kept : Kept m0.dmem st.data.dmem
  df : st.data.df = m0.df
  frame : SameOutside m0.dmem st.data.dmem (fun a => InLim (c.envAt k g st.data) c.dirty a ∨ InOuter O a)
  outer : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.regions g)[r]? = some (b, n) → ∀ o ∈ O, Apart b n o.1 o.2
  onw : ∀ o ∈ O, NoWrap o.1 o.2
  born : ∀ r ∈ c.born, ∀ b n, (c.regions g)[r]? = some (b, n) → ∀ i < n,
    m0.dmem.get? (b + BitVec.ofNat 64 i) = none
  p : P g st.data

variable {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- **A walk from a cut**. -/
theorem At2.walk {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    (hA : At2 k m0 fsz O A P g st) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf => lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st :=
  walk_then hp hw hA.wf hret hA.pc hA.m cont

/-- The ghosts an edge from `A` gives. -/
abbrev At2.g' (σ0 : List (Nat × Sym)) (A B : Cut2) (S : SState) (env : Env) : Nat → BitVec 64 :=
  gOf (infer σ0 [] A.toCut B.toCut S) env

/-- **A leaf at a cut**: at `B` with the inferred ghosts, given `B`'s new regions and facts. -/
theorem At2.next (hA : At2 k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ0 : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ0 A B p S lim = true)
    (hfr : Fresh2 m0 st'.data O B (At2.g' σ0 A B S (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) =
      (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz O B P' (At2.g' σ0 A B S (A.envAt k g st.data)) st' := by
  simp only [edgeOk2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hfx, hr⟩, hw⟩, hinh⟩, hlim⟩, hcov⟩, hbo⟩, hlo⟩ := hok
  have hv : GOk (infer σ0 [] A.toCut B.toCut S) [] (A.envAt k g st.data)
      (At2.g' σ0 A B S (A.envAt k g st.data)) := fun _ _ => rfl
  have hk := hm.kept hA.wf
  have hwf := hA.wf
  refine ⟨hpc, hA.fixed.of_low fun j hj => by simp only [At2.g', gOf, fixed_sv hfx hj]; rfl,
    wf_inherit2 hv hA.wf hinh (fun r' b nA hA' => .inr fun i hi => hk _ (hwf.mapped r' b nA hA' i hi)) hfr,
    Cut2.match_of (fun q hq => regOk_eval hv hm (List.all_eq_true.mp hr q hq))
      (fun w hw' i hi => by
        obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes hv hm (List.all_eq_true.mp hw w hw')
        rw [hb]
        exact hby i hi)
      (labels_inherit hv (fun l r h => hA.m.labels l r h) hlo) hal,
    hA.kept.trans hk, hm.df.trans hA.df, ?_, outer_inherit hv hA.outer hinh hfr, hA.onw,
    born_inherit hv hA.born hinh hbo hfr, hP⟩
  refine (hA.frame.trans (hm.sameOutside_within hA.wf hlim)).mono fun a h => ?_
  rcases h with (h | h) | h
  · exact .inl (covered_all hv hcov (inLim_append.mpr (.inl h)))
  · exact .inr h
  · exact .inl (covered_all hv hcov (inLim_append.mpr (.inr h)))

/-- **A `ret` leaf**: the contract's return, RSP and `Saved`, and the frame. -/
theorem At2.exit (hA : At2 k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data) {a : Sym}
    (hpc : st'.pc = Int64.ofBitVec (a.eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk fsz A.toCut S a lim = true) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ Saved m0 st'.data ∧
      SameOutside m0.dmem st'.data.dmem (fun q => InLim (A.envAt k g st.data) (A.dirty ++ lim) q ∨ InOuter O q) := by
  have hA1 : At k m0 fsz A.toCut (fun _ _ => True) (fun _ _ => True) g st :=
    ⟨hA.pc, hA.fixed, hA.wf, Cut2.match_cut hA.m, hA.kept, hA.df, fun _ h => absurd trivial h, trivial⟩
  obtain ⟨h1, h2, h3, -⟩ := At.exit hA1 hm hpc hok
  refine ⟨h1, h2, h3, (hA.frame.trans (hm.sameOutside_within hA.wf (by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2))).mono fun q h => ?_⟩
  rcases h with (h | h) | h
  · exact .inl (inLim_append.mpr (.inl h))
  · exact .inr h
  · exact .inl (inLim_append.mpr (.inr h))

end

end

end X86.Cfg
