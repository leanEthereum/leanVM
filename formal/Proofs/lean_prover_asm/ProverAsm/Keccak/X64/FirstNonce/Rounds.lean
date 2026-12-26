module

public import ProverAsm.Keccak.X64.FirstNonce.Edge

/-!
# `first_nonce`'s batch and rounds on the machine

From a batch's head the machine reaches the rounds' head with the four states (`batch_step`), from
each round cut the next a round further (`head_step`, `mid_step`), and from the rounds' end the
test with the tested lanes lane 3 of `keccakF1600` of each state (`post_step`). Each is the cut's
walk, its leaf's edge (`mainEdge`) and its checked normal forms (`lanes_of_nfOk`).
-/

namespace ProverAsm.Keccak.X64.FirstNonce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Keccak
open ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64.Scalar (afterRounds afterRounds_succ afterRounds_24)
open ProverX64V3Clmul.Keccak.LanesFirstNonce
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

public section

/-! ## Substitutions keep the regions -/

theorem lookup_none {a : Nat} : ∀ {l : List (Nat × Sym)}, (∀ q ∈ l, q.1 ≠ a) → l.lookup a = none
  | [], _ => rfl
  | q :: l, h => by
    rw [List.lookup_cons]
    have := h q List.mem_cons_self
    rw [show (a == q.1) = false from beq_false_of_ne (Ne.symm this)]
    exact lookup_none fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

theorem sigmaOf_lookup (S : SState) (L : List (VLoc × Nat)) (P : List RegMm) {a : Nat}
    (ha : a < 100) : (sigmaOf S L P).lookup a = none := by
  refine lookup_none fun q hq => ?_
  simp only [sigmaOf, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range] at hq
  rcases hq with ⟨i, -, l, -, rfl⟩ | ⟨x, -, l, -, rfl⟩ <;> simp [laneG, parG] <;> omega

theorem keeps_sigmaOf (S : SState) (L : List (VLoc × Nat)) (P : List RegMm) :
    KeepsRegions (sigmaOf S L P) := by
  intro r hr
  exact sigmaOf_lookup S L P (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; omega)

theorem keeps_σT (S : SState) : KeepsRegions (σT S) := by
  intro r hr
  refine lookup_none fun q hq => ?_
  simp only [σT, List.mem_cons, List.mem_map, List.mem_range] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hq with rfl | ⟨l, -, rfl⟩ <;> simp only [rdiG, testG] <;> omega

section
variable [Kraken.Labels]

/-- A substitution keeping a ghost keeps its value. -/
theorem gOf_keep {σ : List (Nat × Sym)} {E : Env} {a : Nat} (h : σ.lookup a = none) :
    gOf σ E a = E.vars a := gOf_none h

omit [Kraken.Labels] in
theorem lt100_ne_first_sigmaOf (S : SState) (L : List (VLoc × Nat)) (P : List RegMm) :
    ∀ a < 62, a ≠ firstG → (sigmaOf S L P).lookup a = none :=
  fun _ ha _ => sigmaOf_lookup S L P (by omega)

theorem firstG_sigmaOf (S : SState) (L : List (VLoc × Nat)) (P : List RegMm) {E : Env} :
    gOf (sigmaOf S L P) E firstG = E.vars firstG := gOf_keep (sigmaOf_lookup S L P (by decide))

omit [Kraken.Labels] in
/-- The state of a batch from the ghosts. -/
theorem stOf_eq {m0 : MachineData} {g g' : Nat → BitVec 64} (h : g' firstG = g firstG) (l : Nat) :
    stOf m0 g' l = stOf m0 g l := by
  simp [stOf, firstOf, h]


end

/-! ## The steps -/

section
variable [Host] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem writes_of_edge {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

/-- What every edge after the prologue keeps of `Base`, the ghosts below 100 kept. -/
theorem base_step {c : Cut2} (hc : c.rs = rsM) (hst : StackOk m0 firstNonceStack)
    (hB : Base m0 g st.data) {S : SState} {st' : MachineState} (hwf : (c.envAt k g st.data).WFRo)
    (hm : Match (c.envAt k g st.data) S st'.data) (hw : writesWithin S limF = true)
    {σ : List (Nat × Sym)} (hσ : ∀ a < 62, a ≠ firstG → σ.lookup a = none)
    (hlt : firstOf (gOf σ (c.envAt k g st.data)) < stopOf m0)
    (hres : res m0 (startOf m0) = res m0 (firstOf (gOf σ (c.envAt k g st.data)))) :
    Base m0 (gOf σ (c.envAt k g st.data)) st'.data := by
  have hk : ∀ a < 62, a ≠ firstG → gOf σ (c.envAt k g st.data) a = g a :=
    fun a ha hne => gOf_keep (hσ a ha hne)
  have hreg : (c.envAt k g st.data).regions[7]? = some (alignedBase m0, 2624) := by
    rw [Cut.envAt, regions_main hc, ← hB.base]
    rfl
  refine ⟨stackFrame_step hB.frame (hm.sameOutside_within hwf hw) hreg hst,
    (hm.df).trans hB.df, ?_, fun r hr => ?_, fun i hi => ?_, hlt, hres, ?_, hB.pos⟩
  · rw [hk 23 (by decide) (by decide)]; exact hB.base
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [hk r (by omega) (by rcases hr with rfl | rfl | rfl | rfl <;> decide)]
    exact hB.al r (by simp; omega)
  · rw [hk (tG i) (by simp [tG]; omega) (by simp [tG, firstG]; omega)]; exact hB.tpl i hi
  · rw [hk r9G (by decide) (by decide), hk 23 (by decide) (by decide)]; exact hB.r9

/-- `base_step` for an edge keeping the first nonce. -/
theorem base_step_same {c : Cut2} (hc : c.rs = rsM) (hst : StackOk m0 firstNonceStack)
    (hB : Base m0 g st.data) {S : SState} {st' : MachineState} (hwf : (c.envAt k g st.data).WFRo)
    (hm : Match (c.envAt k g st.data) S st'.data) (hw : writesWithin S limF = true)
    {σ : List (Nat × Sym)} (hσ : ∀ a < 62, a ≠ firstG → σ.lookup a = none)
    (hf : σ.lookup firstG = none) : Base m0 (gOf σ (c.envAt k g st.data)) st'.data := by
  have h : firstOf (gOf σ (c.envAt k g st.data)) = firstOf g := by
    rw [firstOf, gOf_keep hf]; rfl
  exact base_step hc hst hB hwf hm hw hσ (h ▸ hB.lt) (h ▸ hB.res)

/-- **An edge to a round cut**: from `A` to `B` after `jB - 1` rounds, the states' lanes at `B`
checked to be `X`, the rounds of the batch's states. -/
theorem lanes_step {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    {A B : Cut2} {jA jB : Nat} (hp : Placed code k) (hst : StackOk m0 firstNonceStack)
    (hA : At2 k m0 24 Out0 H0 A (fact m0 jA) g st) (hjB : 1 ≤ jB ∧ jB ≤ 23) (hlt : jA < jB)
    (hAr : A.rs = rsM) (hAd : A.dirty = dirtyM) (hBr : B.rs = rsM) (hBd : B.dirty = dirtyM)
    (hBb : B.bounds = boundsM) (hBa : B.aliases = [])
    (hAo : A.ro = roR) (hAl : A.labels = entry.labels) {S : SState} {L : List (VLoc × Nat)}
    {P : List RegMm} (hrun : run code (jumpTable code) cuts A.i A.S = some [⟨[], S, .at B.i⟩])
    (hok : edgeOk2 (sigmaOf S L P) A B 8 S limF = true)
    {M : Nat → Vector NF 25} {par : Bool} (hnf : NfOk (sigmaOf S L P) M par)
    (hpar : par = decide (jB % 2 = 1)) {X : Nat → KeccakState}
    (hrel : ∀ l < 4, ∀ i (h : i < 25), Rel (A.envAt k g st.data) (M l)[i] (X l)[i])
    (hX : ∀ l < 4, X l = afterRounds (stOf m0 g l) (jB - 1)) :
    Eventually tr (fun st' => ∃ g', At2 k m0 24 Out0 H0 B (fact m0 jB) g' st' ∧
      μ m0 jB g' st'.data < μ m0 jA g st.data) st := by
  subst hpar
  have hB := hA.p.1
  refine At2.walkR hlift hp hA (main_in hAr hAo hAl hst hA hB.base) hrun (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, _, hpc⟩ =>
    .done _ ⟨gOf (sigmaOf S L P) (A.envAt k g st.data), ?_, ?_⟩, trivial⟩
  · have hbase := base_step_same hAr hst hB hA.wf hm (writes_of_edge hok) (lt100_ne_first_sigmaOf S L P)
      (sigmaOf_lookup S L P (by decide))
    refine mainEdge hA hm hpc hok hAr (fun q hq => hAd ▸ hq) hBr hBd hBb (keeps_sigmaOf S L P)
      (fun q hq => by rw [hBa] at hq; cases hq) ⟨hbase, fun _ _ l hl => ?_, fun h => by omega⟩ hB.al
    obtain ⟨hl1, hl2⟩ := lanes_of_nfOk hnf hl (hrel l hl)
    have hst' := stOf_eq (m0 := m0) (firstG_sigmaOf S L P (E := A.envAt k g st.data)) l
    constructor
    · rw [hl1, hst', hX l hl]
      rfl
    · intro h
      rw [hl2 h, hl1]
  · have hf : firstOf (gOf (sigmaOf S L P) (A.envAt k g st.data)) = firstOf g := by
      simp [firstOf, firstG_sigmaOf]; rfl
    simp only [μ, hf]
    omega

/-- **A round edge**: from `A` after `jA - 1` rounds to `B` a round further. -/
theorem round_step {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    {A B : Cut2} {jA jB : Nat} (hp : Placed code k) (hst : StackOk m0 firstNonceStack)
    (hA : At2 k m0 24 Out0 H0 A (fact m0 jA) g st) (hjA : 1 ≤ jA ∧ jA ≤ 22) (hjB : jB = jA + 1)
    (hAr : A.rs = rsM) (hAd : A.dirty = dirtyM) (hBr : B.rs = rsM) (hBd : B.dirty = dirtyM)
    (hBb : B.bounds = boundsM) (hBa : B.aliases = [])
    (hAo : A.ro = roR) (hAl : A.labels = entry.labels) {S : SState} {L : List (VLoc × Nat)}
    {P : List RegMm} (hrun : run code (jumpTable code) cuts A.i A.S = some [⟨[], S, .at B.i⟩])
    (hok : edgeOk2 (sigmaOf S L P) A B 8 S limF = true)
    {M : Nat → Vector NF 25} {par : Bool} (hnf : NfOk (sigmaOf S L P) M par)
    (hpar : par = decide (jB % 2 = 1))
    (hrel : ∀ l < 4, ∀ i (h : i < 25), Rel (A.envAt k g st.data) (M l)[i]
      (roundLanes (lanes4 g l) (keccakRC.getD (jA - 1) 0))[i]) :
    Eventually tr (fun st' => ∃ g', At2 k m0 24 Out0 H0 B (fact m0 jB) g' st' ∧
      μ m0 jB g' st'.data < μ m0 jA g st.data) st := by
  subst hjB
  refine lanes_step hlift hp hst hA (by omega) (by omega) hAr hAd hBr hBd hBb hBa hAo hAl hrun hok hnf hpar hrel
    fun l hl => ?_
  have hr : afterRounds (stOf m0 g l) (jA - 1) = lanes4 g l :=
    (hA.p.2.1 hjA.1 (by omega) l hl).1.symm
  rw [Nat.add_sub_cancel, show jA = jA - 1 + 1 by omega, afterRounds_succ _ (by omega),
    Nat.add_sub_cancel, hr]

/-- **From a head the mid**: round `2k`. -/
theorem head_step {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    {k' : Nat} (hk : k' < 11) (hp : Placed code k) (hst : StackOk m0 firstNonceStack)
    (hA : At2 k m0 24 Out0 H0 (head k') (fact m0 (2 * k' + 1)) g st) :
    Eventually tr (fun st' => ∃ g', At2 k m0 24 Out0 H0 (mid k') (fact m0 (2 * k' + 2)) g' st' ∧
      μ m0 (2 * k' + 2) g' st'.data < μ m0 (2 * k' + 1) g st.data) st := by
  have hR := hA.p.2.1 (by omega) (by omega)
  refine round_step hlift hp hst hA (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl (runH k' hk) (chkH k' hk).1
    (chkH k' hk).2 (by simp) fun l hl => ?_
  rw [show 2 * k' + 1 - 1 = 2 * k' by omega]
  exact rel_roundH ((hR l hl).2 (by simp))

/-- **From a mid the next head**: round `2k + 1`. -/
theorem mid_step {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    {k' : Nat} (hk : k' < 10) (hp : Placed code k) (hst : StackOk m0 firstNonceStack)
    (hA : At2 k m0 24 Out0 H0 (mid k') (fact m0 (2 * k' + 2)) g st) :
    Eventually tr (fun st' => ∃ g', At2 k m0 24 Out0 H0 (head (k' + 1)) (fact m0 (2 * k' + 3)) g' st' ∧
      μ m0 (2 * k' + 3) g' st'.data < μ m0 (2 * k' + 2) g st.data) st := by
  refine round_step hlift hp hst hA (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl (runM k' hk) (chkM k' hk).1
    (chkM k' hk).2 (by simp) fun l hl => ?_
  rw [show 2 * k' + 2 - 1 = 2 * k' + 1 by omega]
  exact rel_roundM

/-- **From the last mid the rounds' end**: round 21. -/
theorem mid10_step {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    (hp : Placed code k) (hst : StackOk m0 firstNonceStack)
    (hA : At2 k m0 24 Out0 H0 (mid 10) (fact m0 22) g st) :
    Eventually tr (fun st' => ∃ g', At2 k m0 24 Out0 H0 post (fact m0 23) g' st' ∧
      μ m0 23 g' st'.data < μ m0 22 g st.data) st :=
  round_step hlift hp hst hA (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl runM10 chkM10.1 chkM10.2 (by decide)
    fun _ _ => rel_roundM


/-- **From a batch's head the rounds' head**: the four states, the template with the nonces. -/
theorem batch_step {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : ∀ s P, step1Acc (Rd m0) (Wr m0) Host.exe s P → tr s P)
    {p : Nat} (hpp : p = posOf m0) (hp : Placed code k) (hst : StackOk m0 firstNonceStack)
    (hA : At2 k m0 24 Out0 H0 (batch p) (fact m0 0) g st) :
    Eventually tr (fun st' => ∃ g', At2 k m0 24 Out0 H0 (head 0) (fact m0 1) g' st' ∧
      μ m0 1 g' st'.data < μ m0 0 g st.data) st := by
  have hB := hA.p.1
  have hp25 : p < 25 := hpp ▸ hB.pos
  refine lanes_step hlift hp hst hA (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl (runB p hp25)
    (chkB p hp25).1 (chkB p hp25).2 rfl (fun l hl => rel_inNF hp25 hB.tpl rfl hl) fun l _ => ?_
  rw [stOf, hpp]
  rfl

end

end

end ProverAsm.Keccak.X64.FirstNonce
