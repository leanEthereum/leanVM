module

public import X86.Cfg.Sim2Alloc

/-!
# Symbolic cuts, phase 3: the kit

Phase 2's helpers, generic over the frame and the window (moved from `SimBoundary*`): a walk keeps a range apart from
the regions it writes (`keep_apart`) and the registry (`live_leaf`); `malloc` keeps the entries of what was data memory
(`adds_keep`); a ghost an edge or a call keeps (`g'_of`, `gC_var`); the trap after an allocation (`trapNull`); a
table's words (`known_of_ok`); ranges (`inR`, `addrIn`).

`Live m0 c g d`: the registry as the cut sees it, the caller's entries kept and each born region a live block of its
size, nonnull. `At3 k m0 fsz w c P g st` is `At2` with the outer ranges `allocO` and `Live` among the facts, so every
rule (`At3.next`, the bridges in `Sim3Lib`, `Sim3Grow`) carries the registry and a function's facts `P` say only what is
its own. `bornEq` checks an edge keeps a born region's size.
-/

namespace X86.Cfg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

/-! ## Ranges and ghosts -/

/-- Leaf ranges inside their regions. -/
def fits (A : Cut) (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => decide (q.2.2 ≤ sizeAt A q.1)

theorem inR {b a : BitVec 64} {n lo hi : Nat} (hnw : b.toNat + n ≤ 2 ^ 64) (h1 : b.toNat + lo ≤ a.toNat)
    (h2 : a.toNat < b.toNat + hi) (hhi : hi ≤ n) : InRange b n a := by
  rw [inRange_iff hnw]
  omega

/-- A byte of a range, by its offset. -/
theorem addrIn {b : BitVec 64} {n i : Nat} (hnw : NoWrap b n) (hi : i < n) : InRange b n (b + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A region's base, by its ghost. -/
theorem base_of {c : Cut} {r j n : Nat} (h : c.rs[r]? = some (j, n)) (g : Nat → BitVec 64) :
    (c.regions g)[r]? = some (g j, n) := by
  rw [Cut.regions_get, h]
  rfl

/-- A region pointer at offset 0, by the region's ghost. -/
theorem ptr_eval [Labels] {c : Cut} {r j n : Nat} (h : c.rs[r]? = some (j, n)) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64} : (Sym.ptr r 0).eval (c.env g d ret) = g j := by
  show (c.env g d ret).base r + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (env := c.env g d ret) (base_of h g), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- A region of a cut, by its index. -/
theorem region_of {c : Cut} {g : Nat → BitVec 64} {r : Nat} (h : 0 < sizeAt c r) :
    ∃ b n, (c.regions g)[r]? = some (b, n) := by
  cases hq : c.rs[r]? with
  | none =>
    unfold sizeAt at h
    simp [hq] at h
  | some q => exact ⟨g q.1, q.2, by rw [Cut.regions_get, hq]; rfl⟩

/-- A target ghost an edge's `infer` gives. -/
theorem g'_of [XHostV] {σ0 : List (Nat × Sym)} {A B : Cut2} {S : SState} {env : Env} {j : Nat} {v : Sym}
    (h : (infer σ0 [] A.toCut B.toCut S).lookup j = some v) : At2.g' σ0 A B S env j = v.eval env := by
  show (sv _ j).eval env = _
  unfold sv
  rw [h]
  rfl

/-- A ghost after a call that `infer` keeps, from a decided list `gs`. -/
theorem gC_var [Labels] {gs : List Nat} {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {A B : Cut2} {S : SState} {env : Env} {d2 : MachineData} {j : Nat}
    (hr : res.find? (fun q => q.2 == j) = none) (hm : resM.find? (fun q => q.2.2 == j) = none)
    (h : (gs.all fun j => sv (infer σ0 (exOf res resM) A.toCut B.toCut S) j == .var j) = true) (hj : j ∈ gs) :
    gC σ0 res resM A B S env d2 j = env.vars j := by
  unfold gC
  rw [hr, hm]
  simp only
  rw [beq_iff_eq.mp (List.all_eq_true.mp h j hj)]
  rfl

theorem nz_cond [Labels] {env : Env} {x : Sym}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = true) : x.eval env = 0 := by
  change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (x.eval env) (x.eval env)) (BitVec.ofNat 64 0) = true at h
  simpa [CmpOp.apply, BinOp.apply] using h

/-- The trap after an allocation: the block null. -/
theorem trapNull [Labels] {c : Cut2} {r j n : Nat} (h : c.rs[r]? = some (j, n)) {g : Nat → BitVec 64}
    {d : MachineData} {ret : BitVec 64}
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.ptr r 0) (.ptr r 0)) (.lit 0)).eval (c.env g d ret) = true)
    (hnz : g j ≠ 0) : False :=
  hnz ((ptr_eval (c := c.toCut) h).symm.trans (nz_cond hc))

/-- A table's literal words, checked by `knownOk` against its bytes. -/
theorem known_of_ok [Labels] {env : Env} {r : Nat} {bs : List UInt8} {ks : List Write}
    (hb : BytesAt env.mem0 (env.base r) bs) (hk : knownOk r bs ks = true) :
    ∀ w ∈ ks, ∀ i < w.n, env.mem0.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval env) i) := by
  intro w hw i hi
  have h := List.all_eq_true.mp hk w hw
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hr, hv⟩ := h
  split at hv
  · rename_i c hc
    have hi' := List.all_eq_true.mp hv i (List.mem_range.mpr hi)
    rw [beq_iff_eq] at hi'
    obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hi'
    rw [hr, hb _ hlt, hget, hc]
    rfl
  · cases hv

/-! ## What a walk keeps -/

section
variable {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S : SState}

/-- A range apart from the regions a walk writes keeps its bytes across it. -/
theorem keep_apart [XHostV] (hA : At2 k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true) (hfit : fits A.toCut lim = true)
    {x : BitVec 64} {n : Nat} (hx : NoWrap x n)
    (hap : ∀ q ∈ lim, ∀ (b : BitVec 64) (nr : Nat), (A.regions g)[q.1]? = some (b, nr) → Apart b nr x n) :
    ∀ i < n, st1.data.dmem.get? (x + BitVec.ofNat 64 i) = st.data.dmem.get? (x + BitVec.ofNat 64 i) := by
  intro i hi
  refine hm.sameOutside_within hA.wf hlim _ fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
  have hf := List.all_eq_true.mp hfit q hq
  simp only [decide_eq_true_eq] at hf
  have hs := sizeAt_of (c := A.toCut) hb
  have := hap q hq b sz hb
  unfold NoWrap at hx
  unfold Apart at this
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

/-- A walk keeps the registry, an outer range. -/
theorem live_leaf [XHostV] [AllocModel] (hA : At2 k m0 fsz O A P g st) (hO : ((base, size) : BitVec 64 × Nat) ∈ O)
    (hm : Match (A.envAt k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true)
    (hfit : fits A.toCut lim = true) : ∀ q, live st1.data.dmem q = live st.data.dmem q := fun q => by
  rw [live_congr fun i hi => keep_apart hA hm hlim hfit base_nw (fun q _ b nr hb => hA.outer q.1 b nr hb _ hO) i hi]

/-- What was data memory at the entry still is at a leaf. -/
theorem kept_leaf [XHostV] (hA : At2 k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st1.data) {q : BitVec 64}
    (hq : (m0.dmem.get? q).isSome) : (st1.data.dmem.get? q).isSome :=
  (hA.kept.trans (hm.kept hA.wf)) _ hq

/-- A region's bytes are data memory at a leaf. -/
theorem mapped_leaf [XHostV] (hA : At2 k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st1.data) {r : Nat}
    {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) : Mapped st1.data.dmem b n :=
  fun i hi => (hm.kept hA.wf) _ (hA.wf.mapped r b n hb i hi)

end

/-- `malloc` keeps the entries of blocks already data memory. -/
theorem adds_keep [AllocModel] {d d' : DataMem} {p : BitVec 64} {n : Nat} (hn : 0 < n) (hF : Alloc.Fresh d d' p n)
    (ha : Adds d d' p n) {q : BitVec 64} (hq : (d.get? q).isSome) : live d' q = live d q := by
  refine ha.2 q fun h => ?_
  subst h
  have := hF.2.1 0 hn
  rw [BitVec.add_zero] at this
  rw [this] at hq
  cases hq

theorem reg_memO [AllocModel] (m0 : MachineData) (fsz c : Nat) :
    ((base, size) : BitVec 64 × Nat) ∈ allocO m0 fsz c :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem win_memO [AllocModel] (m0 : MachineData) (fsz c : Nat) :
    ((winBase m0 fsz c, stack + c) : BitVec 64 × Nat) ∈ allocO m0 fsz c :=
  List.mem_cons_self

/-! ## The registry -/

/-- The registry at a cut: the caller's entries kept; each born region a live block of its positive size, nonnull. -/
structure Live [AllocModel] (m0 : MachineData) (c : Cut2) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : ∀ q, (m0.dmem.get? q).isSome → live d.dmem q = live m0.dmem q
  born : ∀ r ∈ c.born, ∀ b n, (c.regions g)[r]? = some (b, n) → 0 < n ∧ b ≠ 0 ∧ live d.dmem b = some n

/-- `B`'s inherited born regions keep their sizes. -/
def bornEq (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) (p : Nat) : Bool :=
  B.born.all fun r => decide (p ≤ r) || match rmap σ ex A.toCut B.toCut r with
    | some r' => sizeAt B.toCut r == sizeAt A.toCut r'
    | none => false

/-- The registry kept. -/
theorem Live.congr [AllocModel] {m0 : MachineData} {c : Cut2} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : Live m0 c g d) (hl : ∀ q, live d'.dmem q = live d.dmem q) : Live m0 c g d' :=
  ⟨fun q hq => (hl q).trans (h.keep q hq), fun r hr b n hb => by rw [hl b]; exact h.born r hr b n hb⟩

/-- **The registry at `B`**: the caller's entries and `A`'s born blocks `B` inherits kept, `B`'s new born regions
given. -/
theorem Live.inherit [Labels] [AllocModel] {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut2}
    {g g' : Nat → BitVec 64} {d : MachineData} {ret : BitVec 64} (hv : GOk σ ex (A.env g d ret) g') {p : Nat}
    (hinh : inherits σ ex A.toCut B.toCut p = true) (hbo : bornOk σ ex A B p = true) (heq : bornEq σ ex A B p = true)
    {m0 dL d2 : MachineData} (hL : Live m0 A g dL)
    (hl : ∀ r' ∈ A.born, ∀ b n, (A.regions g)[r']? = some (b, n) →
      (∀ r < p, rmap σ ex A.toCut B.toCut r ≠ some r') ∨ live d2.dmem b = live dL.dmem b)
    (hkeep : ∀ q, (m0.dmem.get? q).isSome → live d2.dmem q = live dL.dmem q)
    (hnew : ∀ r ∈ B.born, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
      0 < n ∧ b ≠ 0 ∧ live d2.dmem b = some n) :
    Live m0 B g' d2 := by
  refine ⟨fun q hq => (hkeep q hq).trans (hL.keep q hq), fun r hr b n hb => ?_⟩
  by_cases hp : p ≤ r
  · exact hnew r hr hp b n hb
  · have h1 := List.all_eq_true.mp hbo r hr
    have h2 := List.all_eq_true.mp heq r hr
    rw [show decide (p ≤ r) = false from decide_eq_false hp, Bool.false_or] at h1 h2
    obtain ⟨r', nA, hm, hA, -⟩ := inherited hv hinh (by omega) hb
    rw [hm] at h1 h2
    have hs2 : sizeAt B.toCut r = sizeAt A.toCut r' := by simpa using h2
    have hn : n = nA := by
      rw [sizeAt_of hb, sizeAt_of hA] at hs2
      exact hs2
    subst hn
    have hr' : r' ∈ A.born := by simpa using h1
    obtain ⟨h0, hb0, hlv⟩ := hL.born r' hr' b n hA
    refine ⟨h0, hb0, ?_⟩
    rcases hl r' hr' b n hA with h | h
    · exact absurd hm (h r (by omega))
    · rw [h, hlv]

/-- No region from `p` on. -/
theorem none_from {B : Cut2} {g : Nat → BitVec 64} {r : Nat} (h : B.rs.length ≤ r) {b : BitVec 64} {n : Nat}
    (hb : (B.regions g)[r]? = some (b, n)) : False := by
  rw [Cut.regions_get, List.getElem?_eq_none h] at hb
  cases hb

/-! ## `At3` -/

/-- **At cut `c`** with the allocator's outer ranges (`allocO`, window `w`) and the registry (`Live`) carried. -/
abbrev At3 [XHostV] [AllocModel] (k : Nat) (m0 : MachineData) (fsz w : Nat) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 fsz (allocO m0 fsz w) c (fun g d => Live m0 c g d ∧ P g d) g st

section
variable {k : Nat} {m0 : MachineData} {fsz w : Nat} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st' st1 : MachineState} {S : SState}

theorem At3.lv [XHostV] [AllocModel] (hA : At3 k m0 fsz w A P g st) : Live m0 A g st.data := hA.p.1

theorem At3.fact [XHostV] [AllocModel] (hA : At3 k m0 fsz w A P g st) : P g st.data := hA.p.2

/-- A born region's block at a leaf: live with its size. -/
theorem At3.blk [XHostV] [AllocModel] (hA : At3 k m0 fsz w A P g st) (hm : Match (A.envAt k g st.data) S st1.data)
    {lim : List (Nat × Nat × Nat)} (hlim : writesWithin S lim = true) (hfit : fits A.toCut lim = true) {r : Nat}
    (hr : r ∈ A.born) {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    0 < n ∧ b ≠ 0 ∧ live st1.data.dmem b = some n := by
  obtain ⟨h0, hb0, hl⟩ := (At3.lv hA).born r hr b n hb
  exact ⟨h0, hb0, (live_leaf hA (reg_memO m0 fsz w) hm hlim hfit b).trans hl⟩

/-- **A leaf at a cut** with no new region: `At2.next`, the registry carried. -/
theorem At3.next [XHostV] [AllocModel] (hA : At3 k m0 fsz w A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ0 : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ0 A B B.rs.length S lim = true)
    (heq : bornEq (infer σ0 [] A.toCut B.toCut S) [] A B B.rs.length = true) (hfit : fits A.toCut lim = true)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) =
      (B.envAt k (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : P' (At2.g' σ0 A B S (A.envAt k g st.data)) st'.data) :
    At3 k m0 fsz w B P' (At2.g' σ0 A B S (A.envAt k g st.data)) st' := by
  have hok' := hok
  simp only [edgeOk2, Bool.and_eq_true] at hok'
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hinh⟩, hlim⟩, -⟩, hbo⟩, -⟩ := hok'
  have hlv := live_leaf hA (reg_memO m0 fsz w) hm hlim hfit
  have hv : GOk (infer σ0 [] A.toCut B.toCut S) [] (A.envAt k g st.data) (At2.g' σ0 A B S (A.envAt k g st.data)) :=
    fun _ _ => rfl
  exact At2.next hA hm hpc hok (fresh2_none (Nat.le_refl _)) hal
    ⟨Live.inherit hv hinh hbo heq (At3.lv hA) (fun _ _ b _ _ => .inr (hlv b)) (fun q _ => hlv q)
      (fun _ _ hp _ _ hb => (none_from hp hb).elim), hP⟩

/-- **A call to a callee that keeps the registry**: `At2.call`, the registry carried; no region new or freed. -/
theorem At3.call [XHostV] [AllocModel] (hA : At3 k m0 fsz w A P g st) (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 res resM A B B.rs.length S lim clim [] [] = true)
    (heq : bornEq (infer σ0 (exOf res resM) A.toCut B.toCut S) (exOf res resM) A B B.rs.length = true)
    (hfit : fits A.toCut lim = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) (allocO m0 fsz w) B (gC σ0 res resM A B S (A.envAt k g st.data) st2.data)
        B.rs.length clim [] st1.data st2.data ∧
      (∀ q, live st2.data.dmem q = live st1.data.dmem q) ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX)
      (fun st2 => At3 k m0 fsz w B P' (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨hinh, -, -⟩ := callOk2_parts hok
  have hok' := hok
  simp only [callOk2, Bool.and_eq_true] at hok'
  have hlim := hok'.1.1.1.1.1.2
  have hbo := hok'.1.1.2
  have hlv := live_leaf hA (reg_memO m0 fsz w) hm hlim hfit
  refine At2.call hA hm hpc hspec hPc hi hok fun st2 hq => ?_
  obtain ⟨he, hl2, hal, hP⟩ := hB st2 hq
  exact ⟨he, fun c hc => (by cases hc), fresh2_none (Nat.le_refl _), hal,
    Live.inherit gC_gok hinh hbo heq (At3.lv hA) (fun _ _ b _ _ => .inr ((hl2 b).trans (hlv b)))
      (fun q _ => (hl2 q).trans (hlv q)) (fun _ _ hp _ _ hb => (none_from hp hb).elim), hP⟩

end

end

end X86.Cfg
