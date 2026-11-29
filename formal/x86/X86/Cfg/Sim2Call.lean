module

public import X86.Cfg.Sim2

/-!
# Symbolic cuts, phase 2: calls

`At2.call`: a call leaf, the callee's contract, then the cut after it. The check `callOk2` covers the registers (a
result's ghost, a callee-saved register, RSP, a new region's base in a result register), the words (kept outside the
callee's ranges `clim`, or copied into a new region from one of `A`'s, `cp`), the frame (every range of `A`, of the leaf
and of the callee covered by `B`'s dirty ranges, or in a region `drop` that the callee frees, born in the function),
and `B`'s new regions dirty whole. What the callee did is `CallEff`, from its contract; a new region from an allocator
is `fresh2_alloc`.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-- An address in `B`'s regions from `p` on. -/
def NewIn (B : Cut2) (g' : Nat → BitVec 64) (p : Nat) (a : BitVec 64) : Prop :=
  ∃ r b n, p ≤ r ∧ (B.regions g')[r]? = some (b, n) ∧ b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n

/-- An address in one of `env`'s regions `drop`. -/
def InDrop (env : Env) (drop : List Nat) (a : BitVec 64) : Prop :=
  ∃ r ∈ drop, ∃ b n, env.regions[r]? = some (b, n) ∧ b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n

/-- The ghosts a call's results give: registers `res`, words `resM` `(r, off, j)` of `A`'s region `r`. -/
def exOf (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) : List Nat := res.map (·.2) ++ resM.map (·.2.2)

/-- A register after a call: a result's ghost or a new region's base in a result register, a callee-saved register as
the leaf has it, or RSP 8 above. -/
def cregOk2 (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (ex : List Nat) (A B : Cut) (S : SState)
    (q : Reg64 × Sym) : Bool :=
  (match q.2 with
    | .var j => decide (res.find? (fun x => x.2 == j) = some (q.1, j))
    | .ptr rb o => o == 0 && match B.rs[rb]? with
      | some (j, _) => decide (res.find? (fun x => x.2 == j) = some (q.1, j))
      | none => false
    | _ => false) ||
  (calleeSaved q.1 && regOk σ ex A B S q) ||
  (q.1 == .rsp && match S.reg .rsp, tsub σ ex A B q.2 with
    | some (.ptr r o), some (.ptr r' o') => r == r' && o' == o + 8
    | _, _ => false)

/-- `j` is the memory result at `(rA, off)`. -/
def isResM (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (rA off j : Nat) : Bool :=
  decide (resM.find? (fun q => q.2.2 == j) = some (rA, off, j)) && decide (res.find? (fun x => x.2 == j) = none)

/-- A word the callee wrote, a memory result: `.var j`, or `.ptr rN 0` to the region whose base ghost is `j`. -/
def resWord (σ : List (Nat × Sym)) (ex : List Nat) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut) (p : Nat) (w : Write) : Bool :=
  decide (w.r < p) && w.n == 8 && match rmap σ ex A B w.r with
    | some rA => decide (w.off + 8 ≤ sizeAt A rA) && (match w.v with
      | .var j => isResM res resM rA w.off j
      | .ptr rN o => o == 0 && match B.rs[rN]? with
        | some (j, _) => isResM res resM rA w.off j
        | none => false
      | _ => false)
    | none => false

/-- A word of a new region copied from region `c.2.1` of `A` (`c ∈ cp`, its first `c.2.2` bytes). -/
def copyWord (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut) (S : SState) (cp : List (Nat × Nat × Nat))
    (w : Write) : Bool :=
  cp.any fun c => c.1 == w.r && decide (w.off + w.n ≤ c.2.2) && decide (c.2.2 ≤ sizeAt A c.2.1) &&
    match tsub σ ex A B w.v with
    | some v => (List.range w.n).all fun i => findWrite c.2.1 (w.off + i) (S.mem ++ S.known) == some (v, i)
    | none => false

/-- A word after a call: kept in an inherited region outside the callee's ranges, copied, or a memory result. -/
def cwordOk2 (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut)
    (S : SState) (clim cp : List (Nat × Nat × Nat)) (p : Nat) (w : Write) : Bool :=
  (decide (w.r < p) && decide (w.off + w.n ≤ sizeAt B w.r) && wordOk σ (exOf res resM) A B S w &&
    match rmap σ (exOf res resM) A B w.r with
    | some r' => avoid A r' w.off (w.off + w.n) clim
    | none => false) ||
  (decide (p ≤ w.r) && copyWord σ (exOf res resM) A B S cp w) || resWord σ (exOf res resM) res resM A B p w

/-- `B`'s regions from `p` on are dirty whole. -/
def newDirty (B : Cut2) (p : Nat) : Bool :=
  (List.range B.rs.length).all fun r => decide (r < p) ||
    B.dirty.any fun q => q.1 == r && q.2.1 == 0 && decide (sizeAt B.toCut r ≤ q.2.2)

/-- A call leaf's edge to `B`: results `res` and `resM`, the callee's ranges `clim`, its freed regions `drop`, copies
`cp`. -/
def callOk2 (σ0 : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2) (p : Nat)
    (S : SState) (lim clim : List (Nat × Nat × Nat)) (drop : List Nat) (cp : List (Nat × Nat × Nat)) : Bool :=
  let ex := exOf res resM
  let σ := infer σ0 ex A.toCut B.toCut S
  σ.all (fun q => decide (18 ≤ q.1)) && ex.all (fun j => decide (18 ≤ j)) &&
    B.regs.all (cregOk2 σ res ex A.toCut B.toCut S) &&
    B.words.all (cwordOk2 σ res resM A.toCut B.toCut S clim cp p) &&
    inherits σ ex A.toCut B.toCut p && writesWithin S lim &&
    (A.dirty ++ lim ++ clim).all (fun q => covered σ ex A B q ||
      (drop.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1))) &&
    drop.all (fun r => A.born.contains r && (List.range p).all fun r2 => rmap σ ex A.toCut B.toCut r2 != some r) &&
    bornOk σ ex A B p && labelsOk σ ex A B && newDirty B p

/-- The ghosts after a call. -/
def gC [Labels] (σ0 : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat)) (A B : Cut2)
    (S : SState) (env : Env) (d2 : MachineData) (j : Nat) : BitVec 64 :=
  match res.find? (fun q => q.2 == j) with
  | some q => d2.regs.get64 q.1
  | none => match resM.find? (fun q => q.2.2 == j) with
    | some q => word d2.dmem (env.base q.1 + BitVec.ofNat 64 q.2.1)
    | none => (sv (infer σ0 (exOf res resM) A.toCut B.toCut S) j).eval env

/-- What a callee did from `d1` to `d2`: memory outside its ranges, the outer ranges and `B`'s new regions as it was;
data memory outside `drop` kept, `drop`'s bytes either new or not data memory; the callee-saved registers and DF. -/
structure CallEff (E : Env) (O : List (BitVec 64 × Nat)) (B : Cut2) (g' : Nat → BitVec 64) (p : Nat)
    (clim : List (Nat × Nat × Nat)) (drop : List Nat) (d1 d2 : MachineData) : Prop where
  frame : SameOutside d1.dmem d2.dmem (fun a => InLim E clim a ∨ InOuter O a ∨ NewIn B g' p a)
  kept : ∀ a, (d1.dmem.get? a).isSome → ¬InDrop E drop a → (d2.dmem.get? a).isSome
  freed : ∀ a, InDrop E drop a → NewIn B g' p a ∨ d2.dmem.get? a = none
  saved : ∀ r, calleeSaved r = true → d2.regs.get64 r = d1.regs.get64 r
  df : d2.df = d1.df

/-- A callee that frees nothing. -/
theorem CallEff.of_saved {E : Env} {O : List (BitVec 64 × Nat)} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}
    {clim : List (Nat × Nat × Nat)} {d1 d2 : MachineData}
    (hf : SameOutside d1.dmem d2.dmem (fun a => InLim E clim a ∨ InOuter O a ∨ NewIn B g' p a)) (hs : Saved d1 d2) :
    CallEff E O B g' p clim [] d1 d2 :=
  ⟨hf, fun a h _ => hs.2.1 a h, fun _ ⟨_, h, _⟩ => (by cases h), hs.1, hs.2.2⟩

/-! ## Addresses -/

theorem addr_of_range {b a : BitVec 64} {n : Nat} (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat < b.toNat + n) :
    ∃ i < n, a = b + BitVec.ofNat 64 i := by
  refine ⟨a.toNat - b.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := a.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem range_of_addr {b : BitVec 64} {n i : Nat} (hnw : NoWrap b n) (hi : i < n) :
    b.toNat ≤ (b + BitVec.ofNat 64 i).toNat ∧ (b + BitVec.ofNat 64 i).toNat < b.toNat + n := by
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- Two ranges not apart share a byte. -/
theorem common_of_not_apart {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2) (h : ¬Apart b n b2 n2) :
    ∃ a : BitVec 64, (b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n) ∧ (b2.toNat ≤ a.toNat ∧ a.toNat < b2.toNat + n2) := by
  unfold Apart at h
  rcases Nat.le_total b.toNat b2.toNat with hle | hle
  · exact ⟨b2, ⟨hle, by omega⟩, Nat.le_refl _, by omega⟩
  · exact ⟨b, ⟨Nat.le_refl _, by omega⟩, hle, by omega⟩

/-- A byte in two of a well-formed environment's regions: the same region. -/
theorem same_region {env : Env} (hwf : env.WF) {r1 r2 : Nat} {b1 b2 a : BitVec 64} {n1 n2 : Nat}
    (h1 : env.regions[r1]? = some (b1, n1)) (h2 : env.regions[r2]? = some (b2, n2))
    (ha1 : b1.toNat ≤ a.toNat ∧ a.toNat < b1.toNat + n1) (ha2 : b2.toNat ≤ a.toNat ∧ a.toNat < b2.toNat + n2) :
    r1 = r2 := by
  by_cases hne : r1 = r2
  · exact hne
  · have := hwf.disjoint r1 r2 b1 b2 n1 n2 hne h1 h2
    omega

/-! ## The call rule -/

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

theorem not_inDrop (hA : At2 k m0 fsz O A P g st) {drop : List Nat} {r' : Nat} (hr : r' ∉ drop) {b : BitVec 64}
    {nA : Nat} (hb : (A.regions g)[r']? = some (b, nA)) {a : BitVec 64} (ha : b.toNat ≤ a.toNat)
    (ha2 : a.toNat < b.toNat + nA) : ¬InDrop (A.envAt k g st.data) drop a := by
  rintro ⟨r, hrd, b2, n2, h2, h3, h4⟩
  have := same_region hA.wf hb h2 ⟨ha, ha2⟩ ⟨h3, h4⟩
  subst this
  exact hr hrd

/-- A dropped byte was not data memory at the entry. -/
theorem inDrop_born (hA : At2 k m0 fsz O A P g st) {drop : List Nat} (hd : drop.all (A.born.contains ·) = true)
    {a : BitVec 64} (ha : InDrop (A.envAt k g st.data) drop a) : m0.dmem.get? a = none := by
  obtain ⟨r, hr, b, n, hb, h1, h2⟩ := ha
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  exact hA.born r (by simpa using List.all_eq_true.mp hd r hr) b n hb i hi

/-- **A call leaf**: the callee's contract, then `B` with the ghosts the results and `infer` give. -/
theorem At2.call (hA : At2 k m0 fsz O A P g st) {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    {l : Label} {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} (hspec : Spec (Labels.label l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ0 : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {drop : List Nat} {cp : List (Nat × Nat × Nat)}
    (hok : callOk2 σ0 res resM A B p S lim clim drop cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) O B (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) p clim drop st1.data
        st2.data ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get? ((B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data)
        st2.data).base c.1 + BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data O B (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      P' (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe)
      (fun st2 => At2 k m0 fsz O B P' (gC σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOk2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfx, hrx⟩, hr⟩, hw⟩, hinh⟩, hlim⟩, hcov⟩, hdrop⟩, hbo⟩, hlo⟩, hnd⟩ := hok
  refine call_leaf hpc hspec hPc fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨he, hcp, hfr, hal, hP⟩ := hB st2 hq
  let E := A.envAt k g st.data
  let ex := exOf res resM
  let σ := infer σ0 ex A.toCut B.toCut S
  let g' := gC σ0 res resM A B S E st2.data
  have hnone : ∀ j, ex.contains j = false → res.find? (fun q => q.2 == j) = none ∧
      resM.find? (fun q => q.2.2 == j) = none := by
    intro j hj
    simp only [ex, exOf, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, List.mem_map, not_or,
      not_exists, not_and] at hj
    refine ⟨List.find?_eq_none.mpr fun q hq he => hj.1 q hq (by simpa using he),
      List.find?_eq_none.mpr fun q hq he => hj.2 q hq (by simpa using he)⟩
  have hv : GOk σ ex E g' := fun j hj => by
    show gC σ0 res resM A B S E st2.data j = _
    unfold gC
    rw [(hnone j hj).1, (hnone j hj).2]
  have hk1 := hm.kept hA.wf
  have hdrop' : ∀ r ∈ drop, A.born.contains r = true ∧ ∀ r2 < p, rmap σ ex A.toCut B.toCut r2 ≠ some r :=
    fun r hr => by
      have h := List.all_eq_true.mp hdrop r hr
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
      exact ⟨h.1, h.2⟩
  have hdb : drop.all (A.born.contains ·) = true := List.all_eq_true.mpr fun r hr => (hdrop' r hr).1
  -- a byte of a region of `A` outside `drop` stays data memory
  have hmapA : ∀ r' b nA, (A.regions g)[r']? = some (b, nA) → r' ∉ drop → Mapped st2.data.dmem b nA :=
    fun r' b nA hb hr i hi => by
      have hnw := hA.wf.noWrap r' b nA hb
      obtain ⟨h1, h2⟩ := range_of_addr (b := b) (n := nA) hnw hi
      exact he.kept _ (hk1 _ (hA.wf.mapped r' b nA hb i hi)) (not_inDrop hA hr hb h1 h2)
  have hwf2 : (B.envAt k g' st2.data).WF := wf_inherit2 hv hA.wf hinh (fun r' b nA hb => by
    by_cases hr : r' ∈ drop
    · exact .inl (hdrop' r' hr).2
    · exact .inr (hmapA r' b nA hb hr)) hfr
  have hkept : Kept m0.dmem st2.data.dmem := fun a ha => by
    have h1 := hk1 a (hA.kept a ha)
    by_cases hd : InDrop E drop a
    · rw [inDrop_born hA hdb hd] at ha
      cases ha
    · exact he.kept a h1 hd
  refine ⟨by rw [hi]; exact hpc2, hA.fixed.of_low fun j hj => ?_, hwf2,
    Cut2.match_of (fun q hq => ?_) (fun w hw' j hj => ?_) (labels_inherit hv (fun l r h => hA.m.labels l r h) hlo)
      hal, hkept, he.df.trans (hm.df.trans hA.df), ?_, outer_inherit hv hA.outer hinh hfr, hA.onw,
    born_inherit hv hA.born hinh hbo hfr, hP⟩
  · have h1 : ex.contains j = false := by
      cases hc : ex.contains j with
      | false => rfl
      | true =>
        have := List.all_eq_true.mp hrx j (by simpa using hc)
        simp only [decide_eq_true_eq] at this
        omega
    exact (hv j h1).trans (by rw [fixed_sv hfx hj]; rfl)
  · have hc := List.all_eq_true.mp hr q hq
    simp only [cregOk2, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with (hc | ⟨hcs, hc⟩) | ⟨hrsp, hc⟩
    · have hres : ∀ jg, res.find? (fun x => x.2 == jg) = some (q.1, jg) → st2.data.regs.get64 q.1 = g' jg := by
        intro jg hj
        show _ = gC σ0 res resM A B S E st2.data jg
        unfold gC
        rw [hj]
      split at hc
      · rename_i jg hj
        rw [hj]
        exact hres jg (of_decide_eq_true hc)
      · rename_i rb o hq2
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, hc⟩ := hc
        split at hc
        · rename_i jg n hj
          rw [hq2]
          have hb : (B.regions g')[rb]? = some (g' jg, n) := by rw [Cut.regions_get, hj]; rfl
          show st2.data.regs.get64 q.1 = (B.envAt k g' st2.data).base rb + BitVec.ofInt 64 0
          rw [Env.base_eq (env := B.envAt k g' st2.data) hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact hres jg (of_decide_eq_true hc)
        · cases hc
      · cases hc
    · rw [he.saved q.1 hcs]
      exact regOk_eval hv hm hc
    · split at hc
      · rename_i r o r' o' hs ht
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        rw [Reg64.eq_of_beq hrsp, tsub_eval hv ht]
        show rspOf st2.data = E.base r + BitVec.ofInt 64 (o + 8)
        rw [hsp2, show rspOf st1.data = _ from hm.regs .rsp _ hs, BitVec.ofInt_add, ← BitVec.add_assoc]
        rfl
      · cases hc
  · have hc := List.all_eq_true.mp hw w hw'
    simp only [cwordOk2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with (⟨⟨⟨hwp, hwsz⟩, hc⟩, hav⟩ | ⟨hwp, hc⟩) | hc
    · obtain ⟨r', b, nA, hA', hr', hsz, hb, hby⟩ := wordOk_bytes (d' := st2.data)
        (ret' := (Host.addrOf (k + B.ret)).toBitVec) hv hm hc
      rw [hr'] at hav
      rw [hb, ← hby j hj]
      have hnw := hA.wf.noWrap r' b nA hA'
      obtain ⟨h1, h2⟩ := range_of_addr (b := b) (n := nA) hnw (i := w.off + j) (by omega)
      refine he.frame _ fun hx => ?_
      rcases hx with hx | hx | hx
      · exact not_inLim hA.wf hA' hsz hav (by omega) (by omega) hx
      · obtain ⟨o, ho, hin⟩ := hx
        have hap := hA.outer r' b nA hA' o ho
        have honw := hA.onw o ho
        unfold NoWrap at honw
        rw [inRange_iff honw] at hin
        unfold Apart at hap
        omega
      · obtain ⟨r2, b2, n2, hp2, hb2, h3, h4⟩ := hx
        have hbB : (B.regions g')[w.r]? = some (b, sizeAt B.toCut w.r) := by
          obtain ⟨b3, nB, nA3, hB, hA3⟩ := rmap_spec hv hr'
          rw [hA', Option.some.injEq, Prod.mk.injEq] at hA3
          obtain ⟨rfl, -⟩ := hA3
          rw [hB, sizeAt_of hB]
        have hap := (hfr r2 hp2 b2 n2 hb2).2.2.1 w.r b (sizeAt B.toCut w.r) (by omega) hbB
        have hval := toNat_add_ofNat b (w.off + j) (by omega)
        unfold Apart at hap
        omega
    · simp only [copyWord, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨c, hc, ⟨⟨hcr, hco⟩, hcs⟩, hcv⟩ := hc
      split at hcv
      · rename_i v htv
        have hall := beq_iff_eq.mp (List.all_eq_true.mp hcv j (List.mem_range.mpr hj))
        obtain ⟨⟨bq, nq⟩, hA2⟩ : ∃ q, (A.regions g)[c.2.1]? = some q := by
          cases h : (A.regions g)[c.2.1]? with
          | none =>
            rw [Cut.regions_get] at h
            have : sizeAt A.toCut c.2.1 = 0 := by
              unfold sizeAt
              cases h' : A.rs[c.2.1]? with
              | none => rfl
              | some _ => rw [h'] at h; cases h
            omega
          | some q => exact ⟨q, rfl⟩
        have hsz := sizeAt_of hA2
        rw [← hcr]
        refine (hcp c hc (w.off + j) (by omega)).trans ?_
        rw [Env.base_eq (env := E) hA2, hm.withKnownMemory.mem c.2.1 bq nq hA2 (w.off + j) (by omega)]
        unfold memByte
        rw [hall, tsub_eval hv htv]
        rfl
      · cases hcv
    · simp only [resWord, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨⟨hwp, hwn⟩, hc⟩ := hc
      split at hc
      · rename_i rA hrA
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hsz, hc⟩ := hc
        obtain ⟨b, nB, nA, hB, hA'⟩ := rmap_spec hv hrA
        have hsA := sizeAt_of hA'
        have hnd : rA ∉ drop := fun hd => (hdrop' rA hd).2 w.r hwp hrA
        have hmap := (hmapA rA b nA hA' hnd).shift (o := w.off) (n' := 8) (by omega)
        have hval : ∀ jg, isResM res resM rA w.off jg = true →
            g' jg = word st2.data.dmem (b + BitVec.ofNat 64 w.off) := by
          intro jg hj
          simp only [isResM, Bool.and_eq_true, decide_eq_true_eq] at hj
          show gC σ0 res resM A B S E st2.data jg = _
          unfold gC
          rw [hj.2, hj.1]
          simp only
          rw [Env.base_eq (env := E) hA']
        have hv8 : w.v.eval (B.env g' st2.data (Host.addrOf (k + B.ret)).toBitVec) =
            word st2.data.dmem (b + BitVec.ofNat 64 w.off) := by
          split at hc
          · rename_i jg hj
            rw [hj]
            exact hval jg hc
          · rename_i rN o hj
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨rfl, hc⟩ := hc
            split at hc
            · rename_i jg n hjj
              rw [hj]
              have hb : (B.regions g')[rN]? = some (g' jg, n) := by rw [Cut.regions_get, hjj]; rfl
              show (B.env g' st2.data (Host.addrOf (k + B.ret)).toBitVec).base rN + BitVec.ofInt 64 0 = _
              rw [Env.base_eq (env := B.env g' st2.data (Host.addrOf (k + B.ret)).toBitVec) hb,
                show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
              exact hval jg hc
            · cases hc
          · cases hc
        rw [Env.base_eq (env := B.env g' st2.data (Host.addrOf (k + B.ret)).toBitVec) hB, hv8, BitVec.ofNat_add,
          ← BitVec.add_assoc]
        exact get?_of_word hmap (by omega)
      · cases hc
  · intro a ha
    have hf1 := hA.frame
    have hf2 := hm.sameOutside_within hA.wf hlim
    have hnB : ∀ a, NewIn B g' p a → InLim (B.envAt k g' st2.data) B.dirty a := by
      rintro a ⟨r, b, n, hp, hb, h1, h2⟩
      have hr : r < B.rs.length := by
        rw [Cut.regions_get] at hb
        by_cases hc : r < B.rs.length
        · exact hc
        · rw [List.getElem?_eq_none (by omega)] at hb
          cases hb
      have h := List.all_eq_true.mp hnd r (List.mem_range.mpr hr)
      simp only [Bool.or_eq_true, decide_eq_true_eq, show ¬r < p by omega, false_or, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨q, hq, ⟨rfl, hq0⟩, hqs⟩ := h
      rw [sizeAt_of hb] at hqs
      exact ⟨q, hq, b, n, hb, by omega, by omega⟩
    by_cases hX : InLim E (A.dirty ++ lim ++ clim) a
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hX
      have hc := List.all_eq_true.mp hcov q hq
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with hc | ⟨hcd, hcs⟩
      · exact absurd (.inl (covered_spec hv hc ⟨q, List.mem_singleton_self _, b, sz, hb, h1, h2⟩)) ha
      · have hsq := sizeAt_of (c := A.toCut) hb
        have hd : InDrop E drop a := ⟨q.1, by simpa using hcd, b, sz, hb, by omega, by omega⟩
        rw [inDrop_born hA hdb hd]
        rcases he.freed a hd with hn | hn
        · exact absurd (.inl (hnB a hn)) ha
        · exact hn
    · have hX' : ¬(InLim E A.dirty a ∨ InLim E lim a ∨ InLim E clim a) := fun h => hX (by
        rw [inLim_append, inLim_append]
        rcases h with h | h | h
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr h)
      have hO : ¬InOuter O a := fun h => ha (.inr h)
      exact (he.frame a fun h => h.elim (fun h => hX' (.inr (.inr h))) fun h => h.elim hO
        fun h => ha (.inl (hnB a h))).trans ((hf2 a fun h => hX' (.inr (.inl h))).trans
        (hf1 a fun h => h.elim (fun h => hX' (.inl h)) hO))

end

end

end X86.Cfg
