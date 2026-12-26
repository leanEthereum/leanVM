module

public import Elf.X64.Sym.Cfg.At2

/-!
# Symbolic cuts, phase 2: calls

`At2.call`: a call leaf, the callee's contract, then the cut after it. The check `callOk2` covers the registers (a
result's ghost, a callee-saved register, RSP, a new region's base in a result register), the words (kept outside the
callee's ranges `clim`, or copied into a new region from one of `A`'s, `cp`), the frame (every range of `A`, of the leaf
and of the callee in `B`'s dirty ranges, its heap part, the outer memory or where the entry had no data memory:
the proof's `hcov`), and `B`'s new regions dirty whole and writable. What the callee did is `CallEff`, from its contract: its footprint `Rc` (memory it
may change besides `clim` and the new regions) lies in the function's outer memory or where the entry had no data
memory, and is apart from the function's regions; a new region from an allocator is `fresh2_alloc`.

Ported from `X86.Cfg.Sim2Call` and `X86.Cfg.Sim2Kit` of Tom Wambsgans's pull request 909.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

/-- An address in `B`'s regions from `p` on. -/
def NewIn (B : Cut2) (g' : Nat → BitVec 64) (p : Nat) (a : BitVec 64) : Prop :=
  ∃ r b n, p ≤ r ∧ (B.regions g')[r]? = some (b, n) ∧ b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n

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

/-- `B`'s regions from `p` on are not read-only. -/
def newRw (B : Cut2) (p : Nat) : Bool :=
  (List.range B.rs.length).all fun r => decide (r < p) || !B.ro.contains r

/-- A call leaf's edge to `B` under `σ`: results `res` and `resM`, the callee's ranges `clim`,
copies `cp`. -/
def callOk2 (σ : List (Nat × Sym)) (res : List (Reg64 × Nat)) (resM : List (Nat × Nat × Nat))
    (A B : Cut2) (p : Nat) (S : SState) (lim clim : List (Nat × Nat × Nat))
    (cp : List (Nat × Nat × Nat)) : Bool :=
  let ex := exOf res resM
  σ.all (fun q => decide (18 ≤ q.1)) && ex.all (fun j => decide (18 ≤ j)) &&
    B.regs.all (cregOk2 σ res ex A.toCut B.toCut S) && B.vregs.isEmpty &&
    B.words.all (cwordOk2 σ res resM A.toCut B.toCut S clim cp p) &&
    inherits σ ex A.toCut B.toCut p && roOk σ ex A.toCut B.toCut p && writesWithin S lim &&
    bornOk σ ex A B p && labelsOk σ ex A B && newDirty B p && newRw B p

/-- The ghosts after a call. -/
def gC [Kraken.Labels] (σ : List (Nat × Sym)) (res : List (Reg64 × Nat))
    (resM : List (Nat × Nat × Nat)) (env : Env) (d2 : MachineData) (j : Nat) : BitVec 64 :=
  match res.find? (fun q => q.2 == j) with
  | some q => d2.regs.get64 q.1
  | none => match resM.find? (fun q => q.2.2 == j) with
    | some q => word d2.dmem (env.base q.1 + BitVec.ofNat 64 q.2.1)
    | none => (sv σ j).eval env

/-- What a callee did from `d1` to `d2`, `E` the environment of the call: memory outside its ranges
`clim`, its footprint `Rc` and the new regions of `B` as it was; its footprint lies in the outer memory
`Out` or where `m0` had no data memory, `Out` or where `m0` had no data memory, and is apart from `E`'s regions; data memory kept, but, with
`rel = some R`, bytes of the footprint that lie in `R` or where `m0` had no data memory (which the callee
may have unmapped); the callee-saved registers. -/
structure CallEff (E : Env) (Out : BitVec 64 → Prop) (m0 : MachineData) (B : Cut2)
    (g' : Nat → BitVec 64) (p : Nat) (clim : List (Nat × Nat × Nat))
    (Rc : BitVec 64 → Prop) (d1 d2 : MachineData) (rel : Option (BitVec 64 → Prop) := none) :
    Prop where
  frame : SameOutside d1.dmem d2.dmem (fun a => InLim E clim a ∨ Rc a ∨ NewIn B g' p a)
  rc : ∀ a, Rc a → Out a ∨ Unm m0 a
  apart : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
    ∀ i < n, ¬Rc (b + BitVec.ofNat 64 i)
  kept : KeptRel (rel.map fun R a => Rc a ∧ (R a ∨ Unm m0 a)) d1.dmem d2.dmem
  saved : ∀ r, calleeSaved r = true → d2.regs.get64 r = d1.regs.get64 r

section
variable {E : Env} {Out : BitVec 64 → Prop} {m0 : MachineData} {B : Cut2} {g' : Nat → BitVec 64}
  {p : Nat} {clim : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop} {d1 d2 : MachineData}
  {rel : Option (BitVec 64 → Prop)}

/-- A callee that keeps all data memory, in a function that may release some. -/
theorem CallEff.toRel (h : CallEff E Out m0 B g' p clim Rc d1 d2) :
    CallEff E Out m0 B g' p clim Rc d1 d2 rel :=
  ⟨h.frame, h.rc, h.apart, Kept.toRel h.kept, h.saved⟩

/-- A byte outside the callee's footprint is still data memory. -/
theorem CallEff.mapped (h : CallEff E Out m0 B g' p clim Rc d1 d2 rel) {a : BitVec 64} (hRc : ¬Rc a)
    (ha : (d1.dmem.get? a).isSome) : (d2.dmem.get? a).isSome := by
  have hk := h.kept
  cases rel with
  | none => exact hk a ha
  | some R => exact hk a (fun h' => hRc h'.1) ha

/-- What the function keeps of its entry's data memory, across the call. -/
theorem CallEff.keptRel (h : CallEff E Out m0 B g' p clim Rc d1 d2 rel)
    (h0 : KeptRel rel m0.dmem d1.dmem) : KeptRel rel m0.dmem d2.dmem := by
  have hk := h.kept
  cases rel with
  | none => exact Kept.trans h0 hk
  | some R =>
    refine fun a ha hm => hk a (fun h' => h'.2.elim ha fun hu => ?_) (h0 a ha hm)
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hm
    cases hm

end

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

/-! ## The call rule -/

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
  {rel : Option (BitVec 64 → Prop)}

omit [Host] in
/-- The ghosts outside the results are `σ`'s. -/
theorem gC_gok [Kraken.Labels] (σ : List (Nat × Sym)) (res : List (Reg64 × Nat))
    (resM : List (Nat × Nat × Nat)) (env : Env) (d2 : MachineData) :
    GOk σ (exOf res resM) env (gC σ res resM env d2) := fun j hj => by
  have hnone : res.find? (fun q => q.2 == j) = none ∧ resM.find? (fun q => q.2.2 == j) = none := by
    simp only [exOf, List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append,
      List.mem_map, not_or, not_exists, not_and] at hj
    exact ⟨List.find?_eq_none.mpr fun q hq he => hj.1 q hq (by simpa using he),
      List.find?_eq_none.mpr fun q hq he => hj.2 q hq (by simpa using he)⟩
  unfold gC
  rw [hnone.1, hnone.2]

omit [Host] in
theorem regions_lt {B : Cut} {g' : Nat → BitVec 64} {r : Nat} {x : BitVec 64 × Nat}
    (h : (B.regions g')[r]? = some x) : r < B.rs.length :=
  Classical.byContradiction fun hc => by
    rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at h
    cases h

/-- **After a call's return**: a state `st2` that the callee's contract relates to `st1`, at the
return address with RSP 8 above, is at `B` under `σ` and the results `res` and `resM`. -/
theorem At2.call_result (hA : At2 k m0 fsz Out H A P g st rel) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    {Qc : MachineData → MachineData → Prop} (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    {st2 : MachineState} (hpc2 : st2.pc = Host.addrOf (k + i))
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq : Qc st1.data st2.data)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data rel ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 rel := by
  simp only [callOk2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfx, hrx⟩, hr⟩, hve⟩, hw⟩, hinh⟩, hro⟩, hlim⟩, hbo⟩, hlo⟩, hnd⟩, hnr⟩ := hok
  obtain ⟨he, hcp, hfr, hal, hbd, hcov, hP⟩ := hB st2 hq
  let E := A.envAt k g st.data
  let ex := exOf res resM
  let g' := gC σ res resM E st2.data
  have hv : GOk σ ex E g' := gC_gok σ res resM E st2.data
  have hk1 := hm.kept_ro hA.wf
  have hnrw : ∀ r, p ≤ r → r < B.rs.length → r ∉ B.ro := fun r hr hlt hc => by
    have := List.all_eq_true.mp hnr r (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at this
    exact this.elim (fun h => by omega) fun h => h hc
  -- a byte of a region of `A` stays data memory
  have hmapA : ∀ r' b nA, (A.regions g)[r']? = some (b, nA) → Mapped st2.data.dmem b nA :=
    fun r' b nA hb i hi => he.mapped (he.apart r' b nA hb i hi) (hk1 _ (hA.wf.mapped r' b nA hb i hi))
  have hwf2 : (B.envAt k g' st2.data).WFRo := wf_inherit2 hv hA.wf hinh hro
    (fun r' b nA hb => .inr (hmapA r' b nA hb)) hfr
  have hkept : KeptRel rel m0.dmem st2.data.dmem := he.keptRel (hA.kept.trans hk1)
  refine ⟨by rw [hi]; exact hpc2, hA.fixed.of_low fun j hj => ?_, hwf2,
    Cut2.match_of (fun q hq => ?_) (fun w hw' j hj => ?_)
      (labels_inherit hv (fun l r h => hA.m.labels l r h) hlo) hal
      (fun p hp => by simp [List.isEmpty_iff.mp hve] at hp) hbd, hkept, ?_,
    outer_inherit hv hA.outer hinh hbo hfr, born_inherit hv hA.born hinh hbo hfr, hP⟩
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
    · have hres : ∀ jg, res.find? (fun x => x.2 == jg) = some (q.1, jg) →
          st2.data.regs.get64 q.1 = g' jg := by
        intro jg hj
        show _ = gC σ res resM E st2.data jg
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
          rw [Env.base_eq (env := B.envAt k g' st2.data) hb,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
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
        rw [hsp2, show rspOf st1.data = _ from hm.regs .rsp _ hs, BitVec.ofInt_add,
          ← BitVec.add_assoc]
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
      · exact he.apart r' b nA hA' (w.off + j) (by omega) hx
      · obtain ⟨r2, b2, n2, hp2, hb2, h3, h4⟩ := hx
        have hbB : (B.regions g')[w.r]? = some (b, sizeAt B.toCut w.r) := by
          obtain ⟨b3, nB, nA3, hB, hA3⟩ := rmap_spec hv hr'
          rw [hA', Option.some.injEq, Prod.mk.injEq] at hA3
          obtain ⟨rfl, -⟩ := hA3
          rw [hB, sizeAt_of hB]
        have hap := (hfr r2 hp2 b2 n2 hb2).2.2.1 w.r b (sizeAt B.toCut w.r) (by omega) hbB
          (.inl (hnrw r2 hp2 (regions_lt hb2)))
        have hval := toNat_add_ofNat b (w.off + j) (by omega)
        unfold Apart at hap
        omega
    · simp only [copyWord, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hc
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
        rw [Env.base_eq (env := E) hA2,
          hm.withKnownMemory.mem c.2.1 bq nq hA2 (w.off + j) (by omega)]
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
        have hmap := (hmapA rA b nA hA').shift (o := w.off) (n' := 8) (by omega)
        have hval : ∀ jg, isResM res resM rA w.off jg = true →
            g' jg = word st2.data.dmem (b + BitVec.ofNat 64 w.off) := by
          intro jg hj
          simp only [isResM, Bool.and_eq_true, decide_eq_true_eq] at hj
          show gC σ res resM E st2.data jg = _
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
              have hb : (B.regions g')[rN]? = some (g' jg, n) := by
                rw [Cut.regions_get, hjj]; rfl
              show (B.env g' st2.data (Host.addrOf (k + B.ret)).toBitVec).base rN +
                BitVec.ofInt 64 0 = _
              rw [Env.base_eq (env := B.env g' st2.data (Host.addrOf (k + B.ret)).toBitVec) hb,
                show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
              exact hval jg hc
            · cases hc
          · cases hc
        rw [Env.base_eq (env := B.env g' st2.data (Host.addrOf (k + B.ret)).toBitVec) hB, hv8,
          BitVec.ofNat_add, ← BitVec.add_assoc]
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
      simp only [Bool.or_eq_true, decide_eq_true_eq, show ¬r < p by omega, false_or,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨q, hq, ⟨rfl, hq0⟩, hqs⟩ := h
      rw [sizeAt_of hb] at hqs
      exact ⟨q, hq, b, n, hb, by omega, by omega⟩
    by_cases hX : InLim E (A.dirty ++ lim ++ clim) a ∨ H g a
    · exfalso
      rcases hcov a hX with h | h | h | h
      · exact ha (.inl h)
      · exact ha (.inr (.inl h))
      · exact ha (.inr (.inr (.inl h)))
      · exact ha (.inr (.inr (.inr h)))
    · have hX' : ¬(InLim E A.dirty a ∨ InLim E lim a ∨ InLim E clim a ∨ H g a) := fun h => hX (by
        rw [inLim_append, inLim_append]
        rcases h with h | h | h | h
        · exact .inl (.inl (.inl h))
        · exact .inl (.inl (.inr h))
        · exact .inl (.inr h)
        · exact .inr h)
      have hRc : ¬Rc a := fun h => ha (.inr (.inr (he.rc a h)))
      exact (he.frame a fun h => h.elim (fun h => hX' (.inr (.inr (.inl h))))
        fun h => h.elim hRc fun h => ha (.inl (hnB a h))).trans
        ((hf2 a fun h => hX' (.inr (.inl h))).trans
        (hf1 a fun h => h.elim (fun h => hX' (.inl h)) fun h => h.elim
          (fun h => hX' (.inr (.inr (.inr h)))) fun h => ha (.inr (.inr h))))


/-- **A call leaf**: the callee's contract, then `B` under `σ` and the results `res` and `resM`. -/
theorem At2.call (hA : At2 k m0 fsz Out H A P g st rel) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    {Qc : MachineData → MachineData → Prop}
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data rel ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 rel) st1 :=
  call_leaf hpc hspec hPc fun _ hpc2 hsp2 hq =>
    .done _ (At2.call_result hA hm hi hok hpc2 hsp2 hq hB)

/-- **A call leaf through a symbolic target** (`Stop.callAt t`, `callq *40(%r8)`): the target's value
is the address of the label `l` (`ht`: usually a word of the precondition, a vtable slot, equal to a
function's address), and the callee's contract `Spec (label! l)` is as for a direct call. -/
theorem At2.callAt (hA : At2 k m0 fsz Out H A P g st rel) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    {Qc : MachineData → MachineData → Prop}
    {t : Sym} {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.callAt t i))
    (ht : Int64.ofBitVec (t.eval (A.envAt k g st.data)) = Kraken.Labels.label! l)
    {Pc : MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) Pc Qc) (hPc : Pc st1.data)
    (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data rel ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 rel) st1 :=
  callAt_leaf hpc ht hspec hPc fun _ hpc2 hsp2 hq =>
    .done _ (At2.call_result hA hm hi hok hpc2 hsp2 hq hB)

/-- **A call leaf, the callee's run may stop**: its contract is `Qc` on a return or `Stp` (a stop
entry, a panic or an abort), and the proof is then at `Stp` instead of at `B`. -/
theorem At2.callS {Stp : MachineState → Prop} (hA : At2 k m0 fsz Out H A P g st rel) {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    {Qc : MachineData → MachineData → Prop}
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data)
    (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} {cp : List (Nat × Nat × Nat)} {Rc : BitVec 64 → Prop}
    (hok : callOk2 σ res resM A B p S lim clim cp = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data rel ∧
      (∀ c ∈ cp, ∀ j < c.2.2, st2.data.dmem.get?
        ((B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base c.1 +
          BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base c.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat <
          q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ Out a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 fsz Out H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 rel ∨ Stp st2) st1 :=
  call_leafS hpc hspec hPc (fun _ hpc2 hsp2 hq =>
    .done _ (.inl (At2.call_result hA hm hi hok hpc2 hsp2 hq hB))) fun _ h => .done _ (.inr h)

end

/-! ## A region a callee allocated -/

/-- **A region a callee allocated or moved**, `B`'s only new one (index `p`, born): data memory after
the call, not wrapping, apart from `B`'s other regions, each byte outer memory or not data memory at
the entry. -/
theorem fresh2_new {m0 d2 : MachineData} {Out : BitVec 64 → Prop} {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} (hlen : B.rs.length = p + 1) (hborn : p ∈ B.born)
    {b : BitVec 64} {n : Nat} (hb : (B.regions g')[p]? = some (b, n))
    (hmap : Mapped d2.dmem b n) (hnw : NoWrap b n)
    (happ : ∀ r2 b2 n2, r2 ≠ p → (B.regions g')[r2]? = some (b2, n2) → (p ∉ B.ro ∨ r2 ∉ B.ro) →
      Apart b n b2 n2)
    (hnone : ∀ i < n, Out (b + BitVec.ofNat 64 i) ∨ m0.dmem.get? (b + BitVec.ofNat 64 i) = none) :
    Fresh2 m0 d2 Out B g' p := by
  intro r hr b' n' hb'
  have hrp : r = p := by
    rcases Nat.lt_or_ge r (p + 1) with h | h
    · omega
    · rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb'
      cases hb'
  subst hrp
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  exact ⟨hmap, hnw, happ, fun h => absurd hborn h, fun _ => hnone⟩

end

end NativeRustcX64.Sym.Cfg
