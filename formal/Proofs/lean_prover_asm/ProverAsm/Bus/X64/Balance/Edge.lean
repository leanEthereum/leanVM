module

public import ProverAsm.Bus.X64.Balance.LeafChk
public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.Cfg.Call2

/-!
# `prove_balance`'s part B: an edge's step, a call's

A leaf `lf` of a walk from `A` that `leafOk A (.edge B p)` checks is at `B` (`At2.edgeStep`), given what the check
cannot decide: `B`'s new regions (`Fresh2`), its aliases and bounds, its facts, and that a byte the heap part held
or that was not data memory at the entry is still the heap part's or outer memory.

A call leaf that `leafOk A (.callTo c)` checks, into a callee whose contract returns or stops (`Stp`), is at `c.B`
after the return or at `Stp` (`At2.callStep`), given the callee's effect (`CallEff`) and the rest of what the check
cannot decide: the copies, `c.B`'s new regions, aliases, bounds and facts.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- A byte of a born region's range: outer memory, or not data memory at the entry. -/
theorem born_byte (hA : At2 k m0 fsz Out H A P g st) {q : Nat × Nat × Nat} (hb : A.born.contains q.1 = true)
    (hs : q.2.2 ≤ sizeAt A.toCut q.1) {a : BitVec 64} (ha : InLim (A.envAt k g st.data) [q] a) :
    Out a ∨ Unm m0 a := by
  obtain ⟨q', hq', b, sz, hr, h1, h2⟩ := ha
  rw [List.mem_singleton] at hq'
  subst hq'
  have hr' : (A.regions g)[q'.1]? = some (b, sz) := hr
  have hsz := sizeAt_of hr'
  have hnw := hA.wf.noWrap _ _ _ hr
  have hidx : a = b + BitVec.ofNat 64 (a.toNat - b.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rcases hA.born q'.1 (List.contains_iff_mem.mp hb) b sz hr' (a.toNat - b.toNat) (by omega) with h | h
  · exact .inl (hidx ▸ h)
  · right
    unfold Unm
    rw [hidx, h]
    rfl

/-- **An edge's step**: a leaf that `leafOk A (.edge B p)` checks, from `A`, is at `B`. -/
theorem At2.edgeStep (hA : At2 k m0 fsz Out H A P g st) {lf : Leaf} {p : Nat}
    (hok : leafOk A (.edge B p) lf = true) (hl : lf.Holds (A.envAt k g st.data) k st')
    (hfr : Fresh2 m0 st'.data Out B (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hH : ∀ a, H g a ∨ Unm m0 a → H' (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) a ∨ Out a)
    (hP : P' (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz Out H' B P' (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) st' := by
  unfold leafOk edgeB at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨hstop, hok, hcov⟩ := hok
  obtain ⟨hm, -, hpc⟩ := hl
  rw [hstop] at hpc
  have hv : GOk (sigmaOf A B lf.S) [] (A.envAt k g st.data) (gOf (sigmaOf A B lf.S) (A.envAt k g st.data)) :=
    fun _ _ => rfl
  refine hA.next_out hm hpc hok hfr hal hbd (fun a ha => ?_) hP
  rcases ha with ha | ha
  · obtain ⟨q, hq, hrest⟩ := ha
    have hc := List.all_eq_true.mp hcov q hq
    simp only [coveredB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with hc | ⟨hb, hs⟩
    · exact .inl (covered_spec hv hc ⟨q, List.mem_singleton_self _, hrest⟩)
    · exact .inr ((born_byte hA hb hs ⟨q, List.mem_singleton_self _, hrest⟩).elim
        (fun h => .inr h) fun h => hH a (.inr h))
  · exact .inr (hH a (.inl ha))

/-- Where a call leaf enters its callee: a label's address, or the value it calls through. -/
def callEntry (env : Env) : Stop → Option Int64
  | .call l _ => some (Kraken.Labels.label! l)
  | .callAt t _ => some (Int64.ofBitVec (t.eval env))
  | _ => none

/-- The ghosts after a call's return as `c`, from the leaf `S` of a walk from `A`. -/
abbrev CallB.ghosts (c : CallB) (A : Cut2) (S : SState) (env : Env) (d2 : MachineData) : Nat → BitVec 64 :=
  gC (sigmaOf A c.B S (exOf c.res c.resM)) c.res c.resM env d2

/-- **A call's step**: a call leaf that `leafOk A (.callTo c)` checks, from `A`, into a callee entered at `e`
whose contract returns as `Qc` or stops (`Stp`), is at `c.B` after the return or at `Stp`. -/
theorem At2.callStep {Stp : MachineState → Prop} (hA : At2 k m0 fsz Out H A P g st) {lf : Leaf} {c : CallB}
    (hok : leafOk A (.callTo c) lf = true) {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1)
    {e : Int64} (he : callEntry (A.envAt k g st.data) lf.stop = some e)
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st) ⟨m, e⟩)
    (hPc : Pc st1.data) {Rc : BitVec 64 → Prop}
    (hH : ∀ g' a, H g a → H' g' a ∨ Out a ∨ Unm m0 a)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) Out m0 c.B (c.ghosts A lf.S (A.envAt k g st.data) st2.data) c.p c.clim Rc
        st1.data st2.data ∧
      (∀ q ∈ c.cp, ∀ j < q.2.2, st2.data.dmem.get?
        ((c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data).base q.1 + BitVec.ofNat 64 j) =
        st1.data.dmem.get? ((A.envAt k g st.data).base q.2.1 + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data Out c.B (c.ghosts A lf.S (A.envAt k g st.data) st2.data) c.p ∧
      (∀ q ∈ c.B.aliases,
        q.1.eval (c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data) =
        (c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ c.B.bounds,
        (q.1.eval (c.B.envAt k (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      P' (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 =>
      At2 k m0 fsz Out H' c.B P' (c.ghosts A lf.S (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  unfold leafOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hstop, hcall⟩ := hok
  simp only [callB, Bool.and_eq_true] at hcall
  obtain ⟨hok2, hcov⟩ := hcall
  obtain ⟨hm, -, hpc⟩ := hl
  have hpe : st1.pc = e ∧ retOf st1.data = Host.addrOf (k + c.B.i) := by
    generalize lf.stop = s at hstop hpc he
    cases s with
    | call l i =>
      simp only [beq_iff_eq] at hstop
      simp only [callEntry, Option.some.injEq] at he
      exact ⟨hpc.1.trans he, hstop ▸ hpc.2⟩
    | callAt t i =>
      simp only [beq_iff_eq] at hstop
      simp only [callEntry, Option.some.injEq] at he
      exact ⟨hpc.1.trans he, hstop ▸ hpc.2⟩
    | _ => exact absurd hstop Bool.false_ne_true
  obtain ⟨d1, pc1⟩ := st1
  obtain ⟨rfl, hret⟩ := hpe
  refine Eventually.bind (hspec d1 hPc) fun st2 h => h.elim (fun h => .done _ (.inl ?_)) fun h => .done _ (.inr h)
  refine At2.call_result (st1 := ⟨d1, pc1⟩) (Rc := Rc) hA hm rfl hok2 (h.1.trans hret) h.2.1 h.2.2 fun st2 hq => ?_
  obtain ⟨he', hcp, hfr, hal, hbd, hP⟩ := hB st2 hq
  refine ⟨he', hcp, hfr, hal, hbd, fun a ha => ?_, hP⟩
  rcases ha with ⟨q, hq, hrest⟩ | ha
  · have hc := List.all_eq_true.mp hcov q hq
    simp only [coveredB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with hc | ⟨hb, hs⟩
    · exact .inl (covered_spec (gC_gok _ _ _ _ _) hc ⟨q, List.mem_singleton_self _, hrest⟩)
    · exact .inr (.inr (born_byte hA hb hs ⟨q, List.mem_singleton_self _, hrest⟩))
  · exact .inr (hH _ a ha)

end

end

end ProverAsm.Bus.X64.Balance
