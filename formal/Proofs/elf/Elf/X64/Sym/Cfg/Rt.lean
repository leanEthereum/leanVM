module

public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Elf.X64.Sym.WalkAcc

/-!
# Calls into the runtime in a cut proof

The prover's code calls the C library (`memcpy`, the allocator) under contracts that frame the
runtime's memory, not a list of ranges (`ProverAsm.Runtime.RtPre`, `RtPost`, `Handed`). Here:

- `CallEff.of_rtpost`: a call's `RtPost` is a `CallEff` whose footprint is the runtime's memory
  `σ.own`, the scratch stack, the caller's gift `G` and the bytes that were not data memory. The
  function's outer memory `Out` holds the runtime's memory at the entry, the scratch stack and the
  gift; what the runtime owns later is in it or was not data memory at the entry (the last clause
  of `RtPost`), which is the proof's own invariant. `CallEff.of_rtpost_in`: the same with the gift in the
  callee's ranges of the caller's regions (a result in the caller's frame).
- `fresh2_handed`: the block a call handed out (`Handed`) as the new born region of the cut after
  the call.
- `stop_call`: a call of a stop entry (a panic) whose return address is not its cut's is a cut of
  its own; a walk from `stopS`, the 8 bytes below RSP alone, reaches the stop entry, so a leaf there
  does (`At2.stop_leaf`). `stop_callAcc`: its steps access only those 8 bytes.
-/

namespace NativeRustcX64.Sym.Cfg

open ProverAsm.Runtime

@[expose] public section

/-- **A call into the runtime is a `CallEff`.** `hown`, `hscr` and `hG` put the runtime's memory, the
scratch stack and the gift in the outer memory or where the entry had no data memory; the caller's
regions are data memory before the call and apart from all three (`hmapped`, `happ`). -/
theorem CallEff.of_rtpost [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop}
    {d1 d2 m0 : MachineData} {E : Env} {Out : BitVec 64 → Prop} {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hpost : RtPost rt S σ σ' G d1 d2) (hk0 : Kept m0.dmem d1.dmem)
    (hown : ∀ a, σ.own a → Out a ∨ Unm m0 a) (hscr : ∀ a, scratch d1 S a → Out a ∨ Unm m0 a)
    (hG : ∀ a, G a → Out a ∨ Unm m0 a)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 S (b + BitVec.ofNat 64 i) ∨
        G (b + BitVec.ofNat 64 i))) :
    CallEff E Out m0 B g' p clim
      (fun a => σ.own a ∨ scratch d1 S a ∨ G a ∨ (d1.dmem.get? a).isNone) d1 d2 where
  frame := hpost.2.2.2.1.mono fun a h => .inr (.inl h)
  rc a h := by
    rcases h with h | h | h | h
    · exact hown a h
    · exact hscr a h
    · exact hG a h
    · refine .inr ?_
      unfold Unm
      cases h0 : m0.dmem.get? a with
      | none => rfl
      | some _ =>
        have := hk0 a (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  apart r b n hr i hi h := by
    rcases h with h | h | h | h
    · exact happ r b n hr i hi (.inl h)
    · exact happ r b n hr i hi (.inr (.inl h))
    · exact happ r b n hr i hi (.inr (.inr h))
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.1.2
  saved := hpost.1.1

/-- **A call into the runtime that writes the caller's regions** is a `CallEff`: as `CallEff.of_rtpost`, but
the gift `G` lies in the callee's ranges `clim` of the caller's regions (a result the callee writes in the
caller's frame), so the footprint is the runtime's memory, the scratch stack and the bytes that were not data
memory. -/
theorem CallEff.of_rtpost_in [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop}
    {d1 d2 m0 : MachineData} {E : Env} {Out : BitVec 64 → Prop} {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hpost : RtPost rt S σ σ' G d1 d2) (hk0 : Kept m0.dmem d1.dmem)
    (hown : ∀ a, σ.own a → Out a ∨ Unm m0 a) (hscr : ∀ a, scratch d1 S a → Out a ∨ Unm m0 a)
    (hG : ∀ a, G a → InLim E clim a)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 S (b + BitVec.ofNat 64 i))) :
    CallEff E Out m0 B g' p clim
      (fun a => σ.own a ∨ scratch d1 S a ∨ (d1.dmem.get? a).isNone) d1 d2 where
  frame := hpost.2.2.2.1.mono fun a h => by
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (hG a h)
    · exact .inr (.inl (.inr (.inr h)))
  rc a h := by
    rcases h with h | h | h
    · exact hown a h
    · exact hscr a h
    · refine .inr ?_
      unfold Unm
      cases h0 : m0.dmem.get? a with
      | none => rfl
      | some _ =>
        have := hk0 a (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  apart r b n hr i hi h := by
    rcases h with h | h | h
    · exact happ r b n hr i hi (.inl h)
    · exact happ r b n hr i hi (.inr h)
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  kept := hpost.1.2
  saved := hpost.1.1

/-- **The block a call handed out** is the new born region of the cut after the call (`B`'s region
`p`, the only new one): the runtime handed it out as `Handed` says, and `B`'s other regions are
data memory before the call and not the runtime's. -/
theorem fresh2_handed {S : Nat} {σ σ' : RtState} {d1 d2 m0 : MachineData}
    {Out : BitVec 64 → Prop} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat}
    (hlen : B.rs.length = p + 1) (hborn : p ∈ B.born) (hk0 : Kept m0.dmem d1.dmem)
    (hown : ∀ a, σ.own a → Out a ∨ Unm m0 a) {b : BitVec 64} {n : Nat}
    (hb : (B.regions g')[p]? = some (b, n)) (hn : 0 < n)
    (hH : Handed S σ σ' (fun _ ↦ False) d1 d2 b n)
    (hreg : ∀ (r2 : Nat) (b2 : BitVec 64) (n2 : Nat), r2 ≠ p →
      (B.regions g')[r2]? = some (b2, n2) →
      0 < n2 ∧ Mapped d1.dmem b2 n2 ∧ ∀ j < n2, ¬σ.own (b2 + BitVec.ofNat 64 j)) :
    Fresh2 m0 d2 Out B g' p := by
  refine fresh2_new hlen hborn hb hH.1 hH.2.1 (fun r2 b2 n2 hne hb2 _ => ?_) (fun i hi => ?_)
  · obtain ⟨hn2, hmap2, hnotown⟩ := hreg r2 b2 n2 hne hb2
    refine Classical.byContradiction fun hap => ?_
    obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
    rcases (hH.2.2 i hi).1 with h | h | h
    · rw [hj'] at h
      exact hnotown j hj h
    · have := hmap2 j hj
      rw [← hj', Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact h
  · rcases (hH.2.2 i hi).1 with h | h | h
    · rcases hown _ h with h | h
      · exact .inl h
      · exact .inr (Option.isNone_iff_eq_none.mp h)
    · refine .inr ?_
      cases h0 : m0.dmem.get? (b + BitVec.ofNat 64 i) with
      | none => rfl
      | some _ =>
        have := hk0 _ (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · exact h.elim

/-! ## A call of a stop entry -/

/-- The state of a stop call's walk: RSP 8 into the 8 bytes below it. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

section
variable [Host] {k : Nat}

/-- **A stop call from a walk's leaves**: from a state at `d` whose 8 bytes below RSP are data
memory, a walk from `stopS` whose leaves all call stop entries returning to `d'` reaches a stop,
each step reading and writing only those 8 bytes, which `Rd` and `Wr` hold. -/
theorem stop_callAcc {Rd Wr : BitVec 64 → Prop} {code : List Directive} {jt : List (Nat × Nat)}
    (hp : Placed code k) {d d' : Nat} {lv : List Leaf}
    (hw : run code jt [] d stopS = some lv)
    (hl : ∀ lf ∈ lv, ∃ l ∈ stopEntries, lf.stop = .call l d') {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8)
    (hRd : ∀ i < 8, Rd (rspOf st.data - 8#64 + BitVec.ofNat 64 i))
    (hWr : ∀ i < 8, Wr (rspOf st.data - 8#64 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) AtStop st := by
  let env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ => 0)
    (Host.addrOf (k + d')).toBitVec
  have hlo : (rspOf st.data - 8#64).toNat = (rspOf st.data).toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  have hwf : env.WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' _ hne hr hr' => ?_⟩
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have := (rspOf st.data).isLt
        omega
    · match r, hr with
      | 0, hr =>
        simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        exact hmap i hi
    · match r, r', hr, hr' with
      | 0, 0, _, _ => exact absurd rfl hne
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      b = rspOf st.data - 8#64 ∧ n = 8 := by
    intro r b n hr
    match r, hr with
    | 0, hr =>
      simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      exact ⟨hr.1.symm, hr.2.symm⟩
  refine walk_casesAcc hp hw hwf (fun lf hlf => ?_)
    (fun r b n hr i hi => by obtain ⟨rfl, rfl⟩ := hreg r b n hr; exact hRd i hi)
    (fun r b n hr _ i hi => by obtain ⟨rfl, rfl⟩ := hreg r b n hr; exact hWr i hi) hpc ?_
    fun lf hlf st' hh => ?_
  · obtain ⟨l, -, hs⟩ := hl lf hlf
    rw [hs]
    rfl
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = (rspOf st.data - 8#64) + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  · obtain ⟨l, hle, hs⟩ := hl lf hlf
    have hok := hh.2.2
    rw [hs] at hok
    exact .done _ ⟨l, hle, hok.1⟩

/-- **A stop call from a walk's leaves**: `stop_callAcc` with the access check dropped. -/
theorem stop_call {code : List Directive} {jt : List (Nat × Nat)} (hp : Placed code k) {d d' : Nat}
    {lv : List Leaf}
    (hw : run code jt [] d stopS = some lv)
    (hl : ∀ lf ∈ lv, ∃ l ∈ stopEntries, lf.stop = .call l d') {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st :=
  (stop_callAcc (Rd := fun _ => True) (Wr := fun _ => True) hp hw hl hpc h8 hmap
    (fun _ _ => trivial) (fun _ _ => trivial)).step1


/-- **A leaf at a stop call's cut**, RSP 8 into region 0 (of more than 8 bytes): the stop call's own
lemma `hs` (`stop_call` from the site) puts the run at a stop. -/
theorem At2.stop_leaf {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz Out H A P g st)
    {b : BitVec 64} {n : Nat} (h0 : (A.envAt k g st.data).regions[0]? = some (b, n)) (hn : 8 < n)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    {d : Nat} (hs : ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st)
    (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) AtStop st' := by
  have hnw := hA.wf.noWrap 0 b n h0
  have hr : rspOf st'.data = b + 8#64 := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    rfl
  have hb8 : (b + 8#64).toNat = b.toNat + 8 := toNat_add_ofNat b 8 (by omega)
  refine hs st' hpc (by rw [hr, hb8]; omega) fun i hi => ?_
  rw [hr, BitVec.add_sub_cancel]
  exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 b n h0 i (by omega))

end

end

end NativeRustcX64.Sym.Cfg
