module

public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# A cut's facts across code that the cuts do not describe

`At2.move`: a machine at the cut `A` goes, by code that has its own proof (a dispatch), to a state at the cut `B`,
with `A`'s regions and words.
The bytes of the regions are as they were, but for the ranges `C`, which hold no word of the cut (`moveOk`, a check).
`B`'s registers are
given.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

/-- A value that reads neither memory nor a register. -/
def flat : Sym → Bool
  | .lit _ | .var _ | .ptr _ _ | .label _ => true
  | .bin _ _ a b => flat a && flat b
  | _ => false

/-- The cut's words, aliases and bounds are flat, its words are in the regions, off the ranges `C`, and no label or
alias occurs twice. -/
def moveOk (A : Cut2) (C : List (Nat × Nat × Nat)) : Bool :=
  A.words.all (fun w ↦ flat w.v && (match A.rs[w.r]? with | some q => decide (w.off + w.n ≤ q.2) | none => false) &&
    C.all fun c ↦ c.1 != w.r || decide (w.off + w.n ≤ c.2.1) || decide (c.2.2 ≤ w.off)) &&
  A.aliases.all (fun q ↦ flat q.1 && A.aliases.lookup q.1 == some q.2) &&
      A.labels.all (fun q ↦ A.labels.lookup q.1 == some q.2) &&
  A.bounds.all fun q ↦ flat q.1

theorem eval_flat [Kraken.Labels] {E E' : Env} (hv : E'.vars = E.vars) (hb : ∀ r, E'.base r = E.base r) :
    ∀ s, flat s = true → Sym.eval E' s = Sym.eval E s
  | .lit _, _ => by simp only [Sym.eval]
  | .var _, _ => by simp only [Sym.eval, hv]
  | .ptr _ _, _ => by simp only [Sym.eval, hb]
  | .label _, _ => by simp only [Sym.eval]
  | .bin _ _ a b, h => by
    simp only [flat, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_flat hv hb a h.1, eval_flat hv hb b h.2]

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 →
    Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat →
      BitVec 64} {st st' : MachineState} {rel : Option (BitVec 64 → Prop)}

/-- **`A`'s facts at `B`**, across code that changes in the regions only the ranges `C`. -/
theorem At2.move (hA : At2 k m0 fsz Out H A P g st rel) (hrs : B.rs = A.rs) (hro : B.ro = A.ro) (hbo : B.born = A.born)
    (hlb : B.labels = A.labels) (hal : B.aliases = A.aliases) (hbd : B.bounds = A.bounds) (hvr : B.vregs = [])
        (hwo : B.words = A.words)
    {C : List (Nat × Nat × Nat)} (hok : moveOk A C = true) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hregs : ∀ p ∈ B.regs, st'.data.regs.get64 p.1 = p.2.eval (B.envAt k g st'.data))
    (hsame : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
      (∀ c ∈ C, c.1 = r → ¬ (c.2.1 ≤ i ∧ i < c.2.2)) →
      st'.data.dmem.get? (b + BitVec.ofNat 64 i) = st.data.dmem.get? (b + BitVec.ofNat 64 i))
    (hsome : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
      (st'.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (hkept : KeptRel rel m0.dmem st'.data.dmem)
    (hframe : SameOutside m0.dmem st'.data.dmem fun a ↦ InLim (B.envAt k g st'.data) B.dirty a ∨ H g a ∨ Out a ∨
        Unm m0 a)
    (hP : P' g st'.data) : At2 k m0 fsz Out H B P' g st' rel := by
  have hreg : B.regions g = A.regions g := by unfold Cut.regions; rw [hrs]
  have hbase : ∀ r, (B.envAt k g st'.data).base r = (A.envAt k g st.data).base r := fun r ↦ by
    show (((B.regions g)[r]?).map (·.1)).getD 0 = (((A.regions g)[r]?).map (·.1)).getD 0
    rw [hreg]
  have hev := eval_flat (E := A.envAt k g st.data) (E' := B.envAt k g st'.data) rfl hbase
  simp only [moveOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hw, ha⟩, hl⟩, hb⟩ := hok
  refine ⟨hpc, hA.fixed, ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' h1 h2 h3 h4 ↦ ?_⟩,
    Cut2.match_of hregs (fun w hwm i hi ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
        (fun q hq ↦ by rw [hvr] at hq; cases hq) (fun q hq ↦ ?_),
    hkept, hframe, fun r b n h hr ↦ ?_, fun r hr b n h ↦ ?_, hP⟩
  · exact hA.wf.noWrap r b n (show (A.regions g)[r]? = _ from hreg ▸ h)
  · exact hsome r b n (hreg ▸ h)
  · refine hA.wf.disjointOf r r' b b' n n' ?_ h2
      (show (A.regions g)[r]? = _ from hreg ▸ h3) (show (A.regions g)[r']? = _ from hreg ▸ h4)
    show r ∉ A.ro
    rw [← hro]
    exact h1
  · rw [hwo] at hwm
    have hk := hA.m.known w hwm i hi
    have hc := List.all_eq_true.mp hw w hwm
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hf, hin⟩, hoff⟩ := hc
    split at hin
    · rename_i q hq
      have hin := of_decide_eq_true hin
      have hr : (A.regions g)[w.r]? = some (g q.1, q.2) := by rw [Cut.regions_get, hq]; rfl
      have hbr : (A.envAt k g st.data).base w.r = g q.1 := by
        show (((A.regions g)[w.r]?).map (·.1)).getD 0 = _
        rw [hr]; rfl
      show st'.data.dmem.get? ((B.envAt k g st'.data).base w.r + _) = some (byteOf (w.v.eval (B.envAt k g st'.data)) i)
      rw [hbase, hev _ hf, hbr, hsame _ _ _ hr _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hin) fun c hcm hcr ↦ ?_]
      · rw [← hbr]; exact hk
      · have := List.all_eq_true.mp hoff c hcm
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at this
        omega
    · cases hin
  · rw [hlb] at hq
    exact (hbase q.2).trans (hA.m.labels q.1 q.2 (beq_iff_eq.mp (List.all_eq_true.mp hl q hq)))
  · rw [hal] at hq
    have h1 := List.all_eq_true.mp ha q hq
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    refine (hev _ h1.1).trans ((hA.m.aliases q.1 q.2.1 q.2.2 h1.2).trans ?_)
    show (A.envAt k g st.data).base q.2.1 + _ = (B.envAt k g st'.data).base q.2.1 + _
    rw [hbase]
  · rw [hbd] at hq
    have := hA.m.bounds q.1 q.2 hq
    rw [← hev _ (List.all_eq_true.mp hb q hq)] at this
    exact this
  · rw [hbo] at hr
    exact hA.outer r b n (hreg ▸ h) hr
  · rw [hbo] at hr
    exact hA.born r hr b n (hreg ▸ h)

end

end NativeRustcX64.Sym.Cfg
