module

public import ProverAsm.Contract.Commit.Merkle
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Acc
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0
public import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.Whir.Closure0Closure0

/-!
# `commit_keeping`'s sink closure: `movq (%rdi), %rdi; jmp absorb`

The sink `commit_keeping` hands `transform` is the closure `|first, rows| builder.absorb(first, rows)`: its
environment at RDI holds the builder's address, and its code (`ProverX64V3Clmul.Whir.Closure0Closure0`) loads
it into RDI and tail-jumps to `MerkleBuilder::absorb`. The walk from the entry (`w`) has one leaf, at
`absorb`'s entry with RDI the loaded word and everything else as at the closure's entry (`Tail`,
`closure_tail`), so the closure meets any contract that `absorb`'s gives from there (`closure_spec`), the stack
and return address being the closure's.
-/

namespace ProverAsm.Commit.X64.Keep.Sink

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.Closure0Closure0

set_option Elab.async false

@[expose] public section

/-- The entry: region 0 the return address, region 1 the closure's environment at RDI, both read-only. -/
def entry : Cut2 := Cut2.entry 0 [(5, 8)] [] [] 0 [0, 1]

sym_walk w := run code (jumpTable code) [] entry.i entry.S

/-- The walk's one leaf: RDI the word at RDI, the rest as at the entry. -/
private theorem w_S0 : w.S0 = { entry.S.setReg .rdi (some (.load 1 0 8)) with flags := entry.S.flags } := rfl

/-- `commit_keeping`'s sink closure, the `call` slot of its vtable (`commitVtables`). -/
abbrev closureLabel : Label := "_RNCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir14commit_keeping00B7_"

/-- The state at `absorb`'s entry after the closure from `m`: RDI the word at RDI, the rest as in `m`. -/
def Tail (m m1 : MachineData) : Prop :=
  m1.dmem = m.dmem ∧ m1.df = m.df ∧ reg m1 .rdi = word m.dmem (reg m .rdi) ∧ ∀ r, r ≠ .rdi → reg m1 r = reg m r

theorem retOf_tail {m m1 : MachineData} (h : Tail m m1) : retOf m1 = retOf m := by
  unfold retOf rspOf
  rw [h.1, show m1.regs.get64 .rsp = m.regs.get64 .rsp from h.2.2.2 .rsp (by decide)]

theorem rspOf_tail {m m1 : MachineData} (h : Tail m m1) : rspOf m1 = rspOf m := by
  unfold rspOf; exact h.2.2.2 .rsp (by decide)

section
variable [Host]

/-- **The closure's run to `absorb`**: from the closure's entry, placed at `k`, with its return address and
its environment's word mapped and not wrapping, the machine reaches `absorb`'s entry in the state `Tail`; under any step relation that takes every step
reading only `Rd`, which holds the return address and the environment's word (the walk writes nothing). -/
theorem closure_tailR {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {k : Nat} (hp : Placed code k) (hk : Kraken.Labels.label! closureLabel = Host.addrOf k)
    {m : MachineData} (hrm : Mapped m.dmem (rspOf m) 8) (hrnw : NoWrap (rspOf m) 8)
    (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8)
    (hRd : ∀ i < 8, Rd (rspOf m + BitVec.ofNat 64 i) ∧ Rd (reg m .rdi + BitVec.ofNat 64 i)) :
    Eventually tr (fun st ↦
      st.pc = Kraken.Labels.label! ProverAsm.Contract.Commit.Merkle.absorbLabel ∧ Tail m st.data)
      ⟨m, Kraken.Labels.label! closureLabel⟩ := by
  rw [hk]
  let g := entryG m 0 []
  have hg17 : g 17 = rspOf m := by
    show fixedG m 0 17 = _
    exact BitVec.sub_zero _
  have hg5 : g 5 = reg m .rdi := fixedG_reg m 0 .rdi
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (entry.envAt k g m).regions[r]? = some (b, n) →
      (b = rspOf m ∧ n = 8) ∨ (b = reg m .rdi ∧ n = 8) := by
    intro r b n hr
    match r, hr with
    | 0, hr => cases hr; exact .inl ⟨hg17, rfl⟩
    | 1, hr => cases hr; exact .inr ⟨hg5, rfl⟩
    | _ + 2, hr => cases hr
  have hwf : (entry.envAt k g m).WFRo := by
    refine ⟨fun r b n hr => ?_, fun r b n hr i hi => ?_, fun r r' b b' n n' hro _ hr _ => ?_⟩
    · rcases hreg r b n hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hrnw
      · exact hdnw
    · rcases hreg r b n hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hrm i hi
      · exact hdm i hi
    · have hro : r ∉ [0, 1] := hro
      match r, hr with
      | 0, _ => exact absurd (by simp) hro
      | 1, _ => exact absurd (by simp) hro
      | _ + 2, hr => cases hr
  have hA := At2.entry2 (k := k) (m0 := m) (fsz := 0) (rest := [(5, 8)]) (labs := []) (lw := []) (ret := 0)
    (ro := [0, 1]) (Out := fun _ => False) (H := fun _ _ => False) (P := fun _ _ => True) hwf
    (fun w hw => by cases hw) (fun _ _ _ _ _ _ h => h) trivial
  have hin : entry.In Rd Wr g := fun r b n hb i hi => by
    have hro : r ∈ entry.ro := by
      match r, hb with
      | 0, _ => decide
      | 1, _ => decide
      | _ + 2, hb => cases hb
    refine ⟨?_, fun h => (h hro).elim⟩
    rcases hreg r b n hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hRd i hi).1
    · exact (hRd i hi).2
  refine At2.walkR hlift (A := entry) hp hA hin w ⟨trivial, trivial⟩ ⟨fun st' hst => ?_, trivial⟩
  obtain ⟨hmt, -, hpc⟩ := hst
  rw [w_S0] at hmt
  have hpc : st'.pc = Kraken.Labels.label! ProverAsm.Contract.Commit.Merkle.absorbLabel := hpc
  have hmem : st'.data.dmem = m.dmem := by
    apply Std.ExtHashMap.ext_getElem?
    intro a
    simp only [← Std.ExtHashMap.get?_eq_getElem?]
    by_cases ho : (entry.envAt k g m).Outside a
    · exact hmt.outside a ho
    · obtain ⟨r, b, n, hb, h1, h2⟩ : ∃ r b n, (entry.envAt k g m).regions[r]? = some (b, n) ∧
          b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n :=
        Classical.byContradiction fun hn => ho fun r b n hb hin => hn ⟨r, b, n, hb, hin⟩
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      exact hmt.mem r b n hb i hi
  have hrdi : reg st'.data .rdi = word m.dmem (reg m .rdi) := by
    rw [show reg st'.data .rdi = _ from hmt.regs .rdi (.load 1 0 8) rfl]
    show (entry.envAt k g m).load 1 0 8 = _
    unfold Env.load word
    rw [loadInt_of_get? m.dmem (reg m .rdi) 8 (fun i => (m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i)).getD 0)
      (fun i hi => by obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hdm i hi); rw [hy]; rfl),
      Option.getD_some]
    simp only [Nat.zero_add]
    rw [show (entry.envAt k g m).base 1 = g 5 from rfl, hg5]
    rfl
  have hregs : ∀ r, r ≠ .rdi → reg st'.data r = reg m r := by
    intro r hr
    by_cases hs : r = .rsp
    · subst hs
      rw [show reg st'.data .rsp = _ from hmt.regs .rsp (.ptr 0 0) rfl]
      show g 17 + BitVec.ofInt 64 0 = _
      rw [hg17]
      exact BitVec.add_zero _
    · have h : ({ entry.S.setReg .rdi (some (.load 1 0 8)) with flags := entry.S.flags } : SState).reg r =
          some (.var r.idx) := by
        cases r <;> first | exact absurd rfl hr | exact absurd rfl hs | rfl
      rw [show reg st'.data r = _ from hmt.regs r _ h]
      show entryG m 0 [] r.idx = _
      rw [entryG_low (by cases r <;> decide)]
      exact fixedG_reg m 0 r
  exact .done _ ⟨hpc, hmem, hmt.df, hrdi, hregs⟩

/-- **The closure's run to `absorb`** (`closure_tailR`). -/
theorem closure_tail {k : Nat} (hp : Placed code k) (hk : Kraken.Labels.label! closureLabel = Host.addrOf k)
    {m : MachineData} (hrm : Mapped m.dmem (rspOf m) 8) (hrnw : NoWrap (rspOf m) 8)
    (hdm : Mapped m.dmem (reg m .rdi) 8) (hdnw : NoWrap (reg m .rdi) 8) :
    Eventually (step1 Host.exe) (fun st ↦
      st.pc = Kraken.Labels.label! ProverAsm.Contract.Commit.Merkle.absorbLabel ∧ Tail m st.data)
      ⟨m, Kraken.Labels.label! closureLabel⟩ :=
  closure_tailR (Rd := fun _ => True) (Wr := fun _ => True) (fun _ _ h => Kraken.Effects.AllAcc.all h) hp hk hrm hrnw
    hdm hdnw fun _ _ => ⟨trivial, trivial⟩

/-- **The sink closure's contract from `absorb`'s**: the closure (`movq (%rdi), %rdi; jmp absorb`), placed
at `k`, meets `P`, `Q` when `absorb` meets `Pa`, `Qa` and each state of `P` has its return address and
its environment's word mapped and not wrapping, and the state at `absorb`'s entry (`Tail`) meets `Pa`,
with `Qa` from there giving `Q`. -/
theorem closure_spec {k : Nat} (hp : Placed code k) (hk : Kraken.Labels.label! closureLabel = Host.addrOf k)
    {Pa P : MachineData → Prop} {Qa Q : MachineData → MachineData → Prop}
    (habs : ProverAsm.Runtime.SpecOrStop (Kraken.Labels.label! ProverAsm.Contract.Commit.Merkle.absorbLabel) Pa Qa)
    (hP : ∀ m, P m → Mapped m.dmem (rspOf m) 8 ∧ NoWrap (rspOf m) 8 ∧ Mapped m.dmem (reg m .rdi) 8 ∧
      NoWrap (reg m .rdi) 8 ∧ ∀ m1, Tail m m1 → Pa m1 ∧ ∀ m', Qa m1 m' → Q m m') :
    ProverAsm.Runtime.SpecOrStop (Kraken.Labels.label! closureLabel) P Q := by
  intro m hm
  obtain ⟨hrm, hrnw, hdm, hdnw, hcont⟩ := hP m hm
  refine (closure_tail hp hk hrm hrnw hdm hdnw).bind fun ⟨d, pc⟩ ⟨hpc, ht⟩ => ?_
  obtain ⟨hPa, hQ⟩ := hcont _ ht
  simp only at hpc
  subst hpc
  refine (habs d hPa).mono fun s hs => hs.imp (fun ⟨h1, h2, h3⟩ => ⟨h1.trans (retOf_tail ht), ?_, hQ _ h3⟩) id
  rw [h2, rspOf_tail ht]

end

end

#guard_axioms closure_spec

end ProverAsm.Commit.X64.Keep.Sink

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 ProverAsm.Statement.Commit.X64

@[expose] public section

/-! ## The tables of `absorb` -/

section
variable [Kraken.Labels] {sb : List UInt8}

/-- The tables the sink's invariant holds for `absorb`: `absorbTables` at their labels, then the bytes `sb`
of the `call_mut` slot `OnceLock::initialize` calls through. -/
def absorbTabs (sb : List UInt8) : List (BitVec 64 × List UInt8) :=
  absorbTables.map (fun t ↦ ((Kraken.label! t.1).toBitVec, t.2)) ++ [(claimOnceSlot.1, sb)]

theorem absorbTabs_regions (hsb : sb.length = 8) :
    (absorbTabs sb).map (fun t ↦ (t.1, t.2.length)) =
      ProverAsm.Statement.tableRegions absorbTables ++ [claimOnceSlot] := by
  simp [absorbTabs, ProverAsm.Statement.tableRegions, hsb, claimOnceSlot]

theorem absorbTabs_pos (hsb : sb.length = 8) : ∀ t ∈ absorbTabs sb, 0 < t.2.length := by
  have h : ∀ t ∈ absorbTables, 0 < t.2.length := by decide +kernel
  simp only [absorbTabs, List.mem_append, List.mem_map, List.mem_singleton]
  rintro t (⟨t', ht', rfl⟩ | rfl)
  · exact h t' ht'
  · rw [hsb]; decide

/-- The eight bytes of the `call_mut` slot (`claimOnceSlot`) in `d`. -/
def slotBytes (d : DataMem) : List UInt8 :=
  (List.range 8).map fun i ↦ (d.get? (claimOnceSlot.1 + BitVec.ofNat 64 i)).getD 0

theorem slotBytes_length (d : DataMem) : (slotBytes d).length = 8 := by simp [slotBytes]

/-- The slot holds its bytes where it is data memory. -/
theorem bytesAt_slotBytes {d : DataMem} (h : Mapped d claimOnceSlot.1 8) :
    BytesAt d claimOnceSlot.1 (slotBytes d) := by
  intro i hi
  have hi8 : i < 8 := by rwa [slotBytes_length] at hi
  have hs := h i hi8
  simp only [slotBytes, List.getElem_map, List.getElem_range]
  revert hs
  cases d.get? (claimOnceSlot.1 + BitVec.ofNat 64 i) <;> simp

end

end

end ProverAsm.Commit.X64.Keep
