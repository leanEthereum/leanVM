module

public import X86.Cfg.TsoKrakenOps
public import X86.Cfg.TsoKrakenAvx
public import X86.Cfg.TsoOwn
import all Kraken.Mem

/-!
# Kraken's step on a related memory: the frame property and the domain of memory

`step1_sim`: for any memory relation `Rm` that loads and stores respect (`MemSim`), Kraken's step from a state, run
instead on a memory related to the state's, succeeds whenever the step from the state does, and each outcome is one of
the state's outcomes with a related memory. It holds for every instruction (`sim_operation`, `sim_avxOperation`), so
for every program. Two instances:

* `Combines d F D` (the memory extended by a disjoint `F`): **the frame property** `KrakenFrame` (`krakenFrame`).
* the same memory with its domain fixed: **Kraken's step maps no new byte and unmaps none** (`krakenSameDom`), so
  `TsoReduction.KrakenKeeps` (`krakenKeeps`).
-/

namespace X86.Conc

open Std

@[expose] public section

section
variable {Rm : DataMem → DataMem → Prop} (hR : MemSim Rm)
include hR

theorem sim_instr [Labels] (i : Instr) (p : Std.Rco Int64) {s : MachineData} {D : DataMem} (hD : Rm s.dmem D)
    {next next' : MachineData → Effects} {jmp jmp' : Int64 → MachineData → Effects}
    (hn : ∀ t D', Rm t.dmem D' → Sim Rm (next t) (next' { t with dmem := D' }))
    (hj : ∀ pc t D', Rm t.dmem D' → Sim Rm (jmp pc t) (jmp' pc { t with dmem := D' })) :
    Sim Rm (i.interp s p next jmp) (i.interp { s with dmem := D } p next' jmp') := by
  refine sim_exec ?_
  cases i with
  | regular asz w op =>
    letI : AddressSize := ⟨asz⟩
    exact sim_operation hR op p hD hn hj
  | avx asz w op =>
    letI : AddressSize := ⟨asz⟩
    exact sim_avxOperation hR op p hD hn

theorem sim_directive [Labels] (d : Directive) (p : Std.Rco Int64) {s : MachineData} {D : DataMem}
    (hD : Rm s.dmem D) {next next' : MachineData → Effects} {jmp jmp' : Int64 → MachineData → Effects}
    (hn : ∀ t D', Rm t.dmem D' → Sim Rm (next t) (next' { t with dmem := D' }))
    (hj : ∀ pc t D', Rm t.dmem D' → Sim Rm (jmp pc t) (jmp' pc { t with dmem := D' })) :
    Sim Rm (d.interp s p next jmp) (d.interp { s with dmem := D } p next' jmp') := by
  cases d with
  | instr i => exact sim_instr hR i p hD hn hj
  | label _ => exact hn s D hD
  | byteArray bs => exact sim_ite (fun _ ↦ hn s D hD) fun _ ↦ sim_unimplemented _ _
  | word n c =>
    cases n with
    | zero => exact hn s D hD
    | succ n => exact sim_unimplemented _ _

theorem sim_directives [Labels] (ds : List (Kraken.Sized Directive)) :
    ∀ (s : MachineData) (D : DataMem) (pc : Int64), Rm s.dmem D → ∀ {ret ret' : Int64 → MachineData → Effects},
      (∀ pc t D', Rm t.dmem D' → Sim Rm (ret pc t) (ret' pc { t with dmem := D' })) →
      Sim Rm (Directives.interp ds s pc ret) (Directives.interp ds { s with dmem := D } pc ret') := by
  induction ds with
  | nil => exact fun s D pc hD _ _ hr ↦ hr pc s D hD
  | cons d ds ih =>
    exact fun s D pc hD _ _ hr ↦ sim_directive hR d.directive _ hD (fun t D' h ↦ ih t D' _ h hr) hr

/-- **Kraken's step on a related memory simulates the step.** -/
theorem step1_sim [Layout] [Labels] (e : Executable) {s : MachineState} {D : DataMem} (hD : Rm s.data.dmem D)
    {P : MachineState → Prop} (h : step1 e s P) : step1 e ⟨{ s.data with dmem := D }, s.pc⟩ (SimPost Rm P) :=
  (sim_directives hR _ s.data D s.pc hD (fun pc t _ h ↦ sim_done hR ⟨t, pc⟩ h)).1 P h

/-- **Back**: when Kraken's step from a state does not fault, each outcome with a related memory is an outcome of the
step on the related memory. -/
theorem step1_simBack [Layout] [Labels] (e : Executable) {s : MachineState} {D : DataMem} (hD : Rm s.data.dmem D)
    {P : MachineState → Prop} (hT : step1 e s fun _ ↦ True) (h : step1 e ⟨{ s.data with dmem := D }, s.pc⟩ P) :
    step1 e s (BackPost Rm P) :=
  (sim_directives hR _ s.data D s.pc hD (fun pc t _ h ↦ sim_done hR ⟨t, pc⟩ h)).2 P hT h

end

/-! ## The frame property -/

/-- Loads and stores respect a disjoint extension. -/
theorem memSim_combines (F : DataMem) : MemSim fun d D ↦ Combines d F D where
  load := by
    intro d D a n i h hl
    rw [loadInt_congr' fun k hk ↦ ?_]
    · exact hl
    · have hs := isSome_of_loadInt hl k hk
      rw [h.2]
      cases hd : d.get? (a + BitVec.ofNat 64 k) with
      | none => rw [hd] at hs; cases hs
      | some b => rfl
  store := by
    intro d D a n i v h hl
    refine ⟨fun p hp ↦ ?_, fun p ↦ ?_⟩
    · rw [ExtHashMap.get?_eq_getElem?, storeInt_getElem?] at hp
      by_cases hm : p ∈ (Int.toBytes n v).At a
      · exact h.1 p (isSome_of_mem_store hl hm)
      · rw [ExtHashMap.getElem?_eq_none hm, Option.none_or, ← ExtHashMap.get?_eq_getElem?] at hp
        exact h.1 p hp
    · have h2 := h.2 p
      simp only [ExtHashMap.get?_eq_getElem?] at h2 ⊢
      rw [storeInt_getElem?, storeInt_getElem?, h2, Option.or_assoc]
  func := by
    intro d D D' h h'
    apply ExtHashMap.ext_getElem?
    intro p
    rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?, h.2, h'.2]

/-- **Kraken's frame property**, for every instruction. -/
theorem krakenFrame [Host] : KrakenFrame := by
  intro s F D P hc h
  refine step1_imp (step1_sim (memSim_combines F) Host.exe hc h) ?_
  rintro s' ⟨s0, D', hP, hC, rfl⟩
  exact ⟨s0, hP, rfl, rfl, hC⟩

/-! ## The domain of memory -/

/-- `D` is `d`, whose domain is `K`'s. -/
def SameDom (K d D : DataMem) : Prop := D = d ∧ ∀ p, p ∈ d ↔ p ∈ K

/-- Loads and stores keep the domain of memory. -/
theorem memSim_sameDom (K : DataMem) : MemSim (SameDom K) where
  load := by
    rintro d D a n i ⟨rfl, -⟩ hl
    exact hl
  store := by
    rintro d D a n i v ⟨rfl, hk⟩ hl
    refine ⟨rfl, fun p ↦ ?_⟩
    rw [← hk p]
    unfold Mem.storeInt Mem.storeBytes
    rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
    refine ⟨fun h ↦ h.elim id fun h ↦ ?_, Or.inl⟩
    have := isSome_of_mem_store hl h
    rwa [ExtHashMap.get?_eq_getElem?, ← ExtHashMap.mem_iff_isSome_getElem?] at this
  func := by
    rintro d D D' ⟨rfl, -⟩ ⟨rfl, -⟩
    rfl

/-- **Kraken's step maps no new byte and unmaps none**: every outcome's data memory has the state's domain. -/
def KrakenSameDom [Host] : Prop :=
  ∀ s P, step1 Host.exe s P → step1 Host.exe s fun s' ↦ (∀ p, p ∈ s'.data.dmem ↔ p ∈ s.data.dmem) ∧ P s'

/-- **Kraken's step keeps the domain of memory**, for every instruction. -/
theorem krakenSameDom [Host] : KrakenSameDom := by
  intro s P h
  refine step1_imp (step1_sim (memSim_sameDom s.data.dmem) Host.exe (D := s.data.dmem) ⟨rfl, fun _ ↦ Iff.rfl⟩ h) ?_
  rintro s' ⟨s0, D', hP, ⟨rfl, hk⟩, rfl⟩
  exact ⟨hk, hP⟩

/-- **`TsoReduction`'s hypothesis that Kraken's step keeps every byte**, proved. -/
theorem krakenKeeps [Host] : TsoReduction.KrakenKeeps := by
  intro s P h
  refine step1_imp (krakenSameDom s P h) fun s' ⟨hk, hP⟩ ↦ ⟨fun p hp ↦ ?_, hP⟩
  rw [ExtHashMap.get?_eq_getElem?, ← ExtHashMap.mem_iff_isSome_getElem?] at hp ⊢
  exact (hk p).mpr hp

end

end X86.Conc
