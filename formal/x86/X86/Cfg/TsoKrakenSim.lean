module

public import X86.Basic
import all Kraken.Mem

/-!
# How Kraken's step depends on memory: a simulation over its effects

Kraken's instruction semantics reads and writes data memory only through `MachineData.load`, `store`, `loadAvx` and
`storeAvx`; everything else it computes from the registers, flags, DF and the instruction. So a step run on another
memory `D`, related to the first memory `d` by a relation `Rm` that loads and stores respect (`MemSim`: a load that
succeeds on `d` reads the same on `D`, and stores keep the relation), succeeds whenever the first does, and each of
its outcomes is an outcome of the first with a related memory (`Sim`, `SimPost`); conversely, when the first does
not fault, each of its outcomes with a related memory is one of the second's (`BackPost`, `Rm` being functional).

This module holds the relation and its rules for each construct the semantics uses (`sim_load`, `sim_store`,
`sim_set`, the operand interpreters, `undefined`, `if`, the string loop). `TsoKrakenOps` and `TsoKrakenAvx` apply them
to every operation, `TsoKraken` to the step, and instantiate `Rm` for the frame property and for the domain of memory.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- **A relation between two runs' memories that loads and stores respect.** -/
structure MemSim (Rm : DataMem → DataMem → Prop) : Prop where
  load : ∀ {d D : DataMem} {a : BitVec 64} {n : Nat} {i : Int}, Rm d D → Mem.loadInt d a n = some i →
    Mem.loadInt D a n = some i
  store : ∀ {d D : DataMem} {a : BitVec 64} {n : Nat} {i : Int} (v : Int), Rm d D → Mem.loadInt d a n = some i →
    Rm (Mem.storeInt d a n v) (Mem.storeInt D a n v)
  /-- The other run's memory is determined by the first's. -/
  func : ∀ {d D D' : DataMem}, Rm d D → Rm d D' → D = D'

/-- `s'` is a `P`-outcome `s0` with its memory replaced by one related to `s0`'s. -/
def SimPost (Rm : DataMem → DataMem → Prop) (P : MachineState → Prop) (s' : MachineState) : Prop :=
  ∃ s0 D, P s0 ∧ Rm s0.data.dmem D ∧ s' = ⟨{ s0.data with dmem := D }, s0.pc⟩

/-- `s0` with its memory replaced by any related one is in `P`. -/
def BackPost (Rm : DataMem → DataMem → Prop) (P : MachineState → Prop) (s0 : MachineState) : Prop :=
  ∀ D, Rm s0.data.dmem D → P ⟨{ s0.data with dmem := D }, s0.pc⟩

/-- **`e'` simulates `e` and back**: whatever every outcome of `e` satisfies, `e'` succeeds and each of its outcomes
is one of `e`'s with a related memory; and when `e` does not fault, each of its outcomes with a related memory is an
outcome of `e'`. -/
def Sim (Rm : DataMem → DataMem → Prop) (e e' : Effects) : Prop :=
  (∀ P, e.All P → e'.All (SimPost Rm P)) ∧ ∀ P, e.All (fun _ ↦ True) → e'.All P → e.All (BackPost Rm P)

/-! ## Loads and stores -/

/-- The bytes a load that succeeds reads are data memory. -/
theorem isSome_of_loadInt {d : DataMem} {a : BitVec 64} {n : Nat} {i : Int} (h : Mem.loadInt d a n = some i) :
    ∀ k < n, (d.get? (a + BitVec.ofNat 64 k)).isSome := by
  unfold Mem.loadInt Mem.loadBytes at h
  have key : ∀ (l : List (Option UInt8)) (bs : List UInt8), l.mapM id = some bs → ∀ x ∈ l, x.isSome := by
    intro l
    induction l with
    | nil => intro _ _ x hx; cases hx
    | cons y ys ih =>
      intro bs hb x hx
      cases y with
      | none => simp at hb
      | some b =>
        simp only [List.mapM_cons, id, Option.bind_eq_bind, Option.bind_some] at hb
        cases hys : ys.mapM id with
        | none => simp [hys] at hb
        | some cs =>
          rcases List.mem_cons.mp hx with rfl | hx'
          · rfl
          · exact ih cs hys x hx'
  cases hb : ((List.range n).map fun k ↦ d.get? (a + BitVec.ofNat 64 k)).mapM id with
  | none =>
    rw [hb] at h
    simp at h
  | some bs =>
    intro k hk
    exact key _ bs hb _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

/-- A load reads only its bytes. -/
theorem loadInt_congr' {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ k < n, d'.get? (a + BitVec.ofNat 64 k) = d.get? (a + BitVec.ofNat 64 k)) :
    Mem.loadInt d' a n = Mem.loadInt d a n := by
  unfold Mem.loadInt Mem.loadBytes
  rw [List.map_congr_left fun k hk ↦ h k (List.mem_range.mp hk)]

theorem storeInt_getElem? (d : DataMem) (a : BitVec 64) (n : Nat) (v : Int) (p : BitVec 64) :
    (Mem.storeInt d a n v)[p]? = ((Int.toBytes n v).At a)[p]?.or d[p]? := by
  unfold Mem.storeInt Mem.storeBytes
  rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]

/-- A byte a store writes is one of its `n` bytes. -/
theorem mem_toBytes_at {a p : BitVec 64} {n : Nat} {v : Int} (h : p ∈ (Int.toBytes n v).At a) :
    ∃ k < n, p = a + BitVec.ofNat 64 k := by
  obtain ⟨k, hk, rfl⟩ := (mem_At_iff _ _ _).mp h
  exact ⟨k, Int.toBytes_length n v ▸ hk, rfl⟩

/-- A store to bytes a load found mapped writes only mapped bytes. -/
theorem isSome_of_mem_store {d : DataMem} {a p : BitVec 64} {n : Nat} {v i : Int} (hl : Mem.loadInt d a n = some i)
    (h : p ∈ (Int.toBytes n v).At a) : (d.get? p).isSome := by
  obtain ⟨k, hk, rfl⟩ := mem_toBytes_at h
  exact isSome_of_loadInt hl k hk

/-! ## The effects -/

section
variable {Rm : DataMem → DataMem → Prop}

theorem sim_of_fail {e e' : Effects} (h : ∀ P, ¬ e.All P) : Sim Rm e e' :=
  ⟨fun P hP ↦ (h P hP).elim, fun _ hT _ ↦ (h _ hT).elim⟩

theorem sim_unimplemented (m : String) (e' : Effects) : Sim Rm (.unimplemented m) e' := sim_of_fail fun _ h ↦ h
theorem sim_gp_unaligned (a : BitVec 64) (n : Nat) (e' : Effects) : Sim Rm (.gp_unaligned a n) e' :=
  sim_of_fail fun _ h ↦ h
theorem sim_divide_error (e' : Effects) : Sim Rm .divide_error e' := sim_of_fail fun _ h ↦ h
theorem sim_invalid_opcode (e' : Effects) : Sim Rm .invalid_opcode e' := sim_of_fail fun _ h ↦ h

theorem sim_undefined {α : Type} {inst : NondetSupportingType α} {k k' : α → Effects}
    (h : ∀ x, Sim Rm (k x) (k' x)) : Sim Rm (@undefined α inst k) (@undefined α inst k') :=
  ⟨fun P hP x ↦ (h x).1 P (hP x), fun P hT hP x ↦ (h x).2 P (hT x) (hP x)⟩

theorem sim_exec {sp : Std.Rco Int64} {k k' : Unit → Effects} (h : Sim Rm (k ()) (k' ())) :
    Sim Rm (require_exec_access sp k) (require_exec_access sp k') := h

theorem sim_read {a : BitVec 64} {b : UInt64} {k k' : Unit → Effects} (h : Sim Rm (k ()) (k' ())) :
    Sim Rm (require_access require_read_access a b k) (require_access require_read_access a b k') := by
  refine ⟨fun P hP ↦ ?_, fun P hT hP ↦ ?_⟩
  · rw [Effects.All_require_read_access] at hP ⊢
    exact h.1 P hP
  · rw [Effects.All_require_read_access] at hT hP ⊢
    exact h.2 P hT hP

theorem sim_write {a : BitVec 64} {b : UInt64} {k k' : Unit → Effects} (h : Sim Rm (k ()) (k' ())) :
    Sim Rm (require_access require_write_access a b k) (require_access require_write_access a b k') := by
  refine ⟨fun P hP ↦ ?_, fun P hT hP ↦ ?_⟩
  · rw [Effects.All_require_write_access] at hP ⊢
    exact h.1 P hP
  · rw [Effects.All_require_write_access] at hT hP ⊢
    exact h.2 P hT hP

theorem sim_ite {c : Prop} [Decidable c] {a b a' b' : Effects} (h1 : c → Sim Rm a a') (h2 : ¬ c → Sim Rm b b') :
    Sim Rm (if c then a else b) (if c then a' else b') := by
  by_cases hc : c
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact h1 hc
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact h2 hc

theorem sim_dite {c : Prop} [Decidable c] {a a' : c → Effects} {b b' : ¬ c → Effects}
    (h1 : ∀ h, Sim Rm (a h) (a' h)) (h2 : ∀ h, Sim Rm (b h) (b' h)) :
    Sim Rm (if h : c then a h else b h) (if h : c then a' h else b' h) := by
  by_cases hc : c
  · rw [dite_eq_left hc, dite_eq_left hc]
    exact h1 hc
  · rw [dite_eq_right hc, dite_eq_right hc]
    exact h2 hc

variable (hR : MemSim Rm)
include hR

theorem sim_done (a : MachineState) {D : DataMem} (h : Rm a.data.dmem D) :
    Sim Rm (.done a) (.done ⟨{ a.data with dmem := D }, a.pc⟩) :=
  ⟨fun _ hP ↦ ⟨a, D, hP, h, rfl⟩, fun _ _ hP _ hD' ↦ hR.func h hD' ▸ hP⟩

theorem sim_load {s : MachineData} {D : DataMem} (hD : Rm s.dmem D) {a : BitVec 64} {w : Width}
    {k k' : w.type → MachineData → Effects}
    (hk : ∀ v t D', Rm t.dmem D' → Sim Rm (k v t) (k' v { t with dmem := D' })) :
    Sim Rm (s.load a w k) ({ s with dmem := D }.load a w k') := by
  unfold MachineData.load
  refine sim_read ?_
  show Sim Rm (match Mem.loadInt s.dmem a w.bytes with
      | some i => k (.ofInt _ i) s
      | none => nonmem_load s.dmem a w fun v dmem ↦ k v { s with dmem })
    (match Mem.loadInt D a w.bytes with
      | some i => k' (.ofInt _ i) { s with dmem := D }
      | none => nonmem_load D a w fun v dmem ↦ k' v { s with dmem })
  cases h : Mem.loadInt s.dmem a w.bytes with
  | none => exact sim_of_fail fun _ hP ↦ hP
  | some i =>
    rw [hR.load hD h]
    exact hk _ s D hD

theorem sim_store {s : MachineData} {D : DataMem} (hD : Rm s.dmem D) {a : BitVec 64} {w : Width} {v : w.type}
    {k k' : MachineData → Effects} (hk : ∀ t D', Rm t.dmem D' → Sim Rm (k t) (k' { t with dmem := D' })) :
    Sim Rm (s.store a v k) ({ s with dmem := D }.store a v k') := by
  unfold MachineData.store
  refine sim_write ?_
  show Sim Rm (match Mem.loadInt s.dmem a w.bytes with
      | some _ => k { s with dmem := Mem.storeInt s.dmem a w.bytes v.toInt }
      | none => nonmem_store s.dmem a v fun dmem' ↦ k { s with dmem := dmem' })
    (match Mem.loadInt D a w.bytes with
      | some _ => k' { s with dmem := Mem.storeInt D a w.bytes v.toInt }
      | none => nonmem_store D a v fun dmem' ↦ k' { s with dmem := dmem' })
  cases h : Mem.loadInt s.dmem a w.bytes with
  | none => exact sim_of_fail fun _ hP ↦ hP
  | some i =>
    rw [hR.load hD h]
    exact hk _ _ (hR.store _ hD h)

theorem sim_loadAvx {s : MachineData} {D : DataMem} (hD : Rm s.dmem D) {a : BitVec 64} {w : AvxWidth}
    {k k' : w.type → MachineData → Effects} {ca : Bool}
    (hk : ∀ v t D', Rm t.dmem D' → Sim Rm (k v t) (k' v { t with dmem := D' })) :
    Sim Rm (s.loadAvx a w k ca) ({ s with dmem := D }.loadAvx a w k' ca) := by
  unfold MachineData.loadAvx
  refine sim_ite (fun _ ↦ sim_gp_unaligned _ _ _) fun _ ↦ sim_read ?_
  show Sim Rm (match Mem.loadInt s.dmem a w.bytes with
      | some i => k (.ofInt _ i) s
      | none => unimplemented "AVX nonmem load not supported")
    (match Mem.loadInt D a w.bytes with
      | some i => k' (.ofInt _ i) { s with dmem := D }
      | none => unimplemented "AVX nonmem load not supported")
  cases h : Mem.loadInt s.dmem a w.bytes with
  | none => exact sim_of_fail fun _ hP ↦ hP
  | some i =>
    rw [hR.load hD h]
    exact hk _ s D hD

theorem sim_storeAvx {s : MachineData} {D : DataMem} (hD : Rm s.dmem D) {a : BitVec 64} {w : AvxWidth}
    {v : w.type} {k k' : MachineData → Effects} {ca : Bool}
    (hk : ∀ t D', Rm t.dmem D' → Sim Rm (k t) (k' { t with dmem := D' })) :
    Sim Rm (s.storeAvx a v k ca) ({ s with dmem := D }.storeAvx a v k' ca) := by
  unfold MachineData.storeAvx
  refine sim_ite (fun _ ↦ sim_gp_unaligned _ _ _) fun _ ↦ sim_write ?_
  show Sim Rm (match Mem.loadInt s.dmem a w.bytes with
      | some _ => k { s with dmem := Mem.storeInt s.dmem a w.bytes v.toInt }
      | none => unimplemented "AVX nonmem store not supported")
    (match Mem.loadInt D a w.bytes with
      | some _ => k' { s with dmem := Mem.storeInt D a w.bytes v.toInt }
      | none => unimplemented "AVX nonmem store not supported")
  cases h : Mem.loadInt s.dmem a w.bytes with
  | none => exact sim_of_fail fun _ hP ↦ hP
  | some i =>
    rw [hR.load hD h]
    exact hk _ _ (hR.store _ hD h)

/-! ## Operands -/

section
variable [Labels] [AddressSize] {s : MachineData} {D : DataMem} (hD : Rm s.dmem D) {p : Std.Rco Int64}
include hD

omit hR [Labels] [AddressSize] in
theorem sim_reg {w : Width} {r : Reg w} {k k' : w.type → MachineData → Effects}
    (hk : ∀ v t D', Rm t.dmem D' → Sim Rm (k v t) (k' v { t with dmem := D' })) :
    Sim Rm (r.interp s p k) (r.interp { s with dmem := D } p k') := hk _ s D hD

theorem sim_rm {w : Width} {o : RegOrMem w} {k k' : w.type → MachineData → Effects}
    (hk : ∀ v t D', Rm t.dmem D' → Sim Rm (k v t) (k' v { t with dmem := D' })) :
    Sim Rm (o.interp s p k) (o.interp { s with dmem := D } p k') := by
  cases o with
  | reg r => exact hk _ s D hD
  | mem a => exact sim_load hR hD hk

theorem sim_operand {w : Width} {o : Operand w} {k k' : w.type → MachineData → Effects}
    (hk : ∀ v t D', Rm t.dmem D' → Sim Rm (k v t) (k' v { t with dmem := D' })) :
    Sim Rm (o.interp s p k) (o.interp { s with dmem := D } p k') := by
  cases o with
  | regOrMem o => exact sim_rm hR hD hk
  | imm c => exact hk _ s D hD

theorem sim_set {w : Width} {d : Dst w} {v : w.type} {k k' : MachineData → Effects}
    (hk : ∀ t D', Rm t.dmem D' → Sim Rm (k t) (k' { t with dmem := D' })) :
    Sim Rm (s.set d v p k) ({ s with dmem := D }.set d v p k') := by
  cases d with
  | reg r => exact hk _ D hD
  | mem a => exact sim_store hR hD hk

theorem sim_setAvx {w : AvxWidth} {d : AvxDst w} {v : w.type} {k k' : MachineData → Effects} {ca : Bool}
    (hk : ∀ t D', Rm t.dmem D' → Sim Rm (k t) (k' { t with dmem := D' })) :
    Sim Rm (s.setAvx d v p k ca) ({ s with dmem := D }.setAvx d v p k' ca) := by
  cases d with
  | avx r => exact hk _ D hD
  | mem a => exact sim_storeAvx hR hD hk

theorem sim_setAvxLegacy {w : AvxWidth} {d : AvxDst w} {v : w.type} {k k' : MachineData → Effects} {ca : Bool}
    (hk : ∀ t D', Rm t.dmem D' → Sim Rm (k t) (k' { t with dmem := D' })) :
    Sim Rm (s.setAvxLegacy d v p k ca) ({ s with dmem := D }.setAvxLegacy d v p k' ca) := by
  cases d with
  | avx r => exact hk _ D hD
  | mem a => exact sim_storeAvx hR hD hk

theorem sim_avxRm {w : AvxWidth} {o : AvxRegOrMem w} {k k' : w.type → MachineData → Effects} {ca : Bool}
    (hk : ∀ v t D', Rm t.dmem D' → Sim Rm (k v t) (k' v { t with dmem := D' })) :
    Sim Rm (o.interp s p k ca) (o.interp { s with dmem := D } p k' ca) := by
  cases o with
  | avx r => exact hk _ s D hD
  | mem a => exact sim_loadAvx hR hD hk

theorem sim_avxOperand {w : AvxWidth} {o : AvxOperand w} {k k' : w.type → MachineData → Effects} {ca : Bool}
    (hk : ∀ v t D', Rm t.dmem D' → Sim Rm (k v t) (k' v { t with dmem := D' })) :
    Sim Rm (o.interp s p k ca) (o.interp { s with dmem := D } p k' ca) := by
  cases o with
  | regOrMem o => exact sim_avxRm hR hD hk

theorem sim_narrow {o : AvxRegOrMem .W128} {bits : Nat} {k k' : BitVec 128 → MachineData → Effects}
    (hk : ∀ v t D', Rm t.dmem D' → Sim Rm (k v t) (k' v { t with dmem := D' })) :
    Sim Rm (o.interpNarrow bits s p k) (o.interpNarrow bits { s with dmem := D } p k') := by
  cases o with
  | avx r => exact hk _ s D hD
  | mem a =>
    have hn : ∀ w : Width, Sim Rm (s.load ((a.interp s.regs p).zeroExtend 64) w fun v s ↦ k (v.setWidth 128) s)
        ({ s with dmem := D }.load ((a.interp s.regs p).zeroExtend 64) w fun v s ↦ k' (v.setWidth 128) s) :=
      fun w ↦ sim_load hR hD fun v t D' h ↦ hk _ t D' h
    dsimp only [AvxRegOrMem.interpNarrow]
    split
    · exact hn .W8
    · exact hn .W16
    · exact hn .W32
    · exact hn .W64
    · exact sim_loadAvx hR hD hk

theorem sim_relRm {o : RelRegOrMem} {k k' : BitVec 64 → MachineData → Effects}
    (hk : ∀ v t D', Rm t.dmem D' → Sim Rm (k v t) (k' v { t with dmem := D' })) :
    Sim Rm (o.interp s p k) (o.interp { s with dmem := D } p k') := by
  cases o with
  | rel c => exact hk _ s D hD
  | reg r => exact hk _ s D hD
  | mem a => exact sim_load hR hD hk

end

omit hR in
theorem sim_bitOffset [Labels] {w : Width} {o : BitOffset w} {s : MachineData} {D : DataMem} {p : Std.Rco Int64}
    {k k' : Nat → Effects} (hk : ∀ n, Sim Rm (k n) (k' n)) :
    Sim Rm (o.interp s p k) (o.interp { s with dmem := D } p k') := by
  cases o with
  | reg r => exact hk _
  | imm c => exact hk _

/-! ## The string loop -/

omit hR in
theorem foldl_stepString [AddressSize] (l : List Reg64) (s : MachineData) (D : DataMem) (n : Int) :
    l.foldl (fun s r ↦ s.stepString r n) { s with dmem := D } =
      { l.foldl (fun s r ↦ s.stepString r n) s with dmem := D } := by
  induction l generalizing s with
  | nil => rfl
  | cons r l ih => exact ih (s.stepString r n)

omit hR in
theorem dmem_foldl_stepString [AddressSize] (l : List Reg64) (s : MachineData) (n : Int) :
    (l.foldl (fun s r ↦ s.stepString r n) s).dmem = s.dmem := by
  induction l generalizing s with
  | nil => rfl
  | cons r l ih => exact ih (s.stepString r n)

omit hR in
theorem sim_repeatString [AddressSize] {step : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ t D k k', Rm t.dmem D → (∀ t D', Rm t.dmem D' → Sim Rm (k t) (k' { t with dmem := D' })) →
      Sim Rm (step t k) (step { t with dmem := D } k')) (count : Nat) :
    ∀ (s : MachineData) (D : DataMem) (k k' : MachineData → Effects), Rm s.dmem D →
      (∀ t D', Rm t.dmem D' → Sim Rm (k t) (k' { t with dmem := D' })) →
      Sim Rm (MachineData.repeatString step count s k) (MachineData.repeatString step count { s with dmem := D } k')
    := by
  induction count with
  | zero => exact fun s D k k' hD hk ↦ hk s D hD
  | succ n ih =>
    exact fun s D k k' hD hk ↦ hstep s D _ _ hD fun t D' h ↦ ih (t.stepString .rcx (-1)) D' k k' h hk

omit hR in
theorem sim_repString [AddressSize] {step : MachineData → (MachineData → Effects) → Effects} {rs : List Reg64}
    (hstep : ∀ t D k k', Rm t.dmem D → (∀ t D', Rm t.dmem D' → Sim Rm (k t) (k' { t with dmem := D' })) →
      Sim Rm (step t k) (step { t with dmem := D } k'))
    {s : MachineData} {D : DataMem} (hD : Rm s.dmem D) {k k' : MachineData → Effects}
    (hk : ∀ t D', Rm t.dmem D' → Sim Rm (k t) (k' { t with dmem := D' })) :
    Sim Rm (MachineData.repString step rs s k) (MachineData.repString step rs { s with dmem := D } k') := by
  unfold MachineData.repString
  refine sim_ite (fun _ ↦ sim_undefined fun clear ↦ ?_) fun _ ↦ sim_repeatString hstep _ s D k k' hD hk
  cases clear
  · exact hk s D hD
  · show Sim Rm (k ((Reg64.rcx :: rs).foldl (fun s r ↦ s.stepString r 0) s))
      (k' ((Reg64.rcx :: rs).foldl (fun s r ↦ s.stepString r 0) { s with dmem := D }))
    rw [foldl_stepString _ s D]
    exact hk _ D ((dmem_foldl_stepString (Reg64.rcx :: rs) s 0).symm ▸ hD)

end

end

end X86.Conc
