module

public import X86.Cfg.TsoKraken
public import X86.Cfg.TsoKrakenStr
public import X86.Cfg.TsoRed2
public import X86.Sym.Bytes
import all Kraken.Mem

/-!
# `TsoReduction2`'s Kraken obligations beyond `KrakenFrame` and `KrakenKeeps`

* `krakenFrameConv : KrakenFrameConv`, for every program: the backward half of `step1_sim` for `Combines`.
* `krakenStores : KrakenStores`, for a program whose string instructions have a 64-bit address size and whose `mov`s
  to memory have a register or immediate source (`ProgStoresOk`, a syntactic check of the program). Both conditions
  are needed: at a 32-bit address size a string instruction's pointer wraps at `2^32`, outside `stringRange`; a
  `mov` from memory to memory (which x86 cannot encode but Kraken's syntax can) reads memory.

The step at a program counter runs the instruction `instrAt` finds there (`step_instrAt`), from the layout's
`Host.directivesAtAddress_addrOf`.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- An instruction `KrakenStores` holds for: a string instruction at a 64-bit address size, a `mov` to memory from a
register or an immediate. -/
def instrStoresOk : Instr → Bool
  | .regular asz _ (.movs _) => decide (asz = .W64)
  | .regular asz _ (.stos _) => decide (asz = .W64)
  | .regular _ _ (.mov (.mem _) (.regOrMem (.mem _))) => false
  | _ => true

variable [Host]

/-- **The converse of the frame property**, for every program. -/
theorem krakenFrameConv : KrakenFrameConv := by
  intro s F D P hc hT h
  refine step1_imp (step1_simBack (memSim_combines F) Host.exe hc hT h) ?_
  intro s0 hb s' hpc hdata hC
  obtain ⟨⟨r, z, st, df, m⟩, pc'⟩ := s'
  obtain ⟨⟨r0, z0, st0, df0, m0⟩, pc0⟩ := s0
  simp only [MachineData.mk.injEq, and_true] at hpc hdata
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hdata
  subst hpc
  exact hb m hC

/-- Every instruction of the program satisfies `instrStoresOk`. -/
def ProgStoresOk : Prop := ∀ i, Kraken.Directive.instr i ∈ Host.prog → instrStoresOk i = true

omit [Host] in
theorem mem_takeWhile_imp' {α : Type} {p : α → Bool} {l : List α} {x : α} (h : x ∈ l.takeWhile p) :
    p x = true := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · assumption
      · exact ih h
    · cases h

/-- The directive `instrAt` finds is one of the program's, at an index whose address is the program counter. -/
theorem instrAt_spec {pc : Int64} {i : Instr} {n : Nat} (h : instrAt pc = some (i, n)) :
    ∃ k, Host.exe.program[k]? = some { directive := .instr i, size := n } ∧ Host.addrOf k = pc := by
  unfold instrAt at h
  obtain ⟨l₁, c, l₂, hl, hc, -⟩ := List.findSome?_eq_some_iff.mp h
  have hc' : c = { directive := .instr i, size := n } := by
    obtain ⟨d, sz⟩ := c
    cases d <;> simp at hc
    obtain ⟨rfl, rfl⟩ := hc
    rfl
  subst hc'
  have hmem : ({ directive := .instr i, size := n } : Kraken.Sized Directive) ∈
      Host.exe.directivesAtAddress pc := by
    rw [hl]
    exact List.mem_append_right _ List.mem_cons_self
  unfold Kraken.Executable.directivesAtAddress at hmem
  obtain ⟨x, hx, hxc⟩ := List.mem_map.mp hmem
  have hb := mem_takeWhile_imp' hx
  have hxa : x.addr = pc := of_decide_eq_true hb
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ((List.dropWhile_sublist _).subset ((List.takeWhile_sublist _).subset hx))
  rw [Kraken.Executable.getElem?_withAddresses_eq] at hk
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hk
  refine ⟨k, ?_, hxa⟩
  rw [hc]
  exact congrArg some hxc

/-- **The step at a program counter runs the instruction there.** -/
theorem step_instrAt {pc : Int64} {i : Instr} {n : Nat} (h : instrAt pc = some (i, n)) (m : MachineData)
    (P : MachineState → Prop) :
    step1 Host.exe ⟨m, pc⟩ P ↔ (i.interp m ⟨pc, pc + Int64.ofNat n⟩ (fun s ↦ .done ⟨s, pc + Int64.ofNat n⟩)
      (fun pc' s ↦ .done ⟨s, pc'⟩)).All P := by
  obtain ⟨k, hk, rfl⟩ := instrAt_spec h
  have hpos : 0 < ({ directive := .instr i, size := n } : Kraken.Sized Directive).size := by
    obtain ⟨d, -, hd⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? k ▸ hk)
    have := congrArg Kraken.Sized.size hd
    simp only at this
    show 0 < n
    rw [← this]
    have hdi := congrArg Kraken.Sized.directive hd
    simp only at hdi
    subst hdi
    exact Host.layout.instrSize_pos k
  obtain ⟨pre, hat, hpre⟩ := Host.directivesAtAddress_addrOf hk hpos
  have hmem : ∀ c ∈ pre, c ∈ Host.exe.program := fun c hc ↦
    Kraken.Executable.mem_of_mem_directivesAtAddress (hat ▸ List.mem_append_left _ hc)
  unfold step1 Executable.step
  change (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k) _).All P ↔ _
  rw [hat]
  clear hat
  induction pre with
  | nil => exact Iff.rfl
  | cons c pre ih =>
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (hmem c List.mem_cons_self)
    obtain ⟨d', _, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? j ▸ hj)
    have hz0 : Host.layout.size d' j = 0 := hpre _ List.mem_cons_self
    simp only [hz0, List.cons_append, Directives.interp, Int64.reduceOfNat, Int64.add_zero, inert_of_size_zero hz0]
    exact ih (fun c' hc' ↦ hpre c' (List.mem_cons_of_mem _ hc')) (fun c' hc' ↦ hmem c' (List.mem_cons_of_mem _ hc'))

/-- The instruction `instrAt` finds is in the program. -/
theorem instrAt_mem {pc : Int64} {i : Instr} {n : Nat} (h : instrAt pc = some (i, n)) :
    Kraken.Directive.instr i ∈ Host.prog := by
  obtain ⟨k, hk, -⟩ := instrAt_spec h
  obtain ⟨d, hd, he⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? k ▸ hk)
  have hdi := congrArg Kraken.Sized.directive he
  simp only at hdi
  subst hdi
  exact List.mem_of_getElem? hd

/-- A non-faulting step's syntactic destination is in its memory. -/
theorem dest_mem (hok : ProgStoresOk) {t : Thread} {V : DataMem} {P : MachineState → Prop}
    (h : step1 Host.exe (t.view V) P) {i : Instr} {n : Nat} (hi : instrAt t.pc = some (i, n)) :
    ∀ r ∈ instrStores i t.cpu.regs t.cpu.df ⟨t.pc, t.pc + Int64.ofNat n⟩, ∀ q, InRange r.1 r.2 q → q ∈ V := by
  have hT := (step_instrAt hi { t.cpu with dmem := V } _).mp (step1_imp h fun _ _ ↦ trivial)
  have hiok := hok i (instrAt_mem hi)
  intro r hr q hq
  cases hs : instrIsString i
  · exact wr_instrStores i hs _ { t.cpu with dmem := V } _ _ r hr hT q hq
  · rcases i with ⟨asz, w, op⟩ | ⟨asz, w, op⟩
    · cases op <;> try (simp [instrIsString] at hs; done)
      · rename_i rep
        simp [instrStoresOk] at hiok
        subst hiok
        simp only [instrStores, List.mem_singleton] at hr
        subst hr
        exact wr_movs rep _ { t.cpu with dmem := V } _ _ hT q hq
      · rename_i rep
        simp [instrStoresOk] at hiok
        subst hiok
        simp only [instrStores, List.mem_singleton] at hr
        subst hr
        exact wr_stos rep _ { t.cpu with dmem := V } _ _ hT q hq
    · simp [instrIsString] at hs

omit [Host] in
/-- A plain store to bytes the new memory maps, from a run that succeeded: the same outcome but for memory, which
is the store's bytes over the new memory. -/
theorem mov_core {m : MachineData} {V' : DataMem} {A : BitVec 64} {w : Width} {v : w.type} {pc' : Int64}
    {P : MachineState → Prop} (h : (m.store A v fun s ↦ .done ⟨s, pc'⟩).All P)
    (hV' : ∀ q, InRange A w.bytes q → q ∈ V') :
    ({ m with dmem := V' }.store A v fun s ↦ .done ⟨s, pc'⟩).All fun s' ↦ ∃ s0, P s0 ∧ s'.pc = s0.pc ∧
      { s'.data with dmem := s0.data.dmem } = s0.data ∧
      (∀ p, InRange A w.bytes p → s'.data.dmem[p]? = s0.data.dmem[p]?) ∧
      ∀ p, ¬ InRange A w.bytes p → s'.data.dmem[p]? = V'[p]? := by
  unfold MachineData.store at h ⊢
  rw [Effects.All_require_write_access] at h ⊢
  revert h
  cases hl : Mem.loadInt m.dmem A w.bytes with
  | none => exact fun h ↦ h.elim
  | some i =>
    intro h
    have hs : (Mem.loadInt V' A w.bytes).isSome := X86.Sym.loadInt_isSome_of_get? V' A w.bytes fun k hk ↦ by
      have hq : InRange A w.bytes (A + BitVec.ofNat 64 k) := by
        unfold InRange
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        have : w.bytes ≤ 8 := by cases w <;> decide
        omega
      rw [ExtHashMap.get?_eq_getElem?, ← ExtHashMap.mem_iff_isSome_getElem?]
      exact hV' _ hq
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hs
    show (match Mem.loadInt V' A w.bytes with
      | some _ => Effects.done ⟨{ m with dmem := Mem.storeInt V' A w.bytes v.toInt }, pc'⟩
      | none => nonmem_store V' A v fun dmem' ↦ Effects.done ⟨{ m with dmem := dmem' }, pc'⟩).All _
    rw [hj]
    have hat : ∀ p, InRange A w.bytes p ↔ p ∈ (Int.toBytes w.bytes v.toInt).At A := by
      intro p
      rw [mem_At_iff, Int.toBytes_length]
      refine ⟨fun hp ↦ ⟨(p - A).toNat, hp, ?_⟩, fun ⟨k, hk, he⟩ ↦ ?_⟩
      · rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      · unfold InRange
        rw [he, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        have : w.bytes ≤ 8 := by cases w <;> decide
        omega
    refine ⟨_, h, rfl, rfl, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · show (Mem.storeInt V' A w.bytes v.toInt)[p]? = (Mem.storeInt m.dmem A w.bytes v.toInt)[p]?
      rw [storeInt_getElem?, storeInt_getElem?]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (ExtHashMap.mem_iff_isSome_getElem?.mp ((hat p).mp hp))
      rw [hb]
      rfl
    · show (Mem.storeInt V' A w.bytes v.toInt)[p]? = V'[p]?
      rw [storeInt_getElem?, ExtHashMap.getElem?_eq_none (fun h ↦ hp ((hat p).mpr h)), Option.none_or]

/-- **A plain `mov` store from a register or an immediate**, on any memory mapping its destination. -/
theorem mov_step {t : Thread} {asz w : Width} {a : AddrExpr} {src : Operand w} {n : Nat}
    (hi : instrAt t.pc = some (.regular asz w (.mov (.mem a) src), n)) (hsrc : ∀ e : AddrExpr, src ≠ .regOrMem (.mem e))
    {V : DataMem} {P : MachineState → Prop} (h : step1 Host.exe (t.view V) P) (V' : DataMem)
    (hV' : ∀ p, storesAt t p → p ∈ V') :
    step1 Host.exe (t.view V') fun s' ↦ ∃ s0, P s0 ∧ s'.pc = s0.pc ∧
      { s'.data with dmem := s0.data.dmem } = s0.data ∧
      (∀ p, storesAt t p → s'.data.dmem[p]? = s0.data.dmem[p]?) ∧
      ∀ p, ¬ storesAt t p → s'.data.dmem[p]? = V'[p]? := by
  have hst : ∀ p, storesAt t p ↔ InRange (memAddr asz a t.cpu.regs ⟨t.pc, t.pc + Int64.ofNat n⟩) w.bytes p := by
    intro p
    unfold storesAt
    rw [hi]
    simp [instrStores, opMemDst]
  simp only [hst] at hV' ⊢
  have h' := (step_instrAt hi { t.cpu with dmem := V } _).mp h
  refine (step_instrAt hi { t.cpu with dmem := V' } _).mpr ?_
  rcases src with (r | e) | c
  · exact mov_core (m := { t.cpu with dmem := V }) (A := memAddr asz a t.cpu.regs ⟨t.pc, t.pc + Int64.ofNat n⟩)
      (v := t.cpu.regs.get r) (pc' := t.pc + Int64.ofNat n) h' hV'
  · exact absurd rfl (hsrc e)
  · exact mov_core (m := { t.cpu with dmem := V }) (A := memAddr asz a t.cpu.regs ⟨t.pc, t.pc + Int64.ofNat n⟩)
      (v := (c.interp ⟨t.pc, t.pc + Int64.ofNat n⟩).toBitVec.truncate _) (pc' := t.pc + Int64.ofNat n) h' hV'

/-- **Stores**, for a program satisfying `ProgStoresOk`. -/
theorem krakenStores (hok : ProgStoresOk) : KrakenStores := by
  intro t V P h
  refine ⟨step1_imp (krakenSameDom _ P h) fun s' ⟨hd, hP⟩ ↦ ⟨hP, fun p hw ↦ ?_⟩, fun hmov V' hV' ↦ ?_⟩
  · unfold written at hw
    rcases Bool.or_eq_true_iff.mp hw with hw | hw
    · cases hi : instrAt t.pc with
      | none => simp [hi] at hw
      | some x =>
        obtain ⟨i, n⟩ := x
        simp only [hi] at hw
        obtain ⟨r, hr, hq⟩ := List.any_eq_true.mp hw
        exact dest_mem hok h hi r hr p (of_decide_eq_true hq : (p - r.1).toNat < r.2)
    · have hne := of_decide_eq_true hw
      refine Classical.byContradiction fun hp ↦ ?_
      have hp' : p ∉ s'.data.dmem := fun h' ↦ hp ((hd p).mp h')
      exact hne (by rw [ExtHashMap.getElem?_eq_none hp, ExtHashMap.getElem?_eq_none hp'])
  · cases hi : instrAt t.pc with
    | none => simp [movStoreAt, hi] at hmov
    | some x =>
      rcases x with ⟨⟨asz, w, op⟩ | ⟨asz, w, op⟩, n⟩
      · cases op <;> try (simp [movStoreAt, hi] at hmov; done)
        rename_i dst src
        cases dst with
        | reg r => simp [movStoreAt, hi] at hmov
        | mem a =>
          have hiok := hok _ (instrAt_mem hi)
          have hsrc : ∀ e : AddrExpr, src ≠ .regOrMem (.mem e) := by
            rintro e rfl
            simp [instrStoresOk] at hiok
          exact mov_step hi hsrc h V' hV'
      · simp [movStoreAt, hi] at hmov

end

end X86.Conc
