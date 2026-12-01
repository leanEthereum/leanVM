module

public import X86.Cfg.PoolDexec

/-!
# The pool's unlocked accesses on the disciplined machine

`dexec`'s unlocked arm at the pool's plain accesses: an instruction that stores nothing (`dexec_noStore`: a load of
bytes in the view, `pause`), the thread and its ghost unchanged but for its registers; a plain `mov` store of an
aligned word to `shared` bytes (`dexec_storeReg`, `dexec_storeImm`), an atomic entry that dirties the thread.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- A byte of a range that lies in one aligned 8-byte block is in that block. -/
theorem block_of_inRange {A q : BitVec 64} {n : Nat} (hal : A.toNat % 8 + n ≤ 8) (hq : InRange A n q) :
    q.toNat / 8 = A.toNat / 8 := by
  unfold InRange at hq
  have e : q = q - A + A := (BitVec.sub_add_cancel q A).symm
  have hA := A.isLt
  have hlt : (q - A).toNat + A.toNat < 2 ^ 64 := by omega
  rw [e, BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
  omega

variable [Host]

theorem movStoreAt_at {k : Nat} {w : Width} {a : AddrExpr} {src : Operand w} {p : Program}
    (hdp : (.instr (.regular .W64 w (.mov (.mem a) src)) :: p).IsInfixAt Host.prog k) :
    movStoreAt (Host.addrOf k) = true := by
  unfold movStoreAt
  rw [instrAt_at hdp]

/-- A `mov` to memory stores its operand's bytes. -/
theorem stores_mov {w : Width} {a : AddrExpr} {A : BitVec 64} {src : Operand w} (ha : AddrIs a A) (regs : Reg64s)
    (df : Bool) (q : Std.Rco Int64) : instrStores (.regular .W64 w (.mov (.mem a) src)) regs df q = [(A, w.bytes)] := by
  show [(memAddr .W64 a regs q, w.bytes)] = _
  unfold memAddr
  rw [ha]

/-- **An instruction that stores nothing**: `dexec`'s unlocked arm, its outcome's memory the view's. -/
theorem dexec_noStore {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {ins : Instr}
    {p : Program} {P : CState × Ghost → Prop} (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr ins :: p).IsInfixAt Host.prog k) (hl : instrLocked ins = false) (hx : ¬ O.isExt (Host.addrOf k))
    (hst : ∀ regs df q, instrStores ins regs df q = [])
    (h : step1 Host.exe ⟨{ t.cpu with dmem := restrictTo σ.mem (accOf g i t) }, Host.addrOf k⟩ fun s' ↦
      s'.data.dmem = restrictTo σ.mem (accOf g i t) ∧ P (σ.after i t ⟨{ s'.data with dmem := σ.mem }, s'.pc⟩, g)) :
    dexec O σ g i P := by
  have hi : instrAt t.pc = some (ins, Host.layout.size (.instr ins) k) := by rw [hpc]; exact instrAt_at hdp
  refine dexec_of_unlocked ht hpc hdp hl hx (step1_imp h fun s' ⟨hd, hp⟩ ↦ ?_)
  rw [hd]
  have hno : ∀ q, q ∉ (entryOf t (restrictTo σ.mem (accOf g i t)) (restrictTo σ.mem (accOf g i t))).bytes := by
    intro q hq
    have h' := ExtHashMap.mem_iff_isSome_getElem?.mp hq
    simp only [entryOf, ExtHashMap.getElem?_filter'] at h'
    have hw : written t (restrictTo σ.mem (accOf g i t)) (restrictTo σ.mem (accOf g i t)) q = false := by
      unfold written
      rw [hi]
      simp [hst]
    simp [hw] at h'
  have hsd : dexec.setDirty g i t (entryOf t (restrictTo σ.mem (accOf g i t)) (restrictTo σ.mem (accOf g i t))) =
      g.dirty := by
    funext j
    unfold dexec.setDirty
    split
    · next hj =>
      subst hj
      simp only [Bool.or_eq_left_iff_imp, decide_eq_true_eq]
      exact fun ⟨q, hq, _⟩ ↦ absurd hq (hno q)
    · rfl
  refine ⟨.inl fun q hq ↦ absurd hq (hno q), ?_⟩
  rw [hsd, liftView_restrict]
  exact hp

/-- **A load** `mov a, r` of bytes in the thread's view. -/
theorem dexec_load {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {p : Program}
    {P : CState × Ghost → Prop} {w : Width} {r : Reg w} {a : AddrExpr} {A : BitVec 64}
    (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr (.regular .W64 w (.mov (.reg r) (.regOrMem (.mem a)))) :: p).IsInfixAt Host.prog k)
    (hx : ¬ O.isExt (Host.addrOf k)) (ha : AddrIs a A) (hacc : ∀ q, InRange A w.bytes q → accOf g i t q)
    {v : Int} (hv : Mem.loadInt σ.mem A w.bytes = some v)
    (hP : P (σ.after i t ⟨({ t.cpu with dmem := σ.mem } : MachineData).setReg r (BitVec.ofInt _ v),
      Host.addrOf (k + 1)⟩, g)) :
    dexec O σ g i P :=
  dexec_noStore ht hpc hdp rfl hx (fun _ _ _ ↦ rfl)
    (step_load hdp ha (by rw [restrict_loadInt (bytes_le8 w) hacc]; exact hv) ⟨rfl, hP⟩)

/-- **A zero-extending load** `movzx a, r` of bytes in the thread's view. -/
theorem dexec_loadZx {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {p : Program}
    {P : CState × Ghost → Prop} {w w' : Width} {r : Reg w} {a : AddrExpr} {A : BitVec 64}
    (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr (.regular .W64 w (.movzx (w' := w') (.reg r) (.mem a))) :: p).IsInfixAt Host.prog k)
    (hx : ¬ O.isExt (Host.addrOf k)) (ha : AddrIs a A) (hacc : ∀ q, InRange A w'.bytes q → accOf g i t q)
    {v : Int} (hv : Mem.loadInt σ.mem A w'.bytes = some v)
    (hP : P (σ.after i t ⟨({ t.cpu with dmem := σ.mem } : MachineData).setReg r
      ((BitVec.ofInt w'.bits v).zeroExtend _), Host.addrOf (k + 1)⟩, g)) :
    dexec O σ g i P :=
  dexec_noStore ht hpc hdp rfl hx (fun _ _ _ ↦ rfl)
    (step_loadZx hdp ha (by rw [restrict_loadInt (bytes_le8 w') hacc]; exact hv) ⟨rfl, hP⟩)

/-- **`pause`**. -/
theorem dexec_pause {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {p : Program}
    {P : CState × Ghost → Prop} {w : Width} (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr (.regular .W64 w .pause) :: p).IsInfixAt Host.prog k) (hx : ¬ O.isExt (Host.addrOf k))
    (hP : P (σ.after i t ⟨{ t.cpu with dmem := σ.mem }, Host.addrOf (k + 1)⟩, g)) :
    dexec O σ g i P :=
  dexec_noStore ht hpc hdp rfl hx (fun _ _ _ ↦ rfl) (step_pause hdp ⟨rfl, hP⟩)

/-- **A plain store of an aligned word to `shared` bytes**, from the view `V` to its store `D`: the entry is atomic and
stores only `shared` bytes, and it dirties the thread. -/
theorem store_entry {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {w : Width} {a : AddrExpr} {A : BitVec 64}
    {src : Operand w} {p : Program} (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr (.regular .W64 w (.mov (.mem a) src)) :: p).IsInfixAt Host.prog k) (ha : AddrIs a A)
    (hsh : ∀ q, InRange A w.bytes q → g.own q = .shared) (hal : A.toNat % 8 + w.bytes ≤ 8) {V : DataMem}
    (hm : (Mem.loadInt V A w.bytes).isSome) {x : Int} :
    UnlockedOk g i t (entryOf t V (Mem.storeInt V A w.bytes x)) ∧
      dexec.setDirty g i t (entryOf t V (Mem.storeInt V A w.bytes x)) =
        fun j ↦ if j = i then true else g.dirty j := by
  have hn := bytes_le8 w
  have hi : instrAt t.pc = some (.regular .W64 w (.mov (.mem a) src),
      Host.layout.size (.instr (.regular .W64 w (.mov (.mem a) src))) k) := by
    rw [hpc]
    exact instrAt_at hdp
  have hin : ∀ q, q ∈ (entryOf t V (Mem.storeInt V A w.bytes x)).bytes → InRange A w.bytes q := by
    intro q hq
    have h' := ExtHashMap.mem_iff_isSome_getElem?.mp hq
    simp only [entryOf, ExtHashMap.getElem?_filter'] at h'
    cases hw : written t V (Mem.storeInt V A w.bytes x) q
    · simp [hw] at h'
    · unfold written at hw
      simp only [hi, stores_mov ha, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        decide_eq_true_eq] at hw
      rcases hw with hw | hw
      · exact hw
      · exact storeInt_ne hn hw
  have hpos : 0 < w.bytes := by cases w <;> decide
  have h0 : (A - A).toNat = 0 := by rw [BitVec.sub_self]; rfl
  have hAA : InRange A w.bytes A := by unfold InRange; rw [h0]; exact hpos
  have hA : A ∈ (entryOf t V (Mem.storeInt V A w.bytes x)).bytes := by
    have hs : ((Mem.storeInt V A w.bytes x)[A]?).isSome := by
      rw [← ExtHashMap.get?_eq_getElem?, Sym.get?_storeInt _ _ _ _ _ hn]
      simp only [h0, hpos, ↓reduceIte]
      rw [List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hpos)]
      rfl
    have hw : written t V (Mem.storeInt V A w.bytes x) A = true := by
      unfold written
      simp only [hi, stores_mov ha, List.any_cons, List.any_nil, Bool.or_false, h0, hpos, decide_true,
        Bool.true_or]
    apply ExtHashMap.mem_iff_isSome_getElem?.mpr
    simp only [entryOf, ExtHashMap.getElem?_filter', hw]
    cases e : (Mem.storeInt V A w.bytes x)[A]? with
    | none => rw [e] at hs; cases hs
    | some y => rfl
  refine ⟨.inr ⟨by rw [hpc]; exact movStoreAt_at hdp, ⟨by rw [hi]; rfl, A.toNat / 8, fun q hq ↦
    block_of_inRange hal (hin q hq)⟩, fun q hq ↦ .inr (hsh q (hin q hq))⟩, ?_⟩
  have he : ∃ q, q ∈ (entryOf t V (Mem.storeInt V A w.bytes x)).bytes ∧ g.own q = .shared := ⟨A, hA, hsh A hAA⟩
  funext j
  unfold dexec.setDirty
  by_cases hj : j = i
  · subst hj
    simp only [eq_self, ite_true]
    exact Bool.or_eq_true_iff.mpr (.inr (@decide_eq_true _ (Classical.propDecidable _) he))
  · simp only [hj, ite_false]

/-- The bytes of a plain `mov` store are in the thread's view when they are `shared`. -/
theorem accOf_store {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {w : Width} {a : AddrExpr} {A : BitVec 64}
    {src : Operand w} {p : Program} (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr (.regular .W64 w (.mov (.mem a) src)) :: p).IsInfixAt Host.prog k) (ha : AddrIs a A)
    {q : BitVec 64} (hsh : g.own q = .shared) (hq : InRange A w.bytes q) : accOf g i t q := by
  refine .inr (.inr ⟨hsh, .inr (.inr ⟨by rw [hpc]; exact movStoreAt_at hdp, ?_⟩)⟩)
  unfold storesAt
  rw [hpc, instrAt_at hdp]
  exact ⟨(A, w.bytes), by rw [stores_mov ha]; exact List.mem_singleton_self _, hq⟩

/-- **A plain store of a register** to an aligned `shared` word. -/
theorem dexec_storeReg {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {p : Program}
    {P : CState × Ghost → Prop} {w : Width} {r : Reg w} {a : AddrExpr} {A : BitVec 64}
    (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr (.regular .W64 w (.mov (.mem a) (.regOrMem (.reg r)))) :: p).IsInfixAt Host.prog k)
    (hx : ¬ O.isExt (Host.addrOf k)) (ha : AddrIs a A) (hsh : ∀ q, InRange A w.bytes q → g.own q = .shared)
    (hal : A.toNat % 8 + w.bytes ≤ 8) (hm : (Mem.loadInt σ.mem A w.bytes).isSome)
    (hP : P (σ.after i t ⟨{ t.cpu with dmem := Mem.storeInt σ.mem A w.bytes (t.cpu.regs.get r).toInt },
      Host.addrOf (k + 1)⟩, { g with dirty := fun j ↦ if j = i then true else g.dirty j })) :
    dexec O σ g i P := by
  have hn := bytes_le8 w
  have hacc : ∀ q, InRange A w.bytes q → accOf g i t q := fun q hq ↦ accOf_store hpc hdp ha (hsh q hq) hq
  have hm' : (Mem.loadInt (restrictTo σ.mem (accOf g i t)) A w.bytes).isSome := by
    rw [restrict_loadInt hn hacc]
    exact hm
  refine dexec_of_unlocked ht hpc hdp rfl hx (step_storeReg hdp ha hm' ?_)
  obtain ⟨hok, hsd⟩ := store_entry hpc hdp ha hsh hal hm' (x := (t.cpu.regs.get r).toInt)
  refine ⟨hok, ?_⟩
  rw [hsd]
  exact lift_state (liftView_storeInt hn hacc) hP

/-- **A plain store of an immediate** to an aligned `shared` word. -/
theorem dexec_storeImm {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {p : Program}
    {P : CState × Ghost → Prop} {w : Width} {v : Int64} {a : AddrExpr} {A : BitVec 64}
    (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr (.regular .W64 w (.mov (.mem a) (.imm (.int64 v)))) :: p).IsInfixAt Host.prog k)
    (hx : ¬ O.isExt (Host.addrOf k)) (ha : AddrIs a A) (hsh : ∀ q, InRange A w.bytes q → g.own q = .shared)
    (hal : A.toNat % 8 + w.bytes ≤ 8) (hm : (Mem.loadInt σ.mem A w.bytes).isSome)
    (hP : P (σ.after i t ⟨{ t.cpu with dmem := Mem.storeInt σ.mem A w.bytes (v.toBitVec.truncate w.bits).toInt },
      Host.addrOf (k + 1)⟩, { g with dirty := fun j ↦ if j = i then true else g.dirty j })) :
    dexec O σ g i P := by
  have hn := bytes_le8 w
  have hacc : ∀ q, InRange A w.bytes q → accOf g i t q := fun q hq ↦ accOf_store hpc hdp ha (hsh q hq) hq
  have hm' : (Mem.loadInt (restrictTo σ.mem (accOf g i t)) A w.bytes).isSome := by
    rw [restrict_loadInt hn hacc]
    exact hm
  refine dexec_of_unlocked ht hpc hdp rfl hx (step_storeImm hdp ha hm' ?_)
  obtain ⟨hok, hsd⟩ := store_entry hpc hdp ha hsh hal hm' (x := (v.toBitVec.truncate w.bits).toInt)
  refine ⟨hok, ?_⟩
  rw [hsd]
  exact lift_state (liftView_storeInt hn hacc) hP

end

end X86.Conc
