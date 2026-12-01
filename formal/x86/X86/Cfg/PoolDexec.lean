module

public import X86.Cfg.TsoOwn
public import X86.Cfg.PoolSteps

/-!
# The pool's shared accesses on the disciplined machine: `dexec`'s arms

A pool thread's step at one of its shared accesses (`pool-ingest-notes.md`, round 5's sites) is `dexec`'s locked arm
(`lock cmpxchg`, `xchg`, `lock inc`, `lock dec`, `lock xadd`: the word's bytes `shared`, the ghost moved by
`LockedGhost` as the caller picks) or its unlocked arm (a plain load of `shared` bytes by a clean thread, a plain `mov`
store of an aligned word to `shared` bytes, which dirties the thread). Each lemma here gives `dexec` from the
outcome stated on the machine's memory, the thread's view (`restrictTo σ.mem (accOf g i t)`) taken care of:
`restrict_loadInt`, `liftView_storeInt`, `liftView_restrict`.

* Kit: `instrAt_at`, `lockedAt_at`, `dexec_of_locked`, `dexec_of_unlocked`.
* Locked: `dexec_xadd`, `dexec_lockInc`, `dexec_lockDec`, `dexec_xchg`, `dexec_cmpxchg`.
-/

namespace X86.Conc

open Std

@[expose] public section

/-! ## Memory -/

theorem bytes_le8 (w : Width) : w.bytes ≤ 8 := by cases w <;> decide

theorem inRange_ofNat {A : BitVec 64} {n j : Nat} (hj : j < n) (hn : n ≤ 8) : InRange A n (A + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hj

/-- A load of bytes of the view reads the memory. -/
theorem restrict_loadInt {M : DataMem} {Acc : BitVec 64 → Prop} {A : BitVec 64} {n : Nat} (hn : n ≤ 8)
    (h : ∀ q, InRange A n q → Acc q) : Mem.loadInt (restrictTo M Acc) A n = Mem.loadInt M A n :=
  Sym.loadInt_congr fun _ hj ↦ by
    rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?, getElem?_restrictTo_of (h _ (inRange_ofNat hj hn))]

/-- A store changes only the bytes it stores. -/
theorem storeInt_ne {d : DataMem} {A q : BitVec 64} {n : Nat} {v : Int} (hn : n ≤ 8)
    (h : (Mem.storeInt d A n v)[q]? ≠ d[q]?) : InRange A n q := by
  rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?, Sym.get?_storeInt _ _ _ _ _ hn] at h
  unfold InRange
  by_cases hq : (q - A).toNat < n
  · exact hq
  · simp only [hq, ↓reduceIte, ne_eq, not_true_eq_false] at h

theorem liftView_get_of {m d : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} (h : A p) :
    (liftView m A d)[p]? = d[p]? := by
  unfold liftView
  rw [ExtHashMap.getElem?_union, getElem?_restrictTo_of_not (fun h' ↦ h' h), Option.or_none]

theorem liftView_get_not {m d : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} (h : ¬ A p) (hd : d[p]? = none) :
    (liftView m A d)[p]? = m[p]? := by
  unfold liftView
  rw [ExtHashMap.getElem?_union, hd, Option.none_or, getElem?_restrictTo_of (A := fun p ↦ ¬ A p) h]

/-- **A store to bytes of the view**, lifted back: the store on the memory. -/
theorem liftView_storeInt {M : DataMem} {Acc : BitVec 64 → Prop} {A : BitVec 64} {n : Nat} {v : Int} (hn : n ≤ 8)
    (h : ∀ q, InRange A n q → Acc q) :
    liftView M Acc (Mem.storeInt (restrictTo M Acc) A n v) = Mem.storeInt M A n v := by
  apply ExtHashMap.ext_getElem?
  intro q
  by_cases hq : Acc q
  · rw [liftView_get_of hq, ← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?,
      Sym.get?_storeInt _ _ _ _ _ hn, Sym.get?_storeInt _ _ _ _ _ hn]
    split
    · rfl
    · rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?, getElem?_restrictTo_of hq]
  · have hr : ¬ (q - A).toNat < n := fun h' ↦ hq (h q h')
    have hs : ∀ d : DataMem, (Mem.storeInt d A n v)[q]? = d[q]? := fun d ↦ by
      rw [← ExtHashMap.get?_eq_getElem?, ← ExtHashMap.get?_eq_getElem?, Sym.get?_storeInt _ _ _ _ _ hn]
      simp only [hr, ↓reduceIte]
    rw [liftView_get_not hq (by rw [hs, getElem?_restrictTo_of_not hq]), hs]

/-- **The view itself**, lifted back: the memory. -/
theorem liftView_restrict {M : DataMem} {Acc : BitVec 64 → Prop} : liftView M Acc (restrictTo M Acc) = M := by
  apply ExtHashMap.ext_getElem?
  intro q
  by_cases hq : Acc q
  · rw [liftView_get_of hq, getElem?_restrictTo_of hq]
  · rw [liftView_get_not hq (getElem?_restrictTo_of_not hq)]

/-- A locked access's writes are to `shared` bytes. -/
theorem locked_writes {g : Ghost} {i : Nat} {V : DataMem} {A : BitVec 64} {n : Nat} {v : Int} (hn : n ≤ 8)
    (hsh : ∀ q, InRange A n q → g.own q = .shared) :
    ∀ p, (Mem.storeInt V A n v)[p]? ≠ V[p]? → g.own p = .thread i ∨ g.own p = .shared :=
  fun _ hp ↦ .inr (hsh _ (storeInt_ne hn hp))

variable [Host]

/-! ## The instruction at a program counter -/

/-- **The instruction at an index** is the one `instrAt` finds at its address. -/
theorem instrAt_at {k : Nat} {i : Instr} {p : Program} (hdp : (.instr i :: p).IsInfixAt Host.prog k) :
    instrAt (Host.addrOf k) = some (i, Host.layout.size (.instr i) k) := by
  have hk : Host.exe.program[k]? = some { directive := .instr i, size := Host.layout.size (.instr i) k } := by
    rw [Host.exe_getElem?, hdp.cons.1]
    rfl
  obtain ⟨pre, hat, hpre⟩ := Host.directivesAtAddress_addrOf hk (Host.layout.instrSize_pos k)
  unfold instrAt
  rw [hat, List.findSome?_append, List.findSome?_eq_none_iff.mpr]
  · rfl
  · intro c hc
    have hz := hpre c hc
    have hmem : c ∈ Host.exe.program :=
      Kraken.Executable.mem_of_mem_directivesAtAddress (hat ▸ List.mem_append_left _ hc)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨d', _, rfl⟩ := Option.map_eq_some_iff.mp (Host.exe_getElem? j ▸ hj)
    cases d' with
    | instr i' => exact absurd hz (Nat.ne_of_gt (Host.layout.instrSize_pos j))
    | _ => rfl

theorem lockedAt_at {k : Nat} {i : Instr} {p : Program} (hdp : (.instr i :: p).IsInfixAt Host.prog k) :
    lockedAt (Host.addrOf k) = instrLocked i := by
  unfold lockedAt
  rw [instrAt_at hdp]

/-! ## `dexec`'s arms at one instruction -/

/-- **`dexec` at a locked instruction**: its locked arm, the step on the thread's view. -/
theorem dexec_of_locked {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {ins : Instr}
    {p : Program} {P : CState × Ghost → Prop} (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr ins :: p).IsInfixAt Host.prog k) (hl : instrLocked ins = true) (hx : ¬ O.isExt (Host.addrOf k))
    (h : step1 Host.exe ⟨{ t.cpu with dmem := restrictTo σ.mem (accOf g i t) }, Host.addrOf k⟩ fun s' ↦
      (∀ p, s'.data.dmem[p]? ≠ (restrictTo σ.mem (accOf g i t))[p]? → g.own p = .thread i ∨ g.own p = .shared) ∧
      ∃ g', LockedGhost g g' i ∧
        P (σ.after i t ⟨{ s'.data with dmem := liftView σ.mem (accOf g i t) s'.data.dmem }, s'.pc⟩, g')) :
    dexec O σ g i P := by
  intro t' ht' _
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  have hlk : lockedAt t.pc = true := by rw [hpc, lockedAt_at hdp, hl]
  refine ⟨fun hx' ↦ absurd (hpc ▸ hx') hx, fun _ _ ↦ ?_, fun _ hl' ↦ absurd hl' (by rw [hlk]; decide)⟩
  show step1 Host.exe ⟨_, t.pc⟩ _
  rw [hpc]
  exact h

/-- **`dexec` at an unlocked instruction**: its unlocked arm, the step on the thread's view. -/
theorem dexec_of_unlocked {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {ins : Instr}
    {p : Program} {P : CState × Ghost → Prop} (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr ins :: p).IsInfixAt Host.prog k) (hl : instrLocked ins = false) (hx : ¬ O.isExt (Host.addrOf k))
    (h : step1 Host.exe ⟨{ t.cpu with dmem := restrictTo σ.mem (accOf g i t) }, Host.addrOf k⟩ fun s' ↦
      UnlockedOk g i t (entryOf t (restrictTo σ.mem (accOf g i t)) s'.data.dmem) ∧
      P (σ.after i t ⟨{ s'.data with dmem := liftView σ.mem (accOf g i t) s'.data.dmem }, s'.pc⟩,
        { g with dirty := dexec.setDirty g i t (entryOf t (restrictTo σ.mem (accOf g i t)) s'.data.dmem) })) :
    dexec O σ g i P := by
  intro t' ht' _
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  have hlk : lockedAt t.pc = false := by rw [hpc, lockedAt_at hdp, hl]
  refine ⟨fun hx' ↦ absurd (hpc ▸ hx') hx, fun _ hl' ↦ absurd hl' (by rw [hlk]; decide), fun _ _ ↦ ?_⟩
  show step1 Host.exe ⟨_, t.pc⟩ _
  rw [hpc]
  exact h

/-- The bytes of a locked access are in the thread's view. -/
theorem accOf_locked {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {ins : Instr} {p : Program}
    (hpc : t.pc = Host.addrOf k) (hdp : (.instr ins :: p).IsInfixAt Host.prog k) (hl : instrLocked ins = true)
    {q : BitVec 64} (hq : g.own q = .shared) : accOf g i t q :=
  .inr (.inr ⟨hq, .inl (by rw [hpc, lockedAt_at hdp, hl])⟩)

omit [Host] in
/-- The state after a step on the view, its memory lifted back. -/
theorem lift_state {P : CState × Ghost → Prop} {σ : CState} {i : Nat} {t : Thread} {g' : Ghost} {X : MachineData}
    {pc : Int64} {Acc : BitVec 64 → Prop} {D : DataMem} (e : liftView σ.mem Acc X.dmem = D)
    (h : P (σ.after i t ⟨{ X with dmem := D }, pc⟩, g')) :
    P (σ.after i t ⟨{ X with dmem := liftView σ.mem Acc X.dmem }, pc⟩, g') := by
  rw [e]
  exact h

theorem avxAt_at {k : Nat} {asz w : Width} {op : Operation w} {p : Program}
    (hdp : (.instr (.regular asz w op) :: p).IsInfixAt Host.prog k) : avxAt (Host.addrOf k) = false := by
  unfold avxAt
  rw [instrAt_at hdp]

/-- A `shared` byte is in a clean thread's view at a general-purpose instruction. -/
theorem accOf_clean {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {asz w : Width} {op : Operation w} {p : Program}
    (hpc : t.pc = Host.addrOf k) (hdp : (.instr (.regular asz w op) :: p).IsInfixAt Host.prog k)
    (hd : g.dirty i = false) {q : BitVec 64} (hq : g.own q = .shared) : accOf g i t q :=
  .inr (.inr ⟨hq, .inr (.inl ⟨by rw [hpc, avxAt_at hdp], hd⟩)⟩)

/-! ## Locked accesses -/

/-- **`lock xadd r, a`** on `shared` bytes. -/
theorem dexec_xadd {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {p : Program}
    {P : CState × Ghost → Prop} {w : Width} {r : Reg w} {a : AddrExpr} {A : BitVec 64}
    (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr (.regular .W64 w (.xadd true (.mem a) r)) :: p).IsInfixAt Host.prog k)
    (hx : ¬ O.isExt (Host.addrOf k)) (ha : AddrIs a A) (hsh : ∀ q, InRange A w.bytes q → g.own q = .shared)
    {v : Int} (hv : Mem.loadInt σ.mem A w.bytes = some v)
    (hP : ∀ f : StatusFlags, f.zf = (t.cpu.regs.get r + BitVec.ofInt w.bits v == BitVec.zero _) →
      ∃ g', LockedGhost g g' i ∧ P (σ.after i t ⟨({ t.cpu with
        status := f
        dmem := Mem.storeInt σ.mem A w.bytes (t.cpu.regs.get r + BitVec.ofInt w.bits v).toInt } : MachineData).setReg
          r (BitVec.ofInt _ v), Host.addrOf (k + 1)⟩, g')) :
    dexec O σ g i P := by
  have hn := bytes_le8 w
  have hacc : ∀ q, InRange A w.bytes q → accOf g i t q := fun q hq ↦ accOf_locked hpc hdp rfl (hsh q hq)
  refine dexec_of_locked ht hpc hdp rfl hx ?_
  refine step_xadd hdp ha (by rw [restrict_loadInt hn hacc]; exact hv) fun f hf ↦ ⟨locked_writes hn hsh, ?_⟩
  obtain ⟨g', hg, hp⟩ := hP f hf
  exact ⟨g', hg, lift_state (liftView_storeInt hn hacc) hp⟩

/-- **`lock inc a`** on `shared` bytes. -/
theorem dexec_lockInc {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {p : Program}
    {P : CState × Ghost → Prop} {w : Width} {a : AddrExpr} {A : BitVec 64}
    (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr (.regular .W64 w (.lockInc (.mem a))) :: p).IsInfixAt Host.prog k)
    (hx : ¬ O.isExt (Host.addrOf k)) (ha : AddrIs a A) (hsh : ∀ q, InRange A w.bytes q → g.own q = .shared)
    {v : Int} (hv : Mem.loadInt σ.mem A w.bytes = some v)
    (hP : ∀ f : StatusFlags, f.zf = (BitVec.ofInt w.bits v + 1 == BitVec.zero _) →
      ∃ g', LockedGhost g g' i ∧ P (σ.after i t ⟨{ t.cpu with
        status := f
        dmem := Mem.storeInt σ.mem A w.bytes (BitVec.ofInt w.bits v + 1).toInt }, Host.addrOf (k + 1)⟩, g')) :
    dexec O σ g i P := by
  have hn := bytes_le8 w
  have hacc : ∀ q, InRange A w.bytes q → accOf g i t q := fun q hq ↦ accOf_locked hpc hdp rfl (hsh q hq)
  refine dexec_of_locked ht hpc hdp rfl hx ?_
  refine step_lockInc hdp ha (by rw [restrict_loadInt hn hacc]; exact hv) fun f hf ↦ ⟨locked_writes hn hsh, ?_⟩
  obtain ⟨g', hg, hp⟩ := hP f hf
  exact ⟨g', hg, lift_state (liftView_storeInt hn hacc) hp⟩

/-- **`lock dec a`** on `shared` bytes. -/
theorem dexec_lockDec {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {p : Program}
    {P : CState × Ghost → Prop} {w : Width} {a : AddrExpr} {A : BitVec 64}
    (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr (.regular .W64 w (.lockDec (.mem a))) :: p).IsInfixAt Host.prog k)
    (hx : ¬ O.isExt (Host.addrOf k)) (ha : AddrIs a A) (hsh : ∀ q, InRange A w.bytes q → g.own q = .shared)
    {v : Int} (hv : Mem.loadInt σ.mem A w.bytes = some v)
    (hP : ∀ f : StatusFlags, f.zf = (BitVec.ofInt w.bits v - 1 == BitVec.zero _) →
      ∃ g', LockedGhost g g' i ∧ P (σ.after i t ⟨{ t.cpu with
        status := f
        dmem := Mem.storeInt σ.mem A w.bytes (BitVec.ofInt w.bits v - 1).toInt }, Host.addrOf (k + 1)⟩, g')) :
    dexec O σ g i P := by
  have hn := bytes_le8 w
  have hacc : ∀ q, InRange A w.bytes q → accOf g i t q := fun q hq ↦ accOf_locked hpc hdp rfl (hsh q hq)
  refine dexec_of_locked ht hpc hdp rfl hx ?_
  refine step_lockDec hdp ha (by rw [restrict_loadInt hn hacc]; exact hv) fun f hf ↦ ⟨locked_writes hn hsh, ?_⟩
  obtain ⟨g', hg, hp⟩ := hP f hf
  exact ⟨g', hg, lift_state (liftView_storeInt hn hacc) hp⟩

/-- **`xchg r, a`** on `shared` bytes. -/
theorem dexec_xchg {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {p : Program}
    {P : CState × Ghost → Prop} {w : Width} {r : Reg w} {a : AddrExpr} {A : BitVec 64}
    (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr (.regular .W64 w (.xchg (.mem a) r)) :: p).IsInfixAt Host.prog k)
    (hx : ¬ O.isExt (Host.addrOf k)) (ha : AddrIs a A) (hsh : ∀ q, InRange A w.bytes q → g.own q = .shared)
    {v : Int} (hv : Mem.loadInt σ.mem A w.bytes = some v)
    (hP : ∃ g', LockedGhost g g' i ∧ P (σ.after i t ⟨({ t.cpu with
        dmem := Mem.storeInt σ.mem A w.bytes (t.cpu.regs.get r).toInt } : MachineData).setReg r (BitVec.ofInt _ v),
        Host.addrOf (k + 1)⟩, g')) :
    dexec O σ g i P := by
  have hn := bytes_le8 w
  have hacc : ∀ q, InRange A w.bytes q → accOf g i t q := fun q hq ↦ accOf_locked hpc hdp rfl (hsh q hq)
  refine dexec_of_locked ht hpc hdp rfl hx ?_
  refine step_xchg hdp ha (by rw [restrict_loadInt hn hacc]; exact hv) ⟨locked_writes hn hsh, ?_⟩
  obtain ⟨g', hg, hp⟩ := hP
  exact ⟨g', hg, lift_state (liftView_storeInt hn hacc) hp⟩

/-- **`lock cmpxchg r, a`** on `shared` bytes: on a match the register stored, else the word loaded. -/
theorem dexec_cmpxchg {O : Oracle} {σ : CState} {g : Ghost} {i : Nat} {t : Thread} {k : Nat} {p : Program}
    {P : CState × Ghost → Prop} {w : Width} {r : Reg w} {a : AddrExpr} {A : BitVec 64}
    (ht : σ.threads i = some t) (hpc : t.pc = Host.addrOf k)
    (hdp : (.instr (.regular .W64 w (.cmpxchg true (.mem a) r)) :: p).IsInfixAt Host.prog k)
    (hx : ¬ O.isExt (Host.addrOf k)) (ha : AddrIs a A) (hsh : ∀ q, InRange A w.bytes q → g.own q = .shared)
    {v : Int} (hv : Mem.loadInt σ.mem A w.bytes = some v)
    (heq : t.cpu.regs.get (.low .rax w) = BitVec.ofInt w.bits v → ∀ f : StatusFlags, f.zf = true →
      ∃ g', LockedGhost g g' i ∧ P (σ.after i t ⟨{ t.cpu with
        status := f
        dmem := Mem.storeInt σ.mem A w.bytes (t.cpu.regs.get r).toInt }, Host.addrOf (k + 1)⟩, g'))
    (hne : t.cpu.regs.get (.low .rax w) ≠ BitVec.ofInt w.bits v → ∀ f : StatusFlags, f.zf = false →
      ∃ g', LockedGhost g g' i ∧ P (σ.after i t ⟨({ t.cpu with
        status := f
        dmem := Mem.storeInt σ.mem A w.bytes (BitVec.ofInt w.bits v).toInt } : MachineData).setReg (.low .rax w)
          (BitVec.ofInt _ v), Host.addrOf (k + 1)⟩, g')) :
    dexec O σ g i P := by
  have hn := bytes_le8 w
  have hacc : ∀ q, InRange A w.bytes q → accOf g i t q := fun q hq ↦ accOf_locked hpc hdp rfl (hsh q hq)
  refine dexec_of_locked ht hpc hdp rfl hx ?_
  refine step_cmpxchg hdp ha (by rw [restrict_loadInt hn hacc]; exact hv) (fun e f hf ↦ ⟨locked_writes hn hsh, ?_⟩)
    (fun e f hf ↦ ⟨locked_writes hn hsh, ?_⟩)
  · obtain ⟨g', hg, hp⟩ := heq e f hf
    exact ⟨g', hg, lift_state (liftView_storeInt hn hacc) hp⟩
  · obtain ⟨g', hg, hp⟩ := hne e f hf
    exact ⟨g', hg, lift_state (liftView_storeInt hn hacc) hp⟩

end

end X86.Conc
