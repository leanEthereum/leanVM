module

public import X86.Cfg.PoolSegW16

/-!
# The workers' segments: the boot's push chain

`BootInv d o m`: a booting worker's machine `m` with RSP `o` below its initial RSP, its frame mapped, `%fs`, DF and
`IN_TASK` as at `start`. `pushThen`: one push (a `push` or the `call`) of the chain.
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

section

variable [Host]

/-- A booting worker's machine. -/
structure BootInv (d : WkD) (o : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = d.sp - BitVec.ofNat 64 o
  fs : m.regs.fsBase.toBitVec = d.fs
  df : m.df = false
  mapped : Mapped m.dmem (d.sp - 72#64) 72
  inTask : (m.dmem.get? (inTaskOf d.fs)).isSome = true

omit [Host] in
theorem mapped_sub {dm : DataMem} {A a : BitVec 64} {N : Nat} (h : Mapped dm A N) {j n : Nat}
    (ha : a = A + BitVec.ofNat 64 j) (hj : j + n ≤ N) : Mapped dm a n := by
  intro i hi
  have : a + BitVec.ofNat 64 i = A + BitVec.ofNat 64 (j + i) := by
    rw [ha, BitVec.add_assoc, BitVec.ofNat_add]
  rw [this]
  exact h (j + i) (by omega)

omit [Host] in
theorem wW_in {c : Ctx} (hs : 80 ≤ c.stk) (d : WkD) {o : Nat} (ho : o ≤ 80) {a : BitVec 64}
    (ha : InRange (d.sp - BitVec.ofNat 64 o) 8 a) : wW c.toEnv d a := by
  refine .inl ?_
  unfold InRange at ha ⊢
  have e : a - (d.sp - BitVec.ofNat 64 c.stk) =
      (a - (d.sp - BitVec.ofNat 64 o)) + (BitVec.ofNat 64 c.stk - BitVec.ofNat 64 o) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e]
  revert ha
  generalize a - (d.sp - BitVec.ofNat 64 o) = t
  intro ha
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end

variable [XHost]

theorem boot_rsp8 {d : WkD} {o : Nat} {m : MachineData} (hinv : BootInv d o m) :
    rspOf m - 8#64 = d.sp - BitVec.ofNat 64 (o + 8) := by
  rw [hinv.rsp]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem boot_map8 {d : WkD} {o : Nat} {m : MachineData} (hinv : BootInv d o m) (ho : o + 8 ≤ 72) :
    Mapped m.dmem (rspOf m - 8#64) 8 := by
  refine mapped_sub hinv.mapped (j := 64 - o) ?_ (by omega)
  rw [boot_rsp8 hinv]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **One push of the chain, as a local step.** -/
theorem pushStep {c : Ctx} (hs : 80 ≤ c.stk) {d : WkD} {o : Nat} (ho : o + 8 ≤ 72) {m : MachineData} {k : Nat}
    {v : BitVec 64} {pc' : Int64} (hinv : BootInv d o m)
    (hpool : poolPc c.toEnv (Host.addrOf k)) (hlock : lockedAt (Host.addrOf k) = false)
    (hstep : step1 Host.exe ⟨m, Host.addrOf k⟩ fun st ↦ st = ⟨pushV m v, pc'⟩)
    (hdepth : wDepth c.toEnv pc' (o + 8)) :
    lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d) ⟨m, Host.addrOf k⟩
      fun st ↦ st = ⟨pushV m v, pc'⟩ ∧ BootInv d (o + 8) (pushV m v) := by
  have hA := boot_rsp8 hinv
  have hmap8 := boot_map8 hinv ho
  have hl : (Mem.loadInt m.dmem (rspOf m - 8#64) 8).isSome := Sym.loadInt_isSome_of_get? _ _ _ fun i hi ↦ hmap8 i hi
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hl
  have hso : SameOutside m.dmem (pushV m v).dmem (wW c.toEnv d) := fun q hq ↦
    pushV_out m v q fun hr ↦ hq (wW_in hs d (o := o + 8) (by omega) (by rw [← hA]; exact hr))
  have hrs' : rspOf (pushV m v) = d.sp - BitVec.ofNat 64 (o + 8) := (pushV_rsp m v).trans hA
  have hfs' : (pushV m v).regs.fsBase.toBitVec = d.fs := by rw [pushV_fs]; exact hinv.fs
  refine ⟨hpool, hlock, step1_imp hstep fun st hst ↦ ?_⟩
  subst hst
  refine ⟨hso, ⟨hfs', o + 8, hdepth, hrs'⟩, rfl, hrs', hfs', hinv.df, fun i hi ↦ ?_, ?_⟩
  · have := hinv.mapped i hi
    rw [pushV_dom v hy]
    exact this
  · rw [pushV_dom v hy]
    exact hinv.inTask

/-- **One push of the chain, then the rest of the run.** -/
theorem pushThen {c : Ctx} (hs : 80 ≤ c.stk) {d : WkD} {o : Nat} (ho : o + 8 ≤ 72) {m : MachineData} {k : Nat}
    {v : BitVec 64} {pc' : Int64} {K : MachineState → Prop} (hinv : BootInv d o m)
    (hpool : poolPc c.toEnv (Host.addrOf k)) (hlock : lockedAt (Host.addrOf k) = false)
    (hstep : step1 Host.exe ⟨m, Host.addrOf k⟩ fun st ↦ st = ⟨pushV m v, pc'⟩)
    (hdepth : wDepth c.toEnv pc' (o + 8))
    (cont : BootInv d (o + 8) (pushV m v) → Eventually (lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d)) K
      ⟨pushV m v, pc'⟩) :
    Eventually (lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d)) K ⟨m, Host.addrOf k⟩ :=
  .step _ _ (pushStep hs ho hinv hpool hlock hstep hdepth) fun _ ⟨h, hi⟩ ↦ h ▸ cont hi

/-- **A `push` of `worker_main`'s prologue (directive `q`, 1 to 7) in the chain.** -/
theorem wPushAt {c : Ctx} (hs : 80 ≤ c.stk) (hp : Placed code c.kw) {d : WkD} {m : MachineData} {q : Nat}
    (hq : 1 ≤ q ∧ q ≤ 7) {r : Reg64}
    (hdq : code.drop q = (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low r .W64))))) : Directive) ::
      code.drop (q + 1)) (hinv : BootInv d (8 + 8 * q) m) {K : MachineState → Prop}
    (cont : BootInv d (8 + 8 * (q + 1)) (pushV m (m.regs.get64 r)) →
      Eventually (lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d)) K
        ⟨pushV m (m.regs.get64 r), Host.addrOf (c.kw + q + 1)⟩) :
    Eventually (lstepP c.toEnv (wW c.toEnv d) (wFr c.toEnv d)) K ⟨m, Host.addrOf (c.kw + q)⟩ := by
  have hdp := infix_at hp hdq
  have ho : 8 + 8 * q + 8 ≤ 72 := by omega
  have hdq' : 8 + 8 * q + 8 = wDepthQ (q + 1) := by
    unfold wDepthQ
    split
    · omega
    · split <;> omega
  refine .step _ (fun st ↦ st = ⟨pushV m (m.regs.get64 r), Host.addrOf (c.kw + q + 1)⟩ ∧
      BootInv d (8 + 8 * q + 8) (pushV m (m.regs.get64 r)))
    (pushStep hs ho hinv (.inr (.inl ⟨q, by omega, rfl⟩)) (lockedAt_of hdp rfl)
      (step_pushR hdp (boot_map8 hinv ho))
      (.inr (.inr (.inr (.inr (.inl ⟨q + 1, by omega, rfl, hdq'⟩)))))) ?_
  rintro _ ⟨rfl, hi⟩
  exact cont (by rwa [show 8 + 8 * (q + 1) = 8 + 8 * q + 8 by omega])

end

end X86.Conc.Rel
