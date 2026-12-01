module

public import X86.Cfg.PoolSegHand
public import X86.Cfg.PoolRelCtx
public import X86.Code.Traps
public import X86.Code.Image

/-!
# The pool's placement facts from the program

Generic: `addr_ne_of_pos` (two directives with a directive of positive size between them are at different addresses,
by `Host.addr_determines_offset`), `trap_label`, `trap_ne` (a trap's label is its piece's address; two traps in order
are apart). For the ingested program (`Host.prog = X86.Code.prog`), with the environment's placements at the
functions' offsets: `envOk_bin` (`EnvOk` at the statement's oracle `endOracle`, the TLS facts as hypotheses) and
`segImg_bin` (`SegImg`, from the statics at their addresses in the binary and the program's labels below `2^32`).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

variable [Host]

/-- **Two directives are at different addresses** when one of positive size lies between them. -/
theorem addr_ne_of_pos {j i k : Nat} (hji : j ≤ i) (hik : i < k) {d : Directive} (hd : Host.prog[i]? = some d)
    (hpos : 0 < Host.layout.size d i) : Host.addrOf j ≠ Host.addrOf k := by
  intro e
  have hs : Host.exe.sizeBefore j = Host.exe.sizeBefore k := Host.sizeBefore_eq_of_addrOf_eq e
  have h1 : Host.exe.sizeBefore j ≤ Host.exe.sizeBefore i := Host.exe.sizeBefore_mono hji
  have h2 : Host.exe.sizeBefore (i + 1) ≤ Host.exe.sizeBefore k := Host.exe.sizeBefore_mono hik
  have hc : Host.exe.program[i]? = some { directive := d, size := Host.layout.size d i } := by
    rw [Host.exe_getElem?, hd]
    rfl
  have h3 := Host.exe.sizeBefore_succ hc
  dsimp only at h3
  omega

/-- A trap's label is its piece's address. -/
theorem trap_label {l : Label} {b : ByteArray} {o : Nat} (hp : Placed [.label l, .byteArray b] o) :
    Labels.label l = Host.addrOf o := hp.label (j := 0) rfl

/-- **Two traps in order are at different addresses.** -/
theorem trap_ne {l1 l2 : Label} {b1 b2 : ByteArray} {o1 o2 : Nat} (h1 : Placed [.label l1, .byteArray b1] o1)
    (h2 : Placed [.label l2, .byteArray b2] o2) (hb : 0 < b1.size) (ho : o1 + 1 < o2) :
    Labels.label l1 ≠ Labels.label l2 := by
  rw [trap_label h1, trap_label h2]
  exact addr_ne_of_pos (Nat.le_succ o1) ho (h1.1.getElem? (i := 1) rfl) hb

/-- A directive before an instruction is at another address than any after it. -/
theorem addr_ne_instr {F : List Directive} {o q : Nat} (hp : Placed F o) {ins : Instr}
    (hq : F[q]? = some (.instr ins)) {j k : Nat} (hj : j ≤ o + q) (hk : o + q < k) : Host.addrOf j ≠ Host.addrOf k :=
  addr_ne_of_pos hj hk (hp.1.getElem? hq) (Host.layout.instrSize_pos _)

section
open X86.Code

variable (h : Host.prog = X86.Code.prog)
include h

/-- The pool's traps sit after `worker_main`'s last instruction. -/
theorem pool_ne_trap {l : Label} {b : ByteArray} {o : Nat} (ht : Placed [.label l, .byteArray b] o)
    (ho : F.Stable_parallel_worker_main_b52f9916.offset + 104 < o) {j : Nat}
    (hj : j ≤ F.Stable_parallel_worker_main_b52f9916.offset + 104) : Host.addrOf j ≠ Labels.label l := by
  rw [trap_label ht]
  exact addr_ne_instr (F.Stable_parallel_worker_main_b52f9916.placed h) (q := 104) (ins := _) rfl hj ho

/-- **The pool's code is no external entry.** -/
theorem noExt_bin {e : Env} (hkd : e.kd = F.Stable_parallel_dispatch_b14088d6.offset)
    (hkw : e.kw = F.Stable_parallel_worker_main_b52f9916.offset) (hks : e.ks = F.Spawn_start_32824ac5.offset)
    {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop} {stack : Nat} :
    ∀ pc, poolPc e pc → ¬ (endOracle stk img errno stack).isExt pc := by
  have o1 : F.Stable_parallel_dispatch_b14088d6.offset = 36406 := rfl
  have o2 : F.Spawn_start_32824ac5.offset = 36617 := rfl
  have o3 : F.Stable_parallel_worker_main_b52f9916.offset = 36620 := rfl
  intro pc hpc
  obtain ⟨j, hj, rfl⟩ : ∃ j, j ≤ F.Stable_parallel_worker_main_b52f9916.offset + 104 ∧ pc = Host.addrOf j := by
    rcases hpc with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> exact ⟨_, by simp only [hkd, hkw, hks]; omega, rfl⟩
  have n1 := pool_ne_trap h (Trap.syscall.placed h) (by decide) hj
  have n2 := pool_ne_trap h (Trap.pthread_attr_init.placed h) (by decide) hj
  have n3 := pool_ne_trap h (Trap.pthread_attr_setstacksize.placed h) (by decide) hj
  have n4 := pool_ne_trap h (Trap.pthread_attr_destroy.placed h) (by decide) hj
  have n5 := pool_ne_trap h (Trap.pthread_create.placed h) (by decide) hj
  have n6 := pool_ne_trap h (Trap.malloc.placed h) (by decide) hj
  have n7 := pool_ne_trap h (Trap.calloc.placed h) (by decide) hj
  have n8 := pool_ne_trap h (Trap.posix_memalign.placed h) (by decide) hj
  have n9 := pool_ne_trap h (Trap.realloc.placed h) (by decide) hj
  have n10 := pool_ne_trap h (Trap.free.placed h) (by decide) hj
  simp [endOracle, Oracle.join, poolOracleR, Oracle.errnoW, Oracle.guard, allocOracleA, binPoolExt, binAllocExt,
    n1, n2, n3, n4, n5, n6, n7, n8, n9, n10]

/-- **`dispatch`'s label is its first directive.** -/
theorem dEnt_bin {e : Env} (hkd : e.kd = F.Stable_parallel_dispatch_b14088d6.offset) :
    Labels.label dispatchLabel = dA e 0 := by
  rw [dA, hkd]
  exact (F.Stable_parallel_dispatch_b14088d6.placed h).label (j := 0) (by decide +kernel)

/-- **A worker's pcs are not `dispatch`'s entry.** -/
theorem wNotD_bin {e : Env} (hkd : e.kd = F.Stable_parallel_dispatch_b14088d6.offset)
    (hkw : e.kw = F.Stable_parallel_worker_main_b52f9916.offset) (hks : e.ks = F.Spawn_start_32824ac5.offset) :
    ∀ pc o, wDepth e pc o → pc ≠ Labels.label dispatchLabel := by
  have o1 : F.Stable_parallel_dispatch_b14088d6.offset = 36406 := rfl
  have o2 : F.Spawn_start_32824ac5.offset = 36617 := rfl
  have o3 : F.Stable_parallel_worker_main_b52f9916.offset = 36620 := rfl
  have hd : Labels.label dispatchLabel = Host.addrOf (F.Stable_parallel_dispatch_b14088d6.offset + 0) :=
    (F.Stable_parallel_dispatch_b14088d6.placed h).label (j := 0) (by decide +kernel)
  have ne : ∀ k, F.Stable_parallel_dispatch_b14088d6.offset + 1 < k →
      Host.addrOf k ≠ Labels.label dispatchLabel := fun k hk ↦ by
    rw [hd]
    exact (addr_ne_instr (F.Stable_parallel_dispatch_b14088d6.placed h) (q := 1) (ins := _) rfl (by omega) hk).symm
  have hs : Labels.label startL = Host.addrOf (F.Spawn_start_32824ac5.offset + 0) :=
    (F.Spawn_start_32824ac5.placed h).label (j := 0) (by decide +kernel)
  have hw : Labels.label wmL = Host.addrOf (F.Stable_parallel_worker_main_b52f9916.offset + 0) :=
    (F.Stable_parallel_worker_main_b52f9916.placed h).label (j := 0) (by decide +kernel)
  intro pc o hdep
  rcases hdep with ⟨rfl, -⟩ | ⟨q, hq, rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨q, hq, rfl, -⟩ | ⟨rfl, -⟩ | ⟨hnp, -⟩
  · exact (show lab startL = _ from hs) ▸ ne _ (by decide)
  · exact ne _ (by rw [hks]; omega)
  · exact ne _ (by rw [hks]; omega)
  · exact (show lab wmL = _ from hw) ▸ ne _ (by decide)
  · exact ne _ (by rw [hkw]; omega)
  · rw [show lab "syscall" = _ from trap_label (Trap.syscall.placed h)]
    exact ne _ (by decide)
  · intro e
    exact hnp (.inl ⟨0, by decide, by rw [e, dEnt_bin h hkd]; rfl⟩)

/-- **The pool's `pthread_*` entries by label.** -/
theorem exts_bin : binPoolExt (lab "pthread_attr_init") = some .attrInit ∧
    binPoolExt (lab "pthread_attr_setstacksize") = some .attrSetStack ∧
    binPoolExt (lab "pthread_attr_destroy") = some .attrDestroy ∧ binPoolExt (lab "pthread_create") = some .create := by
  have tS := Trap.syscall.placed h
  have tI := Trap.pthread_attr_init.placed h
  have tZ := Trap.pthread_attr_setstacksize.placed h
  have tD := Trap.pthread_attr_destroy.placed h
  have tC := Trap.pthread_create.placed h
  have b : ∀ x : ByteArray, x = ByteArray.mk #[15, 11] → 0 < x.size := fun x e ↦ by subst e; decide
  have iS := (trap_ne tS tI (b _ rfl) (by decide)).symm
  have zS := (trap_ne tS tZ (b _ rfl) (by decide)).symm
  have zI := trap_ne tZ tI (b _ rfl) (by decide)
  have dS := trap_ne tD tS (b _ rfl) (by decide)
  have dI := trap_ne tD tI (b _ rfl) (by decide)
  have dZ := trap_ne tD tZ (b _ rfl) (by decide)
  have cS := (trap_ne tS tC (b _ rfl) (by decide)).symm
  have cI := trap_ne tC tI (b _ rfl) (by decide)
  have cZ := trap_ne tC tZ (b _ rfl) (by decide)
  have cD := (trap_ne tD tC (b _ rfl) (by decide)).symm
  simp only [binPoolExt, lab, iS, zS, zI, dS, dI, dZ, cS, cI, cZ, cD, ite_true, ite_false, and_self]

/-- **`EnvOk` of the ingested program** at the statement's oracle, the environment's placements the functions'
offsets, with the TLS facts of `ConcEnv` and `POOL`'s alignment from the statics' addresses. -/
theorem envOk_bin {e : Env} (hkd : e.kd = F.Stable_parallel_dispatch_b14088d6.offset)
    (hkw : e.kw = F.Stable_parallel_worker_main_b52f9916.offset) (hks : e.ks = F.Spawn_start_32824ac5.offset)
    (hst : X86.Code.statics.AtBinary)
    (itIn : ∀ fs, InRange (fs - BitVec.ofNat 64 e.img.length) e.img.length (inTaskOf fs))
    (errIn : ∀ fs p, e.errno fs p → InRange (fs - BitVec.ofNat 64 e.img.length) e.img.length p)
    (errIT : ∀ fs p, e.errno fs p → p ≠ inTaskOf fs) :
    EnvOk e (endOracle e.stk e.img e.errno e.ostack) where
  pd := hkd ▸ F.Stable_parallel_dispatch_b14088d6.placed h
  pw := hkw ▸ F.Stable_parallel_worker_main_b52f9916.placed h
  ps := hks ▸ F.Spawn_start_32824ac5.placed h
  noExt := noExt_bin h hkd hkw hks
  wNotD := wNotD_bin h hkd hkw hks
  itIn := itIn
  poolAl := hst.aligned (k := 3) (by decide +kernel)
  errIn := errIn
  errIT := errIT
  exts := exts_bin h
  dEnt := dEnt_bin h hkd

/-- **`SegImg` of the ingested program**: `POOL` at its address in the binary, `start`'s label below `2^32`. -/
theorem segImg_bin (hst : X86.Code.statics.AtBinary)
    (hlow : ∀ (l : Label) (k : Nat), Host.prog[k]? = some (.label l) → (Labels.label l).toBitVec.toNat < 2 ^ 32) :
    SegImg where
  pool := by
    have hf : (X86.Code.statics.find poolL).map (fun x ↦ decide (x.2 + 64 < 2 ^ 32)) = some true := by
      decide +kernel
    obtain ⟨⟨ds, a⟩, hf, hc⟩ := Option.map_eq_some_iff.mp hf
    simp only [decide_eq_true_eq] at hc
    rw [DataTree.All.find hst hf, Int64.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hc
  start := hlow _ _ ((F.Spawn_start_32824ac5.placed h).1.getElem? (i := 0) (by decide +kernel))

end

end

end X86.Conc.Rel
