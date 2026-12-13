/-
  Guest.Emit.Complete.Frame

  The frame of one instance of a function: what the proof assumes of the emitter's run and of the
  memory, the values' words, and the segments of stores and jumps a call is made of.
-/

module

import Guest.Emit.Complete.Env
public import Guest.Emit.Complete.Seg
public import Guest.Emit.Spec
public import Guest.BytecodeLevel.CplSpec
import Guest.BytecodeLevel.CplPath

/-!
# One instance's frame

`SEnv`: what the completeness proof of function `j` assumes of the emitter's run (`fin`, the walk's
last state), its completeness data `q` and the path `es` of `σ`. `MEnv`: what `CplRun` assumes of an
instance's memory at frame `fp`. `vread`: a value the path names, at a cell `vOk` accepts, holds its
word. `seg_derefsFrom`: stores through a callee frame pointer; `seg_jumpTo`: a `JUMP` and where the run
goes from its target.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  Common.Parameters
open LeanVM.Guest.BytecodeLevel LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Emit.CplK

@[expose] public section

/-- **What the proof of function `j`'s completeness assumes of the emitter's run**: its code is
the emitted code of the run ending in `fin`, which passed every test and freshness check, whose table
obligations hold in the program's table; the completeness data `q` is the function's; `σ`'s path is
`es`, returning `vs`. -/
structure SEnv (j : ℕ) (X : Ctx) (cl : V → ℕ) (q : Q) (fin : St) (σ : Val) (es : List Ev) (vs : List V) :
    Prop where
  code : CodeOk X fin.out.reverse (fnOf j).code
  sfx : Sfx fin.out.reverse fin
  nofail : NoFail fin
  bad : fin.bad = 0
  tbl : ∀ p ∈ fin.tbl, ∃ pc, slotTgt X p.2 = some pc ∧ glob.jt.get (X.tblBase + p.1) = some pc
  ctx : CtxOf j X
  cl : ∀ v, cl v = cellJ j v
  fs : q.fs = fsN j
  stat : q.stat = (plumbOf j).stat.foldl (fun t p ↦ setF p.2 indexDepth t p.1) .nil
  sites : q.sites = (plumbOf j).sites
  arms : q.arms = (plumbOf j).arms
  chains : q.chains = (plumbOf j).chains
  nx : q.nx = nextCells (certOf j).locs (fsN j) (tailArgsL (coreOf j))
  loop : q.loop = (coreOf j).loop
  name : q.name = (coreOf j).id
  selfs : ∀ f o, o ∈ selfsOf q.selfs f → o ∈ selfCells f
  acs : q.acs = listElementOrDefault Data.cplArms j []
  walk : walk σ (coreOf j).body = .ret es vs
  last : lastOkC (coreOf j).body = true
  j1 : 1 ≤ j
  jn : j < nFns

/-- **What `CplRun` assumes of an instance's memory** at frame `fp`. -/
structure MEnv (j : ℕ) {κ : ℕ} (L : MemoryImage κ) (fp : ℕ) (σ : Val) (es : List Ev) (vs : List V) (kfps : List ℕ)
    (hdr : E × E) (ck : List (Opcode → ℕ)) : Prop where
  κle : κ ≤ 32
  jt : JTHolds glob L
  tab : ∀ q ∈ tableCells, L.read (addressOfIndex q.1) = some q.2
  main : j = 1 → fp = 0
  ev : ∀ e ∈ es, e.Holds L.read σ
  frame : FrameHolds L j fp σ es vs kfps hdr
  kids : KidsRun L σ es kfps ck

/-- The run at the return registers, the returned values in place (`CplRun`'s end). -/
def Done (j : ℕ) {κ : ℕ} (L : MemoryImage κ) (fp : ℕ) (σ : Val) (vs : List V) (r : Registers K) : Prop :=
  (if j = 1 then r = Registers.final guestProgram else retRegs L (addressOfIndex fp) = some r) ∧
    ∀ k (hk : k < vs.length), L.read (addressOfIndex (fp + (2 + (coreOf j).params.length + k))) = some (σ vs[k])

section

variable {j : ℕ} {X : Ctx} {cl : V → ℕ} {q : Q} {fin : St} {σ : Val} {es : List Ev} {vs : List V}
  {κ : ℕ} {L : MemoryImage κ} {fp : ℕ} {kfps : List ℕ} {hdr : E × E} {ck : List (Opcode → ℕ)}

theorem rd_add' (fp o : ℕ) : L.read (addressOfIndex fp * addressOfIndex o) = L.read (addressOfIndex (fp + o)) := by
  rw [gmul]

theorem SEnv.hm (S : SEnv j X cl q fin σ es vs) (M : MEnv j L fp σ es vs kfps hdr ck) : X.main = true → fp = 0 :=
  fun h ↦ M.main (by have := S.ctx.2.1; rw [h] at this; exact (beq_iff_eq.mp this.symm))

/-- **A value the path names holds its word** at a cell `vOk` accepts: in the frame, or the next
frame's argument cell of a loop's tail call. -/
theorem vread (S : SEnv j X cl q fin σ es vs) (M : MEnv j L fp σ es vs kfps hdr ck) {v : V}
    (hv : v ∈ namedOf (coreOf j).params es vs) (hok : vOk cl q v = true) :
    L.read (addressOfIndex fp * addressOfIndex (cl v)) = some (σ v) := by
  rw [rd_add', S.cl]
  simp only [vOk, Bool.or_eq_true] at hok
  rcases hok with h | h
  · obtain ⟨h2, hf⟩ := inF_spec h
    rw [S.cl] at h2 hf; rw [S.fs] at hf
    exact M.frame.val v hv h2 hf
  · have hm := memN_spec h
    rw [S.nx, S.cl, nextCells, List.mem_filterMap] at hm
    obtain ⟨⟨w, k⟩, hwk, hk⟩ := hm
    simp only [Bool.cond_eq_ite, Nat.beq_eq] at hk
    split at hk
    · rename_i he
      have hc : cellJ j v = fsN j + (2 + k) := (Option.some.inj hk).symm
      have hta : (tailArgs (coreOf j))[k]? = some w := by
        rw [tailArgs_of_lastOkC S.last]; exact List.mem_zipIdx_iff_getElem?.mp hwk
      rw [hc]
      exact M.frame.nxt k w v hta he hv hc
    · cases hk

end

end
end LeanVM.Guest.Emit
