/-
  Rv64mcFaithful.ProofF.Whir.LanesOf

  **`lanes_of` is total** (`LanesOfC`, `Whir/Contracts.lean`) over any program holding its template, the image's
  allocator at both of the template's `ALLOCATOR` references, from `allocate_first_fit`'s and `halt`'s contracts.
  The prologue (labels 0 to 10) saves six registers (`pro`, `pro_kp`), then the level decides: level `0` is
  `zero_ok` and `zero_loop`, a deeper level `ext_ok` and `ext_loop`; every path ends at the exit (`fin`).

  ## Main definitions

  * `pro`

  ## Main results

  * `pro_kp`, `total`
-/

import Rv64mcFaithful.ProofF.Whir.LanesOf.Zero
import Rv64mcFaithful.ProofF.Whir.LanesOf.ExtLoop
import Rv64mcFaithful.ProofF.Whir.LanesOf.ZeroLoop

namespace Rv64mc.ProofF.Whir.LanesOf

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.GenF.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 (Link tmpl)

/-- The memory after the prologue: six registers saved below `top`. -/
def pro (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  (((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)

/-- **The prologue keeps what the parts keep**, and the heap's state. -/
theorem pro_kp {env : EnvH} {live : List Hole} {τ : Nat} {top ret : Word} {regs : Reg → Word} {m : MachineState}
    (hsp : regs .x2 = top) (hstk : env.stackLimit.toNat + 80 ≤ top.toNat) (hw : WindowsH env top m)
    (hst : env.Static m) (hH : HeapPre env.alloc live [] τ m) :
    Kp env live top ret regs m (pro m top ret regs) ∧ HeapPre env.alloc live [] τ (pro m top ret regs) := by
  have hsl := hw.stackLimit_ge
  have htl := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have e : ∀ c q : Nat, c + q = 2 ^ 64 → q ≤ 48 → 0 < q →
      (top + BitVec.ofNat 64 c).toNat = top.toNat - q := fun c q h1 h2 h3 => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 := e _ 8 rfl (by omega) (by omega)
  have e16 := e _ 16 rfl (by omega) (by omega)
  have e24 := e _ 24 rfl (by omega) (by omega)
  have e32 := e _ 32 rfl (by omega) (by omega)
  have e40 := e _ 40 rfl (by omega) (by omega)
  have e48 := e _ 48 rfl (by omega) (by omega)
  have hF : FrameW (fun a => top.toNat - 48 ≤ a.toNat ∧ a.toNat < top.toNat) m (pro m top ret regs) := by
    unfold pro
    exact (((((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
      ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩ |>.setMem ⟨by omega, by omega⟩
  obtain ⟨h, hA, ho, hτ⟩ := hH
  refine ⟨⟨?_, hF.mono fun a ha => HeapW.stack (by omega) (by rw [hsp]; omega),
    env.static_frame m _ (fun a h1 _ => hF a fun h => by omega) hst, by simp only [pro, MachineState.code_setMem]⟩,
    h, allocAt_keep hA hF fun a ha => ⟨by omega, by omega⟩, ho, hτ⟩
  unfold pro Sv
  simp (disch := (apply Tactic.ne_of_toNat; omega)) only [MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_ne, and_self]

set_option rv_sym.heap true in
/-- **`lanes_of` is total**, over any program holding its template, for every stack of at least its 80 bytes. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hD1 : L.d_ALLOCATOR_1.addr = 0xa0002008#64) (haff : AffSpecT env p L.allocateFirstFit.idx)
    (hhalt : HaltH env p L.halt.idx) {need : Nat} (hn : 80 ≤ need) : LanesOfC env p i need := by
  intro row live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  obtain rfl := hP.1
  have E : Ent env p i L row live τ Q ret top rest regs m :=
    ⟨hp, hL, hae, hD, hD1, haff, hhalt, hra, hsp, by omega, hst, hP, hH, hal, hW, hstop, hk⟩
  have hK : True → _ := fun _ => pro_kp (ret := ret) hsp (by omega) hW hst hH
  have hR := And.intro hra hsp
  clear hP hH hstop hk
  rv_introT hR
  rv_symTH hp stop [22, 82] with [hL]
  · obtain ⟨hK', hH'⟩ := hK trivial
    exact zero_ok E hc (zero_loop E hc) _ (pro m top ret regs)
      ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hK', hH'⟩
  · obtain ⟨hK', hH'⟩ := hK trivial
    exact ext_ok E hc (ext_loop E hc) _ (pro m top ret regs)
      ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hK', hH'⟩

end Rv64mc.ProofF.Whir.LanesOf

/-- info: 'Rv64mc.ProofF.Whir.LanesOf.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.LanesOf.total
