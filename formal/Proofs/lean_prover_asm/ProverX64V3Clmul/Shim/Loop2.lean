module

public import ProverX64V3Clmul.Shim.Edges
public import Elf.X64.Sym.Cfg.EdgeFast
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Steps
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts

/-!
# `leanvm_prover_prove`: the second drop loop

The walks of the second drop loop (a status), each leaf an edge of
`Edges`; then the columns' loop by induction on the columns left (`inner2`), the elements' loop by
induction on the elements left (`head2`), and the loop from its entry to the return (`entry2`).
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- Past the columns' buffer's `free`: the next element, or past the elements. -/
theorem colsFreed2 (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k) {i : Nat}
    (KH : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH (lHead L2 true) (PHead C c x r true (i + 1)) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) (Final C c x) s)
    (KD : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH (lDone L2 true) (PDone C c x r true) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) (Final C c x) s)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lColsFreed L2 true) (PColsFreed C c x r true i) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s :=
  At2.walk hp hA wColsFreed2 ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ KD _ _ (cols_done he hr hA hm hpc hc.1
        (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)),
      fun _ ⟨hm, hc, hpc⟩ ↦ KH _ _ (cols_head he hr hA hm hpc hc.1 (by heavy_decide)
        (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)), trivial⟩

/-- Past the columns: the columns' buffer's `free`, then the next element or past the elements. -/
theorem cols2 (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k) (hfree : FreeSpec c.rt c.S)
    {i : Nat}
    (KH : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH (lHead L2 true) (PHead C c x r true (i + 1)) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) (Final C c x) s)
    (KD : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH (lDone L2 true) (PDone C c x r true) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) (Final C c x) s)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lColsHead L2 true) (PCols C c x r true i) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s :=
  At2.walk hp hA wCols2 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ KD _ _ (cols_done he hr (cols_skip hr hA hc.2.1) hm hpc hc.1
        (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)),
      fun _ ⟨hm, hc, hpc⟩ ↦ KH _ _ (cols_head he hr (cols_skip hr hA hc.2.1) hm hpc hc.1
        (by heavy_decide) (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)),
      fun _ ⟨hm, hc, hpc⟩ ↦ (cols_free he hr hfree hA hm hpc hc.1 (by heavy_decide) (by heavy_decide)
        (by heavy_decide) (by heavy_decide) (by heavy_decide)).bind fun _ h ↦
          colsFreed2 he hr hp KH KD h, trivial⟩

/-- Past column `j`'s `free`: the next column or past the columns. -/
theorem col2 (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k) {i j : Nat}
    (KI : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH (lInnerHead L2 true) (PInner C c x r true i (j + 1))
      g s (rtRel c.σ₀.own) → Eventually (step1 Host.exe) (Final C c x) s)
    (KC : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH (lColsHead L2 true) (PCols C c x r true i) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) (Final C c x) s)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lInnerCol L2 true) (PCol C c x r true i j) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s :=
  At2.walk hp hA wCol2 ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ KC _ _ (inner_cols he hA hm hpc hc.1 (by heavy_decide) (by heavy_decide)),
      fun _ ⟨hm, hc, hpc⟩ ↦ KI _ _ (inner_next he hr hA hm hpc hc.1 (by heavy_decide)
        (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)), trivial⟩

/-- **The columns' loop**, by induction on the columns left. -/
theorem inner2 (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k) (hfree : FreeSpec c.rt c.S)
    {i : Nat}
    (KC : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH (lColsHead L2 true) (PCols C c x r true i) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) (Final C c x) s) :
    ∀ n j g s, r.nc i - j ≤ n →
      At2 c.k c.m0 frameSize c.Out NoH (lInnerHead L2 true) (PInner C c x r true i j) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) (Final C c x) s
  | 0, j, _, _, hn, hA => absurd hA.p.2.lt (by omega)
  | n + 1, j, _, s, hn, hA => by
    have KI : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH (lInnerHead L2 true)
        (PInner C c x r true i (j + 1)) g s (rtRel c.σ₀.own) → Eventually (step1 Host.exe) (Final C c x) s :=
      fun g s ↦ inner2 he hr hp hfree KC n (j + 1) g s (by have := hA.p.2.lt; omega)
    exact At2.walk hp hA wInner2 ⟨trivial, trivial, rfl, trivial⟩
      ⟨fun _ ⟨hm, hc, hpc⟩ ↦ KC _ _ (inner_cols he (inner_skip hr hA hc.2.1) hm hpc hc.1
          (by heavy_decide) (by heavy_decide)),
        fun _ ⟨hm, hc, hpc⟩ ↦ KI _ _ (inner_next he hr (inner_skip hr hA hc.2.1) hm hpc hc.1
          (by heavy_decide) (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)),
        fun _ ⟨hm, hc, hpc⟩ ↦ (inner_free he hr hfree hA hm hpc hc.1 (by heavy_decide)
          (by heavy_decide) (by heavy_decide) (by heavy_decide) (by heavy_decide)).bind
          fun _ h ↦ col2 he hr hp KI KC h, trivial⟩

/-- **The elements' loop**, by induction on the elements left. -/
theorem head2 (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k) (hfree : FreeSpec c.rt c.S)
    (KD : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH (lDone L2 true) (PDone C c x r true) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) (Final C c x) s) :
    ∀ n i g s, r.wlen - i ≤ n →
      At2 c.k c.m0 frameSize c.Out NoH (lHead L2 true) (PHead C c x r true i) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) (Final C c x) s
  | 0, i, _, _, hn, hA => absurd hA.p.lt (by omega)
  | n + 1, i, _, s, hn, hA => by
    have KH : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH (lHead L2 true)
        (PHead C c x r true (i + 1)) g s (rtRel c.σ₀.own) → Eventually (step1 Host.exe) (Final C c x) s :=
      fun g s ↦ head2 he hr hp hfree KD n (i + 1) g s (by have := hA.p.lt; omega)
    have KC : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH (lColsHead L2 true) (PCols C c x r true i) g s (rtRel c.σ₀.own) →
        Eventually (step1 Host.exe) (Final C c x) s :=
      fun g s h ↦ cols2 he hr hp hfree KH KD h
    have KN : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH (lName L2 true) (PName C c x r true i) g s (rtRel c.σ₀.own) →
        Eventually (step1 Host.exe) (Final C c x) s := fun g s hA ↦
      At2.walk hp hA wName2 ⟨trivial, trivial, trivial⟩
        ⟨fun _ ⟨hm, hc, hpc⟩ ↦ KC _ _ (name_cols he hr hA hm hpc hc.1
            (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)),
          fun _ ⟨hm, hc, hpc⟩ ↦ inner2 he hr hp hfree KC _ 0 _ _ (le_refl _)
            (name_inner he hr hA hm hpc hc.1 (by heavy_decide)
              (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)), trivial⟩
    exact At2.walk hp hA wHead2 ⟨trivial, rfl, trivial⟩
      ⟨fun _ ⟨hm, hc, hpc⟩ ↦ KN _ _ (head_skip he hr hA hm hpc hc.1
          (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)),
        fun _ ⟨hm, hc, hpc⟩ ↦ (head_free he hr hfree hA hm hpc hc.1 (by heavy_decide)
          (by heavy_decide) (by heavy_decide) (by heavy_decide) (by heavy_decide)).bind
          fun _ h ↦ KN _ _ h, trivial⟩

/-- **The second drop loop**: from its entry to the return. -/
theorem entry2 (he : EntryHyp c x R) (hr : RunOk PR c x r)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k) (hfree : FreeSpec c.rt c.S)
    (hdrop : ProgramDropSpec PR c.rt c.S) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lEntry L2 true) (PEntry C c x r true) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s :=
  have KD : ∀ g s, At2 c.k c.m0 frameSize c.Out NoH (lDone L2 true) (PDone C c x r true) g s (rtRel c.σ₀.own) →
      Eventually (step1 Host.exe) (Final C c x) s :=
    fun _ _ h ↦ done_final2 he hr hp hfree hdrop h
  At2.walk hp hA wEntry2 ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ KD _ _ (entry_done he hr hA hm hpc hc.1 (lim := [(0, 36, 40)]) (by rfl)
        (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)),
      fun _ ⟨hm, hc, hpc⟩ ↦ head2 he hr hp hfree KD _ 0 _ _ (le_refl _)
        (entry_head he hr hA hm hpc hc.1 (lim := [(0, 36, 40)]) (by rfl) (by heavy_decide)
          (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)), trivial⟩

end

end

end ProverX64V3Clmul.Shim
