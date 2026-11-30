/-
  Rv64mc.Proof.WalkW.S3Bus

  What `walk`'s functional part `S3` (template labels 138 to 251) carries from `verify_bus_balance`'s result: the
  ghosts at their `S3` places (`FrF`) and the bus result's claims, point, totals and forms as `I252W` reads them
  (`G3`, of the point's pointer and the totals' pointer and length, which `S3` keeps in registers). `g3_intro` builds
  it from `I138W`'s facts (`FrR`, the result at the slot) through `S3`'s fourteen stores into the frame, `G3.keep`
  carries it across a call or a store that agrees below `NEXT` (`Agree`) and keeps `S3`'s frame words (`FrameW`) and
  the root. Every buffer is live, so the heap's agreement keeps it (`ccAt_keep`, `eSlice_keep`).

  ## Main definitions

  * `G3`, `RootK`

  ## Main results

  * `ccAt_keep`, `eSlice_keep`, `cCs_keep`, `G3.keep`, `stores_keep`, `g3_intro`
-/

import Rv64mc.Proof.WalkW.S2Call
import Rv64mc.Proof.WalkT.S3Keep

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Spec.Bus (ColumnClaimAt FormsAt ResultBusResultAt EVecAt)
open Rv64mc.Spec.Bus.TableSumcheck (ESlice)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)

variable {env : Env} {M X : MachineState}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The heap's objects kept -/

/-- A live word kept by `HeapKept`. -/
theorem s3_word {b : Word} (hH : HeapKept env M X) (hl : env.Live M b 8) : X.getMem b = M.getMem b :=
  hH.2 b (by unfold Env.Live at hl; omega)

/-- **A live column claim kept** by `HeapKept`. -/
theorem ccAt_keep (hH : HeapKept env M X) {a : Word} {c : ColumnClaim} (h : ColumnClaimAt env M a c)
    (hl : env.Live M a Layouts.ColumnClaim.byteSize) : ColumnClaimAt env X a c := by
  obtain ⟨h1, h2, ⟨cap, hv⟩, h4, h5⟩ := h
  simp only [Layouts.ColumnClaim.byteSize] at hl
  have l0 : env.Live M (a + BitVec.ofNat 64 Layouts.ColumnClaim.point) 24 := live_sub hl (by decide)
  have l24 : env.Live M (a + BitVec.ofNat 64 Layouts.ColumnClaim.column) 8 := live_sub hl (by decide)
  have l32 : env.Live M (a + BitVec.ofNat 64 Layouts.ColumnClaim.value) 16 := live_sub hl (by decide)
  have hv' := hv.keep (by unfold Env.Live at l0; have := (env.next M).isLt; simp only [Layouts.Vec.byteSize]; omega)
    (hH.keeps l0) fun he => keepEList hH he (by rw [List.length_map]; exact h4)
  have ep := hv'.ptr_eq
  refine ⟨by rw [s3_word hH l24]; exact h1, h2, ⟨cap, by rw [ep]; exact hv'⟩, by rw [ep]; exact hH.live h4,
    h5.keep (by unfold Env.Live at l32; have := (env.next M).isLt; simp only [Layouts.E.byteSize]; omega)
      (hH.keeps l32)⟩

/-- **A live `E` slice kept** by `HeapKept`. -/
theorem eSlice_keep (hH : HeapKept env M X) {p n : Word} {xs : List E} (h : ESlice env M p n xs) :
    ESlice env X p n xs :=
  ⟨⟨h.1.1, keepEList hH h.1.2 (by rw [List.length_map]; exact h.2)⟩, hH.live h.2⟩

/-- **Live column claims kept** by `HeapKept`. -/
theorem cCs_keep (hH : HeapKept env M X) {q n : Word} {cs : List ColumnClaim} (h : CCs env M q n cs) :
    CCs env X q n cs :=
  ⟨⟨h.1.1, fun k hk => ccAt_keep hH (h.1.2 k hk) (ArrayAt.live_elem h.2 hk)⟩, hH.live h.2⟩

/-- **Live forms' vectors kept** by `HeapKept`. -/
theorem forms_keep (hH : HeapKept env M X) {q n : Word} {fs : List (List Form)}
    (h : SliceArgs (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M q n fs)
    (hl : env.Live M q (Layouts.Vec.byteSize * fs.length)) :
    SliceArgs (ArrayAt Layouts.Vec.byteSize (FormsAt env)) X q n fs :=
  ⟨h.1, fun k hk => S2P.formsAt_keep hH (h.2 k hk) (ArrayAt.live_elem hl hk)⟩

/-- **The `Layout` at `sp + 0x200` kept** by an agreeing memory keeping its 192 bytes, its bytecode's header owned. -/
theorem layKeep {bc : Model.BytecodeRust} {top q : Word} {l : Model.LayoutRust}
    (h : BuiltLayoutAt env M (lay top) l bc) (hA : Agree env top M X) (hk : S2P.FK top M X 752 560)
    (hlim : 1264 ≤ top.toNat) (hq : M.getMem (lay top + 144#64) = q) (hqa : q.toNat % 8 = 0)
    (hqo : env.Owned M top q Layouts.Bytecode.byteSize) : BuiltLayoutAt env X (lay top) l bc := by
  have e : (lay top).toNat = top.toNat - 752 := by tn
  refine S2P.builtLayoutAt_agree h hA (fun c h1 h2 => hk _ ?_ ?_) hq hqa hqo <;>
    rw [toNat_add_ofNat (by omega), e] <;> omega

/-! ## `G3` -/

/-- **What `S3` carries from its stores on**: the ghosts (`FrF`), the bus result's claims (pointer `sp + 0x90`,
    count `sp + 0x70`), point (pointer `p`, length `sp + 0x88`), totals (`t`, `n`) and forms (pointer `sp + 0x78`,
    count `sp + 0x80`), every buffer live. -/
def G3 (env : Env) (bc : Model.BytecodeRust) (top : Word) (M : MachineState) (g : Gh) (bus : Model.BusResultRust)
    (p t n : Word) : Prop :=
  FrF env bc top M g ∧
    CCs env M (M.getMem (top + 18446744073709550496#64)) (M.getMem (top + 18446744073709550464#64)) bus.claims ∧
    ESlice env M p (M.getMem (top + 18446744073709550488#64)) bus.point ∧ ESlice env M t n bus.totals ∧
    SliceArgs (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M (M.getMem (top + 18446744073709550472#64))
      (M.getMem (top + 18446744073709550480#64)) bus.forms ∧
    env.Live M (M.getMem (top + 18446744073709550472#64)) (Layouts.Vec.byteSize * bus.forms.length)

/-- The root's 32 bytes at `sp + 0x380` kept. -/
abbrev RootK (top : Word) (M X : MachineState) : Prop := S2P.FK top M X 368 336

/-- **`G3` kept** by an agreeing memory keeping `S3`'s frame words, the `Layout` and the root, the bytecode's
    header (`q`, the `Layout`'s word at `+ 144`) owned at `top`. -/
theorem G3.keep {bc : Model.BytecodeRust} {top q p t n : Word} {g : Gh} {bus : Model.BusResultRust}
    (h : G3 env bc top M g bus p t n) (hA : Agree env top M X) (hlim : 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hs : ∀ b : Word, FrameW top b → X.getMem b = M.getMem b) (hr : RootK top M X)
    (hq : M.getMem (lay top + 144#64) = q) (hqa : q.toNat % 8 = 0)
    (hqo : env.Owned M top q Layouts.Bytecode.byteSize) : G3 env bc top X g bus p t n := by
  have hH : HeapKept env M X := ⟨hA.next, hA.below⟩
  have w : ∀ d : Nat, 1112 < d → d ≤ 1200 → X.getMem (top + BitVec.ofNat 64 (2 ^ 64 - d)) =
      M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - d)) := fun d h1 h2 =>
    hs _ (.inl ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega,
      by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩)
  have k90 := w 1120 (by omega) (by omega)
  have k70 := w 1152 (by omega) (by omega)
  have k88 := w 1128 (by omega) (by omega)
  have k78 := w 1144 (by omega) (by omega)
  have k80 := w 1136 (by omega) (by omega)
  have k68 := w 1160 (by omega) (by omega)
  have k58 := w 1176 (by omega) (by omega)
  have k60 := w 1168 (by omega) (by omega)
  have k48 := w 1192 (by omega) (by omega)
  have k40 := w 1200 (by omega) (by omega)
  simp only [Nat.reducePow, Nat.reduceSub] at k90 k70 k88 k78 k80 k68 k58 k60 k48 k40
  obtain ⟨⟨hL, hR, h68, hO, h48, h40⟩, hC, hP, hT, hF, hFl⟩ := h
  refine ⟨⟨layKeep hL hA (fun b h1 h2 => hs b (.inr ⟨h1, h2⟩)) hlim hq hqa hqo,
    S2P.root_keep hR hr hlim hal, by rw [k68]; exact h68, by rw [k58, k60]; exact eSlice_keep hH hO,
    by rw [k48]; exact h48, by rw [k40]; exact h40⟩, by rw [k90, k70]; exact cCs_keep hH hC,
    by rw [k88]; exact eSlice_keep hH hP, eSlice_keep hH hT, by rw [k78, k80]; exact forms_keep hH hF hFl,
    by rw [k78]; exact hH.live hFl⟩

/-! ## `S3`'s stores -/

/-- **Stores at frame words `top + c` outside `[top - lo, top - hi)`** keep that range. -/
theorem stores_keep {top : Word} {lo hi : Nat} (hlim : 1264 ≤ top.toNat) :
    ∀ {X : MachineState} (cs vs : List Word), (∀ c ∈ cs, 2 ^ 64 - c.toNat ≤ 1264 ∧
        (lo < 2 ^ 64 - c.toNat ∨ 2 ^ 64 - c.toNat ≤ hi)) →
      ∀ b : Word, top.toNat ≤ b.toNat + lo → b.toNat + hi < top.toNat →
        (stores X top (cs.zip vs)).getMem b = X.getMem b
  | _, [], _, _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _, _ => rfl
  | X, c :: cs, v :: vs, hl, b, h1, h2 => by
    have hc := hl c (List.mem_cons_self ..)
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
      have := c.isLt; rw [BitVec.toNat_add]; omega
    show (stores (X.setMem (top + c) v) top (cs.zip vs)).getMem b = X.getMem b
    rw [stores_keep hlim cs vs (fun p hp => hl p (List.mem_cons_of_mem _ hp)) b h1 h2]
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- A vector's pointer and length words. -/
theorem vec_words {α : Type} {El : MachineState → Word → List α → Prop} {a ptr : Word} {cap : Nat} {xs : List α}
    (hv : VecAt El M a ptr cap xs) : M.getMem (a + 8#64) = ptr ∧ M.getMem (a + 16#64) = BitVec.ofNat 64 xs.length :=
  ⟨hv.ptr_eq, hv.len_eq⟩

/-- **`G3` from `verify_bus_balance`'s result** at the slot of `M`, in a memory `X` agreeing with it, keeping the
    `Layout` and the root, with `S3`'s stores' words: the result's, and `FrR`'s registers. -/
theorem g3_intro {bc : Model.BytecodeRust} {top q : Word} {R : Reg → Word} {g : Gh} {bus : Model.BusResultRust}
    (hR : ResultBusResultAt env M (slot top) (some bus)) (hF : FrR env bc top R M g) (hA : Agree env top M X)
    (hlim : 1264 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hl : S2P.FK top M X 752 560) (hr : RootK top M X)
    (hq : M.getMem (lay top + 144#64) = q) (hqa : q.toNat % 8 = 0)
    (hqo : env.Owned M top q Layouts.Bytecode.byteSize)
    (e90 : X.getMem (top + 18446744073709550496#64) = M.getMem (top + 18446744073709551064#64))
    (e70 : X.getMem (top + 18446744073709550464#64) = M.getMem (top + 18446744073709551072#64))
    (e88 : X.getMem (top + 18446744073709550488#64) = M.getMem (top + 18446744073709551120#64))
    (e78 : X.getMem (top + 18446744073709550472#64) = M.getMem (top + 18446744073709551136#64))
    (e80 : X.getMem (top + 18446744073709550480#64) = M.getMem (top + 18446744073709551144#64))
    (e68 : X.getMem (top + 18446744073709550456#64) = R .x18)
    (e58 : X.getMem (top + 18446744073709550440#64) = R .x21)
    (e60 : X.getMem (top + 18446744073709550448#64) = R .x20)
    (e48 : X.getMem (top + 18446744073709550424#64) = R .x27)
    (e40 : X.getMem (top + 18446744073709550416#64) = R .x25) :
    G3 env bc top X g bus (M.getMem (top + 18446744073709551112#64)) (M.getMem (top + 18446744073709551160#64))
      (M.getMem (top + 18446744073709551168#64)) := by
  have hH : HeapKept env M X := ⟨hA.next, hA.below⟩
  obtain ⟨hL, hD, h18, hO, h27, h25⟩ := hF
  obtain ⟨-, ⟨⟨pc, cc, hvc, hlc⟩, -, ⟨pp, cp, hvp, hlp⟩, ⟨pf, cf, hvf, hlf⟩, ⟨pt, ct, hvt, hlt⟩⟩⟩ := hR
  have wc := vec_words hvc
  have wp := vec_words hvp
  have wf := vec_words hvf
  have wt := vec_words hvt
  simp only [Layouts.ResultBusResult.Ok.f0, Layouts.BusResult.claims, Layouts.BusResult.point,
    Layouts.BusResult.forms, Layouts.BusResult.totals, BitVec.add_assoc, BitVec.reduceAdd,
    BitVec.add_zero] at wc wp wf wt
  refine ⟨⟨layKeep hL hA hl hlim hq hqa hqo, S2P.root_keep hD hr hlim hal, by rw [e68]; exact h18,
    by rw [e58, e60]; exact eSlice_keep hH hO, by rw [e48]; exact h27, by rw [e40]; exact h25⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e90, e70, wc.1, wc.2, List.length_map] at *
    exact cCs_keep hH ⟨⟨rfl, hvc.elems⟩, hlc⟩
  · rw [e88, wp.1, wp.2]
    exact eSlice_keep hH ⟨⟨by rw [List.length_map], hvp.elems⟩, by rw [List.length_map] at hlp; exact hlp⟩
  · rw [wt.1, wt.2]
    exact eSlice_keep hH ⟨⟨by rw [List.length_map], hvt.elems⟩, by rw [List.length_map] at hlt; exact hlt⟩
  · rw [e78, e80, wf.1, wf.2]
    exact forms_keep hH ⟨rfl, hvf.elems⟩ hlf
  · rw [e78, wf.1]; exact hH.live hlf

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.g3_intro' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.g3_intro
