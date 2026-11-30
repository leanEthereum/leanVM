/-
  Rv64mc.Proof.WalkB.S8

  `walk`'s part `S8B` (template labels 661 to 664) with no abort accepted: from `I661B`, `extend_desugared` (64) of
  the stack claims (`sp + 0x458`) by the column claims' iterator (`sp + 0x2c0`), to `I665B`. The call goes through
  `sealedB`, `WalkT.sealed` over the no-abort contract (`BoolB3b2.extendStackWeightsW`'s statement): its
  precondition `ExtendDesugaredB.PreB` is `WalkT.preW_at`'s `PreW`, the claims `ClaimsOk` (`ItFit`), the placements
  `PlAway` (`I661B`'s `Away`, the iterator's layout being the frame's) and `Fits edBudget` (`cS8_ok`: at most `160`
  claims, one stack claim, `stack_log ≤ 30` from `LayS`); its postcondition adds to `WalkT.CallPost` the length
  bound, `SC` kept and `NEXT` within `cS8` (`CallPostB`).

  The call writes of the frame only the stack claims' header (`Hdr`), and keeps the heap below `NEXT`: so the
  transcript's ground state and its stream (`tb_keep`), the out-of-domain point's length and the `Layout`
  (`builtLayoutAt_keep`, reusable at any such memory, and `layM_keep`) are kept.

  `s8X` is the same part ending at `I665X`, `I665B` with the `Layout` stated at `I665`'s `M0` (here `I661B`'s state),
  which `S9` needs (`WalkB.S9`): `I665B`'s `LayM` at the state itself does not place the `Layout`'s objects apart
  from the stack claims' buffer, which `S9` writes when it has room.

  ## Main definitions

  * `CallPostB`, `I665X`

  ## Main results

  * `live_word`, `formsAt_keepH`, `builtLayoutAt_keep`, `tb_keep`, `layM_keep`, `sealedB`, `fin665B`, `s8B`,
    `fin665X`, `s8X`
-/

import Rv64mc.Proof.WalkB.Defs
import Rv64mc.Proof.WalkT.S8
import Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay
import Rv64mc.Proof.Layout.AddScaledVals

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr fw Hdr BaseM CallPre CallPost preW_at elems_at one_lt scl_of G
  I661 I665 X192)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Runtime.ExtendDesugaredB (PostB edBudget nClaims stackLog nOf SC)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

/-! ## The `Layout` kept -/

/-- The word at `e + j` of an object of `n` bytes `Live` in `M`, kept by a memory with `M`'s heap. -/
theorem live_word {M X : MachineState} {e : Word} {n j : Nat} (hK : HeapKept env M X) (hl : env.Live M e n)
    (hj : j + 8 ≤ n) : X.getMem (e + BitVec.ofNat 64 j) = M.getMem (e + BitVec.ofNat 64 j) := by
  unfold Env.Live at hl
  have := (env.next M).isLt
  exact hK.2 _ (by rw [toNat_add_ofNat (by omega)]; omega)

/-- The `n` bytes at `a + o` of a `Layout` whose `192` bytes are kept. -/
theorem lay_keeps {M X : MachineState} {a : Word} (ha : a.toNat + 192 < 2 ^ 64) (hk : Keeps M X a 192)
    {o n : Nat} (hon : o + n ≤ 192) : Keeps M X (a + BitVec.ofNat 64 o) n :=
  hk.mono (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)

/-- The word at `a + o` of a `Layout` whose `192` bytes are kept. -/
theorem lay_word {M X : MachineState} {a : Word} (ha : a.toNat + 192 < 2 ^ 64) (hk : Keeps M X a 192)
    {o : Nat} (ho : o + 8 ≤ 192) : X.getMem (a + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o) :=
  hk _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩

/-- **A `Vec<Form>` kept** by a memory with the heap's words, `NEXT` no lower, its header `Live`. -/
theorem formsAt_keepH {M X : MachineState} {a : Word} {fs : List LeanVM.Protocol.Verifier.Form}
    (hK : HeapKept env M X) (h : Spec.Bus.FormsAt env M a fs) (ha : env.Live M a Layouts.Vec.byteSize) :
    Spec.Bus.FormsAt env X a fs := by
  refine LiveVecAt.keep hK h ha fun ptr hl he k hk' => ?_
  have hle := ArrayAt.live_elem hl hk'
  exact Layout.AddScaledVals.formIn_mono (Layout.FormInKeep.formIn_keep (he k hk')
    (fun j hj => live_word hK hle (by simp only [Layouts.Form.byteSize]; omega)) fun b _ hb => hK.2 b hb) hK.1

/-- A `Table` kept. -/
theorem tableAt_keep {M X : MachineState} {e : Word} {t : Model.TableRust} (hK : HeapKept env M X)
    (h : Spec.Bus.TableAt env M e t) (hl : env.Live M e Layouts.Table.byteSize) : Spec.Bus.TableAt env X e t :=
  ⟨(live_word hK hl (by decide)).trans h.1, h.2.1,
    LiveVecAt.keep hK h.2.2 (live_sub hl (by decide)) fun _ hl' he => keepEList hK he hl'⟩

/-- A `BusBlock` kept. -/
theorem busBlockAt_keep {M X : MachineState} {e : Word} {b : LeanVM.Protocol.Verifier.BusBlock}
    (hK : HeapKept env M X) (h : Spec.Bus.BusBlockAt env M e b) (hl : env.Live M e Layouts.BusBlock.byteSize) :
    Spec.Bus.BusBlockAt env X e b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨formsAt_keepH hK h1 (live_sub hl (by decide)), (live_word hK hl (by decide)).trans h2, h3,
    (live_word hK hl (by decide)).trans h4, h5, (live_word hK hl (by decide)).trans h6, h7⟩

/-- An `Option<Placement>` kept. -/
theorem optPl_keep {M X : MachineState} {e : Word} {o : Option Model.PlacementRust} (hK : HeapKept env M X)
    (h : Spec.Layout.OptPlacementAt M e o) (hl : env.Live M e Layouts.OptionPlacement.byteSize) :
    Spec.Layout.OptPlacementAt X e o := by
  cases o with
  | none =>
    simp only [Spec.Layout.OptPlacementAt] at h ⊢
    exact (live_word hK hl (by decide)).trans h
  | some q =>
    simp only [Spec.Layout.OptPlacementAt] at h ⊢
    exact ⟨(live_word hK hl (by decide)).trans h.1, (live_word hK hl (by decide)).trans h.2.1,
      (live_word hK hl (by decide)).trans h.2.2⟩

/-- **A Model `Layout` kept** (`BuiltLayoutAt`) by a memory with the heap's words below `NEXT`, `NEXT` no lower, the
    `Layout`'s `192` bytes and its bytecode's `64`-byte header. -/
theorem builtLayoutAt_keep {M X : MachineState} {a : Word} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (h : BuiltLayoutAt env M a l bc) (hK : HeapKept env M X) (ha : a.toNat + 192 < 2 ^ 64)
    (hk : Keeps M X a 192)
    (hb8 : (M.getMem (a + BitVec.ofNat 64 Layouts.Layout.bytecode)).toNat % 8 = 0)
    (hb64 : (M.getMem (a + BitVec.ofNat 64 Layouts.Layout.bytecode)).toNat + 64 < 2 ^ 64)
    (hbk : Keeps M X (M.getMem (a + BitVec.ofNat 64 Layouts.Layout.bytecode)) 64) :
    BuiltLayoutAt env X a l bc := by
  obtain ⟨⟨lm, lmlt, lb, lblt, tb, pu, pl, co, bcd⟩, plc, sl, hts, ks, kd⟩ := h
  have hdr : ∀ {o : Nat}, o + 24 ≤ 192 → (a + BitVec.ofNat 64 o).toNat + Layouts.Vec.byteSize < 2 ^ 64 :=
    fun ho => by rw [toNat_add_ofNat (by omega)]; simp only [Layouts.Vec.byteSize]; omega
  have blocks : ∀ {o : Nat} {bs : List LeanVM.Protocol.Verifier.BusBlock}, o + 24 ≤ 192 →
      Spec.Bus.BlocksAt env M (a + BitVec.ofNat 64 o) bs → Spec.Bus.BlocksAt env X (a + BitVec.ofNat 64 o) bs :=
    fun ho hb => LiveVecAt.keep' hK hb (hdr ho)
      (lay_keeps ha hk ho) fun _ hl hA k hk' => busBlockAt_keep hK (hA k hk') (ArrayAt.live_elem hl hk')
  refine ⟨⟨(lay_word ha hk (by decide)).trans lm, lmlt, (lay_word ha hk (by decide)).trans lb, lblt, ?_,
    blocks (by decide) pu, blocks (by decide) pl, blocks (by decide) co, ?_⟩, ?_,
    (lay_word ha hk (by decide)).trans sl, ?_, (lay_word ha hk (by decide)).trans ks,
    (lay_word ha hk (by decide)).trans kd⟩
  · exact LiveVecAt.keep' hK tb (hdr (by decide))
      (lay_keeps ha hk (by decide)) fun _ hl hA k hk' => tableAt_keep hK (hA k hk') (ArrayAt.live_elem hl hk')
  · rw [lay_word ha hk (by decide)]
    exact Layout.BuildLayoutF.bytecodeAt_keep bcd hb8 hb64 hK.1 fun x hx => hx.elim (hK.2 x) (hbk x)
  · exact LiveVecAt.keep' hK plc (hdr (by decide))
      (lay_keeps ha hk (by decide)) fun _ hl hA k hk' => optPl_keep hK (hA k hk') (ArrayAt.live_elem hl hk')
  · exact LiveVecAt.keep' hK hts (hdr (by decide))
      (lay_keeps ha hk (by decide)) fun _ hl hw => keepWords hK hw (by rw [List.length_map]; exact hl)

/-! ## What a call writing only the stack claims' header keeps -/

/-- The stack claims' header lies in `[top - 152, top - 128)`. -/
theorem not_hdr {top b : Word} (hlim : 1264 ≤ top.toNat)
    (hb : b.toNat < top.toNat - 152 ∨ top.toNat - 128 ≤ b.toNat) : ¬ Hdr top b := fun h => by
  unfold Hdr InRange at h
  rw [fw (k := 152) (by omega) rfl] at h
  omega

/-- **An object the entry owns, kept**: below the entry's `NEXT` or at or above `top`. -/
theorem keeps_owned {top a : Word} {n : Nat} {m M X : MachineState} (hlim : 1264 ≤ top.toNat)
    (hO : env.Owned m top a n) (hnm : (env.next m).toNat ≤ (env.next M).toNat) (hK : HeapKept env M X)
    (hab : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → X.getMem b = M.getMem b) : Keeps M X a n :=
  fun b hb => by
    unfold InRange at hb
    rcases hO.1 with h | h
    · exact hK.2 b (by omega)
    · exact hab b (by omega) (not_hdr hlim (.inr (by omega)))

/-- **`TB` kept** by a call writing of `walk`'s frame only the stack claims' header, the heap kept below `NEXT`:
    the transcript's ground state, its proof's stream. -/
theorem tb_keep {top : Word} {regs : Reg → Word} {m M X : MachineState} {c c' : Nat}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m)
    (h328 : M.getMem (tr top + 328#64) = regs .x13) (hnm : (env.next m).toNat ≤ (env.next M).toNat)
    (hK : HeapKept env M X)
    (hab : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → X.getMem b = M.getMem b)
    (hT : TB env top m c M) (hn : (env.next X).toNat ≤ (env.next m).toNat + c') : TB env top m c' X := by
  have h12 : 1264 ≤ top.toNat := by omega
  obtain ⟨hG, hS, -⟩ := hT
  have etr : (tr top).toNat = top.toNat - 1112 := fw (by omega) rfl
  have e328 : (tr top + 328#64).toNat = top.toNat - 784 := by
    rw [toNat_add_ofNat (by have := top.isLt; omega), etr]; omega
  have hpk := keeps_owned h12 hC.pO hnm hK hab
  have hpO := hC.pO.2
  simp only [Layouts.Proof.byteSize] at hpk hpO
  have kp : ∀ j : Nat, j + 8 ≤ 48 →
      X.getMem (regs .x13 + BitVec.ofNat 64 j) = M.getMem (regs .x13 + BitVec.ofNat 64 j) := fun j hj =>
    hpk _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
  refine ⟨?_, ?_, hn⟩
  · show X.getMem (tr top) = 0#64
    rw [hab _ (by rw [etr]; omega) (not_hdr h12 (.inl (by rw [etr]; omega)))]
    exact hG
  · unfold StreamPlaced at hS ⊢
    rw [hab (tr top + 328#64) (by rw [e328]; omega) (not_hdr h12 (.inl (by rw [e328]; omega))), h328]
    rw [h328] at hS
    rw [kp 16 (by decide), kp 8 (by decide)]
    rcases hS with h | h
    · exact .inl h
    · right
      unfold Placed at h ⊢
      have := hK.1
      omega

/-- **`LayM` kept** by a call writing of `walk`'s frame only the stack claims' header, the heap kept below `NEXT`,
    the `Layout`'s bytecode the argument's. -/
theorem layM_keep {top : Word} {regs : Reg → Word} {m M X : MachineState} {P Q : Model.LayoutRust → Prop}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m)
    (hbc : M.getMem (lay top + 144#64) = regs .x11) (hnm : (env.next m).toNat ≤ (env.next M).toNat)
    (hK : HeapKept env M X)
    (hab : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → X.getMem b = M.getMem b)
    (h : LayM env M (lay top) P) (hPQ : ∀ l, P l → Q l) : LayM env X (lay top) Q := by
  have h12 : 1264 ≤ top.toNat := by omega
  have ea : (lay top).toNat = top.toNat - 752 := fw (by omega) rfl
  obtain ⟨l, bc, hB, hOk, hR, hP⟩ := h
  have hb := hC.bc
  have hbo := hb.2.2.1.2
  simp only [Layouts.Bytecode.byteSize] at hbo
  refine ⟨l, bc, builtLayoutAt_keep hB hK (by rw [ea]; omega) (fun b hb => ?_) ?_ ?_ ?_, hOk, hR, hPQ l hP⟩
  · unfold InRange at hb
    rw [ea] at hb
    exact hab b (by omega) (not_hdr h12 (.inl (by omega)))
  · show (M.getMem (lay top + 144#64)).toNat % 8 = 0
    rw [hbc]; exact hb.2.1
  · show (M.getMem (lay top + 144#64)).toNat + 64 < 2 ^ 64
    rw [hbc]; exact hbo
  · show Keeps M X (M.getMem (lay top + 144#64)) 64
    rw [hbc]; exact keeps_owned h12 hb.2.2.1 hnm hK hab

/-! ## The call -/

/-- What `I665B` needs of `extend_desugared`'s return from `M1` besides `WalkT.CallPost`: at most `161` stack claims,
    `SC` at the layout's `stack_log` kept, `NEXT` within `cS8`. -/
@[irreducible] def CallPostB (env : Env) (top : Word) (M1 : MachineState) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (M' : MachineState) : Prop :=
  CallPost env top M1 regs m r' M' ∧ (vecLen M' (scl top)).toNat ≤ 161 ∧
    (SC (nOf (lay top) M1) (scl top) M1 → SC (nOf (lay top) M1) (scl top) M') ∧
    (env.next M').toNat ≤ (env.next M1).toNat + cS8

/-- **`extend_desugared`'s no-abort contract at the one call**, from `I661`'s memory `M1`, its claims `ItFit`, the
    placements away from the stack claims, the heap holding `cS8`: `CallPre` to `CallPostB`, writing only the stack
    claims' header. -/
theorem sealedB {p : Lprog (Op Reg) Reg} {j needE : Nat} {ret top : Word} {regs R : Reg → Word}
    {m M1 : MachineState}
    (hext : HoldsT env p j needE (Runtime.ExtendDesugaredB.PreB env)
      (fun regs m r' m' => PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + edBudget regs m)
      Runtime.ExtendDesugaredT.Out)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0)
    (hI : I661 env ret top regs m R M1) (hIt : ItFit top M1)
    (hAw : Runtime.ExtendDesugaredT.Away M1 (scl top) (M1.getMem (lay top + 104#64))
      (24 * (M1.getMem (lay top + 112#64)).toNat))
    (hfit : (env.next M1).toNat + cS8 ≤ env.heapEnd.toNat) :
    HoldsT env p j needE (CallPre top M1) (CallPostB env top M1) (fun _ _ b => Hdr top b) := by
  have e16 : top + 18446744073709551056#64 + 16#64 = top + 18446744073709551072#64 := by
    rw [BitVec.add_assoc]; rfl
  have e168 : lay top + 168#64 = top + 18446744073709551032#64 := by rw [BitVec.add_assoc]; rfl
  have hsl : (M1.getMem (lay top + 168#64)).toNat ≤ 30 := by rw [e168]; exact hI.2.1.2.2
  obtain ⟨-, -, -, hq2, -⟩ := hI.2.2.2.2.choose_spec.choose_spec.choose_spec
  have hlen1 : vecLen M1 (scl top) = 1#64 := hI.2.2.2.1.2.2.1
  have hbud : ∀ r : Reg → Word, r .x10 = scl top → r .x11 = slot top → nClaims r M1 ≤ 160 ∧
      edBudget r M1 ≤ cS8 ∧ stackLog r M1 = nOf (lay top) M1 := fun r e10 e11 => by
    have hK : nClaims r M1 ≤ 160 := by unfold nClaims; rw [e11]; exact hIt.1
    have hs : stackLog r M1 = nOf (lay top) M1 := by unfold stackLog; rw [e11, e16, hq2]
    have hL : (vecLen M1 (r .x10)).toNat ≤ 1 := by rw [e10, hlen1]; decide
    have hn : stackLog r M1 ≤ 30 := by rw [hs]; exact hsl
    exact ⟨hK, cS8_ok hK hL hn, hs⟩
  refine Isa.TContract.mono hext (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' M'' hp hq => ?_) (fun _ _ _ _ _ _ _ h => h)
  · unfold CallPre at hcp
    obtain ⟨e2, e10, e11, eM⟩ := hcp
    subst eM
    obtain ⟨-, hb, -⟩ := hbud r e10 e11
    refine ⟨preW_at hlim htop hal hI e2 e10 e11, ?_, ?_, ?_⟩
    · unfold Runtime.ExtendDesugaredB.ClaimsOk; rw [e11]; exact hIt.2
    · unfold Runtime.ExtendDesugaredB.PlAway; rw [e10, e11, e16, hq2]; exact hAw
    · unfold Fits; exact le_trans (Nat.add_le_add_left hb _) hfit
  · obtain ⟨⟨⟨-, he2⟩, -, -, -, hcp, -⟩, -⟩ := hp
    unfold CallPre at hcp
    obtain ⟨e2, e10, e11, eM⟩ := hcp
    subst M'
    obtain ⟨hK, hb, hs⟩ := hbud r e10 e11
    obtain ⟨⟨hab, hfr, hst, ⟨⟨⟨hV', hbuf⟩, hl, hk, hel⟩, hlen', hsc⟩, hnx'⟩, hc⟩ := hq
    have hE0 := elems_at hI
    obtain ⟨-, -, -, ⟨hV, hcap, hlen, -⟩, -⟩ := hI
    have hpb := one_lt hV hcap
    rw [e2, e10] at hel
    rw [e10] at hl hk hV' hbuf hlen' hsc
    rw [hs] at hsc
    rw [hlen] at hl hk hlen'
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.mul_one] at hl hk hlen'
    have et : top' = sp top := he2.symm.trans e2
    subst et
    refine ⟨⟨hab, ⟨hfr.1, hfr.2.1, fun a ha => ?_⟩, hst, ?_⟩, hc⟩
    · by_cases hin : (vecPtr M1 (top + 18446744073709551464#64)).toNat ≤ a.toNat ∧
          a.toNat < (vecPtr M1 (top + 18446744073709551464#64)).toNat + 80
      · exact hk a hin.1 hin.2
      · refine hfr.2.2 a fun hw => ha ?_
        rcases hw with hw | hw | hw | hw
        · exact .inl hw
        · exact .inr (.inl hw)
        · exact .inr (.inr (.inl hw))
        · unfold Runtime.ExtendDesugaredT.Out at hw
          rw [e10] at hw
          rcases hw with hw | hw
          · exact .inr (.inr (.inr hw))
          · rw [hcap] at hw; unfold InRange at hw; simp at hw; omega
    · unfold CallPostB CallPost
      refine ⟨⟨hV', fun hlt => ?_, hel hE0⟩, ?_, hsc, le_trans hnx' (Nat.add_le_add_left hb _)⟩
      swap
      · show (vecLen M'' (top + 18446744073709551464#64)).toNat ≤ 161
        omega
      rcases hbuf with ⟨-, hc'⟩ | h
      · have hl' := hl
        rw [Runtime.VecHdrT.vecLen_eq] at hl'
        rw [hc', hcap] at hlt; simp at hlt; omega
      · exact h

/-! ## The part -/

/-- **`I665B`'s facts beyond `I665`** after the call from `I661B`'s memory `M`: `TB` within `k8`, `LayM` with
    `OodW`, `SC` and at most `161` stack claims. -/
theorem fin665B {ret top : Word} {regs R r0 r' : Reg → Word} {m M X m0 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hC : Ctx env top regs m)
    (hI : I661B env ret top regs m R M) (hf : env.Frame (sp top) (Hdr top) M X)
    (hP : CallPostB env top M r0 m0 r' X) :
    TB env top m k8 X ∧ LayM env X (lay top) fun l => OodW top X l ∧ SC l.stackLog (scl top) X ∧
      (vecLen X (scl top)).toNat ≤ 161 := by
  have h12 : 1264 ≤ top.toNat := by omega
  obtain ⟨hI0, hTB, hLM⟩ := hI
  have hB : BaseM env ret top regs m M := hI0.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have hK : HeapKept env M X := HeapKept.of_frame hf hnx fun b hb => by
    unfold Hdr InRange at hb; rw [fw (k := 152) (by omega) rfl] at hb; omega
  have hab : ∀ b : Word, top.toNat - 1264 ≤ b.toNat → ¬ Hdr top b → X.getMem b = M.getMem b := fun b h1 h2 =>
    hf.getMem_above (by rw [esp]; omega) (by rw [esp]; exact h1) h2
  unfold CallPostB at hP
  obtain ⟨-, hlen, hsc, hnx'⟩ := hP
  obtain ⟨lm, hLW⟩ := hI0.2.1.1
  have hbc : M.getMem (lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  have e60 : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := fw (by omega) rfl
  refine ⟨tb_keep hlim hC hB.2.2.2 hnm hK hab hTB (le_trans hnx' ?_), ?_⟩
  · have e8 : k8 = k7 + cS8 := rfl
    rw [e8, ← Nat.add_assoc]
    exact Nat.add_le_add_right hTB.2.2 _
  obtain ⟨l, bc, hBL, hOk, hR, hO, -, hSC, -⟩ := hLM
  have hn : nOf (lay top) M = l.stackLog := by
    unfold nOf
    rw [show lay top + 168#64 = lay top + BitVec.ofNat 64 Layouts.Layout.stack_log from rfl, hBL.stackLog,
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hOk.ok.stackLog.2; omega)
  rw [hn] at hsc
  refine layM_keep (P := fun l => OodW top M l ∧ SC l.stackLog (scl top) X) hlim hC hbc hnm hK hab
    ⟨l, bc, hBL, hOk, hR, hO, hsc hSC⟩ fun l' ⟨hO', hS'⟩ => ⟨?_, hS', hlen⟩
  unfold OodW at hO' ⊢
  rw [hab _ (by rw [e60]; omega) (not_hdr h12 (.inl (by rw [e60]; omega)))]
  exact hO'

/-- **`S8B`**: `extend_desugared` of the stack claims with no abort, to `I665B` with `M0` the state at `I661B`. -/
theorem s8B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 1264 + needE ≤ need)
    (hext : HoldsT env p L.extendDesugaredFilterMapH564fde45.idx needE (Runtime.ExtendDesugaredB.PreB env)
      (fun regs m r' m' => PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + edBudget regs m)
      Runtime.ExtendDesugaredT.Out) : S8B env p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g665 : Goes env p i Q ret top rest regs m 1330 I665B := houts (1330, I665B) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hfit : (env.next M).toNat + cS8 ≤ env.heapEnd.toNat := by
    have h1 := hI.2.1.2.2
    have h2 := hCB.fit
    have ew : wB = k7 + cS8 + cS9 + cP66 := rfl
    rw [ew] at h2
    linarith
  obtain ⟨-, -, -, -, -, -, hIt, -, hAw⟩ := hI.2.2
  have hs := sealedB hext hlim htop hal hI.1 hIt hAw hfit
  have hG : G env ret top regs m M := ⟨hI.1.1.2.2.1, hI.1.1.2.2.2, hI.1.2.1, hI.1.2.2.1⟩
  have hIB := hI
  obtain ⟨⟨⟨hR, h8, hB, -⟩, -⟩, -⟩ := hI
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  replace hG := fun (_ : True) => hG
  replace hC := fun (_ : True) => hC
  replace hIB := fun (_ : True) => hIB
  clear hR houts hB hfit hCB hIt hAw
  rv_introT hR'
  rv_symT hp stop [1330] with [hL, hlim] using [hs]
  · unfold CallPre; exact ⟨rfl, rfl, rfl, rfl⟩
  · have hG1 := G.keep hlim (hC trivial) (hG trivial) hret1_14 hret1_17 hret1_15
    have hfin := fin665B hlim (hC trivial) (hIB trivial) hret1_14 hret1_16
    unfold CallPostB CallPost at hret1_16
    obtain ⟨⟨hV', hfr', hel⟩, -⟩ := hret1_16
    obtain ⟨hB1, hP1, hL1, hW31⟩ := hG1
    exact g665 _ _
      ⟨⟨⟨rfl, h8, hB1, hP1⟩, hL1, hW31, hV', scl_of hV' hel, M, hG trivial, hret1_14, hfr'⟩, hfin⟩

/-! ## A stronger end cut for `S9` -/

/-- **`I665B` with the `Layout` at `I665`'s `M0`** (pc 1330): `I665`, `TB` within `k8`, and a memory `M0` where `G`
    holds, that `M` changes only in the stack claims' header, the stack below `sp` and what was allocated since,
    with the stack claims' buffer allocated since `M0` when it has room, and where the `Layout` is a Model layout
    whose `stack_log` the stack claims fit in `M`, with `OodW` in `M` and at most `161` stack claims. `S9`'s stores
    into a buffer with room lie above `M0`'s `NEXT`, so they keep `M0`'s `Layout`; `I665B`'s `LayM` at `M` alone
    does not place the `Layout`'s objects below that buffer. -/
def I665X : Inv := fun env ret top regs m R M =>
  I665 env ret top regs m R M ∧ TB env top m k8 M ∧
    ∃ M0, G env ret top regs m M0 ∧ env.Frame (sp top) (Hdr top) M0 M ∧
      ((vecLen M (scl top)).toNat < (vecCap M (scl top)).toNat →
        (env.next M0).toNat ≤ (vecPtr M (scl top)).toNat) ∧
      LayM env M0 (lay top) fun l => OodW top M l ∧ SC l.stackLog (scl top) M ∧
        (vecLen M (scl top)).toNat ≤ 161

/-- `I665X`'s `Layout` after the call, at `I661B`'s memory `M`. -/
theorem fin665X {ret top : Word} {regs R r0 r' : Reg → Word} {m M X m0 : MachineState}
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hI : I661B env ret top regs m R M)
    (hf : env.Frame (sp top) (Hdr top) M X) (hP : CallPostB env top M r0 m0 r' X) :
    LayM env M (lay top) fun l => OodW top X l ∧ SC l.stackLog (scl top) X ∧
      (vecLen X (scl top)).toNat ≤ 161 := by
  have h12 : 1264 ≤ top.toNat := by omega
  obtain ⟨hI0, -, l, bc, hBL, hOk, hR, hO, -, hSC, -⟩ := hI
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hI0.1.2.2.1.1.1.2.1
  have esp : (sp top).toNat = top.toNat - 1264 := fw (by omega) rfl
  have e60 : (top + 18446744073709550448#64).toNat = top.toNat - 1168 := fw (by omega) rfl
  unfold CallPostB at hP
  obtain ⟨-, hlen, hsc, -⟩ := hP
  have hn : nOf (lay top) M = l.stackLog := by
    unfold nOf
    rw [show lay top + 168#64 = lay top + BitVec.ofNat 64 Layouts.Layout.stack_log from rfl, hBL.stackLog,
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hOk.ok.stackLog.2; omega)
  rw [hn] at hsc
  refine ⟨l, bc, hBL, hOk, hR, ?_, hsc hSC, hlen⟩
  unfold OodW at hO ⊢
  rw [hf.getMem_above (by rw [esp]; omega) (by rw [esp, e60]; omega) (not_hdr h12 (.inl (by rw [e60]; omega)))]
  exact hO

/-- **`S8` to `I665X`**: `extend_desugared` of the stack claims with no abort, `M0` the state at `I661B`. -/
theorem s8X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE : Nat} (hnE : 1264 + needE ≤ need)
    (hext : HoldsT env p L.extendDesugaredFilterMapH564fde45.idx needE (Runtime.ExtendDesugaredB.PreB env)
      (fun regs m r' m' => PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + edBudget regs m)
      Runtime.ExtendDesugaredT.Out) :
    PartB env p i need 1322 I661B [(1330, I665X), (384, X192)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g665 : Goes env p i Q ret top rest regs m 1330 I665X := houts (1330, I665X) (by simp)
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hfit : (env.next M).toNat + cS8 ≤ env.heapEnd.toNat := by
    have h1 := hI.2.1.2.2
    have h2 := hCB.fit
    have ew : wB = k7 + cS8 + cS9 + cP66 := rfl
    rw [ew] at h2
    linarith
  obtain ⟨-, -, -, -, -, -, hIt, -, hAw⟩ := hI.2.2
  have hs := sealedB hext hlim htop hal hI.1 hIt hAw hfit
  have hG : G env ret top regs m M := ⟨hI.1.1.2.2.1, hI.1.1.2.2.2, hI.1.2.1, hI.1.2.2.1⟩
  have hIB := hI
  obtain ⟨⟨⟨hR, h8, hB, -⟩, -⟩, -⟩ := hI
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  replace hG := fun (_ : True) => hG
  replace hC := fun (_ : True) => hC
  replace hIB := fun (_ : True) => hIB
  clear hR houts hB hfit hCB hIt hAw
  rv_introT hR'
  rv_symT hp stop [1330] with [hL, hlim] using [hs]
  · unfold CallPre; exact ⟨rfl, rfl, rfl, rfl⟩
  · have hG1 := G.keep hlim (hC trivial) (hG trivial) hret1_14 hret1_17 hret1_15
    have hfin := (fin665B hlim (hC trivial) (hIB trivial) hret1_14 hret1_16).1
    have hlay := fin665X hlim (hIB trivial) hret1_14 hret1_16
    unfold CallPostB CallPost at hret1_16
    obtain ⟨⟨hV', hfr', hel⟩, -⟩ := hret1_16
    obtain ⟨hB1, hP1, hL1, hW31⟩ := hG1
    exact g665 _ _
      ⟨⟨⟨rfl, h8, hB1, hP1⟩, hL1, hW31, hV', scl_of hV' hel, M, hG trivial, hret1_14, hfr'⟩, hfin,
        M, hG trivial, hret1_14, hfr', hlay⟩

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.builtLayoutAt_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.builtLayoutAt_keep

/-- info: 'Rv64mc.Proof.WalkB.s8X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s8X

/-- info: 'Rv64mc.Proof.WalkB.s8B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s8B
