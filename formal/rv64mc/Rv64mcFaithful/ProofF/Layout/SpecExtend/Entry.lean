/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Entry

  **The entry of `Vec<Form>::spec_extend`** (labels 0 to 30 and 116 to 126): the prologue saves the registers and
  stores `begin` and the count `n`; without a reserve (`n ≤ cap - len`) the outer loop starts over the vector's own
  buffer (`nores_ou`), with one after `do_reserve_and_handle` (`GrowSpecT.site`) over the new buffer (`res_ou`); an
  empty source goes to the exit. The continuations are lemmas over the prologue's memory `mpro`, so that the
  executor's run (`entry_ok`) only hands them its facts.

  ## Main definitions

  * `mpro14`, `mpro`

  ## Main results

  * `pro_facts`, `own_at`, `go62`, `go254`, `res_ot`, `res_stop`, `entry_ok`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Res

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.ProofF.Auto
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {fs src : List Form}
  {ebsL : List (List Hole)} {sbs : List Hole}

/-- **The prologue's memory before the count's store**: the thirteen saved registers and `begin` at `sp + 32`. -/
def mpro14 (m0 : MachineState) (top ret : Word) (R0 : Reg → Word) : MachineState :=
  (((((((((((((m0.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (R0
    .x8)).setMem (top + 18446744073709551592#64) (R0 .x9)).setMem (top + 18446744073709551584#64) (R0 .x18)).setMem
    (top + 18446744073709551576#64) (R0 .x19)).setMem (top + 18446744073709551568#64) (R0 .x20)).setMem (top +
    18446744073709551560#64) (R0 .x21)).setMem (top + 18446744073709551552#64) (R0 .x22)).setMem (top +
    18446744073709551544#64) (R0 .x23)).setMem (top + 18446744073709551536#64) (R0 .x24)).setMem (top +
    18446744073709551528#64) (R0 .x25)).setMem (top + 18446744073709551520#64) (R0 .x26)).setMem (top +
    18446744073709551512#64) (R0 .x27)).setMem (top + 18446744073709551472#64) (R0 .x11)

/-- **The prologue's memory**: `mpro14` and the count at `sp + 24`. -/
def mpro (m0 : MachineState) (top ret : Word) (R0 : Reg → Word) : MachineState :=
  (mpro14 m0 top ret R0).setMem (top + 18446744073709551464#64) ((R0 .x12 - R0 .x11) >>> 3 * 12297829382473034411#64)

/-- **The prologue's facts**: only the frame changed, the saved registers, the count and `begin` in it. -/
theorem pro_facts (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) (hS0 : env.Static m0) :
    FrameW (FrR top) m0 (mpro14 m0 top ret R0) ∧ FrameW (FrR top) m0 (mpro m0 top ret R0) ∧
      Saved top ret R0 (mpro m0 top ret R0) ∧
      (mpro m0 top ret R0).getMem (top + 18446744073709551464#64) = BitVec.ofNat 64 src.length ∧
      (mpro m0 top ret R0).getMem (top + 18446744073709551472#64) = R0 .x11 ∧
      env.Static (mpro m0 top ret R0) ∧ (mpro m0 top ret R0).code = m0.code := by
  have hw := F.win
  have hstk : env.stackLimit.toNat + 176 ≤ top.toNat := by have := F.stk; omega
  have htp := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hc : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → 1 ≤ k → k ≤ 176 → FrR top (top + c) :=
    fun c k hc h1 h2 => by have := toNat_neg (t := top) hc (by omega); simp only [FrR, this]; omega
  have h14 : FrameW (FrR top) m0 (mpro14 m0 top ret R0) :=
    (((((((((((((((FrameW.refl _ _).setMem (hc _ 8 rfl (by omega) (by omega))).setMem (hc _ 16 rfl (by omega) (by
      omega))).setMem (hc _ 24 rfl (by omega) (by omega))).setMem (hc _ 32 rfl (by omega) (by omega))).setMem (hc _
      40 rfl (by omega) (by omega))).setMem (hc _ 48 rfl (by omega) (by omega))).setMem (hc _ 56 rfl (by omega) (by
      omega))).setMem (hc _ 64 rfl (by omega) (by omega))).setMem (hc _ 72 rfl (by omega) (by omega))).setMem (hc _
      80 rfl (by omega) (by omega))).setMem (hc _ 88 rfl (by omega) (by omega))).setMem (hc _ 96 rfl (by omega) (by
      omega))).setMem (hc _ 104 rfl (by omega) (by omega))).setMem (hc _ 144 rfl (by omega) (by omega)))
  have h15 : FrameW (FrR top) m0 (mpro m0 top ret R0) := h14.setMem (hc _ 152 rfl (by omega) (by omega))
  have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  have e88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  have e96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  have e104 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := toNat_neg rfl (by omega)
  have e144 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := toNat_neg rfl (by omega)
  have e152 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := toNat_neg rfl (by omega)
  refine ⟨h14, h15, ?_, ?_, ?_, EnvH.static_frameW hS0 h15 fun a ⟨h1, h2⟩ => .inr (by omega), ?_⟩
  · unfold Saved mpro mpro14
    simp (disch := (apply Tactic.ne_of_toNat; (try simp only [e8, e16, e24, e32, e40, e48, e56, e64, e72, e80, e88,
      e96, e104, e144, e152]); omega)) only
      [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, and_self]
  · unfold mpro; rw [MachineState.getMem_setMem_eq]; exact count_eq F.hend
  · unfold mpro mpro14
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e144, e152]; omega)), MachineState.getMem_setMem_eq]
  · simp only [mpro, mpro14, MachineState.code_setMem]

/-- **The header's words outside the frame**: a memory changed only in the frame since entry reads the vector's
buffer `own`. -/
theorem own_at (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {sz : Nat} (hsz : sz = 24)
    {Rc : Reg → Word} (hr10 : Rc .x10 = R0 .x10) {M : MachineState} (hfr : FrameW (FrR top) m0 M) :
    oldBlocks (hdrCap Rc M) (hdrPtr Rc M) sz = own := by
  have hw := F.win
  have hstk : env.stackLimit.toNat + 176 ≤ top.toNat := by have := F.stk; omega
  have htp := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hat : env.alloc.top ≤ env.stackLimit.toNat := by omega
  obtain ⟨hs8, hsw⟩ := F.self_where
  have hx : (R0 .x10).toNat + 24 ≤ 0xc0000000 := by rcases hsw with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have hxs : top.toNat ≤ (R0 .x10).toNat ∨ (R0 .x10).toNat + 24 ≤ env.alloc.top := by
    rcases hsw with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega
  clear hsw hs8
  subst hsz
  rw [F.hown]
  unfold hdrCap hdrPtr memNat
  rw [hr10, hfr _ fun ⟨h1, h2⟩ => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1 h2; omega,
    hfr _ fun ⟨h1, h2⟩ => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1 h2; omega]

/-- **The header's capacity and pointer** in a memory changed only in the frame since entry. -/
theorem hdr_at (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {Rc : Reg → Word}
    (hr10 : Rc .x10 = R0 .x10) {M : MachineState} (hfr : FrameW (FrR top) m0 M) :
    hdrCap Rc M = memNat m0 (R0 .x10).toNat ∧ hdrPtr Rc M = (m0.getMem (R0 .x10 + 8#64)).toNat := by
  have hw := F.win
  have hstk : env.stackLimit.toNat + 176 ≤ top.toNat := by have := F.stk; omega
  have htp := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hat : env.alloc.top ≤ env.stackLimit.toNat := by omega
  obtain ⟨hs8, hsw⟩ := F.self_where
  have hx : (R0 .x10).toNat + 24 ≤ 0xc0000000 := by rcases hsw with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have hxs : top.toNat ≤ (R0 .x10).toNat ∨ (R0 .x10).toNat + 24 ≤ env.alloc.top := by
    rcases hsw with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega
  clear hsw hs8
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
  unfold hdrCap hdrPtr memNat
  rw [hr10, hfr _ fun ⟨h1, h2⟩ => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1 h2; omega,
    hfr _ fun ⟨h1, h2⟩ => by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1 h2; omega]
  refine ⟨rfl, ?_⟩
  congr 2

/-- **The outer loop's start at pc 62**, after the store of `self` at `sp + 8`, from the outer state at `k = 0` in
any memory that differs from `M1` only in the two slots the start writes. -/
theorem go62 (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {Q : State rvIsa → Prop}
    {rest : List Frame}
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (specExtendP fs src (memNat m0 (R0 .x10).toNat)) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live own τ
        (specExtendP fs src (memNat m (regs .x10).toNat))
        (SpecExtendPost fs src ebsL.flatten live own τ regs m r' m') m')
        (HeapW env live own FormOut) ret top R0 m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (R : Reg → Word) (M1 : MachineState) {Cp : Nat} {Pd : Word} {bufB : List Hole} {g : LHeap} {lv : List Hole}
    (hOT : ∀ M2 : MachineState,
      (∀ y : Word, y.toNat ≠ top.toNat - 168 → y.toNat ≠ top.toNat - 160 → M2.getMem y = M1.getMem y) →
      M2.code = m0.code →
      OuT env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src ebsL sbs 0
        Cp Pd bufB [] g lv M2)
    (hcode1 : M1.code = m0.code) (h2 : R .x2 = top + 18446744073709551440#64) (h9 : R .x9 = R0 .x10)
    (h19 : R .x19 = BitVec.ofNat 64 fs.length) (hn : 0 < src.length) :
    rvIsa.Total p stmtCtx (WinOk p) Q
      ⟨⟨i, 62, ret, top⟩ :: rest, R, M1.setMem (top + 18446744073709551448#64) (R0 .x10)⟩ := by
  have hw := F.win
  have hstk : env.stackLimit.toNat + 176 ≤ top.toNat := by have := F.stk; omega
  have htp := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hat : env.alloc.top ≤ env.stackLimit.toNat := by omega
  obtain ⟨hs8, hsw⟩ := F.self_where
  have hx : (R0 .x10).toNat + 24 ≤ 0xc0000000 := by rcases hsw with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have hxs : top.toNat ≤ (R0 .x10).toNat ∨ (R0 .x10).toNat + 24 ≤ env.alloc.top := by
    rcases hsw with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega
  clear hsw hs8
  have e168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have e160 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := toNat_neg rfl (by omega)
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
  have hPd : M1.getMem (R0 .x10 + 8#64) = Pd := (hOT M1 (fun _ _ _ => rfl) hcode1).2.2.2.2.1
  refine start_ok F hstop hk R _ ⟨?_, MachineState.getMem_setMem_eq, hOT _ (fun y y1 y2 => ?_) ?_⟩ h2 h9 h19 ?_ hn
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e168, e160]; omega)),
      MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e160]; exact y2)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e168]; exact y1))]
  · simp only [MachineState.code_setMem, hcode1]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8, e168]; omega)), hPd]

/-- **An empty source goes to the exit** from the outer state at `k = 0`. -/
theorem go254 (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {Q : State rvIsa → Prop}
    {rest : List Frame}
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live own τ
        (specExtendP fs src (memNat m (regs .x10).toNat))
        (SpecExtendPost fs src ebsL.flatten live own τ regs m r' m') m')
        (HeapW env live own FormOut) ret top R0 m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (R : Reg → Word) (M1 : MachineState) {Cp : Nat} {Pd : Word} {bufB : List Hole} {g : LHeap} {lv : List Hole}
    (hOT : OuT env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src ebsL
      sbs 0 Cp Pd bufB [] g lv
      (M1.setMem (top + 18446744073709551448#64) (R0 .x10)))
    (hsrc : src = []) (h2 : R .x2 = top + 18446744073709551440#64) (h19 : R .x19 = BitVec.ofNat 64 fs.length) :
    rvIsa.Total p stmtCtx (WinOk p) Q
      ⟨⟨i, 254, ret, top⟩ :: rest, R, M1.setMem (top + 18446744073709551448#64) (R0 .x10)⟩ := by
  subst hsrc
  exact exit_ok F hk R _ ⟨Cp, Pd, bufB, [], g, lv, h2, h19, MachineState.getMem_setMem_eq, hOT⟩

/-- **After the reserve** (`GrowSpecT.site`'s post at the prologue's memory): the source is not empty, and the outer
state at `k = 0` over the new buffer holds in any memory that differs from `m1` only in the start's two slots. -/
theorem res_ot (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) (hS0 : env.Static m0)
    {cap : Nat}
    (hcw : m0.getMem (R0 .x10) = BitVec.ofNat 64 cap) (hlen : m0.getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length)
    (hle : fs.length ≤ cap) (hcap64 : cap < 2 ^ 64)
    (hpn : (m0.getMem (R0 .x10 + 8#64)).toNat + 24 * cap < 2 ^ 64)
    (harr : ArrH 24 FormAtH m0 (m0.getMem (R0 .x10 + 8#64)) fs ebsL)
    (hc : (mpro14 m0 top ret R0).getMem (R0 .x10) - (mpro14 m0 top ret R0).getMem (R0 .x10 + 16#64) <
      (R0 .x12 - R0 .x11) >>> 3 * 12297829382473034411#64)
    {Rc : Reg → Word} (hr10 : Rc .x10 = R0 .x10)
    (hr11 : Rc .x11 = (mpro14 m0 top ret R0).getMem (R0 .x10 + 16#64))
    (hr12 : Rc .x12 = (R0 .x12 - R0 .x11) >>> 3 * 12297829382473034411#64)
    (hr2 : Rc .x2 = top + 18446744073709551440#64) {h : LHeap} {m1 : MachineState}
    (hpo : ∃ q g', GrowNew env h live τ (hdrCap Rc (mpro m0 top ret R0)) (hdrPtr Rc (mpro m0 top ret R0))
      (max (max (2 * hdrCap Rc (mpro m0 top ret R0)) ((Rc .x11).toNat + (Rc .x12).toNat)) 4) 8 (24#64).toNat q g' m1 ∧
      memNat m1 (Rc .x10).toNat =
        (max (max (2 * hdrCap Rc (mpro m0 top ret R0)) ((Rc .x11).toNat + (Rc .x12).toNat)) 4) ∧
      memNat m1 ((Rc .x10).toNat + 8) = q ∧
      Copied (mpro m0 top ret R0) m1 (hdrPtr Rc (mpro m0 top ret R0)) q
        ((24#64).toNat * hdrCap Rc (mpro m0 top ret R0)))
    (hW : ∀ a, ¬ GrowW env (24#64).toNat live Rc (mpro m0 top ret R0) a →
      m1.getMem a = (mpro m0 top ret R0).getMem a)
    (hS1 : env.Static m1) :
    0 < src.length ∧
      ∃ (Cp : Nat) (Pd : Word) (bufB : List Hole) (g : LHeap) (lv : List Hole), ∀ M2 : MachineState,
      (∀ y : Word, y.toNat ≠ top.toNat - 168 → y.toNat ≠ top.toNat - 160 → M2.getMem y = m1.getMem y) →
      M2.code = m0.code →
      OuT env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src ebsL sbs 0
        Cp Pd bufB [] g lv M2 := by
  have hw := F.win
  have hstk : env.stackLimit.toNat + 176 ≤ top.toNat := by have := F.stk; omega
  have htp := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hat : env.alloc.top ≤ env.stackLimit.toNat := by omega
  obtain ⟨hs8, hsw⟩ := F.self_where
  have hx : (R0 .x10).toNat + 24 ≤ 0xc0000000 := by rcases hsw with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have hxs : top.toNat ≤ (R0 .x10).toNat ∨ (R0 .x10).toNat + 24 ≤ env.alloc.top := by
    rcases hsw with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega
  clear hsw hs8
  obtain ⟨hfr14, hfr, hsv, s24, s32, -, -⟩ := pro_facts (ret := ret) F hS0
  have hlen64 : fs.length < 2 ^ 64 := by omega
  have hsrc64 : src.length < 2 ^ 64 := by have := F.hend; have := (R0 .x12).isLt; omega
  have hcapm : memNat m0 (R0 .x10).toNat = cap := by
    unfold memNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hcw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  have c14 : (mpro14 m0 top ret R0).getMem (R0 .x10) = BitVec.ofNat 64 cap :=
    (hfr14 _ fun ⟨h1, h2⟩ => by omega).trans hcw
  have l14 : (mpro14 m0 top ret R0).getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length :=
    (hfr14 _ fun ⟨h1, h2⟩ => by rw [e16] at h1 h2; omega).trans hlen
  have hn12 : (R0 .x12 - R0 .x11) >>> 3 * 12297829382473034411#64 = BitVec.ofNat 64 src.length := count_eq F.hend
  rw [c14, l14, hn12] at hc
  have hroom : ¬ src.length ≤ cap - fs.length := by
    simp only [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_ofNat] at hc; omega
  have e11 : (Rc .x11).toNat = fs.length := by rw [hr11, l14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
  have e12 : (Rc .x12).toNat = src.length := by rw [hr12, hn12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrc64]
  have ecap : hdrCap Rc (mpro m0 top ret R0) = cap := (hdr_at F hr10 hfr).1.trans hcapm
  have eptr := (hdr_at F hr10 hfr).2
  obtain ⟨q, g', hG, hcm, hqm, hcp⟩ := hpo
  simp only [ecap, eptr, e11, e12, hr10] at hG hcm hqm hcp
  have hf : ∀ a, ¬ ResW env top R0 live own a → m1.getMem a = (mpro m0 top ret R0).getMem a := fun a ha =>
    hW a fun hg => ha (by
      have e := own_at F (sz := (24#64).toNat) rfl hr10 hfr
      simp only [GrowW, HeapW, e, hr2, hr10] at hg
      exact hg)
  exact ⟨by omega, _, _, _, _, _, fun M2 hk2 hc2 =>
    res_ou F hcapm rfl hlen hpn harr hle hfr hsv s24 s32 hroom rfl hG hcm hqm hcp hf hS1 hk2 hc2⟩

/-- **The reserve's stop**: an overflow or the model's `none` leaves no `Room` for `spec_extend`'s peak. -/
theorem res_stop (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) (hS0 : env.Static m0)
    {cap : Nat}
    (hcw : m0.getMem (R0 .x10) = BitVec.ofNat 64 cap) (hlen : m0.getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length)
    (hle : fs.length ≤ cap) (hcap64 : cap < 2 ^ 64)
    (hc : (mpro14 m0 top ret R0).getMem (R0 .x10) - (mpro14 m0 top ret R0).getMem (R0 .x10 + 16#64) <
      (R0 .x12 - R0 .x11) >>> 3 * 12297829382473034411#64)
    {Rc : Reg → Word} (hr10 : Rc .x10 = R0 .x10)
    (hr11 : Rc .x11 = (mpro14 m0 top ret R0).getMem (R0 .x10 + 16#64))
    (hr12 : Rc .x12 = (R0 .x12 - R0 .x11) >>> 3 * 12297829382473034411#64) {h : LHeap}
    (hA : AllocAt env.alloc m0 h live) (hτ : h.list.hi ≤ τ) (hown : ∀ b ∈ own, b ∈ live)
    (hs : GrowOvf (max (max (2 * hdrCap Rc (mpro m0 top ret R0)) ((Rc .x11).toNat + (Rc .x12).toNat)) 4) 8
        (24#64).toNat ∨
      growStep h (hdrCap Rc (mpro m0 top ret R0)) (hdrPtr Rc (mpro m0 top ret R0))
        (max (max (2 * hdrCap Rc (mpro m0 top ret R0)) ((Rc .x11).toNat + (Rc .x12).toNat)) 4) 8
        (24#64).toNat = none) :
    ¬ Room env.alloc τ (specExtendP fs src (memNat m0 (R0 .x10).toNat)) := by
  have hw := F.win
  have hstk : env.stackLimit.toNat + 176 ≤ top.toNat := by have := F.stk; omega
  have htp := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hat : env.alloc.top ≤ env.stackLimit.toNat := by omega
  obtain ⟨hs8, hsw⟩ := F.self_where
  have hx : (R0 .x10).toNat + 24 ≤ 0xc0000000 := by rcases hsw with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have hxs : top.toNat ≤ (R0 .x10).toNat ∨ (R0 .x10).toNat + 24 ≤ env.alloc.top := by
    rcases hsw with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega
  clear hsw hs8
  obtain ⟨hfr14, hfr, hsv, s24, s32, -, -⟩ := pro_facts (ret := ret) F hS0
  have hlen64 : fs.length < 2 ^ 64 := by omega
  have hsrc64 : src.length < 2 ^ 64 := by have := F.hend; have := (R0 .x12).isLt; omega
  have hcapm : memNat m0 (R0 .x10).toNat = cap := by
    unfold memNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hcw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  have c14 : (mpro14 m0 top ret R0).getMem (R0 .x10) = BitVec.ofNat 64 cap :=
    (hfr14 _ fun ⟨h1, h2⟩ => by omega).trans hcw
  have l14 : (mpro14 m0 top ret R0).getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length :=
    (hfr14 _ fun ⟨h1, h2⟩ => by rw [e16] at h1 h2; omega).trans hlen
  have hn12 : (R0 .x12 - R0 .x11) >>> 3 * 12297829382473034411#64 = BitVec.ofNat 64 src.length := count_eq F.hend
  rw [c14, l14, hn12] at hc
  have hroom : ¬ src.length ≤ cap - fs.length := by
    simp only [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_ofNat] at hc; omega
  have e11 : (Rc .x11).toNat = fs.length := by rw [hr11, l14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
  have e12 : (Rc .x12).toNat = src.length := by rw [hr12, hn12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrc64]
  have ecap : hdrCap Rc (mpro m0 top ret R0) = cap := (hdr_at F hr10 hfr).1.trans hcapm
  have eptr := (hdr_at F hr10 hfr).2
  have hold : ∀ b ∈ oldBlocks (hdrCap Rc (mpro m0 top ret R0)) (hdrPtr Rc (mpro m0 top ret R0)) 24, b ∈ own := by
    rw [own_at F rfl hr10 hfr]; exact fun b hb => hb
  rw [ecap, eptr] at hold
  rw [ecap, eptr, e11, e12] at hs
  simp only [show (24#64 : Word).toNat = 24 from rfl] at hs
  have hres : reserveP cap fs.length src.length = alignSize (24 * max (max (2 * cap) (fs.length + src.length)) 4) := by
    unfold reserveP; simp only [hroom, ↓reduceIte]
  intro hR
  have hR' : Room env.alloc τ (alignSize (24 * max (max (2 * cap) (fs.length + src.length)) 4)) := by
    unfold Room specExtendP at *; rw [hcapm, hres] at hR; omega
  rcases hs with ho | hn
  · exact not_room_of_ovf hw.heapEnd_le (Nat.dvd_refl 8) ho hR'
  · obtain ⟨r, hr⟩ := growStep_some hA.1 hτ (Nat.dvd_refl 8) hown hold hR'
    rw [hn] at hr
    cases hr

/-- **The header's capacity and length are in a window.** -/
theorem hdr_win (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) :
    inWindow (R0 .x10) 8 = true ∧ inWindow (R0 .x10 + 16#64) 8 = true := by
  have hw := F.win
  have hstk : env.stackLimit.toNat + 176 ≤ top.toNat := by have := F.stk; omega
  have htp := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hat : env.alloc.top ≤ env.stackLimit.toNat := by omega
  obtain ⟨-, hsw⟩ := F.self_where
  have hx : (R0 .x10).toNat + 24 ≤ 0xc0000000 := by rcases hsw with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  rcases hsw with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
  · exact ⟨hw.stackObj (by omega) (by omega), hw.stackObj (by rw [e16]; omega) (by rw [e16]; omega)⟩
  · exact ⟨hw.heap (by omega) (by omega), hw.heap (by rw [e16]; omega) (by rw [e16]; omega)⟩

/-- **The reserve's header arguments** (`GrowSpecT.site`'s `HdrOk` and the old buffer in use), in a memory changed
only in the frame since entry. -/
theorem hdr_ok (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {Rc : Reg → Word}
    (hr10 : Rc .x10 = R0 .x10) {M : MachineState} (hfr : FrameW (FrR top) m0 M) (hown : ∀ b ∈ own, b ∈ live) :
    ((top + 18446744073709551440#64).toNat ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 16 ≤ 3221225472 ∨
      ∃ b ∈ live, b ∉ oldBlocks (hdrCap Rc M) (hdrPtr Rc M) (24#64).toNat ∧ b.addr ≤ (R0 .x10).toNat ∧
        (R0 .x10).toNat + 16 ≤ b.stop) ∧
    ∀ b ∈ oldBlocks (hdrCap Rc M) (hdrPtr Rc M) (24#64).toNat, b ∈ live := by
  have hw := F.win
  have hstk : env.stackLimit.toNat + 176 ≤ top.toNat := by have := F.stk; omega
  have htp := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hat : env.alloc.top ≤ env.stackLimit.toNat := by omega
  rw [own_at F (sz := (24#64).toNat) rfl hr10 hfr]
  refine ⟨?_, hown⟩
  obtain ⟨-, hsw⟩ := F.self_where
  rcases hsw with ⟨h1, h2⟩ | ⟨-, -, c, hc, hco, hc1, hc2⟩
  · exact .inl ⟨by rw [toNat_neg (k := 176) rfl (by omega)]; omega, by omega⟩
  · exact .inr ⟨c, hc, hco, hc1, by omega⟩

/-- **No reserve**: the branch's condition as `n ≤ cap - len`, the length read in the prologue's memory, and the
capacity as a number. -/
theorem nores_room (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) (hS0 : env.Static m0)
    {cap : Nat}
    (hcw : m0.getMem (R0 .x10) = BitVec.ofNat 64 cap) (hlen : m0.getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length)
    (hle : fs.length ≤ cap) (hcap64 : cap < 2 ^ 64)
    (hc : (R0 .x12 - R0 .x11) >>> 3 * 12297829382473034411#64 ≤
      (mpro14 m0 top ret R0).getMem (R0 .x10) - (mpro14 m0 top ret R0).getMem (R0 .x10 + 16#64)) :
    src.length ≤ cap - fs.length ∧
      (mpro14 m0 top ret R0).getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length ∧
      memNat m0 (R0 .x10).toNat = cap := by
  have hw := F.win
  have hstk : env.stackLimit.toNat + 176 ≤ top.toNat := by have := F.stk; omega
  have htp := hw.top_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hat : env.alloc.top ≤ env.stackLimit.toNat := by omega
  obtain ⟨-, hsw⟩ := F.self_where
  have hx : (R0 .x10).toNat + 24 ≤ 0xc0000000 := by rcases hsw with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have hxs : top.toNat ≤ (R0 .x10).toNat ∨ (R0 .x10).toNat + 24 ≤ env.alloc.top := by
    rcases hsw with ⟨h, -⟩ | ⟨-, h, -⟩ <;> omega
  clear hsw
  obtain ⟨hfr14, -⟩ := pro_facts (ret := ret) F hS0
  have hlen64 : fs.length < 2 ^ 64 := by omega
  have hsrc64 : src.length < 2 ^ 64 := by have := F.hend; have := (R0 .x12).isLt; omega
  have hcapm : memNat m0 (R0 .x10).toNat = cap := by
    unfold memNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hcw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  have c14 : (mpro14 m0 top ret R0).getMem (R0 .x10) = BitVec.ofNat 64 cap :=
    (hfr14 _ fun ⟨h1, h2⟩ => by omega).trans hcw
  have l14 : (mpro14 m0 top ret R0).getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length :=
    (hfr14 _ fun ⟨h1, h2⟩ => by rw [e16] at h1 h2; omega).trans hlen
  rw [c14, l14, count_eq F.hend] at hc
  refine ⟨?_, l14, hcapm⟩
  clear hxs hfr14 c14 l14
  simp only [BitVec.le_def, BitVec.toNat_sub, BitVec.toNat_ofNat] at hc; omega

/-- **The vector's first slot is kept** by the store of `self` at `sp + 8`. -/
theorem keep168 (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) (M : MachineState) (v : Word) :
    ∀ y : Word, y.toNat ≠ top.toNat - 168 → y.toNat ≠ top.toNat - 160 →
      (M.setMem (top + 18446744073709551448#64) v).getMem y = M.getMem y := fun y y1 _ => by
  have := F.stk
  have e168 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e168]; exact y1))

/-- **A source with distinct ends is not empty.** -/
theorem src_pos (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) (hc : ¬ R0 .x11 = R0 .x12) :
    0 < src.length := by
  have := F.hend
  refine Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq ?_)
  omega

/-- **A source with equal ends is empty.** -/
theorem src_nil (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) (hc : R0 .x11 = R0 .x12) :
    src = [] := by
  have := F.hend
  rw [hc] at this
  exact List.eq_nil_of_length_eq_zero (by omega)

set_option rv_sym.heap true in
/-- **`spec_extend` from its entry**, the vector's header and elements at entry given. -/
theorem entry_ok (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {Q : State rvIsa → Prop}
    {rest : List Frame} (h1 : R0 .x1 = ret) (hS0 : env.Static m0)
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (specExtendP fs src (memNat m0 (R0 .x10).toNat)) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live own τ
        (specExtendP fs src (memNat m (regs .x10).toNat))
        (SpecExtendPost fs src ebsL.flatten live own τ regs m r' m') m')
        (HeapW env live own FormOut) ret top R0 m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {cap : Nat} (hcw : m0.getMem (R0 .x10) = BitVec.ofNat 64 cap)
    (hlen : m0.getMem (R0 .x10 + 16#64) = BitVec.ofNat 64 fs.length) (hle : fs.length ≤ cap) (hcap64 : cap < 2 ^ 64)
    (hpn : (m0.getMem (R0 .x10 + 8#64)).toNat + 24 * cap < 2 ^ 64)
    (hbuf : BufH (m0.getMem (R0 .x10 + 8#64)) (24 * cap) own)
    (harr : ArrH 24 FormAtH m0 (m0.getMem (R0 .x10 + 8#64)) fs ebsL) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, ret, top⟩ :: rest, R0, m0⟩ := by
  obtain ⟨h, hA, hown, hτ⟩ := F.hheap
  have hp := F.hp
  have hL := F.hL
  have hw := F.win
  have hg := F.hres.site F.hae (g := h) (lv := live) hτ
  have hAS := AllocAtS.intro hA
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  have hstk := F.stk
  have hsp := F.hsp
  have hR := And.intro hsp h1
  rv_introT hR
  rv_symTH hp stop [62, 254] with [hL] using [hg]
  all_goals obtain ⟨hfr14, hfr, hsv, s24, s32, hSP, hcP⟩ := pro_facts (ret := ret) F hS0
  · exact (hdr_win F).1
  · exact (hdr_win F).2
  · refine (hdr_ok F ?_ hfr hown).1
    rfl
  · refine (hdr_ok F ?_ hfr hown).2
    rfl
  · exact res_stop (ret := ret) F hS0 hcw hlen hle hcap64 hc (by rfl) (by rfl) (by rfl) hA hτ hown hs_2
  · exact (hdr_win F).2
  · obtain ⟨hn, Cp, Pd, bufB, g, lv, hOT⟩ := res_ot (ret := ret) F hS0 hcw hlen hle hcap64 hpn harr hc_1
      (by rfl) (by rfl) (by rfl) (by rfl) hret1_16 hret1_14 hret1_15
    have hc1 := hret1_17.trans hcP
    exact go62 F hstop hk _ m1 hOT hc1 (by rfl) (by rfl)
      ((Tactic.rf_get_x19 ..).trans (hOT m1 (fun _ _ _ => rfl) hc1).2.2.2.2.2.1) hn
  · obtain ⟨hn, _, _, _, _, _, hOT⟩ := res_ot (ret := ret) F hS0 hcw hlen hle hcap64 hpn harr hc_1
      (by rfl) (by rfl) (by rfl) (by rfl) hret1_16 hret1_14 hret1_15
    have e := hc.symm.trans (hOT m1 (fun _ _ _ => rfl) (hret1_17.trans hcP)).2.1
    exact absurd (src_nil F e.symm) (by intro h0; rw [h0] at hn; exact absurd hn (by simp))
  · obtain ⟨hroom, hl14, hcapm⟩ := nores_room (ret := ret) F hS0 hcw hlen hle hcap64 hc_1
    exact go254 F hk _ (mpro m0 top ret R0) (nores_ou F hA hτ hS0 hcw hcapm hlen hcap64 hpn hbuf harr hfr hsv s24 s32
      hroom hle (keep168 F _ _) (by rw [MachineState.code_setMem]; exact hcP)) (src_nil F hc) (by rfl)
      ((Tactic.rf_get_x19 ..).trans hl14)
  · obtain ⟨hroom, hl14, hcapm⟩ := nores_room (ret := ret) F hS0 hcw hlen hle hcap64 hc_1
    exact go62 F hstop hk _ (mpro m0 top ret R0) (fun M2 hk2 hc2 => nores_ou F hA hτ hS0 hcw hcapm hlen hcap64 hpn
      hbuf harr hfr hsv s24 s32 hroom hle hk2 hc2) hcP (by rfl) (by rfl) ((Tactic.rf_get_x19 ..).trans hl14)
      (src_pos F hc)

end Rv64mc.ProofF.Layout.SpecExtend
