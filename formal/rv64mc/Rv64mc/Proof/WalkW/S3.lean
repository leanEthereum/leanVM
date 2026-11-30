/-
  Rv64mc.Proof.WalkW.S3

  `walk`'s functional part `S3` (template labels 138 to 251), from `I138W` to `I252W` and `X192W`: `WalkT.S3`'s three
  runs again (`s3aW`, `s3loopW`, `s3cW`, between the cuts at pc 276, 340, 352 and 504), carrying beside `WalkT`'s cut
  facts the functional ones (`F3`: the rest of the run `kTab` from the transcript at `tr`, the ghosts, the bus
  result's claims, point, totals and forms, `G3`). The tables' loop adds up `n_constraints` of each table's opcode,
  its `k`-th the word at `P + 72 + 80 k` of the `Layout`'s tables (`OpW`, `k` for `build_layout`'s tables), so `s8`
  is `2` at its end (`nCs`). Then `grinding_bits` gives `0` bits, `grind_check` passes (the `Err` exit is never
  taken), `xi` is the sponge's sample and `powers` its five powers at `sp + 0x3b0`: the rest is `kDot` at those
  powers (`RunEq.kTab`).

  ## Main definitions

  * `C3k`, `POkW`, `L170k`, `F3`, `OpW`, `L170W`, `C3W`, `TabIW`

  ## Main results

  * `bcOwned`, `g3K`, `trK`, `s3aW`, `s3loopW`, `s3cW`, `s3W`
-/

import Rv64mc.Proof.WalkW.S3Call

namespace Rv64mc.Proof.WalkW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.WalkT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.Bus.GkrT (VecOk VecOk.mono)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The cuts -/

/-- `WalkT.S3`'s state from step 163 on (`WalkT.C3`). -/
def C3k : Inv := fun env ret top regs m R M =>
  K env ret top regs m R M ∧ R .x22 = regs .x12 ∧ M3 env top regs M (R .x23) (R .x18) (R .x25) (R .x26)

/-- The tables' buffer `P` (`WalkT.POk`). -/
def POkW (env : Env) (P : Word) : Prop :=
  0x10000000 ≤ P.toNat ∧ P.toNat + 480 ≤ env.heapEnd.toNat ∧ P.toNat % 8 = 0

/-- The tables' loop head (`WalkT.L170`). -/
def L170k (P : Word) (j : Nat) : Inv := fun env ret top regs m R M =>
  C3k env ret top regs m R M ∧ j < 6 ∧ (R .x19).toNat = P.toNat + 72 + 80 * j ∧ (R .x20).toNat = P.toNat + 552

/-- **The functional facts from `S3`'s stores on**: the rest `kTab` from the transcript at `tr`, the ghosts, the bus
    result `G3` (its point's pointer in `s2`, its totals in `s9`, `s10`). -/
def F3 (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (top : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ (g : Gh) (bus : Model.BusResultRust) (tk : Model.TState),
    Rest env bc pi pf top M (kTab pi g.layout g.rows g.rate g.root g.oodPoint g.oodValue bus) tk ∧ GhOk bc g ∧
      BusOk g.layout bc bus ∧ G3 env bc top M g bus (R .x18) (R .x25) (R .x26)

/-- The tables' opcodes: the word at `P + 72 + 80 k` is `k`, the six tables live. -/
def OpW (env : Env) (P : Word) (M : MachineState) : Prop :=
  P.toNat + 480 ≤ (env.next M).toNat ∧
    ∀ k < 6, M.getMem (BitVec.ofNat 64 (P.toNat + 72 + 80 * k)) = BitVec.ofNat 64 k

/-- The tables' loop head with the functional facts, `s8` the first `j` tables' constraints. -/
def L170W (P : Word) (j : Nat) : InvW := fun bc pi pf env ret top regs m R M =>
  L170k P j env ret top regs m R M ∧ F3 env bc pi pf top R M ∧ OpW env P M ∧ R .x24 = BitVec.ofNat 64 (nCs j)

/-- Step 176 with the functional facts, `s8` the constraints' count `2`. -/
def C3W : InvW := fun bc pi pf env ret top regs m R M =>
  C3k env ret top regs m R M ∧ F3 env bc pi pf top R M ∧ R .x24 = 2#64

/-! ## Keeping -/

/-- The bytecode's header owned at `top` in a later memory. -/
theorem bcOwned {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) : env.Owned M top (regs .x11) Layouts.Bytecode.byteSize := by
  have h := hC.bc.2.2.1
  have := hB.1.1.1
  exact ⟨by rcases h.1 with h | h <;> omega, h.2⟩

/-- The proof owned at `top` in a later memory. -/
theorem pfOwned {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) : env.Owned M top (regs .x13) Layouts.Proof.byteSize :=
  ⟨by have := hB.1.1.1; rcases hC.pO.1 with h | h <;> omega, hC.pO.2⟩

/-- **`G3` kept** by an agreeing memory keeping the frame from `sp + 0x40` to the root's end, but for the
    transcript. -/
theorem g3K {ret top c p0 t0 n0 p t n : Word} {regs : Reg → Word} {m M X : MachineState} {bc : Model.BytecodeRust}
    {g : Gh} {bus : Model.BusResultRust} (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M)
    (hM3 : M3 env top regs M c p0 t0 n0) (hA : Agree env top M X) (hlim : 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0)
    (hk : ∀ a : Word, top.toNat ≤ a.toNat + 1200 → a.toNat + 336 < top.toNat →
      (a.toNat + 1112 < top.toNat ∨ top.toNat ≤ a.toNat + 752) → X.getMem a = M.getMem a)
    (h : G3 env bc top M g bus p t n) : G3 env bc top X g bus p t n := by
  obtain ⟨lm, hLW⟩ := hM3.1.1
  exact h.keep hA hlim hal (fun b hb => hk b (by unfold FrameW at hb; omega) (by unfold FrameW at hb; omega)
    (by unfold FrameW at hb; omega)) (fun b h1 h2 => hk b (by omega) h2 (by omega)) hLW.2.2.2.2.2.2.1
    hC.bc.2.1 (bcOwned hC hB)

/-- **The transcript kept** by an agreeing memory keeping its bytes. -/
theorem trK {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {t : Model.TState}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hA : Agree env top M X)
    (hlim : 1264 ≤ top.toNat) (hk : S2P.FK top M X 1112 752) (h : TranscriptAt env M (tr top) t) :
    TranscriptAt env X (tr top) t :=
  S2P.trAt_keep h hA hk hlim hB.2.2.2 (pfOwned hC hB)

/-- `F3` kept by a call writing neither the frame from `sp + 0x40` to the root's end nor the heap below `NEXT`. -/
theorem F3.keep {ret top c p0 t0 n0 : Word} {regs R R' : Reg → Word} {m M X : MachineState}
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) (hM3 : M3 env top regs M c p0 t0 n0) (hA : Agree env top M X)
    (hlim : 1264 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hk : ∀ a : Word, top.toNat ≤ a.toNat + 1200 → a.toNat + 336 < top.toNat → X.getMem a = M.getMem a)
    (e18 : R' .x18 = R .x18) (e25 : R' .x25 = R .x25) (e26 : R' .x26 = R .x26) (h : F3 env bc pi pf top R M) :
    F3 env bc pi pf top R' X := by
  obtain ⟨g, bus, tk, ⟨hRun, hT⟩, hGh, hBus, hG⟩ := h
  unfold F3
  rw [e18, e25, e26]
  exact ⟨g, bus, tk, ⟨hRun, trK hC hB hA hlim (fun b h1 h2 => hk b (by omega) (by omega)) hT⟩, hGh, hBus,
    g3K hC hB hM3 hA hlim hal (fun a h1 h2 _ => hk a h1 h2) hG⟩

/-- `OpW` kept by an agreeing memory. -/
theorem OpW.keep {top P : Word} {M X : MachineState} (h : OpW env P M) (hA : Agree env top M X) : OpW env P X := by
  refine ⟨le_trans h.1 hA.next, fun k hk => ?_⟩
  have := h.1
  have := (env.next M).isLt
  rw [hA.below _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)]
  exact h.2 k hk

/-! ## The stores and the opcodes -/

/-- `build_layout`'s tables are `tablesRust`. -/
theorem s3_tables {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) : l.tables = Model.tablesRust := by
  unfold Model.buildLayoutRust at h
  cases hs : Model.log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, -, rfl⟩ := h
    rfl

/-- **The opcodes of `build_layout`'s tables** in the `Layout` at `sp + 0x200`. -/
theorem opW_of {top : Word} {M : MachineState} {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hBL : BuiltLayoutAt env M (lay top) l bc) (ht : l.tables = Model.tablesRust) :
    OpW env (M.getMem (top + 18446744073709550872#64)) M := by
  obtain ⟨ptr, cap, hv, hlv⟩ := hBL.bus.tables
  have hp : M.getMem (top + 18446744073709550872#64) = ptr := by
    have := hv.ptr_eq
    simp only [vecPtr, Layouts.Layout.tables, Layouts.Vec.ptr, BitVec.add_assoc, BitVec.reduceAdd,
      BitVec.add_zero] at this
    exact this
  rw [hp]
  rw [ht] at hv hlv
  rw [tablesRust_length] at hlv
  unfold Env.Live at hlv
  simp only [Layouts.Table.byteSize] at hlv
  have hn := (env.next M).isLt
  refine ⟨by omega, fun k hk => ?_⟩
  have h1 := (hv.elems k (by rw [tablesRust_length]; exact hk)).1
  rw [tablesRust_opcode k hk] at h1
  rw [← h1]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [Layouts.Table.byteSize, Layouts.Table.opcode]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  omega

/-- `S3`'s fourteen store offsets. -/
abbrev s3cs : List Word :=
  [18446744073709550496#64, 18446744073709550456#64, 18446744073709550464#64, 18446744073709550416#64,
    18446744073709550488#64, 18446744073709550472#64, 18446744073709550480#64, 18446744073709551280#64,
    18446744073709551288#64, 18446744073709550408#64, 18446744073709550448#64, 18446744073709550440#64,
    18446744073709550432#64, 18446744073709550424#64]

/-- The stores miss `[top - lo, top - hi)` for the `Layout`, the root and the transcript. -/
theorem s3offs {lo hi : Nat} (h : (lo, hi) = (752, 560) ∨ (lo, hi) = (368, 336) ∨ (lo, hi) = (1112, 752)) :
    ∀ c ∈ s3cs, 2 ^ 64 - c.toNat ≤ 1264 ∧ (lo < 2 ^ 64 - c.toNat ∨ 2 ^ 64 - c.toNat ≤ hi) := by
  simp only [Prod.mk.injEq] at h
  simp only [s3cs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BitVec.toNat_ofNat]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

set_option hygiene false in
/-- A word read through the stores of steps 138 to 161. -/
local macro "rd" : tactic => `(tactic| simp (disch := decide) only [stores, List.zip_cons_cons, List.zip_nil_left,
  Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])

/-! ## The runs -/

set_option rv_sym.heap true in
/-- `S3` to the tables' loop: the bus result's words stored, `G3` and the opcodes, the tables' pointer. -/
theorem s3aW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1264 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (g340 : ∀ P, POkW env P → Goes env p i Q ret top rest regs m 340 (L170W P 0 bc pi pf)) :
    Goes env p i Q ret top rest regs m 276 (I138W bc pi pf) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, h18a, h18b, hLS, hO, h23, h12, h11, -, hR⟩, g, bus, tk, ⟨hRun, hT⟩, hGh,
    hFr, hBus, hRB⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize := pfOwned hC hB
  have hOp := opW_of hFr.1 (s3_tables hGh.1.choose_spec)
  have hbo := bcOwned hC hB
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = M.getMem (top + 18446744073709551056#64) ∧ R .x12 = M.getMem (top + 18446744073709551064#64) ∧
      R .x11 = M.getMem (top + 18446744073709551072#64) := ⟨hR2, hR8, h22, h23, h12, h11⟩
  clear hR2 hR8 h22 h23 h12 h11
  have hX := PLift.up (And.intro hLS (And.intro hO (And.intro hR hpM)))
  have hY := PLift.up (And.intro hRun (And.intro hT (And.intro hGh (And.intro hFr (And.intro hBus
    (And.intro hRB (And.intro hOp hbo)))))))
  clear hLS hO hR hpM hRun hT hGh hFr hBus hRB hOp hbo
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [340, 352]
  all_goals
    obtain ⟨hLS, hO, hR, hpM⟩ := hX.down
    obtain ⟨⟨lm, hLay⟩, -, -⟩ := id hLS
    have e6 : M.getMem (top + 18446744073709550880#64) = 6#64 := by
      have := hLay.1.2.2.1
      rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
      simpa only [BitVec.reduceAdd] using this
  · exact absurd (e6.symm.trans hc) (by decide)
  · obtain ⟨hRun, hT, hGh, hFr, hBus, hRB, hOp, hbo⟩ := hY.down
    obtain ⟨hB', hA⟩ := BaseM.stores (X := M)
      [18446744073709550496#64, 18446744073709550456#64, 18446744073709550464#64, 18446744073709550416#64,
        18446744073709550488#64, 18446744073709550472#64, 18446744073709550480#64, 18446744073709551280#64,
        18446744073709551288#64, 18446744073709550408#64, 18446744073709550448#64, 18446744073709550440#64,
        18446744073709550432#64, 18446744073709550424#64]
      [M.getMem (top + 18446744073709551064#64), R .x18, M.getMem (top + 18446744073709551072#64), R .x25,
        M.getMem (top + 18446744073709551120#64), M.getMem (top + 18446744073709551136#64),
        M.getMem (top + 18446744073709551144#64), M.getMem (top + 18446744073709551088#64),
        M.getMem (top + 18446744073709551096#64), M.getMem (top + 18446744073709551080#64), R .x20, R .x21, R .x24,
        R .x27] hB hpO (by frame_ok) hlim
    have hLS' := hLS.keep hA (by omega) fun b h1 h2 => stores_lay (by omega) _ _ (by off_lay) b h1 h2
    have hM3 := m3_intro hR hA hLS' (by rd; exact ⟨h18a, h18b⟩) (by rd; exact hO.mono hA.next) (by rd) (by rd) (by rd)
      (by rd) (by rd)
    have hG3 := g3_intro hRB hFr hA (by omega) hal
      (fun b h1 h2 => stores_keep (lo := 752) (hi := 560) (by omega) _ _ (s3offs (.inl rfl)) b h1 h2)
      (fun b h1 h2 => stores_keep (lo := 368) (hi := 336) (by omega) _ _ (s3offs (.inr (.inl rfl))) b h1 h2)
      (hLay.2.2.2.2.2.2.1) hC.bc.2.1 hbo (by rd) (by rd) (by rd) (by rd) (by rd) (by rd) (by rd) (by rd) (by rd)
      (by rd)
    have hT' := S2P.trAt_keep hT hA
      (fun b h1 h2 => stores_keep (lo := 1112) (hi := 752) (by omega) _ _ (s3offs (.inr (.inr rfl))) b h1 h2)
      (by omega) hB.2.2.2 hpO
    obtain ⟨hb, -, -⟩ := Layout.FormReprT.vecT_buf hLay.1.1
    rw [hLay.1.2.2.1, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc] at hb
    simp only [BitVec.reduceAdd] at hb
    have hP : POkW env (M.getMem (top + 18446744073709550872#64)) := by
      rcases hb with h0 | ⟨h1, h2, h3⟩
      · simp at h0
      · unfold Env.Live at h2; simp only [BitVec.toNat_ofNat] at h2; exact ⟨h1, by omega, h3⟩
    have hP' := hP
    obtain ⟨p1, p2, p3⟩ := hP'
    have := hW.heapEnd_le
    refine g340 _ hP _ _ ⟨⟨⟨⟨rfl, rfl, hB', OpeningsT.keep hpM hpO hA⟩, rfl, hM3⟩, by decide, ?_, ?_⟩,
      ⟨g, bus, tk, ⟨hRun, hT'⟩, hGh, hBus, hG3⟩, hOp.keep hA, rfl⟩
    · show (M.getMem (top + 18446744073709550872#64) + 72#64).toNat = _
      rw [toNat_add_ofNat (by omega)]
    · show (M.getMem (top + 18446744073709550872#64) + 72#64 +
        (M.getMem (top + 18446744073709550880#64) <<< 6 + M.getMem (top + 18446744073709550880#64) <<< 4)).toNat = _
      rw [e6, show (6#64 : Word) <<< 6 + 6#64 <<< 4 = 480#64 from by decide, BitVec.add_assoc,
        show (72#64 : Word) + 480#64 = 552#64 from rfl, toNat_add_ofNat (by omega)]

/-- The tables' loop with `k` tables left. -/
def TabIW (env : Env) (bc : Model.BytecodeRust) (pi : List (BitVec 8)) (pf : Proof) (ret top : Word)
    (regs : Reg → Word) (m : MachineState) (P : Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  L170W P (6 - k) bc pi pf env ret top regs m R M ∧ 1 ≤ k ∧ k ≤ 6

/-- **The tables' loop** (steps 170 to 175), `n_constraints` of each table's opcode added up, to step 176. -/
theorem s3loopW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK : Nat} (hnK : 1264 + needK ≤ need)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {P : Word} (hP : POkW env P)
    (g352 : Goes env p i Q ret top rest regs m 352 (C3W bc pi pf)) :
    Goes env p i Q ret top rest regs m 340 (L170W P 0 bc pi pf) := by
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  have hhe := hW.heapEnd_le
  have hnc' := ncW hnc
  obtain ⟨p1, p2, p3⟩ := hP
  suffices h : ∀ k R M, TabIW env bc pi pf ret top regs m P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 340, ret, top⟩ :: rest, R, M⟩ from
    fun R M hI => h 6 R M ⟨hI, by omega, by omega⟩
  refine Total.loop (I := rvIsa) (TabIW env bc pi pf ret top regs m P) fun k R M hI ih => ?_
  show rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 340, ret, top⟩ :: rest, R, M⟩
  obtain ⟨⟨⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hM3⟩, hj, h19, h20⟩, hF, hOp, h24⟩, hk1, hk6⟩ := hI
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize := pfOwned hC hB
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hop : M.getMem (R .x19) = BitVec.ofNat 64 (6 - k) := by
    rw [← hOp.2 (6 - k) (by omega)]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [h19, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hX := PLift.up (And.intro hM3 hpM)
  have hY := PLift.up (And.intro hF hOp)
  clear hM3 hpM hF hOp
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [340, 352] with [hL, hlim] using [hnc']
  all_goals
    obtain ⟨hM3, hpM⟩ := hX.down
    obtain ⟨hF, hOp⟩ := hY.down
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => ha.elim) hret1_17 hret1_15 hlim
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => ha.elim) hret1_17 hret1_15 hlim
    have hM3' := hM3.keep hA1 (by omega) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hF' := F3.keep hC hB hM3 hA1 (by omega) hal (fun a h1 h2 => hr1 a (by omega) fun h => h) rfl rfl rfl hF
    have hOp' := hOp.keep hA1
    have hq := ncQ hret1_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq
    rw [hop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hq
  · have e : (R .x19 + 80#64).toNat = (R .x19).toNat + 80 := toNat_add_ofNat (by omega)
    have hk : 2 ≤ k := by
      refine Nat.not_lt.1 fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [e, h19, h20]; omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨⟨rfl, rfl, hB1, OpeningsT.keep hpM hpO hA1⟩, rfl, hM3'⟩, by omega,
      by show (R .x19 + 80#64).toNat = _; rw [e, h19]; omega, h20⟩, hF', hOp', ?_⟩, by omega, by omega⟩
    show r1 .x10 + R .x24 = _
    rw [hq, h24, show 6 - (k - 1) = 6 - k + 1 by omega]
    exact nCs_succ _ (by omega)
  · have e : (R .x19 + 80#64).toNat = (R .x19).toNat + 80 := toNat_add_ofNat (by omega)
    have hk : 6 - k = 5 := by
      have := congrArg BitVec.toNat hc
      rw [e, h19, h20] at this; omega
    refine g352 _ _ ⟨⟨⟨rfl, rfl, hB1, OpeningsT.keep hpM hpO hA1⟩, rfl, hM3'⟩, hF', ?_⟩
    show r1 .x10 + R .x24 = _
    rw [hq, h24, hk]
    exact nCs_succ 5 (by decide)

/-- Five powers. -/
theorem powersM_five (b : Model.Limbs) : (Model.powersM b 5).length = 5 := rfl

/-- **A fresh nonempty `Vec<E>` is live.** -/
theorem eVec_of_fresh {M M' : MachineState} {a : Word} {xs : List E} (h : Spec.Multilinear.FreshVecE env M M' a xs)
    (hn : 0 < xs.length) : Spec.Bus.EVecAt env M' a xs := by
  obtain ⟨ptr, cap, hv, hf⟩ := h
  refine ⟨ptr, cap, hv, ?_⟩
  have hle := hv.len_le
  simp only [List.length_map] at hle ⊢
  rcases hf with h0 | ⟨-, h2⟩
  · omega
  · unfold Env.Live; simp only [Layouts.E.byteSize] at h2 ⊢; omega

set_option rv_sym.heap true in
/-- `S3` from step 176: `grinding_bits` (`0` bits), `grind_check` (passes), `sample`, `powers`. -/
theorem s3cW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needC needS needW : Nat} (hnG : 1264 + needG ≤ need) (hnC : 1264 + needC ≤ need)
    (hnS : 1264 + needS ≤ need) (hnW : 1264 + needW ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needG)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needC)
    (hgcF : GrindCheck.spec env p L.grindCheck.idx needC)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS) (hsaF : Sample.spec env p L.sample.idx needS)
    (hpw : Field.PowersT.SpecT env p L.powers.idx needW)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (g504 : Goes env p i Q ret top rest regs m 504 (I252W bc pi pf)) :
    Goes env p i Q ret top rest regs m 352 (C3W bc pi pf) := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hlay := env.layout
  have htop := hW.top_le
  obtain ⟨⟨⟨hR2, hR8, hB, hpM⟩, h22, hM3⟩, ⟨g, bus, tk, ⟨hRun, hT⟩, hGh, hBus, hG⟩, h24⟩ := hI
  have hgb' := gbW hgb
  have hgc' := gcW hgc hgcF (by omega : 1264 ≤ top.toNat) tk
  have hsa' := saW hsa hsaF (by omega : 1264 ≤ top.toNat) tk.sponge
  have hpw' := pwW hpw hlim htop hal
  have hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize := pfOwned hC hB
  have hRR : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 := ⟨hR2, hR8, h22⟩
  clear hR2 hR8 h22
  have hX := PLift.up (And.intro hM3 hpM)
  have hY := PLift.up (And.intro hRun (And.intro hT (And.intro hGh (And.intro hBus (And.intro hG h24)))))
  clear hM3 hpM hRun hT hGh hBus hG h24
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hwS' : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 80 ≤ 0xc0000000 := by omega
  clear hwS
  rv_introT hRR
  rv_symT hp stop [384, 504] with [hL, hlim] using [hgb', hgc', hsa', hpw']
  all_goals
    obtain ⟨hM3, hpM⟩ := hX.down
    obtain ⟨hRun, hT, hGh, hBus, hG, h24⟩ := hY.down
    obtain ⟨hB1, hA1⟩ := hB.callKeep hpO hret1_14 (fun a ha => ha.elim) hret1_17 hret1_15 hlim
    obtain ⟨-, -, hr1⟩ := mem_call hB.1 hret1_14 (fun a ha => ha.elim) hret1_17 hret1_15 hlim
    have hM31 := hM3.keep hA1 (by omega) fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by unfold FrameW at hb; rw [esp]; omega))
    have hpO1 := hA1.owned_keep hpO
    have hT1 := trK hC hB hA1 (by omega) (fun b h1 h2 => hr1 b (by omega) fun h => h) hT
    have hG1 := g3K hC hB hM3 hA1 (by omega) hal (fun a h1 h2 _ => hr1 a (by omega) fun h => h) hG
    have hq1 := gbQ hret1_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq1
    rw [h24, show BinOp.ult.eval (0#64) (2#64 + 3#64) + 18446744073709551615#64 = 0#64 from by decide,
      show (2#64 + 2#64 : Word) = 4#64 from rfl, gb_four] at hq1
  · unfold GcPreW
    refine ⟨by unfold GcPre; exact ⟨rfl, rfl, hB1.2.1, hB1.2.2.1⟩, hT1, ?_⟩
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hq1]
    rfl
  all_goals
    have hpost := hret2_16
    unfold GcPostW at hpost
    obtain ⟨hpost, h10, hT2⟩ := hpost
    unfold GcPost at hpost
    obtain ⟨hT2', hO2, h3282⟩ := hpost
    obtain ⟨hB2, hA2⟩ := BaseM.call hB1 hret2_14 (fun a ha => by have := gcOut (by omega) rfl ha; omega)
      hret2_17 hret2_15 hlim hT2' hO2 h3282
    obtain ⟨-, -, hr2⟩ := mem_call hB1.1 hret2_14 (fun a ha => by have := gcOut (by omega) rfl ha; omega)
      hret2_17 hret2_15 hlim
    have hM32 := hM31.keep hA2 (by omega) fun b hb => hr2 b (by unfold FrameW at hb; omega) fun ho => by
      have := gcOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hpO2 := hA2.owned_keep hpO1
    have hnx2 : (env.next m2).toNat ≤ env.heapEnd.toNat := hB2.1.1.2.1
    have hG2 := g3K hC hB1 hM31 hA2 (by omega) hal (fun a h1 h2 h3 => hr2 a (by omega) fun ho => by
      have := gcOut (by omega) rfl ho; omega) hG1
  · unfold SaPreW
    exact ⟨by unfold SaPre; exact ⟨rfl, rfl, hB2.2.1.1, hB2.2.2.1.sponge⟩, hT2.sponge⟩
  · unfold PwPreW
    refine ⟨by unfold PwPre; exact ⟨rfl, rfl⟩, ?_⟩
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [h24]
    rfl
  · have hS3 := hret3_16
    unfold SaPostW at hS3
    obtain ⟨hS3, q10, q11, hSp⟩ := hS3
    unfold SaPost at hS3
    have et : (tr top).toNat = top.toNat - 1112 := by tn
    have hq := hB2.2.2.2
    have hpq : (regs .x13).toNat + 48 ≤ (env.next m2).toNat ∨ top.toNat ≤ (regs .x13).toNat := hpO2.1
    have hpq2 : (regs .x13).toNat + 48 < 2 ^ 64 := hpO2.2
    obtain ⟨hT3, hO3, h3283⟩ := hB2.2.1.frameS hS3 hB2.2.2.1 hret3_14 hnx2 (by rw [esp]; omega)
      (fun ho => by have := saOut (by omega) rfl ho; rw [toNat_add_ofNat (by omega)] at this; omega)
      (fun k hk ho => by
        have := saOut (by omega) rfl ho
        rw [hq, toNat_add_ofNat (by omega)] at this
        rcases hk with rfl | rfl <;> omega)
    obtain ⟨hB3, hA3⟩ := BaseM.call hB2 hret3_14 (fun a ha => by have := saOut (by omega) rfl ha; omega)
      hret3_17 hret3_15 hlim hT3 hO3 h3283
    obtain ⟨-, -, hr3⟩ := mem_call hB2.1 hret3_14 (fun a ha => by have := saOut (by omega) rfl ha; omega)
      hret3_17 hret3_15 hlim
    have hM33 := hM32.keep hA3 (by omega) fun b hb => hr3 b (by unfold FrameW at hb; omega) fun ho => by
      have := saOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hpO3 := hA3.owned_keep hpO2
    have hG3 := g3K hC hB2 hM32 hA3 (by omega) hal (fun a h1 h2 h3 => hr3 a (by omega) fun ho => by
      have := saOut (by omega) rfl ho; omega) hG2
    have hPS : ProofSafe env m2 (sp top) (tr top) := by
      have h := hO2.2
      unfold ProofSafe proofAddr Env.Live
      simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize] at h ⊢
      rcases h.1 with h' | h'
      · exact .inl h'
      · exact .inr h'
    have hT3' : TranscriptAt env m3 (tr top) { tk with sponge := tk.sponge.sample.2 } :=
      hT2.through (top := sp top) hSp (by simp only [Layouts.Transcript.byteSize]; omega) (by tn) hPS hA3.next
        hnx2 (by tn) fun b hb1 hb2 => by
          rcases hb2 with hb2 | hb2
          · exact hA3.below b hb2
          · exact hr3 b (by rw [esp] at hb2; omega) fun ho => hb1 ho
    have hP4 := hret4_16
    unfold PwPostW at hP4
    obtain ⟨hpost, hFr⟩ := hP4
    unfold PwPost at hpost
    obtain ⟨hV, hLen⟩ := hpost
    obtain ⟨hB4, hA4⟩ := hB3.callKeep hpO3 hret4_14 (fun a ha => by have := pwOut (by omega) rfl ha; omega)
      hret4_17 hret4_15 hlim
    obtain ⟨-, -, hr4⟩ := mem_call hB3.1 hret4_14 (fun a ha => by have := pwOut (by omega) rfl ha; omega)
      hret4_17 hret4_15 hlim
    have hM34 := hM33.keep hA4 (by omega) fun b hb => hr4 b (by unfold FrameW at hb; omega) fun ho => by
      have := pwOut (by omega) rfl ho; unfold FrameW at hb; omega
    have hG4 := g3K hC hB3 hM33 hA4 (by omega) hal (fun a h1 h2 h3 => hr4 a (by omega) fun ho => by
      have := pwOut (by omega) rfl ho; omega) hG3
    have hT4 := trK hC hB3 hA4 (by omega) (fun b h1 h2 => hr4 b (by omega) fun ho => by
      have := pwOut (by omega) rfl ho; omega) hT3'
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hFr
    rw [q10, q11] at hFr
    have hEV := eVec_of_fresh hFr (by rw [List.length_map, powersM_five]; decide)
    exact g504 _ _ ⟨⟨⟨rfl, rfl, hB4, OpeningsT.keep hpM hpO (hA1.trans (hA2.trans (hA3.trans hA4)))⟩, rfl, rfl,
      hM34.1, hM34.2.1, hM34.2.2.1, hM34.2.2.2.1, hM34.2.2.2.2, hV, hLen⟩, g, bus, _, _,
      ⟨RunEq.kTab (s3_tables hGh.1.choose_spec) hRun, hT4⟩, hGh, hG4.1, hBus, hEV, hG4.2.1, hG4.2.2.1,
      hG4.2.2.2.1, hG4.2.2.2.2.1, hG4.2.2.2.2.2⟩
  · exact absurd h10 hc

/-- **`S3W`**: the bus result's words, `n_constraints`, the grind, `xi`, `powers`, functionally. -/
theorem s3W (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needK needG needC needS needW : Nat} (hnK : 1264 + needK ≤ need) (hnG : 1264 + needG ≤ need)
    (hnC : 1264 + needC ≤ need) (hnS : 1264 + needS ≤ need) (hnW : 1264 + needW ≤ need)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needK)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needG)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needC)
    (hgcF : GrindCheck.spec env p L.grindCheck.idx needC)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS) (hsaF : Sample.spec env p L.sample.idx needS)
    (hpw : Field.PowersT.SpecT env p L.powers.idx needW) :
    S3W env p i need := by
  intro bc pi pf Q ret top rest regs m hstop hstk h16 hW h2 hC _ _ houts
  have g504 : Goes env p i Q ret top rest regs m 504 (I252W bc pi pf) := houts (504, I252W) (by simp)
  exact s3aW p i L hp hstk (by omega) h16 hW hC fun P hP =>
    s3loopW p i L hp hL hnK hnc hstop hstk h16 hW hC hP
      (s3cW p i L hp hL hnG hnC hnS hnW hgb hgc hgcF hsa hsaF hpw hstop hstk h16 hW hC g504)

end Rv64mc.Proof.WalkW

/-- info: 'Rv64mc.Proof.WalkW.s3W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkW.s3W
