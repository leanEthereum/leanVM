/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TermPre

  **The terminal loop's reads from the entry** (`campaign/faithful/maps/table_sumcheck.md`, `TM k`): a memory kept
  since the terminal's entry (`Kt`) agrees with the entry's memory outside what `table_sumcheck` may write
  (`kt_frame`), so the inputs read at the entry are read there too; the frame's words are those at the terminal's
  entry (`kt_fw`); the cursor's bound from `Pre`'s sum of the constraints' counts. Together, `TmH` for the loop's data
  `tf0` built from the rows' exit (`tmh_mk`).

  ## Main results

  * `kt_frame`, `kt_fw`, `kt_z`, `kt_blk`, `nW_of`, `nW_blk`, `tacc_snd`, `tacc_le`
  * `trd_fps`, `trd_cur`, `trd_op`, `trd_nk`, `trd_w`, `trd_row`, `trd_fm`: `TRd`'s fields
  * `tmh_mk`: `TmH` for `tf0`

  ## Main definitions

  * `tf0`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TermAll
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowJoin
import Rv64mcFaithful.ProofF.Multilinear.EqAbove.Cut
import Rv64mcFaithful.ProofF.Bus.Framework.Basic

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (ESliceH)
open Rv64mc.Spec.Transcript (Apart)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.ProofF.Multilinear.EqAbove (eslice_frame eslice_drop)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link)

variable {env : EnvH} {L : Link} {ret top : Word}

section Kt

variable {Out : Word → Prop} {live lv : List Hole} {c : Tf} {τ : Nat} {regs : Reg → Word} {m M M' : MachineState}
  {R : Word} {z : Nat}

/-- **A memory kept since the terminal's entry agrees with the entry's** outside what `table_sumcheck` may write:
the loop's writes lie inside it, and so do the frame's words the entry stores. -/
theorem kt_frame (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (hx2 : regs .x2 = top)
    (hl0 : ∀ b ∈ live, b ∈ c.lv0) (hM' : Mx env (TrOut regs m) live lv τ top ret regs m M')
    (hK : Kt env top Out c M) (hM0 : c.M0 = zM L top R z M') :
    FrameW (MayWriteH env.stackLimit env.alloc live [] top (TrOut regs m)) m M := by
  intro y hy
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hM'.2.2.2.2.1
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have a1 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := toNat_neg rfl (by omega)
  have a2 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have a3 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := toNat_neg rfl (by omega)
  have hys : ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat) := fun h => hy (.inl h)
  have e : (zM L top R z M').getMem y = M'.getMem y := by
    unfold zM
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  refine (hK y ?_).trans (((congrArg (fun M => M.getMem y) hM0).trans e).trans (hM'.2.1 y (by rw [hx2]; exact hy)))
  rintro ((h | ⟨h1, h2⟩) | h)
  · rcases stepW_lv h hl0 with ⟨h1, h2⟩ | h | h | ⟨h1, h2, hp⟩
    · exact hys ⟨h1, by omega⟩
    · exact h.elim
    · exact hy (.inr (.inr (.inl h)))
    · exact hy (.inr (.inr (.inr ⟨h1, h2, hp⟩)))
  · exact hys ⟨by omega, by omega⟩
  · exact h.elim

/-- **A frame word above `sp`**, outside the loop's scratch and the entry's three stores, reads as before the
terminal's entry. -/
theorem kt_fw (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (hW : WindowsH env top M')
    (hK : Kt env top Out c M) (hM0 : c.M0 = zM L top R z M') {y : Word} (h1 : top.toNat - 576 ≤ y.toNat)
    (h2 : y.toNat < top.toNat) (h3 : ¬ (top.toNat - 192 ≤ y.toNat ∧ y.toNat < top.toNat - 144))
    (h4 : y.toNat ≠ top.toNat - 216) (h5 : y.toNat ≠ top.toNat - 208) (h6 : y.toNat ≠ top.toNat - 224) :
    M.getMem y = M'.getMem y := by
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have a1 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := toNat_neg rfl (by omega)
  have a2 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have a3 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := toNat_neg rfl (by omega)
  have e : (zM L top R z M').getMem y = M'.getMem y := by
    unfold zM
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  refine (hK y ?_).trans ((congrArg (fun M => M.getMem y) hM0).trans e)
  rintro ((h | h) | h)
  · rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
    · omega
    · exact h
    · omega
    · omega
  · exact h3 h
  · exact h

/-- **The entry's three stores**, read at a memory kept since the terminal's entry. -/
theorem kt_z (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (hW : WindowsH env top M')
    (hK : Kt env top Out c M) (hM0 : c.M0 = zM L top R z M') :
    M.getMem (top + 18446744073709551400#64) = R ∧
      M.getMem (top + 18446744073709551408#64) = L.d_c48_401b839e.hi + L.d_c48_401b839e.lo ∧
      M.getMem (top + 18446744073709551392#64) = BitVec.ofNat 64 z := by
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have a1 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := toNat_neg rfl (by omega)
  have a2 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have a3 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := toNat_neg rfl (by omega)
  have nY : ∀ y : Word, top.toNat - 576 ≤ y.toNat → y.toNat < top.toNat →
      ¬ (top.toNat - 192 ≤ y.toNat ∧ y.toNat < top.toNat - 144) → ¬ (YT env top c.lv0 y ∨ False) := by
    intro y h1 h2 h3
    rintro ((h | h) | h)
    · rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
      · omega
      · exact h
      · omega
      · omega
    · exact h3 h
    · exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [hK _ (nY _ (by omega) (by omega) (by omega)), hM0]
    unfold zM
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [hK _ (nY _ (by omega) (by omega) (by omega)), hM0]
    unfold zM
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [hK _ (nY _ (by omega) (by omega) (by omega)), hM0]
    unfold zM
    rw [MachineState.getMem_setMem_eq]

end Kt

/-- **An input range kept at the entry and apart from the transcript** is outside what `table_sumcheck` may write. -/
theorem nW_of {live : List Hole} {regs : Reg → Word} {m : MachineState} {a : Word} {n : Nat}
    (hK : KeptH env live [] top a n) (hA : n = 0 ∨ Apart a n (trAddr regs m) GenF.Layouts.Transcript.byteSize) :
    ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + n →
      ¬ MayWriteH env.stackLimit env.alloc live [] top (TrOut regs m) y := by
  intro y h1 h2 h
  have hk := hK y h1 h2
  rcases h with h | h | h | h
  · exact hk (.inl h)
  · rcases hA with hA | hA
    · omega
    · simp only [TrOut, Apart] at h hA; omega
  · exact hk (.inr (.inr (.inl h)))
  · exact hk (.inr (.inr (.inr h)))

/-- The cursor after `k` tables: the sum of their constraints' counts. -/
theorem tacc_snd (c : Tf) (k : Nat) : (tacc c k).2 = ((c.X.take k).map fun x => x.1.1.1.nConstraints).sum := by
  unfold tacc
  suffices h : ∀ (l : List (((Model.TableRust × (List E × List E)) × List Form) × E)) (acc : E × Nat),
      (l.foldl (termStep c.cps c.fps) acc).2 = acc.2 + (l.map fun x => x.1.1.1.nConstraints).sum by
    rw [h]; simp
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    simp only [termStep]
    omega

/-- The zip's tables are a prefix of the tables. -/
theorem zip4_prefix {α β γ δ : Type} (a : List α) (b : List β) (c : List γ) (d : List δ) :
    (((a.zip b).zip c).zip d).map (fun x => x.1.1.1) <+: a := by
  induction a generalizing b c d with
  | nil => simp
  | cons x a ih =>
    cases b with
    | nil => simp
    | cons y b =>
      cases c with
      | nil => simp
      | cons u c =>
        cases d with
        | nil => simp
        | cons v d =>
          simp only [List.zip_cons_cons, List.map_cons]
          exact List.cons_prefix_cons.2 ⟨rfl, ih b c d⟩

section Rd

variable {live : List Hole} {regs : Reg → Word} {m M : MachineState}

/-- **The form powers**, read at a memory agreeing with the entry's outside `table_sumcheck`'s writes. -/
theorem trd_fps {fps : List E} (h : ESliceH env top (regs .x29) (regs .x30) fps m)
    (hK : KeptH env live [] top (regs .x29) (GenF.Layouts.E.byteSize * fps.length))
    (hA : fps = [] ∨ Apart (regs .x29) (GenF.Layouts.E.byteSize * fps.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hF : FrameW (MayWriteH env.stackLimit env.alloc live [] top (TrOut regs m)) m M) (h576 : 576 ≤ top.toNat) :
    ESliceH env (top + 18446744073709551040#64) (regs .x29) (regs .x30) fps M :=
  eslice_frame h hF (fun a h1 h2 => nW_of hK (hA.imp (fun e => by simp [e]) id) a h1
    (by simp only [GenF.Layouts.E.byteSize]; omega)) (by rw [toNat_neg rfl (by omega)]; omega)

/-- **The constraint powers from the cursor `cur`**, `n` of them. -/
theorem trd_cur {cps : List E} (h : ESliceH env top (regs .x17) (regs .x28) cps m)
    (hK : KeptH env live [] top (regs .x17) (GenF.Layouts.E.byteSize * cps.length))
    (hA : cps = [] ∨ Apart (regs .x17) (GenF.Layouts.E.byteSize * cps.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hF : FrameW (MayWriteH env.stackLimit env.alloc live [] top (TrOut regs m)) m M) (h576 : 576 ≤ top.toNat)
    {cur n : Nat} (hcn : cur + n ≤ cps.length) :
    ESliceH env (top + 18446744073709551040#64) (regs .x17 + BitVec.ofNat 64 cur <<< 4) (BitVec.ofNat 64 n)
      ((cps.drop cur).take n) M := by
  have h' : ESliceH env (top + 18446744073709551040#64) (regs .x17) (regs .x28) cps M :=
    eslice_frame h hF (fun a h1 h2 => nW_of hK (hA.imp (fun e => by simp [e]) id) a h1
      (by simp only [GenF.Layouts.E.byteSize]; omega)) (by rw [toNat_neg rfl (by omega)]; omega)
  rw [h.1] at h'
  have hd := eslice_drop h' (v := cur) (by omega) (le_refl _)
  have := Framework.eslice_take hd (n := n) (by rw [List.length_drop]; omega)
  exact this

/-- **Table `k`'s opcode**, read at a memory agreeing with the entry's, with its window and its readability by a
callee at `sp`. -/
theorem trd_op {tables : List Model.TableRust} {Mw : MachineState} (hM' : WindowsH env top Mw)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    {lv0 : List Hole} (hl0 : ∀ b ∈ live, b ∈ lv0)
    (hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0)
    (hKt : tables = [] ∨ (regs .x11).toNat % 8 = 0 ∧
      KeptH env live [] top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hRt : tables = [] ∨ ReadAtH live top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hop : ∀ k (h : k < tables.length), tables[k].opcode < 6 ∧
      m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * k + GenF.Layouts.Table.opcode)) =
        BitVec.ofNat 64 tables[k].opcode)
    (hAt : tables = [] ∨ Apart (regs .x11) (GenF.Layouts.Table.byteSize * tables.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hTr : (regs .x11).toNat + GenF.Layouts.Table.byteSize * tables.length < 2 ^ 64)
    (hF : FrameW (MayWriteH env.stackLimit env.alloc live [] top (TrOut regs m)) m M)
    (k : Nat) (hk : k < tables.length) :
    M.getMem (regs .x11 + BitVec.ofNat 64 (80 * k) + 72#64) = BitVec.ofNat 64 tables[k].opcode ∧
      tables[k].opcode < 6 ∧ inWindow (regs .x11 + BitVec.ofNat 64 (80 * k) + 72#64) 8 = true ∧
      (regs .x11 + BitVec.ofNat 64 (80 * k) + 72#64).toNat % 8 = 0 ∧
      ReadAtH lv0 (top + 18446744073709551040#64)
        (regs .x11 + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 GenF.Layouts.Table.opcode) 8 := by
  have hne : tables ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hal, hKt'⟩ := hKt.resolve_left hne
  have hA := hAt.resolve_left hne
  obtain ⟨-, hR⟩ := hRt.resolve_left hne
  simp only [GenF.Layouts.Table.byteSize] at hKt' hA hR hTr
  have e0 : regs .x11 + BitVec.ofNat 64 (80 * k) + 72#64 = regs .x11 + BitVec.ofNat 64 (80 * k + 72) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e : (regs .x11 + BitVec.ofNat 64 (80 * k + 72)).toNat = (regs .x11).toNat + (80 * k + 72) :=
    toNat_off (by omega)
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hw : inWindow (regs .x11 + BitVec.ofNat 64 (80 * k + 72)) 8 = true := by
    rcases hR with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
    · exact hM'.stackObj (by rw [e]; omega) (by rw [e]; omega)
    · have := hblk b hb; exact hM'.heap (by rw [e]; omega) (by rw [e]; omega)
  have hnW := nW_of (n := 80 * tables.length) hKt' (.inr hA) (regs .x11 + BitVec.ofNat 64 (80 * k + 72))
    (by omega) (by omega)
  have hv := (hop k hk).2
  simp only [GenF.Layouts.Table.byteSize, GenF.Layouts.Table.opcode] at hv
  refine ⟨by rw [e0, hF _ hnW, hv], (hop k hk).1, by rw [e0]; exact hw, by rw [e0, e]; omega, ?_⟩
  simp only [GenF.Layouts.Table.opcode]
  refine ⟨by rw [e0, e]; omega, ?_⟩
  rcases hR with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
  · exact .inl ⟨by rw [e0, e]; omega, by rw [e0, e]; omega⟩
  · exact .inr ⟨b, hl0 b hb, by rw [e0, e]; omega, by rw [e0, e]; omega⟩

/-- **`N_CONSTRAINTS[opcode]`** in the static data, for an opcode below 6. -/
theorem trd_nk {NP : Word} (hNC : ∀ k, k < 6 → (NP + BitVec.ofNat 64 (8 * k),
      BitVec.ofNat 64 (Model.nConstraintsRust.getD k 0)) ∈ env.data ∧
      inWindow (NP + BitVec.ofNat 64 (8 * k)) 8 = true ∧ (NP + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    (hS : env.Static M) {t : Model.TableRust} (ht : t.opcode < 6) :
    M.getMem (NP + BitVec.ofNat 64 t.opcode <<< 3) = BitVec.ofNat 64 t.nConstraints ∧
      inWindow (NP + BitVec.ofNat 64 t.opcode <<< 3) 8 = true ∧
      (NP + BitVec.ofNat 64 t.opcode <<< 3).toNat % 8 = 0 := by
  obtain ⟨hd, hw, ha⟩ := hNC _ ht
  rw [ofNat_shl3 (by omega)]
  exact ⟨env.static_data M hS _ hd, hw, ha⟩

/-- **A word of a block in use at the terminal's entry**, inside the heap, reads as at the entry. -/
theorem kt_blk {Out : Word → Prop} {c : Tf} {M M' : MachineState} {R : Word} {z : Nat}
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (hW : WindowsH env top M')
    (hK : Kt env top Out c M) (hM0 : c.M0 = zM L top R z M') {b : Hole} (hb : b ∈ c.lv0)
    (hbb : env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top) {y : Word} (hm : b.Mem y.toNat) :
    M.getMem y = M'.getMem y := by
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  simp only [Hole.Mem, Hole.stop] at hm
  have a1 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := toNat_neg rfl (by omega)
  have a2 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  have a3 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := toNat_neg rfl (by omega)
  have e : (zM L top R z M').getMem y = M'.getMem y := by
    unfold zM
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  refine (hK y ?_).trans ((congrArg (fun M => M.getMem y) hM0).trans e)
  rintro ((h | ⟨a, b⟩) | h)
  · rcases h with ⟨a, b⟩ | h | ⟨a, b⟩ | ⟨a, b, hp⟩
    · omega
    · exact h
    · omega
    · exact hp ⟨_, hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · omega
  · exact h

theorem ofs2 {q : Word} {a b : Nat} (h : q.toNat + a + b < 2 ^ 64) :
    q + BitVec.ofNat 64 a + BitVec.ofNat 64 b = q + BitVec.ofNat 64 (a + b) ∧
      (q + BitVec.ofNat 64 (a + b)).toNat = q.toNat + (a + b) := by
  refine ⟨?_, toNat_off (by omega)⟩
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The weights**, kept in their block. -/
theorem trd_w {M M' : MachineState} (hW : WindowsH env top M') {ws : List E} {wp : Word} (hwt : WtAt M' wp ws)
    (hb : env.alloc.bottom ≤ wp.toNat) (hbt : wp.toNat + 16 * ws.length ≤ env.alloc.top) (ha : wp.toNat % 8 = 0)
    (hk : ∀ y : Word, wp.toNat ≤ y.toNat → y.toNat < wp.toNat + 16 * ws.length → M.getMem y = M'.getMem y)
    (k : Nat) (hk' : k < ws.length) :
    EAtH M (wp + BitVec.ofNat 64 (16 * k)) (Model.limbs ws[k]) ∧
      inWindow (wp + BitVec.ofNat 64 (16 * k)) 8 = true ∧ (wp + BitVec.ofNat 64 (16 * k)).toNat % 8 = 0 ∧
      inWindow (wp + BitVec.ofNat 64 (16 * k) + 8#64) 8 = true ∧
      (wp + BitVec.ofNat 64 (16 * k) + 8#64).toNat % 8 = 0 := by
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  obtain ⟨e8, t8⟩ := ofs2 (q := wp) (a := 16 * k) (b := 8) (by omega)
  have t0 : (wp + BitVec.ofNat 64 (16 * k)).toNat = wp.toNat + 16 * k := toNat_off (by omega)
  obtain ⟨w0, w1⟩ := hwt k hk'
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, show BitVec.ofNat 64 8 = 8#64 from rfl]
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, e8] at w1 ⊢
  refine ⟨⟨(hk _ (by omega) (by omega)).trans w0, (hk _ (by omega) (by omega)).trans w1⟩,
    hW.heap (by omega) (by omega), by omega, hW.heap (by omega) (by omega), by omega⟩

/-- **Table `k`'s row's evaluations**, kept in the rows' buffer and the row's blocks. -/
theorem trd_row {M M' : MachineState} (hW : WindowsH env top M') {rp : Word} {rows : List (List E × List E)}
    {ebs : List (List Hole)} {lv0 : List Hole} {sz : Nat} (hR : RowsOk M' rp rows ebs)
    (hrb : env.alloc.bottom ≤ rp.toNat) (hrt : rp.toNat + sz ≤ env.alloc.top) (hra : rp.toNat % 8 = 0)
    (hsz : 48 * rows.length ≤ sz)
    (hbl : ∀ b ∈ ebs.flatten, b ∈ lv0)
    (hblk : ∀ b ∈ lv0, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0)
    (hkr : ∀ y : Word, rp.toNat ≤ y.toNat → y.toNat < rp.toNat + sz → M.getMem y = M'.getMem y)
    (hkb : ∀ y : Word, (∃ b ∈ lv0, b.Mem y.toNat) → M.getMem y = M'.getMem y)
    (k : Nat) (hk : k < rows.length) (sp : Word) :
    inWindow (rp + BitVec.ofNat 64 (48 * k) + 32#64) 8 = true ∧
      (rp + BitVec.ofNat 64 (48 * k) + 32#64).toNat % 8 = 0 ∧
      inWindow (rp + BitVec.ofNat 64 (48 * k) + 40#64) 8 = true ∧
      (rp + BitVec.ofNat 64 (48 * k) + 40#64).toNat % 8 = 0 ∧
      M.getMem (rp + BitVec.ofNat 64 (48 * k) + 32#64) = M'.getMem (rp + BitVec.ofNat 64 (48 * k) + 32#64) ∧
      M.getMem (rp + BitVec.ofNat 64 (48 * k) + 40#64) = BitVec.ofNat 64 rows[k].2.length ∧
      rows[k].2.length < 2 ^ 64 ∧
      (rows[k].2 = [] ∨
        ReadAtH lv0 sp (M'.getMem (rp + BitVec.ofNat 64 (48 * k) + 32#64)) (16 * rows[k].2.length)) ∧
      (rows[k].2 = [] ∨ Layout.FormEval.RdH env sp (M'.getMem (rp + BitVec.ofNat 64 (48 * k) + 32#64))
        (16 * rows[k].2.length)) ∧
      ∀ j (hj : j < rows[k].2.length),
        EAtH M (M'.getMem (rp + BitVec.ofNat 64 (48 * k) + 32#64) + BitVec.ofNat 64 (16 * j))
          (Model.limbs rows[k].2[j]) := by
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  obtain ⟨hel, hR⟩ := hR
  obtain ⟨⟨b1, b2, -, ⟨cap, ptr, buf, eb, -, hp, hl, hlc, hc, hpc, hbuf, hebl, hel', hb2e⟩, hb⟩, -, -⟩ :=
    hR k hk (by omega)
  simp only [GenF.Layouts.VecEVecE.f1, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, List.length_map] at hp hl
  simp only [GenF.Layouts.E.byteSize, List.length_map] at hlc hpc hbuf hel'
  obtain ⟨e32, t32⟩ := ofs2 (q := rp) (a := 48 * k) (b := 32) (by omega)
  obtain ⟨e40, t40⟩ := ofs2 (q := rp) (a := 48 * k) (b := 40) (by omega)
  have a32 : rp + BitVec.ofNat 64 (48 * k) + 24#64 + 8#64 = rp + BitVec.ofNat 64 (48 * k) + 32#64 := by
    rw [BitVec.add_assoc (rp + _)]; rfl
  have a40 : rp + BitVec.ofNat 64 (48 * k) + 24#64 + 16#64 = rp + BitVec.ofNat 64 (48 * k) + 40#64 := by
    rw [BitVec.add_assoc (rp + _)]; rfl
  rw [a32] at hp
  rw [a40] at hl
  have r32 : (rp + BitVec.ofNat 64 (48 * k) + 32#64).toNat = rp.toNat + (48 * k + 32) := by
    rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, e32]; exact t32
  have r40 : (rp + BitVec.ofNat 64 (48 * k) + 40#64).toNat = rp.toNat + (48 * k + 40) := by
    rw [show (40#64 : Word) = BitVec.ofNat 64 40 from rfl, e40]; exact t40
  rw [hp]
  have hbufb : 0 < rows[k].2.length → ∃ b ∈ lv0, b.addr = ptr.toNat ∧ 16 * rows[k].2.length ≤ b.size := by
    intro h0
    rcases hbuf with ⟨h1, -⟩ | ⟨-, b, hb1, hb2, hb3⟩
    · omega
    · refine ⟨b, hbl b (List.mem_flatten.2 ⟨ebs[k], List.getElem_mem _, ?_⟩), hb2, ?_⟩
      · rw [hb]
        exact List.mem_append_right _ (by rw [hb2e, hb1]; exact List.mem_append_left _ (List.mem_singleton_self _))
      · rw [hb3]; have := le_alignSize (16 * cap); omega
  refine ⟨hW.heap (by omega) (by omega), by omega, hW.heap (by omega) (by omega), by omega,
    (hkr _ (by omega) (by omega)).trans hp, (hkr _ (by omega) (by omega)).trans hl, by omega, ?_, ?_, fun j hj => ?_⟩
  · rcases Nat.eq_zero_or_pos rows[k].2.length with h0 | h0
    · exact .inl (List.eq_nil_of_length_eq_zero h0)
    obtain ⟨b, hb0, hba, hbs⟩ := hbufb h0
    have := hblk b hb0
    exact .inr ⟨by omega, .inr ⟨b, hb0, by omega, by omega⟩⟩
  · rcases Nat.eq_zero_or_pos rows[k].2.length with h0 | h0
    · exact .inl (List.eq_nil_of_length_eq_zero h0)
    obtain ⟨b, hb0, hba, hbs⟩ := hbufb h0
    have := hblk b hb0
    exact .inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩
  · have h0 : 0 < rows[k].2.length := by omega
    obtain ⟨b, hb0, hba, hbs⟩ := hbufb h0
    have hE := (hel' j hj (by rw [hebl, List.length_map]; exact hj)).1
    rw [List.getElem_map] at hE
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at hE ⊢
    have t0 : (ptr + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0).toNat = ptr.toNat + 16 * j := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact toNat_off (by omega)
    have t8 : (ptr + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8).toNat = ptr.toNat + 16 * j + 8 := by
      rw [(ofs2 (q := ptr) (a := 16 * j) (b := 8) (by omega)).1]; exact toNat_off (by omega)
    exact ⟨(hkb _ ⟨b, hb0, by simp only [Hole.Mem, Hole.stop]; omega⟩).trans hE.1,
      (hkb _ ⟨b, hb0, by simp only [Hole.Mem, Hole.stop]; omega⟩).trans hE.2⟩

/-- **A word of a block in use at the entry, apart from the transcript**, is outside what `table_sumcheck` may
write. -/
theorem nW_blk (hW : WindowsH env top M) {b : Hole} (hb : b ∈ live)
    (hbb : env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top)
    (hA : Apart (BitVec.ofNat 64 b.addr) b.size (trAddr regs m) GenF.Layouts.Transcript.byteSize) {y : Word}
    (hm : b.Mem y.toNat) : ¬ MayWriteH env.stackLimit env.alloc live [] top (TrOut regs m) y := by
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  simp only [Hole.Mem, Hole.stop] at hm
  have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat]; omega
  rintro (⟨h1, -⟩ | h | ⟨h1, h2⟩ | ⟨-, -, hp⟩)
  · omega
  · simp only [TrOut, Apart, e] at h hA; omega
  · omega
  · exact hp ⟨b, hb, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩

set_option maxHeartbeats 400000 in -- the header's words and each form's, at the entry and kept
/-- **Table `k`'s bus forms**: the header at `x15 + 24 k`, its buffer's forms and their blocks `bs`, read at any
memory agreeing with the entry's outside `table_sumcheck`'s writes. -/
theorem trd_fm {busForms : List (List Form)} (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0)
    (hKf : busForms = [] ∨ (regs .x15).toNat % 8 = 0 ∧
      KeptH env live [] top (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length))
    (hRf : busForms = [] ∨ ReadAtH live top (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length))
    (hTf : (regs .x15).toNat + GenF.Layouts.Vec.byteSize * busForms.length < 2 ^ 64)
    (hAf : busForms = [] ∨ Apart (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (k : Nat) (hk : k < busForms.length) {bk : List Hole}
    (hf : FormsAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * k)) busForms[k] bk)
    (hbk : ∀ b ∈ bk, b ∈ live)
    (hAb : ∀ b ∈ bk, Apart (BitVec.ofNat 64 b.addr) b.size (trAddr regs m) GenF.Layouts.Transcript.byteSize) :
    ∃ bs : List (List Hole), ∀ M' : MachineState,
      FrameW (MayWriteH env.stackLimit env.alloc live [] top (TrOut regs m)) m M' →
      (regs .x15 + BitVec.ofNat 64 (24 * k)).toNat % 8 = 0 ∧
      inWindow (regs .x15 + BitVec.ofNat 64 (24 * k) + 8#64) 8 = true ∧
      inWindow (regs .x15 + BitVec.ofNat 64 (24 * k) + 16#64) 8 = true ∧
      M'.getMem (regs .x15 + BitVec.ofNat 64 (24 * k) + 16#64) = BitVec.ofNat 64 busForms[k].length ∧
      busForms[k].length ≤ 0x0555555555555555 ∧
      M'.getMem (regs .x15 + BitVec.ofNat 64 (24 * k) + 8#64) =
        m.getMem (regs .x15 + BitVec.ofNat 64 (24 * k) + 8#64) ∧
      (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * k) + 8#64)).toNat + 24 * busForms[k].length < 2 ^ 64 ∧
      ∀ j (hj : j < busForms[k].length),
        Layout.FormEval.RdH env (top + 18446744073709551040#64)
          (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * k) + 8#64) + BitVec.ofNat 64 (24 * j)) 24 ∧
        Layout.FormEval.FormAtH M' (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * k) + 8#64) +
          BitVec.ofNat 64 (24 * j)) busForms[k][j] (bs.getD j []) ∧
        ∀ b ∈ bs.getD j [], env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧
          b.addr % 8 = 0 := by
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hne : busForms ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨hal, hK⟩ := hKf.resolve_left hne
  have hA := hAf.resolve_left hne
  obtain ⟨-, hR⟩ := hRf.resolve_left hne
  simp only [GenF.Layouts.Vec.byteSize] at hK hA hR hTf hf
  obtain ⟨cap, ptr, buf, ebs, -, hp, hl, hlc, hc, hpc, hbuf, hebl, hel, hbe⟩ := hf
  simp only [GenF.Layouts.Vec.ptr] at hp
  simp only [GenF.Layouts.Vec.len] at hl
  simp only [GenF.Layouts.Form.byteSize] at hpc hbuf hel
  obtain ⟨e8, t8⟩ := ofs2 (q := regs .x15) (a := 24 * k) (b := 8) (by omega)
  obtain ⟨e16, t16⟩ := ofs2 (q := regs .x15) (a := 24 * k) (b := 16) (by omega)
  have t0 : (regs .x15 + BitVec.ofNat 64 (24 * k)).toNat = (regs .x15).toNat + 24 * k := toNat_off (by omega)
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, e8] at hp
  rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e16] at hl
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, e8, e16]
  rw [hp]
  have hw : ∀ o, o + 8 ≤ 24 * busForms.length - 24 * k →
      inWindow (regs .x15 + BitVec.ofNat 64 (24 * k + o)) 8 = true := by
    intro o ho
    have e : (regs .x15 + BitVec.ofNat 64 (24 * k + o)).toNat = (regs .x15).toNat + (24 * k + o) :=
      toNat_off (by omega)
    rcases hR with ⟨h1, h2⟩ | ⟨b, hb, h1, h2⟩
    · exact hW.stackObj (by rw [e]; omega) (by rw [e]; omega)
    · have := hblk b hb; exact hW.heap (by rw [e]; omega) (by rw [e]; omega)
  have hnW : ∀ o, o < 24 → ¬ MayWriteH env.stackLimit env.alloc live [] top (TrOut regs m)
      (regs .x15 + BitVec.ofNat 64 (24 * k + o)) := fun o ho =>
    nW_of (n := 24 * busForms.length) hK (.inr hA) _ (by rw [toNat_off (by omega)]; omega)
      (by rw [toNat_off (by omega)]; omega)
  -- the buffer's block
  have hbufb : 0 < cap → ∃ b ∈ live, b.addr = ptr.toNat ∧ 24 * cap ≤ b.size ∧
      Apart (BitVec.ofNat 64 b.addr) b.size (trAddr regs m) GenF.Layouts.Transcript.byteSize := by
    intro h0
    rcases hbuf with ⟨h1, -⟩ | ⟨-, b, hb1, hb2, hb3⟩
    · omega
    · have hbm : b ∈ bk := by rw [hbe, hb1]; exact List.mem_append_left _ (List.mem_singleton_self _)
      exact ⟨b, hbk b hbm, hb2, by rw [hb3]; exact le_alignSize _, hAb b hbm⟩
  have hcap : busForms[k].length ≤ 0x0555555555555555 := by
    rcases Nat.eq_zero_or_pos cap with h0 | h0
    · omega
    · obtain ⟨b, hb, hba, hbs, -⟩ := hbufb h0
      have := hblk b hb
      omega
  refine ⟨ebs, fun M' hF => ⟨by omega, hw 8 (by omega), hw 16 (by omega), ?_, hcap, ?_, by omega,
    fun j hj => ?_⟩⟩
  · rw [hF _ (hnW 16 (by omega)), hl]
  · rw [hF _ (hnW 8 (by omega)), hp]
  · have h0 : 0 < cap := by omega
    obtain ⟨b, hb, hba, hbs, hAb'⟩ := hbufb h0
    have hbb := hblk b hb
    have tj : (ptr + BitVec.ofNat 64 (24 * j)).toNat = ptr.toNat + 24 * j := toNat_off (by omega)
    have hj' : j < ebs.length := by omega
    rw [List.getD_eq_getElem _ _ hj']
    have hebk : ∀ b' ∈ ebs[j], b' ∈ bk := fun b' hb' => by
      rw [hbe]; exact List.mem_append_right _ (List.mem_flatten.2 ⟨ebs[j], List.getElem_mem _, hb'⟩)
    refine ⟨⟨by omega, .inr ⟨by omega, by omega⟩⟩, ?_, fun b' hb' => hblk b' (hbk b' (hebk b' hb'))⟩
    refine (hel j hj hj').keep hF (fun o ho => ?_) (fun b' hb' x h1 h2 => ?_)
    · have tO : (ptr + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o).toNat = ptr.toNat + 24 * j + o := by
        rw [(ofs2 (q := ptr) (a := 24 * j) (b := o) (by omega)).1]; rw [toNat_off (by omega)]; omega
      exact nW_blk hW hb ⟨hbb.1, hbb.2.1⟩ hAb' (by simp only [Hole.Mem, Hole.stop]; omega)
    · have hb'' := hbk b' (hebk b' hb')
      have := hblk b' hb''
      exact nW_blk hW hb'' ⟨this.1, this.2.1⟩ (hAb b' (hebk b' hb')) (by simp only [Hole.Mem, Hole.stop]; omega)

end Rd

/-- **The terminal loop's fixed data** from the entry's registers `regs` and memory `m` and the memory `M'` at the
rows' exit: the zip of the tables, the rows, the bus forms and the weights `ws`; the weights at `WP`, the rows at
`RP`, the frame's word `A30`; each form's blocks `bss`. -/
def tf0 (L : Link) (regs : Reg → Word) (m M' : MachineState) (tables : List Model.TableRust)
    (rows : List (List E × List E)) (busForms : List (List Form)) (ws cps fps : List E) (WP RP A30 : Word)
    (bss : Nat → List (List Hole)) (lv0 : List Hole) (τ0 : Nat) (top : Word) : Tf :=
  ⟨((tables.zip rows).zip busForms).zip ws, cps, fps, regs .x11, L.d_c48_401b839e.hi + L.d_c48_401b839e.lo,
    regs .x28, regs .x17, WP, RP, regs .x15, regs .x29, regs .x30, A30,
    fun k => M'.getMem (RP + BitVec.ofNat 64 (48 * k) + 32#64),
    fun k => m.getMem (regs .x15 + BitVec.ofNat 64 (24 * k) + 8#64), fun k j => (bss k).getD j [], lv0, τ0,
    zM L top RP (min (min (min tables.length rows.length) busForms.length) ws.length) M'⟩

/-- The cursor stays within the tables' constraints' counts. -/
theorem tacc_le (c : Tf) {tables : List Model.TableRust} (hX : c.X.map (fun x => x.1.1.1) <+: tables) {k : Nat}
    (hk : k < c.X.length) :
    c.X[k].1.1.1.nConstraints + (tacc c k).2 ≤ (tables.map (·.nConstraints)).sum := by
  rw [tacc_snd]
  have h1 : c.X[k].1.1.1.nConstraints + ((c.X.take k).map fun x => x.1.1.1.nConstraints).sum =
      ((c.X.take (k + 1)).map fun x => x.1.1.1.nConstraints).sum := by
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega
  rw [h1]
  have hp : (c.X.take (k + 1)).map (fun x => x.1.1.1.nConstraints) <+: tables.map (·.nConstraints) := by
    have := (List.take_prefix (k + 1) c.X).map (fun x => x.1.1.1)
    have h2 := (this.trans hX).map (·.nConstraints)
    simpa [List.map_map, Function.comp_def] using h2
  exact hp.sublist.sum_le_sum (fun _ _ => Nat.zero_le _)


set_option maxHeartbeats 1000000 in -- `TmH`'s seventeen reads, each from a field lemma
/-- **The terminal loop's fixed facts from the entry and the rows' exit**: the entry's `Pre` facts on the tables,
the bus forms and the powers, `N_CONSTRAINTS` in the static data, and at the rows' exit `M'` the frame's words, the
weights `ws` in their block `wb` and the rows in theirs (`RowsOk`), with `Mx` and the blocks in use `lv0`. -/
theorem tmh_mk (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    {live lv0 : List Hole} {regs : Reg → Word} {m M' : MachineState} {τ τ0 : Nat} (hx2 : regs .x2 = top)
    {Out : Word → Prop} (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    (hOf : ∀ y, Out y → ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat))
    (hM' : Mx env (TrOut regs m) live lv0 τ top ret regs m M') (hl0 : ∀ b ∈ live, b ∈ lv0)
    {tables : List Model.TableRust} {busForms : List (List Form)} {cps fps : List E}
    (hT58 : tables.length < 2 ^ 58)
    (hKt : tables = [] ∨ (regs .x11).toNat % 8 = 0 ∧
      KeptH env live [] top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hRt : tables = [] ∨ ReadAtH live top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hop : ∀ k (h : k < tables.length), tables[k].opcode < 6 ∧
      m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * k + GenF.Layouts.Table.opcode)) =
        BitVec.ofNat 64 tables[k].opcode)
    (hAt : tables = [] ∨ Apart (regs .x11) (GenF.Layouts.Table.byteSize * tables.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hTr : (regs .x11).toNat + GenF.Layouts.Table.byteSize * tables.length < 2 ^ 64)
    (hTf : (regs .x15).toNat + GenF.Layouts.Vec.byteSize * busForms.length < 2 ^ 64)
    (hKf : busForms = [] ∨ (regs .x15).toNat % 8 = 0 ∧
      KeptH env live [] top (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length))
    (hRf : busForms = [] ∨ ReadAtH live top (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length))
    (hfm : ∀ k (h : k < busForms.length), ∃ bk,
      FormsAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * k)) busForms[k] bk ∧
        ∀ b ∈ bk, b ∈ live ∧ b.addr % 8 = 0)
    (hAf : busForms = [] ∨ Apart (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hAb : ∀ k (h : k < busForms.length), ∀ bk,
      FormsAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * k)) busForms[k] bk →
        ∀ b ∈ bk, Apart (BitVec.ofNat 64 b.addr) b.size (trAddr regs m) GenF.Layouts.Transcript.byteSize)
    (hcps : ESliceH env top (regs .x17) (regs .x28) cps m)
    (hKc : KeptH env live [] top (regs .x17) (GenF.Layouts.E.byteSize * cps.length))
    (hAc : cps = [] ∨ Apart (regs .x17) (GenF.Layouts.E.byteSize * cps.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hfps : ESliceH env top (regs .x29) (regs .x30) fps m)
    (hKp : KeptH env live [] top (regs .x29) (GenF.Layouts.E.byteSize * fps.length))
    (hAp : fps = [] ∨ Apart (regs .x29) (GenF.Layouts.E.byteSize * fps.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hsum : (tables.map (·.nConstraints)).sum ≤ cps.length)
    (hNC : ∀ k, k < 6 → (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo + BitVec.ofNat 64 (8 * k),
      BitVec.ofNat 64 (Model.nConstraintsRust.getD k 0)) ∈ env.data ∧
      inWindow (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    {WP RP A30 : Word} {ws : List E} {rows : List (List E × List E)} {ebs : List (List Hole)}
    (f440 : M'.getMem (top + 18446744073709551176#64) = regs .x11)
    (f464 : M'.getMem (top + 18446744073709551152#64) = regs .x28)
    (f472 : M'.getMem (top + 18446744073709551144#64) = regs .x17)
    (f520 : M'.getMem (top + 18446744073709551096#64) = WP)
    (f480 : M'.getMem (top + 18446744073709551136#64) = regs .x15)
    (f496 : M'.getMem (top + 18446744073709551120#64) = regs .x29)
    (f488 : M'.getMem (top + 18446744073709551128#64) = regs .x30)
    (f528 : M'.getMem (top + 18446744073709551088#64) = A30)
    (hwt : WtAt M' WP ws) {wb : Hole} (hwb : wb ∈ lv0) (hwa : wb.addr = WP.toNat) (hws : 16 * ws.length ≤ wb.size)
    (hR : RowsOk M' RP rows ebs) {rb : Hole} (hrb : rb ∈ lv0) (hra : rb.addr = RP.toNat)
    (hrs : 48 * rows.length ≤ rb.size) (hbl : ∀ b ∈ ebs.flatten, b ∈ lv0) :
    ∃ bss, TmH env top Out live (tf0 L regs m M' tables rows busForms ws cps fps WP RP A30 bss lv0 τ0 top)
    := by
  have hW := hM'.2.2.2.2.1
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 :=
    fun b hb => hM'.blk (hl0 b hb)
  have hfb := fun k (hk : k < busForms.length) => (hfm k hk).elim fun bk ⟨hf, hbk⟩ =>
    trd_fm hW hroom hblk hKf hRf hTf hAf k hk hf (fun b hb => (hbk b hb).1) (hAb k hk bk hf)
  choose bss hbss using hfb
  have hwbb := hM'.blk hwb
  have hrbb := hM'.blk hrb
  have hcl := hcps.bound
  have hXl : (((tables.zip rows).zip busForms).zip ws).length =
      min (min (min tables.length rows.length) busForms.length) ws.length := by simp [List.length_zip]
  refine ⟨fun k => if h : k < busForms.length then bss k h else [], h16, hroom, hl0, hOs, hOf,
    by show (((tables.zip rows).zip busForms).zip ws).length < 2 ^ 58; rw [hXl]; exact lt_of_le_of_lt (by omega) hT58,
    fun M hK hS => ?_⟩
  have hF := kt_frame hroom hx2 hl0 hM' hK rfl
  have fw : ∀ {c : Word} {k : Nat}, c.toNat + k = 2 ^ 64 → k ≤ 576 → (k ≤ 144 ∨ 192 < k) → k ≠ 216 →
      k ≠ 208 → k ≠ 224 → 0 < k → M.getMem (top + c) = M'.getMem (top + c) := by
    intro c k hc h1 h2 h3 h4 h5 h6
    have t := toNat_neg (t := top) hc (by omega)
    exact kt_fw hroom hW hK rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨z1, z2, z3⟩ := kt_z hroom hW hK rfl
  have hcl' : (regs .x28).toNat = cps.length := by
    rw [hcps.1, BitVec.toNat_ofNat]; omega
  have hpre : ((((tables.zip rows).zip busForms).zip ws).map fun x => x.1.1.1) <+: tables := zip4_prefix ..
  exact {
    mTP := (fw (k := 440) rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans f440
    mNP := z2
    mCL := (fw (k := 464) rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans f464
    mCP := (fw (k := 472) rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans f472
    mWP := (fw (k := 520) rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans f520
    mRP := z1
    mFP := (fw (k := 480) rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans f480
    mPP := (fw (k := 496) rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans f496
    mPN := (fw (k := 488) rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans f488
    mZ := by rw [z3]; simp only [tf0, hXl]
    mA := (fw (k := 528) rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans f528
    fps := trd_fps hfps hKp hAp hF (by omega)
    op := fun k hk => by
      have hk' : k < tables.length := by simp only [tf0] at hk; omega
      simp only [tf0, List.getElem_zip]
      exact trd_op hW hroom hl0 hblk hKt hRt hop hAt hTr hF k hk'
    nk := fun k hk => by
      have hk' : k < tables.length := by simp only [tf0] at hk; omega
      simp only [tf0, List.getElem_zip]
      exact trd_nk hNC hS (hop k hk').1
    cur := fun k hk => by
      have hk' : k < tables.length := by simp only [tf0] at hk; omega
      have hle := tacc_le (tf0 L regs m M' tables rows busForms ws cps fps WP RP A30
        (fun k => if h : k < busForms.length then bss k h else []) lv0 τ0 top) hpre hk
      refine ⟨by simp only [tf0] at hle ⊢; omega, ?_⟩
      exact trd_cur hcps hKc hAc hF (by omega) (by simp only [tf0] at hle ⊢; omega)
    w := fun k hk => by
      have hk' : k < ws.length := by simp only [tf0] at hk; omega
      simp only [tf0, List.getElem_zip]
      refine trd_w hW hwt (by omega) (by omega) (by omega) (fun y h1 h2 => kt_blk hroom hW hK rfl hwb
        ⟨hwbb.1, hwbb.2.1⟩ (by simp only [Hole.Mem, Hole.stop]; omega)) k hk'
    row := fun k hk => by
      have hk' : k < rows.length := by simp only [tf0] at hk; omega
      simp only [tf0, List.getElem_zip]
      exact trd_row hW hR (by omega) (sz := rb.size) (by omega) (by omega) hrs hbl
        (fun b hb => hM'.blk hb) (fun y h1 h2 => kt_blk hroom hW hK rfl hrb ⟨hrbb.1, hrbb.2.1⟩
          (by simp only [Hole.Mem, Hole.stop]; omega))
        (fun y ⟨b, hb, hm⟩ => kt_blk hroom hW hK rfl hb ⟨(hM'.blk hb).1, (hM'.blk hb).2.1⟩ hm) k hk' _
    fm := fun k hk => by
      have hk' : k < busForms.length := by simp only [tf0] at hk; omega
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hbss k hk' M hF
      simp only [tf0, List.getElem_zip, hk', ↓reduceDIte]
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ }

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tmh_mk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tmh_mk

end Rv64mc.ProofF.Bus.TableSumcheck
