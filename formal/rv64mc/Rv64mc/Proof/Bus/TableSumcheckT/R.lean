/-
  Rv64mc.Proof.Bus.TableSumcheckT.R

  `rows` in `table_sumcheck`, its set-up (instructions 203 to 240): `Vec::with_capacity(tables.len())` (48-byte
  rows, `alloc` or dangling), its header at `sp + 0xd0`, the zip length `min(tables.len(), heights.len())`, the
  widths table's address at `sp + 0x88`, to the loop's head (instruction 241) or with no pairs to instruction 312.

  ## Main definitions

  * `frCs`, `frVs`, `FR`, `RH`, `RowsOk`, `S312`, `L5`

  ## Main results

  * `Saved.store`, `Saved.keep'`, `FR.keep`, `hdr3`, `r0_ok`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.W

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

open Rv64mc.Proof.Runtime.SavedT (Saved)

/-- **`Saved` across a store** at `top + c`, `c` none of its offsets. -/
theorem Saved.store {top c v : Word} {M : MachineState} :
    ∀ {cs vs : List Word}, Saved top cs vs M → c ∉ cs → Saved top cs vs (M.setMem (top + c) v)
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | d :: cs, w :: vs, ⟨h1, h2⟩, hc => by
    simp only [List.mem_cons, not_or] at hc
    exact ⟨(Transcript.getMem_setMem_off (Ne.symm hc.1)).trans h1, Saved.store h2 hc.2⟩

/-- **`Saved` kept** by a memory agreeing on its words. -/
theorem Saved.keep' {top : Word} {M X : MachineState} :
    ∀ {cs vs : List Word}, (∀ c ∈ cs, X.getMem (top + c) = M.getMem (top + c)) → Saved top cs vs M →
      Saved top cs vs X
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | d :: _, _ :: _, hk, ⟨h1, h2⟩ =>
    ⟨(hk d (List.mem_cons_self ..)).trans h1, Saved.keep' (fun c hc => hk c (List.mem_cons_of_mem _ hc)) h2⟩

/-- The frame's words the rest of the function reads: `FW`'s but the heights' bytes and length (`sp + 0x80`,
    `sp + 0x88`, which the rows' loop reuses), then `WW`'s. -/
abbrev frCs : List Word :=
  [18446744073709551392#64, 18446744073709551368#64, 18446744073709551400#64, 18446744073709551352#64,
    18446744073709551336#64, 18446744073709551328#64, 18446744073709551304#64, 18446744073709551296#64,
    18446744073709551320#64, 18446744073709551312#64, 18446744073709551344#64, 18446744073709551376#64,
    18446744073709551360#64, 18446744073709551472#64, 18446744073709551480#64]

/-- Their values. -/
abbrev frVs (regs : Reg → Word) (P N W : Word) : List Word :=
  [regs .x31, regs .x16, regs .x13, regs .x11, regs .x10, regs .x28, regs .x30, regs .x29, regs .x17, regs .x15, P, N,
    regs .x12, W, regs .x12]

/-- **The frame's words**, `frCs` holding `frVs`. -/
abbrev FR (top : Word) (regs : Reg → Word) (P N W : Word) (M : MachineState) : Prop :=
  Saved top frCs (frVs regs P N W) M

theorem fr_of {top : Word} {regs : Reg → Word} {P N W : Word} {M : MachineState} (hF : FW top regs P N M)
    (hW : WW top regs W M) : FR top regs P N W M := by
  obtain ⟨f70, f58, -, f78, -, f48, f38, f30, f18, f10, f28, f20, f40, f60⟩ := hF
  obtain ⟨w1, w2, w3⟩ := hW
  exact ⟨f70, f58, f78, f48, f38, f30, f18, f10, f28, f20, f40, f60, w1, w2, w3, trivial⟩

/-- **`FR` kept** by a memory agreeing on the frame. -/
theorem FR.keep {top : Word} {regs : Reg → Word} {P N W : Word} {M X : MachineState} (h : FR top regs P N W M)
    (ht : 336 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat → X.getMem a = M.getMem a) :
    FR top regs P N W X :=
  Saved.keep ht hk Runtime.SavedT.slots_le h

/-- **The rows' header** at `sp + 0xd0`: capacity `L`, pointer `RP`, length `n`. -/
abbrev RH (top : Word) (RP L : Word) (n : Nat) (M : MachineState) : Prop :=
  Saved top [18446744073709551488#64, 18446744073709551496#64, 18446744073709551504#64] [L, RP, BitVec.ofNat 64 n] M

/-- **The rows' buffer** at `RP` with capacity `L`: none, or in a window, aligned and allocated since the entry, of
    fewer than `2^63` bytes; its first `n ≤ L` rows each a point and values (`VecT` of `E`s). -/
def RowsOk (env : Env) (m M : MachineState) (RP L : Word) (n : Nat) : Prop :=
  (L.toNat = 0 ∨ InWin env RP (48 * L.toNat) ∧ RP.toNat % 8 = 0 ∧ (env.next m).toNat ≤ RP.toNat ∧
    RP.toNat + 48 * L.toNat ≤ (env.next M).toNat) ∧ 48 * L.toNat < 2 ^ 63 ∧ n ≤ L.toNat ∧
  ∀ j, j < n → VecT env M (RP + BitVec.ofNat 64 (48 * j)) 16 ∧
    VecT env M (RP + BitVec.ofNat 64 (48 * j) + 24#64) 16

/-- Instruction 312 (after the rows, or none): the stack pointer; `BaseM`, `FR`, the point, the weights, the rows'
    header and buffer with `n` rows. -/
def S312 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551280#64 ∧ BaseM env ret top regs m M ∧ FR top regs P N W M ∧
    PointOk env m M P N ∧ PointOk env m M W (regs .x12) ∧ RH top RP (regs .x12) n M ∧
    RowsOk env m M RP (regs .x12) n

/-- The rows' loop head (instruction 241), at the pair `i` (below the zip length `min(tables.len(), heights.len())`):
    the rows' pointer `x9`, the size bound `x24`, the zip length `x22`, the rows' length `x23`, the offset `x25`
    (`48 i`), the height's cursor `x11` and the table's kind's `x18`; `S312`'s memory facts with `i` rows and the
    widths table's address at `sp + 0x88`. -/
def L5 (env : Env) (L : Link) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (i : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551280#64 ∧ R .x9 = RP ∧ R .x24 = 9223372036854775800#64) ∧
    (R .x22).toNat = min (regs .x12).toNat (regs .x14).toNat ∧ (R .x23).toNat = i ∧ (R .x25).toNat = 48 * i ∧
    (R .x11).toNat = (regs .x13).toNat + 8 * i ∧ (R .x18).toNat = (regs .x11).toNat + 80 * i + 72 ∧
    i < min (regs .x12).toNat (regs .x14).toNat ∧ BaseM env ret top regs m M ∧ FR top regs P N W M ∧
    PointOk env m M P N ∧ PointOk env m M W (regs .x12) ∧ RH top RP (regs .x12) i M ∧
    RowsOk env m M RP (regs .x12) i ∧
    M.getMem (top + 18446744073709551416#64) = L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo

/-- `RowsOk` with no rows, after `NEXT` grew. -/
theorem RowsOk.mono0 {env : Env} {m M X : MachineState} {RP L : Word} (h : RowsOk env m M RP L 0)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : RowsOk env m X RP L 0 := by
  obtain ⟨h1, h2, h3, -⟩ := h
  exact ⟨h1.imp id fun ⟨a, b, c, d⟩ => ⟨a, b, c, by omega⟩, h2, h3,
    fun j hj => absurd hj (Nat.not_lt_zero _)⟩

/-- **The rows' header stored** (instructions 226 to 228): capacity `L`, pointer `RP`, length `0`. -/
theorem hdr3 {env : Env} {ret top : Word} {regs : Reg → Word} {m X : MachineState} {P N W RP c : Word}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hB : BaseM env ret top regs m X)
    (hF : FR top regs P N W X) (hPt : PointOk env m X P N) (hWt : PointOk env m X W (regs .x12))
    (hR : RowsOk env m X RP (regs .x12) 0) (hc : c = regs .x12) :
    BaseM env ret top regs m (((X.setMem (top + 18446744073709551488#64) c).setMem
      (top + 18446744073709551496#64) RP).setMem (top + 18446744073709551504#64) 0#64) ∧
    FR top regs P N W (((X.setMem (top + 18446744073709551488#64) c).setMem
      (top + 18446744073709551496#64) RP).setMem (top + 18446744073709551504#64) 0#64) ∧
    PointOk env m (((X.setMem (top + 18446744073709551488#64) c).setMem
      (top + 18446744073709551496#64) RP).setMem (top + 18446744073709551504#64) 0#64) P N ∧
    PointOk env m (((X.setMem (top + 18446744073709551488#64) c).setMem
      (top + 18446744073709551496#64) RP).setMem (top + 18446744073709551504#64) 0#64) W (regs .x12) ∧
    RH top RP (regs .x12) 0 (((X.setMem (top + 18446744073709551488#64) c).setMem
      (top + 18446744073709551496#64) RP).setMem (top + 18446744073709551504#64) 0#64) ∧
    RowsOk env m (((X.setMem (top + 18446744073709551488#64) c).setMem
      (top + 18446744073709551496#64) RP).setMem (top + 18446744073709551504#64) 0#64) RP (regs .x12) 0 := by
  obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551488#64) (v := c) hC hB hlim (by tn) (by tn)
  obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551496#64) (v := RP) hC b1 hlim (by tn) (by tn)
  obtain ⟨b3, n3⟩ := base_slot (a := top + 18446744073709551504#64) (v := 0#64) hC b2 hlim (by tn) (by tn)
  have e : env.next (((X.setMem (top + 18446744073709551488#64) c).setMem
      (top + 18446744073709551496#64) RP).setMem (top + 18446744073709551504#64) 0#64) = env.next X := by
    rw [n3, n2, n1]
  refine ⟨b3, Saved.store (Saved.store (Saved.store hF (by decide)) (by decide)) (by decide), hPt.mono (by rw [e]),
    hWt.mono (by rw [e]), ?_, hR.mono0 (by rw [e])⟩
  simp (disch := decide) only [RH, Saved, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
  exact ⟨hc, trivial, trivial, trivial⟩

/-- `L <<< 5 + L <<< 4` is `48 L`. -/
theorem mul48 {L : Word} (h : 48 * L.toNat < 2 ^ 63) : (L <<< 5 + L <<< 4).toNat = 48 * L.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  omega

set_option hygiene false in
/-- The rows' buffer allocated (`alloc(48 L)`, `L ≠ 0`), then its header stored. -/
local macro "alloc_rows" : tactic => `(tactic| (
    have hL0 : (regs .x12).toNat ≠ 0 := fun h => hc_1 (by rw [hL]; exact BitVec.eq_of_toNat_eq h)
    rw [hL, mul48 h48L] at hret1_18
    obtain ⟨hB1, -⟩ := base_callF hC hB hlim hret1_14 hret1_19 hret1_15 (fun _ h => h.elim)
      (fun a h _ => keep1_1 a h) hx2
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have hF1 : FR top regs P N W m1 :=
      FR.keep hFR (by omega) fun a h1 _ => keep1_1 a (Tactic.le_of_toNat (by omega))
    have hn1 := hret1_14.1
    have hnx1 := hret1_14.2.1
    have := hW.next_ge
    obtain ⟨b, F, Pt, Wt, rh, ro⟩ := hdr3 (X := m1) (c := M.getMem (top + 18446744073709551360#64))
      (RP := r1 .x10) hC hlim hB1 hF1 (hPt.mono hn1) (hWt.mono hn1)
      ⟨.inr ⟨.inl ⟨by omega, by omega⟩, hret1_17, by omega, by omega⟩, h48L, Nat.zero_le _,
        fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hL))

set_option hygiene false in
/-- The widths table's address stored, then the rows' loop head with no rows. -/
local macro "to_loop" : tactic => `(tactic| (
    obtain ⟨b4, n4⟩ := base_slot (a := top + 18446744073709551416#64)
      (v := L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) hC b hlim (by tn) (by tn)
    obtain h0 | ⟨hTw, -⟩ := hC.tab
    · exact absurd (congrArg BitVec.toNat h0) hL0
    have hlT := hTw.lt
    refine hloop _ _ _ ⟨⟨rfl, rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_, ?_, b4, Saved.store F (by decide),
      Pt.mono (by rw [n4]), Wt.mono (by rw [n4]), Saved.store rh (by decide), ro.mono0 (by rw [n4]),
      MachineState.getMem_setMem_eq⟩
    all_goals try simp only [Tactic.rf]))

set_option rv_sym.heap true in
/-- **`Vec::with_capacity(tables.len())`** and the zip's set-up (instructions 203 to 240): to the rows' loop head
    with no rows, or with no pairs to instruction 312. -/
theorem r0_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 336 + needA ≤ need) (hnH : 336 + needH ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {P N W : Word}
    (hloop : ∀ RP R M, L5 env L ret top regs m P N W RP 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ RP R M, S312 env ret top regs m P N W RP 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 624, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S203 env ret top regs m P N W R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 406, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hF, hWW, hPt, hWt⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWW (And.intro hPt hWt))))
  clear hB hF hWW hPt hWt
  rv_introT hR
  rv_symT hp stop [482, 624] with [hL, hlim] using [hal', hhe]
  all_goals obtain ⟨hB, hF, hWW, hPt, hWt⟩ := hX.down
  all_goals
    have hL := hWW.1
    have h78 : M.getMem (top + 18446744073709551400#64) = regs .x13 := hF.2.2.2.1
    have h88 : M.getMem (top + 18446744073709551416#64) = regs .x14 := hF.2.2.2.2.1
    have h48 : M.getMem (top + 18446744073709551352#64) = regs .x11 := hF.2.2.2.2.2.1
    have hFR := fr_of hF hWW
    have h48L : 48 * (regs .x12).toNat < 2 ^ 63 := by
      rcases hC.tab with h | ⟨h, -⟩
      · rw [h]; decide
      · have := h.lt; unfold InWin at h; have := hW.heapEnd_le; omega
  · rw [hL] at hc
    obtain ⟨b, F, Pt, Wt, rh, ro⟩ := hdr3 (X := M) (c := 0#64) (RP := 8#64) hC hlim hB hFR hPt hWt
      ⟨.inl (by rw [hc]; rfl), by omega, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hc.symm
    exact hok _ _ _ ⟨rfl, b, F, Pt, Wt, rh, ro⟩
  · exact absurd hc_1 hc
  · rw [hL] at hc_1
    obtain ⟨b, F, Pt, Wt, rh, ro⟩ := hdr3 (X := M) (c := 0#64) (RP := 8#64) hC hlim hB hFR hPt hWt
      ⟨.inl (by rw [hc_1]; rfl), by omega, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hc_1.symm
    exact hok _ _ _ ⟨rfl, b, F, Pt, Wt, rh, ro⟩
  · rw [BitVec.le_def, hc_1] at hc_2
    exact absurd (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat] at hc_2 ⊢; omega)) hc
  · rw [hL, mul48 h48L]; omega
  · exact absurd hc hc_1
  · alloc_rows
    to_loop
    · rw [hL]; rw [BitVec.lt_def, hL, h88] at hc_3; omega
    · rw [h78]; omega
    · rw [h48, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [BitVec.lt_def, hL, h88] at hc_3; omega
  · alloc_rows
    exact hok _ _ _ ⟨rfl, b, F, Pt, Wt, rh, ro⟩
  · alloc_rows
    to_loop
    · rw [h88]; rw [BitVec.le_def, hL, h88] at hc_3; omega
    · rw [h78]; omega
    · rw [h48, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · have : (regs .x14).toNat ≠ 0 := fun h => hc (by rw [h88]; exact BitVec.eq_of_toNat_eq h)
      rw [BitVec.le_def, hL, h88] at hc_3; omega

end Rv64mc.Proof.Bus.TableSumcheckT
