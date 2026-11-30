/-
  Rv64mc.Proof.Keccak.OpenW.Loop

  The loops' entries of `keccak::open`'s functional proof (`Proof/Keccak/OpenW`), `OpenT.Loop`'s parts re-run with
  values: the count and the weights' length (`p182W`: either is `0`, and the row is `openRow`'s, zero; else on), the
  loops' registers and frame words (`p194W`: `VLoop` from the segments' and the slots' headers and the claim's
  weights), a segment's entry (`p210W`: `25 (first + s)` in `s1`), a lane's length and slot index (`p238W`), its
  loads (`p250W`: the segment's and the slot's `eq`) and its scale through `E::mul` (`p262W`). `VS`, `VLoop` and
  the row are kept across stores into the frame and the call by `l_vs_keep`, `l_vloop_keep` and `rowAt_keep`.

  The segment's `eq` is loaded at each lane from `s3`, whose address (`X19`) the invariants carry from the
  segment's entry (`p210W`) through every lane.

  ## Main definitions

  * `S194W`

  ## Main results

  * `l_tr_keep`, `l_vs_keep`, `l_vloop_keep`, `l_store_keep`, `l_store_keepL`, `l_get3`, `l_muW_parts`, `l_base`,
    `l_elist_get`, `l_shl4`
  * `p182W`, `p194W`, `p210W`, `p238W`, `p250W`, `p262W`
-/

import Rv64mc.Proof.Keccak.OpenW.Defs

namespace Rv64mc.Proof.Keccak.OpenW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Proof.Keccak.OpenT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep)
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A transcript kept** by a memory agreeing below `NEXT` and from `top` on, the transcript and its proof owned. -/
theorem l_tr_keep {env : Env} {M X : MachineState} {top a : Word} {t : Model.TState}
    (ht : TranscriptAt env M a t) (hO : OwnedT env M top a) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat → X.getMem b = M.getMem b) :
    TranscriptAt env X a t := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hO
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at h1 h2 h3 h4
  refine ht.keep (by simp only [Layouts.Transcript.byteSize]; omega) (fun b hb => hk b ?_) (fun b hb => hk b ?_)
    ⟨hn, fun b hb => hk b (.inl hb)⟩
  · unfold InRange at hb; simp only [Layouts.Transcript.byteSize] at hb; omega
  · unfold InRange at hb; simp only [Layouts.Transcript.proof, Layouts.Proof.byteSize] at hb; omega

/-- **`VS` kept** by a memory agreeing below `NEXT`, from `top` on, and on its frame words (`[top - 1280,
    top - 1240)` and `first` at `top - 1200`). -/
theorem l_vs_keep {env : Env} {M X : MachineState} {top : Word} {regs : Reg → Word} {slot : List E} {v' : E}
    {t' : Model.TState} (h : VS env top regs slot v' t' M) (hO : OwnedT env M top (regs .x11))
    (htop : 1296 ≤ top.toNat) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat → X.getMem b = M.getMem b)
    (rd : ∀ b : Word, (top.toNat - 1280 ≤ b.toNat ∧ b.toNat < top.toNat - 1240) ∨
      (top.toNat - 1200 ≤ b.toNat ∧ b.toNat < top.toNat - 1192) → X.getMem b = M.getMem b) :
    VS env top regs slot v' t' X := by
  obtain ⟨hT, hmu, h1, h2, hF⟩ := h
  have e1 := fr (top := top) (c := 18446744073709550352#64) (k := 1264) (by decide) (by omega)
  have e2 := fr (top := top) (c := 18446744073709550344#64) (k := 1272) (by decide) (by omega)
  have e3 := fr (top := top) (c := 18446744073709550336#64) (k := 1280) (by decide) (by omega)
  have e4 := fr (top := top) (c := 18446744073709550416#64) (k := 1200) (by decide) (by omega)
  refine ⟨l_tr_keep hT hO hn hk, muW_hi hmu (by omega) hn (fun b hb => hk b (.inl hb))
    (fun b h1 h2 => rd b (.inl ⟨by omega, by omega⟩)), ?_, ?_, ?_⟩
  · rw [rd _ (.inl ⟨by omega, by omega⟩)]; exact h1
  · rw [rd _ (.inl ⟨by omega, by omega⟩)]; exact h2
  · unfold FstW at hF ⊢; rw [rd _ (.inr ⟨by omega, by omega⟩)]; exact hF

/-- **`VLoop` kept** by a memory agreeing below `NEXT` and on the four frame words of the copies
    (`top - 1232` to `top - 1208`), `s4`, `s6` as before. -/
theorem l_vloop_keep {env : Env} {M X : MachineState} {top : Word} {S Z W : List E} {R R' : Reg → Word}
    (h : VLoop env top S Z W R M) (htop : 1296 ≤ top.toNat) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (rd : ∀ b : Word, top.toNat - 1232 ≤ b.toNat → b.toNat < top.toNat - 1200 → X.getMem b = M.getMem b)
    (h20 : R' .x20 = R .x20) (h22 : R' .x22 = R .x22) : VLoop env top S Z W R' X := by
  obtain ⟨⟨s1, s2, s3⟩, ⟨z1, z2, z3⟩, ⟨w1, w2, w3⟩⟩ := h
  have hh : HeapKept env M X := ⟨hn, hk⟩
  have e40 := fr (top := top) (c := 18446744073709550384#64) (k := 1232) (by decide) (by omega)
  have e48 := fr (top := top) (c := 18446744073709550392#64) (k := 1224) (by decide) (by omega)
  have e50 := fr (top := top) (c := 18446744073709550400#64) (k := 1216) (by decide) (by omega)
  have e58 := fr (top := top) (c := 18446744073709550408#64) (k := 1208) (by decide) (by omega)
  have r40 := rd (top + 18446744073709550384#64) (by omega) (by omega)
  have r48 := rd (top + 18446744073709550392#64) (by omega) (by omega)
  have r50 := rd (top + 18446744073709550400#64) (by omega) (by omega)
  have r58 := rd (top + 18446744073709550408#64) (by omega) (by omega)
  unfold VLoop
  rw [h20, h22, r40, r48, r50, r58]
  exact ⟨⟨keepEList hh s1 (by simpa [Layouts.E.byteSize] using s3), s2, hh.live s3⟩,
    ⟨keepEList hh z1 (by simpa [Layouts.E.byteSize] using z3), z2, hh.live z3⟩,
    ⟨keepEList hh w1 (by simpa [Layouts.E.byteSize] using w3), w2, hh.live w3⟩⟩

/-- **A store into the frame keeps what the parts carry**: `VS`, the two headers at `sp + 0x78` and `sp + 0x90`, the
    row, when it lies outside them. -/
theorem l_store_keep {env : Env} {M : MachineState} {top a w : Word} {regs : Reg → Word} {c : KeccakClaim}
    {slot : List E} {v' : E} {t' : Model.TState} {row : List E}
    (hO : OwnedT env M top (regs .x11)) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (ha2 : top.toNat - 1240 ≤ a.toNat ∧ a.toNat < top.toNat - 1200 ∨
      top.toNat - 1192 ≤ a.toNat ∧ a.toNat < top.toNat - 1176)
    (hV : VS env top regs slot v' t' M) (hs : MuW env M (top + 18446744073709550440#64) (segsOf regs c))
    (hz : MuW env M (top + 18446744073709550464#64) (Model.eqKernelRust slot)) (hr : RowAt top M row) :
    VS env top regs slot v' t' (M.setMem a w) ∧
      MuW env (M.setMem a w) (top + 18446744073709550440#64) (segsOf regs c) ∧
      MuW env (M.setMem a w) (top + 18446744073709550464#64) (Model.eqKernelRust slot) ∧
      RowAt top (M.setMem a w) row := by
  have hlay := env.layout
  have hn : env.next (M.setMem a w) = env.next M := Tactic.next_setMem (Tactic.ne_of_toNat (by omega))
  have k : ∀ b : Word, b.toNat ≠ a.toNat → (M.setMem a w).getMem b = M.getMem b := fun b hb =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hb)
  have e78 := fr (top := top) (c := 18446744073709550440#64) (k := 1176) (by decide) (by omega)
  have e90 := fr (top := top) (c := 18446744073709550464#64) (k := 1152) (by decide) (by omega)
  refine ⟨l_vs_keep hV hO (by omega) (by rw [hn]) (fun b hb => k b (by omega)) (fun b hb => k b (by omega)),
    muW_hi hs (by omega) (by rw [hn]) (fun b hb => k b (by omega)) (fun b h1 h2 => k b (by omega)),
    muW_hi hz (by omega) (by rw [hn]) (fun b hb => k b (by omega)) (fun b h1 h2 => k b (by omega)),
    rowAt_keep hr (by omega) fun b h1 h2 => k b (by omega)⟩

/-- Before the loops (instruction 97) with values: `S194`, `VS`, the segments' and the slots' headers, the row
    zero. -/
def S194W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : KeccakClaim) (slot : List E)
    (v' : E) (t' : Model.TState) (R : Reg → Word) (M : MachineState) : Prop :=
  S194 env ret top regs m R M ∧ VS env top regs slot v' t' M ∧
    MuW env M (top + 18446744073709550440#64) (segsOf regs c) ∧
    MuW env M (top + 18446744073709550464#64) (Model.eqKernelRust slot) ∧ RowAt top M (List.replicate 64 0)

set_option rv_sym.heap true in
/-- **The count and the claim's weights' length with values** (instructions 91 to 96): either `0` to the copy
    (163), the row zero and `openRow`'s, else on (97). -/
theorem p182W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {c : KeccakClaim} {slot : List E} {v' : E} {t' : Model.TState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x14) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat)
    (hfin : ∀ R M, F326V env ret top regs m (segsOf regs c) (Model.eqKernelRust slot) c.weights slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S194W env ret top regs m c slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S182W env ret top regs m c slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 182, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hK, hS', h1, h2, h3⟩, hV, hsg, hsl, hrow⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have h64 := claim_rdc hB hC (by omega) (c := 64#64) (by decide)
  obtain ⟨w64, a64⟩ := claim_dw hC hW (c := 64#64) (by decide) (by decide)
  have hCM := claimAt_keep hCA hB hC (by omega) hS hT
  obtain ⟨-, -, ⟨wptr, wcap, hwv, -⟩, -⟩ := hCM
  have hwl : M.getMem (regs .x14 + 64#64) = BitVec.ofNat 64 c.weights.length := by
    have := hwv.len_eq
    simp only [vecLen, Layouts.KeccakClaim.weights, Layouts.Vec.len, BitVec.add_assoc,
      BitVec.reduceAdd, List.length_map] at this
    exact this
  have hwlt : c.weights.length < 2 ^ 63 := lt_of_le_of_lt (by simpa using hwv.len_le) hwv.cap_lt
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS' (And.intro h1 (And.intro h2 (And.intro h3
    (And.intro hV (And.intro hsg (And.intro hsl hrow)))))))))
  clear hB hK hS' h1 h2 h3 hV hsg hsl hrow
  rv_symT hp stop [326, 194] with [hlim]
  all_goals obtain ⟨hB, hK, hS', h1, h2, h3, hV, hsg, hsl, hrow⟩ := hX.down
  · have h16 : (regs .x16).toNat = 0 := by rw [← hK, hc]; rfl
    refine hfin _ _ ⟨⟨rfl, hB, hS', h1⟩, hV, ?_⟩
    rw [h16, openRow_zero]; exact hrow
  all_goals
    have hk : ∀ c : Word, c ≠ 18446744073709550408#64 →
        (M.setMem (top + 18446744073709550408#64) (M.getMem (regs .x14 + 64#64))).getMem (top + c) =
          M.getMem (top + c) := fun c h => Transcript.getMem_setMem_off h
    have hn2 : (env.next M).toNat ≤ (env.next (M.setMem (top + 18446744073709550408#64)
        (M.getMem (regs .x14 + 64#64)))).toNat := by
      simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
    have kv : ∀ {c : Word}, c ≠ 18446744073709550408#64 → c + 8#64 ≠ 18446744073709550408#64 →
        c + 16#64 ≠ 18446744073709550408#64 → VecT env M (top + c) 16 →
        VecT env (M.setMem (top + 18446744073709550408#64) (M.getMem (regs .x14 + 64#64))) (top + c) 16 :=
      fun h0 h8 h16 hv => vec_keep3 hv hn2 (hk _ h0) (by rw [BitVec.add_assoc]; exact hk _ h8)
        (by rw [BitVec.add_assoc]; exact hk _ h16)
    obtain ⟨hV', hsg', hsl', hrow'⟩ := l_store_keep (a := top + 18446744073709550408#64)
      (w := M.getMem (regs .x14 + 64#64)) hB.2.2.1 hlim hnM (.inl ⟨by tn, by tn⟩) hV hsg hsl hrow
  · have hw0 : c.weights = [] := by
      rw [hwl] at hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    refine hfin _ _ ⟨⟨rfl, base_slot' hB hC.tO hlim hnx (by tn) (by tn), (hk _ (by decide)).trans hS',
      kv (by decide) (by decide) (by decide) h1⟩, hV', ?_⟩
    rw [hw0, openRow_nil]; exact hrow'
  · exact hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, base_slot' hB hC.tO hlim hnx (by tn) (by tn),
      (hk _ (by decide)).trans hK, (hk _ (by decide)).trans hS', kv (by decide) (by decide) (by decide) h1,
      kv (by decide) (by decide) (by decide) h2, kv (by decide) (by decide) (by decide) h3⟩, rfl,
      fun h => hc_1 (by rw [hK]; exact h), by rw [MachineState.getMem_setMem_eq, h64], by rw [← h64]; exact hc⟩,
      hV', hsg', hsl', hrow'⟩

/-- A word read through three stores at other words. -/
theorem l_get3 {M : MachineState} {a1 a2 a3 b v1 v2 v3 : Word} (h1 : b.toNat ≠ a1.toNat) (h2 : b.toNat ≠ a2.toNat)
    (h3 : b.toNat ≠ a3.toNat) : (((M.setMem a1 v1).setMem a2 v2).setMem a3 v3).getMem b = M.getMem b := by
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat h3), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat h2),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat h1)]

/-- A vector of `E`s' pointer, length and elements read off its header at `top + c`. -/
theorem l_muW_parts {env : Env} {M : MachineState} {a : Word} {xs : List E} (h : MuW env M a xs) :
    EListAt M (M.getMem (a + 8#64)) (xs.map Model.limbs) ∧ M.getMem (a + 16#64) = BitVec.ofNat 64 xs.length ∧
      env.Live M (M.getMem (a + 8#64)) (16 * xs.length) := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  have hp := hv.ptr_eq
  have hn := hv.len_eq
  simp only [vecPtr, vecLen, Layouts.Vec.ptr, Layouts.Vec.len, List.length_map] at hp hn
  rw [hp]
  simp only [List.length_map, Layouts.E.byteSize] at hl
  exact ⟨hv.elems, hn, hl⟩

set_option rv_sym.heap true in
/-- **The loops' registers and frame words with values** (instructions 97 to 104): `VLoop` from the segments' and
    the slots' headers and the claim's weights, the row zero, `openRow`'s after no segment. -/
theorem p194W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {c : KeccakClaim} {slot : List E} {v' : E} {t' : Model.TState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCA : ClaimAt env m (regs .x14) c) (hS : top.toNat ≤ (regs .x10).toNat)
    (hT : top.toNat ≤ (regs .x11).toNat)
    (hok : ∀ R M, OInvW env ret top regs m (segsOf regs c) (Model.eqKernelRust slot) c.weights slot v' t' 0#64 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S194W env ret top regs m c slot v' t' R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, hB, hK, hS', h1, h2, h3⟩, h10, hcnt, h58, hw0⟩, hV, hsg0, hsl0, hrow⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hlay := env.layout
  have htop : 1296 ≤ top.toNat := by omega
  have h56 := claim_rdc hB hC (by omega) (c := 56#64) (by decide)
  obtain ⟨w56, a56⟩ := claim_dw hC hW (c := 56#64) (by decide) (by decide)
  have hwt := tabW_of_vec hC.cC.2.2.2.2 hnx
  have hwl := len16 hC.cC.2.2.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hwt hwl
  have hsg := tabW_of_vec h2 hnM
  have hsl := tabW_of_vec h3 hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsg hsl
  have hCM := claimAt_keep hCA hB hC (by omega) hS hT
  obtain ⟨-, -, hWv, -⟩ := hCM
  obtain ⟨W1, W2, W3⟩ := l_muW_parts hWv
  obtain ⟨S1, S2, S3⟩ := l_muW_parts hsg0
  obtain ⟨Z1, Z2, Z3⟩ := l_muW_parts hsl0
  simp only [Layouts.KeccakClaim.weights, BitVec.add_assoc, BitVec.reduceAdd] at W1 W2 W3
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at S1 S2 S3 Z1 Z2 Z3
  have hR' := And.intro hR h10
  rv_introT hR'
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS' (And.intro h1 (And.intro hwt (And.intro hsg
    (And.intro hsl h58)))))))
  clear hB hK hS' h1 h2 h3 hwt hsg hsl h58
  rv_symT hp stop [210] with [hlim]
  obtain ⟨hB, hK, hS', h1, hwt, hsg, hsl, h58⟩ := hX.down
  have hk : ∀ c : Word, c ≠ 18446744073709550392#64 → c ≠ 18446744073709550384#64 →
      c ≠ 18446744073709550400#64 →
      (((M.setMem (top + 18446744073709550392#64) (M.getMem (regs .x14 + 56#64))).setMem
        (top + 18446744073709550384#64) (M.getMem (top + 18446744073709550448#64))).setMem
        (top + 18446744073709550400#64) (M.getMem (top + 18446744073709550456#64))).getMem (top + c) =
        M.getMem (top + c) := fun c h1 h2 h3 => by
    rw [Transcript.getMem_setMem_off h3, Transcript.getMem_setMem_off h2, Transcript.getMem_setMem_off h1]
  have hn3 : (env.next M).toNat ≤ (env.next (((M.setMem (top + 18446744073709550392#64)
      (M.getMem (regs .x14 + 56#64))).setMem (top + 18446744073709550384#64)
      (M.getMem (top + 18446744073709550448#64))).setMem (top + 18446744073709550400#64)
      (M.getMem (top + 18446744073709550456#64)))).toNat := by
    simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
  have e58 := hk 18446744073709550408#64 (by decide) (by decide) (by decide)
  have hpos : (0#64 : Word).toNat < (regs .x16).toNat := by
    have : (regs .x16).toNat ≠ 0 := fun h => hcnt (BitVec.eq_of_toNat_eq (by simpa using h))
    simp only [BitVec.toNat_ofNat]; omega
  have q1 := fr (top := top) (c := 18446744073709550392#64) (k := 1224) (by decide) (by omega)
  have q2 := fr (top := top) (c := 18446744073709550384#64) (k := 1232) (by decide) (by omega)
  have q3 := fr (top := top) (c := 18446744073709550400#64) (k := 1216) (by decide) (by omega)
  have g3 : ∀ b : Word, b.toNat < top.toNat - 1232 ∨ top.toNat - 1216 + 8 ≤ b.toNat ∨
      (top.toNat - 1224 + 8 ≤ b.toNat ∧ b.toNat < top.toNat - 1216) →
      (((M.setMem (top + 18446744073709550392#64) (M.getMem (regs .x14 + 56#64))).setMem
        (top + 18446744073709550384#64) (M.getMem (top + 18446744073709550448#64))).setMem
        (top + 18446744073709550400#64) (M.getMem (top + 18446744073709550456#64))).getMem b = M.getMem b :=
    fun b hb => l_get3 (by omega) (by omega) (by omega)
  have hh : HeapKept env M (((M.setMem (top + 18446744073709550392#64) (M.getMem (regs .x14 + 56#64))).setMem
      (top + 18446744073709550384#64) (M.getMem (top + 18446744073709550448#64))).setMem
      (top + 18446744073709550400#64) (M.getMem (top + 18446744073709550456#64))) :=
    ⟨hn3, fun b hb => g3 b (.inl (by omega))⟩
  have h64 := claim_rdc hB hC (by omega) (c := 64#64) (by decide)
  refine hok _ _ ⟨⟨rfl, rfl, hpos, by simp, hsl, ?_, ?_, by rw [e58, h58]; exact hw0,
    by rw [e58, h58]; exact hwl,
    base_slot' (a := top + 18446744073709550400#64) (v := M.getMem (top + 18446744073709550456#64))
      (base_slot' (a := top + 18446744073709550384#64) (v := M.getMem (top + 18446744073709550448#64))
        (base_slot' (a := top + 18446744073709550392#64) (v := M.getMem (regs .x14 + 56#64)) hB hC.tO hlim hnx
          (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn),
    (hk _ (by decide) (by decide) (by decide)).trans hK, (hk _ (by decide) (by decide) (by decide)).trans hS',
    vec_keep3 h1 hn3 (hk _ (by decide) (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide) (by decide))⟩,
    l_vs_keep hV hB.2.2.1 htop hn3 (fun b hb => g3 b (by omega)) (fun b hb => g3 b (by omega)),
    ⟨⟨?_, ?_, ?_⟩, ⟨keepEList hh Z1 (by simpa [Layouts.E.byteSize, Tactic.rf] using Z3), Z2, hh.live Z3⟩, ⟨?_, ?_, ?_⟩⟩,
    rowAt_keep hrow htop fun b h1 h2 => g3 b (by omega)⟩
  · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    exact hsg
  · rw [e58, h58]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    rw [h56]; exact hwt
  all_goals simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
  · exact keepEList hh S1 (by simpa [Layouts.E.byteSize] using S3)
  · exact S2
  · exact hh.live S3
  · exact keepEList hh W1 (by simpa [Layouts.E.byteSize] using W3)
  · rw [h58, ← h64]; exact W2
  · exact hh.live W3

/-- **A store into the frame between `top - 1192` and the row keeps `VS`, `VLoop` and the row.** -/
theorem l_store_keepL {env : Env} {M : MachineState} {top a w : Word} {regs : Reg → Word} {S Z W : List E}
    {R R' : Reg → Word} {slot : List E} {v' : E} {t' : Model.TState} {row : List E}
    (hO : OwnedT env M top (regs .x11)) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (ha : top.toNat - 1192 ≤ a.toNat ∧ a.toNat < top.toNat - 1128)
    (hV : VS env top regs slot v' t' M) (hL : VLoop env top S Z W R M) (hr : RowAt top M row)
    (h20 : R' .x20 = R .x20) (h22 : R' .x22 = R .x22) :
    VS env top regs slot v' t' (M.setMem a w) ∧ VLoop env top S Z W R' (M.setMem a w) ∧
      RowAt top (M.setMem a w) row := by
  have hlay := env.layout
  have hn : env.next (M.setMem a w) = env.next M := Tactic.next_setMem (Tactic.ne_of_toNat (by omega))
  have k : ∀ b : Word, b.toNat ≠ a.toNat → (M.setMem a w).getMem b = M.getMem b := fun b hb =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat hb)
  exact ⟨l_vs_keep hV hO (by omega) (by rw [hn]) (fun b hb => k b (by omega)) (fun b hb => k b (by omega)),
    l_vloop_keep hL (by omega) (by rw [hn]) (fun b hb => k b (by omega)) (fun b h1 h2 => k b (by omega)) h20 h22,
    rowAt_keep hr (by omega) fun b h1 h2 => k b (by omega)⟩

/-- `25 (s + first)` in a `usize`. -/
theorem l_base (s f : Word) :
    (s + f) * 25#64 = BitVec.ofNat 64 (25 * (f.toNat + s.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option rv_sym.heap true in
/-- **A segment's entry with values** (instructions 105 to 118): `s1 = 25 (first + s)`, the lane count `0`, the
    row after no lane, `rowMid`'s, the segment's `eq`'s address in `s3` (`X19`). -/
theorem p210W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 1296 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {S Z W : List E} {slot : List E} {v' : E} {t' : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {s : Word}
    (hok : ∀ R M, MInvW env ret top regs m S Z W slot v' t' s (M.getMem (top + 18446744073709550408#64)) 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OInvW env ret top regs m S Z W slot v' t' s R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h10, hsc, hts, hsl, hsg, hwt, hw0, hwl, hB, hK, hS, h1⟩, hV, hVL, hrow⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hF : M.getMem (top + 18446744073709550416#64) = regs .x15 := hV.2.2.2.2
  have hR := And.intro h2 h10
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro h1 (And.intro hsl (And.intro hts
    (And.intro hsg (And.intro hwt (And.intro hw0 (And.intro hwl (And.intro hV (And.intro hVL hrow))))))))))))
  clear hB hK hS h1 hsl hts hsg hwt hw0 hwl hV hVL hrow
  rv_symT hp stop [238] with [hL, hlim] using [hpb]
  obtain ⟨hB, hK, hS, h1, hsl, hts, hsg, hwt, hw0, hwl, hV, hVL, hrow⟩ := hX.down
  have hlt : s.toNat < (M.getMem (top + 18446744073709550400#64)).toNat := by
    have : s.toNat ≠ (M.getMem (top + 18446744073709550400#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
    omega
  have hk : ∀ c : Word, c ≠ 18446744073709550432#64 →
      (M.setMem (top + 18446744073709550432#64) (s + 1#64)).getMem (top + c) = M.getMem (top + c) :=
    fun c h => Transcript.getMem_setMem_off h
  have hn1 : (env.next M).toNat ≤ (env.next (M.setMem (top + 18446744073709550432#64) (s + 1#64))).toNat := by
    simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
  have e40 := hk 18446744073709550384#64 (by decide)
  have e48 := hk 18446744073709550392#64 (by decide)
  have e50 := hk 18446744073709550400#64 (by decide)
  have e58 := hk 18446744073709550408#64 (by decide)
  have hst := l_store_keepL (a := top + 18446744073709550432#64) (w := s + 1#64) (R' := R) hB.2.2.1 hlim hnM
    ⟨by tn, by tn⟩ hV hVL hrow rfl rfl
  have hWl : W.length < 2 ^ 64 := by
    have := hVL.2.2.2.2; have := (env.next M).isLt; unfold Env.Live at *; omega
  refine hok _ _ ⟨⟨rfl, Field.ESumWinT.TabW.entry hsg hW hlt, by rw [e58]; rfl, by rw [e58]; exact hw0,
    by rw [e58], by rw [e48, e58, Nat.sub_self, Nat.mul_zero, BitVec.add_zero]; rfl, hsl, ?_⟩, hst.1, hst.2.1,
    ⟨?_, rfl, ?_⟩, ?_, by show _ = _ + _; rw [e40]; rfl⟩
  · refine ⟨hsc, by rw [e50]; exact hlt, MachineState.getMem_setMem_eq, by rw [e40, e50]; exact hsg,
      by rw [e48, e58]; exact hwt, by rw [e58]; exact hw0, by rw [e58]; exact hwl,
      base_slot' hB hC.tO hlim hnx (by tn) (by tn), (hk _ (by decide)).trans hK, (hk _ (by decide)).trans hS,
      vec_keep3 h1 hn1 (hk _ (by decide))
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide))
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide))⟩
  · rw [e58, hVL.2.2.2.1, BitVec.toNat_ofNat]; omega
  · show (s + M.getMem (top + 18446744073709550416#64)) * 25#64 = _
    rw [hV.2.2.2.2, l_base]
  · rw [rowMid_zero]; exact hst.2.2

/-- **Element `k` of a list of `E`s** at `p`: its two words, `getD` the element. -/
theorem l_elist_get {M : MachineState} {q : Word} {xs : List E} {k : Nat} (h : EListAt M q (xs.map Model.limbs))
    (hk : k < xs.length) :
    M.getMem (q + BitVec.ofNat 64 (16 * k)) = (Model.limbs (xs.getD k 0)).1 ∧
      M.getMem (q + BitVec.ofNat 64 (16 * k) + 8#64) = (Model.limbs (xs.getD k 0)).2 := by
  have := h.2 k (by simpa using hk)
  unfold EAt at this
  simp only [List.getElem_map, Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero] at this
  rw [List.getD_eq_getElem _ _ hk]
  exact this

/-- A word shifted by `4`, as `16` times it. -/
theorem l_shl4 (w : Word) : w <<< 4 = BitVec.ofNat 64 (16 * w.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega

set_option rv_sym.heap true in
/-- **A lane's length and slot index with values** (instructions 119 to 124): `a0 = 25 (first + s) + j`, `X19`
    carried. -/
theorem p238W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 1296 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {S Z W : List E} {slot : List E} {v' : E} {t' : Model.TState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {s r : Word} {j : Nat}
    (hok : ∀ R M, MAW env ret top regs m S Z W slot v' t' s r j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 250, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInvW env ret top regs m S Z W slot v' t' s r j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hV, hVL, hlj, hrow, hx19⟩
  obtain ⟨h2, he, h26, hr0, hrl, h27, hsl, hF⟩ := hI
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hx : R .x8 + R .x9 = BitVec.ofNat 64 (25 * ((regs .x15).toNat + s.toNat) + j) := by
    rw [hlj.2.1, hlj.2.2, BitVec.ofNat_add, BitVec.add_comm]
  have hR := And.intro h2 h26
  rv_introT hR
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro h27 (And.intro hsl (And.intro hF
    (And.intro hV (And.intro hVL (And.intro hlj (And.intro hrow (And.intro hx hx19)))))))))))
  clear he hr0 hrl h27 hsl hF hB hV hVL hlj hrow hx hx19
  rv_symT hp stop [250] with [hL, hlim] using [hpb]
  all_goals obtain ⟨he, hr0, hrl, h27, hsl, hF, hV, hVL, hlj, hrow, hx, hx19⟩ := hX.down
  all_goals exact hok _ _ ⟨⟨⟨rfl, he, rfl, hr0, hrl, h27, hsl, hF⟩, by
      first
      | (have := BitVec.lt_def.1 hc_1; simp only [Tactic.rf, BitVec.toNat_ofNat] at this ⊢; omega)
      | (have := BitVec.le_def.1 hc_1; simp only [Tactic.rf, BitVec.toNat_ofNat] at this ⊢; omega), hc⟩,
    hV, hVL, hlj, hrow, hx, hx19⟩

set_option rv_sym.heap true in
/-- **A lane's loads with values** (instructions 125 to 130): the segment's `eq` `S[s]` from `s3` (`X19`), the
    slot's `Z[25 (first + s) + j]` from `s4`, the index in range of the slots, without wrap by `hfc`. -/
theorem p250W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {S Z W : List E} {slot : List E} {v' : E} {t' : Model.TState}
    (hW : Windows env top m) (hfc : (regs .x15).toNat + (regs .x16).toNat < 2 ^ 32)
    {s r : Word} {j : Nat}
    (hok : ∀ R M, M262W env ret top regs m S Z W slot v' t' s r j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 262, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MAW env ret top regs m S Z W slot v' t' s r j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 250, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, he, h26, hr0, hrl, h27, hsl, hF⟩, h14, hlt⟩, hV, hVL, hlj, hrow, hx, hx19⟩
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hWM : Windows env top M := hW.after hc0 hn0
  have he' := he
  obtain ⟨⟨w0, a0⟩, ⟨w8, a8⟩⟩ := he
  obtain ⟨⟨v0, b0⟩, ⟨v8, b8⟩⟩ := Field.ESumWinT.TabW.entry hsl hWM hlt
  obtain ⟨⟨S1, S2, S3⟩, ⟨Z1, Z2, Z3⟩, ⟨W1, W2, W3⟩⟩ := hVL
  have hnx := (env.next M).isLt
  unfold Env.Live at S3 Z3 W3
  have hsS : s.toNat < S.length := by
    have := hF.2.1; rw [S2, BitVec.toNat_ofNat] at this; omega
  have hsc := hF.1
  have hj : 64 * j ≤ W.length := by rw [hlj.1]; omega
  have hiZ : 25 * ((regs .x15).toNat + s.toNat) + j < Z.length := by
    have := BitVec.lt_def.1 hlt
    rw [hx, Z2, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  have hsv := l_elist_get S1 hsS
  have hzv := l_elist_get Z1 hiZ
  rw [← l_shl4, ← hx19] at hsv
  rw [show BitVec.ofNat 64 (16 * (25 * ((regs .x15).toNat + s.toNat) + j)) = R .x10 <<< 4 by
    rw [hx, l_shl4, BitVec.toNat_ofNat]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega] at hzv
  have hVL : VLoop env top S Z W R M := ⟨⟨S1, S2, S3⟩, ⟨Z1, Z2, Z3⟩, ⟨W1, W2, W3⟩⟩
  have hR := And.intro h2 h26
  rv_introT hR
  have hX := PLift.up (And.intro hr0 (And.intro hrl (And.intro h27 (And.intro hsl (And.intro hF (And.intro h14
    (And.intro he' (And.intro hV (And.intro hVL (And.intro hlj (And.intro hrow (And.intro hsv (And.intro hzv
    hx19)))))))))))))
  clear hr0 hrl h27 hsl hF hB h14 hlt he' hV hVL hlj hrow hx hx19 hsv hzv S1 S2 S3 Z1 Z2 Z3 W1 W2 W3
  rv_symT hp stop [262]
  all_goals try (first | with_reducible exact w0 | with_reducible exact w8 | with_reducible exact v0 |
    with_reducible exact v8)
  obtain ⟨hr0, hrl, h27, hsl, hF, h14, he, hV, hVL, hlj, hrow, hsv, hzv, hx19⟩ := hX.down
  exact hok _ _ ⟨⟨⟨rfl, he, rfl, hr0, hrl, h27, hsl, hF⟩, h14⟩, hV, hVL, hlj, hrow, hsv.1, hsv.2, hzv.1, hzv.2,
    hx19⟩

set_option rv_sym.heap true in
/-- **A lane's scale with values** (`segments[segment] * slots[...]`, instructions 131 to 141): `scaleOf` in `s7`,
    `s8`, the lane count on, the row after no weight of the lane. -/
theorem p262W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 1296 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {S Z W : List E} {slot : List E} {v' : E} {t' : Model.TState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {s r : Word} {j : Nat}
    (hok : ∀ R M, IInvW env ret top regs m S Z W slot v' t' s r j 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, M262W env ret top regs m S Z W slot v' t' s r j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 262, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, he, h26, hr0, hrl, h27, hsl, hF⟩, h14⟩, hV, hVL, hlj, hrow, hs1, hs2, hz1, hz2, hx19⟩
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hR := And.intro h2 (And.intro h26 (And.intro h27 (And.intro hs1 (And.intro hs2 (And.intro hz1 hz2)))))
  rv_introT hR
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro hsl (And.intro hF (And.intro h14
    (And.intro hV (And.intro hVL (And.intro hlj (And.intro hrow hx19))))))))))
  clear he hr0 hrl hsl hF hB h14 hV hVL hlj hrow hx19
  rv_symT hp stop [284] with [hL, hlim] using [hmul]
  obtain ⟨he, hr0, hrl, hsl, hF, h14, hV, hVL, hlj, hrow, hx19⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hF.2.2.2.2.2.2.2.1 hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  have hF1 := frk_keep hF hB1 (by omega) hret1_14.1 rd
  have hk := keep_hi hret1_14 hnM (by rw [fr (k := 1296) (by decide) (by omega)]; omega) hlim fun _ h => h.elim
  have rw' : ∀ (c : Word) (k : Nat), c.toNat + k = 18446744073709551616 → k ≤ 1296 →
      m1.getMem (top + c) = M.getMem (top + c) := fun c k hck hk =>
    rd _ (by rw [fr (top := top) hck (by omega)]; omega)
  have e48 := rw' 18446744073709550392#64 1224 (by decide) (by decide)
  have e58 := rw' 18446744073709550408#64 1208 (by decide) (by decide)
  have e40 := rw' 18446744073709550384#64 1232 (by decide) (by decide)
  have hn64 : (R .x14).toNat ≤ 64 := by rw [h14]; omega
  obtain ⟨c1, c2, c3⟩ := curs (M.getMem (top + 18446744073709550392#64)) (R .x14)
    ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat) hn64
  rw [h14] at c2 c3
  have hr1 : 0 < r.toNat := Nat.pos_of_ne_zero fun h => hr0 (BitVec.eq_of_toNat_eq (by simpa using h))
  refine hok _ _ ⟨⟨rfl, he, hr0, by rw [e58]; exact hrl, ?_, by omega, ?_, ?_, ?_, ?_, hsl, hF1⟩,
    l_vs_keep hV hF.2.2.2.2.2.2.2.1.2.2.1 (by omega) hret1_14.1 hk (fun b hb => rd b (by omega)),
    l_vloop_keep hVL (by omega) hret1_14.1 (fun b hb => hk b (.inl hb))
      (fun b h1 _ => rd b (le_trans (Nat.sub_le_sub_left (by decide) _) h1)) rfl rfl, ⟨hlj.1, ?_, hlj.2.2⟩,
    ?_, ?_, ?_, ?_⟩
  · show (r - R .x14).toNat = _
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [h14]; omega)), h14]
  · rw [e48, e58]; exact c1
  · rw [e48, e58]; exact c2
  · rw [e48, e58]; exact c3
  · show _ = _ + BitVec.ofNat 64 0
    exact (BitVec.add_zero _).symm
  · show R .x8 + 1#64 = _
    rw [hlj.2.1]; exact (BitVec.ofNat_add j 1).symm
  · show (Model.eMul (_, _) (_, _)).1 = _
    simp only [Prod.mk.eta, Model.eMul_eq]; rfl
  · show (Model.eMul (_, _) (_, _)).2 = _
    simp only [Prod.mk.eta, Model.eMul_eq]; rfl
  · rw [rowIn_zero]
    exact rowAt_keep hrow (by omega) fun b h1 _ => rd b (le_trans (Nat.sub_le_sub_left (by decide) _) h1)
  · show _ = _ + _
    rw [e40]; exact hx19

end Rv64mc.Proof.Keccak.OpenW

/-- info: 'Rv64mc.Proof.Keccak.OpenW.l_tr_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.l_tr_keep

/-- info: 'Rv64mc.Proof.Keccak.OpenW.l_vs_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.l_vs_keep

/-- info: 'Rv64mc.Proof.Keccak.OpenW.l_vloop_keep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.l_vloop_keep

/-- info: 'Rv64mc.Proof.Keccak.OpenW.l_store_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.l_store_keep

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p182W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p182W

/-- info: 'Rv64mc.Proof.Keccak.OpenW.l_get3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.l_get3

/-- info: 'Rv64mc.Proof.Keccak.OpenW.l_muW_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.l_muW_parts

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p194W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p194W

/-- info: 'Rv64mc.Proof.Keccak.OpenW.l_store_keepL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.l_store_keepL

/-- info: 'Rv64mc.Proof.Keccak.OpenW.l_base' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.l_base

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p210W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p210W


/-- info: 'Rv64mc.Proof.Keccak.OpenW.l_elist_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.l_elist_get

/-- info: 'Rv64mc.Proof.Keccak.OpenW.l_shl4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.l_shl4

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p238W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p238W

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p250W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p250W

/-- info: 'Rv64mc.Proof.Keccak.OpenW.p262W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.OpenW.p262W
