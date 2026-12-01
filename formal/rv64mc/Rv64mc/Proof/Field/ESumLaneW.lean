/-
  Rv64mc.Proof.Field.ESumLaneW

  `E::sum` over `claim.weights.chunks(c).zip(&eq_lane).map(|(lane, &e)| e * dot(&eq_z, lane))` (`verify_layer`'s
  bit-position sum, index 27, called with `c = 64`) computes its sum wherever every `dot` has a value: a total
  contract with the sum in its postcondition (`SumFnT`), from which the windowed partial contract follows (`specW`).
  Beside `ESumLaneT`'s safety precondition it asks the zip's length `n`, the chunks' size `c`, the weights `vs`, the
  `eq_lane` elements `bs` (at least `n`) and `eq_z`'s `zs` (`EListAt`, their length words, each owned by the caller
  so that the calls keep them). The sum is `lacc`: the sum of `bs[j] * dot(zs, vs[c j, c (j + 1)))` for `j < n`,
  defined where every `dot` is (`Model.dotRust`, `none` at slices of different lengths, where `dot` panics). The loop
  is `ESumLaneT.loop_ok`'s, its invariant carrying the sum so far in `s1`, `s0`; `dot` through `DotOwnT`'s contract
  (`Dot.Post`), `E::mul` through its total contract, whose postcondition is the product.

  ## Main definitions

  * `chunk`, `lterm`, `lacc`, `PreF`, `PostF`, `SumFnT`, `specW`

  ## Main results

  * `loop_ok`, `entry_ok`, `total`, `ofT`
-/

import Rv64mc.Proof.Field.ESumLaneT
import Rv64mc.Proof.Field.ESumNovelW
import Rv64mc.Proof.Whir.Mem
import Rv64mc.Proof.Multilinear.OwnSliceT

namespace Rv64mc.Proof.Field.ESumLaneW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Field.ESumFormT (kept)
open Rv64mc.Proof.Field.ESumNovelW (owned_keeps)
open Rv64mc.Proof.Field.ESumLaneT (ZipW VecW SumPreT Mem call_back owned_mono LInv ret_ok)
open Rv64mc.Gen.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 (Link tmpl)

/-- Chunk `j` of size `c`. -/
def chunk (c : Nat) (vs : List E) (j : Nat) : List E := (vs.drop (c * j)).take c

/-- Term `j`: `bs[j] * dot(zs, chunk j)`, where `dot` has a value. -/
def lterm (c : Nat) (vs zs bs : List E) (j : Nat) : Option E :=
  (Model.dotRust zs (chunk c vs j)).map (bs.getD j 0 * ·)

/-- The sum of the first `j` terms, in limbs, where each has a value. -/
def lacc (c : Nat) (vs zs bs : List E) : Nat → Option Model.Limbs
  | 0 => some Model.eZero
  | j + 1 => (lacc c vs zs bs j).bind fun a => (lterm c vs zs bs j).map fun t => Model.eAdd a (Model.limbs t)

/-- The functional precondition: `ESumLaneT`'s, the zip's length `n`, the chunks' size `c`, the weights `vs`, the
    `eq_lane` elements `bs` and `eq_z`'s `zs`, each owned by the caller. -/
def PreF (env : Env) (n c : Nat) (vs zs bs : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT env regs m ∧ m.getMem (regs .x10 + 48#64) = BitVec.ofNat 64 n ∧
    (m.getMem (regs .x10 + 16#64)).toNat = c ∧
    EListAt m (m.getMem (regs .x10)) (vs.map Model.limbs) ∧
    m.getMem (regs .x10 + 8#64) = BitVec.ofNat 64 vs.length ∧
    EListAt m (m.getMem (regs .x10 + 24#64)) (bs.map Model.limbs) ∧ n ≤ bs.length ∧
    env.Owned m (regs .x2) (m.getMem (regs .x10 + 24#64)) (16 * bs.length) ∧
    EListAt m (m.getMem (m.getMem (regs .x10 + 56#64) + 8#64)) (zs.map Model.limbs) ∧
    m.getMem (m.getMem (regs .x10 + 56#64) + 16#64) = BitVec.ofNat 64 zs.length

/-- The sum's limbs in `a0`, `a1`, wherever every `dot` has a value. -/
def PostF (n c : Nat) (vs zs bs : List E) (_regs : Reg → Word) (_m : MachineState) (r' : Reg → Word)
    (_m' : MachineState) : Prop :=
  ∀ s, lacc c vs zs bs n = some s → r' .x10 = s.1 ∧ r' .x11 = s.2

/-- **The functional total contract.** -/
def SumFnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ n c vs zs bs, HoldsT env p i need (PreF env n c vs zs bs) (PostF n c vs zs bs) (Stop := AbortStop)

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ n c vs zs bs, HoldsW env p i need (PreF env n c vs zs bs) (PostF n c vs zs bs) (fun _ _ _ => False)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SumFnT env p i need) : specW env p i need :=
  fun n c vs zs bs => (h n c vs zs bs).holds_abort_code

theorem chunk_length (c : Nat) (vs : List E) (j : Nat) : (chunk c vs j).length = min c (vs.length - c * j) := by
  simp [chunk]

/-- Chunk `j`'s elements, at `vp + 16 c j`. -/
theorem chunk_at {m : MachineState} {vp : Word} {vs : List E} (h : EListAt m vp (vs.map Model.limbs)) (c j : Nat) :
    EListAt m (vp + BitVec.ofNat 64 (16 * (c * j))) ((chunk c vs j).map Model.limbs) := by
  rw [chunk, List.map_take, List.map_drop]
  exact Whir.EListAt.take (OwnSliceT.EListAt.drop h _) _

/-- One more term, where the sum has a value: the previous sum had one, and so had `dot`. -/
theorem lacc_succ {c : Nat} {vs zs bs : List E} {j : Nat} {s : Model.Limbs} (h : lacc c vs zs bs (j + 1) = some s) :
    ∃ a d, lacc c vs zs bs j = some a ∧ Model.dotRust zs (chunk c vs j) = some d ∧
      s = Model.eAdd a (Model.limbs (bs.getD j 0 * d)) := by
  simp only [lacc, lterm, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, t, ⟨d, hd, rfl⟩, rfl⟩ := h
  exact ⟨a, d, ha, hd, rfl⟩

set_option rv_sym.heap true in
/-- **The return** (instruction 19), the sum in `s1`, `s0` wherever it has a value. -/
theorem ret_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {n c : Nat} {vs zs bs : List E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF n c vs zs bs) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 112 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m) :
    ∀ R M, R .x2 = top + 18446744073709551504#64 → Mem env ret top regs m M →
      (∀ s, lacc c vs zs bs n = some s → R .x9 = s.1 ∧ R .x8 = s.2) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 38, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 hM hs
  have hI : R .x2 = top + 18446744073709551504#64 ∧ Mem env ret top regs m M := ⟨h2, hM⟩
  have hpk : PLift (∀ s, lacc c vs zs bs n = some s → R .x9 = s.1 ∧ R .x8 = s.2) := ⟨hs⟩
  clear hs
  rv_introT hI
  rv_symT hp with [hlim]
  exact hpk.down

/-- The loop's head: `ESumLaneT.LInv`, the sum of the first `n - k` terms in `s1`, `s0` wherever it has a value. -/
def LInvF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (c : Nat) (vs zs bs : List E)
    (vp bp cw zp zl : Word) (n k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  LInv env ret top regs m vp bp cw zp zl vs.length n k R M ∧
    ∀ s, lacc c vs zs bs (n - k) = some s → R .x9 = s.1 ∧ R .x8 = s.2

-- One symbolic run over `dot` and `E::mul` with their functional pre- and postconditions exceeds the default
-- budget.
set_option maxHeartbeats 800000 in
set_option rv_sym.heap true in
/-- **The loop**, from its head: the chunk's length, the next `eq_lane` element, `dot(eq_z, chunk)` and the product,
    added, then back to the head (one pair fewer) or the return. -/
theorem loop_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD needU : Nat} (hnD : 112 + needD ≤ need) (hnU : 112 + needU ≤ need)
    (hdot : DotOwnT.specT env p L.dot.idx needD) (hmul : Field.EMulT.specT env p L.mul.idx needU)
    {n c : Nat} {vs zs bs : List E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF n c vs zs bs) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    {vp bp cw zp zl : Word} (hcwn : cw.toNat = c) (hcn : c * (n - 1) < vs.length)
    (hwv : InWin env vp (16 * vs.length))
    (hav : vp.toNat % 8 = 0) (hov : env.Owned m top vp (16 * vs.length)) (hwb : InWin env bp (16 * n))
    (hab : bp.toNat % 8 = 0) (hoz : env.Owned m top zp (16 * zl.toNat))
    (hwz : zl.toNat = 0 ∨ InWin env zp (16 * zl.toNat) ∧ zp.toNat % 8 = 0)
    (hev : EListAt m vp (vs.map Model.limbs)) (heb : EListAt m bp (bs.map Model.limbs)) (hnb : n ≤ bs.length)
    (hob : env.Owned m top bp (16 * bs.length)) (hez : EListAt m zp (zs.map Model.limbs))
    (hzl : zl = BitVec.ofNat 64 zs.length) :
    ∀ k R M, LInvF env ret top regs m c vs zs bs vp bp cw zp zl n k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 150, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvF env ret top regs m c vs zs bs vp bp cw zp zl n) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨-, -, -, h23, h27, h24, hk1, hkn, h20, h26, h25, hM⟩, hacc⟩ := id hI
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  have hwbl := hwb.lt
  have hwvl := hwv.lt
  have hcj : c * (n - k) < vs.length := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hcn
  have hea : (R .x25 + 18446744073709551608#64).toNat = bp.toNat + 16 * (n - k) := by
    rw [BitVec.toNat_add, h25, BitVec.toNat_ofNat]; omega
  have hd0 := hwb.dword hW hab hea (by omega) (by omega)
  have hd8 := hwb.dword (x := R .x25) (o := 16 * (n - k) + 8) hW hab (by omega) (by omega) (by omega)
  have hsu := hdot zs (chunk c vs (n - k))
  clear hdot
  have hpk : PLift (EListAt m vp (vs.map Model.limbs) ∧ EListAt m bp (bs.map Model.limbs) ∧
      env.Owned m top bp (16 * bs.length) ∧ EListAt m zp (zs.map Model.limbs) ∧ zl = BitVec.ofNat 64 zs.length ∧
      ∀ s, lacc c vs zs bs (n - k) = some s → R .x9 = s.1 ∧ R .x8 = s.2) := ⟨⟨hev, heb, hob, hez, hzl, hacc⟩⟩
  clear hev heb hob hez hzl hacc
  rv_introT hI
  rv_symT hp stop [150, 38] through [110] with [hL, hlim] using [hsu, hmul]
  all_goals
    obtain ⟨hev, heb, hob, hez, hzl, hacc⟩ := hpk.down
    have hzb := hez.1
    simp only [Layouts.E.byteSize, List.length_map] at hzb
    have hzn : zl.toNat = zs.length := by rw [hzl, BitVec.toNat_ofNat]; omega
    have hkv := hev.keep (owned_keeps hM.1 hnx (by omega) (by simpa [Layouts.E.byteSize] using hov))
    have hkz := hez.keep (owned_keeps hM.1 hnx (by omega) (by simpa [Layouts.E.byteSize, ← hzn] using hoz))
    have hkb := heb.keep (owned_keeps hM.1 hnx (by omega) (by simpa [Layouts.E.byteSize] using hob))
    have e20 : R .x20 = vp + BitVec.ofNat 64 (16 * (c * (n - k))) :=
      BitVec.eq_of_toNat_eq (by rw [h20, toNat_add_ofNat (by omega), hcwn])
    have hch := chunk_at hkv c (n - k)
    rw [← e20] at hch
    have hcl := chunk_length c vs (n - k)
    have hoz' := owned_mono hoz hM.1.1 (sp := top + 18446744073709551504#64)
      (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    have ht112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hcwn] at h20 h26
  -- `dot`'s precondition (the chunk shorter than the size, then not)
  · tnorm; simp only [Tactic.rf]; rw [List.length_map]; exact hzl
  · tnorm; simp only [Tactic.rf]; exact hkz
  · tnorm; simp only [Tactic.rf]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, List.length_map, hcl, h26]
    have h' := hc; simp only [BitVec.lt_def, h26, hcwn] at h'; omega
  · tnorm; simp only [Tactic.rf]; exact hch
  · simp only [Layouts.E.byteSize, ← hzn]; exact hoz'.1
  · simp only [Layouts.E.byteSize, ← hzn]; exact hoz'.2
  · simp only [Layouts.E.byteSize, hcl]; have := hM.1.1
    rcases hov.1 with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)
  · simp only [Layouts.E.byteSize, hcl]; omega
  · rcases hwz with h | h
    · exact .inl (by omega)
    · exact .inr (by rw [← hzn]; exact h)
  · rw [hcl]; by_cases h0 : min c (vs.length - c * (n - k)) = 0
    · exact .inl h0
    · exact .inr ⟨hwv.sub (by omega) (by omega), by omega⟩
  rotate_left 2
  · tnorm; simp only [Tactic.rf]; rw [List.length_map]; exact hzl
  · tnorm; simp only [Tactic.rf]; exact hkz
  · tnorm; simp only [Tactic.rf]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, List.length_map, hcl]
    have h' := hc; simp only [BitVec.le_def, h26, hcwn] at h'; omega
  · tnorm; simp only [Tactic.rf]; exact hch
  · simp only [Layouts.E.byteSize, ← hzn]; exact hoz'.1
  · simp only [Layouts.E.byteSize, ← hzn]; exact hoz'.2
  · simp only [Layouts.E.byteSize, hcl]; have := hM.1.1
    rcases hov.1 with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)
  · simp only [Layouts.E.byteSize, hcl]; omega
  · rcases hwz with h | h
    · exact .inl (by omega)
    · exact .inr (by rw [← hzn]; exact h)
  · rw [hcl]; by_cases h0 : min c (vs.length - c * (n - k)) = 0
    · exact .inl h0
    · exact .inr ⟨hwv.sub (by omega) (by omega), by omega⟩
  rotate_right 2
  all_goals
    have hb : M.getMem (R .x25 + 18446744073709551608#64) = (Model.limbs (bs.getD (n - k) 0)).1 ∧
        M.getMem (R .x25) = (Model.limbs (bs.getD (n - k) 0)).2 := by
      have e0 : R .x25 + 18446744073709551608#64 = bp + BitVec.ofNat 64 (16 * (n - k)) :=
        BitVec.eq_of_toNat_eq (by rw [hea, toNat_add_ofNat (by omega)])
      have e8 : R .x25 = bp + BitVec.ofNat 64 (16 * (n - k)) + 8#64 := by rw [← e0, BitVec.add_assoc]; simp
      have := hkb.2 (n - k) (by simp; omega)
      simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize, BitVec.add_zero, List.getElem_map] at this
      rw [e0, e8, this.1, this.2, List.getD_eq_getElem _ _ (by omega)]
      exact ⟨rfl, rfl⟩
    have hstep : ∀ x y : Word, (∀ v, Model.dotRust zs (chunk c vs (n - k)) = some v →
        x = (Model.limbs v).1 ∧ y = (Model.limbs v).2) → ∀ s, lacc c vs zs bs (n - k + 1) = some s →
        (Model.eMul (M.getMem (R .x25 + 18446744073709551608#64), M.getMem (R .x25)) (x, y)).1 ^^^ R .x9 = s.1 ∧
          (Model.eMul (M.getMem (R .x25 + 18446744073709551608#64), M.getMem (R .x25)) (x, y)).2 ^^^ R .x8 = s.2 := by
      intro x y hd s hs
      obtain ⟨a, d, ha, hd', rfl⟩ := lacc_succ hs
      obtain ⟨h9, h8⟩ := hacc a ha
      obtain ⟨hx, hy⟩ := hd d hd'
      rw [hb.1, hb.2, hx, hy, h9, h8, Prod.mk.eta, Prod.mk.eta, Model.eMul_eq]
      exact ⟨BitVec.xor_comm _ _, BitVec.xor_comm _ _⟩
    first
      | have hM2 := call_back hret2_14 keep2_1 hret2_18 hret2_15 hlim
          (call_back hret1_14 keep1_1 hret1_17 hret1_15 hlim hM)
        have hst := hstep _ _ hret1_16
      | have hM2 := call_back hret4_14 keep4_1 hret4_18 hret4_15 hlim
          (call_back hret3_14 keep3_1 hret3_17 hret3_15 hlim hM)
        have hst := hstep _ _ hret3_16
  -- the return, after the last pair
  any_goals
    have hk1' : k = 1 := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
    subst hk1'
    exact ret_okF env p i L hp hk hlim hal hW _ _ rfl hM2 fun s hs => by
      rw [show n = n - 1 + 1 by omega] at hs; exact hst s hs
  -- back to the head, one pair fewer
  all_goals
    have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega))
    have hcj1 : c * (n - k + 1) < vs.length := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hcn
    have hcs : c * (n - k + 1) = c * (n - k) + c := Nat.mul_succ _ _
    have hc4 : (cw <<< 4).toNat = 16 * c := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_, by omega, by omega, ?_, ?_, ?_, hM2⟩, ?_⟩
    all_goals simp only [Tactic.rf]
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [show n - (k - 1) = n - k + 1 by omega, BitVec.toNat_add, hc4, h20, hcwn]; omega
    · rw [show n - (k - 1) = n - k + 1 by omega, BitVec.toNat_sub, h26, hcwn]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [show n - (k - 1) = n - k + 1 by omega]; exact hst

set_option rv_sym.heap true in
/-- **After the prologue** (instruction 14): the zip's index and length read; the return for an empty zip, else
    the iterator's words and `eq_z`'s read, through `Mem` (`kept`), and the loop from the first pair. -/
theorem entry_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD needU : Nat} (hnD : 112 + needD ≤ need) (hnU : 112 + needU ≤ need)
    (hdot : DotOwnT.specT env p L.dot.idx needD) (hmul : Field.EMulT.specT env p L.mul.idx needU)
    {n c : Nat} {vs zs bs : List E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF n c vs zs bs) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {a : Word} (haa : a.toNat % 8 = 0) (hwa : InWin env a 64) (hoa : env.Owned m top a 64)
    (h40 : m.getMem (a + 40#64) = 0#64) (hzip : ZipW env m top a) (haz : (m.getMem (a + 56#64)).toNat % 8 = 0)
    (hwz : InWin env (m.getMem (a + 56#64)) 24) (hoz : env.Owned m top (m.getMem (a + 56#64)) 24)
    (hvz : VecW env m top (m.getMem (a + 56#64))) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hn : m.getMem (a + 48#64) = BitVec.ofNat 64 n) (hcw : (m.getMem (a + 16#64)).toNat = c)
    (hev : EListAt m (m.getMem a) (vs.map Model.limbs)) (hvl : m.getMem (a + 8#64) = BitVec.ofNat 64 vs.length)
    (heb : EListAt m (m.getMem (a + 24#64)) (bs.map Model.limbs)) (hnb : n ≤ bs.length)
    (hob : env.Owned m top (m.getMem (a + 24#64)) (16 * bs.length))
    (hez : EListAt m (m.getMem (m.getMem (a + 56#64) + 8#64)) (zs.map Model.limbs))
    (hzl : m.getMem (m.getMem (a + 56#64) + 16#64) = BitVec.ofNat 64 zs.length) :
    ∀ R M, R .x2 = top + 18446744073709551504#64 → R .x10 = a → Mem env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h10 hM
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  have hI : R .x2 = top + 18446744073709551504#64 ∧ R .x10 = a := ⟨h2, h10⟩
  have hpack : PLift (ZipW env m top a ∧ VecW env m top (m.getMem (a + 56#64)) ∧ Mem env ret top regs m M) :=
    ⟨⟨hzip, hvz, hM⟩⟩
  have hpk2 : PLift (m.getMem (a + 48#64) = BitVec.ofNat 64 n ∧ (m.getMem (a + 16#64)).toNat = c ∧
      EListAt m (m.getMem a) (vs.map Model.limbs) ∧ m.getMem (a + 8#64) = BitVec.ofNat 64 vs.length ∧
      EListAt m (m.getMem (a + 24#64)) (bs.map Model.limbs) ∧ env.Owned m top (m.getMem (a + 24#64)) (16 * bs.length) ∧
      EListAt m (m.getMem (m.getMem (a + 56#64) + 8#64)) (zs.map Model.limbs) ∧
      m.getMem (m.getMem (a + 56#64) + 16#64) = BitVec.ofNat 64 zs.length) :=
    ⟨⟨hn, hcw, hev, hvl, heb, hob, hez, hzl⟩⟩
  clear hzip hvz hM hn hcw hev hvl heb hob hez hzl
  rv_introT hI
  rv_symT hp stop [150, 38] with [hL, hlim]
  all_goals
    obtain ⟨hzip, hvz, hM⟩ := hpack.down
    obtain ⟨hn, hcw, hev, hvl, heb, hob, hez, hzl⟩ := hpk2.down
    have hwl := hwa.lt
    have ko : ∀ o : Word, o.toNat + 8 ≤ 64 → M.getMem (a + o) = m.getMem (a + o) := fun o ho =>
      kept hM (by omega) (by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; rcases hoa.1 with h | h <;> omega)
    have k0 : M.getMem a = m.getMem a := by simpa using ko 0#64 (by decide)
    have kz : ∀ o : Word, o.toNat + 8 ≤ 24 →
        M.getMem (m.getMem (a + 56#64) + o) = m.getMem (m.getMem (a + 56#64) + o) := fun o ho =>
      kept hM (by omega) (by
        have := hwz.lt
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; rcases hoz.1 with h | h <;> omega)
  -- `eq_z`'s header
  any_goals (rw [ko 56#64 (by decide)]; first
    | exact (hwz.dword_add (x := m.getMem (a + 56#64)) (o := 0) (k := 8) hW haz (by omega) (by omega)
        (by omega)).1
    | exact (hwz.dword_add (x := m.getMem (a + 56#64)) (o := 0) (k := 8) hW haz (by omega) (by omega)
        (by omega)).2
    | exact (hwz.dword_add (x := m.getMem (a + 56#64)) (o := 0) (k := 16) hW haz (by omega) (by omega)
        (by omega)).1
    | exact (hwz.dword_add (x := m.getMem (a + 56#64)) (o := 0) (k := 16) hW haz (by omega) (by omega)
        (by omega)).2)
  -- the loop from the first pair
  · rw [ko 40#64 (by decide), h40, ko 48#64 (by decide)] at hc
    rw [ko 8#64 (by decide), ko 16#64 (by decide), ko 24#64 (by decide), ko 40#64 (by decide), h40,
      ko 48#64 (by decide), ko 56#64 (by decide), k0, kz 8#64 (by decide), kz 16#64 (by decide)]
    have hn0 : (m.getMem (a + 48#64)).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hcn, hwv, hav, hov, hwb, hab⟩ := hzip.resolve_left hn0
    have := hwb.lt
    have hnn : (m.getMem (a + 48#64)).toNat = n := by
      have := heb.1; simp only [Layouts.E.byteSize, List.length_map] at this
      rw [hn, BitVec.toNat_ofNat]; omega
    have hvn : (m.getMem (a + 8#64)).toNat = vs.length := by
      have := hev.1; simp only [Layouts.E.byteSize, List.length_map] at this
      rw [hvl, BitVec.toNat_ofNat]; omega
    rw [hnn, hvn, hcw] at hcn
    rw [hnn] at hwb
    rw [hvn] at hwv hov
    refine loop_ok env p i L hp hL hnD hnU hdot hmul hk hstop hstk hal hW hnx hcw hcn hwv hav hov hwb hab hvz.1 hvz.2
      hev heb hnb hob hez hzl n _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_, by omega, le_rfl, ?_, ?_, ?_, hM⟩, ?_⟩
    all_goals simp only [Tactic.rf, BitVec.zero_mul, BitVec.zero_shiftLeft, BitVec.zero_add, BitVec.sub_zero,
      BitVec.add_zero, Nat.sub_self, Nat.mul_zero]
    all_goals try (first | omega | rw [toNat_add_ofNat (by omega)])
    intro s hs; simp only [lacc, Option.some.injEq] at hs; subst hs; exact ⟨rfl, rfl⟩
  -- an empty zip: the return
  · rw [ko 40#64 (by decide), h40, ko 48#64 (by decide)] at hc
    have hn0 : n = 0 := by
      have := heb.1; simp only [Layouts.E.byteSize, List.length_map] at this
      have := congrArg BitVec.toNat hc; rw [hn, BitVec.toNat_ofNat] at this; simp at this; omega
    subst hn0
    exact ret_okF env p i L hp hk hlim hal hW _ _ rfl hM fun s hs => by
      simp only [lacc, Option.some.injEq] at hs; subst hs; exact ⟨rfl, rfl⟩

set_option rv_sym.heap true in
/-- **`verify_layer`'s bit-position sum computes its sum**: none for an empty zip, else the loop from its first pair. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needU : Nat} (hnD : 112 + needD ≤ need) (hnU : 112 + needU ≤ need)
    (hdot : DotOwnT.specT env p L.dot.idx needD) (hmul : Field.EMulT.specT env p L.mul.idx needU) :
    SumFnT env p i need := by
  intro n c vs zs bs
  rv_autoT hp stop [28] with [hL]
  rw [hpre_2] at hpre_8 hpre_14
  rw [hpre_2] at hpre_11 hpre_16 hpre_25
  refine entry_ok env p i L hp hL hnD hnU hdot hmul hk hstop hpre_3 hpre_29 hpre_30 hpre_6 hpre_7 ⟨hpre_8, hpre_9⟩
    hpre_10 hpre_11 hpre_12 hpre_13 ⟨hpre_14, hpre_15⟩ ⟨⟨hpre_16, hpre_17⟩, hpre_18⟩ hpre_5 hpre_19 hpre_20 hpre_21
    hpre_22 hpre_23 hpre_24 ⟨hpre_25, hpre_26⟩ hpre_27 hpre_28 _ _ rfl rfl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT

end Rv64mc.Proof.Field.ESumLaneW
