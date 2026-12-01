/-
  Rv64mc.Proof.WalkT.CutsA

  The cuts from `verify_bus_balance` (48) to `S5`'s entry strengthened with the column claims' freshness, so that
  `S5s`'s `I285s` (`H5`, `S5Defs`) is reached. 48's third contract (`BusBalT.specTC`) states its claims' buffer at or
  above `NEXT` at its entry and apart from every piece of the bus forms it returns (`ClaimsFresh`); at `walk`'s state
  after the call that is `CF`: a memory `M0` (48's entry) holding the `Layout` (`LayS`) and the proof's openings,
  agreeing with the state below its `NEXT`, at and above `top` and on the `Layout`'s bytes, and the claims' capacity
  `0` or their buffer at or above `NEXT M0` and apart from the forms' pieces. Once `S3` has stored `W3`'s words,
  `CF` gives `H5` (`h5_intro`); `H5` is then kept by every call and store that agrees below `NEXT`, at and above
  `top` and on `H5`'s frame words `W5` (`H5.keepW`), through `S3` and `S4`.

  `P48` also needs `s3 = -1` at `I129` (template label 125 sets it; label 137 compares 48's tag with it), which
  `I129` does not state: `I129a`.

  ## Main definitions

  * `CF`, `I129a`, `I138s`, `I252s`, `S2s`, `P48s`, `S3s`, `S4s`

  ## Main results

  * `cap_lt`, `fpiece_lt`: every piece of the bus forms lies below `NEXT`
  * `H5.keepW`, `h5_intro`
  * `to285`: `P48s`, `S3s`, `S4s` chained from `I129a` to `I285s`
-/

import Rv64mc.Proof.WalkT.S5Defs
import Rv64mc.Proof.WalkT.S3Keep
import Rv64mc.Proof.Bus.BusBalT.TotalC

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (vecT_buf)
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.Bus.BusBalT (FPiece FormFoot)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The cuts -/

/-- **The column claims fresh at `M`, after `verify_bus_balance`**, its result at `sp + 0x2c0` (capacity, pointer;
    the forms' pointer and count at `+ 80`, `+ 88`): a memory `M0` at or above the entry's `NEXT` holding the `Layout`
    and the proof's openings, `M` agreeing with it below its `NEXT`, at and above `top` and on the `Layout`'s bytes;
    and the capacity `0`, or the buffer at or above `NEXT M0` and apart from every piece of the forms. -/
def CF (env : Env) (top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  ∃ M0, (env.next m).toNat ≤ (env.next M0).toNat ∧ LayS env top regs M0 ∧ OpeningsT env M0 (regs .x13) ∧
    Agree env top M0 M ∧
    (∀ b : Word, top.toNat ≤ b.toNat + 752 → b.toNat + 560 < top.toNat → M.getMem b = M0.getMem b) ∧
    ((M.getMem (top + 18446744073709551056#64)).toNat = 0 ∨
      ((env.next M0).toNat ≤ (M.getMem (top + 18446744073709551064#64)).toNat ∧
        ∀ b, FPiece M (M.getMem (top + 18446744073709551136#64)) (M.getMem (top + 18446744073709551144#64)).toNat b →
          ¬ InRange (M.getMem (top + 18446744073709551064#64))
            (48 * (M.getMem (top + 18446744073709551056#64)).toNat) b))

/-- **`I129` with `s3 = -1`**, the niche `P48` compares `verify_bus_balance`'s tag with. -/
def I129a : Inv := fun env ret top regs m R M => I129 env ret top regs m R M ∧ R .x19 = 18446744073709551615#64

/-- **`I138` with the claims fresh** (`CF`). -/
def I138s : Inv := fun env ret top regs m R M => I138 env ret top regs m R M ∧ CF env top regs m M

/-- **`I252` with the separation `H5`** of the column claims' buffer (capacity `s7`, pointer `sp + 0x90`). -/
def I252s : Inv := fun env ret top regs m R M =>
  I252 env ret top regs m R M ∧ H5 env top regs m M (R .x23) (M.getMem (top + 18446744073709550496#64))

/-- `S2` to `I129a`. -/
def S2s (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 170 I85 [(258, I129a), (472, X236)]

/-- `P48` from `I129a` to `I138s`. -/
def P48s (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 258 I129a [(276, I138s), (472, X236)]

/-- `S3` from `I138s` to `I252s`. -/
def S3s (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 276 I138s [(504, I252s), (384, X192)]

/-- `S4` from `I252s` to `I285s`. -/
def S4s (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  Part env p i need 504 I252s [(570, I285s), (384, X192)]

/-! ## The bus forms' pieces lie below `NEXT` -/

/-- A vector's buffer, up to its capacity, lies below `NEXT`. -/
theorem cap_lt {M : MachineState} {a b : Word} {s : Nat} (h : VecT env M a s)
    (hb : InRange (vecPtr M a) (s * (vecCap M a).toNat) b) : b.toNat < (env.next M).toNat := by
  obtain ⟨-, ⟨-, -, h3, -⟩, -⟩ := h
  rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at h3
  unfold InRange at hb
  rcases h3 with h0 | ⟨-, h2, -⟩
  · rw [h0] at hb; omega
  · unfold Env.Live at h2; rw [Nat.mul_comm] at h2; omega

/-- **Every piece of the bus forms lies below `NEXT`.** -/
theorem fpiece_lt {M : MachineState} {P b : Word} {n : Nat} (hBF : Bus.TableSumcheckT.BusFormsT env M P n)
    (hb : FPiece M P n b) : b.toNat < (env.next M).toNat := by
  rcases hb with hb | ⟨i, hi, hb⟩ | ⟨i, s, hi, hs, hb⟩
  · unfold InRange at hb
    rcases hBF.1 with h | ⟨-, -, h⟩
    · subst h; omega
    · omega
  · unfold InRange at hb
    rcases (vecT_buf (hBF.2 i hi).1).1 with h0 | ⟨-, h2, -⟩
    · rw [h0] at hb; omega
    · unfold Env.Live at h2; omega
  · have hF := (hBF.2 i hi).2 s hs
    rcases hb with hb | ⟨t, ht, hb⟩
    · exact cap_lt hF.1 hb
    · exact cap_lt (hF.2 t ht) hb

/-! ## `H5` -/

/-- **`H5` kept** by a memory agreeing below `NEXT` and at or above `top`, and on the words `W5`. -/
theorem H5.keepW {top : Word} {regs : Reg → Word} {m M X : MachineState} {c q : Word}
    (h : H5 env top regs m M c q) (hA : Agree env top M X) (hw : ∀ b, W5 top b → X.getMem b = M.getMem b) :
    H5 env top regs m X c q := by
  have hn := hA.next
  refine ⟨h.1, fun Y hY => h.2 Y ⟨hn.trans hY.1, fun b b1 b2 => ?_, fun b hb => ?_, fun b hb => ?_⟩⟩
  · exact (hY.2.1 b (by omega) b2).trans (hA.below b b1)
  · exact (hY.2.2.1 b hb).trans (hA.above b hb)
  · exact (hY.2.2.2 b hb).trans (hw b hb)

/-- **`H5` from `CF`** once `S3` has stored `W3`'s words: `X` agrees with `M` below `NEXT` and at or above `top`,
    keeps the `Layout`'s bytes, holds `W3`, and its claims' pointer and forms' words are those of `M`'s result. -/
theorem h5_intro {top : Word} {regs : Reg → Word} {m M X : MachineState} (hC : Ctx env top regs m)
    (hlim : 1264 ≤ top.toNat) (hCF : CF env top regs m M) (hR : BusResW env M (top + 18446744073709551056#64))
    (hA : Agree env top M X)
    (hlay : ∀ b : Word, top.toNat ≤ b.toNat + 752 → b.toNat + 560 < top.toNat → X.getMem b = M.getMem b)
    (hW3 : W3 env top X)
    (e90 : X.getMem (top + 18446744073709550496#64) = M.getMem (top + 18446744073709551064#64))
    (e78 : X.getMem (top + 18446744073709550472#64) = M.getMem (top + 18446744073709551136#64))
    (e80 : X.getMem (top + 18446744073709550480#64) = M.getMem (top + 18446744073709551144#64)) :
    H5 env top regs m X (M.getMem (top + 18446744073709551056#64)) (X.getMem (top + 18446744073709550496#64)) := by
  obtain ⟨M0, hn0, hL0, hO0, hA0, hl0, hfr⟩ := hCF
  obtain ⟨-, -, -, ⟨-, hBF⟩, -⟩ := hR
  rw [vecPtr_eq, vecLen_eq] at hBF
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hBF
  rw [e90]
  have hnA := hA.next
  have hnA0 := hA0.next
  refine ⟨?_, fun Y hY => ?_⟩
  · rcases hfr with h | ⟨h, -⟩
    · exact .inl h
    · exact .inr (by omega)
  obtain ⟨y1, y2, y3, y4⟩ := hY
  have hb0 : ∀ b : Word, b.toNat < (env.next M0).toNat → b.toNat < (M.getMem (top + 18446744073709551064#64)).toNat ∨
      (M.getMem (top + 18446744073709551064#64)).toNat + 48 * (M.getMem (top + 18446744073709551056#64)).toNat ≤
        b.toNat := fun b hb => by rcases hfr with h | ⟨h, -⟩ <;> omega
  have hA0Y : Agree env top M0 Y :=
    ⟨(hnA0.trans hnA).trans y1, fun b hb => (y2 b (by omega) (hb0 b hb)).trans ((hA.below b (by omega)).trans
      (hA0.below b hb)), fun b hb => (y3 b hb).trans ((hA.above b hb).trans (hA0.above b hb))⟩
  have hpO : env.Owned M0 top (regs .x13) Layouts.Proof.byteSize := by
    refine ⟨?_, hC.pO.2⟩
    rcases hC.pO.1 with h | h
    · exact .inl (by omega)
    · exact .inr h
  have w : ∀ d : Nat, 1128 < d → d ≤ 1184 → (d ≤ 1144 ∨ 1152 < d) →
      Y.getMem (top + BitVec.ofNat 64 (2 ^ 64 - d)) = X.getMem (top + BitVec.ofNat 64 (2 ^ 64 - d)) :=
    fun d h1 h2 h3 => y4 _ (by
      unfold W5
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      rcases h3 with h3 | h3
      · right; left; omega
      · left; omega)
  have k68 := w 1160 (by omega) (by omega) (by omega)
  have k50 := w 1184 (by omega) (by omega) (by omega)
  have k58 := w 1176 (by omega) (by omega) (by omega)
  have k60 := w 1168 (by omega) (by omega) (by omega)
  have k78 := w 1144 (by omega) (by omega) (by omega)
  have k80 := w 1136 (by omega) (by omega) (by omega)
  simp only [Nat.reducePow, Nat.reduceSub] at k68 k50 k58 k60 k78 k80
  obtain ⟨w1, w2, w3, -, w5⟩ := hW3
  have hk : ∀ c : Word, FPiece M (M.getMem (top + 18446744073709551136#64))
      (M.getMem (top + 18446744073709551144#64)).toNat c → Y.getMem c = M.getMem c := fun c hc => by
    have hlt := fpiece_lt hBF hc
    refine (y2 c (by omega) ?_).trans (hA.below c hlt)
    rcases hfr with h | ⟨-, ha⟩
    · omega
    · have := ha c hc
      unfold InRange at this
      omega
  refine ⟨LayS.keep hL0 hA0Y hlim fun b h1 h2 => (y4 b (by unfold W5; omega)).trans ((hlay b h1 h2).trans
    (hl0 b h1 h2)), ⟨by rw [k68]; exact w1, by rw [k68]; exact w2, ?_, ?_, ?_⟩, OpeningsT.keep hO0 hpO hA0Y⟩
  · rw [k50, k58, k60]; exact w3.mono y1
  · rw [k78, k80, e78, e80]
    exact (Bus.BusBalT.busForms_congr hBF (hnA.trans y1) hk).1
  · rw [k78, k80]; exact w5.mono y1

/-! ## The parts chained -/

/-- **From `I129a` to `S5s`'s entry `I285s`**, given `P48s`, `S3s`, `S4s`: the three parts' cuts fit. -/
theorem to285 {p : Lprog (Op Reg) Reg} {i need : Nat} (h48 : P48s env p i need) (h3 : S3s env p i need)
    (h4 : S4s env p i need) : Part env p i need 258 I129a [(570, I285s), (384, X192), (472, X236)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts
  have g570 := houts (570, I285s) (by simp)
  have g384 := houts (384, X192) (by simp)
  have g472 := houts (472, X236) (by simp)
  have g504 := h4 hstop hstk hal hW h2 hC fun o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> assumption
  have g276 := h3 hstop hstk hal hW h2 hC fun o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> assumption
  exact h48 hstop hstk hal hW h2 hC fun o ho => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> assumption

end Rv64mc.Proof.WalkT
