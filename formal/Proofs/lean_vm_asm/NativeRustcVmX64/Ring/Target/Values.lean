module

public import NativeRustcVmX64.Ring.Target.Basic
import Mathlib.Tactic.IntervalCases

/-! The symbolic turns interpret only frame-relative pointers and three-word model values. -/
namespace NativeRustcVmX64.Ring.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript LeafFrame
open NativeRustcVm.Transcript (off off_add off_zero)
open NativeRustcVm (EWAt WordAt)
open NativeVm.Model NativeRustcVm.Ring

@[expose] public section

def limbBits (x : EW) (k : Nat) : BitVec 64 :=
  match k with | 0 => x.c0.toBitVec | 1 => x.c1.toBitVec | _ => x.c2.toBitVec

def vars (m0 : MachineData) (i : Nat) : BitVec 64 :=
  if i = 0 then fA m0 else if i = 1 then outA m0 else limbBits (result m0 ((i - 2) / 3)) ((i - 2) % 3)

abbrev E (m0 m : MachineData) (ret : BitVec 64) : Env := frameEnv m0 m F [] (vars m0) ret
abbrev EOut (m0 m : MachineData) : Env := frameEnv m0 m F [(outA m0, 24)] (vars m0) 0

def inputValue (m0 : MachineData) (j : Nat) :=
  if j = 0 then gen else result m0 (if op j = .rotate then j - 4 else j - 1)

def accum (m0 : MachineData) : Nat → EW
  | 0 => result m0 3
  | j + 1 => accum m0 j + result m0 (mulIndex (j + 1))

end

public section

variable [Kraken.Labels] {m0 m m' : MachineData} {ret : BitVec 64} {rest : List (BitVec 64 × Nat)}

abbrev EnvV (m0 m : MachineData) (rest : List (BitVec 64 × Nat)) (ret : BitVec 64) : Env :=
  frameEnv m0 m F rest (vars m0) ret

/-- The modeled symbols are independent of temporary machine registers and the return address. -/
lemma stable_eval (u : Sym) (h : stableExpr u = true) {rs' : List (BitVec 64 × Nat)} {ret' : BitVec 64} :
    u.eval (EnvV m0 m rest ret) = u.eval (EnvV m0 m' rs' ret') := by
  cases u with
  | var | lit => rfl
  | ptr r o => cases r with | zero => rfl | succ r => cases h
  | bin op w a b =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    exact congrArg₂ (op.apply w) (stable_eval a ha) (stable_eval b hb)
  | _ => cases h
termination_by sizeOf u

lemma value_eval (j k : Nat) (hk : k < 3) : (value j k).eval (EnvV m0 m rest ret) = limbBits (result m0 j) k := by
  change vars m0 (2 + 3*j + k) = _
  unfold vars
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show (2 + 3*j + k - 2) / 3 = j by omega,
    show (2 + 3*j + k - 2) % 3 = k by omega]

lemma limb_eval (j k : Nat) (hk : k < 3) : (limb j k).eval (EnvV m0 m rest ret) = limbBits (inputValue m0 j) k := by
  by_cases hj : j = 0
  · subst j
    interval_cases k <;> rfl
  · simp only [limb, inputValue, hj, ite_false, value_eval _ _ hk]

omit [Kraken.Labels] in
lemma limb_xor (x y : EW) (k : Nat) (hk : k < 3) :
    limbBits (x + y) k = limbBits x k ^^^ limbBits y k := by
  interval_cases k <;> exact UInt64.toBitVec_xor _ _

lemma accum_eval (j k : Nat) (hk : k < 3) :
    (accSym k j).eval (EnvV m0 m rest ret) = limbBits (accum m0 j) k := by
  induction j with
  | zero => exact value_eval 3 k hk
  | succ j ih =>
    simp only [accSym, Sym.eval, BinOp.apply, low_W64, ext_W64, accum, ih,
      value_eval _ _ hk, limb_xor _ _ _ hk]

omit [Kraken.Labels] in
lemma acc_final (m0 : MachineData) : accum m0 7 = ringTarget (ss m0) (fs m0) (gs m0) := sum_eq m0

omit [Kraken.Labels] in
lemma finCoeff (j : Nat) : p j < 8 := by dsimp [p]; omega

lemma ptr_eval (j : Nat) : (Sym.ptr 0 (j : Int)).eval (EnvV m0 m rest ret) = loc m0 j := by
  change fb m0 + BitVec.ofInt 64 (j : Int) = _
  rw [BitVec.ofInt_natCast]

lemma fPtr_eval (j : Nat) (hop : op j = .multiply) : (argI j).eval (EnvV m0 m rest ret) = off (fA m0) (24 * p j) := by
  unfold argI
  rw [hop]
  by_cases hj : p j = 0
  · simp only [hj, ite_true, Nat.mul_zero, off_zero]
    rfl
  · simp only [hj, ite_false, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl

omit [Kraken.Labels] in
/-- A symbolic write located by the executor's newest-write lookup. -/
lemma foundWrite {ws : List Write} {r i k : Nat} {s : Sym} (he : findWrite r i ws = some (s, k)) :
    ∃ w ∈ ws, w.r = r ∧ w.off ≤ i ∧ i < w.off + w.n ∧ w.v = s ∧ i - w.off = k := by
  induction ws with
  | nil => cases he
  | cons w ws ih =>
    rw [findWrite_cons] at he
    split at he
    · rename_i h
      cases he
      exact ⟨w, .head _, h.1, h.2.1, h.2.2, rfl, rfl⟩
    · obtain ⟨w', hw', hs⟩ := ih he
      exact ⟨w', .tail _ hw', hs⟩

omit [Kraken.Labels] in
lemma notFound {ws : List Write} {r i : Nat} (he : findWrite r i ws = none) (w : Write) (hw : w ∈ ws) :
    ¬ (w.r = r ∧ w.off ≤ i ∧ i < w.off + w.n) := by
  induction ws with
  | nil => cases hw
  | cons v ws ih =>
    rw [findWrite_cons] at he
    split at he
    · cases he
    · rename_i h
      rcases List.mem_cons.mp hw with rfl | hw
      · exact h
      · exact ih he hw

omit [Kraken.Labels] in
lemma noWrites {ws : List Write} {r i : Nat} (he : ∀ w ∈ ws, ¬ (w.r = r ∧ w.off ≤ i ∧ i < w.off + w.n)) :
    findWrite r i ws = none := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [findWrite_cons, ite_eq_right (he w (.head _)), ih (fun w hw ↦ he w (.tail _ hw))]

omit [Kraken.Labels] in
/-- The complete bytes of an established word also specify the executor's memory byte. -/
lemma wordByte {o i : Nat} {w : BitVec 64} (h : WordAt m.dmem (loc m0 o) (UInt64.ofBitVec w))
    (hle : o ≤ i) (hi : i < o + 8) : m.dmem.get? (loc m0 i) = some (byteOf w (i - o)) := by
  have hi' : i - o < 8 := by omega
  have hb := h (i - o) (by rw [NativeRustcVm.length_wordBytes]; exact hi')
  rw [NativeRustcVm.addr_add] at hb
  change m.dmem.get? (loc m0 (o + (i - o))) = _ at hb
  rw [show o + (i - o) = i by omega] at hb
  simpa only [Hasher.wordBytes_ofBitVec, List.getElem_map, List.getElem_range] using hb

/-- Start or resume a template built with `init`, with some exact words supplied. -/
lemma template_match {known : List (Reg64 × Sym)} {ws : List Write}
    (hreg : ∀ r s, (init [1720] known).reg r = some s → reg m r = s.eval (E m0 m ret))
    (hword : ∀ i < 1720, ∀ s k, findWrite 0 i ws = some (s, k) →
      m.dmem.get? (loc m0 i) = some (byteOf (s.eval (E m0 m ret)) k)) :
    Match (E m0 m ret) { init [1720] known with mem := ws } m := by
  have hb : Match (E m0 m ret) (init [1720] []) m := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial trivial
  refine ⟨hreg, hb.flags, hb.regions, ?_, hb.labels, hb.bounds, hb.aliases, hb.outside, hb.known,
    hb.roRegions, hb.vregs, hb.df⟩
  intro r b n he i hi
  cases r with
  | zero =>
    cases he
    unfold memByte
    cases hf : findWrite 0 i ws with
    | none => rfl
    | some u => exact hword i hi u.1 u.2 hf
  | succ r => simp at he

omit [Kraken.Labels] in
lemma template_reg (A : SState) (j : Nat) (r : Reg64) :
    (nextTemplate j A).reg r = some (if r = .rsp then .ptr 0 8 else keptReg A r) := by
  cases r <;> rfl

lemma startMatch (h : Ctx m0 8 m) (hf : reg m .rbp = fA m0) (hw : OutAt m0 m) :
    Match (E m0 m ret) turnStart m := by
  refine template_match ?_ ?_
  · intro r s hs
    cases r <;> cases hs <;> first | exact hf | exact h.frame.rsp_eval | rfl
  · intro i hi s k he
    rw [findWrite_cons] at he
    split at he
    · rename_i hey
      cases he
      exact wordByte hw hey.2.1 hey.2.2
    · cases he

end
end NativeRustcVmX64.Ring.Target
