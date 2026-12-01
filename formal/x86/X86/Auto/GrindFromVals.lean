module

public import X86.Auto.GrindFromInv
public import X86.Auto.FindFirstDefs

/-!
# `grind_from`: the values the walks compute, as the model's

The window (`winT`, `Wn`), the mask (`maskT`, `(1 << bits) - 1`) and the lane (`laneT`, `laneN`): each term evaluated
once, then decided over the few values of its argument (`bits < 64`, the count at most four). `fnRes`: `first_nonce`'s
result over batch `b`, by `GFr.batch_res`.
-/

namespace X86.Auto.GrindFrom

open X86 X86.Sym X86.Cfg X86.Pilot X86.Pilot.ProverTr X86.Pilot.GrindN X86.Pilot.GFr
open X86.Pilot.KeccakF (lanesAt)

@[expose] public section

/-- The mask `~(-1 << bits)` the binary computes from ESI. -/
def maskT : Sym := .un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) b32)

theorem tA_n' {t : T} (hn : t.n ≤ 4) : 1 ≤ (tA t).n ∧ (tA t).n ≤ 4 := by
  unfold tA absorb
  dsimp only
  split <;> omega

section
variable [Labels]

/-- **The window**, `bits` from ten on. -/
theorem winT_eval (env : Env) {b : Nat} (hb : (env.vars 4).toNat % 2 ^ 32 = b) (h10 : 10 ≤ b) (h64 : b < 64) :
    winT.eval env = BitVec.ofNat 64 (Wn b) := by
  simp only [winT, eT, b32, ev_bin, ev_un, ev_ite, ev_lit, ev_var, sev_cmp, trunc32V, hb]
  obtain ⟨c, rfl⟩ : ∃ c : Fin 64, c.val = b := ⟨⟨b, h64⟩, rfl⟩
  clear hb h64
  revert h10
  revert c
  decide +kernel

/-- The branch on ten bits, taken. -/
theorem b_ge10 (env : Env) {b : Nat} (hb : (env.vars 4).toNat % 2 ^ 32 = b)
    (h : (SBool.not (.cmp .ult .W32 b32 (.lit 10))).eval env = true) : 10 ≤ b := by
  simp only [sev_not, sev_cmp, b32, ev_un, ev_var, ev_lit, trunc32V, cmp_ult32, hb, Bool.not_eq_true',
    decide_eq_false_iff_not, BitVec.toNat_ofNat] at h
  omega

/-- The window is not zero. -/
theorem win_ne (env : Env) {b : Nat} (hb : (env.vars 4).toNat % 2 ^ 32 = b) (h10 : 10 ≤ b) (h64 : b < 64) :
    (SBool.cmp .eq .W64 winT (.lit 0)).eval env = false := by
  rw [sev_cmp, winT_eval env hb h10 h64, ev_lit, cmp_eq, beq_eq_false_iff_ne]
  have := (win_tab ⟨b, h64⟩ h10).2.2.2
  intro h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only at *; omega)] at this
  dsimp only at *
  omega

/-- **The mask**, `bits` below 64. -/
theorem maskT_eval (env : Env) {b : Nat} (hb : (env.vars 4).toNat % 2 ^ 32 = b) (h64 : b < 64) :
    maskT.eval env = (1 : BitVec 64) <<< b - 1 := by
  simp only [maskT, b32, ev_bin, ev_un, ev_lit, ev_var, trunc32V, hb]
  obtain ⟨c, rfl⟩ : ∃ c : Fin 64, c.val = b := ⟨⟨b, h64⟩, rfl⟩
  clear hb h64
  revert c
  decide +kernel

/-- **The lane**, from the copy's count. -/
theorem laneT_eval (env : Env) {t : T} (hn : t.n ≤ 4) (hc : env.load 0 3232 8 = BitVec.ofNat 64 (tA t).n) :
    laneT.eval env = BitVec.ofNat 64 (laneN t) := by
  simp only [laneT, ev_bin, ev_lit, ev_ldS, hc, laneN]
  have h := tA_n' hn
  generalize (tA t).n = c at h ⊢
  obtain ⟨c', rfl⟩ : ∃ c' : Fin 5, c'.val = c := ⟨⟨c, by omega⟩, rfl⟩
  revert h
  revert c'
  decide +kernel

end

section
variable {t : T} {bits n0 : Nat}

/-- **`first_nonce` over batch `b`** (from `64 b` to its saturating end): the least nonce if `b` is its batch, else
none. -/
theorem fnRes (hl : IsNonce t bits 0 n0) (hn0 : n0 + 1 < 2 ^ 64) (hn : t.n ≤ 4) (hb64 : bits < 64) {b : Nat}
    (hb : b ≤ n0 / 64) {d d' : MachineData} (ht : FirstNonce.tplState d = stT (tA t))
    (ha : FirstNonce.atOf d = laneN t) (hmk : FirstNonce.maskOf d = (1 : BitVec 64) <<< bits - 1)
    (hs : FirstNonce.sOf d = 64 * b) (he : FirstNonce.eOf d = (enB (BitVec.ofNat 64 (64 * b))).toNat)
    (hq : FirstNonce.Post d d') :
    (d'.regs.get64 .rax = 1 ∧ d'.regs.get64 .rdx = BitVec.ofNat 64 n0 ∧ b = n0 / 64) ∨
      (d'.regs.get64 .rax = 0 ∧ b < n0 / 64) := by
  have e1 : (BitVec.ofNat 64 (64 * b)).toNat = 64 * b := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hst : (stB (BitVec.ofNat 64 (64 * b)) (BitVec.ofNat 64 0)).toNat = 64 * b := by
    have := stB_toNat (BitVec.ofNat 64 (64 * b)) (BitVec.ofNat 64 0)
    rw [e1, show (BitVec.ofNat 64 0).toNat = 0 from rfl] at this
    omega
  refine batch_res hl hn0 hn hb64 hb ?_
  obtain ⟨hres, -, -⟩ := hq
  rw [ht, ha, hmk, hs, he] at hres
  rw [hst]
  exact hres

open Classical in
/-- **`find_first` over windows `w … w + W - 1`**: the least nonce's batch if it is among them. -/
theorem ffRes (hl : IsNonce t bits 0 n0) (hn0 : n0 + 1 < 2 ^ 64) (hn : t.n ≤ 4) (hb64 : bits < 64) {w W : Nat}
    (hw : w ≤ n0 / 64) {d : MachineData} (ht : lanesAt d.dmem (FindFirst.tplP d) = stT (tA t))
    (hla : FindFirst.lane d = laneN t) (hwo : FindFirst.wOf d = BitVec.ofNat 64 w) (hf : FindFirst.frm d = 0)
    (hbi : FindFirst.bits d = bits) (hN : FindFirst.nOf d = W) :
    FindFirst.res d = if n0 / 64 < w + W then some (n0 / 64 - w) else none := by
  have key : ∀ i, w + i ≤ n0 / 64 → (FindFirst.predB d i = true ↔ w + i = n0 / 64) := fun i hi => by
    unfold FindFirst.predB FindFirst.pred
    rw [ht, hla, hwo, hf, hbi, decide_eq_true_iff]
    exact predV_iff hl hn0 hn hb64 hi
  unfold FindFirst.res
  rw [hN]
  split
  · exact firstIn_eq_some _ ((key _ (by omega)).2 (by omega)) W 0 W rfl (Nat.zero_le _) (by omega)
      fun j _ hj => Bool.eq_false_iff.mpr fun h => by have := (key j (by omega)).1 h; omega
  · exact firstIn_eq_none _ W 0 W rfl fun j _ hj => Bool.eq_false_iff.mpr fun h => by
      have := (key j (by omega)).1 h; omega

end

end

end X86.Auto.GrindFrom
