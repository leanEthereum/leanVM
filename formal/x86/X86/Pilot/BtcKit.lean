module

public import X86.Sym.Sound
public import X86.Sym.Walk

/-!
# `BTC` of a register by an immediate

The executor does not run `BTC`: a walk stops at it (a cut), and `btc_ok` takes the machine past it to the state
`btcState` describes (the bit flipped by an XOR, the flags unknown), from which the next walk starts.
-/

namespace X86.Pilot.BtcKit

open X86 X86.Sym

@[expose] public section

/-- `BTC` of register `r` by the immediate `b`, 64-bit. -/
def btcD (r : Reg64) (b : Int64) : Directive :=
  .instr (.regular .W64 .W64 (.btc (.reg (.low r .W64)) (.imm (.int64 b))))

/-- The state after `BTC r, b`: `r` XORed with bit `b`, the flags unknown. -/
def btcState (r : Reg64) (b : Nat) (S : SState) : Option SState := do
  let a ← S.getR (.low r .W64)
  let S₁ ← S.setR (.low r .W64) (mkBin .xor .W64 a (.lit (2 ^ b)))
  pure (S₁.setFlags ⟨none, none, none, none⟩)

theorem xor_bit (x : BitVec 64) {b : Nat} (hb : b < 64) :
    x ^^^ (BitVec.ofNat 64 1 <<< b) = x ^^^ BitVec.ofNat 64 (2 ^ b) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : 2 ^ b < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hb
  simp only [Nat.one_mod_two_pow (show 0 < 64 by decide), Nat.one_mul, Nat.mod_eq_of_lt this]

/-- **`BTC r, b`**: from a state at it, the machine reaches the next directive in the state `btcState` describes. -/
theorem btc_ok [XHostV] {env : Env} {k : Nat} {p : Program} {r : Reg64} {b : Int64} {n : Nat}
    (hn : b.toBitVec.toNat = n) (hn64 : n < 64) (hdp : (btcD r b :: p).IsInfixAt Host.prog k) {S S' : SState}
    {m : MachineData} (hwf : env.WF) (hm : Match env S m) (h : btcState r n S = some S') :
    Eventually (stepX) (fun st => Match env S' st.data ∧ st.pc = Host.addrOf (k + 1))
      ⟨m, Host.addrOf k⟩ := by
  simp only [btcState, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, S₁, hS₁, rfl⟩ := h
  have hA := hm.getR ha
  apply X86.eventually_of_interpL (.of_instr hdp rfl) hdp
  show (@Operation.interp _ ⟨.W64⟩ .W64 (.btc (.reg (.low r .W64)) (.imm (.int64 b)))
    ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩)
    (fun a s' => .done ⟨s', a⟩)).All _
  dsimp only [Operation.interp]
  refine hm.readOp hwf (o := .imm (.int64 b)) (v := .lit b.toBitVec.toNat) rfl _ ?_
  refine hm.readRM hwf (o := .reg (.low r .W64)) ha _ ?_
  intro status
  refine hm.writeDst hwf (d := .reg (.low r .W64)) hS₁ ?_ _ fun m' hm' => ?_
  · rw [eval_mkBin, hn]
    simp only [BinOp.apply, low_W64, ext_W64, Sym.eval]
    rw [xor_bit _ (by simpa [Width.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] using hn64)]
    have e : (BitVec.ofNat 64 n).toNat % Width.W64.bits = n := by
      rw [BitVec.toNat_ofNat]
      show n % 2 ^ 64 % 64 = n
      omega
    rw [e]
  · exact ⟨hm'.setFlags _ ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h),
      fun _ h => (nomatch h)⟩, rfl⟩

end

end X86.Pilot.BtcKit
