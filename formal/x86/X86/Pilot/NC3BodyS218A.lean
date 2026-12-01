module

public import X86.Pilot.NC3BodyKit2
public import X86.Pilot.NC3BodyS218Ln
public import X86.Pilot.NC3BodyS218W

/-!
# `New_call_3`'s pack turn: `chi` (218 to 241)

From pack `q`'s head (`H218`), `pA` leaves `chi`'s eight lanes in YMM0 and YMM1 (`P241`): R10 and YMM2 to YMM7 changed,
nothing written.
-/

namespace X86.Pilot.NC3BodyS218A

open X86.Sym X86.Cfg X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model X86.Pilot.NC3Kit
open X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyS218Defs X86.Pilot.NC3BodyS218Ln
open X86.Pilot.NC3BodyS218W

@[expose] public section

section
variable [Labels]

/-- `chi`'s lane from the packs' words. -/
theorem chi_of {m : MachineData} {j r z x q : Nat} {E : Env} (hx : x < 5) (h8 : ∀ e < 4, ln E (.reg .mm8) e = onesV)
    (hL : ∀ i < 3, ∀ l < 8, E.load i (8 * l) 8 = embL m j (jsN r z ((x + i) % 5)) q l) {h e : Nat} (hh : h < 2)
    (he : e < 4) : ln E (chiT h) e = chiL m j r z x q (4 * h + e) := by
  have h0 := hL 0 (by decide) (4 * h + e) (by omega)
  simp only [Nat.add_zero, Nat.mod_eq_of_lt hx] at h0
  rw [chi_lane E h he, h8 e he, show 32 * h + 8 * e = 8 * (4 * h + e) by omega, h0,
    hL 1 (by decide) _ (by omega), hL 2 (by decide) _ (by omega)]
  unfold chiL
  rw [BitVec.xor_comm (embL m j (jsN r z ((x + 2) % 5)) q (4 * h + e)), BitVec.xor_comm]

omit [Labels] in
theorem shl6 (q : Nat) : BitVec.ofNat 64 q <<< 6 = BitVec.ofNat 64 (64 * q) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The pack's address from the walk's alias. -/
theorem pk_eval (E : Env) (g : Reg64) {a : BitVec 64} {q : Nat} (ha : E.regs g = a)
    (h8 : E.regs .r8 = BitVec.ofNat 64 q) : (pkS g).eval E = a + BitVec.ofNat 64 (64 * q) := by
  simp only [pkS, Sym.eval, BinOp.apply, low_W64, ext_W64, ha, h8,
    show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl]
  congr 1
  exact shl6 q

end

variable [AllocModel] [XHostV]

/-- Pack `q` of slot `c` of `e`. -/
def pkA (m : MachineData) (c q : Nat) : BitVec 64 := F m + BitVec.ofNat 64 (736 + 2048 * c + 64 * q)

/-- At 241: `st` but R10 and YMM0 to YMM7, `chi`'s lanes in YMM0 (0 to 3) and YMM1 (4 to 7). -/
structure P241 (k : Nat) (m : MachineData) (j r z x q : Nat) (st st1 : MachineState) : Prop where
  pc : st1.pc = Host.addrOf (k + 241)
  fr : SameOutside st.data.dmem st1.data.dmem fun _ => False
  kd : Kept st.data.dmem st1.data.dmem
  regs : ∀ g ∈ keptA, st1.data.regs.get64 g = st.data.regs.get64 g
  df : st1.data.df = st.data.df
  vk : ∀ v ∈ [RegMm.mm8, .mm9, .mm10, .mm11, .mm12], st1.data.zmms.get512 v = st.data.zmms.get512 v
  chi : ∀ l < 8, (st1.data.zmms.get512 (if l < 4 then .mm0 else .mm1)).extractLsb' (64 * (l % 4)) 64 =
    chiL m j r z x q l

theorem pk_add {m : MachineData} (hpre : Pre m) {c q o : Nat} (hc : c < 5) (hq : q < 32) (ho : o ≤ 64) :
    (pkA m c q + BitVec.ofNat 64 o).toNat = (F m).toNat + (736 + 2048 * c + 64 * q + o) := by
  unfold pkA
  rw [← add_ofNat_add]
  exact f_add hpre (by omega)

end

end X86.Pilot.NC3BodyS218A
