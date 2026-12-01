module

public import X86.Pilot.NewCall0Model
public import X86.Pilot.NewCall0Walks
public import X86.Spec.EnvKit
public import X86.Spec.CallStep
public import X86.Cfg.Tac
public import X86.Cfg.Tac2
import all X86.Pilot.NewCall0Walks
public meta import X86.Code.F.New_call_8b9d0ddb
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): the frame and the entry

The frame's place below the entry's RSP (`geo`), and the prologue to the first head or, with no index, the return
(`entry`, `w0`).
-/

namespace X86.Pilot.NewCall0Steps1

open X86.Sym X86.Cfg X86.Code.F.New_call_8b9d0ddb X86.Pilot.NewCall0Walks X86.Pilot.NewCall0Model X86.Alloc X86.AllocModel

@[expose] public section

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A register a walk keeps. -/
theorem keep_reg [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) (q : Reg64) (hq : q ∈ qs) : d.regs.get64 q = (Sym.reg q).eval E :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

theorem r_add (m : MachineData) : R m + BitVec.ofNat 64 3384 = rspOf m := BitVec.sub_add_cancel _ _

theorem r_sa (m : MachineData) : R m + BitVec.ofNat 64 3336 = SA m := by
  unfold R SA
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem r_ret8 (m : MachineData) : R m + BitVec.ofNat 64 3392 = rspOf m + 8#64 := by
  rw [show BitVec.ofNat 64 3392 = BitVec.ofNat 64 3384 + BitVec.ofNat 64 8 from rfl, ← BitVec.add_assoc, r_add]

variable [AllocModel]

/-- The frame as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (R m).toNat = (rspOf m).toNat - 3384 ∧ (SA m).toNat = (rspOf m).toNat - 48 ∧
      (Z m).toNat = (rspOf m).toNat - (stack + KS) ∧ stack + KS ≤ (rspOf m).toNat ∧
      (Z m).toNat + (stack + KS + 8) ≤ 2 ^ 64 ∧ (R m).toNat % 16 = 0 ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have hl := hpre.sp
  have hal := hpre.al
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hk : KS = 65536 := rfl
  have hR : (R m).toNat = (rspOf m).toNat - 3384 := by
    unfold R; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hS : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hZ : (Z m).toNat = (rspOf m).toNat - (stack + KS) := by
    unfold Z; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  refine ⟨hR, hS, hZ, hl, k0, ?_, by omega⟩
  rw [hR]
  omega

theorem r_off {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 3392) :
    (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := geo hpre
  have hk : KS = 65536 := rfl
  rw [toNat_add_ofNat (R m) o (by omega)]

/-- The frame's region, inside the stack window. -/
theorem mapR {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (R m) 3392 ∧ NoWrap (R m) 3392 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

/-- A byte of the frame's region is in the stack window. -/
theorem r_in_Z {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : (R m).toNat ≤ q.toNat)
    (h' : q.toNat < (R m).toNat + 3392) : InRange (Z m) (stack + KS + 8) q := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  rw [inRange_iff (by omega)]
  omega

/-- The saves and the return address: frame offsets 3336 to 3392. -/
theorem svWs_off {m : MachineData} (hpre : Pre m) : ∀ p ∈ svWs m, ∀ j < 8,
    (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (R m).toNat + 3336 + p.1 + j ∧ p.1 ≤ 48 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  intro p hp j hj
  have hp1 : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine ⟨?_, hp1⟩
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- The registry's entries through writes inside the stack window. -/
theorem live_Z {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (Z m) (stack + KS + 8) q) : ∀ q, live d' q = live d q :=
  fun q => congrFun (AllocModel.live_congr fun _ hi =>
    hf _ fun hx => not_inRange_of_apart hpre.kG.symm AllocModel.base_nw hpre.kNw hi (hX _ hx)) q

/-- No slot below `s`. -/
theorem done_le {m : MachineData} {RV : SlotV} {BL : SlotB} {d : DataMem} {b : Nat} (h : b ≤ sOf m) :
    Done m RV BL d b :=
  ⟨fun _ => d, fun _ h1 h2 => absurd h2 (by omega), fun _ _ h1 h2 h3 => absurd h3 (by omega)⟩

section
variable [XHostV]

end

end

end X86.Pilot.NewCall0Steps1
