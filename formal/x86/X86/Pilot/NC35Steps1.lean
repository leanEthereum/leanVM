module

public import X86.Pilot.NC35Model
public import X86.Pilot.NC35Walks
public import X86.Spec.EnvKit
public import X86.Spec.CallStep
public import X86.Cfg.Tac
import all X86.Pilot.NC35Walks
public meta import X86.Code.F.New_call_77bcc9ac
public meta import X86.Sym

/-!
# `Terms::project`'s pool task (`New_call_35`): the frame, the entry and the exit

The frame's place below the saves (`geo`), the prologue to the first task's head or the exit (`entry`: `wE`, `wP`),
and the exit's pops and return (`exitStep`: `wX`).
-/

namespace X86.Pilot.NC35Steps1

open X86.Sym X86.Cfg X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Walks X86.Pilot.NC35Model X86.Alloc X86.AllocModel

@[expose] public section

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

/-- A register a walk keeps. -/
theorem keep_reg [Labels] {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) {qs : List Reg64}
    (h : keeps S qs = true) (q : Reg64) (hq : q ∈ qs) : d.regs.get64 q = (Sym.reg q).eval E :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

/-- RSP after the prologue's alignment: the frame's base plus 5888. -/
theorem rsp_al {m : MachineData} (x : BitVec 64) (hx : x = SA m) :
    BinOp.apply .and .W64 x (BitVec.ofNat 64 18446744073709551584) = G m + BitVec.ofNat 64 5888 := by
  subst hx
  simp only [BinOp.apply, low_W64, ext_W64]
  unfold G
  exact (BitVec.sub_add_cancel _ _).symm

def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]

variable [AllocModel]

omit [AllocModel] in
theorem geo_nat (r s : Nat) (hl : s + 8192 ≤ r) (k0 : r - (s + 8192) + (s + 8200) ≤ 2 ^ 64) :
    (32 * ((r - 48) / 32) - 5888) % 32 = 0 ∧ r - (s + 8192) + s + 2000 ≤ 32 * ((r - 48) / 32) - 5888 ∧
      32 * ((r - 48) / 32) - 5888 + 5888 ≤ r - 48 ∧ r - (s + 8192) + (s + 8200) ≤ 2 ^ 64 := by
  refine ⟨?_, ?_, ?_, k0⟩ <;> clear k0 <;> omega

theorem geo {m : MachineData} (hpre : Pre m) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (Z m).toNat = (rspOf m).toNat - (stack + 8192) ∧ (G m).toNat % 32 = 0 ∧
      (Z m).toNat + stack + 2000 ≤ (G m).toNat ∧ (G m).toNat + 5888 ≤ (SA m).toNat ∧
      (Z m).toNat + (stack + 8200) ≤ 2 ^ 64 := by
  have hl := hpre.sp
  have k0 := hpre.kNw
  have hr := (rspOf m).isLt
  unfold NoWrap at k0
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hz : (Z m).toNat = (rspOf m).toNat - (stack + 8192) := by
    unfold Z; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  have hg : (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 5888 := by
    unfold G; rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]; omega
  rw [hz] at k0
  obtain ⟨n1, n2, n3, n4⟩ := geo_nat _ _ hl k0
  rw [hsa, hz, hg]
  exact ⟨rfl, rfl, n1, n2, n3, n4⟩

theorem g_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 5888) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega)]

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o n : Nat} (h : o + n ≤ 5888) :
    Mapped d (G m + BitVec.ofNat 64 o) n ∧ NoWrap (G m + BitVec.ofNat 64 o) n := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have e := g_add hpre (o := o) (by omega)
  exact part_ok hpre.kMap hpre.kNw hk (by rw [e]; omega) (by rw [e]; omega)

theorem mapG0 {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 5888 ∧ NoWrap (G m) 5888 := by
  have h := mapG hpre hk (o := 0) (n := 5888) (by decide)
  rwa [BitVec.add_zero] at h

/-- The saves' region, inside the stack. -/
theorem mapSA {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (SA m) 56 ∧ NoWrap (SA m) 56 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

/-- The saves and the return address lie above the frame. -/
theorem svWs_G {m : MachineData} (hpre : Pre m) : ∀ p ∈ svWs m, ∀ j < 8,
    ¬((G m).toNat ≤ (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat ∧
      (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat < (G m).toNat + 5888) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  intro p hp j hj hL
  have hp1 : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hL
  omega

/-- No slot below `s`. -/
theorem done_le {m : MachineData} {V : MachineData → Nat → Nat → BitVec 64} {d : DataMem} {b : Nat}
    (h : b ≤ sOf m) : Done m V d b :=
  ⟨fun _ h1 h2 => absurd h2 (by omega), fun _ _ h1 h2 h3 => absurd h3 (by omega)⟩

section
variable [XHostV]

end

end

end X86.Pilot.NC35Steps1
