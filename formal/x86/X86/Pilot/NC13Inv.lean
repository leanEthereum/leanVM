module

public import X86.Pilot.NC13Model
public import X86.Spec.EnvKit
public import X86.Spec.CallStep

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): the frame and the outer invariants

The precondition the contract takes (`PreX`: `NC13Model.Pre` and the stack's apartness from what the task writes and
reads, the writes' from `eq`'s tables), the frame's place below the saves (`geo`), the frame's constants (`Cst`),
what every point after the prologue keeps (`Base`), the blocks done (`Prog`), the block head (`At22`), the exit
(`EX`).
-/

namespace X86.Pilot.NC13Inv

open X86.Sym X86.Pilot.NC13Model

@[expose] public section

/-! ## The frame -/

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The saves' base: RSP after the six pushes. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- The frame region's base: 2368 below the 32-aligned base under the saves (RSP at offset 32). -/
def G (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 2368
/-- Frame word at offset `o`. -/
def fwd (m : MachineData) (d : DataMem) (o : Nat) : BitVec 64 := word d (G m + BitVec.ofNat 64 o)
/-- Block `b`'s output. -/
def outA (m : MachineData) (b : Nat) : BitVec 64 := outB m + BitVec.ofNat 64 (192 * b)
/-- The words `CallFrame` keeps at `SA`: the saves, the return address. -/
def svWs (m : MachineData) : List (Nat × BitVec 64) :=
  [(0, m.regs.get64 .rbx), (8, m.regs.get64 .r12), (16, m.regs.get64 .r13), (24, m.regs.get64 .r14),
    (32, m.regs.get64 .r15), (40, m.regs.get64 .rbp), (48, word m.dmem (rspOf m))]

theorem sa48 (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

section
variable [XHostV]

/-- The precondition: `Pre`, the stack apart from the outputs, the groups and every object read, and every byte
written apart from `eq`'s tables. -/
structure PreX (m : MachineData) : Prop extends Pre m where
  zOut : Apart (Z m) 8200 (outB m + BitVec.ofNat 64 (192 * sOf m)) (192 * (eOf m - sOf m))
  zGrp : ∀ b task t j, Grp m b task t j → Apart (grA m t task j) 1024 (Z m) 8200
  zRd : ∀ p, InRange (Z m) 8200 p →
    (∀ t < 3, ¬ InRange (rowsP m t) (16 * (rowsN m t).toNat) p ∧ ¬ InRange (onesP m t) (16 * onesN m t) p) ∧
    ¬ InRange AccReduce.T 16 p ∧ (eqS m ≠ 0 → ¬ InRange (eqS m) 56 p)
  eqT : eqS m ≠ 0 → ∀ p, Wr m p →
    ¬ InRange (eqW m 8) (16 * (eqW m 16).toNat) p ∧ ¬ InRange (eqW m 32) (16 * (eqW m 40).toNat) p

theorem geo {m : MachineData} (hpre : Pre m) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (Z m).toNat = (rspOf m).toNat - 8192 ∧ (G m).toNat % 32 = 0 ∧
      (Z m).toNat + 5000 ≤ (G m).toNat ∧ (G m).toNat + 2368 ≤ (SA m).toNat ∧ (Z m).toNat + 8200 ≤ 2 ^ 64 := by
  have hl := hpre.kLo
  have k0 := hpre.kNw
  have hr := (rspOf m).isLt
  unfold NoWrap at k0
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hz : (Z m).toNat = (rspOf m).toNat - 8192 := by
    unfold Z; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  have hg : (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 2368 := by
    unfold G; rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]; omega
  rw [hz] at k0
  refine ⟨hsa, hz, ?_, ?_, ?_, by omega⟩ <;> omega

theorem g_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 2368) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega)]

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o n : Nat} (h : o + n ≤ 2368) :
    Mapped d (G m + BitVec.ofNat 64 o) n ∧ NoWrap (G m + BitVec.ofNat 64 o) n := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have e := g_add hpre (o := o) (by omega)
  exact part_ok hpre.kMap hpre.kNw hk (by rw [e]; omega) (by rw [e]; omega)

theorem mapG0 {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 2368 ∧ NoWrap (G m) 2368 := by
  have h := mapG hpre hk (o := 0) (n := 2368) (by decide)
  rwa [BitVec.add_zero] at h

/-- The saves' region, inside the stack. -/
theorem mapSA {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (SA m) 56 ∧ NoWrap (SA m) 56 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

/-- An object the walks read, mapped and apart from the stack. -/
theorem envQ {m : MachineData} (hpre : Pre m) {q : BitVec 64 × Nat} (hq : q ∈ env0 m) :
    Mapped m.dmem q.1 q.2 ∧ NoWrap q.1 q.2 ∧ Apart (Z m) 8200 q.1 q.2 :=
  ⟨hpre.eMap q hq, hpre.eNw q hq, (List.pairwise_cons.mp hpre.eAp).1 q hq⟩

/-- The saves and the return address lie above the frame. -/
theorem svWs_G {m : MachineData} (hpre : Pre m) : ∀ p ∈ svWs m, ∀ j < 8,
    ¬((G m).toNat ≤ (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat ∧
      (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat < (G m).toNat + 2368) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  intro p hp j hj hL
  have hp1 : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hL
  omega

/-! ## The invariants -/

/-- The frame's constants (the prologue's copies of the closure and `e`). -/
structure Cst (m : MachineData) (d : DataMem) : Prop where
  c96 : fwd m d 96 = fP m
  c104 : fwd m d 104 = outB m
  c112 : fwd m d 112 = bP m
  c120 : fwd m d 120 = nP m
  c128 : fwd m d 128 = m.regs.get64 .rdx

/-- What every point after the prologue keeps. -/
structure Base (m : MachineData) (st : MachineState) : Prop where
  rsp : rspOf st.data = G m + BitVec.ofNat 64 32
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (svWs m) st.data
  cst : Cst m st.data.dmem

/-- The outputs, blocks `s..b`'s groups, or the stack. -/
def Fr (m : MachineData) (b : Nat) (p : BitVec 64) : Prop :=
  InRange (outA m (sOf m)) (192 * (eOf m - sOf m)) p ∨
    (∃ b' task t j, b' < b ∧ Grp m b' task t j ∧ InRange (grA m t task j) 1024 p) ∨ InRange (Z m) 8200 p

/-- Blocks `s..b` done: their messages stored, their groups' values as the Rust leaves them. -/
structure Prog (m : MachineData) (d : DataMem) (b : Nat) : Prop where
  out : ∀ b', sOf m ≤ b' → b' < b → ∀ t < 3, ∀ c < 4, ∀ w < 2,
    word d (outB m + BitVec.ofNat 64 (192 * b' + 64 * t + 16 * c + 8 * w)) = blkMsg m b' t c w
  grp : ∀ b' task t j, b' < b → Grp m b' task t j → ∀ q < 128,
    word d (grA m t task j + BitVec.ofNat 64 (8 * q)) = grpW m t task j q

/-- Inside block `b`: its index in range, the bytes written so far, the blocks done. -/
structure Blk (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  ge : sOf m ≤ b
  lt : b < eOf m
  frame : SameOutside m.dmem st.data.dmem (Fr m b)
  done : Prog m st.data.dmem b

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- Block `b`'s head (22): RAX `b`. -/
structure At22 (k : Nat) (m : MachineData) (b : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 22)
  rax : st.data.regs.get64 .rax = BitVec.ofNat 64 b
  blk : Blk m b st
  base : Base m st

/-- The exit (391): every block done. -/
structure EX (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 391)
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  cf : CallFrame m (SA m) (svWs m) st.data
  frame : SameOutside m.dmem st.data.dmem (Fr m (eOf m))
  done : Prog m st.data.dmem (eOf m)

end

end

end X86.Pilot.NC13Inv
