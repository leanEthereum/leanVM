module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Execute_hint_name
public meta import X86.Code.F.Execute_hint_name
public meta import X86.Sym

/-!
# Pilot: `cpu::execute::hint_name`, two switch tables

`hint_name(h)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): the name of a hint's variant, a
`&'static str`. LTO passes the variant's index in EDI; the name's length comes from a byte table, its address from a
table of 16 words, both read at the index, which the walk bounds by 16 (`SState.withBound`).
-/

namespace X86.Pilot.HintName

open X86.Sym X86.Code.F.Execute_hint_name

@[expose] public section

def lenL : Label := ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu7execute9hint_name"
def ptrL : Label := ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu7execute9hint_name.808"

/-- The index, EDI. -/
def xS : Sym := .un .trunc .W32 (.reg .rdi)

/-- The tables (regions 0 and 1, at their labels), the return address (region 2); the index below 16. -/
def S0 : SState := init [16, 128, 8] [(.rsp, .ptr 2 0)] [(lenL, 0), (ptrL, 1)] [(xS, 16)]

sym_walk hW := run code jumps [] 0 S0

theorem hW_ok : (hW.S0.reg .rax == some (.loadx 1 0 (.bin .mul .W64 xS (.lit 8)) 8) &&
    hW.S0.reg .rdx == some (.un (.zext .W8) .W32 (.loadx 0 0 xS 1)) && hW.S0.reg .rsp == some (.ptr 2 8) &&
    csOk hW.S0 && hW.S0.mem == []) = true := by decide +kernel

/-- The names' lengths, in the variants' order: `FrameAddress` to `Print`. -/
def lenBytes : List UInt8 := [12, 11, 5, 8, 8, 11, 12, 11, 8, 12, 15, 17, 10, 10, 7, 5]

theorem lenBytes_length : lenBytes.length = 16 := rfl

theorem zext8 : ∀ b < 2 ^ 8, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b) = BitVec.ofNat 64 b := by
  decide +kernel

def idxOf (m : MachineData) : Nat := (m.regs.get64 .rdi).toNat % 2 ^ 32

section
variable [XHost]

def lenT : BitVec 64 := (Labels.label lenL).toBitVec
def ptrT : BitVec 64 := (Labels.label ptrL).toBitVec

/-- The precondition: the index a variant's; the tables and the return address data memory, apart, not wrapping;
the lengths' bytes. -/
structure Pre (m : MachineData) : Prop where
  idx : idxOf m < 16
  lAt : BytesAt m.dmem lenT lenBytes
  lNw : NoWrap lenT 16
  pMap : Mapped m.dmem ptrT 128
  pNw : NoWrap ptrT 128
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  lp : Apart lenT 16 ptrT 128
  lk : Apart lenT 16 (rspOf m) 8
  pk : Apart ptrT 128 (rspOf m) 8

/-- The postcondition: the name's address from the word table, its length from the byte table; memory and the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  m'.regs.get64 .rax = word m.dmem (ptrT + BitVec.ofNat 64 (8 * idxOf m)) ∧
    m'.regs.get64 .rdx = BitVec.ofNat 64 ((lenBytes[idxOf m]?).getD 0).toNat ∧ m'.dmem = m.dmem ∧ Saved m m'

theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hmapL : Mapped m.dmem lenT 16 := fun i hi => by
    rw [hpre.lAt i (by rw [lenBytes_length]; exact hi)]
    rfl
  let E := Env.ofMachine m [(lenT, 16), (ptrT, 128), (rspOf m, 8)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmapL, hpre.lNw⟩, ⟨hpre.pMap, hpre.pNw⟩, ⟨hpre.kMap, hpre.kNw⟩, trivial⟩
    (by simp [E, hpre.lp, hpre.lk, hpre.pk])
  have hx : xS.eval E = BitVec.ofNat 64 (idxOf m) := by
    show UnOp.apply .trunc .W32 (m.regs.get64 .rdi) = _
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.apply, idxOf, low, ext, Width.bits]
  have hxn : (xS.eval E).toNat = idxOf m := by
    rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hpre.idx; omega)]
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
      ⟨rfl, rfl, trivial⟩ ⟨show (xS.eval E).toNat < 16 by rw [hxn]; exact hpre.idx, trivial⟩ trivial
  have hok := hW_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hax, hdx⟩, hsp⟩, hcs⟩, hmem⟩ := hok
  refine walk_then hp hW hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = m.dmem := Match.dmem_eq hm' hwf hmem
  obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 2) (sz := 8) rfl hpre.kMap (by decide) rfl hsp hpc'
  refine ⟨hpcR, hspR, ?_, ?_, hd, hm'.calleeSaved hcs, hd ▸ Kept.refl _, hm'.df⟩
  · rw [hm'.regs .rax _ hax]
    show E.load 1 (0 + (BinOp.apply .mul .W64 (xS.eval E) (BitVec.ofNat 64 8)).toNat) 8 = _
    have h8 : (BinOp.apply .mul .W64 (xS.eval E) (BitVec.ofNat 64 8)).toNat = 8 * idxOf m := by
      simp only [BinOp.apply, low_W64, ext_W64, hx, BitVec.toNat_mul, BitVec.toNat_ofNat]
      have := hpre.idx
      omega
    rw [h8, Nat.zero_add]
    exact load_eq (r := 1) rfl hpre.pMap (by have := hpre.idx; omega)
  · rw [hm'.regs .rdx _ hdx]
    have hi := hpre.idx
    have hb : (Sym.loadx 0 0 xS 1).eval E = BitVec.ofNat 64 ((lenBytes[idxOf m]?).getD 0).toNat := by
      show BitVec.ofInt 64 (Int.ofBytes ((List.range 1).map fun i =>
        (m.dmem.get? (E.base 0 + BitVec.ofNat 64 (0 + (xS.eval E).toNat + i))).getD 0)) = _
      rw [Env.base_eq (b := lenT) (n := 16) rfl, hxn]
      simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil,
        Int.zero_mul, Int.zero_add, Nat.add_zero, Nat.zero_add, BitVec.ofInt_natCast]
      rw [hpre.lAt (idxOf m) (by rw [lenBytes_length]; exact hi), List.getElem?_eq_getElem]
    show UnOp.apply (.zext .W8) .W32 ((Sym.loadx 0 0 xS 1).eval E) = _
    rw [hb]
    exact zext8 _ (UInt8.toNat_lt _)

end

end

end X86.Pilot.HintName
