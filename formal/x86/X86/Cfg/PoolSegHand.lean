module

public import X86.Cfg.PoolSegKit
public import X86.Cfg.PoolSitesW
public import X86.Cfg.PoolRelWords
public import X86.Sym.Div
public import X86.Cfg.Tac2

/-!
# The segments' shared facts: the image, 32-bit conditions, hand steps

* `SegImg`: the image facts the segments need: `POOL` and `start` below `2^32` (the code moves their addresses as
  32-bit immediates, `movl $POOL+52, %esi`).
* `pool_imm`, `start_imm`: those immediates' values.
* `cmp_and32_zero`: `testl %r, %r` then `je`/`jne`; `lea_dec32`: `leal -1(%r), %e`.
* `div_step1`, `step_divI`: `DIV` with RDX zero and a nonzero divisor, one step (`div_ok` as Kraken's step);
  `step_divI` over the start `init []`, whose `divState` a decision names.
* `step_callR`: `callq *%r` (`pushedR`: the return address pushed; `pushedR_ret`, `pushedR_rsp`, `pushedR_reg`,
  `pushedR_out`).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.Cfg X86.Conc X86.Conc.SitesW

@[expose] public section

variable [Host]

/-- **The image facts of the segments.** -/
structure SegImg : Prop where
  pool : (Labels.label poolL).toBitVec.toNat + 64 < 2 ^ 32
  start : (lab startL).toBitVec.toNat < 2 ^ 32

/-- `$POOL+o` as a 32-bit immediate. -/
theorem pool_imm (hi : SegImg) (env : Sym.Env) (o : Nat) (ho : o ≤ 64) :
    (Sym.un .trunc .W32 (.bin .add .W64 (.label poolL) (.lit o))).eval env =
      (Labels.label poolL + Int64.ofNat o).toBitVec := by
  have := hi.pool
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, UnOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat, Int64.toBitVec_add, Int64.toBitVec_ofNat']
  omega

theorem pool_imm52 (hi : SegImg) (env : Sym.Env) :
    (Sym.un .trunc .W32 (.bin .add .W64 (.label poolL) (.lit 52))).eval env = poolA 52 := by
  rw [pool_imm hi env 52 (by omega)]
  rfl

theorem pool_imm60 (hi : SegImg) (env : Sym.Env) :
    (Sym.un .trunc .W32 (.bin .add .W64 (.label poolL) (.lit 60))).eval env = poolA 60 := by
  rw [pool_imm hi env 60 (by omega)]
  rfl

theorem SegImg.poolLt (hi : SegImg) (o : Nat) (ho : o ≤ 64) :
    (Labels.label poolL + Int64.ofNat o).toBitVec.toNat < 2 ^ 32 := by
  have := hi.pool
  simp only [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem SegImg.pool52 (hi : SegImg) : (poolA 52).toNat < 2 ^ 32 := hi.poolLt 52 (by omega)

theorem SegImg.pool60 (hi : SegImg) : (poolA 60).toNat < 2 ^ 32 := hi.poolLt 60 (by omega)

/-- `$start` as a 32-bit immediate. -/
theorem start_imm (hi : SegImg) (env : Sym.Env) (w : Width) (hw : w = .W32) :
    (Sym.un .trunc w (.label startL)).eval env = (lab startL).toBitVec := by
  subst hw
  have := hi.start
  unfold lab at this ⊢
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
  omega

omit [Host] in
/-- `leal -1(%r), %e` of a value from 1 to `2^32`. -/
theorem lea_dec32 {T : Nat} (h1 : 0 < T) (h2 : T ≤ 2 ^ 32) :
    UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 T) (BitVec.ofNat 64 18446744073709551615)) =
      BitVec.ofNat 64 (T - 1) := by
  rw [trunc32]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega_only [h1, h2]

omit [Host] in
theorem cmp_and32_zero (x : BitVec 64) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 x x) (BitVec.ofNat 64 0) = decide (x.toNat % 2 ^ 32 = 0) := by
  rw [cmp32_eq, X86.Auto.and_self32]
  simp only [BitVec.toNat_ofNat]
  congr 1
  apply propext
  omega

/-! ## `DIV` -/

/-- **`DIV` as one step**: `X86.Sym.div_ok`'s outcome, by Kraken's step. -/
theorem div_step1 {env : Sym.Env} {k : Nat} {p : Program} {w : Width} (hw : (w == .W8) = false) {r : Reg64}
    (hdp : (divD w r :: p).IsInfixAt Host.prog k) {S S' : SState} {m : MachineData} (hwf : env.WF)
    (hm : Match env S m) (h : divState w r S = some S') (hdx : (m.regs.get (.low .rdx w)).toNat = 0)
    (hb : (m.regs.get (.low r w)).toNat ≠ 0) :
    step1 Host.exe ⟨m, Host.addrOf k⟩ (fun st => Match env S' st.data ∧ st.pc = Host.addrOf (k + 1)) := by
  simp only [divState, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, b, hb', S₁, hS₁, S₂, hS₂, rfl⟩ := h
  have hA := hm.getR ha
  have hB := hm.getR hb'
  rw [hB] at hb
  refine X86.Conc.step1_op hdp ?_
  show (@Operation.interp _ ⟨.W64⟩ w (.div (.reg (.low r w))) ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ m
    (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).All _
  unfold Operation.interp
  refine hm.readRM hwf (o := .reg (.low r w)) hb' _ ?_
  have hlt : (m.regs.get (.low .rax w)).toNat / (low w (b.eval env)).toNat < 2 ^ w.bits :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (m.regs.get (.low .rax w)).isLt
  simp only [hw, Bool.false_eq_true, ↓reduceIte, hdx, Nat.zero_mul, Nat.zero_add]
  have hc : ((low w (b.eval env)).toNat == 0 ||
      decide ((m.regs.get (.low .rax w)).toNat / (low w (b.eval env)).toNat ≥ 2 ^ w.bits)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_false_iff_not, Nat.not_le]
    exact ⟨hb, hlt⟩
  rw [hc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  intro st
  have h₁ : (mkBin .udiv w a b).eval env = ext w (BitVec.ofNat w.bits
      ((m.regs.get (.low .rax w)).toNat / (low w (b.eval env)).toNat)) := by
    rw [eval_mkBin, hA]
    simp only [BinOp.apply]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [← hA]; exact hlt)]
  have h₂ : (mkBin .umod w a b).eval env = ext w (BitVec.ofNat w.bits
      ((m.regs.get (.low .rax w)).toNat % (low w (b.eval env)).toNat)) := by
    rw [eval_mkBin, hA]
    simp only [BinOp.apply]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (low w (a.eval env)).isLt)]
  have hf : FlagsOk env ⟨none, none, none, none⟩ st :=
    ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  exact ⟨((hm.setR hS₁ h₁).setR hS₂ h₂).setFlags _ hf, rfl⟩

/-- **`DIV` from any state**, over the start `init []` (every register its atom). -/
theorem step_divI {k : Nat} {p : Program} {w : Width} (hw : (w == .W8) = false) {r : Reg64}
    (hdp : (divD w r :: p).IsInfixAt Host.prog k) {m : MachineData} (hdx : (m.regs.get (.low .rdx w)).toNat = 0)
    (hb : (m.regs.get (.low r w)).toNat ≠ 0) {S' : SState} (hS : divState w r (init []) = some S') :
    step1 Host.exe ⟨m, Host.addrOf k⟩
      (fun st => Match (Env.ofMachine m []) S' st.data ∧ st.pc = Host.addrOf (k + 1)) := by
  refine div_step1 hw hdp ⟨fun _ _ _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h, fun _ _ _ _ _ _ _ h ↦ by simp at h⟩
    (match_init (fun _ _ ↦ rfl) (fun _ _ h ↦ by cases h) rfl (fun _ _ h ↦ by simp at h) (fun _ _ h ↦ by cases h)
      (fun _ _ h ↦ by cases h) (fun _ _ _ h ↦ by cases h) rfl (fun _ ↦ rfl) rfl) hS hdx hb

/-! ## `callq *%r` -/

/-- The state a `callq *%r` at directive `k` leaves: the return address pushed. -/
def pushedR (k : Nat) (d : MachineData) : MachineData :=
  { d with regs := d.regs.set64 .rsp (rspOf d - 8#64),
           dmem := Mem.storeInt d.dmem (rspOf d - 8#64) 8 (Host.addrOf (k + 1)).toBitVec.toInt }

/-- **`callq *%r`**: the return address pushed, `r` entered. -/
theorem step_callR {k : Nat} {p : Program} {r : Reg64}
    (hdp : ((.instr (.regular .W64 .W64 (.call (.reg (.low r .W64)))) : Directive) :: p).IsInfixAt Host.prog k)
    {d : MachineData} (hmap : Mapped d.dmem (rspOf d - 8#64) 8) :
    step1 Host.exe ⟨d, Host.addrOf k⟩ fun st ↦ st = ⟨pushedR k d, Int64.ofBitVec (d.regs.get64 r)⟩ := by
  refine X86.Conc.step1_op hdp ?_
  have hl : (Mem.loadInt d.dmem (rspOf d - 8#64) 8).isSome := loadInt_isSome_of_get? _ _ _ fun i hi ↦ hmap i hi
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hl
  simp only [X86.Conc.OpAll, Operation.interp, RelRegOrMem.interp, MachineData.store]
  rw [Effects.All_require_write_access]
  have hy' : Mem.loadInt d.dmem (d.regs.get64 Reg64.rsp - Width.W64.bytesv) Width.W64.bytes = some y := hy
  rw [hy']
  show _ = _
  rw [get_low64]
  rfl

theorem pushedR_rsp (k : Nat) (d : MachineData) : rspOf (pushedR k d) = rspOf d - 8#64 := by
  show (d.regs.set64 .rsp (rspOf d - 8#64)).get64 .rsp = _
  exact get64_set64_self _ _ _

theorem pushedR_reg (k : Nat) (d : MachineData) {r : Reg64} (hr : r ≠ .rsp) :
    (pushedR k d).regs.get64 r = d.regs.get64 r := by
  show (d.regs.set64 .rsp (rspOf d - 8#64)).get64 r = _
  exact get64_set64_ne _ _ (Ne.symm hr)

theorem pushedR_ret (k : Nat) (d : MachineData) : retOf (pushedR k d) = Host.addrOf (k + 1) := by
  refine (retOf_of_loadInt ?_).trans (Int64.ofBitVec_toBitVec _)
  rw [pushedR_rsp]
  exact loadInt_store64 _ _ _

/-- The push changes only the 8 bytes below RSP. -/
theorem pushedR_out (k : Nat) (d : MachineData) :
    SameOutside d.dmem (pushedR k d).dmem (InRange (rspOf d - 8#64) 8) := fun q hq ↦ by
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
  exact Classical.byContradiction fun hne ↦ hq (storeInt_ne (by decide) hne)

end

end X86.Conc.Rel
