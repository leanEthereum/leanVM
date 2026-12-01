module

public import X86.Sym.Facts
public import X86.Spec.Word
public import X86.Code.F.Try_map_d5110cf3
public meta import X86.Code.F.Try_map_d5110cf3
public meta import X86.Sym

/-!
# Pilot: `[u128; 2]::map(gf2_64::reduce)`, a loop the walk unrolls

`core::array::try_map` over two `u128`s with `gf2_64::reduce` (`crates/stable_prover/primitives/src/field/gf2_64.rs`),
from `stable_pcs`: each product reduced modulo `x^64 + x^4 + x^3 + x + 1`. The input at RSI, the output at RDI; the
elements staged in the red zone below RSP. The walk unrolls the two turns, the loop's flag a byte register; the leaf
where the first turn exits is refuted from its condition (`flag_set`).
-/

namespace X86.Pilot.ReduceMap

open X86.Sym X86.Code.F.Try_map_d5110cf3

@[expose] public section

/-- The output (region 0), the input (region 1), the red zone and the return address (region 2). -/
def S0 : SState := init [16, 32, 24] [(.rdi, .ptr 0 0), (.rsi, .ptr 1 0), (.rsp, .ptr 2 16)]

sym_walk rW := run code jumps [] 0 S0

/-- `hi ^ spill`, as the binary computes it. -/
def vS (hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 hi (.lit 60)) hi)
    (.bin .xor .W64 (.bin .shr .W64 hi (.lit 61)) (.bin .shr .W64 hi (.lit 63)))

/-- The reduction of `hi:lo`, as the binary computes it. -/
def redS (lo hi : Sym) : Sym :=
  .bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shl .W64 (vS hi) (.lit 4)) (.bin .mul .W64 (vS hi) (.lit 8)))
    (vS hi)) (.bin .xor .W64 (.bin .add .W64 (vS hi) (vS hi)) lo)

/-- The flag test of the first turn's exit. -/
def flagC : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.bin .merge .W8 (.reg .r8) (.lit 1))) (.lit 1)) (.lit 0)).not

theorem rW_ok : (rW.S0.reg .rsp == some (.ptr 2 24) && csOk rW.S0 &&
    loadSym rW.S0.mem 0 0 8 == redS (.load 1 0 8) (.load 1 8 8) &&
    loadSym rW.S0.mem 0 8 8 == redS (.load 1 16 8) (.load 1 24 8) &&
    writesWithin rW.S0 [(0, 0, 16), (2, 0, 16)] && rW.S0.regions == [16, 32, 24]) = true := by decide +kernel

/-- `gf2_64::reduce`: `hi:lo` modulo `x^64 + x^4 + x^3 + x + 1`. -/
def red64 (lo hi : BitVec 64) : BitVec 64 :=
  let v := hi ^^^ ((hi >>> 63) ^^^ (hi >>> 61) ^^^ (hi >>> 60))
  lo ^^^ v ^^^ (v <<< 1) ^^^ (v <<< 3) ^^^ (v <<< 4)

theorem add_self_shl (v : BitVec 64) : v + v = v <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem mul8_shl (v : BitVec 64) : v * 8#64 = v <<< 3 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

theorem redS_eval [Labels] (E : Env) (lo hi : Sym) : (redS lo hi).eval E = red64 (lo.eval E) (hi.eval E) := by
  have hu : ∀ (x : BitVec 64) (n : Nat), x.ushiftRight n = x >>> n := fun _ _ => rfl
  simp only [redS, vS, Sym.eval, BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 60) = 60 from rfl,
    show shiftCount .W64 (BitVec.ofNat 64 61) = 61 from rfl, show shiftCount .W64 (BitVec.ofNat 64 63) = 63 from rfl,
    show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, hu]
  rw [add_self_shl, show BitVec.ofNat 64 8 = 8#64 from rfl, mul8_shl]
  simp only [red64]
  rw [show ∀ h : BitVec 64, h >>> 63 ^^^ h >>> 61 ^^^ h >>> 60 = h >>> 60 ^^^ (h >>> 61 ^^^ h >>> 63) from
    fun _ => by ac_rfl]
  ac_rfl

theorem flag_set [Labels] (E : Env) : flagC.eval E = true := by
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 (BinOp.apply .merge .W8 (E.regs .r8)
    (BitVec.ofNat 64 1))) (BitVec.ofNat 64 1)) == low .W8 (BitVec.ofNat 64 0))) = true
  rw [Bool.not_eq_true', beq_eq_false_iff_ne]
  intro h
  have := congrArg (fun v => v.getLsbD 0) h
  simp [BinOp.apply, UnOp.apply, low, ext, BitVec.replaceLow, Width.bits] at this
  rw [BitVec.getElem_append] at this
  simp at this

def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
def inOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
/-- The red zone the elements pass through, 16 bytes below RSP. -/
def zOf (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 16

/-- The precondition: the output, the input and the red zone with the return address data memory, apart, not
wrapping. -/
structure Pre (m : MachineData) : Prop where
  oMap : Mapped m.dmem (outOf m) 16
  oNw : NoWrap (outOf m) 16
  iMap : Mapped m.dmem (inOf m) 32
  iNw : NoWrap (inOf m) 32
  sp : 16 ≤ (rspOf m).toNat
  zMap : Mapped m.dmem (zOf m) 24
  zNw : NoWrap (zOf m) 24
  oi : Apart (outOf m) 16 (inOf m) 32
  oz : Apart (outOf m) 16 (zOf m) 24
  iz : Apart (inOf m) 32 (zOf m) 24

/-- The postcondition: each output word the reduction of its input; every other byte as it was but the output and
the red zone; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ j < 2, word m'.dmem (outOf m + BitVec.ofNat 64 (8 * j)) =
      red64 (word m.dmem (inOf m + BitVec.ofNat 64 (16 * j))) (word m.dmem (inOf m + BitVec.ofNat 64 (16 * j + 8)))) ∧
    SameOutside m.dmem m'.dmem (fun p => InRange (outOf m) 16 p ∨ InRange (zOf m) 16 p) ∧ Saved m m'

section
variable [XHostV]

theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have z0 := hpre.zNw
  have o0 := hpre.oNw
  have hsp := hpre.sp
  unfold NoWrap at z0 o0
  have hZ : zOf m + BitVec.ofNat 64 16 = rspOf m := BitVec.sub_add_cancel _ _
  let E := Env.ofMachine m [(outOf m, 16), (inOf m, 32), (zOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.iMap, hpre.iNw⟩, ⟨hpre.zMap, hpre.zNw⟩, trivial⟩
    (by simp [E, hpre.oi, hpre.oz, hpre.iz])
  have hm : Match E S0 m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, hZ.symm.trans (eval_ptr rfl 16).symm, trivial⟩
      trivial trivial trivial
  have hok := rW_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hsp0, hcs⟩, hw0⟩, hw1⟩, hww⟩, hreg⟩ := hok
  refine walk_then hp rW hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_,
    fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 2 16 8).eval E) := hpc'
    have hl : (Sym.load 2 16 8).eval E = word m.dmem (rspOf m) := by
      rw [← hZ]
      exact load_eq (r := 2) rfl hpre.zMap (by decide)
    have hf : SameOutside m.dmem st'.data.dmem (fun q => InRange (outOf m) 16 q ∨ InRange (zOf m) 16 q) :=
      (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          dsimp only at h1 h2
          exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hbq
          obtain ⟨rfl, rfl⟩ := hbq
          dsimp only at h1 h2
          exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    have hL : ∀ o, o + 8 ≤ 32 → (Sym.load 1 o 8).eval E = word m.dmem (inOf m + BitVec.ofNat 64 o) :=
      fun o ho => load_eq (r := 1) rfl hpre.iMap ho
    refine ⟨by rw [hpc0, hl]; rfl, (hm'.regs .rsp _ hsp0).trans ((eval_ptr rfl 24).trans
      (by rw [← hZ, ← add_ofNat_add])), fun j hj => ?_, hf, hm'.calleeSaved hcs, hm'.kept hwf, hm'.df⟩
    rw [hm'.word hwf (r := 0) (by rw [hreg]; rfl) rfl (by omega)]
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · rw [hw0, redS_eval, hL 0 (by decide), hL 8 (by decide)]
    · rw [hw1, redS_eval, hL 16 (by decide), hL 24 (by decide)]
  · have h : flagC.eval E = false := hc.1
    rw [flag_set] at h
    exact absurd h (by decide)

end

end

end X86.Pilot.ReduceMap
