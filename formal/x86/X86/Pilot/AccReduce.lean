module

public import X86.Pilot.VecLanes
public import X86.Code.F.Reduce_52eedc55
public meta import X86.Code.F.Reduce_52eedc55
public meta import X86.Sym
public meta import X86.Sym.Facts

/-!
# Pilot: `lanes::x86::Acc8::reduce`, eight unreduced sums reduced

`Acc8::reduce(self) -> F128x8` (`crates/stable_prover/primitives/src/field/lanes/x86.rs`, `reduce_pair` and
`reduce_qwords`): register `r` of the accumulator holds the 128-bit coefficient polynomials `d0`, `d1` of elements
`2r` and `2r + 1`, one per 128-bit lane; each is reduced to `c0`, `c1` by `gf2_64::reduce` (`ReduceMap.red64`, by
`VecLanes.red_vec`). The accumulator at RSI, the result at RDI, both 32-byte aligned (`VMOVDQA`). One walk; each
stored lane is decided equal to a template whose lanes are evaluated once.
-/

namespace X86.Pilot.AccReduce

open X86.Sym X86.Code.F.Reduce_52eedc55
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes

@[expose] public section

def tL : Label := ".LCPI.Reduce_52eedc55.1"

/-- The accumulator (region 0), the result (1), the return address (2), `G_SPILL` (3, its words known). -/
def S0 : SState := (((init [256, 128, 8, 16] [(.rsi, .ptr 0 0), (.rdi, .ptr 1 0), (.rsp, .ptr 2 0)] [(tL, 3)]).withAlign
  0 5).withAlign 1 5).withKnownList [⟨3, 0, 8, .lit G0⟩, ⟨3, 8, 8, .lit G1⟩]

sym_walk wA := run code jumps [] 0 S0

/-- Four words from offset `o` of region `r`. -/
def ldq (r o : Nat) : VSym := .lanes4 (.load r o 8) (.load r (o + 8) 8) (.load r (o + 16) 8) (.load r (o + 24) 8)
def tbl : VSym := .un .broadcast128 .W256 (.lanes4 (.lit G0) (.lit G1) (.lit 0) (.lit 0))
def loR (r : Nat) : VSym := .bin (.unpack 64 false) .W256 (ldq 0 (64 * r)) (ldq 0 (64 * r + 32))
def hiR (r : Nat) : VSym := .bin (.unpack 64 true) .W256 (ldq 0 (64 * r)) (ldq 0 (64 * r + 32))
def zR (r : Nat) : VSym := .bin .xor .W256 (.bin .addq .W256 (hiR r) (hiR r)) (hiR r)
def redR (r : Nat) : VSym :=
  .bin .xor .W256 (.bin .xor .W256 (.bin .xor .W256 (loR r) (.bin .shuffleBytes .W256 tbl (.un (.shrq 60) .W256 (hiR r))))
    (.un (.shlq 3) .W256 (zR r))) (zR r)

theorem wA_st : (List.range 16).all (fun j => loadSym wA.S0.mem 1 (8 * j) 8 ==
    .vlane (.un .low .W256 (redR (j / 4))) (j % 4)) = true := by decide +kernel

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 2 8) && csOk wA.S0 && writesWithin wA.S0 [(1, 0, 128)] &&
    wA.S0.regions == [256, 128, 8, 16]) = true := by decide +kernel

/-- Where lane `k` of a register's reduced value reads its low word, from the register's accumulator offset. -/
def srcOff (k : Nat) : Nat := [0, 32, 16, 48].getD k 0

section
variable [Labels] (env : Env)

theorem unlo_lane (a0 a1 a2 a3 b0 b1 b2 b3 : Sym) {k : Nat} (hk : k < 4) :
    ((VSym.bin (.unpack 64 false) .W256 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3)).eval env).extractLsb' (64 * k) 64 =
      ([a0, b0, a2, b2].getD k (.lit 0)).eval env := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals simp only [VSym.eval, VBin.apply, List.getD_cons_zero, List.getD_cons_succ]
  all_goals lane_simp

theorem unhi_lane (a0 a1 a2 a3 b0 b1 b2 b3 : Sym) {k : Nat} (hk : k < 4) :
    ((VSym.bin (.unpack 64 true) .W256 (.lanes4 a0 a1 a2 a3) (.lanes4 b0 b1 b2 b3)).eval env).extractLsb' (64 * k) 64 =
      ([a1, b1, a3, b3].getD k (.lit 0)).eval env := by
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals simp only [VSym.eval, VBin.apply, List.getD_cons_zero, List.getD_cons_succ]
  all_goals lane_simp

theorem tbl_eval : tbl.eval env = (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0 ++
    (BitVec.ofNat 64 G1 ++ BitVec.ofNat 64 G0)).zeroExtend 512 := bc_ok

theorem gsh_lane (X : VSym) {k : Nat} (hk : k < 4) :
    ((VSym.bin .shuffleBytes .W256 tbl (.un (.shrq 60) .W256 X)).eval env).extractLsb' (64 * k) 64 =
      BitVec.ofNat 64 (gB ((X.eval env).extractLsb' (64 * k) 64 >>> 60).toNat) := by
  simp only [VSym.eval, VBin.apply, VUn.apply, lane_vext, vlow_vext]
  rw [tbl_eval, shuf_lane _ _ gT_bytes hk, lane_vlow _ _ _ (w256 hk)]

/-- A reduced lane: `gf2_64::reduce` of the unpacked low and high words. -/
theorem red_lane (r : Nat) {k : Nat} (hk : k < 4) :
    ((VSym.un .low .W256 (redR r)).eval env).extractLsb' (64 * k) 64 =
      red64 (((loR r).eval env).extractLsb' (64 * k) 64) (((hiR r).eval env).extractLsb' (64 * k) 64) := by
  rw [low_lane _ _ hk, redR, xor_lane _ _ _ hk, xor_lane _ _ _ hk, xor_lane _ _ _ hk, shl_lane _ _ hk, gsh_lane _ _ hk,
    zR, xor_lane _ _ _ hk, add_lane _ _ hk, red_vec]
  ac_rfl

theorem word_red (r : Nat) {k : Nat} (hk : k < 4) :
    ((VSym.un .low .W256 (redR r)).eval env).extractLsb' (64 * k) 64 =
      red64 (env.load 0 (64 * r + srcOff k) 8) (env.load 0 (64 * r + srcOff k + 8) 8) := by
  rw [red_lane _ _ hk, loR, hiR, ldq, ldq, unlo_lane _ _ _ _ _ _ _ _ _ hk, unhi_lane _ _ _ _ _ _ _ _ _ hk]
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  all_goals simp only [List.getD_cons_zero, List.getD_cons_succ, srcOff, Sym.eval]
  all_goals rfl

end

/-- The accumulator, the result, `G_SPILL`. -/
def accOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsi
def outOf (m : MachineData) : BitVec 64 := m.regs.get64 .rdi

/-- Word `h` of element `e`'s coefficient `c` in the accumulator: register `e / 2`, its `d_c`, 128-bit lane `e % 2`. -/
def accW (m : MachineData) (e c h : Nat) : BitVec 64 :=
  word m.dmem (accOf m + BitVec.ofNat 64 (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * h))

section
variable [XHostV]

def T : BitVec 64 := (Labels.label tL).toBitVec

/-- The precondition: the accumulator's 256 bytes and the result's 128, both 32-byte aligned (`VMOVDQA`), the return
address and `G_SPILL` data memory, apart, not wrapping; `G_SPILL`'s words. -/
structure Pre (m : MachineData) : Prop where
  aMap : Mapped m.dmem (accOf m) 256
  aNw : NoWrap (accOf m) 256
  oMap : Mapped m.dmem (outOf m) 128
  oNw : NoWrap (outOf m) 128
  kMap : Mapped m.dmem (rspOf m) 8
  kNw : NoWrap (rspOf m) 8
  tMap : Mapped m.dmem T 16
  tNw : NoWrap T 16
  t0 : word m.dmem T = BitVec.ofNat 64 G0
  t1 : word m.dmem (T + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1
  aAl : (accOf m).toNat % 32 = 0
  oAl : (outOf m).toNat % 32 = 0
  ao : Apart (accOf m) 256 (outOf m) 128
  ak : Apart (accOf m) 256 (rspOf m) 8
  aT : Apart (accOf m) 256 T 16
  oK : Apart (outOf m) 128 (rspOf m) 8
  oT : Apart (outOf m) 128 T 16
  kT : Apart (rspOf m) 8 T 16

/-- The postcondition: element `e`'s coefficient `c` is `reduce` of its two accumulated words; only the result
written; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ e < 8, ∀ c < 2, word m'.dmem (outOf m + BitVec.ofNat 64 (16 * e + 8 * c)) = red64 (accW m e c 0) (accW m e c 1)) ∧
    SameOutside m.dmem m'.dmem (InRange (outOf m) 128) ∧ Saved m m'

theorem spec {k : Nat} (hp : Placed code k) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  let E := Env.ofMachine m [(accOf m, 256), (outOf m, 128), (rspOf m, 8), (T, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hpre.aMap, hpre.aNw⟩, ⟨hpre.oMap, hpre.oNw⟩, ⟨hpre.kMap, hpre.kNw⟩,
    ⟨hpre.tMap, hpre.tNw⟩, trivial⟩ (by simp [E, hpre.ao, hpre.ak, hpre.aT, hpre.oK, hpre.oT, hpre.kT])
  have hm : Match E S0 m := by
    have h0 : Match E (init [256, 128, 8, 16] [(.rsi, .ptr 0 0), (.rdi, .ptr 1 0), (.rsp, .ptr 2 0)] [(tL, 3)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm,
        ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
        ⟨rfl, trivial⟩ trivial trivial
    refine ((h0.withAlign ?_).withAlign ?_).withKnownWords ?_
    · rw [Env.base_eq (b := accOf m) (n := 256) rfl]; exact hpre.aAl
    · rw [Env.base_eq (b := outOf m) (n := 128) rfl]; exact hpre.oAl
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨rfl, T, 16, rfl, hpre.tMap.shift (by decide), by rw [BitVec.add_zero]; exact hpre.t0⟩
      · exact ⟨rfl, T, 16, rfl, hpre.tMap.shift (by decide), hpre.t1⟩
  have hok := wA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨hsp, hcs⟩, hww⟩, hr⟩ := hok
  have hst := List.all_eq_true.mp wA_st
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  obtain ⟨hpcR, hspR⟩ := hm'.ret_frame (r := 2) (sz := 8) rfl hpre.kMap (by decide) rfl hsp hpc'
  have hf : SameOutside m.dmem st'.data.dmem (InRange (outOf m) 128) := by
    have h := hm'.sameOutside_range hwf hww (r := 1) (sz := 128) (lo := 0) (hi := 128) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  refine ⟨hpcR, hspR, fun e he c hc => ?_, hf, hm'.calleeSaved hcs, hm'.kept hwf, hm'.df⟩
  have hj := beq_iff_eq.mp (hst (2 * e + c) (List.mem_range.mpr (by omega)))
  rw [hm'.word hwf (r := 1) (sz := 128) (o := 16 * e + 8 * c) (by rw [hr]; rfl) rfl (by omega),
    show 8 * (2 * e + c) = 16 * e + 8 * c by omega] at *
  rw [hj, show (Sym.vlane (.un .low .W256 (redR ((2 * e + c) / 4))) ((2 * e + c) % 4)).eval E =
    ((VSym.un .low .W256 (redR ((2 * e + c) / 4))).eval E).extractLsb' (64 * ((2 * e + c) % 4)) 64 from rfl,
    word_red _ _ (Nat.mod_lt _ (by decide)), show E.load 0 _ 8 = _ from load_eq (r := 0) rfl hpre.aMap (by
      have : srcOff ((2 * e + c) % 4) + 8 ≤ 64 := by
        unfold srcOff
        rcases (by omega : (2 * e + c) % 4 = 0 ∨ (2 * e + c) % 4 = 1 ∨ (2 * e + c) % 4 = 2 ∨ (2 * e + c) % 4 = 3)
          with h | h | h | h <;> rw [h] <;> decide
      omega),
    show E.load 0 _ 8 = _ from load_eq (r := 0) rfl hpre.aMap (by
      have : srcOff ((2 * e + c) % 4) + 16 ≤ 64 := by
        unfold srcOff
        rcases (by omega : (2 * e + c) % 4 = 0 ∨ (2 * e + c) % 4 = 1 ∨ (2 * e + c) % 4 = 2 ∨ (2 * e + c) % 4 = 3)
          with h | h | h | h <;> rw [h] <;> decide
      omega)]
  unfold accW
  have hs : srcOff ((2 * e + c) % 4) = 32 * c + 16 * (e % 2) := by
    unfold srcOff
    have hk : (2 * e + c) % 4 = 2 * (e % 2) + c := by omega
    rw [hk]
    rcases (by omega : e % 2 = 0 ∨ e % 2 = 1) with h | h <;> rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;>
      rw [h] <;> rfl
  rw [hs, show (2 * e + c) / 4 = e / 2 by omega,
    show 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * 0 = 64 * (e / 2) + (32 * c + 16 * (e % 2)) by omega,
    show 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * 1 = 64 * (e / 2) + (32 * c + 16 * (e % 2)) + 8 by omega]

end

end

end X86.Pilot.AccReduce
