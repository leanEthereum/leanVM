module

public import ProverX64V3Clmul.Ntt.Fill.Env
public import Elf.X64.Sym.LinSound
public import Elf.X64.Sym.Cfg.Cut

/-!
# `Stage::fill`'s loop heads: the machine there is the symbolic state

`Head R i d`: the machine `d` at `.LStageFill_10`, row `i` of the loop with padding: RAX the row,
RBP the rows, RSP the frame, RSI the row's 480, R10 `8 octet`, RDX the padding, R11, RCX, R15, R9 the
octet's lanes 4 to 7, `log_step` in the frame at 56, each data lane's base where the loop keeps it
(`LaneHold`), memory as after `i` rows (`MemInv`), the direction flag the entry's.
`HeadU R i d`: at `.LStageFill_44`, the loop without padding, RCX the row, R8 the rows, the lanes'
bases in registers (`regU`).

In the environment of the row (`Run.env`):
- `match_headS`, `match_head0S`: `d` is `headS p`'s, `head0S`'s;
- `laneCond_eval`, `condTest_eval`: a padding test is `k < p`, so a path's tests that `condTest`
  accepts hold.
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib

@[expose] public section

namespace Run

variable (R : Run)

/-- The environment of row `i` at `d`. -/
abbrev env (i : Nat) (d : MachineData) : Env := Env.ofMachine d (R.regions i)

/-- **The head of the loop with padding**, row `i`. -/
structure Head (i : Nat) (d : MachineData) : Prop where
  rax : reg d .rax = BitVec.ofNat 64 i
  rbp : reg d .rbp = BitVec.ofNat 64 R.rows
  rsp : reg d .rsp = R.F
  rsi : reg d .rsi = R.rowAddr i + 480#64
  r10 : reg d .r10 = BitVec.ofNat 64 (8 * R.oct)
  rdx : reg d .rdx = BitVec.ofNat 64 R.pad
  r11 : reg d .r11 = BitVec.ofNat 64 (8 * R.oct + 4)
  rcx : reg d .rcx = BitVec.ofNat 64 (8 * R.oct + 5)
  r15 : reg d .r15 = BitVec.ofNat 64 (8 * R.oct + 6)
  r9 : reg d .r9 = BitVec.ofNat 64 (8 * R.oct + 7)
  logStep : KeccakF.WordAt d.dmem (R.F + 56#64) (BitVec.ofNat 64 R.st.logStep)
  lanes : ∀ k, R.p ≤ k → k < 8 → R.LaneHold d k (R.base k)
  mem : R.MemInv i d.dmem
  df : d.df = R.m0.df

/-- **The head of the loop without padding**, row `i`. -/
structure HeadU (i : Nat) (d : MachineData) : Prop where
  rcx : reg d .rcx = BitVec.ofNat 64 i
  r8 : reg d .r8 = BitVec.ofNat 64 R.rows
  rsp : reg d .rsp = R.F
  rsi : reg d .rsi = R.rowAddr i + 480#64
  logStep : KeccakF.WordAt d.dmem (R.F + 56#64) (BitVec.ofNat 64 R.st.logStep)
  lanes : ∀ k < 8, NativeRustcX64.reg d (regU k) = R.base k
  mem : R.MemInv i d.dmem
  df : d.df = R.m0.df

end Run

end

namespace Run

variable {R : Run}

public section

theorem shl_mul8 (i ls : Nat) (hls : ls < 64) :
    BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 ls)) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (8 * (i * 2 ^ ls)) := by
  simp only [BinOp.apply, low_W64, ext_W64, Lin.shiftCount_lit hls]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show Width.W64.bits = 64 from rfl, show (8 : Nat) % 2 ^ 64 = 8 from rfl, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mod_mul_mod]
  congr 1
  ring

theorem regionsOk_self : ∀ l : List (BitVec 64 × Nat), RegionsOk (l.map (·.2)) l
  | [] => trivial
  | _ :: l => ⟨rfl, regionsOk_self l⟩

theorem sizes_eq (i : Nat) :
    (R.regions i).map (·.2) = 192 :: 512 :: (List.range 8).map (laneSize R.p) := by
  rw [regions, List.map_map, show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl,
    show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.map_cons, List.map_nil, Function.comp_apply, region, laneSize, apply_ite Prod.snd]

theorem region_getElem? {i r : Nat} (hr : r < 10) : (R.regions i)[r]? = some (R.region i r) := by
  rw [regions, List.getElem?_map, List.getElem?_range hr]
  rfl

theorem base_lane {i k : Nat} (hk8 : k < 8) (hk : R.p ≤ k) (d : MachineData) :
    (R.env i d).base (2 + k) = R.laneAddr i k := by
  rw [Env.base_ofMachine_eq, region_getElem? (by omega), Nat.add_comm]
  simp only [region, show ¬k < R.p by omega, ↓reduceIte, Option.map_some, Option.getD_some]

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

variable [Kraken.Labels] {i : Nat} {d : MachineData}

/-- Lane `k`'s base, where the loop with padding keeps it. -/
theorem eval_laneBaseS (hd : R.Head i d) {k : Nat} (hk8 : k < 8) (hk : R.p ≤ k) :
    (laneBaseS k).eval (R.env i d) = R.base k := by
  have hl := hd.lanes k hk hk8
  have h0 : (R.env i d).base 0 = R.F := by
    rw [Env.base_ofMachine_eq, region_getElem? (by decide)]
    rfl
  match k, hk8 with
  | 0, _ => exact KeccakF.load_of_wordAt (by rw [h0]; exact hl)
  | 1, _ => exact KeccakF.load_of_wordAt (by rw [h0]; exact hl)
  | 2, _ => exact KeccakF.load_of_wordAt (by rw [h0]; exact hl)
  | 3, _ => exact KeccakF.load_of_wordAt (by rw [h0]; exact hl)
  | 4, _ => exact hl
  | 5, _ => exact hl
  | 6, _ => exact hl
  | 7, _ => exact hl

variable (h : R.Pre)
include h

/-- **The head of the loop with padding** is `headS p`'s. -/
theorem match_headS (hd : R.Head i d) : Match (R.env i d) (headS R.p) d := by
  have h0 : (R.env i d).base 0 = R.F := by
    rw [Env.base_ofMachine_eq, region_getElem? (by decide)]
    rfl
  have h1 : (R.env i d).base 1 = R.rowAddr i := by
    rw [Env.base_ofMachine_eq, region_getElem? (by decide)]
    rfl
  refine match_ofMachine (by have := regionsOk_self (R.regions i); rwa [sizes_eq] at this)
    ⟨?_, ?_, trivial⟩ trivial trivial (Cfg.allOf_of_forall fun a ha ↦ ?_)
  · show reg d .rsp = (R.env i d).base 0 + BitVec.ofInt 64 0
    rw [h0, hd.rsp, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show reg d .rsi = (R.env i d).base 1 + BitVec.ofInt 64 480
    rw [h1, hd.rsi]
    rfl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
    show (keyS k).eval (R.env i d) = (R.env i d).base (2 + k) + BitVec.ofInt 64 0
    have hls : (R.env i d).load 0 56 8 = BitVec.ofNat 64 R.st.logStep :=
      KeccakF.load_of_wordAt (by rw [h0]; exact hd.logStep)
    rw [base_lane hk.1 hk.2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    simp only [keyS, r13S, Sym.eval]
    rw [eval_laneBaseS hd hk.1 hk.2, hls, show (R.env i d).regs .rax = BitVec.ofNat 64 i from hd.rax,
      show BitVec.ofNat 64 8 = BitVec.ofNat 64 8 from rfl, shl_mul8 i _ (logStep_lt h)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl

/-- **The head of the loop without padding** is `head0S`'s. -/
theorem match_head0S (hp0 : R.p = 0) (hd : R.HeadU i d) : Match (R.env i d) head0S d := by
  have h0 : (R.env i d).base 0 = R.F := by
    rw [Env.base_ofMachine_eq, region_getElem? (by decide)]
    rfl
  have h1 : (R.env i d).base 1 = R.rowAddr i := by
    rw [Env.base_ofMachine_eq, region_getElem? (by decide)]
    rfl
  refine match_ofMachine (by have := regionsOk_self (R.regions i); rwa [sizes_eq, hp0] at this)
    ⟨?_, ?_, trivial⟩ trivial trivial (Cfg.allOf_of_forall fun a ha ↦ ?_)
  · show reg d .rsp = (R.env i d).base 0 + BitVec.ofInt 64 0
    rw [h0, hd.rsp, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show reg d .rsi = (R.env i d).base 1 + BitVec.ofInt 64 480
    rw [h1, hd.rsi]
    rfl
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    rw [List.mem_range] at hk
    show (keyU k).eval (R.env i d) = (R.env i d).base (2 + k) + BitVec.ofInt 64 0
    have hls : (R.env i d).load 0 56 8 = BitVec.ofNat 64 R.st.logStep :=
      KeccakF.load_of_wordAt (by rw [h0]; exact hd.logStep)
    rw [base_lane hk (by omega), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hb : (baseU k).eval (R.env i d) = R.base k := by
      have := hd.lanes k hk
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => exact this
    simp only [keyU, rdxS, Sym.eval]
    rw [hb, hls, show (R.env i d).regs .rcx = BitVec.ofNat 64 i from hd.rcx, shl_mul8 i _ (logStep_lt h)]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl

/-- **A padding test** is `k < p`. -/
theorem laneCond_eval (hd : R.Head i d) {j : Nat} (hj : j < 8) :
    (laneCond j).eval (R.env i d) = decide (j < R.p) := by
  have ho := oct_lt h
  have hpad : R.pad < 2 ^ 64 := by have := rowWords_lt h; unfold pad; omega
  rw [show decide (j < R.p) = decide (8 * R.oct + j < R.pad) from decide_eq_decide.mpr (lt_p_iff hj)]
  have hx : ∀ x : Sym, x.eval (R.env i d) = BitVec.ofNat 64 (8 * R.oct + j) →
      (SBool.cmp .ult .W64 x (.reg .rdx)).eval (R.env i d) = decide (8 * R.oct + j < R.pad) := by
    intro x hx
    simp only [SBool.eval, Sym.eval, hx]
    rw [show (R.env i d).regs .rdx = BitVec.ofNat 64 R.pad from hd.rdx, ult_ofNat (by omega) hpad]
  have hadd : ∀ c : Nat, BinOp.apply .add .W64 (BitVec.ofNat 64 (8 * R.oct)) (BitVec.ofNat 64 c) =
      BitVec.ofNat 64 (8 * R.oct + c) := fun c ↦ by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  match j, hj with
  | 0, _ => exact hx _ hd.r10
  | 1, _ => exact hx _ (by simp only [Sym.eval]; rw [show (R.env i d).regs .r10 = _ from hd.r10, hadd])
  | 2, _ => exact hx _ (by simp only [Sym.eval]; rw [show (R.env i d).regs .r10 = _ from hd.r10, hadd])
  | 3, _ => exact hx _ (by simp only [Sym.eval]; rw [show (R.env i d).regs .r10 = _ from hd.r10, hadd])
  | 4, _ => exact hx _ hd.r11
  | 5, _ => exact hx _ hd.rcx
  | 6, _ => exact hx _ hd.r15
  | 7, _ => exact hx _ hd.r9

omit h in
/-- **A path's tests that `condTest` accepts hold**, where each padding test is `k < p`. -/
theorem condTest_eval {env : Env} {p : Nat} (hl : ∀ j < 8, (laneCond j).eval env = decide (j < p)) :
    ∀ {c : SBool}, condTest p c = true → c.eval env = true
  | .lit true, _ => rfl
  | .and a c, hc => by
    simp only [condTest, Bool.and_eq_true] at hc
    simp only [SBool.eval, Bool.and_eq_true]
    refine ⟨?_, condTest_eval hl hc.2⟩
    obtain ⟨j, hj, hj'⟩ := List.any_eq_true.mp hc.1
    rw [List.mem_range] at hj
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hj'
    rcases hj' with (⟨rfl, hp⟩ | ⟨rfl, hp⟩) | ⟨rfl, hp⟩
    · rw [hl j hj, decide_eq_true hp]
    · simp only [SBool.eval, hl j hj, decide_eq_false hp, Bool.not_false]
    · simp only [SBool.eval, hl j hj, decide_eq_true hp, Bool.not_not]

end

end Run

end ProverX64V3Clmul.Ntt.Fill
