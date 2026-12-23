module

public import ProverAsm.Witness.X64.Lanes.Tpl
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessWitnessClosure0

/-!
# The gather's inner loop

`from_committed`'s trampoline gathers lane `l` of the block's 512 inputs from the committed
column's slot `l` (`.LBB206_14`, directives `103` to `116`): R8 the slot's words of the block plus
`24` (`R`), R10 the word index `4j`, R9 the inputs' lane `l` at instance `4j` (`D + 800 j`, `D` the
lane's first word), each iteration moving four words, `200` bytes apart in the inputs (an input is
`25` words), adding `4` to R10 and `800` to R9, while R10 is not `512`.

- `GIOk m D R j`: the machine state at the loop's head at iteration `j`, the inputs' words and the
  source's mapped, not wrapping, apart;
- `gInner_spec`: the machine reaches the loop's exit (`116`) with word `i` (`4j ≤ i < 512`) of the
  source, the 8 bytes at `R - 24 + 8 i`, in the inputs' cell at `D + 200 i`, memory outside those
  cells as it was, the registers but R9, R10 and R11 the start's.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-- The inner loop's head, `.LBB206_14`, and its exit. -/
def giAt : Nat := 103
def giOut : Nat := 116

/-- The source's address at the iteration: R8 plus eight times R10. -/
def giSrc : Sym := .bin .add .W64 (.var 80) (.bin .mul .W64 (.var 81) (.lit 8))

/-- The iteration's template: region 0 the inputs' four cells (`608` bytes from R9), region 1 the
source's four words (read only, `24` bytes below the address the code forms). -/
def giT : Tpl where
  sizes := [608, 32]
  ro := [1]
  regs := [(.r9, .ptr 0 0), (.r8, .var 80), (.r10, .var 81)]
  aliases := [(giSrc, 1, 24)]

end

set_option Elab.async false

public section

sym_walk wGI := run code (jumpTable code) [giAt, giOut] giAt giT.S

end

theorem wGI_leaves : ∃ c, run code (jumpTable code) [giAt, giOut] giAt giT.S =
    some [⟨[(c, true)], wGI.S0, .at giAt⟩, ⟨[(c, false)], wGI.S0, .at giOut⟩] ∧
    c = .not (.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.var 81)) (.lit 512)) := by
  exact ⟨_, wGI, rfl⟩

theorem wGI_bytes : ∀ q < 4, ∀ b < 8,
    findWrite 0 (200 * q + b) wGI.S0.mem = some (.load 1 (8 * q) 8, b) := by
  decide +kernel

theorem wGI_regs : wGI.S0.reg .r9 = some (.ptr 0 800) ∧
    wGI.S0.reg .r10 = some (.bin .add .W64 (.lit 4) (.var 81)) ∧
    ∀ r ∈ allRegs, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → wGI.S0.reg r = giT.S.reg r := by
  decide +kernel

theorem wGI_within :
    writesWithin wGI.S0 [(0, 0, 8), (0, 200, 208), (0, 400, 408), (0, 600, 608)] = true := by
  decide +kernel

theorem giT_some : ∀ r ∈ allRegs, (giT.S.reg r).isSome = true := by decide +kernel

/-- The inputs' bytes the loop may write: the cells of `512` instances, the last ending at
`200·511 + 8`. -/
@[expose] public def giSpan : Nat := 102208

section
variable [Kraken.Labels]

/-- The iteration's regions: the inputs' four cells at `D + 800 j`, the source's four words at
`R - 24 + 32 j`. -/
@[expose] public def giRegions (D R : BitVec 64) (j : Nat) : List (BitVec 64 × Nat) :=
  [(D + BitVec.ofNat 64 (800 * j), 608), (R - 24#64 + BitVec.ofNat 64 (32 * j), 32)]

/-- The iteration's ghosts: R8 and R10. -/
@[expose] public def giVars (R : BitVec 64) (j : Nat) (x : Nat) : BitVec 64 :=
  if x = 80 then R else if x = 81 then BitVec.ofNat 64 (4 * j) else 0

/-- The iteration's environment. -/
@[expose] public def giEnv (m : MachineData) (D R : BitVec 64) (j : Nat) : Env :=
  giT.env m (giRegions D R j) (giVars R j)

/-- **The inner loop's head** at iteration `j < 128`: R9, R8 and R10; the inputs' cells and the
source's 512 words mapped, not wrapping, apart. -/
public structure GIOk (m : MachineData) (D R : BitVec 64) (j : Nat) : Prop where
  r9 : m.regs.get64 .r9 = D + BitVec.ofNat 64 (800 * j)
  r8 : m.regs.get64 .r8 = R
  r10 : m.regs.get64 .r10 = BitVec.ofNat 64 (4 * j)
  j : j < 128
  dst : Mapped m.dmem D giSpan
  dstNoWrap : D.toNat + giSpan ≤ 2 ^ 64
  src : Mapped m.dmem (R - 24#64) 4096
  srcNoWrap : (R - 24#64).toNat + 4096 ≤ 2 ^ 64
  apart : Apart D giSpan (R - 24#64) 4096

end

public section

theorem toNat_off {x : BitVec 64} {i n : Nat} (hx : x.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    (x + BitVec.ofNat 64 i).toNat = x.toNat + i := by
  rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem add_add_ofNat (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem gi_wf {m : MachineData} {D R : BitVec 64} {j : Nat} (h : GIOk m D R j) :
    (giEnv m D R j).WFRo := by
  have hj := h.j
  have hd := h.dstNoWrap
  have hs := h.srcNoWrap
  have hap := h.apart
  unfold giSpan at hd
  unfold Apart giSpan at hap
  have e0 : (D + BitVec.ofNat 64 (800 * j)).toNat = D.toNat + 800 * j :=
    toNat_off (n := 102208) hd (by omega)
  have e1 : (R - 24#64 + BitVec.ofNat 64 (32 * j)).toNat = (R - 24#64).toNat + 32 * j :=
    toNat_off (n := 4096) hs (by omega)
  refine Tpl.wf_of (fun e he ↦ ?_) (fun r r' b b' n n' hro hne hb hb' ↦ ?_)
  · simp only [giRegions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨fun i hi ↦ ?_, show _ + 608 ≤ 2 ^ 64 by rw [e0]; omega⟩
      rw [add_add_ofNat]
      exact h.dst _ (by unfold giSpan; omega)
    · refine ⟨fun i hi ↦ ?_, show _ + 32 ≤ 2 ^ 64 by rw [e1]; omega⟩
      rw [add_add_ofNat]
      exact h.src _ (by omega)
  · have hr : r = 0 := by
      rcases r with _ | _ | r
      · rfl
      · exact absurd (by simp [giT]) hro
      · simp [giRegions] at hb
    subst hr
    rcases r' with _ | _ | r'
    · exact absurd rfl hne
    · simp only [giRegions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb hb'
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨rfl, rfl⟩ := hb'
      unfold Apart
      rw [e0, e1]
      omega
    · simp [giRegions] at hb'

theorem gi_match {m : MachineData} {D R : BitVec 64} {j : Nat} (h : GIOk m D R j) :
    Match (giEnv m D R j) giT.S m := by
  refine Tpl.match_of (by simp [RegionsOk, giRegions, giT]) (fun p hp ↦ ?_) (fun p hp ↦ by
    simp [giT] at hp) (fun p hp ↦ by simp [giT] at hp) (fun p hp ↦ ?_)
    (fun w hw ↦ by simp [giT] at hw) (fun p hp ↦ by simp [giT] at hp)
  · simp only [giT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show _ = (giEnv m D R j).base 0 + BitVec.ofInt 64 0
      rw [h.r9]; simp [giEnv, Tpl.env, Env.ofMachine, Env.base, giRegions]
    · exact h.r8
    · exact h.r10
  · simp only [giT, List.mem_singleton] at hp
    subst hp
    show R + BitVec.ofNat 64 (4 * j) * BitVec.ofNat 64 8 =
      (R - 24#64 + BitVec.ofNat 64 (32 * j)) + BitVec.ofInt 64 24
    have e : BitVec.ofNat 64 (4 * j) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (32 * j) := by
      rw [← BitVec.ofNat_mul]; congr 1; omega
    rw [e]
    simp only [BitVec.ofInt_ofNat]
    bv_omega

/-- **An iteration's bytes**: byte `b` of cell `q < 4` is the source's word `q`'s. -/
theorem gi_bytes {m d : MachineData} {D R : BitVec 64} {j : Nat} (h : GIOk m D R j)
    (hm : Match (giEnv m D R j) wGI.S0 d) {q b : Nat} (hq : q < 4) (hb : b < 8) :
    d.dmem.get? (D + BitVec.ofNat 64 (200 * (4 * j + q) + b)) =
      m.dmem.get? (R - 24#64 + BitVec.ofNat 64 (8 * (4 * j + q) + b)) := by
  have e0 : D + BitVec.ofNat 64 (200 * (4 * j + q) + b) =
      D + BitVec.ofNat 64 (800 * j) + BitVec.ofNat 64 (200 * q + b) := by
    rw [add_add_ofNat]; congr 2; omega
  have e1 : R - 24#64 + BitVec.ofNat 64 (8 * (4 * j + q) + b) =
      R - 24#64 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 (8 * q + b) := by
    rw [add_add_ofNat]; congr 2; omega
  rw [e0, hm.mem 0 _ 608 rfl _ (by omega)]
  unfold memByte
  rw [wGI_bytes q hq b hb]
  simp only
  rw [show (Sym.load 1 (8 * q) 8).eval (giEnv m D R j) = (giEnv m D R j).load 1 (8 * q) 8 from rfl,
    byteOf_load hb (by decide), e1]
  show some ((m.dmem.get? (R - 24#64 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 (8 * q + b))).getD 0) = _
  have hmap := h.src (32 * j + (8 * q + b)) (by have := h.j; omega)
  rw [← add_add_ofNat] at hmap
  revert hmap
  cases m.dmem.get? (R - 24#64 + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 (8 * q + b)) <;> simp

/-- The cells of the instances from `a` to `512`: 8 bytes at `D + 200 i`. -/
@[expose] public def giCells (D : BitVec 64) (a : Nat) (p : BitVec 64) : Prop :=
  ∃ i, a ≤ i ∧ i < 512 ∧ InRange (D + BitVec.ofNat 64 (200 * i)) 8 p

/-- **An iteration writes only its four cells.** -/
theorem gi_same {m d : MachineData} {D R : BitVec 64} {j : Nat} (h : GIOk m D R j)
    (hm : Match (giEnv m D R j) wGI.S0 d) :
    SameOutside m.dmem d.dmem (fun p ↦ ∃ q < 4, InRange (D + BitVec.ofNat 64 (200 * (4 * j + q))) 8 p) := by
  have hd := h.dstNoWrap
  have hj := h.j
  unfold giSpan at hd
  have e0 : (D + BitVec.ofNat 64 (800 * j)).toNat = D.toNat + 800 * j :=
    toNat_off (n := 102208) hd (by omega)
  refine (hm.sameOutside_within (gi_wf h) wGI_within).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ ?_
  have hb' : (D + BitVec.ofNat 64 (800 * j), 608) = (b, sz) := by
    have : p.1 = 0 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> rfl
    rw [this] at hb
    exact Option.some.inj hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ hb'
  rw [e0] at h1 h2
  have hq : ∃ q < 4, p.2.1 = 200 * q ∧ p.2.2 = 200 * q + 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨0, by omega, rfl, rfl⟩
    · exact ⟨1, by omega, rfl, rfl⟩
    · exact ⟨2, by omega, rfl, rfl⟩
    · exact ⟨3, by omega, rfl, rfl⟩
  obtain ⟨q, hq4, hlo, hhi⟩ := hq
  refine ⟨q, hq4, ?_⟩
  rw [inRange_iff (by rw [toNat_off (n := 102208) hd (by omega)]; omega),
    toNat_off (n := 102208) hd (by omega)]
  omega

/-- **An iteration keeps the registers but R9, R10 and R11.** -/
theorem gi_regs {m d : MachineData} {D R : BitVec 64} {j : Nat} (h : GIOk m D R j)
    (hm : Match (giEnv m D R j) wGI.S0 d) {r : Reg64} (h1 : r ≠ .r9) (h2 : r ≠ .r10)
    (h3 : r ≠ .r11) : d.regs.get64 r = m.regs.get64 r := by
  have hr := wGI_regs.2.2 r (mem_allRegs r) h1 h2 h3
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (giT_some r (mem_allRegs r))
  exact (gi_match h).reg_eq hm hv (hr.trans hv)

/-- **The next iteration's head.** -/
theorem gi_next {m d : MachineData} {D R : BitVec 64} {j : Nat} (h : GIOk m D R j)
    (hm : Match (giEnv m D R j) wGI.S0 d) (hj : j + 1 < 128) : GIOk d D R (j + 1) where
  r9 := by
    rw [hm.regs .r9 _ wGI_regs.1]
    show (giEnv m D R j).base 0 + BitVec.ofInt 64 800 = _
    show D + BitVec.ofNat 64 (800 * j) + BitVec.ofInt 64 800 = _
    rw [show BitVec.ofInt 64 800 = BitVec.ofNat 64 800 from rfl, add_add_ofNat]
    congr 2
  r8 := (gi_regs h hm (by decide) (by decide) (by decide)).trans h.r8
  r10 := by
    rw [hm.regs .r10 _ wGI_regs.2.1]
    show BitVec.ofNat 64 4 + BitVec.ofNat 64 (4 * j) = _
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  j := hj
  dst i hi := hm.kept_ro (gi_wf h) _ (h.dst i hi)
  dstNoWrap := h.dstNoWrap
  src i hi := hm.kept_ro (gi_wf h) _ (h.src i hi)
  srcNoWrap := h.srcNoWrap
  apart := h.apart

/-- The loop's condition at iteration `j`: back to the head unless `4j + 4 = 512`. -/
theorem gi_cond (m : MachineData) (D R : BitVec 64) {j : Nat} (hj : j < 128) :
    (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.var 81)) (.lit 512))).eval
      (giEnv m D R j) = decide (j + 1 < 128) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, giEnv, Tpl.env, Env.ofMachine,
    giVars, low_W64, ext_W64]
  simp only [show (81 = 80) = False by decide, ite_false, ite_true]
  rw [← BitVec.ofNat_add]
  by_cases h : j + 1 < 128
  · have : BitVec.ofNat 64 (4 + 4 * j) ≠ BitVec.ofNat 64 512 := by
      intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      omega
    simp [this, h]
  · have : BitVec.ofNat 64 (4 + 4 * j) = BitVec.ofNat 64 512 := by congr 1; omega
    simp [this, h]

end

section
variable [Host] {k : Nat}

/-- **The inner loop**: from its head at iteration `j`, the machine reaches its exit with word `i`
of the source in the inputs' cell `i`, for `4j ≤ i < 512`, memory outside those cells as it was,
the registers but R9, R10 and R11 and the direction flag the start's. -/
public theorem gInner_spec (hp : Placed code k) : ∀ (n : Nat) {m : MachineData} {D R : BitVec 64}
    {j : Nat}, j + n + 1 = 128 → GIOk m D R j →
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + giOut) ∧
      (∀ i, 4 * j ≤ i → i < 512 → ∀ b < 8,
        st.data.dmem.get? (D + BitVec.ofNat 64 (200 * i + b)) =
          m.dmem.get? (R - 24#64 + BitVec.ofNat 64 (8 * i + b))) ∧
      SameOutside m.dmem st.data.dmem (giCells D (4 * j)) ∧
      (∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → st.data.regs.get64 r = m.regs.get64 r) ∧
      Kept m.dmem st.data.dmem ∧ st.data.df = m.df) ⟨m, Host.addrOf (k + giAt)⟩ := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro m D R j hn h
    obtain ⟨cd, hw, hcd⟩ := wGI_leaves
    subst hcd
    have hwf := gi_wf h
    have hc := gi_cond m D R h.j
    refine walk_then hp hw hwf ⟨trivial, trivial, trivial⟩ rfl (gi_match h)
      ⟨fun st hl ↦ ?_, fun st hl ↦ ?_, trivial⟩
  -- n = 0: the back edge is not taken.
  · obtain ⟨-, hcs, -⟩ := hl
    exfalso
    have h1 := hcs.1
    simp only at h1
    rw [hc] at h1
    simp at h1
    omega
  · obtain ⟨hm, -, hpc⟩ := hl
    refine .done _ ⟨hpc, fun i hi1 hi2 b hb ↦ ?_, (gi_same h hm).mono fun p ⟨q, hq, hpq⟩ ↦
      ⟨4 * j + q, by omega, by omega, hpq⟩, fun r h1 h2 h3 ↦ gi_regs h hm h1 h2 h3,
      hm.kept_ro hwf, hm.df⟩
    have := gi_bytes h hm (q := i - 4 * j) (by omega) hb
    rwa [show 4 * j + (i - 4 * j) = i by omega] at this
  -- n + 1: the back edge, then the rest.
  · obtain ⟨hm, -, hpc⟩ := hl
    have h' := gi_next h hm (by omega)
    obtain ⟨d, pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    have hd := h.dstNoWrap
    have hsn := h.srcNoWrap
    have hap := h.apart
    unfold giSpan at hd
    unfold Apart giSpan at hap
    refine (ih (by omega) h').mono fun st ⟨hpc2, hb2, hs2, hr2, hk2, hd2⟩ ↦ ?_
    have hs1 := gi_same h hm
    refine ⟨hpc2, fun i hi1 hi2 b hb ↦ ?_, fun a ha ↦ ?_,
      fun r h1 h2 h3 ↦ (hr2 r h1 h2 h3).trans (gi_regs h hm h1 h2 h3),
      fun a ha ↦ hk2 _ (hm.kept_ro hwf _ ha), hd2.trans hm.df⟩
    · by_cases hi : i < 4 * (j + 1)
      · have hnot : ¬ giCells D (4 * (j + 1)) (D + BitVec.ofNat 64 (200 * i + b)) := by
          rintro ⟨i', hi1', hi2', hin⟩
          rw [inRange_iff (by rw [toNat_off (n := 102208) hd (by omega)]; omega),
            toNat_off (n := 102208) hd (by omega), toNat_off (n := 102208) hd (by omega)] at hin
          omega
        rw [hs2 _ hnot]
        have := gi_bytes h hm (q := i - 4 * j) (by omega) hb
        rwa [show 4 * j + (i - 4 * j) = i by omega] at this
      · have hnot : ¬ ∃ q < 4, InRange (D + BitVec.ofNat 64 (200 * (4 * j + q))) 8
            (R - 24#64 + BitVec.ofNat 64 (8 * i + b)) := by
          rintro ⟨q, hq, hin⟩
          rw [inRange_iff (by rw [toNat_off (n := 102208) hd (by omega)]; omega),
            toNat_off (n := 102208) hd (by omega), toNat_off (n := 4096) hsn (by omega)] at hin
          omega
        rw [hb2 i (by omega) hi2 b hb, hs1 _ hnot]
    · rw [← hs1 a fun ⟨q, hq, hin⟩ ↦ ha ⟨4 * j + q, by omega, by omega, hin⟩,
        ← hs2 a fun ⟨i', hi1', hi2', hin⟩ ↦ ha ⟨i', by omega, hi2', hin⟩]
  · obtain ⟨-, hcs, -⟩ := hl
    exfalso
    have h1 := hcs.1
    simp only at h1
    rw [hc] at h1
    simp at h1
    omega

end

end ProverAsm.Witness.X64.Tramp.Fc
