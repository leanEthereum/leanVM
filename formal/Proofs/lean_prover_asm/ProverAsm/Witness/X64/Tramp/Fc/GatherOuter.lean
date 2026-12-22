module

public import ProverAsm.Witness.X64.Tramp.Fc.GatherInner
public meta import ProverAsm.Witness.X64.Tramp.Fc.GatherInner

/-!
# The gather's lanes

`from_committed`'s trampoline gathers the block's 512 inputs lane by lane (`.LBB206_12`): lane `l`
from the committed column's slot `l`, the `n` words from `cm + 8·l·n`, block `t`'s 512 of them from
word `512 t`, into word `l` of each input (`gInner_spec`), then RDX (the inputs' lane) moves on by
`8`, R8 (the source) by `8n` (RAX), RSI (the column's words left) down by `n` (RCX) and RDI (the
lanes done) up by `1`, while `n ≤ RSI`.

- `GOOk m inp cm n t l`: the machine state at the inner loop's head (`giAt`) for lane `l`, the inputs'
  `102400` bytes and the column's `25 n` words mapped, not wrapping, apart;
- `gOuter_spec`: the machine reaches the gather's end (`120`) with word `l'` of input `i` the column's
  word `l' n + 512 t + i`, for the lanes `l' ≥ l`, memory outside the inputs as it was, the registers
  but RAX, RCX, RDX, RSI, RDI and R8 to R11 the start's.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-- The gather's end, `.LBB206_16`, and its panic on a 26th lane, `.LBB206_90`. -/
def gEnd : Nat := 120
def gPanic : Nat := 939

/-- The lane step's template, at the inner loop's exit: RDX (ghost 82), R8 (80), RAX (83), RSI
(84), RCX (85), RDI (86). -/
def geT : Tpl where
  sizes := []
  regs := [(.rdx, .var 82), (.r8, .var 80), (.rax, .var 83), (.rsi, .var 84), (.rcx, .var 85),
    (.rdi, .var 86)]

end

set_option Elab.async false

public section

sym_walk wGE := run code (jumpTable code) [giAt, gEnd, gPanic] giOut geT.S

end

/-- RCX at most RSI. -/
@[expose] public def geLe : SBool :=
  .or (.cmp .ult .W64 (.var 85) (.var 84)) (.cmp .eq .W64 (.var 85) (.var 84))

theorem wGE_leaves : run code (jumpTable code) [giAt, gEnd, gPanic] giOut geT.S =
    some [⟨[(.cmp .eq .W64 (.var 86) (.lit 25), true), (geLe, true)], wGE.S0, .at gPanic⟩,
      ⟨[(.cmp .eq .W64 (.var 86) (.lit 25), false), (geLe, true)], wGE.S1, .at giAt⟩,
      ⟨[(geLe, false)], wGE.S2, .at gEnd⟩] := wGE

theorem wGE_regs : wGE.S1.reg .rdx = some (.bin .add .W64 (.lit 8) (.var 82)) ∧
    wGE.S1.reg .r9 = some (.bin .add .W64 (.lit 8) (.var 82)) ∧
    wGE.S1.reg .r8 = some (.bin .add .W64 (.var 83) (.var 80)) ∧
    wGE.S1.reg .rsi = some (.bin .sub .W64 (.var 84) (.var 85)) ∧
    wGE.S1.reg .rdi = some (.bin .add .W64 (.var 86) (.lit 1)) ∧
    wGE.S1.reg .r10 = some (.lit 0) ∧ wGE.S1.reg .rax = some (.var 83) ∧
    wGE.S1.reg .rcx = some (.var 85) ∧
    (∀ r ∈ [Reg64.rbx, .rsp, .rbp, .r12, .r13, .r14, .r15], wGE.S1.reg r = some (.reg r)) ∧
    (∀ r ∈ [Reg64.rbx, .rsp, .rbp, .r12, .r13, .r14, .r15], wGE.S2.reg r = some (.reg r)) ∧
    wGE.S1.mem = [] ∧ wGE.S2.mem = [] := by
  decide +kernel

section
variable [Kraken.Labels]

/-- The lane step's ghosts. -/
@[expose] public def geVars (m : MachineData) (x : Nat) : BitVec 64 :=
  if x = 82 then m.regs.get64 .rdx else if x = 80 then m.regs.get64 .r8
  else if x = 83 then m.regs.get64 .rax else if x = 84 then m.regs.get64 .rsi
  else if x = 85 then m.regs.get64 .rcx else if x = 86 then m.regs.get64 .rdi else 0

/-- The lane step's environment. -/
@[expose] public def geEnv (m : MachineData) : Env := geT.env m [] (geVars m)

/-- The lane `l`'s source in R8: the column's word `l n + 512 t`, plus `24`. -/
@[expose] public def gSrc (cm : BitVec 64) (n t l : Nat) : BitVec 64 :=
  cm + BitVec.ofNat 64 (8 * (l * n + 512 * t) + 24)

/-- **The gather at lane `l`'s start** (the inner loop's head): R9 and RDX the inputs' lane `l`,
R8 its source, R10 `0`, RAX `8n`, RCX `n`, RSI the column's words past lane `l`, RDI `l + 1`; the
inputs' 102400 bytes and the column's `25 n` words mapped, not wrapping, apart; block `t` inside
the column (`512 (t + 1) ≤ n`). -/
public structure GOOk (m : MachineData) (inp cm : BitVec 64) (n t l : Nat) : Prop where
  r9 : m.regs.get64 .r9 = inp + BitVec.ofNat 64 (8 * l)
  rdx : m.regs.get64 .rdx = inp + BitVec.ofNat 64 (8 * l)
  r8 : m.regs.get64 .r8 = gSrc cm n t l
  r10 : m.regs.get64 .r10 = 0
  rax : m.regs.get64 .rax = BitVec.ofNat 64 (8 * n)
  rcx : m.regs.get64 .rcx = BitVec.ofNat 64 n
  rsi : m.regs.get64 .rsi = BitVec.ofNat 64 (25 * n - (l + 1) * n)
  rdi : m.regs.get64 .rdi = BitVec.ofNat 64 (l + 1)
  l : l < 25
  t : 512 * (t + 1) ≤ n
  inpMap : Mapped m.dmem inp 102400
  inpNoWrap : inp.toNat + 102400 ≤ 2 ^ 64
  colMap : Mapped m.dmem cm (200 * n)
  colNoWrap : cm.toNat + 200 * n ≤ 2 ^ 64
  apart : Apart inp 102400 cm (200 * n)

end

public section

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem gSrc_sub (cm : BitVec 64) (n t l : Nat) :
    gSrc cm n t l - 24#64 = cm + BitVec.ofNat 64 (8 * (l * n + 512 * t)) := by
  unfold gSrc
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ _

omit [Kraken.Labels] in
theorem gSrc_succ (cm : BitVec 64) (n t l : Nat) :
    gSrc cm n t l + BitVec.ofNat 64 (8 * n) = gSrc cm n t (l + 1) := by
  unfold gSrc
  rw [add_add_ofNat]
  congr 2
  rw [Nat.add_mul, Nat.one_mul]
  omega

omit [Kraken.Labels] in
/-- The inner loop's head for lane `l`. -/
theorem go_gi {m : MachineData} {inp cm : BitVec 64} {n t l : Nat} (h : GOOk m inp cm n t l) :
    GIOk m (inp + BitVec.ofNat 64 (8 * l)) (gSrc cm n t l) 0 where
  r9 := by rw [h.r9]; simp
  r8 := h.r8
  r10 := by rw [h.r10]; rfl
  j := by decide
  dst i hi := by
    rw [add_add_ofNat]
    exact h.inpMap _ (by have := h.l; unfold giSpan at hi; omega)
  dstNoWrap := by
    have := h.inpNoWrap; have := h.l
    unfold giSpan
    rw [toNat_off (n := 102400) (by omega) (by omega)]
    omega
  src i hi := by
    rw [gSrc_sub, add_add_ofNat]
    refine h.colMap _ ?_
    have := h.l; have := h.t
    have : (l + 1) * n ≤ 25 * n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  srcNoWrap := by
    rw [gSrc_sub]
    have := h.colNoWrap; have := h.l; have := h.t
    have h1 : (l + 1) * n ≤ 25 * n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [toNat_off (n := 200 * n) (by omega) (by omega)]
    omega
  apart := by
    rw [gSrc_sub]
    have := h.colNoWrap; have := h.inpNoWrap; have := h.l; have := h.t; have hap := h.apart
    have h1 : (l + 1) * n ≤ 25 * n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    unfold Apart giSpan at *
    rw [toNat_off (x := cm) (n := 200 * n) (by omega) (by omega),
      toNat_off (x := inp) (n := 102400) (by omega) (by omega)]
    omega

omit [Kraken.Labels] in
/-- `25 n` and the products below it are words. -/
theorem go_lt {m : MachineData} {inp cm : BitVec 64} {n t l : Nat} (h : GOOk m inp cm n t l) :
    25 * n < 2 ^ 64 := by
  have := h.colNoWrap; have := h.t; omega

theorem ge_match (m : MachineData) : Match (geEnv m) geT.S m := by
  refine Tpl.match_of (by simp [RegionsOk, geT]) (fun p hp ↦ ?_) (fun p hp ↦ by
    simp [geT] at hp) (fun p hp ↦ by simp [geT] at hp) (fun p hp ↦ by simp [geT] at hp)
    (fun w hw ↦ by simp [geT] at hw) (fun p hp ↦ by simp [geT] at hp)
  simp only [geT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [Kraken.Labels] in
theorem ge_wf (m : MachineData) : (geEnv m).WFRo :=
  Tpl.wf_of (fun e he ↦ by simp at he) (fun r r' b b' n n' _ _ hb ↦ by simp at hb)

/-- The lane step's conditions, in the gather's state after lane `l` (`n > 0`): RDI is `l + 1`,
never `25` with RCX at most RSI; RCX is at most RSI unless lane `l` is the last. -/
theorem ge_conds {m : MachineData} {n l : Nat} (hl : l < 25) (hn : 0 < n) (h25 : 25 * n < 2 ^ 64)
    (hrsi : m.regs.get64 .rsi = BitVec.ofNat 64 (25 * n - (l + 1) * n))
    (hrcx : m.regs.get64 .rcx = BitVec.ofNat 64 n)
    (hrdi : m.regs.get64 .rdi = BitVec.ofNat 64 (l + 1)) :
    geLe.eval (geEnv m) = decide (l + 1 < 25) ∧
      (SBool.cmp .eq .W64 (.var 86) (.lit 25)).eval (geEnv m) = decide (l + 1 = 25) := by
  have h1 : (l + 1) * n ≤ 25 * n := Nat.mul_le_mul_right _ (by omega)
  have hlt : 25 * n - (l + 1) * n < 2 ^ 64 := by omega
  have hnl : n < 2 ^ 64 := by omega
  show ((m.regs.get64 .rcx).ult (m.regs.get64 .rsi) || m.regs.get64 .rcx == m.regs.get64 .rsi) =
      decide (l + 1 < 25) ∧ (m.regs.get64 .rdi == BitVec.ofNat 64 25) = decide (l + 1 = 25)
  rw [hrsi, hrcx, hrdi]
  have hult : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 →
      (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
    intro a b ha hb
    simp [BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hbeq : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 →
      (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
    intro a b ha hb
    by_cases he : a = b
    · subst he; simp
    · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
        intro h'
        have := congrArg BitVec.toNat h'
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
        exact he this
      simp [hne, he]
  have iff : n ≤ 25 * n - (l + 1) * n ↔ l + 1 < 25 := by
    constructor
    · intro h'
      by_cases hc : l + 1 < 25
      · exact hc
      · have he : l + 1 = 25 := by omega
        rw [he] at h'
        omega
    · intro h'
      have : (l + 1 + 1) * n ≤ 25 * n := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
  refine ⟨?_, ?_⟩
  · rw [hult _ _ hnl hlt, hbeq _ _ hnl hlt, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [← iff]
    omega
  · rw [hbeq _ _ (by omega) (by decide)]

end

section
variable [Host] {k : Nat}

/-- Lane `l'`'s cell of input `i` (8 bytes at `inp + 8 (25 i + l')`) holds the column's word
`l' n + 512 t + i`. -/
@[expose] public def GCellsFrom (d d0 : DataMem) (inp cm : BitVec 64) (n t l : Nat) : Prop :=
  ∀ l', l ≤ l' → l' < 25 → ∀ i < 512, ∀ b < 8,
    d.get? (inp + BitVec.ofNat 64 (8 * (25 * i + l') + b)) =
      d0.get? (cm + BitVec.ofNat 64 (8 * (l' * n + 512 * t + i) + b))

/-- The cells of the lanes from `l`: 8 bytes at `inp + 8 (25 i + l')`, `l ≤ l' < 25`, `i < 512`. -/
@[expose] public def GRegion (inp : BitVec 64) (l : Nat) (p : BitVec 64) : Prop :=
  ∃ l', l ≤ l' ∧ l' < 25 ∧ ∃ i < 512, InRange (inp + BitVec.ofNat 64 (8 * (25 * i + l'))) 8 p

omit [Host] in
/-- A byte of lane `l`'s cell of input `i` is in no other lane's cell. -/
public theorem cell_not_region {inp : BitVec 64} (hw : inp.toNat + 102400 ≤ 2 ^ 64) {l l0 i b : Nat}
    (hl : l < l0) (hi : i < 512) (hb : b < 8) :
    ¬ GRegion inp l0 (inp + BitVec.ofNat 64 (8 * (25 * i + l) + b)) := by
  rintro ⟨l', hl1, hl2, i', hi', hin⟩
  rw [inRange_iff (by rw [toNat_off (n := 102400) hw (by omega)]; omega),
    toNat_off (n := 102400) hw (by omega), toNat_off (n := 102400) hw (by omega)] at hin
  omega

omit [Host] in
public theorem region_inp {inp : BitVec 64} (hw : inp.toNat + 102400 ≤ 2 ^ 64) {l : Nat} {p : BitVec 64}
    (h : GRegion inp l p) : InRange inp 102400 p := by
  obtain ⟨l', -, hl2, i, hi, hin⟩ := h
  rw [inRange_iff (by rw [toNat_off (n := 102400) hw (by omega)]; omega),
    toNat_off (n := 102400) hw (by omega)] at hin
  rw [inRange_iff hw]
  omega

/-- **The gather's lanes**: from lane `l`'s start, the machine reaches the gather's end with the
lanes from `l` gathered, memory outside the inputs as it was, the registers but RAX, RCX, RDX, RSI,
RDI and R8 to R11 and the direction flag the start's. -/
public theorem gOuter_spec (hp : Placed code k) : ∀ (c : Nat) {m : MachineData}
    {inp cm : BitVec 64} {n t l : Nat}, l + c + 1 = 25 → GOOk m inp cm n t l →
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + gEnd) ∧
      GCellsFrom st.data.dmem m.dmem inp cm n t l ∧
      SameOutside m.dmem st.data.dmem (GRegion inp l) ∧
      (∀ r ∈ [Reg64.rbx, .rsp, .rbp, .r12, .r13, .r14, .r15],
        st.data.regs.get64 r = m.regs.get64 r) ∧
      Kept m.dmem st.data.dmem ∧ st.data.df = m.df) ⟨m, Host.addrOf (k + giAt)⟩ := by
  intro c
  induction c with
  | zero => ?_
  | succ c ih => ?_
  all_goals
    intro m inp cm n t l hc h
    have hgi := go_gi h
    have h25 := go_lt h
    have hn : 0 < n := by have := h.t; omega
    refine Eventually.bind (gInner_spec hp 127 (by omega) hgi)
      fun st1 ⟨hpc1, hb1, hs1, hr1, hk1, hd1⟩ ↦ ?_
    have hr : ∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → st1.data.regs.get64 r = m.regs.get64 r := hr1
    obtain ⟨hcLe, hc25⟩ := ge_conds (m := st1.data) (n := n) (l := l) h.l hn h25
      ((hr .rsi (by decide) (by decide) (by decide)).trans h.rsi)
      ((hr .rcx (by decide) (by decide) (by decide)).trans h.rcx)
      ((hr .rdi (by decide) (by decide) (by decide)).trans h.rdi)
    -- The cells of lane `l`, from the inner loop.
    have hcells : ∀ i < 512, ∀ b < 8,
        st1.data.dmem.get? (inp + BitVec.ofNat 64 (8 * (25 * i + l) + b)) =
          m.dmem.get? (cm + BitVec.ofNat 64 (8 * (l * n + 512 * t + i) + b)) := by
      intro i hi b hb
      have := hb1 i (by omega) hi b hb
      rw [add_add_ofNat, gSrc_sub, add_add_ofNat] at this
      rw [show 8 * (25 * i + l) + b = 8 * l + (200 * i + b) by omega,
        show 8 * (l * n + 512 * t + i) + b = 8 * (l * n + 512 * t) + (8 * i + b) by omega]
      exact this
    -- The inner loop's cells lie in the inputs.
    have hs1' : SameOutside m.dmem st1.data.dmem (GRegion inp l) := by
      refine hs1.mono fun a ⟨i, _, hi, hin⟩ ↦ ⟨l, Nat.le_refl _, h.l, i, hi, ?_⟩
      rw [add_add_ofNat] at hin
      rwa [show 8 * (25 * i + l) = 8 * l + 200 * i by omega]
    refine walk_then hp wGE_leaves (ge_wf st1.data) ⟨trivial, trivial, trivial, trivial⟩ hpc1
      (ge_match st1.data) ⟨fun st hl ↦ ?_, fun st hl ↦ ?_, fun st hl ↦ ?_, trivial⟩
  -- c = 0: lane 24, the last.
  · exfalso
    obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := hl
    simp only at h1 h2
    rw [hcLe] at h2
    simp at h2
    omega
  · exfalso
    obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := hl
    simp only at h1 h2
    rw [hcLe] at h2
    simp at h2
    omega
  · obtain ⟨hm, -, hpc⟩ := hl
    have hd := hm.dmem_eq_ro (ge_wf _) wGE_regs.2.2.2.2.2.2.2.2.2.2.2
    refine .done _ ⟨hpc, fun l' hl1 hl2 i hi b hb ↦ ?_, ?_, fun r hr' ↦ ?_, ?_, ?_⟩
    · rw [show l' = l by omega, hd]
      exact hcells i hi b hb
    · rw [hd]; exact hs1'
    · rw [show st.data.regs.get64 r = (Sym.reg r).eval (geEnv st1.data) from
        hm.regs r _ (wGE_regs.2.2.2.2.2.2.2.2.2.1 r hr')]
      exact hr r (by revert hr'; decide +revert) (by revert hr'; decide +revert)
        (by revert hr'; decide +revert)
    · rw [hd]; exact hk1
    · rw [hm.df]; exact hd1
  -- c + 1: the next lane.
  · exfalso
    obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := hl
    simp only at h1 h2
    rw [hc25] at h1
    simp at h1
    omega
  · obtain ⟨hm, -, hpc⟩ := hl
    have hd := hm.dmem_eq_ro (ge_wf _) wGE_regs.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨erdx, er9, er8, ersi, erdi, er10, erax, ercx, ekeep, -⟩ := wGE_regs
    have h' : GOOk st.data inp cm n t (l + 1) := by
      have e8 : ∀ x : BitVec 64, x + BitVec.ofNat 64 (8 * l) + BitVec.ofNat 64 8 =
          x + BitVec.ofNat 64 (8 * (l + 1)) := fun x ↦ by rw [add_add_ofNat, Nat.mul_succ]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, h.t, ?_, h.inpNoWrap, ?_, h.colNoWrap,
        h.apart⟩
      · rw [hm.regs .r9 _ er9]
        show BitVec.ofNat 64 8 + st1.data.regs.get64 .rdx = _
        rw [hr .rdx (by decide) (by decide) (by decide), h.rdx, BitVec.add_comm, e8]
      · rw [hm.regs .rdx _ erdx]
        show BitVec.ofNat 64 8 + st1.data.regs.get64 .rdx = _
        rw [hr .rdx (by decide) (by decide) (by decide), h.rdx, BitVec.add_comm, e8]
      · rw [hm.regs .r8 _ er8]
        show st1.data.regs.get64 .rax + st1.data.regs.get64 .r8 = _
        rw [hr .r8 (by decide) (by decide) (by decide), hr .rax (by decide) (by decide)
          (by decide), h.r8, h.rax, BitVec.add_comm, gSrc_succ]
      · rw [hm.regs .r10 _ er10]; rfl
      · rw [hm.regs .rax _ erax]
        exact (hr .rax (by decide) (by decide) (by decide)).trans h.rax
      · rw [hm.regs .rcx _ ercx]
        exact (hr .rcx (by decide) (by decide) (by decide)).trans h.rcx
      · rw [hm.regs .rsi _ ersi]
        show st1.data.regs.get64 .rsi - st1.data.regs.get64 .rcx = _
        rw [hr .rsi (by decide) (by decide) (by decide), hr .rcx (by decide) (by decide)
          (by decide), h.rsi, h.rcx]
        have h1 : (l + 1 + 1) * n ≤ 25 * n := Nat.mul_le_mul_right _ (by omega)
        have h2 : (l + 1 + 1) * n = (l + 1) * n + n := Nat.succ_mul _ _
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, show Width.W64.bits = 64 from rfl]
        rw [h2] at h1 ⊢
        omega
      · rw [hm.regs .rdi _ erdi]
        show st1.data.regs.get64 .rdi + BitVec.ofNat 64 1 = _
        rw [hr .rdi (by decide) (by decide) (by decide), h.rdi, ← BitVec.ofNat_add]
      · rw [hd]; exact fun i hi ↦ hk1 _ (h.inpMap i hi)
      · rw [hd]; exact fun i hi ↦ hk1 _ (h.colMap i hi)
    obtain ⟨d, pc⟩ := st
    simp only [Stop.Ok] at hpc
    subst hpc
    refine (ih (by omega) h').mono fun st ⟨hpc2, hc2, hs2, hr2, hk2, hd2⟩ ↦ ?_
    simp only at hd
    refine ⟨hpc2, fun l' hl1 hl2 i hi b hb ↦ ?_, ?_, fun r hr' ↦ ?_, ?_, ?_⟩
    · by_cases hll : l' = l
      · subst hll
        rw [hs2 _ (cell_not_region h.inpNoWrap (by omega) hi hb), hd]
        exact hcells i hi b hb
      · have := hc2 l' (by omega) hl2 i hi b hb
        rw [this, hd]
        have hnot : ¬ GRegion inp l (cm + BitVec.ofNat 64 (8 * (l' * n + 512 * t + i) + b)) := by
          intro hin
          have hap := h.apart
          have := h.inpNoWrap; have := h.colNoWrap; have := h.t
          have h1 : (l' + 1) * n ≤ 25 * n := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hin' := region_inp h.inpNoWrap hin
          unfold Apart at hap
          rw [inRange_iff (by omega), toNat_off (n := 200 * n) (by omega) (by omega)] at hin'
          omega
        exact hs1' _ hnot
    · rw [hd] at hs2
      intro a ha
      show st.data.dmem.get? a = m.dmem.get? a
      rw [hs2 a fun ⟨l', h1, h2⟩ ↦ ha ⟨l', by omega, h2⟩]
      exact hs1' a fun h' ↦ ha (h'.imp fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2⟩)
    · rw [hr2 r hr', hm.regs r _ (ekeep r hr')]
      exact hr r (by revert hr'; decide +revert) (by revert hr'; decide +revert)
        (by revert hr'; decide +revert)
    · rw [hd] at hk2; exact hk1.trans hk2
    · rw [hd2, hm.df]; exact hd1
  · exfalso
    obtain ⟨-, ⟨h2, -⟩, -⟩ := hl
    simp only at h2
    rw [hcLe] at h2
    simp at h2
    omega

end

end ProverAsm.Witness.X64.Tramp.Fc
