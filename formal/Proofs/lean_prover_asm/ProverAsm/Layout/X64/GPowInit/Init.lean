module

public import ProverAsm.Layout.X64.GPowInit.Closure
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure0

/-!
# `OnceLock<[Vec<K>; 2]>::initialize` for `g_pow`'s `TABLES` (x86-64)

`OnceLock::initialize`, which `g_pow` calls through `get_or_init`, ingested as `ProverX64V3Clmul.Isa.FieldKClosure0`.
It takes no arguments: `TABLES` (`T`) is a static, its `Once` word at `T + 48`.

- `b0`: the test of the `Once` word; `b1`: `ret` when it is `0` (complete);
- `b2`: otherwise, 40 bytes of locals (`B` the frame's base, 48 below the entry's RSP): the closure's `Option` of
  captures `c` at `B + 32` (`T`, then the address of a unit slot), the closure's data at `B + 24` pointing to `c`,
  then `Once::call(T + 48, B + 24, vtable)`;
- `b3`: the locals released, `ret`.

`gpow_init_spec` proves `GPowInitSpec` from `Once::call`'s contract (`OnceCallSpec`) and the closure's
(`Closure.GClosureSpec`): with the word `3` the closure builds the tables at `T` in two fresh blocks and
`Once::call` sets the word to `0`; with the word `0` the tables are there and it returns.
-/

namespace ProverAsm.Layout.X64.GPowInit.Init

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout.GPowInit
open ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Runtime
open ProverAsm.Bus.X64.Coarsen (usize_leaf)
open ProverAsm.Bus.X64 (UsizeAt.of_eq wordAt_of_usizeAt)
open ProverAsm.Commit.X64.Once (known_usize)
open ProverAsm.Commit.X64.OnceInit (eventually_at off_of_inRange inRange_add sub_sub_self64)
open ProverAsm.Commit.X64.Finish (load_of_wordAt)
open ProverAsm.Layout.X64.GPowInit.Closure (GClosureSpec GClosurePre GClosurePost gFrame VecAt Ours frame_writes
  frame_call not_own)
open ProverX64V3Clmul.Isa.FieldKClosure0

@[expose] public section

/-- The state at entry: region 0 the frame (40 bytes of locals, `Once::call`'s return slot and the return
address), RSP 48 into it; region 1 `TABLES`. -/
def eS : SState := init [56, 56] [(.rsp, .ptr 0 48)] [(gPowTablesLabel, 1)]

/-- The state after `Once::call`: RSP 8 above the frame's base. -/
def rS : SState := init [56] [(.rsp, .ptr 0 8)]

/-- `initialize`'s stack: the closure's, `Once::call`'s and its own 48 bytes. -/
abbrev initStack (Sc : Nat) : Nat := Sc + gFrame + onceFrame + 48

/-- **The state at `Once::call`'s entry** `m`, from `initialize`'s entry `m0`, `B` the frame's base 48 below the
entry's RSP: RSP at `B`, RDI the `Once` word, RSI the closure's data at `B + 24`, which points to `c` at `B + 32`,
holding `TABLES`' address; RDX the vtable; memory changed only in the frame. -/
structure AtCall [Kraken.Labels] (m0 m : MachineData) : Prop where
  rsp : rspOf m = stackBelow m0 48
  rdi : reg m .rdi = addrOf gPowTablesLabel + 48#64
  rsi : reg m .rsi = off (stackBelow m0 48) 24
  rdx : reg m .rdx = addrOf gPowInitVtableLabel
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (InRange (stackBelow m0 48) 48)
  data : UsizeAt m.dmem (off (stackBelow m0 48) 24) (off (stackBelow m0 48) 32).toNat
  cap : UsizeAt m.dmem (off (stackBelow m0 48) 32) (addrOf gPowTablesLabel).toNat
  saved : Saved m0 m
  df : m.df = false

/-- The test of the `Once` word. -/
def wordNe : SBool :=
  .not (.cmp .eq .W32 (.bin .and .W32 (.load 1 48 4) (.load 1 48 4)) (.lit 0))

end

set_option Elab.async false

sym_part q0 := exec b0 eS
sym_part q1 := exec b1 q0.out
sym_part q2 := exec b2 q0.out
sym_part q3 := exec b3 rS

public section

theorem q0_exit : q0.exit = .cond wordNe label_1 := by decide +kernel
theorem q0_mem : q0.out.mem = [] := by decide +kernel
theorem q0_keeps : keeps eS q0.out = true := by decide +kernel

theorem q1_exit : q1.exit = .ret (.load 0 48 8) := by decide +kernel
theorem q1_mem : q1.out.mem = [] := by decide +kernel
theorem q1_keeps : keeps eS q1.out = true := by decide +kernel
theorem q1_rsp : q1.out.reg .rsp = some (.ptr 0 56) := by decide +kernel

theorem q2_exit : q2.exit = .call onceCallLabel := by decide +kernel
theorem q2_mem : q2.out.mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, 24, 8, .ptr 0 32⟩, ⟨0, 40, 8, .ptr 0 23⟩,
    ⟨0, 32, 8, .label gPowTablesLabel⟩] := by decide +kernel
theorem q2_keeps : keeps eS q2.out = true := by decide +kernel
theorem q2_regs : q2.out.reg .rsp = some (.ptr 0 0) ∧
    q2.out.reg .rdi = some (.bin .add .W64 (.label gPowTablesLabel) (.lit 48)) ∧
    q2.out.reg .rsi = some (.ptr 0 24) ∧ q2.out.reg .rdx = some (.label gPowInitVtableLabel) := by
  decide +kernel

theorem q3_exit : q3.exit = .ret (.load 0 48 8) := by decide +kernel
theorem q3_mem : q3.out.mem = [] := by decide +kernel
theorem q3_keeps : keeps rS q3.out = true := by decide +kernel
theorem q3_rsp : q3.out.reg .rsp = some (.ptr 0 56) := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel
theorem label_1_eq : label_1Offset = b2Offset := by decide +kernel

end

/-! ## The proof -/

public section

theorem wordNe_eval [Kraken.Labels] {env : Env} {v : Nat}
    (h : WordAt env.mem0 (env.base 1 + BitVec.ofNat 64 48) 4 v) (hv : v = 0 ∨ v = 3) :
    wordNe.eval env = decide (v ≠ 0) := by
  simp only [wordNe, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, load_of_wordAt h]
  rcases hv with rfl | rfl <;> decide

/-- A `usize`'s value as a word. -/
theorem wordOf_usize {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : wordOf d a 8 = v :=
  (wordAt_of_usizeAt h).2

/-- The `Once` word of `TABLES` built or not, its value. -/
theorem word_cases [Kraken.Labels] {Live : BitVec 64 × Nat → Prop} {d : DataMem} (h : GPowTablesMem Live d) :
    ∃ v, WordAt d (addrOf gPowTablesLabel + 48#64) 4 v ∧ (v = 0 ∨ v = 3) :=
  h.2.2.2.elim (fun h ↦ ⟨3, h, .inr rfl⟩) fun h ↦ ⟨0, h.1, .inl rfl⟩

/-- The powers in the first table. -/
theorem powers0 : powersFrom 1 g (2 ^ 16) = (List.range (2 ^ 16)).map fun i ↦ g ^ (2 ^ (16 * 0) * i) := by
  unfold powersFrom
  congr 1
  funext i
  rw [one_mul, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]

/-- The powers in the second. -/
theorem powers1 :
    powersFrom 1 (g ^ 2 ^ 16) (2 ^ 16) = (List.range (2 ^ 16)).map fun i ↦ g ^ (2 ^ (16 * 1) * i) := by
  unfold powersFrom
  congr 1
  funext i
  rw [one_mul, Nat.mul_one, ← pow_mul]

end

public section

/-! ### The entry's numbers -/

section Nums

variable [Kraken.Labels] {rt : Runtime} {Sc : Nat} {σ : RtState} {m0 : MachineData}

/-- The entry's stack; `TABLES` and the vtable's slot off it. -/
theorem nums (h : GPowInitPre rt (initStack Sc) σ m0) :
    Sc + 288 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧
    (addrOf gPowTablesLabel).toNat + 56 ≤ 2 ^ 64 ∧
    ((addrOf gPowTablesLabel).toNat + 56 ≤ (rspOf m0).toNat - (Sc + 288) ∨
      (rspOf m0).toNat + 8 ≤ (addrOf gPowTablesLabel).toNat) ∧
    (addrOf gPowInitVtableLabel + 32#64).toNat + 8 ≤ 2 ^ 64 ∧
    ((addrOf gPowInitVtableLabel + 32#64).toNat + 8 ≤ (rspOf m0).toNat - (Sc + 288) ∨
      (rspOf m0).toNat + 8 ≤ (addrOf gPowInitVtableLabel + 32#64).toNat) := by
  obtain ⟨hrt, -, -, -, ⟨hTnw, hTap⟩, -, -, ⟨hVnw, hVap⟩, -⟩ := h
  have hS : initStack Sc = Sc + 288 := rfl
  have hT : initStack Sc ≤ (rspOf m0).toNat := hrt.1.1
  have hstk := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hT
  unfold NoWrap at hTnw hVnw; unfold Apart at hTap hVap
  rw [hstk] at hTap hVap
  refine ⟨by omega, hrt.1.2.1, hTnw, by omega, hVnw, by omega⟩

theorem sr_iff (h : GPowInitPre rt (initStack Sc) σ m0) (p : BitVec 64) :
    scratchRet m0 (initStack Sc) p ↔
      (rspOf m0).toNat - (Sc + 288) ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 :=
  scratchRet_iff h.1.1.1 h.1.1.2.1

/-- The entry's stack and return address: data memory, none of the runtime's. -/
theorem stack_ours (h : GPowInitPre rt (initStack Sc) σ m0) {p : BitVec 64}
    (hp : scratchRet m0 (initStack Sc) p) : Ours σ m0 p := by
  refine ⟨?_, h.1.2.2.2.1 p hp⟩
  have hS : initStack Sc = Sc + 288 := rfl
  have hstk := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h.1.1.1
  have hp' := (sr_iff h p).1 hp
  have := h.1.1.2.2 (p.toNat - ((rspOf m0).toNat - (Sc + 288))) (by omega)
  rwa [show rspOf m0 - BitVec.ofNat 64 (initStack Sc) +
      BitVec.ofNat 64 (p.toNat - ((rspOf m0).toNat - (Sc + 288))) = p from
    BitVec.eq_of_toNat_eq (by rw [toNat_add_of_lt (by rw [hstk]; omega), hstk]; omega)] at this

/-- A byte of the stack's numbers: the entry's stack. -/
theorem stack_num (h : GPowInitPre rt (initStack Sc) σ m0) {p : BitVec 64}
    (h1 : (rspOf m0).toNat - (Sc + 288) ≤ p.toNat) (h2 : p.toNat < (rspOf m0).toNat + 8) : Ours σ m0 p :=
  stack_ours h ((sr_iff h p).2 ⟨h1, h2⟩)

/-- `TABLES`' bytes: data memory, none of the runtime's. -/
theorem tables_ours (h : GPowInitPre rt (initStack Sc) σ m0) {p : BitVec 64}
    (hp : InRange (addrOf gPowTablesLabel) 56 p) : Ours σ m0 p := by
  obtain ⟨i, hi, rfl⟩ := off_of_inRange hp
  exact ⟨h.2.2.2.1.2.1 i hi, h.2.2.2.1.1 i hi⟩

/-- The frame's base, 48 below the entry's RSP. -/
theorem base_toNat (h : GPowInitPre rt (initStack Sc) σ m0) :
    (stackBelow m0 48).toNat = (rspOf m0).toNat - 48 :=
  stackBelow_toNat (by have := (nums h).1; omega)

/-- `clmul`'s constants: off the entry's stack and `TABLES`. -/
theorem tab_off (h : GPowInitPre rt (initStack Sc) σ m0) {t : Label × List UInt8}
    (ht : t ∈ ProverAsm.Statement.Bus.clmulRodata) {i : Nat} (hi : i < t.2.length) :
    (((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i).toNat + 1 ≤ (rspOf m0).toNat - (Sc + 288) ∨
      (rspOf m0).toNat + 8 ≤ ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i).toNat) ∧
    ¬ InRange (addrOf gPowTablesLabel) 56 ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, hnw, hap⟩ := h.2.2.2.2.2.2.2.2.1 t ht
  have hS : initStack Sc = Sc + 288 := rfl
  have hstk := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h.1.1.1
  unfold NoWrap at hnw; unfold Apart ProverAsm.Statement.stackOf at hap
  rw [hstk] at hap
  refine ⟨by rw [toNat_add_of_lt (by omega)]; omega, fun hT ↦ ?_⟩
  exact h.2.2.2.2.2.2.2.2.2.1 _ ⟨_, List.mem_singleton_self _, hT⟩
    ⟨_, List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦ ((Kraken.label! t.1).toBitVec, t.2.length)) ht,
      inRange_add hi (by omega)⟩

/-- The `Once` word's bytes. -/
theorem word_iff (h : GPowInitPre rt (initStack Sc) σ m0) (q : BitVec 64) :
    InRange (addrOf gPowTablesLabel + 48#64) 4 q ↔
      (addrOf gPowTablesLabel).toNat + 48 ≤ q.toNat ∧ q.toNat < (addrOf gPowTablesLabel).toNat + 52 := by
  have hTnw := (nums h).2.2.1
  have : (addrOf gPowTablesLabel + 48#64).toNat = (addrOf gPowTablesLabel).toNat + 48 :=
    toNat_add_of_lt (by omega)
  rw [Sym.inRange_iff (by omega), this]

/-- The `Once` word, in `TABLES`. -/
theorem word_tables (h : GPowInitPre rt (initStack Sc) σ m0) {q : BitVec 64}
    (hq : InRange (addrOf gPowTablesLabel + 48#64) 4 q) : InRange (addrOf gPowTablesLabel) 56 q := by
  have hTnw := (nums h).2.2.1
  rw [word_iff h] at hq
  rw [Sym.inRange_iff (by omega)]; omega

/-- `TABLES`' bytes are off the entry's stack. -/
theorem tables_off (h : GPowInitPre rt (initStack Sc) σ m0) {q : BitVec 64}
    (hq : InRange (addrOf gPowTablesLabel) 56 q) :
    q.toNat + 1 ≤ (rspOf m0).toNat - (Sc + 288) ∨ (rspOf m0).toNat + 8 ≤ q.toNat := by
  obtain ⟨-, -, hTnw, hToff, -⟩ := nums h
  rw [Sym.inRange_iff (by omega)] at hq; omega

end Nums

/-! ### At `Once::call` -/

section Call

variable [Kraken.Labels] {rt : Runtime} {Sc : Nat} {σ : RtState} {m0 m : MachineData}

/-- **The closure's precondition** at its entry `m1`, from `Once::call`'s callback. -/
theorem closure_pre (h : GPowInitPre rt (initStack Sc) σ m0) (a : AtCall m0 m) {m1 : MachineData}
    (hcb : OnceCallback rt (Sc + gFrame) σ m m1) :
    GClosurePre rt Sc σ (off (stackBelow m0 48) 32) (addrOf gPowTablesLabel) m1 := by
  obtain ⟨⟨j, hj, hrsp1⟩, h161, hrdi1, hdf1, hk1, hs1, hrt1⟩ := hcb
  obtain ⟨hT, htop, hTnw, hToff, -⟩ := nums h
  have hB := base_toNat h
  have hof : onceFrame = 112 := rfl
  have hgf : gFrame = 128 := rfl
  rw [hof] at hj
  have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - 48 - j := by
    rw [hrsp1, a.rsp, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hB]; omega), hB]
  have hS1 : (rspOf m1 - BitVec.ofNat 64 (Sc + gFrame)).toNat = (rspOf m0).toNat - 48 - j - (Sc + 128) := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hr1, hgf]; omega), hr1, hgf]
  have hc24 : (off (stackBelow m0 48) 24).toNat = (rspOf m0).toNat - 24 := by
    rw [off, toNat_add_of_lt (by omega), hB]; omega
  have hc32 : (off (stackBelow m0 48) 32).toNat = (rspOf m0).toNat - 16 := by
    rw [off, toNat_add_of_lt (by omega), hB]; omega
  -- `m1` agrees with `m` off `Once::call`'s frame and the word
  have hag : ∀ q, ¬ ((rspOf m0).toNat - 160 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48) →
      ¬ InRange (addrOf gPowTablesLabel + 48#64) 4 q → m1.dmem.get? q = m.dmem.get? q := by
    have hOF : (rspOf m - BitVec.ofNat 64 onceFrame).toNat = (rspOf m0).toNat - 160 := by
      rw [hof, a.rsp, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hB]; omega), hB]; omega
    intro q h1 h2
    refine hs1 q fun h' ↦ ?_
    rcases h' with h' | h'
    · apply h1
      unfold onceFrameAt at h'
      rw [Sym.inRange_iff (by rw [hOF]; omega), hOF, hof] at h'
      omega
    · exact h2 (by rwa [a.rdi] at h')
  have hnw : ∀ q, (rspOf m0).toNat - (Sc + 288) ≤ q.toNat → q.toNat < (rspOf m0).toNat + 8 →
      ¬ InRange (addrOf gPowTablesLabel + 48#64) 4 q := fun q h1 h2 hq ↦ by
    have := tables_off h (word_tables h hq); omega
  -- the frame's words, as `initialize` wrote them
  have hfr : ∀ (A : Nat) (b : BitVec 64), b.toNat = A → (rspOf m0).toNat - 48 ≤ A → A + 8 ≤ (rspOf m0).toNat →
      ∀ i < 8, m1.dmem.get? (b + BitVec.ofNat 64 i) = m.dmem.get? (b + BitVec.ofNat 64 i) :=
    fun A b hb h1 h2 i hi ↦ hag _ (by rw [toNat_add_of_lt (by omega), hb]; omega)
      (hnw _ (by rw [toNat_add_of_lt (by omega), hb]; omega) (by rw [toNat_add_of_lt (by omega), hb]; omega))
  -- a byte of the frame's: none of the runtime's, apart from its GOT slots
  have hFo : ∀ (b : BitVec 64) (n : Nat), (rspOf m0).toNat - 48 ≤ b.toNat → b.toNat + n ≤ (rspOf m0).toNat →
      (∀ i < n, ¬ σ.own (off b i)) ∧ GotApart b n := fun b n h1 h2 ↦
    ⟨fun i hi ↦ (stack_num h (by rw [off, toNat_add_of_lt (by omega)]; omega)
        (by rw [off, toNat_add_of_lt (by omega)]; omega)).2,
      fun l hl i hi hin ↦ h.1.2.2.2.2.2 l hl i hi ((sr_iff h _).2 (by
        rw [Sym.inRange_iff (by omega)] at hin; omega))⟩
  refine ⟨hrt1, hdf1, h161, ?_, UsizeAt.of_eq a.cap (hfr _ _ hc32 (by omega) (by omega)),
    fun i hi ↦ hk1 _ (a.kept _ (h.2.2.2.1.2.1 i (by omega))), ⟨fun r hr ↦ ?_, ?_⟩, ?_,
    h.2.2.2.2.2.2.2.2.2.2, fun t ht i hi hin ↦ ?_⟩
  · rw [hrdi1, a.rsi]; exact UsizeAt.of_eq a.data (hfr _ _ hc24 (by omega) (by omega))
  · rw [hrdi1, a.rsi] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    have hOff : ∀ (b : BitVec 64) (n A : Nat), b.toNat = A →
        (A + n ≤ (rspOf m0).toNat - 48 - j - (Sc + 128) ∨ (rspOf m0).toNat - 48 - j + 8 ≤ A) → A + n ≤ 2 ^ 64 →
        OffStack m1 (Sc + gFrame) b n := fun b n A hb h1 h2 ↦
      ⟨by unfold NoWrap; omega, by unfold Apart; rw [hS1, hgf]; omega⟩
    rcases hr with rfl | rfl | rfl
    · exact ⟨hOff (off (stackBelow m0 48) 24) 8 _ hc24 (by omega) (by omega),
        hFo (off (stackBelow m0 48) 24) 8 (by omega) (by omega)⟩
    · exact ⟨hOff (off (stackBelow m0 48) 32) 8 _ hc32 (by omega) (by omega),
        hFo (off (stackBelow m0 48) 32) 8 (by omega) (by omega)⟩
    · exact ⟨hOff (addrOf gPowTablesLabel) 48 _ rfl (by omega) (by omega), fun i hi ↦ h.2.2.2.1.1 i (by omega),
        fun l hl i hi hin ↦ h.2.2.2.2.2.1 l hl i hi (Nat.lt_of_lt_of_le hin (by decide : 48 ≤ 56))⟩
  · rw [hrdi1, a.rsi]
    refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> (unfold Apart; dsimp only) <;> omega
    · rw [List.mem_singleton] at he; subst he
      unfold Apart; dsimp only; omega
  · refine ProverAsm.Bus.X64.LayoutTables.tablesAt_below h.2.2.2.2.2.2.2.2.1 h.1.1.1
      (show Sc + gFrame + (48 + j) ≤ initStack Sc by show Sc + 128 + (48 + j) ≤ Sc + 128 + 112 + 48; omega)
      (by rw [hrsp1, a.rsp, stackBelow, BitVec.sub_sub, ← BitVec.ofNat_add]) fun t ht i hi ↦ ?_
    obtain ⟨hto, htT⟩ := tab_off h ht hi
    exact (hag _ (by omega) fun hw ↦ htT (word_tables h hw)).trans (a.same _ fun hin ↦ by
      rw [Sym.inRange_iff (by omega), hB] at hin; omega)
  · obtain ⟨hto, -⟩ := tab_off h ht hi
    rw [Sym.inRange_iff (by omega), hc32] at hin; omega

/-- **The closure's return**, as `Once::call` needs it: it writes neither `Once::call`'s stack nor the word, and it
leaves the hole alone (`GClosurePost`). -/
theorem closure_ret (h : GPowInitPre rt (initStack Sc) σ m0) (a : AtCall m0 m) {m1 m2 : MachineData}
    (hcb : OnceCallback rt (Sc + gFrame) σ m m1)
    (hpost : GClosurePost rt Sc σ (off (stackBelow m0 48) 32) (addrOf gPowTablesLabel) m1 m2) :
    OnceReturn m m1 m2 := by
  obtain ⟨⟨j, hj, hrsp1⟩, -, -, -, hk1, -, -⟩ := hcb
  obtain ⟨hdf2, σ', p1, cap1, p2, cap2, hrp, -, -, -, -, -, -, -, -, hhk⟩ := hpost
  obtain ⟨hT, htop, hTnw, hToff, -⟩ := nums h
  have hB := base_toNat h
  have hof : onceFrame = 112 := rfl
  have hgf : gFrame = 128 := rfl
  rw [hof] at hj
  have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - 48 - j := by
    rw [hrsp1, a.rsp, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hB]; omega), hB]
  have hjN : (rspOf m - rspOf m1).toNat = j := by rw [hrsp1, sub_sub_self64, BitVec.toNat_ofNat]; omega
  have hc32 : (off (stackBelow m0 48) 32).toNat = (rspOf m0).toNat - 16 := by
    rw [off, toNat_add_of_lt (by omega), hB]; omega
  have hsc : ∀ q, scratch m1 (Sc + gFrame) q →
      (rspOf m1).toNat - (Sc + gFrame) ≤ q.toNat ∧ q.toNat < (rspOf m1).toNat := fun q hq ↦ by
    rw [scratch_iff (by rw [hr1, hgf]; omega)] at hq; exact hq
  refine ⟨hrp.1, hdf2, fun q hq0 ↦ ?_, hhk⟩
  have hq : ((rspOf m0).toNat - 48 - j ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 48) ∨
      InRange (addrOf gPowTablesLabel + 48#64) 4 q := by
    rcases hq0 with hq | hq
    · left
      rw [hjN, Sym.inRange_iff (by rw [hr1]; omega), hr1] at hq
      omega
    · right; rwa [a.rdi] at hq
  have hO : Ours σ m0 q := hq.elim (fun hq ↦ stack_num h (by omega) (by omega))
    fun hq ↦ tables_ours h (word_tables h hq)
  refine (Frame.of_post hrp).get_eq hO.2 (fun hs ↦ ?_) (fun hg ↦ ?_) (hk1 _ (a.kept _ hO.1))
  · have := hsc q hs
    rw [hgf, hr1] at this
    rcases hq with hq | hq
    · omega
    · have := tables_off h (word_tables h hq); rw [word_iff h] at hq; omega
  · rcases hq with hq | hq
    · rcases hg with hg | hg
      · rw [Sym.inRange_iff (by omega), hc32] at hg; omega
      · have := tables_off h (show InRange (addrOf gPowTablesLabel) 56 q by unfold InRange at hg ⊢; omega); omega
    · rw [word_iff h] at hq
      rcases hg with hg | hg
      · rw [Sym.inRange_iff (by omega), hc32] at hg
        have := tables_off h (word_tables h ((word_iff h q).2 hq)); omega
      · rw [Sym.inRange_iff (by omega)] at hg; omega

end Call

/-! ### After `Once::call` -/

section Back

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ : RtState} {m0 m : MachineData}

/-- **From `Once::call`'s return**, the closure run and the word `0`: `b3` releases the locals and returns, `TABLES`
built in the closure's two fresh blocks, the hole left alone since the entry (`hhk`). -/
theorem back_step (hp : Placed code k) (hdk : DfKept) (h : GPowInitPre rt (initStack Sc) σ m0)
    (a : AtCall m0 m) {st3 : MachineState} (hpc3 : st3.pc = Host.addrOf (k + b3Offset))
    (hrsp3 : rspOf st3.data = rspOf m + 8#64) (hsv23 : Saved m st3.data) (hdf3 : st3.data.df = false)
    {m1 m2 : MachineData} (hcb : OnceCallback rt (Sc + gFrame) σ m m1)
    (hpost : GClosurePost rt Sc σ (off (stackBelow m0 48) 32) (addrOf gPowTablesLabel) m1 m2)
    (hk23 : Kept m2.dmem st3.data.dmem) (hw0 : WordAt st3.data.dmem (reg m .rdi) 4 0)
    (hs23 : SameOutside m2.dmem st3.data.dmem
      (fun p ↦ InRange (reg m .rdi) 4 p ∨ scratch m (Sc + gFrame + onceFrame) p))
    (hhk : HoleKept m0 st3.data) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      GPowInitPost rt (initStack Sc) σ m0 st.data) ∨ AtStop st) st3 := by
  obtain ⟨⟨j, hj, hrsp1⟩, -, -, -, hk1, hs1, hrt1⟩ := hcb
  obtain ⟨-, σ2, p1, cap1, p2, cap2, hrp, hng, hlive, hn1, hn2, hh1, hh2, hv1, hv2, -⟩ := hpost
  rw [a.rdi] at hw0 hs23 hs1
  obtain ⟨hT, htop, hTnw, hToff, -⟩ := nums h
  have hB := base_toNat h
  have hof : onceFrame = 112 := rfl
  have hgf : gFrame = 128 := rfl
  rw [hof] at hj
  have hS : initStack Sc = Sc + 288 := rfl
  have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - 48 - j := by
    rw [hrsp1, a.rsp, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hB]; omega), hB]
  have hc32 : (off (stackBelow m0 48) 32).toNat = (rspOf m0).toNat - 16 := by
    rw [off, toNat_add_of_lt (by omega), hB]; omega
  -- what the whole run may write: the stack and `TABLES`
  let V : BitVec 64 → Prop := fun q ↦ scratch m0 (initStack Sc) q ∨ InRange (addrOf gPowTablesLabel) 56 q
  have hstk : ∀ q, (rspOf m0).toNat - (Sc + 288) ≤ q.toNat → q.toNat < (rspOf m0).toNat →
      scratch m0 (initStack Sc) q := fun q h1 h2 ↦ (scratch_iff h.1.1.1).2 ⟨by rw [hS]; omega, h2⟩
  have hsrN : ∀ q, scratch m0 (initStack Sc) q → (rspOf m0).toNat - (Sc + 288) ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat :=
    fun q hq ↦ by rw [scratch_iff h.1.1.1, hS] at hq; exact hq
  have hVO : ∀ q, V q → Ours σ m0 q := fun q hq ↦ hq.elim
    (fun hq ↦ have := hsrN q hq; stack_num h this.1 (by omega)) (tables_ours h)
  have hVg : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ V (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi hq ↦ hq.elim
    (fun hq ↦ h.1.2.2.2.2.2 l hl i hi ((sr_iff h _).2 (by have := hsrN _ hq; omega)))
    (h.2.2.2.2.2.1 l hl i hi)
  have fA : Frame rt σ σ (InRange (stackBelow m0 48) 48) (fun _ ↦ False) m0 m :=
    frame_writes h.1.2.1 h.1.2.2.1 h.1.2.2.2.2.1 a.kept a.same
      (fun q hq ↦ (stack_num h (by rw [Sym.inRange_iff (by omega), hB] at hq; omega)
        (by rw [Sym.inRange_iff (by omega), hB] at hq; omega)).2)
      fun l hl i hi hq ↦ h.1.2.2.2.2.2 l hl i hi ((sr_iff h _).2 (by
        rw [Sym.inRange_iff (by omega), hB] at hq; omega))
  have fB : Frame rt σ σ (fun p ↦ onceFrameAt m p ∨ InRange (addrOf gPowTablesLabel + 48#64) 4 p)
      (fun _ ↦ False) m m1 :=
    ⟨hk1, hrt1.2.1, hrt1.2.2.1, fun p hp ↦ hs1 p fun h' ↦ hp (.inr (.inl h')), fun _ h ↦ .inl h, hrt1.2.2.2.2.1⟩
  have hOF : (rspOf m - BitVec.ofNat 64 onceFrame).toNat = (rspOf m0).toNat - 160 := by
    rw [hof, a.rsp, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [hB]; omega), hB]; omega
  have fC := frame_call hrp hng
  have fABC : Frame rt σ σ2 V (fun _ ↦ False) m0 m2 := ((fA.trans fB).trans fC).mono (fun q hq ↦ by
      rcases hq with (hq | hq | hq) | hq | hq | hq
      · exact .inl (hstk q (by rw [Sym.inRange_iff (by omega), hB] at hq; omega)
          (by rw [Sym.inRange_iff (by omega), hB] at hq; omega))
      · unfold onceFrameAt at hq
        rw [Sym.inRange_iff (by rw [hOF]; omega), hOF, hof] at hq
        exact .inl (hstk q (by omega) (by omega))
      · exact .inr (word_tables h hq)
      · rw [scratch_iff (by rw [hr1, hgf]; omega), hr1, hgf] at hq
        exact .inl (hstk q (by omega) (by omega))
      · rw [Sym.inRange_iff (by omega), hc32] at hq
        exact .inl (hstk q (by omega) (by omega))
      · exact .inr (by unfold InRange at hq ⊢; omega))
    fun _ hq ↦ by rcases hq with (hq | hq) | hq <;> exact hq
  have hmS : ∀ q, scratch m (Sc + gFrame + onceFrame) q → V q := fun q hq ↦ by
    rw [scratch_iff (by rw [a.rsp, hB, hgf, hof]; omega), a.rsp, hB] at hq
    exact .inl (hstk q (by rw [hgf, hof] at hq; omega) (by omega))
  have fAll : Frame rt σ σ2 V (fun _ ↦ False) m0 st3.data :=
    Closure.frame_step fABC hk23 hs23 (fun q hq ↦ hq.elim (fun hq ↦ .inr (word_tables h hq)) (hmS q)) hVO hVg
  -- `b3`: the locals released, `ret`
  have hk03 : Kept m0.dmem st3.data.dmem := fAll.1
  have hwf3 : (frameEnv m0 st3.data 48 []).WF := by
    refine Env.wf_of ⟨⟨?_, ?_⟩, trivial⟩ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
    · show Mapped st3.data.dmem (stackBelow m0 48) 56
      exact fun i hi ↦ hk03 _ (stack_num h (by rw [toNat_add_of_lt (by omega), hB]; omega)
        (by rw [toNat_add_of_lt (by omega), hB]; omega)).1
    · show (stackBelow m0 48).toNat + (48 + 8) ≤ 2 ^ 64; omega
  have hm3 : Match (frameEnv m0 st3.data 48 []) rS st3.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st3.data = (stackBelow m0 48) + BitVec.ofInt 64 8
    rw [hrsp3, a.rsp, show BitVec.ofInt 64 8 = 8#64 by decide]
  have hk3 : b3.IsInfixAt Host.prog (k + b3Offset) := b3_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_at (R := fun st ↦ Match (frameEnv m0 st3.data 48 []) q3.out st.data ∧
      PcOk (frameEnv m0 st3.data 48 []) q3.exit (Host.addrOf (k + b3Offset + b3.length)) st) hk3 q3.run hwf3
    (fun _ h ↦ by rw [q3_exit] at h; cases h) hpc3 hm3 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st4 ⟨hm4, hpc4⟩ hdf4 ↦ .done _ (.inl ?_)
  rw [q3_exit] at hpc4
  simp only [PcOk] at hpc4
  have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf3 q3_mem
  have hsv34 : Saved st3.data st4.data := hm3.saved hm4 hwf3 rfl q3_keeps
  have f4 : Frame rt σ σ2 V (fun _ ↦ False) m0 st4.data := fAll.congr hd4
  -- the closure's blocks and `TABLES`' 48 bytes, as it left them
  have hk01 : Kept m0.dmem m1.dmem := (fA.trans fB).1
  have hlift : ∀ p n, Handed (Sc + gFrame) σ σ2 (fun _ ↦ False) m1 m2 p n →
      Handed (initStack Sc) σ σ2 (fun _ ↦ False) m0 st4.data p n ∧
        ∀ i < n, st4.data.dmem.get? (p + BitVec.ofNat 64 i) = m2.dmem.get? (p + BitVec.ofNat 64 i) := by
    intro p n hh
    have hno : ∀ i < n, ¬ Ours σ m0 (p + BitVec.ofNat 64 i) := fun i hi ⟨hm, ho⟩ ↦ by
      rcases (hh.2.2 i hi).1 with h' | h' | h'
      · exact ho h'
      · exact not_isNone_of_isSome (hk01 _ hm) h'
      · exact h'
    refine ⟨⟨fun i hi ↦ by rw [hd4]; exact hk23 _ (hh.1 i hi), hh.2.1, fun i hi ↦ ⟨(hh.2.2 i hi).1.imp_right
      fun h' ↦ h'.imp_left (isNone_of_kept hk01), (hh.2.2 i hi).2.1, fun hs ↦ hno i hi (stack_ours h hs)⟩⟩,
      fun i hi ↦ by rw [hd4]; exact hs23 _ fun h' ↦ hno i hi (h'.elim (fun h' ↦ tables_ours h (word_tables h h'))
        fun h' ↦ hVO _ (hmS _ h'))⟩
  have keepT : ∀ q, InRange (addrOf gPowTablesLabel) 48 q → st4.data.dmem.get? q = m2.dmem.get? q := fun q hq ↦ by
    rw [hd4]
    refine hs23 _ fun h' ↦ ?_
    rcases h' with h' | h'
    · rw [word_iff h] at h'; rw [Sym.inRange_iff (by omega)] at hq; omega
    · rw [scratch_iff (by rw [a.rsp, hB, hgf, hof]; omega), a.rsp, hB, hgf, hof] at h'
      have := tables_off h (show InRange (addrOf gPowTablesLabel) 56 q by unfold InRange at hq ⊢; omega)
      rw [Sym.inRange_iff (by omega)] at hq
      omega
  have mvT : ∀ o v, o + 8 ≤ 48 → UsizeAt m2.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 o) v →
      UsizeAt st4.data.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 o) v := fun o v ho hu ↦
    UsizeAt.of_eq hu fun i hi ↦ keepT _ (by rw [addr_add]; exact ProverAsm.Commit.X64.OnceInit.inRange_add (by omega) (by omega))
  obtain ⟨hc1, hp1, hl1, hle1, hks1⟩ := hv1
  obtain ⟨hc2, hp2, hl2, hle2, hks2⟩ := hv2
  have u0 : UsizeAt st4.data.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 0) cap1 :=
    mvT 0 _ (by omega) (by rw [BitVec.add_zero]; exact hc1)
  have u8 := mvT 8 _ (by omega) hp1
  have u24 := mvT 24 _ (by omega) hc2
  have u32 : UsizeAt st4.data.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 32) p2.toNat :=
    mvT 32 _ (by omega) (by rw [off, off, addr_add] at hp2; exact hp2)
  have u16 := mvT 16 _ (by omega) hl1
  have u40 : UsizeAt st4.data.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 40)
      (powersFrom 1 (g ^ 2 ^ 16) (2 ^ 16)).length :=
    mvT 40 _ (by omega) (by rw [off, off, addr_add] at hl2; exact hl2)
  rw [ProverAsm.Layout.X64.GPowInit.FromIter.powersFrom_length] at u16 u40 hle1 hle2
  have hw0' : wordOf st4.data.dmem (addrOf gPowTablesLabel + 48#64) 4 = 0 := by rw [hd4]; exact hw0.2
  have hgb : gPowBlocks st4.data.dmem = [(p1, 8 * cap1), (p2, 8 * cap2)] := by
    simp only [gPowBlocks]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (show TablesBuilt st4.data.dmem from hw0'))]
    show [(BitVec.ofNat 64 (wordOf st4.data.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 8) 8),
        8 * wordOf st4.data.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 0) 8),
      (BitVec.ofNat 64 (wordOf st4.data.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 32) 8),
        8 * wordOf st4.data.dmem (addrOf gPowTablesLabel + BitVec.ofNat 64 24) 8)] = _
    rw [wordOf_usize u0, wordOf_usize u8, wordOf_usize u24, wordOf_usize u32, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨hH1, hK1⟩ := hlift _ _ hh1
  obtain ⟨hH2, hK2⟩ := hlift _ _ hh2
  refine ⟨?_, ?_, σ2, by rw [hdf4, hdf3], Closure.rtPost_of (fun r hr ↦ (hsv34.1 r hr).trans ((hsv23.1 r hr).trans
      (a.saved.1 r hr))) f4 fun _ h ↦ h, fun b hb ↦ by rw [hlive]; exact .tail _ (.tail _ hb),
    ⟨fun b hb hn ↦ ?_, fun _ b hb ↦ ?_⟩, ⟨fun i hi ↦ ?_, fun i hi ↦ by rw [hd4]; exact hk03 _ (h.2.2.2.1.2.1 i hi),
      h.2.2.2.1.2.2.1, h.2.2.2.1.2.2.2.1, .inr ⟨by rw [hd4]; exact hw0, fun k hk ↦ ?_⟩⟩, by rw [hd4]; exact hw0,
    fun q hq h0 ↦ by rw [hd4]; exact hhk q hq h0⟩
  · -- the return address
    rw [hpc4]
    refine load_ret (F := 48) (rest := []) (StackOk.mono h.1.1 (by rw [hS]; omega)) fun i hi ↦ ?_
    have hq : (rspOf m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + i := toNat_add_of_lt (by omega)
    have hO := stack_num h (p := rspOf m0 + BitVec.ofNat 64 i) (by omega) (by omega)
    refine fAll.2.2.2.1 _ fun h' ↦ ?_
    rcases h' with h' | (h' | h') | h' | h'
    · exact hO.2 h'
    · have := hsrN _ h'; omega
    · have := tables_off h h'; omega
    · exact h'
    · exact not_isNone_of_isSome hO.1 h'
  · show st4.data.regs.get64 .rsp = _
    rw [hm4.regs .rsp _ q3_rsp]
    exact frame_rsp (m := st3.data) (rest := []) 48 8
  · -- the blocks newly live: the closure's two
    rw [hlive] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨by rw [hgb]; simp, hH2, by rw [hlive]; exact .head _, hn2⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨by rw [hgb]; simp, hH1, by rw [hlive]; exact .tail _ (.head _), hn1⟩
    · exact absurd hb hn
  · rw [hgb] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hn1
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hn2
    · cases hb
  · exact not_own f4 (tables_ours h (inRange_add hi (by omega))).1 (tables_ours h (inRange_add hi (by omega))).2
  · match k, hk with
    | 0, _ =>
      refine ⟨p1, cap1, u0, u8, u16, hle1, by rw [hlive]; exact .tail _ (.head _), ?_⟩
      rw [← powers0]
      exact ProverAsm.Layout.X64.GPowInit.FromIter.KsAt.move hks1 hks1.1 fun i hi ↦ hK1 i (by
        rw [ProverAsm.Layout.X64.GPowInit.FromIter.powersFrom_length] at hi; omega)
    | 1, _ =>
      refine ⟨p2, cap2, u24, u32, u40, hle2, by rw [hlive]; exact .head _, ?_⟩
      rw [← powers1]
      exact ProverAsm.Layout.X64.GPowInit.FromIter.KsAt.move hks2 hks2.1 fun i hi ↦ hK2 i (by
        rw [ProverAsm.Layout.X64.GPowInit.FromIter.powersFrom_length] at hi; omega)

end Back

/-! ### The entry -/

section Entry

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat}

/-- The entry's environment: region 0 the frame, 1 `TABLES`. -/
abbrev env0 [Kraken.Labels] (k : Nat) (m0 : MachineData) : Env :=
  Env.ofMachine m0 [(stackBelow m0 48, 56), (addrOf gPowTablesLabel, 56)] (fun _ ↦ 0)
    (Host.addrOf (k + b2Offset + b2.length)).toBitVec

/-- **`b2`**: the locals written, the call of `Once::call`. -/
theorem at_call {σ : RtState} {m0 : MachineData} (h : GPowInitPre rt (initStack Sc) σ m0) (hwf : (env0 k m0).WF)
    (hm0 : Match (env0 k m0) eS m0) {st2 : MachineState} (hm2 : Match (env0 k m0) q2.out st2.data)
    (hdf2 : st2.data.df = false) : AtCall m0 st2.data := by
  obtain ⟨hrsp2, hrdi2, hrsi2, hrdx2⟩ := q2_regs
  have hb0 : (env0 k m0).regions[0]? = some (stackBelow m0 48, 56) := rfl
  have hT := (nums h).1
  have hB := base_toNat h
  refine ⟨?_, ?_, ?_, ?_, hm2.kept hwf, ?_, ?_, ?_, hm0.saved hm2 hwf rfl q2_keeps, hdf2⟩
  · show st2.data.regs.get64 .rsp = _
    rw [hm2.regs .rsp _ hrsp2]
    show (stackBelow m0 48) + BitVec.ofInt 64 0 = _
    rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  · show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ hrdi2]
    exact ProverAsm.Bus.X64.Coarsen.add64 _ _
  · show st2.data.regs.get64 .rsi = _
    rw [hm2.regs .rsi _ hrsi2]
    show (stackBelow m0 48) + BitVec.ofInt 64 24 = _
    rw [show BitVec.ofInt 64 24 = 24#64 by decide]
  · show st2.data.regs.get64 .rdx = _
    rw [hm2.regs .rdx _ hrdx2]; rfl
  · intro q hq
    refine hm2.get?_mem0 hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [q2_mem] at hw'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    have hwr : w.r = 0 ∧ w.off + w.n ≤ 48 := by rcases hw' with rfl | rfl | rfl | rfl <;> simp
    rw [hwr.1, hb0] at hbs
    cases hbs
    rw [Sym.inRange_iff (by omega), hB]
    omega
  · have := usize_leaf hm2 hb0 (off := 24) (v := .ptr 0 32) (by omega) (by rw [q2_mem]; decide)
    rwa [show (Sym.ptr 0 32).eval (env0 k m0) = off (stackBelow m0 48) 32 by
      show (stackBelow m0 48) + BitVec.ofInt 64 32 = _; rw [show BitVec.ofInt 64 32 = 32#64 by decide]] at this
  · exact usize_leaf hm2 hb0 (off := 32) (v := .label gPowTablesLabel) (by omega) (by rw [q2_mem]; decide)

/-- **`OnceLock::initialize` for `TABLES` meets `GPowInitSpec`**, from `Once::call`'s contract and the closure's, at
the stack the closure, `Once::call` and `initialize`'s 48 bytes take. -/
theorem gpow_init_spec (hp : Placed code k) (hdk : DfKept) (honce : OnceCallSpec rt (Sc + gFrame))
    (hcl : GClosureSpec rt Sc) : GPowInitSpec rt (initStack Sc) := by
  intro σ m0 h
  obtain ⟨hT, htop, hTnw, hToff, hVnw, hVoff⟩ := nums h
  have hB := base_toNat h
  have hS : initStack Sc = Sc + 288 := rfl
  have hwf : (env0 k m0).WF := by
    refine Env.wf_of ⟨⟨?_, ?_⟩, ⟨h.2.2.2.1.2.1, hTnw⟩, trivial⟩
      (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · show Mapped m0.dmem (stackBelow m0 48) 56
      exact fun i hi ↦ (stack_num h (by rw [toNat_add_of_lt (by omega), hB]; omega)
        (by rw [toNat_add_of_lt (by omega), hB]; omega)).1
    · show (stackBelow m0 48).toNat + 56 ≤ 2 ^ 64; omega
    · rw [List.mem_singleton] at he; subst he
      show (stackBelow m0 48).toNat + 56 ≤ (addrOf gPowTablesLabel).toNat ∨
        (addrOf gPowTablesLabel).toNat + 56 ≤ (stackBelow m0 48).toNat
      omega
  have hm0 : Match (env0 k m0) eS m0 := by
    refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show rspOf m0 = (stackBelow m0 48) + BitVec.ofInt 64 48
    rw [show BitVec.ofInt 64 48 = 48#64 by decide]
    exact (BitVec.sub_add_cancel _ _).symm
  -- `b0`: the test of the word
  rw [show gPowInitializeLabel = entryLabel from rfl, hp.label entry_at, entry_eq]
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine df_then hdk (exec_then (R := fun st ↦ Match (env0 k m0) q0.out st.data ∧
      PcOk (env0 k m0) q0.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 q0.run hwf
    (fun _ h ↦ by rw [q0_exit] at h; cases h) hm0 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st1 ⟨hm1, hpc1⟩ hdf1 ↦ ?_
  rw [q0_exit] at hpc1
  simp only [PcOk] at hpc1
  obtain ⟨v, hw, hv⟩ := word_cases h.2.2.2.1.2
  rw [wordNe_eval (env := env0 k m0) (v := v) (by exact hw) hv] at hpc1
  rcases hv with rfl | rfl
  · -- built: `b1` returns
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [Nat.add_assoc, b0_next] at hpc1
    have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine df_then hdk (exec_at (R := fun st ↦ Match (env0 k m0) q1.out st.data ∧
        PcOk (env0 k m0) q1.exit (Host.addrOf (k + b1Offset + b1.length)) st) hk1 q1.run hwf
      (fun _ h ↦ by rw [q1_exit] at h; cases h) hpc1 hm1 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ .done _ (.inl ?_)
    rw [q1_exit] at hpc2
    simp only [PcOk] at hpc2
    have hd2 : st2.data.dmem = m0.dmem := hm2.dmem_eq hwf q1_mem
    have hsv : Saved m0 st2.data := hm0.saved hm2 hwf rfl q1_keeps
    refine ⟨?_, ?_, σ, by rw [hdf2, hdf1]; exact h.2.1,
      RtPost.of_frame hsv.1 ((Frame.refl (W := fun _ ↦ False) h.1).congr hd2) (fun _ h ↦ h.elim),
      fun _ h ↦ h, ⟨fun b hb hn ↦ absurd hb hn, fun hne ↦ absurd hw.2 hne⟩, by rw [hd2]; exact h.2.2.2.1,
      by rw [hd2]; exact hw, fun q _ h0 ↦ by rw [hd2]; exact h0⟩
    · rw [hpc2]
      exact load_ret (F := 48) (rest := [(addrOf gPowTablesLabel, 56)])
        (StackOk.mono h.1.1 (by rw [hS]; omega)) fun _ _ ↦ rfl
    · show st2.data.regs.get64 .rsp = _
      rw [hm2.regs .rsp _ q1_rsp]
      exact frame_rsp (m := m0) (rest := [(addrOf gPowTablesLabel, 56)]) 48 8
  · -- not built: `b2` calls `Once::call`
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, decide_true, ↓reduceIte] at hpc1
    rw [hp.label label_1_at, label_1_eq] at hpc1
    have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine df_then hdk (exec_at (R := fun st ↦ Match (env0 k m0) q2.out st.data ∧
        PcOk (env0 k m0) q2.exit (Host.addrOf (k + b2Offset + b2.length)) st) hk2 q2.run hwf
      (fun _ _ ↦ rfl) hpc1 hm1 fun st h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
    rw [q2_exit] at hpc2
    simp only [PcOk] at hpc2
    have a := at_call h hwf hm0 hm2 (by rw [hdf2, hdf1]; exact h.2.1)
    have hcb : ∀ m, m = st2.data → SpecOrStop (Kraken.label! gPowInitLabel)
        (OnceCallback rt (Sc + gFrame) σ m)
        (fun m1 m2 ↦ OnceReturn m m1 m2 ∧
          GClosurePost rt Sc σ (off (stackBelow m0 48) 32) (addrOf gPowTablesLabel) m1 m2) := by
      rintro m rfl m1 hcb1
      exact (hcl σ _ _ m1 (closure_pre h a hcb1)).mono fun st h' ↦
        h'.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, closure_ret h a hcb1 h3, h3⟩) id
    -- `Once::call`'s precondition
    have hrsp2N : (rspOf st2.data).toNat = (rspOf m0).toNat - 48 := by rw [a.rsp, hB]
    have hpreO : RtPre rt (Sc + gFrame + onceFrame) σ st2.data := RtPre.of_push (j := 48) h.1 a.rsp a.kept a.same
    have h16 : (rspOf st2.data).toNat % 16 = 8 := by have := h.2.2.1; rw [hrsp2N]; omega
    have hw3 : WordAt st2.data.dmem (reg st2.data .rdi) 4 3 := by
      rw [a.rdi]
      exact hw.of_agree fun i hi ↦ a.same _ fun hin ↦ by
        have hq : (addrOf gPowTablesLabel + 48#64 + BitVec.ofNat 64 i).toNat = (addrOf gPowTablesLabel).toNat + 48 + i := by
          rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by omega)]; omega), toNat_add_of_lt (by omega)]
        rw [Sym.inRange_iff (by omega), hB, hq] at hin; omega
    have hnwW : NoWrap (reg st2.data .rdi) 4 := by
      rw [a.rdi]; unfold NoWrap; rw [toNat_add_of_lt (by omega)]; omega
    have hwOff : ∀ p, InRange (reg st2.data .rdi) 4 p →
        ¬ σ.own p ∧ ¬ scratchRet st2.data (Sc + gFrame + onceFrame) p := fun p hp' ↦ by
      rw [a.rdi] at hp'
      refine ⟨(tables_ours h (word_tables h hp')).2, fun hs ↦ ?_⟩
      have hso : Sc + gFrame + onceFrame = Sc + 240 := rfl
      rw [scratchRet_iff (by rw [hrsp2N, hso]; omega) (by rw [hrsp2N]; omega), hrsp2N, hso] at hs
      have := tables_off h (word_tables h hp')
      omega
    have hgotW : GotApart (reg st2.data .rdi) 4 := by
      rw [a.rdi]
      exact fun l hl i hi hin ↦ h.2.2.2.2.2.1 l hl i hi (word_tables h hin)
    have hvt2 : WordAt st2.data.dmem (reg st2.data .rdx + 32#64) 8 (Kraken.label! gPowInitLabel).toBitVec.toNat := by
      rw [a.rdx]
      exact h.2.2.2.2.2.2.1.1.of_agree fun i hi ↦ a.same _ fun hin ↦ by
        rw [Sym.inRange_iff (by omega), hB, toNat_add_of_lt (by omega)] at hin
        omega
    have hvnw : NoWrap (reg st2.data .rdx + 32#64) 8 := by rw [a.rdx]; exact h.2.2.2.2.2.2.2.1.1
    -- `Once::call`
    refine eventually_at hpc2.1 (Eventually.bind (honce σ (Kraken.label! gPowInitLabel)
      (fun m ↦ m = st2.data)
      (fun _ m1 m2 ↦ GClosurePost rt Sc σ (off (stackBelow m0 48) 32) (addrOf gPowTablesLabel) m1 m2) hcb
      st2.data ⟨rfl, hpreO, a.df, h16, .inl hw3, hnwW, hwOff, hgotW, hvt2, hvnw⟩) fun st3 h3 ↦ ?_)
    rcases h3 with ⟨hpc3, hrsp3, hsv23, hdf3, hpost3, -, hhk3⟩ | hstop
    · obtain ⟨m1, m2, hcb1, -, hpost, hk23, hw0, hs23⟩ := hpost3 hw3
      exact back_step hp hdk h a (by rw [hpc3, hpc2.2, Nat.add_assoc, b2_next]) hrsp3 hsv23 hdf3 hcb1 hpost hk23
        hw0 hs23 ((FromIter.hole_walk hm2 hwf.toWFRo rfl).trans hhk3)
    · exact .done _ (.inr hstop)

end Entry

end

end ProverAsm.Layout.X64.GPowInit.Init
