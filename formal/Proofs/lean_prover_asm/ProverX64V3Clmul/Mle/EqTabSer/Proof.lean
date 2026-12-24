module

public import ProverX64V3Clmul.Mle.EqTabSer.Contract
public import ProverX64V3Clmul.Mle.EqTabSer.Exec
public import ProverX64V3Clmul.Mle.FillDbl.Proof
public import ProverX64V3Clmul.Field.Powers.Facts

/-!
# `eq_table_serial` on x86-64

**`eq_table_serial_spec`**: rustc's `primitives::multilinear::eq_table_serial`, placed anywhere in
the program, with `malloc`'s and `fill_eq_doubling`'s contracts, meets its contract (`TabPre`,
`TabPost`) or stops.

The run: `wEntry` (the pushes, then `malloc(24 · 2^n)` from `m1`, RSP the frame's base `F`, 64
below the entry's), `malloc` (`MallocSpec`) to `m2`, `wAlloc` (`fill_eq_doubling(r, n, buf, 2^n)`
from `m3`), `fill_eq_doubling` (`FillDbl.fill_eq_doubling_spec`) to `m4`, `wExit` (the `Vec`'s
stores, the pops, `ret`). Memory between the states: `m1` is `m0` but the frame's 64 bytes; `m2`
is `m1` but the runtime's memory, `malloc`'s stack and the unmapped bytes; `m3` is `m2` but the
return slot; `m4` is `m3` but the buffer and `fill_eq_doubling`'s 152 bytes of stack.
-/

namespace ProverX64V3Clmul.Mle.EqTabSer

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
  ProverX64V3Clmul.Field.MultilinearEqTableSerial
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord load_of_wordAt' ofNat_toNat_eq)
open ProverX64V3Clmul.Mle.FillDbl (FillDblPre FillDblPost oneConst spill32 spill16 eAt_of_agree
  wordAt_of_find not_inRange_of_apart)
open ProverX64V3Clmul.Calib (frameEnv frame_noWrap load_ret stackBelow_toNat)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Field.Powers (apart_of_ne handed_ne)

public section

/-! ## Addresses -/

/-- The address `i` bytes above `a`, in a range that does not wrap. -/
theorem toNat_add {a : BitVec 64} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i :=
  toNat_add_ofNat a i h

/-- Byte `i` of the `n` bytes from `a` is in them. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (hnw : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  rw [inRange_iff hnw, toNat_add (by omega)]
  omega

/-- **Ranges apart byte by byte**: the `n'` bytes from `b`, none in the `n` bytes from `a`. -/
theorem apart_of_out {a b : BitVec 64} {n n' : Nat} (hn : 0 < n) (hn' : 0 < n') (ha : NoWrap a n)
    (h : ∀ j < n', ¬ InRange a n (b + BitVec.ofNat 64 j)) : Apart a n b n' :=
  apart_of_ne hn hn' ha fun _ hi j hj he ↦ h j hj (he ▸ inRange_add ha hi)

end

/-! ## The entry's geometry -/

@[expose] public section

/-- The frame's base: 64 below the entry's RSP. -/
abbrev fBase (m0 : MachineData) : BitVec 64 := stackBelow m0 frameSize

/-- The stack's base: `S + 64` below the entry's RSP. -/
abbrev sBase (S : Nat) (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 (S + frameSize)

end

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {r : List E} {m0 : MachineData}

theorem TabPre.geo (h : TabPre rt S σ r m0) :
    S + 64 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧
      (fBase m0).toNat = (rspOf m0).toNat - 64 ∧
      (sBase S m0).toNat = (rspOf m0).toNat - (S + 64) := by
  obtain ⟨⟨h1, h2, -⟩, -⟩ := h.rt
  refine ⟨h1, h2, stackBelow_toNat (by unfold frameSize at *; omega), ?_⟩
  rw [sBase, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m0).isLt
  unfold frameSize at *
  omega

/-- The stack the call gives is data memory. -/
theorem TabPre.stack_mapped (h : TabPre rt S σ r m0) :
    Mapped m0.dmem (sBase S m0) (S + 64 + 8) :=
  h.rt.1.2.2

/-- A byte of the stack the call gives is not the runtime's. -/
theorem TabPre.stack_own (h : TabPre rt S σ r m0) {p : BitVec 64}
    (hp : InRange (sBase S m0) (S + 64 + 8) p) : ¬ σ.own p :=
  h.rt.2.2.2.1 p hp

/-- In the stack, by `toNat`. -/
theorem TabPre.inStack (h : TabPre rt S σ r m0) {p : BitVec 64} :
    InRange (sBase S m0) (S + 64 + 8) p ↔
      (rspOf m0).toNat - (S + 64) ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨h1, h2, -, h4⟩ := h.geo
  rw [inRange_iff (by rw [h4]; omega), h4]
  omega

/-- An area is apart from every byte of the stack. -/
theorem Area.not_stack {a : BitVec 64} {n : Nat} (ha : Area S σ m0 a n) (h : TabPre rt S σ r m0)
    {i : Nat} (hi : i < n) {p : BitVec 64} (hp : p = a + BitVec.ofNat 64 i) :
    ¬ InRange (sBase S m0) (S + 64 + 8) p := by
  obtain ⟨-, hnw, hap, -⟩ := ha
  obtain ⟨h1, h2, -, h4⟩ := h.geo
  subst hp
  unfold NoWrap at hnw
  refine not_inRange_of_apart (Or.symm hap) (by unfold NoWrap; rw [h4]; omega) ?_
  rw [toNat_add (by omega)]
  omega

end

public section

/-! ## Addresses by `toNat` -/

theorem toNat_sub_of {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) :
    (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := a.isLt
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

/-- Two addresses with the same `toNat`. -/
theorem addr_eq {a b : BitVec 64} {i j : Nat} (h : a.toNat + i = b.toNat + j)
    (ha : a.toNat + i < 2 ^ 64) (hb : b.toNat + j < 2 ^ 64) :
    a + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add ha, toNat_add hb, h]

/-- Bytes inside mapped bytes are mapped. -/
theorem Mapped.sub {d : DataMem} {a b : BitVec 64} {n m : Nat} (h : Mapped d a n)
    (hab : a.toNat ≤ b.toNat) (hbn : b.toNat + m ≤ a.toNat + n) (hnw : a.toNat + n ≤ 2 ^ 64) :
    Mapped d b m := fun i hi ↦ by
  rw [addr_eq (a := b) (b := a) (i := i) (j := b.toNat - a.toNat + i) (by omega) (by omega)
    (by omega)]
  exact h _ (by omega)

theorem Mapped.of_kept {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n)
    (hk : Kept d d') : Mapped d' a n := fun i hi ↦ hk _ (h i hi)

/-- An address in a range is one of its bytes. -/
theorem eq_add_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    ∃ j < n, p = a + BitVec.ofNat 64 j :=
  ⟨(p - a).toNat, h, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-! ## Values -/

theorem nS_eval [Kraken.Labels] {env : Env} {n : Nat} (h : env.regs .rdx = BitVec.ofNat 64 n)
    (hn : n < 64) : nS.eval env = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [nS, Sym.eval, BinOp.apply, UnOp.apply, ext, low, h, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end

/-! ## A call of a stop entry -/

public section

variable [Host] {k : Nat}

/-- **A walk to a call of a stop entry** ends at the stop. -/
theorem stop_of_walk (hp : Placed code k) {i j : Nat} {l : Label} {S' : SState}
    (hw : run code (jumpTable code) [] i stopS = some [⟨[], S', .call l j⟩])
    (hl : l ∈ stopEntries) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hmap : Mapped st.data.dmem (reg st.data .rsp - 8#64) 8)
    (hnw : NoWrap (reg st.data .rsp - 8#64) 8) {R : MachineState → Prop}
    (hR : ∀ st, AtStop st → R st) : Eventually (step1 Host.exe) R st := by
  let env : Env := Env.ofMachine st.data [(reg st.data .rsp - 8#64, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨hmap, hnw⟩, trivial⟩ fun q q' _ _ _ _ _ hne h1 h2 ↦ by
    have := (List.getElem?_eq_some_iff.mp h1).1
    have := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
    omega
  have hm : Match env stopS st.data :=
    match_ofMachine (m := st.data) (regions := [(reg st.data .rsp - 8#64, 8)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + j)).toBitVec) (sregions := [8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by
        show reg st.data .rsp = reg st.data .rsp - 8#64 + BitVec.ofInt 64 8
        rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel], trivial⟩
      trivial trivial trivial
  exact walk_then hp hw hwf (by simp [AllOf, Stop.RetOk, env]) hpc hm
    ⟨fun st' h ↦ .done _ (hR _ (h.2.2.call_stop fun st hpc ↦ ⟨l, hl, hpc⟩)), trivial⟩

end

/-! ## The function -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState}

/-- **`eq_table_serial` meets its contract**, or stops. -/
theorem eq_table_serial_spec (hp : Placed code k) {kf : Nat}
    (hpF : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kf)
    (hmal : MallocSpec rt S) (r : List E) :
    SpecOrStop (Kraken.label! entryLabel) (TabPre rt S σ r) (TabPost rt S σ r) := by
  intro m0 hpre
  rw [hp.label entry_at, show entryOffset = 0 from rfl]
  obtain ⟨hR, hR8, hF, hB⟩ := hpre.geo
  obtain ⟨-, hinv, hlive, -, hgot, hgoff⟩ := hpre.rt
  have hS := hpre.hS
  have hn := hpre.len
  set R := (rspOf m0).toNat with hRdef
  set F := fBase m0 with hFdef
  have hB' : (rspOf m0 - BitVec.ofNat 64 (S + frameSize)).toNat = R - (S + 64) := hB
  have hFS : (F - BitVec.ofNat 64 S).toNat = R - 64 - S := by rw [toNat_sub_of (by omega), hF]
  -- The stack, by `toNat`.
  have hstk : ∀ p, R - (S + 64) ≤ p.toNat → p.toNat < R + 8 → ¬ σ.own p ∧
      InRange (sBase S m0) (S + 64 + 8) p := fun p h1 h2 ↦
    have := hpre.inStack.mpr ⟨h1, h2⟩; ⟨hpre.stack_own this, this⟩
  have hFnw : NoWrap F 72 := by unfold NoWrap; omega
  have hFin : ∀ {p n}, n ≤ 72 → InRange F n p → R - 64 ≤ p.toNat ∧ p.toNat < R - 64 + n :=
    fun {p n} hn h ↦ by
      have := (inRange_iff (show F.toNat + n ≤ 2 ^ 64 by omega)).mp h
      omega
  have hFmap : Mapped m0.dmem F 72 := Mapped.sub hpre.stack_mapped (by omega) (by omega) (by omega)
  -- `malloc`'s GOT slot.
  obtain ⟨hGw, hGnw, hGown⟩ := hgot.1 "malloc" (by simp [runtimeSyms])
  have hGout :
      ∀ i < 8, ¬ InRange (sBase S m0) (S + 64 + 8) (gotAddr "malloc" + BitVec.ofNat 64 i) :=
    hgoff "malloc" (by simp [runtimeSyms])
  -- The entry's walk.
  let env0 : Env := { Env.ofMachine m0 [(F, 72), (gotAddr "malloc", 8)] (fun _ ↦ 0)
    (Host.addrOf (k + 21)).toBitVec with roRegions := [1] }
  have hwf0 : env0.WFRo := by
    refine Env.wf_of_ro ⟨⟨hFmap, hFnw⟩, ⟨hGw.1, hGnw⟩, trivial⟩ fun q q' b b' n n' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env0, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env0, List.mem_singleton] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env0, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    refine apart_of_out (by omega) (by omega) hFnw fun j hj hin ↦ hGout j hj ?_
    have := hFin le_rfl hin
    exact (hstk _ (by omega) (by omega)).2
  have hm0 : Match env0 entryS m0 := by
    have h0 := match_ofMachine_ro (m := m0) (regions := [(F, 72), (gotAddr "malloc", 8)])
      (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + 21)).toBitVec) (ro := [1])
      (sregions := [72, 8]) (known := [(.rsp, .ptr 0 64)]) (labels := []) (bounds := [])
      (aliases := [(.label "malloc@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by
        show reg m0 .rsp = F + BitVec.ofInt 64 64
        rw [show BitVec.ofInt 64 64 = BitVec.ofNat 64 64 from rfl]
        exact (BitVec.sub_add_cancel _ _).symm, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "malloc") fun i hi ↦ ?_
    rw [show env0.mem0 = m0.dmem from rfl, show env0.base 1 = gotAddr "malloc" from rfl,
      Nat.zero_add, hGw.byte hi]
    rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
  refine walk_then hp wEntry hwf0 (by simp [AllOf, Stop.RetOk, env0]) rfl hm0
    ⟨fun st1 h ↦ ?_, fun st1 h ↦ ?_, trivial⟩
  rotate_left
  · -- `n & 63 ≥ 59`: `capacity_overflow`.
    obtain ⟨hm1, -, hpc1⟩ := h
    have hsp : reg st1.data .rsp = F + 8#64 := hm1.regs _ _ entryCap
    refine stop_of_walk hp wCap (by simp [stopEntries]) hpc1 ?_ ?_ fun st h ↦ .inr h
    · rw [hsp, BitVec.add_sub_cancel]
      exact Mapped.of_kept (Mapped.sub hFmap le_rfl (by omega) (by omega)) (hm1.kept_ro hwf0)
    · rw [hsp, BitVec.add_sub_cancel]; unfold NoWrap; omega
  -- `malloc(24 · 2^n)` from `m1`, RSP the frame's base.
  obtain ⟨hm1, hc1, hpc1⟩ := h
  obtain ⟨hmem1, hsp1, hdi1, hbx1, hbp1, h141, h151⟩ := entryMalloc
  set m1 := st1.data with hm1def
  have hnS : nS.eval env0 = BitVec.ofNat 64 r.length := nS_eval hpre.rdx hn
  have hn59 : r.length < 59 := by
    simp only [CondsOk, AllOf, and_true] at hc1
    change (SBool.cmp .ult .W64 nS (.lit 59)).eval env0 = true at hc1
    simp only [SBool.eval, CmpOp.apply, low_W64, hnS, Sym.eval, BitVec.ult, BitVec.toNat_ofNat,
      decide_eq_true_eq, Width.bits] at hc1
    omega
  have hpow : 2 ^ r.length < 2 ^ 59 := Nat.pow_lt_pow_right (by omega) hn59
  have hrsp1 : rspOf m1 = F := (hm1.regs _ _ hsp1).trans (BitVec.add_zero _)
  have hrdi1 : reg m1 .rdi = BitVec.ofNat 64 (24 * 2 ^ r.length) := by
    refine (hm1.regs _ _ hdi1).trans ?_
    simp only [sizeS, Sym.eval, hnS]
    exact ProverX64V3Clmul.Mle.FillDbl.shl_ofNat (by omega) (by omega)
  have s01 : ∀ p, ¬ InRange F 64 p → m1.dmem.get? p = m0.dmem.get? p := fun p hp ↦
    hm1.get?_mem0_ro hwf0 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp (by
      rw [hmem1] at hw
      obtain ⟨hr, hwn⟩ := entryWrites_in w hw
      rw [hr] at hb
      simp only [env0, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [inRange_iff (by omega)]
      omega)
  have k01 : Kept m0.dmem m1.dmem := hm1.kept_ro hwf0
  have hdf1 : m1.df = false := hm1.df.trans hpre.df
  -- `malloc`'s stack is the entry's.
  have hscr1 : ∀ p, InRange (rspOf m1 - BitVec.ofNat 64 S) (S + 8) p →
      R - (S + 64) ≤ p.toNat ∧ p.toNat < R - 56 := fun p h ↦ by
    rw [hrsp1, inRange_iff (by omega), hFS] at h
    omega
  have hpre1 : RtPre rt S σ m1 ∧ m1.df = false := by
    refine ⟨⟨⟨by rw [hrsp1]; omega, by rw [hrsp1]; omega, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, hdf1⟩
    · rw [hrsp1]
      exact Mapped.of_kept (Mapped.sub hpre.stack_mapped (by omega) (by omega) (by omega)) k01
    · refine rt.inv_frame σ _ _ hinv fun p hown ↦ s01 p fun hin ↦ ?_
      have := hFin (by omega) hin
      exact (hstk p (by omega) (by omega)).1 hown
    · exact ⟨hlive.1, hlive.2.1, fun b hb ↦ ⟨Mapped.of_kept (hlive.2.2 b hb).1 k01,
        (hlive.2.2 b hb).2⟩⟩
    · intro p hp
      have := hscr1 p hp
      exact (hstk p (by omega) (by omega)).1
    · refine ⟨fun l hl ↦ ⟨(hgot.1 l hl).1.of_agree fun i hi ↦ s01 _ fun hin ↦ ?_,
        (hgot.1 l hl).2⟩, hgot.2⟩
      have := hFin (by omega) hin
      exact hgoff l hl i hi (hstk _ (by omega) (by omega)).2
    · intro l hl i hi hin
      have := hscr1 _ hin
      exact hgoff l hl i hi (hstk _ (by omega) (by omega)).2
  have hpos1 : 0 < (reg m1 .rdi).toNat := by
    rw [hrdi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  refine call_leaf hpc1 (hmal σ) ⟨hpre1.1, hpos1, hpre1.2⟩ fun st2 hpc2 hrsp2 ⟨⟨σ', hal⟩, hdf2⟩ ↦ ?_
  -- Back from `malloc` in `m2`.
  set m2 := st2.data with hm2def
  obtain ⟨⟨hsv12, k12⟩, -, -, s12, -, -⟩ := hal.1
  have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], calleeSaved q = true := by decide
  have hreg12 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m2 q = reg m1 q :=
    fun q hq ↦ hsv12 q (hcs q hq)
  have hmapped1 : ∀ p, (m0.dmem.get? p).isSome → (m1.dmem.get? p).isSome := k01
  /- A byte the runtime does not own and off `malloc`'s stack, mapped at the entry: as at the
  entry in `m2` if off the frame. -/
  have c02 : ∀ p, ¬ InRange F 64 p → ¬ σ.own p → ¬ (R - (S + 64) ≤ p.toNat ∧ p.toNat < R - 64) →
      (m0.dmem.get? p).isSome → m2.dmem.get? p = m0.dmem.get? p := fun p hF hown hs hmap ↦ by
    rw [← s01 p hF]
    refine s12 p fun h ↦ ?_
    rcases h with h | h | h | h
    · exact hown h
    · unfold scratch at h
      rw [hrsp1, inRange_iff (show (F - BitVec.ofNat 64 S).toNat + S ≤ 2 ^ 64 by omega), hFS] at h
      exact hs ⟨by omega, by omega⟩
    · exact h
    · rw [Option.isNone_iff_eq_none] at h
      have := hmapped1 p hmap
      rw [h] at this
      exact absurd this (by decide)
  have hrsp2' : reg m2 .rsp = F + 8#64 := by rw [show reg m2 .rsp = rspOf m2 from rfl, hrsp2, hrsp1]
  have k02 : Kept m0.dmem m2.dmem := fun p h ↦ k12 p (k01 p h)
  -- The second walk.
  let env2 : Env := Env.ofMachine m2 [(F, 72)] (fun _ ↦ 0) (Host.addrOf (k + 31)).toBitVec
  have hwf2 : env2.WFRo := Env.wf_of_ro ⟨⟨Mapped.of_kept hFmap k02, hFnw⟩, trivial⟩
    fun q q' _ _ _ _ _ hne h1 h2 ↦ by
      have := (List.getElem?_eq_some_iff.mp h1).1
      have := (List.getElem?_eq_some_iff.mp h2).1
      simp only [env2, Env.ofMachine, List.length_cons, List.length_nil] at *
      omega
  have hm2 : Match env2 allocS m2 :=
    match_ofMachine (m := m2) (regions := [(F, 72)]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + 31)).toBitVec) (sregions := [72]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, trivial⟩
      ⟨by show reg m2 .rsp = F + BitVec.ofInt 64 8; rw [hrsp2']; rfl, trivial⟩
      trivial trivial trivial
  refine walk_then hp wAlloc hwf2 (by simp [AllOf, Stop.RetOk, env2]) hpc2 hm2
    ⟨fun st h ↦ ?_, fun st3 h ↦ ?_, trivial⟩
  · -- `malloc` failed: `handle_error`.
    obtain ⟨hm3, -, hpc3⟩ := h
    have hsp : reg st.data .rsp = F + 8#64 := hm3.regs _ _ allocErr
    refine stop_of_walk hp wErr (by simp [stopEntries]) hpc3 ?_ ?_ fun st h ↦ .inr h
    · rw [hsp, BitVec.add_sub_cancel]
      exact Mapped.of_kept (Mapped.of_kept (Mapped.sub hFmap le_rfl (by omega) (by omega)) k02)
        (hm3.kept_ro hwf2)
    · rw [hsp, BitVec.add_sub_cancel]; unfold NoWrap; omega
  -- `fill_eq_doubling(r, n, buf, 2^n)` from `m3`.
  obtain ⟨hm3, hc3, hpc3⟩ := h
  obtain ⟨hmem3, hsp3, hdi3, hsi3, hdx3, hcx3, h123, h133, hkeep3⟩ := allocFill
  set m3 := st3.data with hm3def
  set buf := reg m2 .rax with hbufdef
  set N := 24 * 2 ^ r.length with hNdef
  have hN : 0 < N := by positivity
  have hbuf0 : buf ≠ 0 := by
    simp only [CondsOk, AllOf, and_true] at hc3
    change (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env2 = false
      at hc3
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      beq_eq_false_iff_ne] at hc3
    exact hc3
  have hN1 : (reg m1 .rdi).toNat = N := by
    rw [hrdi1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal2 := hal.2.1
  rw [hN1] at hal2
  obtain ⟨-, hh, halign, hlive'⟩ := hal2.resolve_left fun h ↦ hbuf0 h.1
  have apartBuf : ∀ (X : BitVec 64) (n : Nat), 0 < n →
      (∀ j < n, (m0.dmem.get? (X + BitVec.ofNat 64 j)).isSome ∧
        ¬ σ.own (X + BitVec.ofNat 64 j)) → Apart buf N X n := fun X n hn h ↦
    apart_of_ne hN hn hh.2.1 fun i hi j hj ↦ handed_ne hh (k01 _ (h j hj).1) (h j hj).2 hi
  have c23 : ∀ p, ¬ InRange F 8 p → m3.dmem.get? p = m2.dmem.get? p := fun p hp ↦
    hm3.get?_mem0_ro hwf2 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp (by
      rw [hmem3, List.mem_singleton] at hw
      subst hw
      simp only [env2, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [inRange_iff (by omega)]
      simp only at h1 h2
      omega)
  have k03 : Kept m0.dmem m3.dmem := fun p h ↦ hm3.kept_ro hwf2 p (k02 p h)
  -- An area's bytes in `m3` are the entry's.
  have areaKeep : ∀ {a : BitVec 64} {n : Nat}, Area S σ m0 a n →
      ∀ i < n, m3.dmem.get? (a + BitVec.ofNat 64 i) = m0.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun {a n} ha i hi ↦ by
      have hns := ha.not_stack hpre hi rfl
      rw [hpre.inStack] at hns
      have hF64 : ¬ InRange F 64 (a + BitVec.ofNat 64 i) := fun h ↦ hns (by
        have := hFin (by omega) h; omega)
      rw [c23 _ fun h ↦ hF64 (by have := hFin (by omega) h; rw [inRange_iff (by omega)]; omega)]
      exact c02 _ hF64 (ha.2.2.2 i hi) (fun h ↦ hns ⟨by omega, by omega⟩) (ha.1 i hi)
  have hregs1 : reg m1 .r15 = reg m0 .rsi ∧ reg m1 .r14 = reg m0 .rdx ∧
      reg m1 .rbx = reg m0 .rdi ∧ reg m1 .rbp = BitVec.ofNat 64 r.length :=
    ⟨hm1.regs _ _ h151, hm1.regs _ _ h141, hm1.regs _ _ hbx1, (hm1.regs _ _ hbp1).trans hnS⟩
  have hshl : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (reg m2 .rbp) =
      BitVec.ofNat 64 (2 ^ r.length) := by
    rw [hreg12 .rbp (by simp), hregs1.2.2.2, ProverX64V3Clmul.Mle.FillDbl.shl_ofNat (by omega)
      (by omega), Nat.one_mul]
  have hrdi3 : reg m3 .rdi = reg m0 .rsi :=
    (hm3.regs _ _ hdi3).trans ((hreg12 .r15 (by simp)).trans hregs1.1)
  have hrdx3 : reg m3 .rdx = buf := hm3.regs _ _ hdx3
  have hrsp3 : rspOf m3 = F := (hm3.regs _ _ hsp3).trans (BitVec.add_zero _)
  have hS3 : (stackBelow m3 152).toNat = R - 216 := by
    show (rspOf m3 - BitVec.ofNat 64 152).toNat = _
    rw [hrsp3, toNat_sub_of (by omega), hF]
    omega
  have hfs : frameSize = 64 := rfl
  have subApart : ∀ {a : BitVec 64} {n : Nat},
      Apart (rspOf m0 - BitVec.ofNat 64 (S + frameSize)) (S + frameSize + 8) a n →
      Apart (stackBelow m3 152) 160 a n := fun {a n} h ↦ by
    unfold Apart at h ⊢
    rw [hB', hfs] at h
    rw [hS3]
    omega
  have stackBytes : ∀ j < 160, (m0.dmem.get? (stackBelow m3 152 + BitVec.ofNat 64 j)).isSome ∧
      ¬ σ.own (stackBelow m3 152 + BitVec.ofNat 64 j) := fun j hj ↦ by
    have ht : (stackBelow m3 152 + BitVec.ofNat 64 j).toNat = R - 216 + j := by
      rw [toNat_add (by omega), hS3]
    refine ⟨?_, (hstk _ (by omega) (by omega)).1⟩
    have := Mapped.sub hpre.stack_mapped (b := stackBelow m3 152) (m := 160) (by omega) (by omega)
      (by omega) j hj
    exact this
  have hfill : FillDblPre r m3 := {
    rAt := fun i hi ↦ by
      rw [hrdi3]
      exact eAt_of_agree (hpre.rAt i hi) fun t ht ↦ by
        rw [ProverX64V3Clmul.Mle.FillDbl.addr_ofNat_add]
        exact areaKeep hpre.rA _ (by omega)
    rsi := (hm3.regs _ _ hsi3).trans ((hreg12 .r14 (by simp)).trans (hregs1.2.1.trans hpre.rdx))
    nwR := hrdi3 ▸ hpre.rA.2.1
    rcx := (hm3.regs _ _ hcx3).trans hshl
    out := by rw [hrdx3]; exact Mapped.of_kept hh.1 (hm3.kept_ro hwf2)
    nwO := by rw [hrdx3]; exact hh.2.1
    one := hpre.one.of_agree fun i hi ↦ areaKeep hpre.oneA i hi
    nwOne := hpre.oneA.2.1
    s32 := hpre.s32.of_agree fun i hi ↦ areaKeep hpre.s32A i hi
    s32A := hpre.s32Al
    nwS32 := hpre.s32A.2.1
    s16 := hpre.s16.of_agree fun i hi ↦ areaKeep hpre.s16A i hi
    s16A := hpre.s16Al
    nwS16 := hpre.s16A.2.1
    stack := ⟨by rw [hrsp3]; omega, by rw [hrsp3]; omega,
      Mapped.of_kept (fun j hj ↦ (stackBytes j hj).1) k03⟩
    apOF := by rw [hrdx3]; exact apartBuf _ 160 (by omega) stackBytes
    apOR := fun hl ↦ by
      rw [hrdx3, hrdi3]
      exact apartBuf _ _ (by omega) fun j hj ↦
        ⟨hpre.rA.1 j hj, hpre.rA.2.2.2 j hj⟩
    apFR := fun _ ↦ hrdi3 ▸ subApart hpre.rA.2.2.1
    apOOne := by
      rw [hrdx3]
      exact apartBuf _ _ (by omega) fun j hj ↦
        ⟨hpre.oneA.1 j hj, hpre.oneA.2.2.2 j hj⟩
    apOS32 := by
      rw [hrdx3]
      exact apartBuf _ _ (by omega) fun j hj ↦
        ⟨hpre.s32A.1 j hj, hpre.s32A.2.2.2 j hj⟩
    apOS16 := by
      rw [hrdx3]
      exact apartBuf _ _ (by omega) fun j hj ↦
        ⟨hpre.s16A.1 j hj, hpre.s16A.2.2.2 j hj⟩
    apFOne := subApart hpre.oneA.2.2.1
    apFS32 := subApart hpre.s32A.2.2.1
    apFS16 := subApart hpre.s16A.2.2.1 }
  refine call_leaf hpc3 (ProverX64V3Clmul.Mle.FillDbl.fill_eq_doubling_spec hpF r) hfill
    fun st4 hpc4 hrsp4 hpost4 ↦ ?_
  -- Back from `fill_eq_doubling` in `m4`.
  set m4 := st4.data with hm4def
  obtain ⟨hvals4, s34, hsv34, k34⟩ := hpost4
  rw [hrdx3] at hvals4 s34
  have hrsp4 : reg m4 .rsp = F + 8#64 := by
    rw [show reg m4 .rsp = rspOf m4 from rfl, hrsp4, hrsp3]
  have hreg34 : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m4 q = reg m3 q :=
    fun q hq ↦ hsv34 q (hcs q hq)
  have hrbx4 : reg m4 .rbx = reg m0 .rdi :=
    (hreg34 .rbx (by simp)).trans ((reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep3
      (by simp)).trans ((hreg12 .rbx (by simp)).trans hregs1.2.2.1))
  have hr124 : reg m4 .r12 = buf := (hreg34 .r12 (by simp)).trans (hm3.regs _ _ h123)
  have hr134 : reg m4 .r13 = BitVec.ofNat 64 (2 ^ r.length) :=
    (hreg34 .r13 (by simp)).trans ((hm3.regs _ _ h133).trans hshl)
  have k04 : Kept m0.dmem m4.dmem := fun p h ↦ k34 p (k03 p h)
  -- The frame above its return slot, from `m1` to `m4`.
  have keep14 : ∀ p, F.toNat + 8 ≤ p.toNat → p.toNat < R + 8 →
      m4.dmem.get? p = m1.dmem.get? p := fun p h1 h2 ↦ by
    have hst := hstk p (by omega) h2
    have hmap1 : (m1.dmem.get? p).isSome := k01 p (by
      have := Mapped.sub hpre.stack_mapped (b := p) (m := 1) (by omega) (by omega) (by omega) 0
        (by omega)
      rwa [BitVec.add_zero] at this)
    rw [s34 p (fun h ↦ h.elim (fun hb ↦ ?_) fun hs ↦ ?_)]
    · rw [c23 p fun h ↦ by rw [inRange_iff (by omega)] at h; omega]
      refine s12 p fun h ↦ ?_
      rcases h with h | h | h | h
      · exact hst.1 h
      · unfold scratch at h
        rw [hrsp1, inRange_iff (show (F - BitVec.ofNat 64 S).toNat + S ≤ 2 ^ 64 by omega),
          hFS] at h
        omega
      · exact h
      · rw [Option.isNone_iff_eq_none] at h
        rw [h] at hmap1
        exact absurd hmap1 (by decide)
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hb
      exact handed_ne hh hmap1 hst.1 hj rfl
    · rw [inRange_iff (show (stackBelow m3 152).toNat + 152 ≤ 2 ^ 64 by rw [hS3]; omega), hS3] at hs
      omega
  -- The exit's walk.
  let env4 : Env := frameEnv m0 m4 64 [(reg m0 .rdi, 24)]
  have hFeq : stackBelow m0 64 = F := rfl
  have hwf4 : env4.WF := by
    refine Env.wf_of ⟨⟨Mapped.of_kept hFmap k04, hFnw⟩, ⟨Mapped.of_kept hpre.out.1 k04,
      hpre.out.2.1⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
    have h := hpre.out.2.2.1
    show Apart F 72 (reg m0 .rdi) 24
    unfold Apart at h ⊢
    rw [hB', hfs] at h
    rw [hF]
    omega
  have hm4 : Match env4 exitS m4 :=
    match_ofMachine (m := m4) (regions := [(F, 72), (reg m0 .rdi, 24)]) (vars := fun _ ↦ 0)
      (ret := 0) (sregions := [72, 24]) (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨by show reg m4 .rsp = F + BitVec.ofInt 64 8; rw [hrsp4]; rfl,
        by
          show reg m4 .rbx = reg m0 .rdi + BitVec.ofInt 64 0
          rw [hrbx4]; exact (BitVec.add_zero _).symm,
        trivial⟩ trivial trivial trivial
  refine walk_then hp wExit hwf4.toWFRo (by simp [AllOf, Stop.RetOk]) hpc4 hm4
    ⟨fun st5 h ↦ ?_, trivial⟩
  obtain ⟨hm5, -, hpc5⟩ := h
  obtain ⟨hmem5, hsp5, hpop⟩ := exitRet
  set m5 := st5.data with hm5def
  have c45 : ∀ p, ¬ InRange (reg m0 .rdi) 24 p → m5.dmem.get? p = m4.dmem.get? p := fun p hp ↦
    hm5.get?_mem0 hwf4 fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hp (by
      rw [hmem5] at hw
      obtain ⟨hr, hwn⟩ := vecWrites_in w hw
      rw [hr] at hb
      simp only [env4, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have := hpre.out.2.1
      unfold NoWrap at this
      rw [inRange_iff (by omega)]
      omega)
  have k05 : Kept m0.dmem m5.dmem := fun p h ↦ hm5.kept hwf4 p (k04 p h)
  have hret : ∀ j < 8, m4.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    have ht : (rspOf m0 + BitVec.ofNat 64 j).toNat = R + j := toNat_add (by omega)
    rw [keep14 _ (by omega) (by omega), s01 _ fun h ↦ by have := hFin (by omega) h; omega]
  have popVal : ∀ j < 6, reg m5 (pushedAt j) = reg m0 (pushedAt j) := fun j hj ↦ by
    refine (hm5.regs _ _ (hpop j hj)).trans ?_
    have hw1 := wordAt_of_find (q := 0) (o := 16 + 8 * j) hm1 rfl (by omega) fun t ht ↦ by
      rw [hmem1]; exact entryWrites_pushed j hj t ht
    have hw4 : WordAt m4.dmem (F + BitVec.ofNat 64 (16 + 8 * j)) 8 (reg m0 (pushedAt j)).toNat :=
      hw1.of_agree fun i hi ↦ by
        have : (F + BitVec.ofNat 64 (16 + 8 * j) + BitVec.ofNat 64 i).toNat =
            R - 64 + (16 + 8 * j + i) := by
          rw [ProverX64V3Clmul.Mle.FillDbl.addr_ofNat_add, toNat_add (by omega), hF]
        exact keep14 _ (by omega) (by omega)
    show env4.load 0 (16 + 8 * j) 8 = _
    rw [load_of_wordAt' hw4, ofNat_toNat_eq]
  have hval5 : ∀ x < 2 ^ r.length,
      EAt m5.dmem (buf + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x) := fun x hx ↦
    eAt_of_agree (hvals4 x hx) fun t ht ↦ c45 _ fun h ↦ by
      obtain ⟨j, hj, he⟩ := eq_add_of_inRange h
      rw [ProverX64V3Clmul.Mle.FillDbl.addr_ofNat_add] at he
      exact handed_ne hh (k01 _ (hpre.out.1 j hj)) (hpre.out.2.2.2 j hj)
        (i := 24 * x + t) (by omega) he
  have hword : ∀ o (v : Reg64), o + 8 ≤ 24 →
      (∀ t < 8, findWrite 1 (o + t) vecWrites = some (.reg v, t)) →
      WordAt m5.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 (reg m4 v).toNat :=
    fun o v ho hf ↦ wordAt_of_find (q := 1) (v := .reg v) hm5 rfl ho fun t ht ↦ by
      rw [hmem5]; exact hf t ht
  have hpowN : (BitVec.ofNat 64 (2 ^ r.length)).toNat = 2 ^ r.length :=
    by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal' := hal
  rw [hN1] at hal'
  refine .done _ (.inl ⟨hpc5.trans (load_ret ⟨by omega, hR8, hFmap⟩ hret),
    (hm5.regs _ _ hsp5).trans (ProverX64V3Clmul.Calib.frame_rsp (m0 := m0) 64 8),
    ⟨fun q hq ↦ ?_, k05⟩, buf, ?_, ?_, ?_, hval5, hbuf0, m1, m2, σ', hrdi1, hrsp1, s01, k01, hal',
    fun p h ↦ hm5.kept hwf4 p (k34 p (hm3.kept_ro hwf2 p h)), fun p hp ↦ ?_⟩)
  · cases q <;> simp [calleeSaved] at hq
    · exact popVal 0 (by omega)
    · exact popVal 5 (by omega)
    · exact popVal 1 (by omega)
    · exact popVal 2 (by omega)
    · exact popVal 3 (by omega)
    · exact popVal 4 (by omega)
  · have := hword 0 .r13 (by omega) fun t ht ↦ (vecWrites_find t ht).1
    rwa [hr134, hpowN, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · have := hword 8 .r12 (by omega) fun t ht ↦ (vecWrites_find t ht).2.1
    rwa [hr124] at this
  · have := hword 16 .r13 (by omega) fun t ht ↦ (vecWrites_find t ht).2.2
    rwa [hr134, hpowN] at this
  · have hStk : ∀ p, R - (S + 64) ≤ p.toNat → p.toNat < R → Stk S m0 p := fun p h1 h2 ↦ by
      show InRange (rspOf m0 - BitVec.ofNat 64 (S + frameSize)) (S + frameSize) p
      rw [inRange_iff (by rw [hB', hfs]; omega), hB', hfs]
      omega
    rw [c45 p fun h ↦ hp (.inr (.inl h))]
    rw [s34 p fun h ↦ h.elim (fun hb ↦ hp (.inr (.inr hb))) fun hs ↦ hp (.inl (hStk p (by
      rw [inRange_iff (show (stackBelow m3 152).toNat + 152 ≤ 2 ^ 64 by rw [hS3]; omega), hS3] at hs
      omega) (by
      rw [inRange_iff (show (stackBelow m3 152).toNat + 152 ≤ 2 ^ 64 by rw [hS3]; omega), hS3] at hs
      omega)))]
    exact c23 p fun h ↦ hp (.inl (hStk p (by have := hFin (by omega) h; omega)
      (by have := hFin (by omega) h; omega)))

end

end ProverX64V3Clmul.Mle.EqTabSer
