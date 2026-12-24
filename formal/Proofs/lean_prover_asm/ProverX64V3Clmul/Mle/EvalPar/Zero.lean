module

public import ProverX64V3Clmul.Mle.EvalPar.Slots
public meta import ProverX64V3Clmul.Mle.EvalPar.Exec

/-!
# `mle_eval_par`'s slots' tags cleared (x86-64)

The `T` slots' tag words (128 bytes apart from `sl`) are cleared four at a time (`.LBB750_35`,
directive 171, `zero4_loop`) for the first `4 ⌊T/4⌋`, then one at a time (`.LBB750_38`, directive 188,
`zero1_loop`) for the last `T % 4`. Each pass writes only zeros, inside the slots (`ZeroMem`).
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Field.MultilinearMleEvalPar
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add eq_add_of_inRange)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

/-! ## A walk that writes zeros into one region -/

public section

theorem findWrite_mem {r i : Nat} : ∀ {ws : List Write} {v : Sym} {t : Nat},
    findWrite r i ws = some (v, t) → ∃ w ∈ ws, w.v = v
  | [], _, _, h => by simp [findWrite] at h
  | w :: ws, v, t, h => by
    unfold findWrite at h
    split at h
    · cases h; exact ⟨w, List.mem_cons_self, rfl⟩
    · obtain ⟨w', hw', he⟩ := findWrite_mem h
      exact ⟨w', List.mem_cons_of_mem _ hw', he⟩

variable [Kraken.Labels] in
/-- **A walk whose writes are zeros in region `1`**: each byte is as before or, in the region, `0`. -/
theorem zero_walk {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d') (hwf : env.WFRo)
    {b : BitVec 64} {sz : Nat} (hb : env.regions[1]? = some (b, sz))
    (hz : ∀ w ∈ S'.mem, w.r = 1 ∧ w.v = .lit 0 ∧ w.off + w.n ≤ sz) (q : BitVec 64) :
    d'.dmem.get? q = env.mem0.get? q ∨ (InRange b sz q ∧ d'.dmem.get? q = some 0) := by
  by_cases hw : Written env S' q
  · obtain ⟨w, hwm, b', sz', hb', h1, h2⟩ := hw
    obtain ⟨hr, hv, hoff⟩ := hz w hwm
    rw [hr, hb] at hb'
    cases hb'
    have hnw := hwf.noWrap 1 b sz hb
    have hq : q = b + BitVec.ofNat 64 (q.toNat - b.toNat) :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add (by omega)]; omega)
    have hmem := hm.mem 1 b sz hb (q.toNat - b.toNat) (by omega)
    rw [← hq] at hmem
    unfold memByte at hmem
    split at hmem
    · rename_i v t hf
      obtain ⟨w', hw', he⟩ := findWrite_mem hf
      rw [(hz w' hw').2.1] at he
      subst he
      refine .inr ⟨(Runtime.inRange_iff hnw).mpr ⟨by omega, by omega⟩, ?_⟩
      rw [hmem]
      simp [Sym.eval, Sym.byteOf]
    · exact .inl (by rw [hmem, ← hq])
  · exact .inl (hm.get?_mem0_ro hwf hw)

/-- `x & 3` of a 32-bit truncation: `x % 4`. -/
theorem and3_apply (x : Nat) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 x)) (BitVec.ofNat 64 3) =
      BitVec.ofNat 64 (x % 4) := by
  have e : ∀ y : Nat, y &&& 3 = y % 4 := fun y ↦ Nat.and_two_pow_sub_one_eq_mod y 2
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, e]
  omega

end

theorem ZeroMem.mono {sl : BitVec 64} {T : Nat} {d0 d : DataMem} {n n' : Nat} (h : ZeroMem sl T d0 d n)
    (hn : n' ≤ n) : ZeroMem sl T d0 d n' :=
  ⟨h.kept, h.same, fun w hw ↦ h.tags w (by omega)⟩

/-! ## The loops -/

public section

variable [Host] {k : Nat} {m0 : MachineData}

/-- **In the four-at-a-time loop** (directive 171), after `j` passes. -/
structure Z4 (k : Nat) (m0 : MachineData) (sl : BitVec 64) (T : Nat) (d0 : DataMem) (vbp v12 : BitVec 64)
    (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 171)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  rcx : reg st.data .rcx = BitVec.ofNat 64 (4 * j)
  rdx : reg st.data .rdx = sl + BitVec.ofNat 64 (384 + 512 * j)
  rbx : reg st.data .rbx = BitVec.ofNat 64 (4 * (T / 4))
  rax : reg st.data .rax = BitVec.ofNat 64 (T % 4)
  r13 : reg st.data .r13 = sl
  rbp : reg st.data .rbp = vbp
  r12 : reg st.data .r12 = v12
  lt : 4 * j < 4 * (T / 4)
  mem : ZeroMem sl T d0 st.data.dmem (4 * j)

/-- **Out of the zeroing** at directive `i` with `n` tags clear. -/
structure ZOut (i k : Nat) (m0 : MachineData) (sl : BitVec 64) (T : Nat) (d0 : DataMem) (vbp v12 : BitVec 64)
    (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  r13 : reg st.data .r13 = sl
  rbp : reg st.data .rbp = vbp
  r12 : reg st.data .r12 = v12
  rax : i = 182 → reg st.data .rax = BitVec.ofNat 64 (T % 4)
  rcx : i = 182 → reg st.data .rcx = BitVec.ofNat 64 (4 * (T / 4))
  nz : i = 182 → T % 4 ≠ 0
  mem : ZeroMem sl T d0 st.data.dmem n

/-- The slots' geometry the loops need. -/
structure ZGeo (m0 : MachineData) (sl : BitVec 64) (T : Nat) (d0 : DataMem) : Prop where
  T57 : T < 2 ^ 57
  map : Mapped d0 sl (128 * T)
  nw : NoWrap sl (128 * T)
  apart : ∀ q, InRange sl (128 * T) q → ¬ InRange (fb m0) 312 q
  fmap : Mapped d0 (fb m0) 312
  fnw : NoWrap (fb m0) 312

omit [Host] in
theorem ZGeo.sub_map {sl : BitVec 64} {T : Nat} {d0 d : DataMem} (g : ZGeo m0 sl T d0) (hk : Kept d0 d)
    {o n : Nat} (hon : o + n ≤ 128 * T) : Mapped d (sl + BitVec.ofNat 64 o) n := fun i hi ↦ by
  rw [FillDbl.addr_ofNat_add]; exact hk _ (g.map _ (by omega))

omit [Host] in
theorem ZGeo.sub_apart {sl : BitVec 64} {T : Nat} {d0 : DataMem} (g : ZGeo m0 sl T d0) {o n : Nat}
    (hn : 0 < n) (hon : o + n ≤ 128 * T) : Apart (fb m0) 312 (sl + BitVec.ofNat 64 o) n :=
  EqTabSer.apart_of_out (by decide) hn g.fnw fun j hj hin ↦ g.apart _ (by
    rw [FillDbl.addr_ofNat_add]; exact FillTab.inRange_add_of_lt (by omega)) hin

omit [Host] in
theorem ZGeo.sub_inRange {sl : BitVec 64} {T : Nat} {d0 : DataMem} (g : ZGeo m0 sl T d0) {o n : Nat}
    (hn : 0 < n) (hon : o + n ≤ 128 * T) {q : BitVec 64} (hq : InRange (sl + BitVec.ofNat 64 o) n q) :
    InRange sl (128 * T) q := by
  have hnw := g.nw
  unfold NoWrap at hnw
  rw [Runtime.inRange_iff (by rw [toNat_add (by omega)]; omega), toNat_add (by omega)] at hq
  rw [Runtime.inRange_iff hnw]
  omega

/-- **The four-at-a-time loop** runs to its end: to directive 193 with every tag clear (`T % 4 = 0`)
or to 182 with the first `4 ⌊T/4⌋`. -/
theorem zero4_loop (hp : Placed code k) {sl : BitVec 64} {T : Nat} {d0 : DataMem} {vbp v12 : BitVec 64}
    (g : ZGeo m0 sl T d0) {R : MachineState → Prop}
    (exit : ∀ i st n, (i = 193 ∧ n = T ∨ i = 182 ∧ n = 4 * (T / 4)) → ZOut i k m0 sl T d0 vbp v12 n st →
      Eventually (step1 Host.exe) R st) :
    ∀ n j, 4 * (T / 4) - 4 * j = n → ∀ st, Z4 k m0 sl T d0 vbp v12 j st → Eventually (step1 Host.exe) R st := by
  have hT := g.T57
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro j hn st h
  have hlt := h.lt
  have hk0 := h.mem.kept
  have hoff : 512 * j + 512 ≤ 128 * T := by omega
  set env : Env := Env.ofMachine st.data [(fb m0, 312), (sl + BitVec.ofNat 64 (512 * j), 512)] (fun _ ↦ 0) 0
    with henv
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi ↦ hk0 _ (g.fmap i hi), g.fnw⟩,
    ⟨g.sub_map hk0 hoff, by have := g.nw; unfold NoWrap at this ⊢; rw [toNat_add (by omega)]; omega⟩, trivial⟩
    (List.pairwise_pair.mpr (g.sub_apart (o := 512 * j) (n := 512) (by decide) hoff))
  have hm0 : Match env zero4S st.data :=
    match_ofMachine (m := st.data) (regions := [(fb m0, 312), (sl + BitVec.ofNat 64 (512 * j), 512)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [312, 512]) (known := [(.rsp, .ptr 0 8), (.rdx, .ptr 1 384)])
      (labels := []) (bounds := []) (aliases := []) ⟨rfl, rfl, trivial⟩
      ⟨(by show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8; exact h.rsp), (by
        show reg st.data .rdx = sl + BitVec.ofNat 64 (512 * j) + BitVec.ofInt 64 384
        rw [h.rdx, BitVec.add_assoc, show BitVec.ofInt 64 384 = BitVec.ofNat 64 384 from rfl, ← BitVec.ofNat_add,
          Nat.add_comm]), trivial⟩
      trivial trivial trivial
  have hT4 : 4 * (T / 4) < 2 ^ 64 := by omega
  -- What a pass leaves.
  have pass : ∀ S' ∈ [wZero4.S0, wZero4.S1], ∀ st' : MachineState, Match env S' st'.data →
      ZeroMem sl T d0 st'.data.dmem (4 * (j + 1)) ∧ rspOf st'.data = fb m0 + 8#64 ∧
      reg st'.data .rcx = BitVec.ofNat 64 (4 * (j + 1)) ∧
      ∀ r ∈ [Reg64.rax, .rbx, .rbp, .r12, .r13], reg st'.data r = reg st.data r := by
    intro S' hS' st' hm
    obtain ⟨hmem, hcx, hsp, hkeep⟩ := zero4Facts S' hS'
    have hz := zero_walk hm hwf.toWFRo rfl (by rw [hmem]; decide)
    refine ⟨h.mem.step (hm.kept hwf) (fun q hq ↦ (hz q).elim id fun ⟨hin, _⟩ ↦
        absurd (g.sub_inRange (by decide) hoff hin) hq) (fun w hw1 hw2 ↦ ?_) (fun q hq ↦ ((hz q).resolve_left hq).2),
      by show st'.data.regs.get64 .rsp = _; rw [hm.regs _ _ hsp]; rfl, ?_,
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep hr⟩
    · -- The tags `4j` to `4j + 3`.
      obtain ⟨t, ht, rfl⟩ : ∃ t < 4, w = 4 * j + t := ⟨w - 4 * j, by omega, by omega⟩
      have hfw : ∀ t < 4, ∀ u < 8, findWrite 1 (128 * t + u)
          [⟨1, 384, 8, .lit 0⟩, ⟨1, 256, 8, .lit 0⟩, ⟨1, 128, 8, .lit 0⟩, ⟨1, 0, 8, .lit 0⟩] = some (.lit 0, u) := by
        decide
      have e : sl + BitVec.ofNat 64 (128 * (4 * j + t)) =
          sl + BitVec.ofNat 64 (512 * j) + BitVec.ofNat 64 (128 * t) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 512 * j + 128 * t = 128 * (4 * j + t) by ring]
      rw [e]
      exact FillDbl.wordAt_of_find (q := 1) (o := 128 * t) (v := .lit 0) hm rfl (by omega)
        (by rw [hmem]; exact hfw t ht)
    · show st'.data.regs.get64 .rcx = _
      rw [hm.regs _ _ hcx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (reg st.data .rcx) = _
      rw [h.rcx, Trace.add_ofNat_apply, show 4 + 4 * j = 4 * (j + 1) by ring]
  refine walk_then hp wZero4 hwf.toWFRo (by simp [AllOf, Stop.RetOk]) h.pc hm0
    ⟨fun st' h' ↦ ?_, fun st' h' ↦ ?_, fun st' h' ↦ ?_, trivial⟩
  · -- Another pass.
    obtain ⟨hm, hc, hpc⟩ := h'
    obtain ⟨hzm, hsp, hcx, hregs⟩ := pass _ (by simp) st' hm
    simp only [CondsOk, AllOf, and_true] at hc
    change (!CmpOp.apply .eq .W64 (reg st.data .rbx) (BinOp.apply .add .W64 (BitVec.ofNat 64 4)
      (reg st.data .rcx))) = true at hc
    rw [h.rbx, h.rcx, Trace.add_ofNat_apply, Trace.eq_apply hT4 (by omega)] at hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
    refine ih (4 * (T / 4) - 4 * (j + 1)) (by omega) (j + 1) rfl st' {
      pc := hpc, rsp := hsp, df := hm.df.trans h.df, rcx := hcx
      rdx := by
        have e : (Sym.ptr 1 896).eval env = sl + BitVec.ofNat 64 (512 * j) + BitVec.ofInt 64 896 := rfl
        show st'.data.regs.get64 .rdx = _
        rw [hm.regs _ _ zero4Rdx, e, BitVec.add_assoc, show BitVec.ofInt 64 896 = BitVec.ofNat 64 896 from rfl,
          ← BitVec.ofNat_add, show 512 * j + 896 = 384 + 512 * (j + 1) by omega]
      rbx := (hregs .rbx (by simp)).trans h.rbx, rax := (hregs .rax (by simp)).trans h.rax
      r13 := (hregs .r13 (by simp)).trans h.r13, rbp := (hregs .rbp (by simp)).trans h.rbp
      r12 := (hregs .r12 (by simp)).trans h.r12, lt := by omega, mem := hzm }
  · -- The last pass, no slot left: to 193.
    obtain ⟨hm, hc, hpc⟩ := h'
    obtain ⟨hzm, hsp, -, hregs⟩ := pass _ (by simp) st' hm
    simp only [CondsOk, AllOf, and_true] at hc
    obtain ⟨hc1, hc2⟩ := hc
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rax) (reg st.data .rax))
      (BitVec.ofNat 64 0) = true at hc1
    change (!CmpOp.apply .eq .W64 (reg st.data .rbx) (BinOp.apply .add .W64 (BitVec.ofNat 64 4)
      (reg st.data .rcx))) = false at hc2
    rw [FillTab.and64_self_apply, h.rax, Trace.eq_apply (by omega) (by decide)] at hc1
    rw [h.rbx, h.rcx, Trace.add_ofNat_apply, Trace.eq_apply hT4 (by omega)] at hc2
    simp only [decide_eq_true_eq, Bool.not_eq_false', decide_eq_true_eq] at hc1 hc2
    exact exit 193 st' T (.inl ⟨rfl, rfl⟩) {
      pc := hpc, rsp := hsp, df := hm.df.trans h.df
      r13 := (hregs .r13 (by simp)).trans h.r13, rbp := (hregs .rbp (by simp)).trans h.rbp
      r12 := (hregs .r12 (by simp)).trans h.r12
      rax := (fun h ↦ absurd h (by decide)), rcx := (fun h ↦ absurd h (by decide))
      nz := (fun h ↦ absurd h (by decide))
      mem := hzm.mono (by omega) }
  · -- The last pass, some slots left: to 182.
    obtain ⟨hm, hc, hpc⟩ := h'
    obtain ⟨hzm, hsp, hcx, hregs⟩ := pass _ (by simp) st' hm
    simp only [CondsOk, AllOf, and_true] at hc
    obtain ⟨hc1, hc2⟩ := hc
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rax) (reg st.data .rax))
      (BitVec.ofNat 64 0) = false at hc1
    rw [FillTab.and64_self_apply, h.rax, Trace.eq_apply (by omega) (by decide)] at hc1
    simp only [decide_eq_false_iff_not] at hc1
    change (!CmpOp.apply .eq .W64 (reg st.data .rbx) (BinOp.apply .add .W64 (BitVec.ofNat 64 4)
      (reg st.data .rcx))) = false at hc2
    rw [h.rbx, h.rcx, Trace.add_ofNat_apply, Trace.eq_apply hT4 (by omega)] at hc2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc2
    exact exit 182 st' (4 * (T / 4)) (.inr ⟨rfl, rfl⟩) {
      pc := hpc, rsp := hsp, df := hm.df.trans h.df
      r13 := (hregs .r13 (by simp)).trans h.r13, rbp := (hregs .rbp (by simp)).trans h.rbp
      r12 := (hregs .r12 (by simp)).trans h.r12
      rax := fun _ ↦ (hregs .rax (by simp)).trans h.rax
      rcx := fun _ ↦ hcx.trans (by rw [show 4 * (j + 1) = 4 * (T / 4) by omega])
      nz := fun _ ↦ hc1
      mem := hzm.mono (by omega) }

/-- **In the one-at-a-time loop** (directive 188), `i` of the last `T % 4` tags cleared. -/
structure Z1 (k : Nat) (m0 : MachineData) (sl : BitVec 64) (T : Nat) (d0 : DataMem) (vbp v12 : BitVec 64)
    (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 188)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  rcx : reg st.data .rcx = sl + BitVec.ofNat 64 (128 * (4 * (T / 4)))
  rax : reg st.data .rax = BitVec.ofNat 64 (128 * (T % 4))
  rdx : reg st.data .rdx = BitVec.ofNat 64 (128 * i)
  r13 : reg st.data .r13 = sl
  rbp : reg st.data .rbp = vbp
  r12 : reg st.data .r12 = v12
  lt : i < T % 4
  mem : ZeroMem sl T d0 st.data.dmem (4 * (T / 4) + i)

/-- **The one-at-a-time loop** runs to directive 193 with every tag clear. -/
theorem zero1_loop (hp : Placed code k) {sl : BitVec 64} {T : Nat} {d0 : DataMem} {vbp v12 : BitVec 64}
    (g : ZGeo m0 sl T d0) {R : MachineState → Prop}
    (exit : ∀ st, ZOut 193 k m0 sl T d0 vbp v12 T st → Eventually (step1 Host.exe) R st) :
    ∀ n i, T % 4 - i = n → ∀ st, Z1 k m0 sl T d0 vbp v12 i st → Eventually (step1 Host.exe) R st := by
  have hT := g.T57
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i hn st h
  have hlt := h.lt
  have hk0 := h.mem.kept
  have hoff : 128 * (4 * (T / 4) + i) + 8 ≤ 128 * T := by omega
  set o := 128 * (4 * (T / 4) + i)
  set env : Env := Env.ofMachine st.data [(fb m0, 312), (sl + BitVec.ofNat 64 o, 8)] (fun _ ↦ 0) 0 with henv
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi ↦ hk0 _ (g.fmap i hi), g.fnw⟩,
    ⟨g.sub_map hk0 hoff, by have := g.nw; unfold NoWrap at this ⊢; rw [toNat_add (by omega)]; omega⟩, trivial⟩
    (List.pairwise_pair.mpr (g.sub_apart (o := o) (n := 8) (by decide) hoff))
  have hm0 : Match env zero1S st.data :=
    match_ofMachine (m := st.data) (regions := [(fb m0, 312), (sl + BitVec.ofNat 64 o, 8)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [312, 8]) (known := [(.rsp, .ptr 0 8)])
      (labels := []) (bounds := [])
      (aliases := [(.bin .add .W64 (.reg .rcx) (.reg .rdx), 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨(by show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8; exact h.rsp), trivial⟩ trivial trivial
      ⟨(by
        show BinOp.apply .add .W64 (reg st.data .rcx) (reg st.data .rdx) = sl + BitVec.ofNat 64 o + BitVec.ofInt 64 0
        rw [Trace.add_apply, h.rcx, h.rdx, Trace.add_ofInt_zero, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 128 * (4 * (T / 4)) + 128 * i = o by ring]), trivial⟩
  obtain ⟨hmem, hdx, hsp, hkeep⟩ := zero1Facts wZero1.S0 (by simp)
  have hT4 : 128 * (i + 1) < 2 ^ 64 := by omega
  -- What a pass leaves.
  have pass : ∀ st' : MachineState, Match env wZero1.S0 st'.data →
      ZeroMem sl T d0 st'.data.dmem (4 * (T / 4) + (i + 1)) ∧ rspOf st'.data = fb m0 + 8#64 ∧
      reg st'.data .rdx = BitVec.ofNat 64 (128 * (i + 1)) ∧
      ∀ r ∈ [Reg64.rax, .rcx, .rbp, .r12, .r13], reg st'.data r = reg st.data r := by
    intro st' hm
    have hz := zero_walk hm hwf.toWFRo rfl (by rw [hmem]; decide)
    refine ⟨h.mem.step (hm.kept hwf) (fun q hq ↦ (hz q).elim id fun ⟨hin, _⟩ ↦
        absurd (g.sub_inRange (by decide) hoff hin) hq) (fun w hw1 hw2 ↦ ?_)
        (fun q hq ↦ ((hz q).resolve_left hq).2),
      by show st'.data.regs.get64 .rsp = _; rw [hm.regs _ _ hsp]; rfl, ?_,
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hkeep hr⟩
    · obtain rfl : w = 4 * (T / 4) + i := by omega
      have := FillDbl.wordAt_of_find (q := 1) (o := 0) (v := .lit 0) hm rfl (by omega)
        (by rw [hmem]; decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    · show st'.data.regs.get64 .rdx = _
      rw [hm.regs _ _ hdx]
      show BinOp.apply .sub .W64 (reg st.data .rdx) (BitVec.ofNat 64 18446744073709551488) = _
      rw [h.rdx]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
  have hc0 : ∀ st' : MachineState, Match env wZero1.S0 st'.data →
      BinOp.apply .sub .W64 (reg st.data .rdx) (BitVec.ofNat 64 18446744073709551488) =
        BitVec.ofNat 64 (128 * (i + 1)) := fun st' hm ↦
    (hm.regs _ _ hdx).symm.trans (pass st' hm).2.2.1
  refine walk_then hp wZero1 hwf.toWFRo (by simp [AllOf, Stop.RetOk]) h.pc hm0
    ⟨fun st' h' ↦ ?_, fun st' h' ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := h'
    obtain ⟨hzm, hsp', hdx', hregs⟩ := pass st' hm
    simp only [CondsOk, AllOf, and_true] at hc
    change (!CmpOp.apply .eq .W64 (reg st.data .rax) (BinOp.apply .sub .W64 (reg st.data .rdx)
      (BitVec.ofNat 64 18446744073709551488))) = true at hc
    rw [hc0 st' hm, h.rax, Trace.eq_apply (by omega) hT4] at hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact ih (T % 4 - (i + 1)) (by omega) (i + 1) rfl st' {
      pc := hpc, rsp := hsp', df := hm.df.trans h.df
      rcx := (hregs .rcx (by simp)).trans h.rcx, rax := (hregs .rax (by simp)).trans h.rax
      rdx := hdx', r13 := (hregs .r13 (by simp)).trans h.r13, rbp := (hregs .rbp (by simp)).trans h.rbp
      r12 := (hregs .r12 (by simp)).trans h.r12, lt := by omega, mem := hzm }
  · obtain ⟨hm, hc, hpc⟩ := h'
    obtain ⟨hzm, hsp', -, hregs⟩ := pass st' hm
    simp only [CondsOk, AllOf, and_true] at hc
    change (!CmpOp.apply .eq .W64 (reg st.data .rax) (BinOp.apply .sub .W64 (reg st.data .rdx)
      (BitVec.ofNat 64 18446744073709551488))) = false at hc
    rw [hc0 st' hm, h.rax, Trace.eq_apply (by omega) hT4] at hc
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc
    exact exit st' {
      pc := hpc, rsp := hsp', df := hm.df.trans h.df
      r13 := (hregs .r13 (by simp)).trans h.r13, rbp := (hregs .rbp (by simp)).trans h.rbp
      r12 := (hregs .r12 (by simp)).trans h.r12
      rax := (fun h ↦ absurd h (by decide)), rcx := (fun h ↦ absurd h (by decide))
      nz := (fun h ↦ absurd h (by decide))
      mem := hzm.mono (by omega) }

end

end ProverX64V3Clmul.Mle.EvalPar
