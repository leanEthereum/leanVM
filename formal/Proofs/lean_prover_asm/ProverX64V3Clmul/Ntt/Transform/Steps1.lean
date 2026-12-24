module

public import ProverX64V3Clmul.Ntt.Transform.Base

/-!
# `transform`'s plan: from `c66` to `c196`

The steps of `transform`'s plan, each from a cut with its fact (`fact`) to the next cuts or a stop.
Before a walk with divisions, the cut's ghosts are set to the divisions' results (`Call.upd`); a
division's divisor is nonzero (and below `2^32` for `divl`) by the branch conditions that lead to it.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform
open ProverAsm.Model.Ntt (fit l2Words l3Words parLog Plan)

set_option Elab.async false

@[expose] public section

theorem cmp_ult (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]

theorem cmp_eq (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  rfl

theorem low32_of_lt {x : BitVec 64} (h0 : x ≠ 0#64) (h : x.toNat < 2 ^ 32) : low .W32 x ≠ 0 := by
  intro h'
  apply h0
  apply BitVec.eq_of_toNat_eq
  have : (low .W32 x).toNat = x.toNat % 2 ^ 32 := by
    show (x.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]
  rw [h', Nat.mod_eq_of_lt h] at this
  rw [← this]
  rfl

/-- `x ≤ y`, as the code compares. -/
theorem le_eval [Kraken.Labels] (env : Env) (x y : Sym) :
    SBool.eval env (.or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)) =
      decide ((x.eval env).toNat ≤ (y.eval env).toNat) := by
  simp only [SBool.eval, cmp_ult, cmp_eq]
  by_cases h : (x.eval env).toNat < (y.eval env).toNat
  · simp [h, Nat.le_of_lt h]
  · by_cases h' : x.eval env = y.eval env
    · simp [h']
    · have : (x.eval env).toNat ≠ (y.eval env).toNat := fun e => h' (BitVec.eq_of_toNat_eq e)
      simp [h, h']
      omega

/-- `y < x`, as the code compares. -/
theorem gt_eval [Kraken.Labels] (env : Env) (x y : Sym) :
    SBool.eval env (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))) =
      decide ((y.eval env).toNat < (x.eval env).toNat) := by
  simp only [SBool.eval, cmp_ult, cmp_eq]
  by_cases h : (x.eval env).toNat < (y.eval env).toNat
  · simp [h]
    omega
  · by_cases h' : x.eval env = y.eval env
    · simp [h']
    · have : (x.eval env).toNat ≠ (y.eval env).toNat := fun e => h' (BitVec.eq_of_toNat_eq e)
      simp [h, h']
      omega

/-- `log_d - start`, from their ghosts. -/
theorem sub21_eval [Kraken.Labels] {env : Env} {N s : Nat} (h21 : (env.vars 21).toNat = N)
    (h2 : (env.vars 2).toNat = s) (hs : s ≤ N) :
    ((Sym.bin .sub .W64 (.var 21) (.var 2)).eval env).toNat = N - s := by
  show (BinOp.apply .sub .W64 (env.vars 21) (env.vars 2)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub]
  omega

/-- The quotient of a constant by `num_ntts`, below `2^32`. -/
theorem udiv_num {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 32) (hx : x.toNat < 2 ^ 32) :
    udivW .W32 (BitVec.ofNat 64 n) x = BitVec.ofNat 64 (n / x.toNat) := by
  have e : BitVec.ofNat 64 x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have := (ProverAsm.Commit.X64.Keep.udiv32_nat hn hx).1
  rwa [e] at this

section
variable [Host] {k : Nat} {c : Call} {PM : PMem}

/-- The base part at `c106`: `B0` and `deep` (ghost `22`). -/
theorem baseF_106 {g : Nat → BitVec 64} {d : MachineData} (h : B0 c g d)
    (h22 : (g 22).toNat = deepFit c.a.N c.a.numNtts c.a.start) : baseF c 106 g d :=
  ⟨by decide, h, fun _ => h22, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
    SegAt.none (by decide), SrcF.none (by decide)⟩

/-- `start`, ghost `2` (RCX at the entry). -/
theorem g_start {A : Cut2} {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hp : Pre c) (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) :
    (g 2).toNat = c.a.start := by
  obtain ⟨_, _, -, -, -, hrcx, -⟩ := hp.args
  rw [show (2 : Nat) = Reg64.rcx.idx from rfl, hA.fixed.regs .rcx]
  exact hrcx

/-- `B0` across a leaf whose edge names neither `21` nor `29`. -/
theorem B0.next {g : Nat → BitVec 64} {A : Cut2} {st st' : MachineState} {S : SState}
    (h : B0 c g st.data) (hm : Match (A.envAt k g st.data) S st'.data) {σ : List (Nat × Sym)}
    (h21 : σ.lookup 21 = none) (h29 : σ.lookup 29 = none) :
    B0 c (gOf σ (A.envAt k g st.data)) st'.data :=
  ⟨hm.df.trans h.df, by rw [gOf_none h21]; exact h.logd, by rw [gOf_none h29]; exact h.num⟩

/-- The fact's base part common to every cut. -/
theorem fact_b0 {j : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : fact c PM j g d) : B0 c g d :=
  h.1.2.b0

/-- `num_ntts` is nonzero. -/
theorem Pre.num_pos (hp : Pre c) : 0 < c.a.numNtts := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnl0, hnlN, -⟩ := hp.args
  omega

/-! ## `c66` to `c106` -/

/-- The ghosts of `c66`'s divisions: `2^18` and `2^17` by `num_ntts` (82, 97 twice). -/
def g66 (g : Nat → BitVec 64) : Nat → BitVec 64 :=
  setG (setG (setG (setG (setG (setG g 44 (udivW .W32 (BitVec.ofNat 64 262144) (g 29))) 45
    (umodW .W32 (BitVec.ofNat 64 262144) (g 29))) 46 (udivW .W32 (BitVec.ofNat 64 131072) (g 29))) 47
    (umodW .W32 (BitVec.ofNat 64 131072) (g 29))) 48 (udivW .W32 (BitVec.ofNat 64 131072) (g 29))) 49
    (umodW .W32 (BitVec.ofNat 64 131072) (g 29))

omit [Host] in
/-- A ghost below `44` of `g66`. -/
theorem g66_low {g : Nat → BitVec 64} {j : Nat} (hj : j < 44) : g66 g j = g j := by
  simp only [g66]
  rw [setG_ne (by omega), setG_ne (by omega), setG_ne (by omega), setG_ne (by omega), setG_ne (by omega),
    setG_ne (by omega)]

omit [Host] in
/-- `num_ntts` nonzero and at most `2^18` (a branch's condition): its low half nonzero. -/
theorem num_low32 {x : BitVec 64} (h0 : 0 < x.toNat) (h : x.toNat ≤ 262144) : low .W32 x ≠ 0 :=
  low32_of_lt (fun h' => by rw [h'] at h0; exact absurd h0 (by decide)) (by omega)

/-- **The table's dimension at a cut** (region `2`, the table's 48 bytes at RSI): the word at `40`, its
`Vec`'s length, is `N`, as at the entry. -/
theorem Call.tbl_N (hp : Pre c) {A : Cut2} {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) (hAp : Plain A)
    (hr2 : A.rs[2]? = some (Reg64.rsi.idx, 48)) : ((A.envAt k g st.data).load 2 40 8).toNat = c.a.N := by
  have hb2 : (A.envAt k g st.data).regions[2]? = some (reg c.m0 .rsi, 48) := by
    rw [regions_at hr2, hA.fixed.regs .rsi]
  obtain ⟨ev, tb, hntt, -⟩ := hp.args
  obtain ⟨cap, -, -, hlen, -⟩ := hntt.2.1
  have hw : ProverAsm.Statement.Commit.UsizeAt c.m0.dmem (reg c.m0 .rsi + BitVec.ofNat 64 40) c.a.N := by
    unfold ProverAsm.Statement.Commit.off at hlen
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hlen
  obtain ⟨hall, hpw⟩ := hp.entry_facts
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hpw hall
  obtain ⟨⟨-, aFR, -, -, -⟩, -, ⟨aRS, -, -⟩, -⟩ := hpw
  obtain ⟨-, -, ⟨hnR, -⟩, ⟨hnS, -⟩, -, -⟩ := hall
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hsame : ∀ j < 8, st.data.dmem.get? (reg c.m0 .rsi + BitVec.ofNat 64 40 + BitVec.ofNat 64 j) =
      c.m0.dmem.get? (reg c.m0 .rsi + BitVec.ofNat 64 40 + BitVec.ofNat 64 j) := by
    intro j hj
    have e : reg c.m0 .rsi + BitVec.ofNat 64 40 + BitVec.ofNat 64 j = reg c.m0 .rsi + BitVec.ofNat 64 (40 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    have hq : (reg c.m0 .rsi + BitVec.ofNat 64 (40 + j)).toNat = (reg c.m0 .rsi).toNat + (40 + j) :=
      toNat_add_ofNat _ _ (by unfold NoWrap at hnR; omega)
    refine hA.frame _ fun hx => ?_
    rcases hx with ⟨q, hq', b, sz, hb, h1, h2⟩ | hx | hx | hx
    · obtain rfl := hAp.dirty q hq'
      rw [regions_at hAp.r0, h17] at hb
      cases hb
      unfold Apart at aFR
      simp only at h1 h2
      rw [hq] at h1 h2
      simp only [fsz] at aFR h1 h2
      omega
    · replace hx := Call.heap_src hx
      rw [inRange_iff hnS] at hx
      unfold Apart at aRS
      omega
    · refine hx ⟨(reg c.m0 .rsi, 48), ?_, ProverAsm.Commit.X64.inRange_add _ (show 40 + j < 48 by omega)⟩
      unfold Call.regs
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    · unfold Unm at hx
      have := ProverAsm.Bus.X64.bytes_of_usizeAt hw j hj
      rw [e, Option.isNone_iff_eq_none.mp hx] at this
      cases this
  rw [ProverAsm.Bus.X64.Coarsen.load_usize hb2 (ProverAsm.Bus.X64.UsizeAt.of_eq hw hsame), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hw.1]

/-- **A byte as at the entry**: a byte of the cuts' regions, off the frame and the cut's heap part, data
memory at the entry. -/
theorem Call.get_entry {A : Cut2} {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) (hAp : Plain A)
    {a : BitVec 64}
    (hfr : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat + (fsz + 8) ≤ a.toNat ∨
      a.toNat < (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat)
    (hh : ¬ c.heap i g a) (hr : InRegions c.regs a) (hm : (c.m0.dmem.get? a).isSome) :
    st.data.dmem.get? a = c.m0.dmem.get? a := by
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  refine hA.frame a fun hx => ?_
  rcases hx with ⟨q, hq, b, sz, hb, h1, h2⟩ | hx | hx | hx
  · obtain rfl := hAp.dirty q hq
    rw [regions_at hAp.r0, h17] at hb
    cases hb
    simp only [fsz] at hfr h1 h2
    omega
  · exact hh hx
  · exact hx hr
  · unfold Unm at hx
    rw [Option.isNone_iff_eq_none.mp hx] at hm
    cases hm

/-- **The window's header's words at a cut** (region `1`, RDX's 33 bytes): as at the entry. -/
theorem Call.win_load (hp : Pre c) {A : Cut2} {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) (hAp : Plain A)
    (hr1 : A.rs[1]? = some (Reg64.rdx.idx, 33)) {o v : Nat} (ho : o + 8 ≤ 32)
    (hw : ProverAsm.Statement.Commit.UsizeAt c.m0.dmem (ProverAsm.Statement.Commit.off c.a.win o) v) :
    (A.envAt k g st.data).load 1 o 8 = BitVec.ofNat 64 v := by
  have hb1 : (A.envAt k g st.data).regions[1]? = some (reg c.m0 .rdx, 33) := by
    rw [regions_at hr1, hA.fixed.regs .rdx]
  obtain ⟨ev, tb, -, hrdx, -⟩ := hp.args
  obtain ⟨hall, hpw⟩ := hp.entry_facts
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hpw hall
  obtain ⟨⟨aFW, -, -, -, -⟩, ⟨-, aWS, -, -⟩, -⟩ := hpw
  obtain ⟨-, ⟨hnW, -⟩, -, ⟨hnS, -⟩, -, -⟩ := hall
  have hw' : ProverAsm.Statement.Commit.UsizeAt c.m0.dmem (reg c.m0 .rdx + BitVec.ofNat 64 o) v := by
    rw [hrdx]
    exact hw
  refine ProverAsm.Bus.X64.Coarsen.load_usize hb1 (ProverAsm.Bus.X64.UsizeAt.of_eq hw' fun j hj => ?_)
  have e : reg c.m0 .rdx + BitVec.ofNat 64 o + BitVec.ofNat 64 j = reg c.m0 .rdx + BitVec.ofNat 64 (o + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hq : (reg c.m0 .rdx + BitVec.ofNat 64 (o + j)).toNat = (reg c.m0 .rdx).toNat + (o + j) :=
    toNat_add_ofNat _ _ (by unfold NoWrap at hnW; omega)
  have hmap := ProverAsm.Bus.X64.bytes_of_usizeAt hw' j hj
  rw [e] at hmap ⊢
  refine Call.get_entry hA hAp ?_ (fun hx => ?_) ⟨(reg c.m0 .rdx, 33), by simp [Call.regs],
    ProverAsm.Commit.X64.inRange_add _ (by omega)⟩ (by rw [hmap]; rfl)
  · unfold Apart at aFW
    rw [hq]
    simp only [fsz] at aFW ⊢
    omega
  · replace hx := Call.heap_src hx
    rw [inRange_iff hnS, hq] at hx
    unfold Apart at aWS
    omega

/-- **The source's words from `8` at a cut up to the transpose's dispatch** (region `3`, R8's 32 bytes; the heap
part is its tag): as at the entry. -/
theorem Call.src_load (hp : Pre c) {A : Cut2} {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) (hAp : Plain A)
    (hi : i ≤ 291) {o v : Nat} (ho8 : 8 ≤ o) (ho : o + 8 ≤ 32)
    (hw : ProverAsm.Statement.Commit.UsizeAt c.m0.dmem (ProverAsm.Statement.Commit.off c.a.src o) v) :
    (A.envAt k g st.data).load 3 o 8 = BitVec.ofNat 64 v := by
  have hb3 : (A.envAt k g st.data).regions[3]? = some (reg c.m0 .r8, 32) := by
    rw [regions_at hAp.r3, hA.fixed.regs .r8]
  obtain ⟨ev, tb, -, -, -, -, -, -, -, hr8, -⟩ := hp.args
  obtain ⟨hall, hpw⟩ := hp.entry_facts
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hpw hall
  obtain ⟨⟨-, -, aFS, -, -⟩, -⟩ := hpw
  obtain ⟨-, -, -, ⟨hnS, -⟩, -, -⟩ := hall
  have hw' : ProverAsm.Statement.Commit.UsizeAt c.m0.dmem (reg c.m0 .r8 + BitVec.ofNat 64 o) v := by
    rw [hr8]
    exact hw
  refine ProverAsm.Bus.X64.Coarsen.load_usize hb3 (ProverAsm.Bus.X64.UsizeAt.of_eq hw' fun j hj => ?_)
  have e : reg c.m0 .r8 + BitVec.ofNat 64 o + BitVec.ofNat 64 j = reg c.m0 .r8 + BitVec.ofNat 64 (o + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hq : (reg c.m0 .r8 + BitVec.ofNat 64 (o + j)).toNat = (reg c.m0 .r8).toNat + (o + j) :=
    toNat_add_ofNat _ _ (by unfold NoWrap at hnS; omega)
  have hmap := ProverAsm.Bus.X64.bytes_of_usizeAt hw' j hj
  rw [e] at hmap ⊢
  refine Call.get_entry hA hAp ?_ (fun hx => ?_) ⟨(reg c.m0 .r8, 32), by simp [Call.regs],
    ProverAsm.Commit.X64.inRange_add _ (by omega)⟩ (by rw [hmap]; rfl)
  · unfold Apart at aFS
    rw [hq]
    simp only [fsz] at aFS ⊢
    omega
  · unfold Call.heap at hx
    rw [ite_eq_left hi, inRange_iff (by unfold NoWrap at hnS; omega), hq] at hx
    omega

/-- **The source's words from `8` at a cut up to the transpose's dispatch**: as at the entry (`Call.SrcAt`). -/
theorem Pre.srcAt_le (hp : Pre c) {A : Cut2} {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) (hAp : Plain A)
    (hi : i ≤ 291) : c.SrcAt st.data := by
  intro j hj
  obtain ⟨ev, tb, -, -, -, -, -, -, -, hr8, -, h8, h16, h24, -⟩ := hp.args
  obtain ⟨hall, hpw⟩ := hp.entry_facts
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hpw hall
  obtain ⟨⟨-, -, aFS, -, -⟩, -⟩ := hpw
  obtain ⟨-, -, -, ⟨hnS, -⟩, -, -⟩ := hall
  have hq : (reg c.m0 .r8 + BitVec.ofNat 64 (8 + j)).toNat = (reg c.m0 .r8).toNat + (8 + j) :=
    toNat_add_ofNat _ _ (by unfold NoWrap at hnS; omega)
  have key : ∀ {o v : Nat}, ProverAsm.Statement.Commit.UsizeAt c.m0.dmem (ProverAsm.Statement.Commit.off c.a.src o) v →
      ∀ t < 8, (c.m0.dmem.get? (reg c.m0 .r8 + BitVec.ofNat 64 (o + t))).isSome := by
    intro o v hw t ht
    have hw' : ProverAsm.Statement.Commit.UsizeAt c.m0.dmem (reg c.m0 .r8 + BitVec.ofNat 64 o) v := by
      rw [hr8]
      exact hw
    have hb := ProverAsm.Bus.X64.bytes_of_usizeAt hw' t ht
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hb
    rw [hb]
    rfl
  have hmap : (c.m0.dmem.get? (reg c.m0 .r8 + BitVec.ofNat 64 (8 + j))).isSome := by
    rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ 16 ≤ j) with h | h | h
    · exact key h8 j h
    · have := key h16 (j - 8) (by omega)
      rwa [show 16 + (j - 8) = 8 + j by omega] at this
    · have := key h24 (j - 16) (by omega)
      rwa [show 24 + (j - 16) = 8 + j by omega] at this
  refine Call.get_entry hA hAp ?_ (fun hx => ?_) ⟨(reg c.m0 .r8, 32), by simp [Call.regs],
    ProverAsm.Commit.X64.inRange_add _ (by omega)⟩ hmap
  · unfold Apart at aFS
    rw [hq]
    simp only [fsz] at aFS ⊢
    omega
  · unfold Call.heap at hx
    rw [ite_eq_left hi, inRange_iff (by unfold NoWrap at hnS; omega), hq] at hx
    omega

/-- **A walk that writes only the frame** keeps the source's words from `8` (`Call.SrcAt`). -/
theorem Call.SrcAt.walk (hp : Pre c) {A : Cut2} {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S : SState} (h : c.SrcAt st.data)
    (hA : At2 k c.m0 fsz c.Out (c.heap i) A P g st) (hAp : Plain A) (hm : Match (A.envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hlim : LimOk lim) (hn : (3, 0, 32) ∉ lim)
    (hw : writesWithin S lim = true) : c.SrcAt st'.data := by
  intro j hj
  rw [← h j hj]
  obtain ⟨hall, hpw⟩ := hp.entry_facts
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hpw hall
  obtain ⟨⟨-, -, aFS, -, -⟩, -⟩ := hpw
  obtain ⟨-, -, -, ⟨hnS, -⟩, -, -⟩ := hall
  have hq : (reg c.m0 .r8 + BitVec.ofNat 64 (8 + j)).toNat = (reg c.m0 .r8).toNat + (8 + j) :=
    toNat_add_ofNat _ _ (by unfold NoWrap at hnS; omega)
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  refine (hm.sameOutside_within hA.wf hw) _ fun hx => ?_
  obtain ⟨q, hq', b, sz, hb, h1, h2⟩ := hx
  obtain rfl : q = (0, 0, 624) := (hlim q hq').resolve_right fun e => hn (e ▸ hq')
  rw [regions_at hAp.r0, h17] at hb
  cases hb
  simp only at h1 h2
  unfold Apart at aFS
  rw [hq] at h1 h2
  simp only [fsz] at aFS h1 h2
  omega

/-- **From `c66`**: to `c106` or a stop, with `deep` (ghost `22`) the plan's (`deepFit`). -/
theorem Call.s66 (hk : Placed code k) (hp : Pre c) (hPM : PMOk c PM) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (c.heap 66) c66 (fact c PM 66) g st) :
    Eventually (step1 Host.exe)
      (fun s => AtStop s ∨ ∃ g', At2 k c.m0 fsz c.Out (c.heap 106) c106 (fact c PM 106) g' s) st := by
  obtain ⟨f44, f45, f46, f47, f48, f49, -⟩ := plan_free
  have hr : ∀ j, 41 ≤ j → ∀ p ∈ c66.rs, p.1 ≠ j := fun j hj p hp => by
    have : ∀ p ∈ c66.rs, p.1 < 20 := by decide
    have := this p hp
    omega
  have hA1 : At2 k c.m0 fsz c.Out (c.heap 66) c66 (fact c PM 66) (g66 g) st :=
    Call.upd hPM (Call.upd hPM (Call.upd hPM (Call.upd hPM (Call.upd hPM (Call.upd hPM hA (by decide)
      (hr 44 (by decide)) f44) (by decide) (hr 45 (by decide)) f45) (by decide) (hr 46 (by decide)) f46)
      (by decide) (hr 47 (by decide)) f47) (by decide) (hr 48 (by decide)) f48) (by decide) (hr 49 (by decide)) f49
  have hB0 := fact_b0 hA1.p
  have hn0 := hp.num_pos
  obtain ⟨_, _, -, -, -, -, hs1, hsN, hN63, -⟩ := hp.args
  let E := c66.envAt k (g66 g) st.data
  have e29 : (c66.envAt k (g66 g) st.data).vars 29 = g 29 := g66_low (g := g) (j := 29) (by decide)
  have hn29 : (g 29).toNat = c.a.numNtts := by rw [← e29]; exact hB0.num
  have h21 : ((c66.envAt k (g66 g) st.data).vars 21).toNat = c.a.N := hB0.logd
  have h2 : ((c66.envAt k (g66 g) st.data).vars 2).toNat = c.a.start := g_start hp hA1
  have hsub := sub21_eval h21 h2 hsN
  obtain ⟨r5, rax5, rdx5, rsi5, r6, rax6, rdx6, rsi6, r83, rax83, rdx83, rsi83⟩ := w66_regs
  obtain ⟨σ3, σ4, σ83a, σ83b, σ98, -⟩ := σ_plan
  have go : ∀ {S : SState} {s : MachineState} {v : Sym}, Match E S s.data → s.pc = Host.addrOf (k + c106.i) →
      edgeOk2 (σ106 S) c66 c106 7 S limF = true → σ106 S = [(22, v)] →
      (v.eval E).toNat = deepFit c.a.N c.a.numNtts c.a.start →
      Eventually (step1 Host.exe)
        (fun s => AtStop s ∨ ∃ g', At2 k c.m0 fsz c.Out (c.heap 106) c106 (fact c PM 106) g' s) s :=
    fun hm hpc hok hσ hv => .done _ (.inr ⟨_, Call.step hPM hA1 hm hpc hok
      (fun q hq => .inl (List.mem_singleton.mp hq)) (by decide) (by rw [hσ]; rfl) (by decide) (by simp [Call.EdgeOk])
      (baseF_106 (B0.next hB0 hm (by rw [hσ]; rfl) (by rw [hσ]; rfl))
        (by simp only [gOf, sv, hσ, List.lookup, beq_self_eq_true, Option.getD_some]; exact hv))⟩)
  have hl2 : ∀ {n}, l2Words < n → ¬ c.a.N - c.a.start ≤ fit l3Words n → deepFit c.a.N n c.a.start = 1 :=
    fun {n} h hn => by
      unfold deepFit
      rw [ite_eq_right hn, fit_of_lt h]
  have v46 : (c66.envAt k (g66 g) st.data).vars 46 = udivW .W32 (BitVec.ofNat 64 131072) (g 29) := by
    show g66 g 46 = _
    simp only [g66]; rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  have v47 : (c66.envAt k (g66 g) st.data).vars 47 = umodW .W32 (BitVec.ofNat 64 131072) (g 29) := by
    show g66 g 47 = _
    simp only [g66]; rw [setG_ne (by decide), setG_ne (by decide), setG_eq]
  -- the division of `2^17` by `num_ntts` at 97, from a leaf at `num_ntts ≤ 2^17`
  have d97 : ∀ {S : SState} {s : MachineState} {qi ri : Nat}, Match E S s.data →
      s.pc = Host.addrOf (k + 97) → S.reg .rax = some (.lit 131072) → S.reg .rdx = some (.lit 0) →
      S.reg .rsi = some (.var 29) → (g 29).toNat ≤ 262144 →
      E.vars qi = udivW .W32 (BitVec.ofNat 64 131072) (g 29) →
      E.vars ri = umodW .W32 (BitVec.ofNat 64 131072) (g 29) →
      ∀ {w : List Leaf}, run code jt cuts 98 (afterDiv qi ri S) = some w →
      AllOf (fun lf => lf.stop.RetOk E k) w →
      AllOf (fun lf => ∀ st', lf.Holds E k st' → Eventually (step1 Host.exe)
        (fun s => AtStop s ∨ ∃ g', At2 k c.m0 fsz c.Out (c.heap 106) c106 (fact c PM 106) g' s) st') w →
      Eventually (step1 Host.exe)
        (fun s => AtStop s ∨ ∃ g', At2 k c.m0 fsz c.Out (c.heap 106) c106 (fact c PM 106) g' s) s := by
    intro S s qi ri hm hpc hax hdx hsi hle hq hrm w hw hret cont
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 97) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 131072 := hm.regs .rax _ hax
    have hrsi : d.regs.get64 .rsi = g 29 := (hm.regs .rsi _ hsi).trans e29
    exact Eventually.bind (step_div (Or.inl rfl) (i := qi) (j := ri) (placed_infix hk code_divP.2.1) hm
      (by rw [hm.regs .rdx _ hdx]; rfl) (by rw [hrsi]; exact num_low32 (by omega) hle)
      (by rw [hrax, hrsi]; exact hq) (by rw [hrax, hrsi]; exact hrm)) fun s' ⟨hps, hms⟩ =>
      walk_then hk hw hA1.wf hret (by rw [hps]) hms cont
  refine At2.walk (cuts := cuts) (jt := jt) hk hA1 w66 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- 1544, `assert_eq!(log_d, self.log_domain_size())`: the table's dimension is `N`, so no run
    obtain ⟨h0, -⟩ := hc
    change SBool.eval E (.not (.cmp .eq .W64 (.var 21) (.load 2 40 8))) = true at h0
    simp only [SBool.eval, Sym.eval, cmp_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    exact (h0 (BitVec.eq_of_toNat_eq (by rw [h21, Call.tbl_N hp hA1 ⟨rfl, rfl, fun q hq => List.mem_singleton.mp hq⟩ rfl]))).elim
  · -- 1549, `assert!(start <= log_d)`: no run
    obtain ⟨h0, -⟩ := hc
    change SBool.eval E (.cmp .ult .W64 (.var 21) (.var 2)) = true at h0
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_true_eq] at h0
    rw [h21, h2] at h0
    omega
  · -- 1911, the division by `num_ntts`, which is nonzero: no run
    obtain ⟨h0, -⟩ := hc
    change SBool.eval E (.cmp .eq .W64 (.bin .and .W64 (.var 29) (.var 29)) (.lit 0)) = true at h0
    simp only [SBool.eval, Sym.eval, cmp_eq, decide_eq_true_eq] at h0
    rw [ProverAsm.Commit.X64.Absorb.and_self_apply] at h0
    have := congrArg BitVec.toNat h0
    rw [e29, hn29] at this
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  · -- `log_d - start ≤ 1`, `num_ntts > 2^18`: `deep = 1`
    obtain ⟨h0, h1, -⟩ := hc
    dsimp only at h0 h1
    rw [le_eval, decide_eq_true_eq, hsub] at h0
    rw [gt_eval, decide_eq_true_eq] at h1
    simp only [Sym.eval, BitVec.toNat_ofNat] at h0 h1
    rw [e29, hn29] at h1
    refine go hm hpc w66_3 σ3 ?_
    show (BitVec.ofNat 64 1).toNat = _
    unfold deepFit
    rw [fit_of_lt (show l3Words < c.a.numNtts by unfold l3Words; omega), ite_eq_left (by omega)]
    rfl
  · -- `num_ntts > 2^17`, `log_d - start > 1`: `deep = 1`
    obtain ⟨h0, h1, h2', -⟩ := hc
    dsimp only at h0 h1 h2'
    rw [gt_eval, decide_eq_true_eq] at h0 h2'
    rw [le_eval, decide_eq_false_iff_not, hsub] at h1
    simp only [Sym.eval, BitVec.toNat_ofNat] at h0 h1 h2'
    rw [e29, hn29] at h0 h2'
    exact go hm hpc w66_4 σ4 (by
      rw [hl2 (by unfold l2Words; omega) (by rw [fit_of_lt (show l3Words < c.a.numNtts by unfold l3Words; omega)]; omega)]
      rfl)
  · -- 97 under `num_ntts ≤ 2^17` and `num_ntts > 2^18`: no run
    obtain ⟨h0, -, h2', -⟩ := hc
    dsimp only at h0 h2'
    rw [gt_eval, decide_eq_false_iff_not] at h0
    rw [gt_eval, decide_eq_true_eq] at h2'
    simp only [Sym.eval, BitVec.toNat_ofNat] at h0 h2'
    omega
  · -- 82, `num_ntts ≤ 2^18`
    obtain ⟨h0, -⟩ := hc
    dsimp only at h0
    rw [gt_eval, decide_eq_false_iff_not] at h0
    simp only [Sym.eval, BitVec.toNat_ofNat] at h0
    rw [e29] at h0
    have hle : (g 29).toNat ≤ 262144 := by omega
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 82) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 262144 := hm.regs .rax _ rax6
    have hrsi : d.regs.get64 .rsi = g 29 := (hm.regs .rsi _ rsi6).trans e29
    have v44 : (c66.envAt k (g66 g) st.data).vars 44 = udivW .W32 (BitVec.ofNat 64 262144) (g 29) := by
      show g66 g 44 = _
      simp only [g66]
      rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide),
        setG_ne (by decide), setG_eq]
    have v45 : (c66.envAt k (g66 g) st.data).vars 45 = umodW .W32 (BitVec.ofNat 64 262144) (g 29) := by
      show g66 g 45 = _
      simp only [g66]
      rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
    have v48 : (c66.envAt k (g66 g) st.data).vars 48 = udivW .W32 (BitVec.ofNat 64 131072) (g 29) := by
      show g66 g 48 = _
      simp only [g66]; rw [setG_ne (by decide), setG_eq]
    have v49 : (c66.envAt k (g66 g) st.data).vars 49 = umodW .W32 (BitVec.ofNat 64 131072) (g 29) := by
      show g66 g 49 = _
      simp only [g66]; rw [setG_eq]
    -- `fit L3 num_ntts`, the first budget's layers
    have hf3 : ((fitS (.var 44) (.var 15)).eval E).toNat = fit l3Words c.a.numNtts := by
      rw [fit_eval' (w := l3Words) (n := c.a.numNtts) (by
        show E.vars 44 = _
        rw [v44, udiv_num (by decide) (by omega), hn29]; rfl) (by decide), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := fit_lt (w := l3Words) (n := c.a.numNtts) (by decide); omega)]
    refine Eventually.bind (step_div (Or.inl rfl) (i := 44) (j := 45) (placed_infix hk code_divP.1) hm
      (by rw [hm.regs .rdx _ rdx6]; rfl) (by rw [hrsi]; exact num_low32 (by omega) hle)
      (by rw [hrax, hrsi]; exact v44) (by rw [hrax, hrsi]; exact v45)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hk w83 hA1.wf ⟨trivial, trivial, trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun s ⟨hm', hc', hpc'⟩ => ?_, fun s ⟨hm', hc', hpc'⟩ => ?_,
        fun s ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
    · -- `log_d - start ≤ fit L3`: `deep = fit L3`
      obtain ⟨h0', -⟩ := hc'
      dsimp only at h0'
      rw [le_eval, decide_eq_true_eq, hsub] at h0'
      change _ ≤ ((fitS (.var 44) (.var 15)).eval _).toNat at h0'
      rw [hf3] at h0'
      exact go hm' hpc' w83_0 σ83a (by rw [hf3]; unfold deepFit; rw [ite_eq_left h0'])
    · -- `num_ntts > 2^17`: `deep = 1`
      obtain ⟨h0', h1', -⟩ := hc'
      dsimp only at h0' h1'
      rw [gt_eval, decide_eq_true_eq] at h0'
      rw [le_eval, decide_eq_false_iff_not, hsub] at h1'
      change ¬ _ ≤ ((fitS (.var 44) (.var 15)).eval _).toNat at h1'
      rw [hf3] at h1'
      simp only [Sym.eval, BitVec.toNat_ofNat] at h0'
      rw [e29, hn29] at h0'
      exact go hm' hpc' w83_1 σ83b (by rw [hl2 (by unfold l2Words; omega) h1']; rfl)
    · -- 97: `num_ntts ≤ 2^17`, `log_d - start > fit L3`: `deep = fit L2`
      obtain ⟨-, h1', -⟩ := hc'
      dsimp only at h1'
      rw [le_eval, decide_eq_false_iff_not, hsub] at h1'
      change ¬ _ ≤ ((fitS (.var 44) (.var 15)).eval _).toNat at h1'
      rw [hf3] at h1'
      exact d97 hm' hpc' rax83 rdx83 rsi83 hle v48 v49 w98b ⟨trivial, trivial⟩
        ⟨fun s ⟨hm'', _, hpc''⟩ => go hm'' hpc'' w98b_0 σ98 (by
          rw [fit_eval' (w := l2Words) (n := c.a.numNtts) (by
            show E.vars 48 = _
            rw [v48, udiv_num (by decide) (by omega), hn29]; rfl) (by decide), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by have := fit_lt (w := l2Words) (n := c.a.numNtts) (by decide); omega)]
          unfold deepFit
          rw [ite_eq_right h1']), trivial⟩

end

end

end ProverX64V3Clmul.Ntt.Transform
