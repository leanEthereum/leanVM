module

public import ProverX64V3Clmul.Ntt.Transform.Edge
public import ProverX64V3Clmul.Ntt.Transform.Walks
public import ProverX64V3Clmul.Ntt.Transform.Stops
public import ProverAsm.Commit.X64.Keep.PlanArith
public import ProverAsm.Bus.X64.Coarsen.Exit

/-!
# `transform`: from the entry to `.L…_11` (`c66`)

`entry_step`: the entry's walk (`wE`) divides the message's length by the lane count (`divq %rcx` at 25,
or `divl %ecx` at 48 when both are below `2^32`), the quotient `2^(N - start)` (the message's rows,
`TransformPre`), and goes on to `c66` with `log_d = start + tz(rows) = N` (`P66`). Its panics (1914, the lane
count zero; 1538, the rows not a power of two, `popcnt_pow`) are refuted from the precondition. Before the
walk the entry's ghosts 40 to 43 are set to the divisions' results (`At2.update`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat inRange_add)
open ProverAsm.Commit.X64.Keep (ctz_pow add_nat udiv32_nat)
open ProverAsm.Commit.X64.Absorb (div64_apply low32_ne)
open ProverX64V3Clmul.Ntt.AdditiveNttF64Transform

set_option Elab.async false

@[expose] public section

namespace Call

variable [Kraken.Labels] (c : Call)

/-- **Memory as at the entry** but in the frame's `624` bytes below the return address. -/
def Fr0 (d : MachineData) : Prop :=
  SameOutside c.m0.dmem d.dmem fun p => InRange (rspOf c.m0 - BitVec.ofNat 64 fsz) fsz p

/-- **At `.L…_11`** (`c66`): the message's rows (ghost `20`) `2^(N - start)`, `log_d` (`21`) `N`,
`num_ntts` (`29`). -/
def P66 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ c.Fr0 d ∧ (g 20).toNat = 2 ^ (c.a.N - c.a.start) ∧ (g 21).toNat = c.a.N ∧
    (g 29).toNat = c.a.numNtts

end Call

section
variable [Host] {k : Nat} {c : Call}

/-- The entry's ghosts with the divisions' results. -/
abbrev g1 (c : Call) : Nat → BitVec 64 :=
  setG (setG (setG (setG (g0 c.m0) 40 (BitVec.ofNat 64 (c.a.msg.length / c.a.nLanes))) 41
    (BitVec.ofNat 64 (c.a.msg.length % c.a.nLanes))) 42 (BitVec.ofNat 64 (c.a.msg.length / c.a.nLanes))) 43
    (BitVec.ofNat 64 (c.a.msg.length % c.a.nLanes))

theorem g1_low {j : Nat} (hj : j < 40) : g1 c j = g0 c.m0 j := by
  simp only [g1]
  rw [setG_ne (by omega), setG_ne (by omega), setG_ne (by omega), setG_ne (by omega)]

/-- **The edge into `c66`** from a leaf of the entry's walks, the quotient in ghost `q`. -/
theorem Pre.e66 (h : Pre c) {S : SState} {s : MachineState} {q : Nat}
    (hA : At2 k c.m0 fsz c.Out (c.heap 0) entry (fun _ _ => True) (g1 c) ⟨c.m0, Host.addrOf k⟩)
    (hm : Match (entry.envAt k (g1 c) c.m0) S s.data) (hpc : s.pc = Host.addrOf (k + c66.i))
    (hok : edgeOk2 (σ66 q) entry c66 6 S limF = true)
    (hq : g1 c q = BitVec.ofNat 64 (c.a.msg.length / c.a.nLanes)) :
    ∃ g, At2 k c.m0 fsz c.Out (c.heap 66) c66 c.P66 g s := by
  obtain ⟨ev, tb, -, hrdx, hwin, hrcx, hs1, hsN, hN63, hr8, -, -, h16, h24, hlen, hnl0, -, hmap8, -, ⟨hall, hpw⟩,
    -⟩ := h.args
  obtain ⟨hS0, hS1, -⟩ := h.stackOk
  have hst := h.stack
  have hf : fsz = 624 := rfl
  have hfr : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz := toNat_sub_ofNat (by omega)
  have hw : writesWithin S limF = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have h17 : g1 c 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := (g1_low (by decide)).trans g0_17
  have hreg := entry_regions (k := k) (m0 := c.m0) (d := c.m0)
  -- the stack argument's word
  have hsk : (off (rspOf c.m0) 8, 8) ∈ ((off (rspOf c.m0) 8, 8) :: (c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
      tableRegions transformTables ++ inlineDispatchRegions c.sc transformVtables)) := List.mem_cons_self
  have hnw8 : NoWrap (off (rspOf c.m0) 8) 8 := (hall _ hsk).1.1
  have e8 : (off (rspOf c.m0) 8).toNat = ((rspOf c.m0).toNat + 8) % 2 ^ 64 := by
    simp only [off, BitVec.toNat_add, BitVec.toNat_ofNat]
  let env := entry.envAt k (g1 c) c.m0
  have hb0 : env.base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
    (Env.base_eq (n := fsz + 8) (by show (entry.regions (g1 c))[0]? = _; rw [Cut.regions_get]; rfl)).trans h17
  have h19 : gOf (σ66 q) env 19 = off (rspOf c.m0) 8 := by
    show env.base 0 + BitVec.ofInt 64 632 = _
    rw [hb0]
    simp only [off, hf]
    rw [show BitVec.ofInt 64 632 = 632#64 from rfl]
    bv_omega
  have hrs : c66.rs = [(17, fsz + 8), (Reg64.rdx.idx, 33), (Reg64.rsi.idx, 48), (Reg64.r8.idx, 32),
      (Reg64.rdi.idx, 48), (18, 20), (19, 8)] := rfl
  have e17 : gOf (σ66 q) env 17 = g1 c 17 := by simp only [gOf, sv, σ66, List.lookup]; rfl
  refine ⟨_, Call.next hA ⟨rfl, rfl, fun q hq => by simp [entry, Cut2.entry] at hq⟩ ⟨rfl, rfl, fun q hq => ?_⟩ rfl hm
    hpc hok (fun q hq => .inl (List.mem_singleton.mp hq)) (by decide) ?fr ?al (fun q hq => by simp [c66, base, baseT] at hq) ?P⟩
  · simp only [c66, base, baseT, List.mem_singleton] at hq
    exact hq
  case fr =>
    intro r hr b n hb
    have hb' : (c66.regions (gOf (σ66 q) env))[r]? = some (b, n) := hb
    rw [Cut.regions_get, hrs] at hb'
    obtain rfl : r = 6 := by
      match r, hb' with
      | 6, _ => rfl
      | r + 7, hb' => simp at hb'
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => omega
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨hb6, rfl⟩ := hb'
    rw [h19] at hb6
    subst hb6
    refine ⟨fun i hi => (hA.kept.trans (hm.kept_ro hA.wf)) _ (hmap8 i hi), hnw8, fun r2 b2 n2 hne hb2 hro => ?_,
      fun _ i hi hout => hout ⟨_, List.mem_cons_self, ?_⟩, fun hb => by simp [c66, base, baseT, entry, Cut2.entry] at hb⟩
    · -- region 6 apart from the frame (0), the source (3), the result (4): the others are read-only
      have hro' : r2 ∉ c66.ro := by
        rcases hro with h | h
        · exact absurd (by simp [c66, base, baseT]) h
        · exact h
      have hb2' : (c66.regions (gOf (σ66 q) env))[r2]? = some (b2, n2) := hb2
      rw [Cut.regions_get, hrs] at hb2'
      have hpw' := (List.pairwise_cons.mp hpw).1
      match r2, hb2' with
      | 0, hb2' =>
        simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [e17, h17]
        unfold Apart
        rw [e8, hfr]
        simp only [hf]
        omega
      | 3, hb2' =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        have e3 : gOf (σ66 q) env Reg64.r8.idx = reg c.m0 .r8 := by
          simp only [gOf, sv, σ66, List.lookup]
          exact (g1_low (by decide)).trans (g0_reg .r8)
        rw [e3, hr8]
        exact hpw' (c.a.src, 32) (List.mem_append_left _ (List.mem_append_left _ (by simp [TransformArgs.regions])))
      | 4, hb2' =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        have e5 : gOf (σ66 q) env Reg64.rdi.idx = reg c.m0 .rdi := by
          simp only [gOf, sv, σ66, List.lookup]
          exact (g1_low (by decide)).trans (g0_reg .rdi)
        rw [e5]
        exact hpw' (reg c.m0 .rdi, 48) (List.mem_append_left _ (List.mem_append_left _ (by simp [TransformArgs.regions])))
      | 6, _ => exact absurd rfl hne
      | 1, _ => exact absurd (by simp [c66, base, baseT]) hro'
      | 2, _ => exact absurd (by simp [c66, base, baseT]) hro'
      | 5, _ => exact absurd (by simp [c66, base, baseT]) hro'
      | r + 7, hb2' => simp at hb2'
    · -- not outer memory: inside the frame's region with the stack argument
      simp only [InRange, off, hf]
      bv_omega
  case al =>
    intro x hx
    simp only [c66, base, baseT, stkA, List.mem_singleton] at hx
    subst hx
    have hB0 : (c66.envAt k (gOf (σ66 q) env) s.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
      (Env.base_eq (n := fsz + 8) (by
        show (c66.regions _)[0]? = _; rw [Cut.regions_get, hrs]; rfl)).trans (e17.trans h17)
    have hB6 : (c66.envAt k (gOf (σ66 q) env) s.data).base 6 = off (rspOf c.m0) 8 :=
      (Env.base_eq (n := 8) (by show (c66.regions _)[6]? = _; rw [Cut.regions_get, hrs]; rfl)).trans h19
    show (c66.envAt k _ s.data).base 0 + BitVec.ofInt 64 632 = (c66.envAt k _ s.data).base 6 + BitVec.ofInt 64 0
    rw [hB0, hB6]
    simp only [off, hf]
    rw [show BitVec.ofInt 64 632 = 632#64 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl]
    bv_omega
  case P =>
    have hlt : c.a.msg.length < 2 ^ 64 := h16.1
    have hq' : c.a.msg.length / c.a.nLanes = 2 ^ (c.a.N - c.a.start) := by
      rw [hlen, Nat.mul_div_cancel_left _ hnl0]
    have hpow : 2 ^ (c.a.N - c.a.start) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    refine ⟨hm.df.trans h.df, fun a ha => ?_, ?_, ?_, ?_⟩
    · refine (hm.sameOutside_within hA.wf hw a fun ⟨x, hx, b, sz, hb, h1, h2⟩ => ha ?_)
      simp only [limF, List.mem_singleton] at hx
      subst hx
      have hb' : (entry.regions (g1 c))[0]? = some (b, sz) := hb
      rw [Cut.regions_get] at hb'
      simp only [entry, Cut2.entry, Cut.entry, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
        Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [h17, hfr] at h1 h2
      rw [inRange_iff (by rw [hfr]; omega), hfr]
      simp only at h1 h2
      omega
    · show (g1 c q).toNat = _
      rw [hq, BitVec.toNat_ofNat, hq', Nat.mod_eq_of_lt hpow]
    · show (BinOp.apply .add .W64 (g1 c 2) (UnOp.apply .ctz .W64 (g1 c q))).toNat = _
      have e2 : g1 c 2 = BitVec.ofNat 64 c.a.start := by
        rw [g1_low (by decide), show (2 : Nat) = Reg64.rcx.idx from rfl, g0_reg]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show c.a.start ≤ 63 by omega) (by decide))]
        exact hrcx
      rw [e2, hq, hq', ctz_pow (by omega), add_nat, BitVec.toNat_ofNat, Nat.add_sub_cancel' hsN,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (show c.a.N < 64 by omega) (by decide))]
    · show (env.load 1 16 8).toNat = _
      have hb1 : env.regions[1]? = some (reg c.m0 .rdx, 33) :=
        (regions_at (A := entry) (r := 1) (j := Reg64.rdx.idx) (n := 33) rfl).trans
          (by rw [g1_low (by decide), g0_reg])
      have hu : UsizeAt env.mem0 (reg c.m0 .rdx + BitVec.ofNat 64 16) c.a.numNtts := by
        rw [hrdx]
        exact hwin.2.2.1
      rw [ProverAsm.Bus.X64.Coarsen.load_usize hb1 hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwin.2.2.1.1]


omit [Host] in
/-- A power of two below `2^64` has one bit set (`popcnt`, 32-bit compare). -/
theorem popcnt_pow {k : Nat} (hk : k < 64) :
    CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (2 ^ k))) (BitVec.ofNat 64 1) = true := by
  have h : ∀ k < 64,
      CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (BitVec.ofNat 64 (2 ^ k))) (BitVec.ofNat 64 1) = true := by
    decide +kernel
  exact h k hk

/-- **From the entry**: to `c66` or a stop. -/
theorem Pre.entry_step (hp : Placed code k) (h : Pre c) :
    Eventually (step1 Host.exe) (fun s => AtStop s ∨ ∃ g, At2 k c.m0 fsz c.Out (c.heap 66) c66 c.P66 g s)
      ⟨c.m0, Host.addrOf k⟩ := by
  obtain ⟨-, -, -, -, -, -, -, hsN, hN63, hr8, -, -, h16, h24, hmsg, hnl0, -⟩ := h.args
  have hrows : c.a.msg.length / c.a.nLanes = 2 ^ (c.a.N - c.a.start) := by
    rw [hmsg, Nat.mul_div_cancel_left _ hnl0]
  obtain ⟨f40, f41, f42, f43⟩ := entry_free
  have hA0 := h.entry_at (k := k)
  have hA1 : At2 k c.m0 fsz c.Out (c.heap 0) entry (fun _ _ => True) (g1 c) ⟨c.m0, Host.addrOf k⟩ :=
    At2.update (At2.update (At2.update (At2.update hA0 (by decide) (by decide) f40 (fun _ => Iff.rfl) trivial)
      (by decide) (by decide) f41 (fun _ => Iff.rfl) trivial) (by decide) (by decide) f42
      (fun _ => Iff.rfl) trivial) (by decide) (by decide) f43 (fun _ => Iff.rfl) trivial
  let env := entry.envAt k (g1 c) c.m0
  have hlen : c.a.msg.length < 2 ^ 64 := h16.1
  have hnl : c.a.nLanes < 2 ^ 64 := h24.1
  have hb3 : env.regions[3]? = some (c.a.src, 32) :=
    (regions_at (A := entry) (r := 3) (j := Reg64.r8.idx) (n := 32) rfl).trans
      (by rw [g1_low (by decide), g0_reg]; exact congrArg (fun x => some (x, 32)) hr8)
  have l16 : env.load 3 16 8 = BitVec.ofNat 64 c.a.msg.length := ProverAsm.Bus.X64.Coarsen.load_usize hb3 h16
  have l24 : env.load 3 24 8 = BitVec.ofNat 64 c.a.nLanes := ProverAsm.Bus.X64.Coarsen.load_usize hb3 h24
  obtain ⟨rax1, rdx1, rcx1⟩ := wE_regs
  have v40 : env.vars 40 = BitVec.ofNat 64 (c.a.msg.length / c.a.nLanes) := by
    show g1 c 40 = _; simp only [g1]; rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  have v41 : env.vars 41 = BitVec.ofNat 64 (c.a.msg.length % c.a.nLanes) := by
    show g1 c 41 = _; simp only [g1]; rw [setG_ne (by decide), setG_ne (by decide), setG_eq]
  have v42 : env.vars 42 = BitVec.ofNat 64 (c.a.msg.length / c.a.nLanes) := by
    show g1 c 42 = _; simp only [g1]; rw [setG_ne (by decide), setG_eq]
  have v43 : env.vars 43 = BitVec.ofNat 64 (c.a.msg.length % c.a.nLanes) := by
    show g1 c 43 = _; simp only [g1]; rw [setG_eq]
  refine At2.walk (cuts := cuts) (jt := jt) hp hA1 wE ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => (by
      -- 1914, the division by `n_lanes`, which is nonzero: no run
      exfalso
      obtain ⟨h0, -⟩ := hc
      have h0' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 3 24 8) (env.load 3 24 8))
          (BitVec.ofNat 64 0) = true := h0
      rw [ProverAsm.Commit.X64.Absorb.and_self_apply, ProverAsm.Commit.X64.Absorb.eq_apply, decide_eq_true_eq,
        l24] at h0'
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mod_eq_of_lt hnl] at h0'
      omega), fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- `divl %ecx` (48): both operands below `2^32`
    have hc1 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (env.load 3 16 8)
        (env.load 3 24 8)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hc.1
    rw [l16, l24, ProverAsm.Commit.X64.Absorb.shr_or_eq_zero hlen hnl, decide_eq_true_eq] at hc1
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 48) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 c.a.msg.length := (hm.regs .rax _ rax1).trans l16
    have hrcx : d.regs.get64 .rcx = BitVec.ofNat 64 c.a.nLanes := (hm.regs .rcx _ rcx1).trans l24
    have hrdx : d.regs.get64 .rdx = 0 := hm.regs .rdx _ rdx1
    obtain ⟨hq, hr⟩ := udiv32_nat hc1.1 hc1.2
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 42) (j := 43)
      (placed_infix hp code_divE.2) hm (by rw [hrdx]; rfl) (by rw [hrcx]; exact low32_ne hc1.2 hnl0)
      (by rw [hrax, hrcx, hq]; exact v42) (by rw [hrax, hrcx, hr]; exact v43)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hp w49 hA1.wf ⟨trivial, trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun s ⟨hm', hc', hpc'⟩ => (by
        -- 1538, the rows of a lane not a power of two: no run
        exfalso
        obtain ⟨h0, -⟩ := hc'
        change (!(CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (env.vars 42)) (BitVec.ofNat 64 1))) = true at h0
        rw [v42, hrows, popcnt_pow (by omega)] at h0
        exact absurd h0 (by decide)),
        fun s ⟨hm', _, hpc'⟩ => (Eventually.done _ (.inr (h.e66 hA1 hm' hpc' w49_1 v42))), trivial⟩
  · -- `divq %rcx` (25)
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 25) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 c.a.msg.length := (hm.regs .rax _ rax1).trans l16
    have hrcx : d.regs.get64 .rcx = BitVec.ofNat 64 c.a.nLanes := (hm.regs .rcx _ rcx1).trans l24
    have hrdx : d.regs.get64 .rdx = 0 := hm.regs .rdx _ rdx1
    obtain ⟨hq, hr⟩ := div64_apply _ _ hlen hnl
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 40) (j := 41)
      (placed_infix hp code_divE.1) hm (by rw [hrdx]; rfl)
      (by rw [hrcx]; exact ProverAsm.Commit.X64.Absorb.ofNat_ne hnl hnl0)
      (by rw [hrax, hrcx, hq]; exact v40) (by rw [hrax, hrcx, hr]; exact v41)) fun s' ⟨hps, hms⟩ => ?_
    refine walk_then hp w26 hA1.wf ⟨trivial, trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun s ⟨hm', _, hpc'⟩ => (Eventually.done _ (.inr (h.e66 hA1 hm' hpc' w26_0 v40))),
        fun s ⟨hm', hc', hpc'⟩ => (by
          -- 1538, as from 48
          exfalso
          obtain ⟨h0, -⟩ := hc'
          change CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 (env.vars 40)) (BitVec.ofNat 64 1) = false at h0
          rw [v40, hrows, popcnt_pow (by omega)] at h0
          exact absurd h0 (by decide)), trivial⟩
end

end

end ProverX64V3Clmul.Ntt.Transform
