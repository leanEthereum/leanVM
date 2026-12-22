module

public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.Div
public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# A ghost no cut mentions: the divisions' quotient and remainder; a panic's return address

`step_div` (`Elf.X64.Sym.Div`) states a `div`'s result as two variables of the environment, which at a
cut are its ghosts. A cut that does not mention ghost `j` (`stFree`: no symbolic value of its state reads
variable `j`, no region's base is `j`) holds with ghost `j` set to any value (`At2.update`). So before a
walk that reaches a division, the cut's ghosts `40` and `41` are set to the quotient and the remainder,
and the walk goes on from the state `step_div` leaves in the same environment.

The same argument for the environment's return address (`Match.ret`) lets a panic's block be walked on
its own (`panic_walk`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

mutual
/-- `s` does not read variable `j`. -/
def symFree (j : Option Nat) : Sym → Bool
  | .var i => some i != j
  | .retAddr => false
  | .loadx _ _ idx _ => symFree j idx
  | .bin _ _ a b => symFree j a && symFree j b
  | .un _ _ a => symFree j a
  | .tern _ _ a b c => symFree j a && symFree j b && symFree j c
  | .ite c a b => sboolFree j c && symFree j a && symFree j b
  | _ => true

/-- `b` does not read variable `j`. -/
def sboolFree (j : Option Nat) : SBool → Bool
  | .not b => sboolFree j b
  | .and b c => sboolFree j b && sboolFree j c
  | .or b c => sboolFree j b && sboolFree j c
  | .beq b c => sboolFree j b && sboolFree j c
  | .ite c a b => sboolFree j c && sboolFree j a && sboolFree j b
  | .cmp _ _ a b => symFree j a && symFree j b
  | .msb _ a => symFree j a
  | _ => true
end

/-- An optional boolean does not read variable `j`. -/
def optFree (j : Option Nat) : Option SBool → Bool
  | some b => sboolFree j b
  | none => true

/-- No symbolic value of `S` reads variable `j`. -/
def stFree (j : Option Nat) (S : SState) : Bool :=
  S.regs.all (fun o => o.all (symFree j)) && optFree j S.flags.cf && optFree j S.flags.zf &&
    optFree j S.flags.sf && optFree j S.flags.of && S.mem.all (fun w => symFree j w.v) &&
    S.bounds.all (fun p => symFree j p.1) && S.aliases.all (fun p => symFree j p.1) &&
    S.known.all (fun w => symFree j w.v) && S.vregs.all (fun p => p.2.all (symFree j))

section
variable [Kraken.Labels] {env : Env} {v : Nat → BitVec 64} {j : Option Nat} {ra : BitVec 64}

mutual
theorem eval_free (hv : ∀ i, some i ≠ j → v i = env.vars i) :
    ∀ s : Sym, symFree j s = true → s.eval { env with vars := v, ret := ra } = s.eval env
  | .lit _, _ => rfl
  | .reg _, _ => rfl
  | .var i, h => hv i (by simpa [symFree] using h)
  | .ptr _ _, _ => rfl
  | .label _, _ => rfl
  | .load _ _ _, _ => rfl
  | .loadx r off idx n, h => by
    simp only [symFree] at h
    simp only [Sym.eval]
    rw [eval_free hv idx h]
    rfl
  | .retAddr, h => absurd h (by simp [symFree])
  | .vreg _ _, _ => rfl
  | .bin op w a b, h => by
    simp only [symFree, Bool.and_eq_true] at h
    simp only [Sym.eval]
    rw [eval_free hv a h.1, eval_free hv b h.2]
  | .un op w a, h => by
    simp only [symFree] at h
    simp only [Sym.eval]
    rw [eval_free hv a h]
  | .tern op w a b c, h => by
    simp only [symFree, Bool.and_eq_true] at h
    simp only [Sym.eval]
    rw [eval_free hv a h.1.1, eval_free hv b h.1.2, eval_free hv c h.2]
  | .ite c a b, h => by
    simp only [symFree, Bool.and_eq_true] at h
    simp only [Sym.eval]
    rw [evalB_free hv c h.1.1, eval_free hv a h.1.2, eval_free hv b h.2]

theorem evalB_free (hv : ∀ i, some i ≠ j → v i = env.vars i) :
    ∀ b : SBool, sboolFree j b = true → b.eval { env with vars := v, ret := ra } = b.eval env
  | .lit _, _ => rfl
  | .not b, h => by
    simp only [sboolFree] at h
    simp only [SBool.eval]
    rw [evalB_free hv b h]
  | .and b c, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [evalB_free hv b h.1, evalB_free hv c h.2]
  | .or b c, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [evalB_free hv b h.1, evalB_free hv c h.2]
  | .beq b c, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [evalB_free hv b h.1, evalB_free hv c h.2]
  | .ite c a b, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [evalB_free hv c h.1.1, evalB_free hv a h.1.2, evalB_free hv b h.2]
  | .cmp op w a b, h => by
    simp only [sboolFree, Bool.and_eq_true] at h
    simp only [SBool.eval]
    rw [eval_free hv a h.1, eval_free hv b h.2]
  | .msb w a, h => by
    simp only [sboolFree] at h
    simp only [SBool.eval]
    rw [eval_free hv a h]
  | .flagCF, _ => rfl
  | .flagZF, _ => rfl
  | .flagSF, _ => rfl
  | .flagOF, _ => rfl
end

theorem optFree_eval (hv : ∀ i, some i ≠ j → v i = env.vars i) {o : Option SBool} (h : optFree j o = true)
    {b : SBool} (hb : o = some b) : b.eval { env with vars := v, ret := ra } = b.eval env := by
  subst hb
  exact evalB_free hv b h

omit [Kraken.Labels] in
theorem findWrite_mem {r i : Nat} :
    ∀ {ws : List Write} {s : Sym} {t : Nat}, findWrite r i ws = some (s, t) → ∃ w ∈ ws, w.v = s
  | [], _, _, h => by cases h
  | w :: ws, s, t, h => by
    unfold findWrite at h
    split at h
    · cases h
      exact ⟨w, List.mem_cons_self, rfl⟩
    · obtain ⟨w', hw', he⟩ := findWrite_mem h
      exact ⟨w', List.mem_cons_of_mem _ hw', he⟩

omit [Kraken.Labels] in
theorem vlaneAt_free {ls : List Sym} (h : ls.all (symFree j) = true) (i : Nat) :
    symFree j (vlaneAt ls i) = true := by
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD]
  cases hg : ls[i]? with
  | none => rfl
  | some s => exact List.all_eq_true.mp h s (List.mem_of_getElem? hg)

/-- **A state that does not read variable `j` describes the machine for any value of it.** -/
theorem Match.vars {S : SState} {m : MachineData} (hm : Match env S m) (hS : stFree j S = true)
    (hv : ∀ i, some i ≠ j → v i = env.vars i) : Match { env with vars := v, ret := ra } S m := by
  simp only [stFree, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr, hcf⟩, hzf⟩, hsf⟩, hof⟩, hmem⟩, hbd⟩, hal⟩, hkn⟩, hvr⟩ := hS
  refine ⟨fun r s h => ?_, ?_, hm.regions, fun r b n hb i hi => ?_, hm.labels, fun x n h => ?_,
    fun x r o h => ?_, hm.outside, fun w hw i hi => ?_, hm.roRegions, fun r ls h => ?_, hm.df⟩
  · have hs : symFree j s = true := by
      unfold SState.reg at h
      cases hg : S.regs[r.idx]? with
      | none => rw [hg] at h; cases h
      | some o =>
        rw [hg] at h
        have := hr o (List.mem_of_getElem? hg)
        simp only [Option.getD_some] at h
        subst h
        simpa using this
    rw [hm.regs r s h, eval_free hv s hs]
  · obtain ⟨h1, h2, h3, h4⟩ := hm.flags
    exact ⟨fun b hb => (h1 b hb).trans (optFree_eval hv hcf hb).symm,
      fun b hb => (h2 b hb).trans (optFree_eval hv hzf hb).symm,
      fun b hb => (h3 b hb).trans (optFree_eval hv hsf hb).symm,
      fun b hb => (h4 b hb).trans (optFree_eval hv hof hb).symm⟩
  · rw [hm.mem r b n hb i hi]
    unfold memByte
    cases hf : findWrite r i S.mem with
    | none => rfl
    | some p =>
      obtain ⟨s, t⟩ := p
      obtain ⟨w, hw, rfl⟩ := findWrite_mem hf
      simp only
      rw [eval_free hv w.v (hmem w hw)]
  · rw [eval_free hv x (hbd _ h)]; exact hm.bounds x n h
  · rw [eval_free hv x (hal _ (mem_of_lookup h))]; exact hm.aliases x r o h
  · rw [eval_free hv w.v (hkn w hw)]; exact hm.known w hw i hi
  · intro i hi
    rw [eval_free hv _ (vlaneAt_free (List.all_eq_true.mpr (hvr _ (vlookup_mem h))) i)]
    exact hm.vregs r ls h i hi

/-- **A state that does not read the return address describes the machine for any.** -/
theorem Match.ret {S : SState} {m : MachineData} (hm : Match env S m) (hS : stFree none S = true) :
    Match { env with ret := ra } S m :=
  Match.vars (v := env.vars) hm hS fun _ _ => rfl

end

/-! ## A panic's block

A call's leaf needs the environment's return address to be the call's (`Stop.RetOk`), so a walk reaching
calls that return to different places does not go through. `absorb` has ten panic blocks, reached from
most cuts; `cuts` lists their starts (`panics`), so that a walk stops there, and the block is walked on its
own (a few moves and the call) in the environment with that return address (`panic_walk`). -/

section
variable [Host] {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {k : Nat} {env : Env}

/-- **A panic's block**: from a state that does not read the return address, a walk whose only leaf
calls a stop entry reaches a stop. -/
theorem panic_walk (hp : Placed code k) (hwf : env.WFRo) {S : SState} (hS : stFree none S = true)
    {j r : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label}
    (hw : run code jt cuts j S = some [⟨cs, S', .call l r⟩]) (hl : l ∈ ProverAsm.Runtime.stopEntries)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (hm : Match env S st.data)
    {R : MachineState → Prop} :
    Eventually (step1 Host.exe) (fun s => ProverAsm.Runtime.AtStop s ∨ R s) st :=
  walk_then (env := { env with ret := (Host.addrOf (k + r)).toBitVec }) hp hw
    ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩ ⟨rfl, trivial⟩ hpc (Match.ret hm hS)
    ⟨fun _ ⟨_, _, hpc'⟩ => .done _ (.inl ⟨l, hl, hpc'.1⟩), trivial⟩

end

/-! ## The divisions' arithmetic -/

/-- A `div` directive of the placed code is an infix of the program. -/
theorem div_at [Host] {code : List Directive} {k i : Nat} (hp : Placed code k) {w : Width} {r : Reg64}
    (h : code[i]? = some (divDir w r)) : [divDir w r].IsInfixAt Host.prog (k + i) :=
  List.IsInfixAt.trans (List.isInfixAt_iff_getElem?.mpr fun j hj => by
    obtain rfl : j = 0 := by simpa using hj
    simpa using h) hp.1 (List.cons_ne_nil _ _)

/-- `x << 3`, below `2^64`. -/
theorem shl3_apply {x : Nat} (hx : 8 * x < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * x) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x * 2 ^ 3 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hx]
  omega

/-- The test of the 32-bit path: both operands below `2^32`. -/
theorem shr_or_eq_zero {n w : Nat} (hn : n < 2 ^ 64) (hw : w < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 n)
      (BitVec.ofNat 64 w)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) =
      decide (n < 2 ^ 32 ∧ w < 2 ^ 32) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, shiftCount]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  rw [show (BitVec.toNat (low .W8 (BitVec.ofNat 64 32)) &&& shiftMask .W64) = 32 from rfl]
  show ((BitVec.ofNat 64 n ||| BitVec.ofNat 64 w) >>> (32 : Nat)).toNat =
    (0 : BitVec 64).toNat ↔ _
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hw]
  rw [Nat.shiftRight_eq_div_pow, show BitVec.toNat (0 : BitVec 64) = 0 from rfl,
    Nat.div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · simp at h
    · exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩
  · intro h
    exact Or.inr (Nat.or_lt_two_pow h.1 h.2)

/-- The 64-bit division's results. -/
theorem div64_apply (n w : Nat) (hn : n < 2 ^ 64) (hw : w < 2 ^ 64) :
    udivW .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n / w) ∧
      umodW .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n % w) := by
  simp [udivW, umodW, low, Width.bits, Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show w < 18446744073709551616 by omega)]

/-- The 32-bit division's results. -/
theorem div32_apply (n w : Nat) (hn : n < 2 ^ 32) (hw : w < 2 ^ 32) :
    udivW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 w) =
      BitVec.ofNat 64 (n / w) ∧
      umodW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 w) =
        BitVec.ofNat 64 (n % w) := by
  simp [udivW, umodW, UnOp.apply, low, ext, Width.bits,
    Nat.mod_eq_of_lt (show n < 4294967296 by omega), Nat.mod_eq_of_lt (show w < 4294967296 by omega)]

/-- The low 32 bits of a value below `2^32`. -/
theorem trunc32_apply {n : Nat} (hn : n < 2 ^ 32) :
    UnOp.apply .trunc .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, low, ext, Width.bits, Nat.mod_eq_of_lt (show n < 4294967296 by omega)]

/-- The low 32 bits of a nonzero value below `2^32` are not zero. -/
theorem low32_ne {n : Nat} (hn : n < 2 ^ 32) (h0 : 0 < n) : low .W32 (BitVec.ofNat 64 n) ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this
  change n % 2 ^ 64 % 2 ^ 32 = 0 at this
  omega

/-- A nonzero value below `2^64` is not zero. -/
theorem ofNat_ne {n : Nat} (hn : n < 2 ^ 64) (h0 : 0 < n) : low .W64 (BitVec.ofNat 64 n) ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [low_W64, BitVec.toNat_ofNat] at this
  change n % 2 ^ 64 = 0 at this
  omega

/-! ## The shape checks' arithmetic -/

/-- A 64-bit `==`. -/
theorem eq_apply (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]

/-- `test x, x`'s operand. -/
theorem and_self_apply (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply]

/-- A 64-bit product that does not wrap. -/
theorem mul_apply_toNat {a b : BitVec 64} (h : a.toNat * b.toNat < 2 ^ 64) :
    (BinOp.apply .mul .W64 a b).toNat = a.toNat * b.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt h

/-- A 64-bit logical right shift by a count below 64. -/
theorem shr_apply_toNat (x : BitVec 64) {c : Nat} (hc : c < 64) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 c)).toNat = x.toNat >>> c := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 c) = c := by
    unfold shiftCount shiftMask
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  exact BitVec.toNat_ushiftRight x c

/-- `min(x, 256)` by a compare and a `cmov`. -/
theorem min256_toNat (x : BitVec 64) :
    (if CmpOp.apply .ult .W64 x (BitVec.ofNat 64 256) = true then x else BitVec.ofNat 64 256).toNat =
      min x.toNat 256 := by
  by_cases hx : x.toNat < 256
  · rw [ite_eq_left (by simpa [CmpOp.apply, BitVec.ult] using hx)]
    omega
  · rw [ite_eq_right (by simpa [CmpOp.apply, BitVec.ult] using hx)]
    simp only [BitVec.toNat_ofNat]
    omega

/-- A value is the literal of its number. -/
theorem eq_ofNat_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  subst h; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The ghosts `g` with ghost `j` set to `x`. -/
def setG (g : Nat → BitVec 64) (j : Nat) (x : BitVec 64) (i : Nat) : BitVec 64 := if i = j then x else g i

theorem setG_ne {g : Nat → BitVec 64} {j i : Nat} {x : BitVec 64} (h : i ≠ j) : setG g j x i = g i :=
  ite_eq_right_iff.mpr fun h' => absurd h' h

theorem setG_eq {g : Nat → BitVec 64} {j : Nat} {x : BitVec 64} : setG g j x j = x := ite_eq_left_iff.mpr fun h => absurd rfl h

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {j : Nat} {x : BitVec 64}

omit [Host] in
theorem regions_update (hrs : ∀ p ∈ c.rs, p.1 ≠ j) : c.regions (setG g j x) = c.regions g :=
  List.map_congr_left fun p hp => by rw [setG_ne (hrs p hp)]

/-- The cut's environment with ghost `j` set: its variables, the rest as before. -/
theorem envAt_update (hrs : ∀ p ∈ c.rs, p.1 ≠ j) (d : MachineData) :
    c.envAt k (setG g j x) d = { c.envAt k g d with vars := setG g j x } := by
  unfold Cut.envAt Cut.env Env.ofMachine
  rw [regions_update hrs]

/-- **A cut that does not mention ghost `j` holds with it set to any value**, its facts and its heap
part given there. -/
theorem At2.update (hA : At2 k m0 fsz Out H c P g st) (hj : 18 ≤ j) (hrs : ∀ p ∈ c.rs, p.1 ≠ j)
    (hS : stFree (some j) c.S = true) (hH : ∀ a, H (setG g j x) a ↔ H g a)
    (hP : P (setG g j x) st.data) : At2 k m0 fsz Out H c P (setG g j x) st := by
  have he := envAt_update (c := c) (k := k) (g := g) (x := x) hrs st.data
  have hv : ∀ i, some i ≠ some j → setG g j x i = (c.envAt k g st.data).vars i :=
    fun i hi => setG_ne fun h => hi (congrArg some h)
  have hwf := hA.wf
  refine ⟨hA.pc, hA.fixed.of_low fun i hi => setG_ne (by omega), ?_, ?_, hA.kept, ?_,
    ?_, ?_, hP⟩
  · rw [he]; exact ⟨hwf.noWrap, hwf.mapped, hwf.disjointOf⟩
  · rw [he]; exact Match.vars (ra := (c.envAt k g st.data).ret) hA.m hS hv
  · rw [he]
    exact hA.frame.mono fun a h => h.imp id fun h => h.imp (hH a).mpr id
  · rw [regions_update hrs]; exact hA.outer
  · rw [regions_update hrs]; exact hA.born

end

end

end ProverAsm.Commit.X64.Absorb
