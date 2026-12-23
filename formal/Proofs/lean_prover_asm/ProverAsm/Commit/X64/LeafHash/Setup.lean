module

public import ProverAsm.Commit.X64.LeafHash.Direct
public import ProverAsm.Commit.X64.LeafHash.Tile
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.LeafHash.Basic
public meta import Bridge.ProverX64V3Clmul.Code.Commit.LeafHasherHash

/-!
# `LeafHasher::hash`: the `Staged` arm up to its loop

From the entry's walk at the first `div` (directive 32, `per_tile`): the `div` (`step_div`, its
results ghosts 40 and 41) to `afterDiv`; the call of `memset`, which zeroes the tile, to
`afterMemset`.
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Commit.LeafHasherHash (code)

set_option Elab.async false

sym_walk wDiv := run code (jumpTable code) [] afterDiv.i afterDiv.S
sym_walk wEntryS := run code (jumpTable code) (45 :: panics) entry.i entry.S

/-- The entry walk's state at the first `div`, its body visible here. -/
theorem wEntry_S3 : wEntry.S3 = wEntryS.S3 := by
  have h := wEntry.symm.trans wEntryS
  simp only [Option.some.injEq, List.cons.injEq, Leaf.mk.injEq] at h
  exact h.2.2.2.1.2.1

@[expose] public section

/-- At `afterDiv`: nothing changed but the frame, `image` and `row_bytes` (ghosts 48, 49), the
entry's `div`s' ghosts. -/
def PA [Host] (c : Call) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  c.Fr d ∧ d.df = false ∧ g 48 = BitVec.ofNat 64 c.img ∧ g 49 = BitVec.ofNat 64 c.rb ∧
    ∀ j, 40 ≤ j → j < 47 → g j = gE c j

/-- At `afterMemset`: as at `afterDiv`, `pt` (ghost 50), the tile zero. -/
def PM [Host] (c : Call) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  PA c g d ∧ g 50 = BitVec.ofNat 64 c.pt ∧
    ∀ i < 16384, d.dmem.get? (c.tile + BitVec.ofNat 64 i) = some 0

/-- At `cutY`: as at `afterMemset`, the tiles of digests (ghost 56), some digests. -/
def PY [Host] (c : Call) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  PM c g d ∧ g 56 = BitVec.ofNat 64 c.nt ∧ 0 < c.count

/-- `q`, plus one unless the remainder (ghost `rv`) is zero: the code's rounding up
(`cmpq $1, %rdx; sbbq $-1, ...`). -/
def ceilS (X : Sym) (rv : Nat) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 X (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var rv) (.lit 1)) (.lit 1) (.lit 0))

end

public section

/-- A quotient rounded up. -/
theorem ceil_div {n p : Nat} (hp : 0 < p) : n / p + (if n % p = 0 then 0 else 1) = (n + p - 1) / p := by
  have h1 := Nat.div_add_mod n p
  have h2 := Nat.mod_lt n hp
  generalize n / p = q at *
  generalize n % p = r at *
  subst h1
  have e : p * q + r + p - 1 = (r + p - 1) + p * q := by omega
  rw [e, Nat.add_mul_div_left _ _ hp]
  by_cases h : r = 0
  · simp only [h, ite_true, Nat.zero_add, Nat.div_eq_of_lt (show p - 1 < p by omega)]
    omega
  · simp only [h, ite_false, Nat.div_eq_of_lt_le (k := 1) (show 1 * p ≤ r + p - 1 by omega)
      (show r + p - 1 < (1 + 1) * p by omega)]
    omega

/-- **`ceilS` evaluated**. -/
theorem ceilS_eval [Kraken.Labels] {env : Env} {X : Sym} {rv q r : Nat} (hX : X.eval env = BitVec.ofNat 64 q)
    (hr : env.vars rv = BitVec.ofNat 64 r) (_hq : q + 1 < 2 ^ 64) (hr' : r < 2 ^ 64) :
    (ceilS X rv).eval env = BitVec.ofNat 64 (q + if r = 0 then 0 else 1) := by
  simp only [ceilS, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hX, hr]
  apply BitVec.eq_of_toNat_eq
  by_cases h : r = 0
  · subst h
    have : (BitVec.ofNat 64 0).ult (BitVec.ofNat 64 1) = true := by decide
    simp only [this, ite_true, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
    omega
  · have : (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 1) = false := by
      rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr']
      simp only [decide_eq_false_iff_not]
      omega
    simp only [this, Bool.false_eq_true, ite_false, BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, h]
    omega

/-- A `div` of the placed code. -/
theorem div_infix [Host] {code : List Directive} {k d : Nat} (hp : Placed code k) {w : Width}
    {r : Reg64} (h : code[d]? = some (divDir w r)) : [divDir w r].IsInfixAt Host.prog (k + d) := by
  rw [List.isInfixAt_iff_getElem?]
  intro i hi
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  have hd : d < code.length := by
    rcases Nat.lt_or_ge d code.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; cases h
  have := (List.isInfixAt_iff_getElem?.mp hp.1) d hd
  rw [List.getElem?_eq_getElem hd, Option.some.injEq] at h
  rw [Nat.add_zero, this, h]
  rfl

/-- The ghost `j` not under `σ`: as it was. -/
theorem gOf_not [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat}
    (h : σ.lookup j = none) : gOf σ env j = env.vars j := by
  simp [gOf, sv, h, Sym.eval]

/-- A ghost no pair of `σ` names. -/
theorem lookup_none {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, s⟩ := q
    have ha : (j == a) = false := by
      simp only [beq_eq_false_iff_ne]
      exact fun h' => h _ List.mem_cons_self h'.symm
    simp only [List.lookup, ha]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- The ghosts after a call without results: `σ`'s. -/
theorem gC_nil [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {d : MachineData} {j : Nat} :
    gC σ [] [] env d j = (sv σ j).eval env := by
  simp [gC]

/-- A mask of bits `m` to `n` of a number below `2 ^ n`: its multiple of `2 ^ m` below it. -/
theorem mask_eq {v n m : Nat} (hv : v < 2 ^ n) (hmn : m ≤ n) :
    v &&& (2 ^ n - 2 ^ m) = v / 2 ^ m * 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 : 2 ^ n - 2 ^ m = (2 ^ (n - m) - 1) <<< m := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, ← Nat.pow_add, Nat.sub_add_cancel hmn, Nat.one_mul]
  have e2 : v / 2 ^ m * 2 ^ m = (v >>> m) <<< m := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [e1, e2, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases h1 : m ≤ i
  · have : m + (i - m) = i := by omega
    rw [this]
    by_cases h2 : i < n
    · simp [h1, show i - m < n - m by omega]
    · have : v.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
        (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, this, show ¬ i - m < n - m by omega]
  · simp [h1]

/-- `per_tile` in whole batches of 4: the mask `32764` of a count up to the tile. -/
theorem and_32764 : ∀ v < 16385, v &&& 32764 = v / 4 * 4 := fun _ hv =>
  mask_eq (n := 15) (m := 2) (by omega) (by decide)

/-- A product of naturals, as words. -/
theorem mul_ofNat {a b : Nat} :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [← Nat.mul_mod]

/-- The ghost `j` under `σ`. -/
theorem gOf_some [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} {s : Sym}
    (h : σ.lookup j = some s) : gOf σ env j = s.eval env := by
  simp [gOf, sv, h]

section
variable [Host] {c : Call}

/-- **`pt` as the code computes it** (`ptSym`). -/
theorem ptSym_eval (hs : Stg c) {env : Env} (h40 : env.vars 40 = BitVec.ofNat 64 c.perTile)
    (h48 : env.vars 48 = BitVec.ofNat 64 c.img) : ptSym.eval env = BitVec.ofNat 64 c.pt := by
  have hp := c.perTile_le
  have hi := hs.imgLe
  simp only [ptSym, Sym.eval, SBool.eval, CmpOp.apply, UnOp.apply, BinOp.apply, low_W64, h40, h48]
  have hult : (BitVec.ofNat 64 c.img).ult (BitVec.ofNat 64 4097) = decide (c.img < 4097) := by
    rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [hult]
  apply BitVec.eq_of_toNat_eq
  unfold Call.pt
  by_cases h : c.img < 4097
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
      show Width.W32.bits = 32 from rfl]
    have e1 : c.perTile % 2 ^ 64 % 2 ^ 32 = c.perTile := by omega
    rw [e1, show (32764 % 2 ^ 64 % 2 ^ 32 : Nat) = 32764 from rfl, and_32764 _ (by omega)]
    omega
  · simp only [h, decide_false, Bool.not_false, ite_true, ite_false]
    simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show Width.W32.bits = 32 from rfl]
    omega

/-- **A walk keeps `Fr`**: it writes only in the frame's first `fsz` bytes. -/
theorem Pre.fr_walk (hpre : Pre c) {env : Env} {d d' : MachineData}
    (hb : env.regions[0]? = some (c.base, fsz + 8)) (hFr : c.Fr d)
    {lim : List (Nat × Nat × Nat)} (hl : ∀ p ∈ lim, p.1 = 0 ∧ p.2.2 ≤ fsz)
    (hs : SameOutside d.dmem d'.dmem fun a => ∃ p ∈ lim, ∃ b sz, env.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) : c.Fr d' := by
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hpre.rsp
  intro a ha
  rw [hs a fun ⟨p, hp, b, sz, hbr, h1, h2⟩ => ha (.inr ?_), hFr a ha]
  obtain ⟨h0, hhi⟩ := hl p hp
  rw [h0, hb, Option.some.injEq, Prod.mk.injEq] at hbr
  obtain ⟨rfl, -⟩ := hbr
  unfold InRange
  rw [BitVec.toNat_sub, hst]
  have : (c.base).toNat = (rspOf c.m0).toNat - fsz := hfb
  have := a.isLt
  omega

end

section
variable [Host] {k : Nat} {c : Call} {tr : MachineState → (MachineState → Prop) → Prop}

/-- The frame's base, ghost 17, at a cut of the run. -/
theorem base17 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k c.m0 fsz c.Out H A P g st) : g 17 = c.base :=
  BitVec.eq_sub_iff_add_eq.mpr hA.fixed.base

/-- Region 0 of a cut of the `Staged` arm: the frame. -/
theorem region0 {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hrs : A.rs = entry.rs)
    (h17 : g 17 = c.base) : (A.envAt k g d).regions[0]? = some (c.base, fsz + 8) := by
  show (A.regions g)[0]? = _
  rw [Cut.regions_get, hrs, ← h17]
  rfl

/-- A byte of the tile is in the frame's range `tileLim`. -/
theorem inLim_tile (hpre : Pre c) {E : Env} (hb : E.regions[0]? = some (c.base, fsz + 8))
    {a : BitVec 64} (h : InRange c.tile 16384 a) : InLim E tileLim a := by
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hpre.rsp
  have hb' : c.base.toNat = (rspOf c.m0).toNat - fsz := hfb
  have ht : c.tile.toNat = c.base.toNat + 208 := toNat_add_ofNat _ _ (by omega)
  refine ⟨_, List.mem_singleton_self _, _, _, hb, ?_, ?_⟩ <;>
  · unfold InRange at h
    rw [BitVec.toNat_sub] at h
    have := a.isLt
    simp only
    omega

/-- The callee's stack, entered from the frame's base: its `S` bytes are mapped. -/
theorem Pre.stackOk_callee (hpre : Pre c) {d : MachineData} (hk : Kept c.m0.dmem d.dmem)
    (hrsp : rspOf d = c.base) (n : Nat) (hn : n ≤ max (hashManyStack c.S) c.S) : StackOk d n := by
  obtain ⟨hn', hfs, hle, hlt, hst, hfb⟩ := hpre.rsp
  have hb' : (rspOf d).toNat = (rspOf c.m0).toNat - fsz := by rw [hrsp]; exact hfb
  have hnN : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsub : (rspOf d - BitVec.ofNat 64 n).toNat = (rspOf c.m0).toNat - fsz - n := by
    rw [BitVec.toNat_sub, hnN, hb']; omega
  refine ⟨by omega, by omega, fun i hi => hk _ (hpre.stack_mapped ?_ ?_)⟩ <;>
  · rw [toNat_add_ofNat _ _ (by rw [hsub]; omega), hsub]
    omega

/-- The scratch stack of a callee entered from the frame's base is outer memory. -/
theorem Pre.scratch_out (hpre : Pre c) {d : MachineData} (hrsp : rspOf d = c.base) {a : BitVec 64}
    (h : scratch d c.S a) : c.Out a := by
  obtain ⟨hn', hfs, hle, hlt, hst, hfb⟩ := hpre.rsp
  have hb' : (rspOf d).toNat = (rspOf c.m0).toNat - fsz := by rw [hrsp]; exact hfb
  have hS : c.S ≤ max (hashManyStack c.S) c.S := Nat.le_max_right _ _
  left
  unfold scratch InRange at h
  unfold InRange
  rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, hb'] at h
  rw [BitVec.toNat_sub, hst]
  have := a.isLt
  have : c.S < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this] at h
  omega

/-- **The call of `memset`**: the tile zeroed, then `afterMemset`. -/
theorem staged_memset (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run c tr)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out NoH afterDiv (PA c) g st) :
    Eventually tr (fun st2 => ∃ g', At2 k c.m0 fsz c.Out NoH afterMemset (PM c) g' st2) st := by
  obtain ⟨hFr, hdf, h48, h49, hlow⟩ := hA.p
  have h17 := base17 hA
  have hb0 := region0 (A := afterDiv) (k := k) (d := st.data) rfl h17
  obtain ⟨hn', hfs, hle, hlt, hst, hfb⟩ := hpre.rsp
  have hbN : c.base.toNat = (rspOf c.m0).toNat - fsz := hfb
  have htN : c.tile.toNat = c.base.toNat + 208 := toNat_add_ofNat _ _ (by omega)
  refine At2.walkR hr.lift hp hA (hpre.cut_in hA rfl rfl rfl) wDiv (by simp [AllOf, Stop.RetOk]; rfl)
    ⟨fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans hk
  obtain ⟨hrdi, hmap, hnw, -⟩ := hA.arg hm (r := .rdi) (j := 0) (o := 208) (len := 16384)
    (by decide +kernel) (by decide)
  rw [Env.base_eq hb0] at hrdi
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 16384 := hm.regs .rdx (.lit 16384) rfl
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 0 := hm.regs .rsi (.lit 0) rfl
  have hrsp : rspOf st1.data = c.base := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (afterDiv.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hrdi' : reg st1.data .rdi = c.tile := hrdi
  have hsame : SameOutside st.data.dmem st1.data.dmem _ :=
    hm.sameOutside_within hA.wf (lim := [(0, 0, fsz)]) (by decide +kernel)
  have hFr1 : c.Fr st1.data := hpre.fr_walk hb0 hFr (by simp) hsame
  have hPc : MemsetPre st1.data ∧ StackOk st1.data c.S ∧ st1.data.df = false := by
    refine ⟨⟨hpre.stackOk_callee hk0 hrsp 0 (Nat.zero_le _), ?_, ?_, ?_⟩,
      hpre.stackOk_callee hk0 hrsp c.S (Nat.le_max_right _ _), hm.df.trans hdf⟩
    · show Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdx]
      exact hmap
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdx]
      exact hnw
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hrdx, hrdi', hrsp]
      unfold Apart
      rw [htN]
      simp
  -- `memset`'s accesses: its stack, below the frame, and the tile.
  have hwr : ∀ q, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat q ∨ scratch st1.data c.S q →
      c.Wr q := fun q h => h.elim
    (fun h => by
      rw [hrdi', hrdx] at h
      exact hpre.wr_of_frame h (by rw [htN, hbN]; omega)
        (by rw [htN, hbN, show (BitVec.ofNat 64 16384).toNat = 16384 from rfl]; omega))
    fun h => hpre.callee_wr hrsp hpre.scratch_le (scratchRet_of_scratch h)
  refine Eventually.monoR (At2.callR hA hm hpc hr.ms
    ⟨hPc.1, hPc.2.1, hPc.2.2, fun q h => .inl (hpre.callee_wr hrsp hpre.scratch_le h), hwr⟩ rfl
    (B := afterMemset) (H' := NoH) (P' := PM c)
    (σ := [(50, ptSym)]) (res := []) (resM := []) (p := 4) (lim := [(0, 0, fsz)]) (clim := tileLim)
    (cp := []) (Rc := scratch st1.data c.S) (by decide +kernel) fun st2 hq => ?_)
    fun st2 h => ⟨_, h⟩
  obtain ⟨⟨⟨dm, ⟨-, hbytes, hso, hsaved⟩, hscr⟩, hkept⟩, hdf2⟩ := hq
  have hrdx' : (reg st1.data .rdx).toNat = 16384 := by rw [hrdx]; rfl
  have hout : ∀ a, ¬InRange c.tile 16384 a → ¬scratch st1.data c.S a →
      st2.data.dmem.get? a = st1.data.dmem.get? a := fun a h1 h2 => by
    rw [hscr a h2, hso a (by rw [hrdi', hrdx']; exact h1)]
  refine ⟨⟨fun a ha => ?_, fun a h => .inl (hpre.scratch_out hrsp h),
    fun r b n hr i hi h => hA.outer r b n hr (by simp [afterDiv]) i hi (hpre.scratch_out hrsp h),
    hkept, hsaved.1⟩, (fun cc hc => by cases hc), fresh2_none (by decide),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel)
      (h.elim id False.elim)), ⟨⟨fun a ha => ?_, hdf2, ?_, ?_, fun j hj1 hj2 => ?_⟩, ?_, ?_⟩⟩
  · exact hout a (fun h => ha (.inl (inLim_tile hpre hb0 h))) fun h => ha (.inr (.inl h))
  · -- `Fr`: the tile and the scratch stack are the stack's.
    rw [← hFr1 a ha]
    refine hout a (fun h => ha (.inr ?_)) fun h => ha (.inl ?_)
    · unfold InRange at h ⊢
      rw [BitVec.toNat_sub] at h ⊢
      rw [hst]
      have := a.isLt
      omega
    · exact (hpre.scratch_out hrsp h).elim (fun h => absurd h (by
        intro h'; exact ha (.inr (inRange_sub h' (by rw [hst]; omega) (by rw [hst]; omega))))) fun h => h
  · show (sv [(50, ptSym)] 48).eval _ = _
    exact h48
  · show (sv [(50, ptSym)] 49).eval _ = _
    exact h49
  · show (sv [(50, ptSym)] j).eval _ = _
    rw [sv, lookup_none (by simp; omega)]
    exact hlow j hj1 hj2
  · show ptSym.eval _ = _
    refine ptSym_eval hs ?_ h48
    show g 40 = _
    rw [hlow 40 (by decide) (by decide), gE_quot (by decide)]
    rfl
  · intro i hi
    have hns : ¬scratch st1.data c.S (c.tile + BitVec.ofNat 64 i) := fun h => by
      refine hA.outer 0 c.base (fsz + 8) hb0 (by simp [afterDiv]) (208 + i) (by omega) ?_
      rw [← addr_add]
      exact hpre.scratch_out hrsp h
    rw [hscr _ hns]
    have := hbytes i (by rw [List.length_replicate, hrdx']; exact hi)
    rw [hrdi'] at this
    rw [this, List.getElem_replicate, hrsi]
    rfl

/-- **The first `div`**: `per_tile` (ghost 40), then `afterDiv`. -/
theorem staged_div (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run c tr) {st1 : MachineState}
    (hm : Match (entry.envAt k (gE c) c.m0) wEntry.S3 st1.data)
    (hpc : st1.pc = Host.addrOf (k + 32)) :
    Eventually tr (fun st => At2 k c.m0 fsz c.Out NoH afterDiv (PA c)
      (gOf σImg (entry.envAt k (gE c) c.m0)) st) st1 := by
  have hA : At2 k c.m0 fsz c.Out NoH entry (Pe c) (gE c) ⟨c.m0, Host.addrOf k⟩ :=
    at_entry hpre (fun p _ => rfl)
  obtain ⟨g17, g5, -, -⟩ := entry_ghosts c
  have hb1 : (entry.envAt k (gE c) c.m0).base 1 = c.h := (Env.base_eq rfl).trans g5
  obtain ⟨-, hl8, hl16⟩ := hpre.loads (E := entry.envAt k (gE c) c.m0) rfl hb1
  have hi := hs.imgLe
  have hi0 := hs.img
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc
  subst hpc
  rw [wEntry_S3] at hm
  have hrax : d1.regs.get64 .rax = BitVec.ofNat 64 16384 := hm.regs .rax (.lit 16384) rfl
  have hrdx : d1.regs.get64 .rdx = BitVec.ofNat 64 0 := hm.regs .rdx (.lit 0) rfl
  have hrcx : d1.regs.get64 .rcx = BitVec.ofNat 64 c.img :=
    (hm.regs .rcx (.load 1 16 8) rfl).trans hl16
  have hlow : (low .W32 (BitVec.ofNat 64 c.img)).toNat = c.img := by
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show Width.W32.bits = 32 from rfl]
    omega
  have hb0 : low .W32 (d1.regs.get64 .rcx) ≠ 0 := by
    rw [hrcx]
    intro h
    have := congrArg BitVec.toNat h
    rw [hlow] at this
    simp at this
    omega
  refine Eventually.monoR ((step_divAcc (w := .W32) (r := .rcx) (Or.inl rfl) (div_infix hp (d := 32) rfl)
    hm (by rw [hrdx]; rfl) hb0 (i := 40) (j := 41) ?_ ?_).of_imp hr.lift) fun st ⟨hpc2, hm2⟩ => ?_
  · rw [hrax, hrcx]
    show gE c 40 = _
    rw [gE_quot (by decide)]
    simp only [Call.quots, udivW, hlow]
    rfl
  · rw [hrax, hrcx]
    show gE c 41 = _
    rw [gE_quot (by decide)]
    simp only [Call.quots, umodW, hlow]
    rfl
  refine hA.next hm2 (B := afterDiv) (σ := σImg) (p := 4) (lim := [(0, 0, fsz)])
    (by rw [hpc2]; rfl) (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
      .inr) ⟨?_, hm2.df.trans hpre.df, ?_, ?_, fun j hj1 hj2 => ?_⟩
  · refine hpre.fr_walk (env := entry.envAt k (gE c) c.m0) (d := c.m0) ?_ (fun _ _ => rfl)
      (lim := [(0, 0, fsz)]) (by simp) (hm2.sameOutside_within hA.wf (by decide +kernel))
    show some (gE c 17, fsz + 8) = some (c.base, fsz + 8)
    rw [g17]
  · rw [gOf_some (by rfl : σImg.lookup 48 = some (.load 1 16 8))]
    exact hl16
  · rw [gOf_some (by rfl : σImg.lookup 49 = some (.load 1 8 8))]
    exact hl8
  · rw [gOf_not (lookup_none fun q hq => by
      simp only [σImg, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp <;> omega)]
    rfl

end

end

end ProverAsm.Commit.X64.LeafHash
