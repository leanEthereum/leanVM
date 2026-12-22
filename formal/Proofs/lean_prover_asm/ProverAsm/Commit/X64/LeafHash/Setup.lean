module

public import ProverAsm.Commit.X64.LeafHash.Direct
public import ProverAsm.Commit.X64.LeafHash.Tile
public import Elf.X64.Sym.Div
public import ProverAsm.Heavy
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
open ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Commit.LeafHasherHash (code)

set_option Elab.async false

sym_walk wDiv := run code (jumpTable code) [] afterDiv.i afterDiv.S
sym_walk wMem := run code (jumpTable code) (106 :: panics) afterMemset.i afterMemset.S
sym_walk wC84 := run code (jumpTable code) (106 :: panics) 85 (dvS wMem.S5 42 43)
sym_walk wC73 := run code (jumpTable code) (106 :: panics) 74 (dvS wMem.S6 42 43)
sym_walk wR84 := run code (jumpTable code) [106] 101 (dvS wC84.S2 44 45)
sym_walk wR73 := run code (jumpTable code) [106] 101 (dvS wC73.S2 44 45)
sym_walk wY := run code (jumpTable code) (152 :: panics) cutY.i cutY.S
sym_walk wEntryS := run code (jumpTable code) (45 :: panics) entry.i entry.S

/-- The entry walk's state at the first `div`, its body visible here. -/
theorem wEntry_S3 : wEntry.S3 = wEntryS.S3 := by
  have h := wEntry.symm.trans wEntryS
  simp only [Option.some.injEq, List.cons.injEq, Leaf.mk.injEq] at h
  exact h.2.2.2.1.2.1

@[expose] public section

/-- `memset`'s contract, the direction flag clear before and after (as the System V ABI asks). -/
def MemsetSpecDf [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "memset") (fun m ↦ MemsetPre m ∧ StackOk m S ∧ m.df = false)
    (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false)

/-- `memcpy`'s contract, the direction flag clear before and after. -/
def MemcpySpecDf [Host] (S : Nat) : Prop :=
  Spec (Kraken.label! "memcpy") (fun m ↦ MemcpyPre m ∧ StackOk m S ∧ m.df = false)
    (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false)

/-- At `afterDiv`: nothing changed but the frame, `image` and `row_bytes` (ghosts 48, 49), the
entry's `div`s' ghosts. -/
def PA [Host] (c : Call) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  c.Fr d ∧ d.df = false ∧ g 48 = BitVec.ofNat 64 c.img ∧ g 49 = BitVec.ofNat 64 c.rb ∧
    ∀ j, 40 ≤ j → j < 47 → g j = gE c j

/-- At `afterMemset`: as at `afterDiv`, `pt` (ghost 50), the tile zero. -/
def PM [Host] (c : Call) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  PA c g d ∧ g 50 = BitVec.ofNat 64 c.pt ∧
    ∀ i < 16384, d.dmem.get? (c.tile + BitVec.ofNat 64 i) = some 0

end

public section

/-- At `cutY`: as at `afterMemset`, the tiles of digests (ghost 56), some digests. -/
def PY [Host] (c : Call) : (Nat → BitVec 64) → MachineData → Prop := fun g d =>
  PM c g d ∧ g 56 = BitVec.ofNat 64 c.nt ∧ 0 < c.count

/-- `q`, plus one unless the remainder (ghost `rv`) is zero: the code's rounding up
(`cmpq $1, %rdx; sbbq $-1, ...`). -/
def ceilS (X : Sym) (rv : Nat) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 X (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var rv) (.lit 1)) (.lit 1) (.lit 0))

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

/-- `per_tile` in whole batches of 4: the mask `32764` of a count up to the tile. -/
theorem and_32764 : ∀ v < 16385, v &&& 32764 = v / 4 * 4 := by heavy_decide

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
variable [Host] {k : Nat} {c : Call}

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
theorem staged_memset (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hMS : MemsetSpecDf c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out NoH afterDiv (PA c) g st) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', At2 k c.m0 fsz c.Out NoH afterMemset (PM c) g' st2) st := by
  obtain ⟨hFr, hdf, h48, h49, hlow⟩ := hA.p
  have h17 := base17 hA
  have hb0 := region0 (A := afterDiv) (k := k) (d := st.data) rfl h17
  obtain ⟨hn', hfs, hle, hlt, hst, hfb⟩ := hpre.rsp
  have hbN : c.base.toNat = (rspOf c.m0).toNat - fsz := hfb
  have htN : c.tile.toNat = c.base.toNat + 208 := toNat_add_ofNat _ _ (by omega)
  refine At2.walk hp hA wDiv (by simp [AllOf, Stop.RetOk]; rfl) ⟨fun st1 hl => ?_, trivial⟩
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
  refine Eventually.mono (At2.call hA hm hpc hMS hPc rfl (B := afterMemset) (H' := NoH) (P' := PM c)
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
theorem staged_div (hp : Placed code k) (hpre : Pre c) (hs : Stg c) {st1 : MachineState}
    (hm : Match (entry.envAt k (gE c) c.m0) wEntry.S3 st1.data)
    (hpc : st1.pc = Host.addrOf (k + 32)) :
    Eventually (step1 Host.exe) (fun st => At2 k c.m0 fsz c.Out NoH afterDiv (PA c)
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
  refine Eventually.mono (step_div (w := .W32) (r := .rcx) (Or.inl rfl) (div_infix hp (d := 32) rfl)
    hm (by rw [hrdx]; rfl) hb0 (i := 40) (j := 41) ?_ ?_) fun st ⟨hpc2, hm2⟩ => ?_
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


/-- **A `div`** of the placed code at directive `d`: RAX `x` by `y`, RDX zero, both below the
width; its results ghosts `i` and `j`. -/
theorem div_step (hp : Placed code k) {d : Nat} {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64}
    (hc : code[d]? = some (divDir w r)) {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {x y : Nat} (hx : m.regs.get64 .rax = BitVec.ofNat 64 x)
    (hy : m.regs.get64 r = BitVec.ofNat 64 y) (hz : m.regs.get64 .rdx = 0#64)
    (hxl : x < 2 ^ w.bits) (hyl : y < 2 ^ w.bits) (hy0 : 0 < y) {i j : Nat}
    (hi : env.vars i = BitVec.ofNat 64 (x / y)) (hj : env.vars j = BitVec.ofNat 64 (x % y)) :
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + d + 1) ∧
      Match env (dvS S i j) st.data) ⟨m, Host.addrOf (k + d)⟩ := by
  have hb : w.bits ≤ 64 := by rcases hw with rfl | rfl <;> decide
  have hlow : ∀ v, v < 2 ^ w.bits → (low w (BitVec.ofNat 64 v)).toNat = v := fun v hv => by
    have : (2 : Nat) ^ w.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hb
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega), Nat.mod_eq_of_lt hv]
  refine step_div hw (div_infix hp hc) hm ?_ ?_ ?_ ?_
  · rw [hz]
    apply BitVec.eq_of_toNat_eq
    simp [low]
  · rw [hy]
    intro h
    have := congrArg BitVec.toNat h
    rw [hlow y hyl] at this
    simp at this
    omega
  · rw [hi, hx, hy, udivW, hlow x hxl, hlow y hyl]
  · rw [hj, hx, hy, umodW, hlow x hxl, hlow y hyl]

/-- A walk's condition `x & x == 0`. -/
theorem cond_zero {env : Env} {x : Sym} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval env = b) :
    x.eval env = 0#64 ↔ b = true := by
  rw [← h]
  simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply]

/-- A walk's condition `!(x & x == 0)`. -/
theorem cond_not_zero {env : Env} {x : Sym} {b : Bool}
    (h : (SBool.not (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0))).eval env = b) :
    x.eval env = 0#64 ↔ b = false := by
  rw [← h]
  simp [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply]

/-- A walk's condition `x >> 32 == 0`. -/
theorem cond_shr {env : Env} {x : Sym} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .shr .W64 x (.lit 32)) (.lit 0)).eval env = b) :
    (x.eval env).toNat < 2 ^ 32 ↔ b = true := by
  rw [← h]
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    shiftCount_lit .W64 32 (by decide), beq_iff_eq]
  have e : ∀ y : BitVec 64, (y.ushiftRight 32).toNat = y.toNat / 2 ^ 32 := fun y =>
    (BitVec.toNat_ushiftRight y 32).trans (Nat.shiftRight_eq_div_pow _ _)
  constructor
  · intro hx
    apply BitVec.eq_of_toNat_eq
    rw [e]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    exact Nat.div_eq_of_lt hx
  · intro hx
    have := congrArg BitVec.toNat hx
    rw [e] at this
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    exact (Nat.div_eq_zero_iff_lt (by decide)).mp this

/-- **A return of the `Staged` arm**: `LeafHashPost`, the digests written and memory changed
only in the stack and the digests. -/
theorem staged_exit (hs : Stg c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}
    (hA : At2 k c.m0 fsz c.Out NoH A P g st) (hrs : A.rs = entry.rs) (hpre : Pre c)
    (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data)))
    (hok : exitOk fsz A.toCut S (.var 16) [(0, 0, fsz)] = true)
    (hP : c.Fr st.data ∧ BytesAt st.data.dmem c.out (c.dig c.count))
    (hout : ∀ i < 32 * c.count, st'.data.dmem.get? (c.out + BitVec.ofNat 64 i) =
      st.data.dmem.get? (c.out + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (Done c) st' := by
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc hok
  have hb0 := region0 (A := A) (k := k) (d := st.data) hrs (base17 hA)
  have hsame := hm.sameOutside_within hA.wf (lim := [(0, 0, fsz)]) (by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2)
  have hFr := hpre.fr_walk hb0 hP.1 (by simp) hsame
  refine .done _ ⟨h1, h2, fun staged rowBytes image hh => ?_, hFr, h3⟩
  obtain ⟨htag, hr, hi⟩ := hasher_read hh
  cases staged
  · rw [hs.tag] at htag; exact absurd htag (by decide)
  · rw [← hr, ← hi rfl]
    intro i hi'
    have hlen : (c.dig c.count).length = 32 * c.count := length_leafDigests
    rw [hout i (by rw [← hlen]; exact hi')]
    exact hP.2 i hi'


omit [Host] in
/-- A byte of the frame's first `fsz` bytes, as the next cut's frame range. -/
theorem inLim_frame {E E' : Env} (h0 : E.regions[0]? = E'.regions[0]?)
    {l : List (Nat × Nat × Nat)} (hl : ∀ q ∈ l, q.1 = 0 ∧ q.2.2 ≤ fsz) {a : BitVec 64}
    (h : InLim E l a) : InLim E' [(0, 0, fsz)] a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hq0, hhi⟩ := hl q hq
  rw [hq0] at hb
  exact ⟨_, List.mem_singleton_self _, b, sz, by rw [← h0]; exact hb, by simp; omega, by simp; omega⟩

/-- The tile is not among the words below it, `wLim`. -/
theorem tile_not_wLim (hpre : Pre c) {E : Env} (hb : E.regions[0]? = some (c.base, fsz + 8))
    {i : Nat} (hi : i < 16384) : ¬∃ p ∈ wLim, ∃ b sz, E.regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ (c.tile + BitVec.ofNat 64 i).toNat ∧
      (c.tile + BitVec.ofNat 64 i).toNat < b.toNat + p.2.2 := by
  obtain ⟨hn, hfs, hle, hlt, hst, hfb⟩ := hpre.rsp
  have hb' : c.base.toNat = (rspOf c.m0).toNat - fsz := hfb
  have ht : c.tile.toNat = c.base.toNat + 208 := toNat_add_ofNat _ _ (by omega)
  rintro ⟨p, hp, b, sz, hbr, h1, h2⟩
  rw [List.mem_singleton] at hp
  subst hp
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hbr
  obtain ⟨rfl, -⟩ := hbr
  have hti : (c.tile + BitVec.ofNat 64 i).toNat = c.tile.toNat + i := toNat_add_ofNat _ _ (by omega)
  simp only at h1 h2
  omega

/-- **The edge to `cutY`**, after the rows' `div`: RCX the tiles of digests. -/
theorem toY (hpre : Pre c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out NoH afterMemset (PM c) g st) {S : SState} {st' : MachineState}
    (hm : Match (afterMemset.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 106))
    {rc : Sym} (hok : edgeOk2 [(56, rc)] afterMemset cutY 4 S [(0, 0, fsz)] = true)
    (hw : writesWithin S wLim = true)
    (hrc : rc.eval (afterMemset.envAt k g st.data) = BitVec.ofNat 64 c.nt) (hc : 0 < c.count) :
    At2 k c.m0 fsz c.Out NoH cutY (PY c) (gOf [(56, rc)] (afterMemset.envAt k g st.data)) st' := by
  obtain ⟨⟨hFr, hdf, h48, h49, hlow⟩, h50, hz⟩ := hA.p
  have hb0 := region0 (A := afterMemset) (k := k) (d := st.data) rfl (base17 hA)
  have hsameW := hm.sameOutside_within hA.wf (lim := wLim) hw
  have hfr : Fresh2 c.m0 st'.data c.Out cutY (gOf [(56, rc)] (afterMemset.envAt k g st.data)) 4 :=
    fresh2_none (by decide)
  have h17 : gOf [(56, rc)] (afterMemset.envAt k g st.data) 17 = c.base := by
    rw [gOf_not (lookup_none (by simp))]; exact base17 hA
  have hb0' := region0 (A := cutY) (k := k) (d := st'.data) rfl h17
  refine hA.next (B := cutY) (P' := PY c) (H' := NoH) hm hpc hok hfr (fun q hq => by cases hq)
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (inLim_frame (by rw [hb0, hb0']) (fun q hq => by
      simp only [afterMemset, List.mem_append, List.mem_singleton] at hq
      rcases hq with rfl | rfl <;> exact ⟨rfl, Nat.le_refl _⟩) h)) .inr)
    ⟨⟨⟨hpre.fr_walk hb0 hFr (lim := wLim) (fun q hq => by
      rw [List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩) hsameW, hm.df.trans hdf, ?_, ?_,
        fun j hj1 hj2 => ?_⟩, ?_, fun i hi => ?_⟩, ?_, hc⟩
  · rw [gOf_not (lookup_none (by simp))]; exact h48
  · rw [gOf_not (lookup_none (by simp))]; exact h49
  · rw [gOf_not (lookup_none (by simp; omega))]; exact hlow j hj1 hj2
  · rw [gOf_not (lookup_none (by simp))]; exact h50
  · rw [hsameW _ (tile_not_wLim hpre hb0 hi)]
    exact hz i hi
  · rw [gOf_some (by rfl)]; exact hrc

omit [Host] in
/-- The tiles: the digests' count over `pt` rounded up. -/
theorem Stg.nt_eq (hs : Stg c) : c.count / c.pt + (if c.count % c.pt = 0 then 0 else 1) = c.nt :=
  ceil_div hs.pt_pos

/-- **From `afterMemset`**: with no digests the return, else the rows' `div`, `cutY`. -/
theorem staged_afterMemset (hp : Placed code k) (hpre : Pre c) (hs : Stg c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out NoH afterMemset (PM c) g st) :
    Eventually (step1 Host.exe)
      (fun st' => Done c st' ∨ ∃ g', At2 k c.m0 fsz c.Out NoH cutY (PY c) g' st') st := by
  obtain ⟨⟨hFr, hdf, h48, h49, hlow⟩, h50, hz⟩ := hA.p
  have g8 : (g 8).toNat = c.count := by rw [show g 8 = reg c.m0 .r8 from hA.fixed.regs .r8]
  have g3 : (g 3).toNat = c.rowsLen := by rw [show g 3 = reg c.m0 .rdx from hA.fixed.regs .rdx]
  have hpt1 := hs.pt_pos
  have hptl : c.pt ≤ 16384 := Nat.le_trans c.pt_le c.perTile_le
  have hcb := hs.cb_lt
  have hcb0 := hs.cb_pos
  have hrows := hs.rows
  have hrb := hs.rb
  have hcnt := hs.count_lt
  have hrl := hs.rowsLt
  have hcbE : (Sym.bin .mul .W64 (.var 50) (.var 49)).eval (afterMemset.envAt k g st.data) =
      BitVec.ofNat 64 c.cb := by
    show BinOp.apply .mul .W64 (g 50) (g 49) = _
    simp only [BinOp.apply, low_W64, ext_W64, h50, h49]
    apply BitVec.eq_of_toNat_eq
    have := hs.rbT
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Call.cb, Width.bits]
    rw [Nat.mod_eq_of_lt (a := c.pt) (by omega), Nat.mod_eq_of_lt (a := c.rb) (by omega)]
  have hv8 : ∀ b : Bool, ((Sym.var 8).eval (afterMemset.envAt k g st.data) = 0#64 ↔ b = true) →
      (c.count = 0 ↔ b = true) := fun b h => by
    rw [← h]
    show c.count = 0 ↔ g 8 = 0#64
    constructor
    · intro h0; apply BitVec.eq_of_toNat_eq; rw [g8, h0]; rfl
    · intro h0; rw [← g8, h0]; rfl
  have hv3 : (Sym.var 3).eval (afterMemset.envAt k g st.data) = 0#64 ↔ c.rowsLen = 0 := by
    show g 3 = 0#64 ↔ _
    constructor
    · intro h0; rw [← g3, h0]; rfl
    · intro h0; apply BitVec.eq_of_toNat_eq; rw [g3, h0]; rfl
  refine At2.walk hp hA wMem (by simp [AllOf, Stop.RetOk])
    ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_,
      fun st1 hl => ?_, fun st1 hl => ?_, trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hl <;>
    simp only [CondsOk, AllOf] at hc
  · -- `pt` zero: ruled out.
    exfalso
    have h := (cond_zero hc.1).mpr rfl
    change g 50 = 0#64 at h
    rw [h50] at h
    have := congrArg BitVec.toNat h
    simp at this
    omega
  · -- `pt * row_bytes` zero: ruled out.
    exfalso
    have h := (cond_zero hc.1).mpr rfl
    rw [hcbE] at h
    have := congrArg BitVec.toNat h
    simp at this
    omega
  · -- No digests, some rows: ruled out.
    exfalso
    have h1 := (hv8 _ (cond_zero hc.2.2.1)).mpr rfl
    have h2 := (cond_not_zero hc.2.1)
    rw [hv3] at h2
    have : c.rowsLen = 0 := by rw [hrows, h1, Nat.zero_mul]
    exact absurd (h2.mp this) (by simp)
  · exfalso
    have h1 := (hv8 _ (cond_zero hc.2.2.1)).mpr rfl
    have h2 := (cond_not_zero hc.2.1)
    rw [hv3] at h2
    have : c.rowsLen = 0 := by rw [hrows, h1, Nat.zero_mul]
    exact absurd (h2.mp this) (by simp)
  · -- No digests: the return.
    have h1 := (hv8 _ (cond_zero hc.2.1)).mpr rfl
    refine Eventually.mono (staged_exit hs hA rfl hpre hm hpc (by decide +kernel) ⟨hFr, ?_⟩ ?_)
      fun _ h => .inl h
    · intro i hi
      rw [length_leafDigests, h1] at hi
      omega
    · intro i hi
      omega
  · -- `count` below `2^32`: its `div`, then the rows'.
    obtain ⟨d1, pc1⟩ := st1
    simp only [Stop.Ok] at hpc
    subst hpc
    have hlt : c.count < 2 ^ 32 := by
      have := (cond_shr hc.1).mpr rfl
      rwa [show (Sym.var 8).eval (afterMemset.envAt k g st.data) = g 8 from rfl, g8] at this
    have hne : c.count ≠ 0 := fun h0 => absurd ((hv8 _ (cond_zero hc.2.1)).mp h0) (by simp)
    have hx : d1.regs.get64 .rax = BitVec.ofNat 64 c.count := by
      rw [hm.regs .rax (.un .trunc .W32 (.var 8)) rfl]
      show UnOp.apply .trunc .W32 (g 8) = _
      apply BitVec.eq_of_toNat_eq
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
      rw [g8]
      omega
    have hy : d1.regs.get64 .rsi = BitVec.ofNat 64 c.pt := (hm.regs .rsi (.var 50) rfl).trans h50
    have hz0 : d1.regs.get64 .rdx = 0#64 := hm.regs .rdx (.lit 0) rfl
    refine Eventually.bind (div_step hp (d := 84) (w := .W32) (Or.inl rfl) (r := .rsi) rfl hm hx hy
      hz0 hlt (by show c.pt < 2 ^ _; simp only [Width.bits]; omega) hpt1 (i := 42) (j := 43) ?_ ?_)
      fun st2 h2 => ?_
    · show g 42 = _
      rw [hlow 42 (by decide) (by decide), gE_quot (by decide)]
      rfl
    · show g 43 = _
      rw [hlow 43 (by decide) (by decide), gE_quot (by decide)]
      rfl
    obtain ⟨hpc2, hm2⟩ := h2
    have hX : (Sym.un .trunc .W32 (.var 42)).eval (afterMemset.envAt k g st.data) =
        BitVec.ofNat 64 (c.count / c.pt) := by
      show UnOp.apply .trunc .W32 (g 42) = _
      rw [hlow 42 (by decide) (by decide), gE_quot (by decide)]
      apply BitVec.eq_of_toNat_eq
      have : c.count / c.pt < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hlt
      simp only [Call.quots, List.map, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits,
        show 42 - 40 = 2 from rfl]
      generalize c.count / c.pt = q at this ⊢
      omega
    have hrc : (ceilS (.un .trunc .W32 (.var 42)) 43).eval (afterMemset.envAt k g st.data) = BitVec.ofNat 64 c.nt := by
      rw [ceilS_eval hX (show g 43 = _ by rw [hlow 43 (by decide) (by decide), gE_quot (by decide)]; rfl)
        (by have := Nat.div_le_self c.count c.pt; omega)
        (by have := Nat.mod_lt c.count (show 0 < c.pt by omega); omega), hs.nt_eq]
    refine walk_then hp wC84 hA.wf (by simp [AllOf, Stop.RetOk]) (hpc2.trans rfl) hm2
      ⟨fun st3 hl3 => ?_, fun st3 hl3 => ?_, fun st3 hl3 => ?_, trivial⟩ <;>
      obtain ⟨hm3, hc3, hpc3⟩ := hl3 <;> simp only [CondsOk, AllOf] at hc3
    · -- No rows: ruled out.
      exfalso
      have h0 := hv3.mp ((cond_zero hc3.1).mpr rfl)
      rw [hrows] at h0
      rcases Nat.mul_eq_zero.mp h0 with h | h <;> omega
    · -- The rows' `div` in 32 bits.
      obtain ⟨d3, pc3⟩ := st3
      simp only [Stop.Ok] at hpc3
      subst hpc3
      have hor := (cond_shr hc3.1).mpr rfl
      have hor' : (c.rowsLen ||| c.cb) < 2 ^ 32 := by
        have e : (Sym.bin .or .W64 (.var 3) (.bin .mul .W64 (.var 50) (.var 49))).eval
            (afterMemset.envAt k g st.data) = g 3 ||| BitVec.ofNat 64 c.cb := by
          rw [← hcbE]; rfl
        rw [e, BitVec.toNat_or, g3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcb] at hor
        exact hor
      have hr32 : c.rowsLen < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.left_le_or hor'
      have hc32 : c.cb < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.right_le_or hor'
      have hx3 : d3.regs.get64 .rax = BitVec.ofNat 64 c.rowsLen := by
        rw [hm3.regs .rax (.un .trunc .W32 (.var 3)) rfl]
        show UnOp.apply .trunc .W32 (g 3) = _
        apply BitVec.eq_of_toNat_eq
        simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
        rw [g3]
        omega
      have hy3 : d3.regs.get64 .rdi = BitVec.ofNat 64 c.cb :=
        (hm3.regs .rdi (.bin .mul .W64 (.var 50) (.var 49)) rfl).trans hcbE
      refine Eventually.mono (div_step hp (d := 105) (w := .W32) (Or.inl rfl) (r := .rdi) rfl hm3 hx3 hy3
        (hm3.regs .rdx (.lit 0) rfl) hr32 hc32 hcb0 (i := 44) (j := 45) ?_ ?_) fun st4 h4 => ?_
      · show g 44 = _
        rw [hlow 44 (by decide) (by decide), gE_quot (by decide)]
        rfl
      · show g 45 = _
        rw [hlow 45 (by decide) (by decide), gE_quot (by decide)]
        rfl
      exact .inr ⟨_, toY hpre hA h4.2 (h4.1.trans rfl) (rc := ceilS (.un .trunc .W32 (.var 42)) 43) (by decide +kernel)
        (by decide +kernel) hrc (by omega)⟩
    · -- The rows' `div` in 64 bits.
      obtain ⟨d3, pc3⟩ := st3
      simp only [Stop.Ok] at hpc3
      subst hpc3
      have hx3 : d3.regs.get64 .rax = BitVec.ofNat 64 c.rowsLen := by
        rw [hm3.regs .rax (.var 3) rfl]
        show g 3 = _
        apply BitVec.eq_of_toNat_eq
        rw [g3, BitVec.toNat_ofNat]
        omega
      have hy3 : d3.regs.get64 .rdi = BitVec.ofNat 64 c.cb :=
        (hm3.regs .rdi (.bin .mul .W64 (.var 50) (.var 49)) rfl).trans hcbE
      refine Eventually.bind (div_step hp (d := 100) (w := .W64) (Or.inr rfl) (r := .rdi) rfl hm3 hx3 hy3
        (hm3.regs .rdx (.lit 0) rfl) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
        hcb0 (i := 44) (j := 45) ?_ ?_) fun st4 h4 => ?_
      · show g 44 = _
        rw [hlow 44 (by decide) (by decide), gE_quot (by decide)]
        rfl
      · show g 45 = _
        rw [hlow 45 (by decide) (by decide), gE_quot (by decide)]
        rfl
      refine walk_then hp wR84 hA.wf (by simp [AllOf, Stop.RetOk]) (h4.1.trans rfl) h4.2
        ⟨fun st5 hl5 => ?_, trivial⟩
      obtain ⟨hm5, -, hpc5⟩ := hl5
      exact .done _ (.inr ⟨_, toY hpre hA hm5 hpc5 (rc := ceilS (.un .trunc .W32 (.var 42)) 43) (by decide +kernel)
        (by decide +kernel) hrc (by omega)⟩)
  · -- `count` from `2^32`: its `div`, then the rows'.
    obtain ⟨d1, pc1⟩ := st1
    simp only [Stop.Ok] at hpc
    subst hpc
    have hlt : c.count < 2 ^ 64 := by omega
    have hne : c.count ≠ 0 := fun h0 => absurd ((hv8 _ (cond_zero hc.2.1)).mp h0) (by simp)
    have hx : d1.regs.get64 .rax = BitVec.ofNat 64 c.count := by
      rw [hm.regs .rax (.var 8) rfl]
      show g 8 = _
      apply BitVec.eq_of_toNat_eq
      rw [g8, BitVec.toNat_ofNat]
      omega
    have hy : d1.regs.get64 .rsi = BitVec.ofNat 64 c.pt := (hm.regs .rsi (.var 50) rfl).trans h50
    have hz0 : d1.regs.get64 .rdx = 0#64 := hm.regs .rdx (.lit 0) rfl
    refine Eventually.bind (div_step hp (d := 73) (w := .W64) (Or.inr rfl) (r := .rsi) rfl hm hx hy
      hz0 hlt (by show c.pt < 2 ^ _; simp only [Width.bits]; omega) hpt1 (i := 42) (j := 43) ?_ ?_)
      fun st2 h2 => ?_
    · show g 42 = _
      rw [hlow 42 (by decide) (by decide), gE_quot (by decide)]
      rfl
    · show g 43 = _
      rw [hlow 43 (by decide) (by decide), gE_quot (by decide)]
      rfl
    obtain ⟨hpc2, hm2⟩ := h2
    have hX : (Sym.var 42).eval (afterMemset.envAt k g st.data) =
        BitVec.ofNat 64 (c.count / c.pt) := by
      show g 42 = _
      rw [hlow 42 (by decide) (by decide), gE_quot (by decide)]
      rfl
    have hrc : (ceilS (.var 42) 43).eval (afterMemset.envAt k g st.data) = BitVec.ofNat 64 c.nt := by
      rw [ceilS_eval hX (show g 43 = _ by rw [hlow 43 (by decide) (by decide), gE_quot (by decide)]; rfl)
        (by have := Nat.div_le_self c.count c.pt; omega)
        (by have := Nat.mod_lt c.count (show 0 < c.pt by omega); omega), hs.nt_eq]
    refine walk_then hp wC73 hA.wf (by simp [AllOf, Stop.RetOk]) (hpc2.trans rfl) hm2
      ⟨fun st3 hl3 => ?_, fun st3 hl3 => ?_, fun st3 hl3 => ?_, trivial⟩ <;>
      obtain ⟨hm3, hc3, hpc3⟩ := hl3 <;> simp only [CondsOk, AllOf] at hc3
    · -- No rows: ruled out.
      exfalso
      have h0 := hv3.mp ((cond_zero hc3.1).mpr rfl)
      rw [hrows] at h0
      rcases Nat.mul_eq_zero.mp h0 with h | h <;> omega
    · -- The rows' `div` in 32 bits.
      obtain ⟨d3, pc3⟩ := st3
      simp only [Stop.Ok] at hpc3
      subst hpc3
      have hor := (cond_shr hc3.1).mpr rfl
      have hor' : (c.rowsLen ||| c.cb) < 2 ^ 32 := by
        have e : (Sym.bin .or .W64 (.var 3) (.bin .mul .W64 (.var 50) (.var 49))).eval
            (afterMemset.envAt k g st.data) = g 3 ||| BitVec.ofNat 64 c.cb := by
          rw [← hcbE]; rfl
        rw [e, BitVec.toNat_or, g3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcb] at hor
        exact hor
      have hr32 : c.rowsLen < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.left_le_or hor'
      have hc32 : c.cb < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.right_le_or hor'
      have hx3 : d3.regs.get64 .rax = BitVec.ofNat 64 c.rowsLen := by
        rw [hm3.regs .rax (.un .trunc .W32 (.var 3)) rfl]
        show UnOp.apply .trunc .W32 (g 3) = _
        apply BitVec.eq_of_toNat_eq
        simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
        rw [g3]
        omega
      have hy3 : d3.regs.get64 .rdi = BitVec.ofNat 64 c.cb :=
        (hm3.regs .rdi (.bin .mul .W64 (.var 50) (.var 49)) rfl).trans hcbE
      refine Eventually.mono (div_step hp (d := 105) (w := .W32) (Or.inl rfl) (r := .rdi) rfl hm3 hx3 hy3
        (hm3.regs .rdx (.lit 0) rfl) hr32 hc32 hcb0 (i := 44) (j := 45) ?_ ?_) fun st4 h4 => ?_
      · show g 44 = _
        rw [hlow 44 (by decide) (by decide), gE_quot (by decide)]
        rfl
      · show g 45 = _
        rw [hlow 45 (by decide) (by decide), gE_quot (by decide)]
        rfl
      exact .inr ⟨_, toY hpre hA h4.2 (h4.1.trans rfl) (rc := ceilS (.var 42) 43) (by decide +kernel)
        (by decide +kernel) hrc (by omega)⟩
    · -- The rows' `div` in 64 bits.
      obtain ⟨d3, pc3⟩ := st3
      simp only [Stop.Ok] at hpc3
      subst hpc3
      have hx3 : d3.regs.get64 .rax = BitVec.ofNat 64 c.rowsLen := by
        rw [hm3.regs .rax (.var 3) rfl]
        show g 3 = _
        apply BitVec.eq_of_toNat_eq
        rw [g3, BitVec.toNat_ofNat]
        omega
      have hy3 : d3.regs.get64 .rdi = BitVec.ofNat 64 c.cb :=
        (hm3.regs .rdi (.bin .mul .W64 (.var 50) (.var 49)) rfl).trans hcbE
      refine Eventually.bind (div_step hp (d := 100) (w := .W64) (Or.inr rfl) (r := .rdi) rfl hm3 hx3 hy3
        (hm3.regs .rdx (.lit 0) rfl) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
        hcb0 (i := 44) (j := 45) ?_ ?_) fun st4 h4 => ?_
      · show g 44 = _
        rw [hlow 44 (by decide) (by decide), gE_quot (by decide)]
        rfl
      · show g 45 = _
        rw [hlow 45 (by decide) (by decide), gE_quot (by decide)]
        rfl
      refine walk_then hp wR73 hA.wf (by simp [AllOf, Stop.RetOk]) (h4.1.trans rfl) h4.2
        ⟨fun st5 hl5 => ?_, trivial⟩
      obtain ⟨hm5, -, hpc5⟩ := hl5
      exact .done _ (.inr ⟨_, toY hpre hA hm5 hpc5 (rc := ceilS (.var 42) 43) (by decide +kernel)
        (by decide +kernel) hrc (by omega)⟩)


/-- `kept` as the code computes it. -/
theorem keptSym_eval {env : Env} (h48 : env.vars 48 = BitVec.ofNat 64 c.img)
    (h49 : env.vars 49 = BitVec.ofNat 64 c.rb) (hi : c.img < 2 ^ 64) (hr : c.rb < 2 ^ 64) :
    keptSym.eval env = BitVec.ofNat 64 c.kept := by
  simp only [keptSym, Sym.eval, SBool.eval, CmpOp.apply, low_W64, h48, h49, BitVec.ult_eq_decide,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hr, Call.kept]
  by_cases h : c.img < c.rb
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (by omega : c.rb ≤ c.img)]

/-- The digests of tile `t` as the code computes them. -/
theorem nrSym_eval (hs : Stg c) {env : Env} {ts : Sym} {t : Nat}
    (ht : ts.eval env = BitVec.ofNat 64 t) (h8 : env.vars 8 = BitVec.ofNat 64 c.count)
    (h50 : env.vars 50 = BitVec.ofNat 64 c.pt) (hlt : t * c.pt ≤ c.count) :
    (nrSym ts).eval env = BitVec.ofNat 64 (c.nr t) := by
  have hc := hs.count_lt
  have hp : c.pt ≤ 16384 := Nat.le_trans c.pt_le c.perTile_le
  have hsub : BitVec.ofNat 64 c.count - BitVec.ofNat 64 t * BitVec.ofNat 64 c.pt =
      BitVec.ofNat 64 (c.count - t * c.pt) := by
    apply BitVec.eq_of_toNat_eq
    have : (BitVec.ofNat 64 t * BitVec.ofNat 64 c.pt).toNat = t * c.pt := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have h1 : t * c.pt < 2 ^ 64 := by omega
      have hpt := hs.pt_pos
      have : t < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right t (by omega)) h1
      rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (show c.pt < 2 ^ 64 by omega), Nat.mod_eq_of_lt h1]
    rw [BitVec.toNat_sub, this, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [nrSym, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, ht, h8, h50,
    hsub, BitVec.ult_eq_decide, BitVec.toNat_ofNat, Call.nr]
  rw [Nat.mod_eq_of_lt (by omega : c.pt < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c.count - t * c.pt < 2 ^ 64)]
  by_cases h : c.pt < c.count - t * c.pt
  · simp [h, Nat.min_eq_right (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_left (by omega : c.count - t * c.pt ≤ c.pt)]

/-- The tiles as the code computes them, from the rows' `div` and the digests'. -/
theorem ntSym_eval (hs : Stg c) {env : Env}
    (h44 : env.vars 44 = BitVec.ofNat 64 (c.rowsLen / c.cb))
    (h45 : env.vars 45 = BitVec.ofNat 64 (c.rowsLen % c.cb))
    (h56 : env.vars 56 = BitVec.ofNat 64 c.nt) : ntSym.eval env = BitVec.ofNat 64 c.nt := by
  have hrb := hs.rb
  have hrl := hs.rowsLt
  have hcb0 := hs.cb_pos
  have hcb := hs.cb_lt
  have hq : c.rowsLen / c.cb = c.count / c.pt := by
    rw [hs.rows, Call.cb]; exact Nat.mul_div_mul_right _ _ hrb
  have hr : c.rowsLen % c.cb = c.count % c.pt * c.rb := by
    rw [hs.rows, Call.cb]; exact Nat.mul_mod_mul_right _ _ _
  have ha : (ceilS (.var 44) 45).eval env = BitVec.ofNat 64 c.nt := by
    rw [ceilS_eval (show (Sym.var 44).eval env = _ from h44) h45
      (by have := Nat.div_le_self c.rowsLen c.cb; omega)
      (by have := Nat.mod_lt c.rowsLen hcb0; omega), ← hs.nt_eq, hq, hr]
    by_cases h : c.count % c.pt = 0
    · simp [h]
    · simp [h, Nat.mul_eq_zero, Nat.pos_iff_ne_zero.mp hrb]
  show (Sym.ite (.not (.cmp .ult .W64 (ceilS (.var 44) 45) (.var 56))) (.var 56)
    (ceilS (.var 44) 45)).eval env = _
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, ha]
  show (if !(BitVec.ofNat 64 c.nt).ult (env.vars 56) then env.vars 56 else _) = _
  rw [h56]
  split <;> rfl

omit [Host] in
/-- `x + a - b` with `b ≤ a`. -/
theorem add_ofNat_sub {x : BitVec 64} {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    x + BitVec.ofNat 64 a - BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := x.isLt
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

/-- **From `cutY` to the loop**: tile `0`, no digests written. -/
theorem staged_toL (hp : Placed code k) (hpre : Pre c) (hs : Stg c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out NoH cutY (PY c) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ g', At2 k c.m0 fsz c.Out NoH cutL (PL c 0) g' st') st := by
  obtain ⟨⟨⟨hFr, hdf, h48, h49, hlow⟩, h50, hz⟩, h56, hc0⟩ := hA.p
  have hrb := hs.rb
  have hrbT := hs.rbT
  have hi := hs.imgLe
  have hpt1 := hs.pt_pos
  have hcnt := hs.count_lt
  have hb0 := region0 (A := cutY) (k := k) (d := st.data) rfl (base17 hA)
  have h8 : g 8 = BitVec.ofNat 64 c.count := by
    rw [show g 8 = reg c.m0 .r8 from hA.fixed.regs .r8]; apply BitVec.eq_of_toNat_eq; simp
  have h4 : g 4 = c.rows := hA.fixed.regs .rsi
  have hnt : ntSym.eval (cutY.envAt k g st.data) = BitVec.ofNat 64 c.nt :=
    ntSym_eval hs (by show g 44 = _; rw [hlow 44 (by decide) (by decide), gE_quot (by decide)]; rfl)
      (by show g 45 = _; rw [hlow 45 (by decide) (by decide), gE_quot (by decide)]; rfl) h56
  have hntp : 0 < c.nt := hs.nt_pos hc0
  have hntl := hs.nt_le
  refine At2.walk hp hA wY (by simp [AllOf, Stop.RetOk])
    ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_, trivial⟩ <;>
    obtain ⟨hm, hc, hpc⟩ := hl <;> simp only [CondsOk, AllOf] at hc
  · -- No tiles: ruled out.
    exfalso
    have h := (cond_zero hc.1).mpr rfl
    change ntSym.eval _ = _ at h
    rw [hnt] at h
    have := congrArg BitVec.toNat h
    simp at this
    omega
  · -- `row_bytes` zero: ruled out.
    exfalso
    have h := (cond_zero hc.1).mpr rfl
    change g 49 = _ at h
    rw [h49] at h
    have := congrArg BitVec.toNat h
    simp at this
    omega
  · -- The loop's head, tile `0`.
    have hsameW := hm.sameOutside_within hA.wf (lim := wLim) (by decide +kernel)
    have hkept := keptSym_eval (env := cutY.envAt k g st.data) h48 h49 (by omega) (by omega)
    have hk1 := c.kept_le_rb
    refine .done _ ⟨_, hA.next (B := cutL) (P' := PL c 0) (H' := NoH) hm hpc
      (σ := [(51, keptSym), (52, ntSym), (53, .lit 0), (54, s0Sym), (55, s1Sym), (57, nrSym (.lit 0))])
      (p := 4) (lim := [(0, 0, fsz)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) ⟨hntp, ⟨fun j hj1 hj2 => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨hm.df.trans hdf, hpre.fr_walk hb0 hFr (lim := wLim) (fun q hq => by
          rw [List.mem_singleton] at hq; subst hq; exact ⟨rfl, by decide⟩) hsameW, ?_,
          fun s hs' => absurd hs' (Nat.not_lt_zero _), fun i hi' => ?_⟩⟩⟩
    · rw [gOf_not (lookup_none (by simp; omega))]; exact hlow j hj1 hj2
    · rw [gOf_not (lookup_none (by simp))]; exact h48
    · rw [gOf_not (lookup_none (by simp))]; exact h49
    · rw [gOf_not (lookup_none (by simp))]; exact h50
    · rw [gOf_some (by rfl)]; exact hkept
    · rw [gOf_some (by rfl)]; exact hnt
    · rw [gOf_some (by rfl)]; rfl
    · rw [gOf_some (by rfl)]
      show g 4 + (g 49 - keptSym.eval _) = _
      rw [h4, h49, hkept, Nat.zero_mul, Nat.add_zero]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have : c.kept < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt (by omega : c.rb < 2 ^ 64), Nat.mod_eq_of_lt this,
        Nat.mod_eq_of_lt (by omega : c.rb - c.kept < 2 ^ 64)]
      omega
    · rw [gOf_some (by rfl)]
      show g 4 + g 49 * BitVec.ofNat 64 2 - keptSym.eval _ = _
      rw [h4, h49, hkept, Nat.zero_mul, Nat.add_zero]
      have e : BitVec.ofNat 64 c.rb * BitVec.ofNat 64 2 = BitVec.ofNat 64 (2 * c.rb) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : c.rb < 2 ^ 64)]
        omega
      rw [e, add_ofNat_sub (by omega) (by omega)]
    · rw [gOf_some (by rfl)]
      exact nrSym_eval hs (ts := .lit 0) rfl h8 h50 (by simp)
    · -- The tile's slots: zero, from `memset`.
      intro s hs1 b hb
      have hsl : s * c.img + b < 16384 := by
        have h1 := Nat.mul_le_mul_right c.img (show s + 1 ≤ c.perTile from hs1)
        have h2 := c.perTile_mul
        rw [Nat.succ_mul] at h1
        omega
      rw [hsameW _ (tile_not_wLim hpre hb0 hsl)]
      exact hz _ hsl
    · -- No digests yet.
      rw [length_leafDigests, Nat.zero_mul] at hi'
      omega

end

end

end ProverAsm.Commit.X64.LeafHash
