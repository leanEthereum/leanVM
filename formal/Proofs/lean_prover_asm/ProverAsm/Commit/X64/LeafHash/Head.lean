module

public import ProverAsm.Commit.X64.LeafHash.Setup
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.LeafHash.Basic
public meta import ProverAsm.Commit.X64.LeafHash.Setup
public meta import Bridge.ProverX64V3Clmul.Code.Commit.LeafHasherHash

/-!
# `LeafHasher::hash`: the `Staged` arm from the tile zeroed to the loop

From `afterMemset`: no digests, the return (`staged_exit`); else the `div`s of the digests' count
and of the rows' bytes by a tile's (`div_step`), to `cutY` (`toY`), the tiles their lesser,
rounded up; then the loop's head `cutL` at tile `0` (`staged_toL`).
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Commit.LeafHasherHash (code)

set_option Elab.async false

sym_walk wMem := run code (jumpTable code) (106 :: panics) afterMemset.i afterMemset.S
sym_walk wC84 := run code (jumpTable code) (106 :: panics) 85 (dvS wMem.S5 42 43)
sym_walk wC73 := run code (jumpTable code) (106 :: panics) 74 (dvS wMem.S6 42 43)
sym_walk wR84 := run code (jumpTable code) [106] 101 (dvS wC84.S2 44 45)
sym_walk wR73 := run code (jumpTable code) [106] 101 (dvS wC73.S2 44 45)
sym_walk wY := run code (jumpTable code) (152 :: panics) cutY.i cutY.S

public section

section
variable [Host] {k : Nat} {c : Call} {tr : MachineState → (MachineState → Prop) → Prop}
  {Rd Wr : BitVec 64 → Prop}

/-- **A `div`** of the placed code at directive `d`: RAX `x` by `y`, RDX zero, both below the
width; its results ghosts `i` and `j`. It accesses no memory: within any `Rd` and `Wr`. -/
theorem div_step (hp : Placed code k) {d : Nat} {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64}
    (hc : code[d]? = some (divDir w r)) {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {x y : Nat} (hx : m.regs.get64 .rax = BitVec.ofNat 64 x)
    (hy : m.regs.get64 r = BitVec.ofNat 64 y) (hz : m.regs.get64 .rdx = 0#64)
    (hxl : x < 2 ^ w.bits) (hyl : y < 2 ^ w.bits) (hy0 : 0 < y) {i j : Nat}
    (hi : env.vars i = BitVec.ofNat 64 (x / y)) (hj : env.vars j = BitVec.ofNat 64 (x % y)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st => st.pc = Host.addrOf (k + d + 1) ∧
      Match env (dvS S i j) st.data) ⟨m, Host.addrOf (k + d)⟩ := by
  have hb : w.bits ≤ 64 := by rcases hw with rfl | rfl <;> decide
  have hlow : ∀ v, v < 2 ^ w.bits → (low w (BitVec.ofNat 64 v)).toNat = v := fun v hv => by
    have : (2 : Nat) ^ w.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hb
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega), Nat.mod_eq_of_lt hv]
  refine step_divAcc hw (div_infix hp hc) hm ?_ ?_ ?_ ?_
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
    (hP : c.Fr st.data ∧ BytesAt st.data.dmem c.out (c.dig c.count)) (hdf : st.data.df = false)
    (hout : ∀ i < 32 * c.count, st'.data.dmem.get? (c.out + BitVec.ofNat 64 i) =
      st.data.dmem.get? (c.out + BitVec.ofNat 64 i)) :
    Eventually tr (Done c) st' := by
  obtain ⟨h1, h2, h3, -⟩ := hA.exit hm hpc hok
  have hb0 := region0 (A := A) (k := k) (d := st.data) hrs (base17 hA)
  have hsame := hm.sameOutside_within hA.wf (lim := [(0, 0, fsz)]) (by
    simp only [exitOk, Bool.and_eq_true] at hok; exact hok.2)
  have hFr := hpre.fr_walk hb0 hP.1 (by simp) hsame
  refine .done _ ⟨h1, h2, fun staged rowBytes image hh => ?_, ⟨hFr, h3⟩, hm.df.trans hdf⟩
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
theorem staged_afterMemset (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run c tr)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out NoH afterMemset (PM c) g st) :
    Eventually tr
      (fun st' => Done c st' ∨ ∃ g', At2 k c.m0 fsz c.Out NoH cutY (PY c) g' st') st := by
  have hin := hpre.cut_in hA rfl rfl rfl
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
    exact mul_ofNat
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
  refine At2.walkR hr.lift hp hA hin wMem (by simp [AllOf, Stop.RetOk])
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
    refine Eventually.monoR (staged_exit hs hA rfl hpre hm hpc (by decide +kernel) ⟨hFr, ?_⟩ hdf ?_)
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
    refine Eventually.thenR hr.lift (div_step hp (d := 84) (w := .W32) (Or.inl rfl) (r := .rsi) rfl hm hx hy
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
    refine walk_thenR hr.lift hp wC84 hA.wf (by simp [AllOf, Stop.RetOk]) (hin.rd _ _) (hin.wr _ _)
      (hpc2.trans rfl) hm2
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
      refine Eventually.monoR ((div_step hp (d := 105) (w := .W32) (Or.inl rfl) (r := .rdi) rfl hm3 hx3 hy3
        (hm3.regs .rdx (.lit 0) rfl) hr32 hc32 hcb0 (i := 44) (j := 45) ?_ ?_).of_imp hr.lift) fun st4 h4 => ?_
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
      refine Eventually.thenR hr.lift (div_step hp (d := 100) (w := .W64) (Or.inr rfl) (r := .rdi) rfl hm3 hx3 hy3
        (hm3.regs .rdx (.lit 0) rfl) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
        hcb0 (i := 44) (j := 45) ?_ ?_) fun st4 h4 => ?_
      · show g 44 = _
        rw [hlow 44 (by decide) (by decide), gE_quot (by decide)]
        rfl
      · show g 45 = _
        rw [hlow 45 (by decide) (by decide), gE_quot (by decide)]
        rfl
      refine walk_thenR hr.lift hp wR84 hA.wf (by simp [AllOf, Stop.RetOk]) (hin.rd _ _) (hin.wr _ _)
        (h4.1.trans rfl) h4.2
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
    refine Eventually.thenR hr.lift (div_step hp (d := 73) (w := .W64) (Or.inr rfl) (r := .rsi) rfl hm hx hy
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
    refine walk_thenR hr.lift hp wC73 hA.wf (by simp [AllOf, Stop.RetOk]) (hin.rd _ _) (hin.wr _ _)
      (hpc2.trans rfl) hm2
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
      refine Eventually.monoR ((div_step hp (d := 105) (w := .W32) (Or.inl rfl) (r := .rdi) rfl hm3 hx3 hy3
        (hm3.regs .rdx (.lit 0) rfl) hr32 hc32 hcb0 (i := 44) (j := 45) ?_ ?_).of_imp hr.lift) fun st4 h4 => ?_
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
      refine Eventually.thenR hr.lift (div_step hp (d := 100) (w := .W64) (Or.inr rfl) (r := .rdi) rfl hm3 hx3 hy3
        (hm3.regs .rdx (.lit 0) rfl) (by simp only [Width.bits]; omega) (by simp only [Width.bits]; omega)
        hcb0 (i := 44) (j := 45) ?_ ?_) fun st4 h4 => ?_
      · show g 44 = _
        rw [hlow 44 (by decide) (by decide), gE_quot (by decide)]
        rfl
      · show g 45 = _
        rw [hlow 45 (by decide) (by decide), gE_quot (by decide)]
        rfl
      refine walk_thenR hr.lift hp wR73 hA.wf (by simp [AllOf, Stop.RetOk]) (hin.rd _ _) (hin.wr _ _)
        (h4.1.trans rfl) h4.2
        ⟨fun st5 hl5 => ?_, trivial⟩
      obtain ⟨hm5, -, hpc5⟩ := hl5
      exact .done _ (.inr ⟨_, toY hpre hA hm5 hpc5 (rc := ceilS (.var 42) 43) (by decide +kernel)
        (by decide +kernel) hrc (by omega)⟩)


/-- `min image row_bytes` as the code computes it. -/
theorem keptSym_eval' {env : Env} {a b : Nat} (h48 : env.vars 48 = BitVec.ofNat 64 a)
    (h49 : env.vars 49 = BitVec.ofNat 64 b) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    keptSym.eval env = BitVec.ofNat 64 (min a b) := by
  simp only [keptSym, Sym.eval, SBool.eval, CmpOp.apply, low_W64, h48, h49, BitVec.ult_eq_decide,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a < b
  · simp [h, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.min_eq_right (by omega : b ≤ a)]

/-- `min (n - t * p) p` as the code computes it. -/
theorem nrSym_eval' {env : Env} {ts : Sym} {t n p : Nat}
    (ht : ts.eval env = BitVec.ofNat 64 t) (h8 : env.vars 8 = BitVec.ofNat 64 n)
    (h50 : env.vars 50 = BitVec.ofNat 64 p) (hlt : t * p ≤ n) (hn : n < 2 ^ 64) (hp64 : p < 2 ^ 64) :
    (nrSym ts).eval env = BitVec.ofNat 64 (min (n - t * p) p) := by
  have hsub : BitVec.ofNat 64 n - BitVec.ofNat 64 t * BitVec.ofNat 64 p =
      BitVec.ofNat 64 (n - t * p) := by
    rw [mul_ofNat]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have : t * p % 2 ^ 64 = t * p := Nat.mod_eq_of_lt (by omega)
    rw [this]
    omega
  simp only [nrSym, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, ht, h8, h50,
    hsub, BitVec.ult_eq_decide, BitVec.toNat_ofNat]
  by_cases h : p < n - t * p
  · have h1 : p % 2 ^ 64 < (n - t * p) % 2 ^ 64 := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact h
    simp [h1, Nat.min_eq_right (Nat.le_of_lt h)]
  · have h1 : ¬p % 2 ^ 64 < (n - t * p) % 2 ^ 64 := by
      rw [Nat.mod_eq_of_lt hp64, Nat.mod_eq_of_lt (by omega)]; exact h
    simp only [h1, decide_false, Bool.false_eq_true, ite_false]
    rw [Nat.min_eq_left (by omega)]

/-- The digests of tile `t` as the code computes them. -/
theorem nrSym_eval (hs : Stg c) {env : Env} {ts : Sym} {t : Nat}
    (ht : ts.eval env = BitVec.ofNat 64 t) (h8 : env.vars 8 = BitVec.ofNat 64 c.count)
    (h50 : env.vars 50 = BitVec.ofNat 64 c.pt) (hlt : t * c.pt ≤ c.count) :
    (nrSym ts).eval env = BitVec.ofNat 64 (c.nr t) :=
  nrSym_eval' ht h8 h50 hlt (by have := hs.count_lt; omega)
    (Nat.lt_of_le_of_lt (Nat.le_trans c.pt_le c.perTile_le) (by decide))

/-- The tiles: the lesser of the rows' tiles and the digests' as the code computes it. -/
theorem ntSym_eval' {env : Env} {m : Nat}
    (hq : (ceilS (.var 44) 45).eval env = BitVec.ofNat 64 m)
    (h56 : env.vars 56 = BitVec.ofNat 64 m) : ntSym.eval env = BitVec.ofNat 64 m := by
  show (Sym.ite (.not (.cmp .ult .W64 (ceilS (.var 44) 45) (.var 56))) (.var 56)
    (ceilS (.var 44) 45)).eval env = _
  simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hq, h56]
  split <;> rfl

omit [Host] in
/-- The rows' quotient by a tile's rows' bytes, the digests' by `pt`. -/
theorem rows_div {n p r : Nat} (hr : 0 < r) : n * r / (p * r) = n / p ∧
    (n * r % (p * r) = 0 ↔ n % p = 0) := by
  refine ⟨Nat.mul_div_mul_right _ _ hr, ?_⟩
  rw [Nat.mul_mod_mul_right, Nat.mul_eq_zero]
  omega

/-- The tiles as the code computes them, from the rows' `div` and the digests'. -/
theorem ntSym_eval (hs : Stg c) {env : Env}
    (h44 : env.vars 44 = BitVec.ofNat 64 (c.rowsLen / c.cb))
    (h45 : env.vars 45 = BitVec.ofNat 64 (c.rowsLen % c.cb))
    (h56 : env.vars 56 = BitVec.ofNat 64 c.nt) : ntSym.eval env = BitVec.ofNat 64 c.nt := by
  have hrl := hs.rowsLt
  have hcb0 := hs.cb_pos
  obtain ⟨e1, e2⟩ := rows_div (n := c.count) (p := c.pt) hs.rb
  have hrows : c.rowsLen = c.count * c.rb := hs.rows
  have hcb : c.cb = c.pt * c.rb := rfl
  rw [hrows, hcb] at h44 h45
  rw [e1] at h44
  refine ntSym_eval' ?_ h56
  have hle : c.count / c.pt + 1 < 2 ^ 64 := by
    have := Nat.div_le_self c.count c.pt; have := hs.count_lt; omega
  have hm : c.count * c.rb % (c.pt * c.rb) < 2 ^ 64 := by
    have := Nat.mod_lt (c.count * c.rb) (show 0 < c.pt * c.rb from hcb0); have := hs.cb_lt; omega
  rw [ceilS_eval (show (Sym.var 44).eval env = _ from h44) h45 hle hm, ← hs.nt_eq]
  by_cases h : c.count % c.pt = 0
  · simp only [e2.mpr h, h, ite_true]
  · simp only [show ¬c.count * c.rb % (c.pt * c.rb) = 0 from fun h' => h (e2.mp h'), h, ite_false]

omit [Host] in
/-- `x + (a - b)` with `b ≤ a`. -/
theorem add_sub_ofNat {x : BitVec 64} {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    x + (BitVec.ofNat 64 a - BitVec.ofNat 64 b) = x + BitVec.ofNat 64 (a - b) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hb ha),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)]
  omega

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
theorem staged_toL (hp : Placed code k) (hpre : Pre c) (hs : Stg c) (hr : Run c tr)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out NoH cutY (PY c) g st) :
    Eventually tr (fun st' => ∃ g', At2 k c.m0 fsz c.Out NoH cutL (PL c 0) g' st') st := by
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
  refine At2.walkR hr.lift hp hA (hpre.cut_in hA rfl rfl rfl) wY (by simp [AllOf, Stop.RetOk])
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
    have hkept : keptSym.eval (cutY.envAt k g st.data) = BitVec.ofNat 64 c.kept :=
      keptSym_eval' h48 h49 (by omega) (by omega)
    have hk1 := c.kept_le_rb
    have hrb64 : c.rb < 2 ^ 64 := wordOf_lt _ _ (by decide)
    have h2rb : 2 * c.rb < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide)) hrbT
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
      exact add_sub_ofNat hk1 hrb64
    · rw [gOf_some (by rfl)]
      show g 4 + g 49 * BitVec.ofNat 64 2 - keptSym.eval _ = _
      rw [h4, h49, hkept, Nat.zero_mul, Nat.add_zero, mul_ofNat, Nat.mul_comm]
      exact add_ofNat_sub (Nat.le_trans hk1 (Nat.le_mul_of_pos_left _ (by decide))) h2rb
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
