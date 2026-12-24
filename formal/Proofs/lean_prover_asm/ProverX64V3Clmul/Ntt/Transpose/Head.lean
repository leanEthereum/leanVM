module

public import ProverX64V3Clmul.Ntt.Transpose.ToHead
public import Elf.X64.Sym.Div
public import Elf.X64.Sym.Cfg.Div
public import ProverAsm.Witness.X64.Tramp.Run.Kit
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.Fixups.FixValues
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: the task loop's head

`head_step`: at the head, the chunk is not `0` (`426`, `panic_const_div_by_zero`, is not taken);
`div` (32- or 64-bit, `step_div`) gives the output's count of chunks, ghost `50`, and its remainder
`0`, ghost `51` (`DivG`); then `SCRATCH`'s state byte is `0` or `1` (`423`, `panic_access_error`, is
not taken), its borrow flag `0` (`420`, `panic_already_borrowed`, is not taken), and the tile is one
of the output's chunks. Two leaves remain for each width, the call of `register` (the state byte
`1`, the thread's first use) and `.L…_13` (`98`); the caller continues from them.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The ghosts with those the head's `div` sets: `50` the output's count of chunks, `51` the
remainder. -/
def gD (x : Ctx) (g : Nat → BitVec 64) : Nat → BitVec 64 :=
  setG (setG g 50 (BitVec.ofNat 64 (x.c.outLen / x.c.chunk))) 51 (BitVec.ofNat 64 (x.c.outLen % x.c.chunk))

/-- The values the head reads at the call of `register`. -/
def σReg : List (Nat × Sym) :=
  [(25, .load 7 8 8), (24, .load 7 0 8), (28, .load 7 48 8), (43, v43S), (26, .load 7 16 8),
    (34, .load 7 24 8), (35, .load 7 32 8), (27, .load 7 40 8), (44, v44S)]

/-- And at `.L…_13`. -/
def σ98 : List (Nat × Sym) :=
  [(28, .load 7 48 8), (25, .load 7 8 8), (24, .load 7 0 8), (43, v43S), (26, .load 7 16 8),
    (34, .load 7 24 8), (35, .load 7 32 8), (27, .load 7 40 8), (44, v44S)]

/-- `register`, the destructors' registration of the thread-local. -/
def registerLbl : Label :=
  "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors10linux_like8register"

/-- The output's count of chunks, as the head computes it from ghosts `50` and `51`. -/
def nChunksS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 50) (.lit m1)) (.ite (.cmp .ult .W64 (.var 51) (.lit 1)) (.lit 1) (.lit 0))

end

theorem code_52 : TransposeLaneMajorClosure0Closure0.code[52]? = some (divDir .W64 .rdi) := by decide +kernel
theorem code_58 : TransposeLaneMajorClosure0Closure0.code[58]? = some (divDir .W32 .rdi) := by decide +kernel

/-- The head reads neither of the divisions' ghosts. -/
theorem head_free : stFree (some 50) head.S = true ∧ stFree (some 51) head.S = true := by
  decide +kernel

public section

/-! ## The geometry -/

variable [Kraken.Labels] {x : Ctx}

theorem Ok.geom (hx : Ok x) : x.c.Geometry := hx.2.2.2.2.2.2.1

/-- The tile is at most `TILE_WORDS = 4096` words (`TCapture.Geometry`). -/
theorem Ok.chunk_le (hx : Ok x) : x.c.chunk ≤ 4096 := hx.geom.chunk_le

theorem Ok.tiles (hx : Ok x) : (reg x.m0 .rsi).toNat < (reg x.m0 .rdx).toNat →
    (reg x.m0 .rdx).toNat ≤ x.c.tiles := hx.2.2.2.2.2.2.2.1

/-- The output is the job's tiles, each a chunk. -/
theorem Ok.outLen_eq (hx : Ok x) : x.c.outLen = x.c.chunk * x.c.tiles := by
  obtain ⟨-, h0, hm, hc, ho, -⟩ := hx.geom
  rw [ho, hc, TCapture.tiles, Nat.mul_comm x.c.tileRows, Nat.mul_assoc,
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)]

theorem Ok.chunk_pos (hx : Ok x) : 0 < x.c.chunk := by
  obtain ⟨hp, h0, -, hc, -⟩ := hx.geom
  rw [hc]
  exact Nat.mul_pos h0 (by omega)

theorem Ok.div_eq (hx : Ok x) : x.c.outLen / x.c.chunk = x.c.tiles := by
  rw [hx.outLen_eq, Nat.mul_div_cancel_left _ hx.chunk_pos]

theorem Ok.mod_eq (hx : Ok x) : x.c.outLen % x.c.chunk = 0 := by
  rw [hx.outLen_eq, Nat.mul_mod_right]

theorem Ok.outLen_lt (hx : Ok x) : x.c.outLen < 2 ^ 64 := hx.capture.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem Ok.chunk_lt (hx : Ok x) : x.c.chunk < 2 ^ 64 := hx.capture.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end

public section
variable [Host] {k : Nat} {x : Ctx}

/-! ## Values at the head -/

theorem cond_eq {env : Env} {a b : Sym} {c : Bool}
    (h : (SBool.cmp .eq .W64 a b).eval env = c) : a.eval env = b.eval env ↔ c = true := by
  simp only [SBool.eval, CmpOp.apply, low_W64] at h
  subst h
  simp

/-- The count of chunks, its remainder `0`. -/
theorem nChunks_eval {env : Env} (h51 : env.vars 51 = 0#64) : nChunksS.eval env = env.vars 50 := by
  simp only [nChunksS, Sym.eval, SBool.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, h51]
  have h01 : (0#64).ult 1#64 = true := by decide
  simp only [h01, ↓reduceIte]
  rw [BitVec.sub_sub, show BitVec.ofNat 64 m1 + BitVec.ofNat 64 1 = 0#64 from rfl,
    BitVec.sub_zero]

omit [Host] in
/-- Ghost `50` and `51` set at the head: its other ghosts as before. -/
theorem gD_ne {g : Nat → BitVec 64} {i : Nat} (h50 : i ≠ 50) (h51 : i ≠ 51) : gD x g i = g i := by
  rw [gD, setG_ne h51, setG_ne h50]

theorem Ph.congr {g g' : Nat → BitVec 64} {d : MachineData} (hP : Ph x g d)
    (he : ∀ i, i < 50 → g' i = g i) : Ph x g' d := by
  obtain ⟨⟨h20, h21, h22, h23, h29, h41, ht⟩, h1, h2, hd, hmo, hrt, hdf⟩ := hP
  rw [← he 20 (by omega)] at h20
  rw [← he 21 (by omega)] at h21
  rw [← he 22 (by omega)] at h22
  rw [← he 23 (by omega)] at h23
  rw [← he 29 (by omega)] at h29
  rw [← he 41 (by omega)] at h41
  rw [← he 30 (by omega)] at h1 h2 hd ht
  exact ⟨⟨h20, h21, h22, h23, h29, h41, ht⟩, h1, h2, hd, hmo, hrt, hdf⟩

theorem Hh.congr {g g' : Nat → BitVec 64} (he : ∀ i, i < 50 → g' i = g i) (a : BitVec 64) :
    Hh x g' a ↔ Hh x g a := by
  unfold Hh
  rw [he 30 (by omega)]

/-- **The head with the `div`'s ghosts set.** -/
theorem head_gD {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) head (Ph x) g st) :
    At2 k x.m0 176 x.Out (Hh x) head (Ph x) (gD x g) st := by
  have hA1 := hA.update (j := 50) (x := BitVec.ofNat 64 (x.c.outLen / x.c.chunk)) (by decide)
    (by decide) head_free.1 (Hh.congr fun i hi ↦ setG_ne (by omega))
    (hA.p.congr fun i hi ↦ setG_ne (by omega))
  exact hA1.update (j := 51) (by decide) (by decide) head_free.2
    (Hh.congr fun i hi ↦ setG_ne (by omega)) (hA.p.congr fun i hi ↦ gD_ne (by omega) (by omega))

/-- The view's words at the head: the chunk and the output's length. -/
theorem head_view (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (hP : Ph x g d) :
    (Sym.load 6 8 8).eval (head.envAt k g d) = BitVec.ofNat 64 x.c.chunk ∧
      (Sym.load 6 16 8).eval (head.envAt k g d) = BitVec.ofNat 64 x.c.outLen := by
  have hb6 : (head.envAt k g d).regions[6]? = some (x.c.view, 24) := by
    show some (g 22, 24) = _; rw [hP.1.2.2.1]
  have hmap := hx.capture
  exact ⟨load_at hb6 rfl (hP.2.2.2.2.1.word hx view_mem (o := 8) (by simp) rfl hmap.2.2.2.2.2.1),
    load_at hb6 rfl (hP.2.2.2.2.1.word hx view_mem (o := 16) (by simp) rfl hmap.2.2.2.2.2.2.1)⟩

/-- `SCRATCH`'s words at a cut whose region `8` is the cell: the borrow flag `0`, the state byte `0`
or `1`. -/
theorem cell_vals (hx : Ok x) {c : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (hb8 : (c.envAt k g d).regions[8]? = some (x.cell, 40)) (hrt : RtNow x.scr d) :
    (Sym.load 8 0 8).eval (c.envAt k g d) = 0#64 ∧
      ∃ s, (Sym.un (.zext .W8) .W32 (.load 8 32 1)).eval (c.envAt k g d) = BitVec.ofNat 64 s ∧
        (s = 0 ∨ s = 1) := by
  obtain ⟨σ, l, hst, -⟩ := hrt
  have hsc := (hst.2.1 0 hx.tlsT).1
  obtain ⟨s, hs1, hs01⟩ := hsc.2.2.2.2.1
  refine ⟨?_, s, ProverX64V3Clmul.Pool.Fixups.eval_zext8 ?_ (by omega), hs01⟩
  · show (c.envAt k g d).load 8 0 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb8,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    show BitVec.ofNat 64 (wordOf d.dmem x.cell 8) = _
    rw [show wordOf d.dmem x.cell 8 = 0 from hsc.1.2]
  · rw [ProverX64V3Clmul.Pool.load_eq_wordOf, Env.base_eq hb8]
    show BitVec.ofNat 64 (wordOf d.dmem (x.cell + 32#64) 1) = _
    rw [show wordOf d.dmem (x.cell + 32#64) 1 = s from hs1.2]

/-- `SCRATCH`'s state byte, `0` or `1`: the head's test for a destroyed thread-local fails. -/
theorem state_cond {env : Env} {s : Nat} (hz : (Sym.un (.zext .W8) .W32 (.load 8 32 1)).eval env = BitVec.ofNat 64 s)
    (hs : s = 0 ∨ s = 1)
    (h1 : (SBool.cmp .eq .W32 (.un (.zext .W8) .W32 (.load 8 32 1)) (.lit 1)).not.eval env = true)
    (h2 : (SBool.cmp .eq .W32 (.bin .and .W32 (.un (.zext .W8) .W32 (.load 8 32 1))
      (.un (.zext .W8) .W32 (.load 8 32 1))) (.lit 0)).not.eval env = true) : False := by
  change (!CmpOp.apply .eq .W32 ((Sym.un (.zext .W8) .W32 (.load 8 32 1)).eval env) (BitVec.ofNat 64 1)) = true at h1
  change (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 ((Sym.un (.zext .W8) .W32 (.load 8 32 1)).eval env)
    ((Sym.un (.zext .W8) .W32 (.load 8 32 1)).eval env)) (BitVec.ofNat 64 0)) = true at h2
  rw [hz] at h1 h2
  rcases hs with rfl | rfl
  · revert h2; decide
  · revert h1; decide

/-- The borrow flag `0`: the head's test for a held borrow fails. -/
theorem borrow_cond {env : Env} (hz : (Sym.load 8 0 8).eval env = 0#64)
    (h : (SBool.cmp .eq .W64 (.load 8 0 8) (.lit 0)).not.eval env = true) : False := by
  change (!CmpOp.apply .eq .W64 ((Sym.load 8 0 8).eval env) (BitVec.ofNat 64 0)) = true at h
  rw [hz] at h
  revert h; decide

/-- The tile is one of the job's: the head's test that it is past the output's chunks fails. -/
theorem tile_cond (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (hP : Ph x g d)
    (h : (SBool.cmp .ult .W64 (.var 30) nChunksS).not.eval (head.envAt k (gD x g) d) = true) : False := by
  have h51 : (head.envAt k (gD x g) d).vars 51 = 0#64 := by
    show gD x g 51 = _; rw [gD, setG_eq, hx.mod_eq]
  change (!CmpOp.apply .ult .W64 ((Sym.var 30).eval (head.envAt k (gD x g) d))
    (nChunksS.eval (head.envAt k (gD x g) d))) = true at h
  rw [nChunks_eval h51] at h
  change (!CmpOp.apply .ult .W64 (gD x g 30) (gD x g 50)) = true at h
  rw [gD_ne (by decide) (by decide), show gD x g 50 = _ from by rw [gD, setG_ne (by decide), setG_eq],
    hx.div_eq] at h
  simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not] at h
  have h1 := hP.2.2.1
  have h2 := hx.tiles (Nat.lt_of_le_of_lt hP.2.1 h1)
  have ht : x.c.tiles < 2 ^ 64 := by
    have := hx.div_eq ▸ Nat.div_le_self x.c.outLen x.c.chunk
    have := hx.outLen_lt
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht] at h
  omega

/-- The chunk is not `0`: the head's test for a division by zero fails. -/
theorem chunk_cond (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (hP : Ph x g d)
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 6 8 8) (.load 6 8 8)) (.lit 0)).eval
      (head.envAt k g d) = true) : False := by
  change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 6 8 8).eval (head.envAt k g d))
    ((Sym.load 6 8 8).eval (head.envAt k g d))) (BitVec.ofNat 64 0) = true at h
  rw [(head_view hx hP).1] at h
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.chunk_lt] at this
  have := hx.chunk_pos
  omega

/-- The 32-bit division's test: the output's length and the chunk below `2 ^ 32`. -/
theorem div32_cond (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (hP : Ph x g d)
    (h : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 6 16 8) (.load 6 8 8)) (.lit 32))
      (.lit 0)).eval (head.envAt k g d) = true) : x.c.outLen < 2 ^ 32 ∧ x.c.chunk < 2 ^ 32 := by
  change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
    ((Sym.load 6 16 8).eval (head.envAt k g d)) ((Sym.load 6 8 8).eval (head.envAt k g d)))
    (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true at h
  rw [(head_view hx hP).1, (head_view hx hP).2] at h
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, hs, beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  change ((BitVec.ofNat 64 x.c.outLen ||| BitVec.ofNat 64 x.c.chunk) >>> 32).toNat = (0#64).toNat at this
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.chunk_lt, Nat.mod_eq_of_lt hx.outLen_lt,
    Nat.shiftRight_eq_div_pow] at this
  have h1 : x.c.outLen ≤ x.c.outLen ||| x.c.chunk := Nat.left_le_or
  have h2 : x.c.chunk ≤ x.c.outLen ||| x.c.chunk := by rw [Nat.lor_comm]; exact Nat.left_le_or
  simp at this
  omega

/-- The `div`'s operands at a head leaf: RDX `0`, RDI the chunk, not `0`, and the ghosts `50` and
`51` the quotient and remainder of the output's length, RAX's low `w` bits, by it. -/
theorem div_args (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (hP : Ph x g d)
    {S : SState} {m : MachineData} (hm : Match (head.envAt k (gD x g) d) S m) {w : Width}
    (hw : w = .W32 ∨ w = .W64) (hrdi : S.reg .rdi = some (.load 6 8 8)) (hrdx : S.reg .rdx = some (.lit 0))
    (hrax : (low w (m.regs.get64 .rax)).toNat = x.c.outLen) (h32 : w = .W32 → x.c.chunk < 2 ^ 32) :
    low w (m.regs.get64 .rdx) = 0 ∧ low w (m.regs.get64 .rdi) ≠ 0 ∧
      (head.envAt k (gD x g) d).vars 50 = udivW w (m.regs.get64 .rax) (m.regs.get64 .rdi) ∧
      (head.envAt k (gD x g) d).vars 51 = umodW w (m.regs.get64 .rax) (m.regs.get64 .rdi) := by
  have hP' := hP.congr (g' := gD x g) fun i hi ↦ gD_ne (by omega) (by omega)
  have hv := head_view (k := k) hx hP'
  have hc := hx.chunk_pos
  have hcl := hx.chunk_lt
  have hrdi' : (low w (m.regs.get64 .rdi)).toNat = x.c.chunk := by
    rw [hm.regs .rdi _ hrdi, hv.1, low_toNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl]
    rcases hw with rfl | rfl
    · exact Nat.mod_eq_of_lt (h32 rfl)
    · exact Nat.mod_eq_of_lt hcl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm.regs .rdx _ hrdx]
    rcases hw with rfl | rfl <;> rfl
  · intro h0
    have := congrArg BitVec.toNat h0
    rw [hrdi'] at this
    simp at this
    omega
  · show gD x g 50 = _
    rw [gD, setG_ne (by decide), setG_eq, udivW, hrax, hrdi']
  · show gD x g 51 = _
    rw [gD, setG_eq, umodW, hrax, hrdi']

/-- RAX at the 32-bit division: the output's length. -/
theorem rax32 (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (hP : Ph x g d) {m : MachineData}
    (hm : Match (head.envAt k (gD x g) d) wHead.S1 m) (h32 : x.c.outLen < 2 ^ 32) :
    (low .W32 (m.regs.get64 .rax)).toNat = x.c.outLen := by
  have hP' := hP.congr (g' := gD x g) fun i hi ↦ gD_ne (by omega) (by omega)
  rw [hm.regs .rax _ wHead_regs.1]
  show (low .W32 (ext .W32 (low .W32 ((Sym.load 6 16 8).eval (head.envAt k (gD x g) d))))).toNat = _
  rw [(head_view hx hP').2]
  simp only [low, ext, BitVec.toNat_setWidth, BitVec.toNat_ofNat, show Width.W32.bits = 32 from rfl]
  omega

/-- RAX at the 64-bit division: the output's length. -/
theorem rax64 (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (hP : Ph x g d) {m : MachineData}
    (hm : Match (head.envAt k (gD x g) d) wHead.S2 m) :
    (low .W64 (m.regs.get64 .rax)).toNat = x.c.outLen := by
  have hP' := hP.congr (g' := gD x g) fun i hi ↦ gD_ne (by omega) (by omega)
  rw [hm.regs .rax _ wHead_regs.2.2.2.1, (head_view hx hP').2, low_W64, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx.outLen_lt]

/-- **The task loop's head**: its tests and its `div` (32- or 64-bit) pass, to the call of `register`
(the thread's first use of `SCRATCH`) or to `.L…_13`, with the `div`'s ghosts set (`gD`). -/
theorem head_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) head (Ph x) g st) {R : MachineState → Prop}
    (kReg : ∀ {S : SState} {st' : MachineState},
      callOk2 σReg [] [] head c365 9 S [(0, 0, 120)] [] [] = true → S.reg .rsp = some (.ptr 0 0) →
      Match (head.envAt k (gD x g) st.data) S st'.data →
      Stop.Ok (head.envAt k (gD x g) st.data) k st' (.call registerLbl 365) → Eventually (step1 Host.exe) R st')
    (k98 : ∀ {S : SState} {st' : MachineState}, edgeOk2 σ98 head c98 9 S [(0, 24, 120)] = true →
      Match (head.envAt k (gD x g) st.data) S st'.data → st'.pc = Host.addrOf (k + 98) →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hA' := head_gD hA
  have hP := hA.p
  have hP' := hA'.p
  obtain ⟨hb0, s, hz, hs01⟩ := cell_vals (c := head) hx
    (show some (gD x g 29, 40) = _ by rw [hP'.1.2.2.2.2.1]) hP'.2.2.2.2.2.1
  refine At2.walk hp hA' wHead ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · intro st' ⟨_, hc, _⟩
    exact (chunk_cond hx hP' hc.1).elim
  · -- `divl`
    intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨d1, pc1⟩ := st1
    simp only [Stop.Ok] at hpc
    subst hpc
    have h32 := div32_cond hx hP' hc.1
    obtain ⟨a1, a2, a3, a4⟩ := div_args hx hP hm (w := .W32) (Or.inl rfl) wHead_regs.2.1
      wHead_regs.2.2.1 (rax32 hx hP hm h32.1) fun _ ↦ h32.2
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rdi) (i := 50) (j := 51)
      (infix_one hp.1 code_58) hm a1 a2 a3 a4) fun s1 hs ↦ ?_
    obtain ⟨hps, hms⟩ := hs
    refine walk_then hp wD32 hA'.wf
      ⟨trivial, rfl, trivial, trivial, trivial, rfl, trivial, trivial, trivial⟩
      (by rw [hps, Nat.add_assoc]) hms ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    iterate 4 exact fun _ ⟨_, hc, _⟩ ↦ (tile_cond hx hP hc.2.2.1).elim
    · exact fun _ ⟨_, hc, _⟩ ↦ (state_cond hz hs01 hc.1 hc.2.1).elim
    · exact fun _ ⟨hm', _, hpc'⟩ ↦ kReg wD32_5 wD32_5_rsp hm' hpc'
    · exact fun _ ⟨_, hc, _⟩ ↦ (borrow_cond hb0 hc.1).elim
    · exact fun _ ⟨hm', _, hpc'⟩ ↦ k98 wD32_7 hm' hpc'
  · -- `divq`
    intro st1 ⟨hm, hc, hpc⟩
    obtain ⟨d1, pc1⟩ := st1
    simp only [Stop.Ok] at hpc
    subst hpc
    obtain ⟨a1, a2, a3, a4⟩ := div_args hx hP hm (w := .W64) (Or.inr rfl) wHead_regs.2.2.2.2.1
      wHead_regs.2.2.2.2.2 (rax64 hx hP hm) fun h ↦ absurd h (by decide)
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rdi) (i := 50) (j := 51)
      (infix_one hp.1 code_52) hm a1 a2 a3 a4) fun s1 hs ↦ ?_
    obtain ⟨hps, hms⟩ := hs
    refine walk_then hp wD64 hA'.wf
      ⟨trivial, rfl, trivial, trivial, trivial, rfl, trivial, trivial, trivial⟩
      (by rw [hps, Nat.add_assoc]) hms ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    iterate 4 exact fun _ ⟨_, hc, _⟩ ↦ (tile_cond hx hP hc.2.2.1).elim
    · exact fun _ ⟨_, hc, _⟩ ↦ (state_cond hz hs01 hc.1 hc.2.1).elim
    · exact fun _ ⟨hm', _, hpc'⟩ ↦ kReg wD64_5 wD64_5_rsp hm' hpc'
    · exact fun _ ⟨_, hc, _⟩ ↦ (borrow_cond hb0 hc.1).elim
    · exact fun _ ⟨hm', _, hpc'⟩ ↦ k98 wD64_7 hm' hpc'

end

end ProverX64V3Clmul.Ntt.Transpose
