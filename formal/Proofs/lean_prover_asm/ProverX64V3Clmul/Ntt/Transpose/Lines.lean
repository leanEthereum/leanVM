module

public import ProverX64V3Clmul.Ntt.Transpose.Lane
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: the lines' test at `.L…_13`

`c98_step`: from `.L…_13` (`c98`) the closure takes the borrow and tests the lines against the tile.
With `8 · len` at least the tile's length it enters the lane loop (`c98_c192`); else it needs
`need = ⌈len_tile / 8⌉` lines, more than `len`: past the capacity it calls `do_reserve_and_handle`
(back at `c379`), else it goes to the lines' growth (`c117`). The other leaves are no run's:
`row_words` or `tile_rows` zero, and the length's tests that contradict (`gt_ge_false`,
`need_cond`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

/-- `do_reserve_and_handle`'s copy in `pcs` (`pcsReserveSym`), as the walk names it. -/
@[expose] public def reserveLbl : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handle\
NtNtBa_5alloc6GlobalECs1Q7I9Pn6ABD_14pcs_x86v3clmul"

public theorem reserveLbl_eq : reserveLbl = pcsReserveSym := by simp [reserveLbl, pcsReserveSym]

public section
variable [Kraken.Labels]

/-- `a > b` and `b ≥ a` at once: no run. -/
theorem gt_ge_false {env : Env} {a b : Sym}
    (h1 : (SBool.and (SBool.cmp .ult .W64 a b).not (SBool.cmp .eq .W64 a b).not).eval env = true)
    (h2 : (SBool.cmp .ult .W64 b a).not.eval env = true) : False := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, BitVec.ult, decide_eq_false_iff_not] at h1 h2
  exact h1.2 (BitVec.eq_of_toNat_eq (by omega))

/-- A value `v ≠ 0`: the test `v & v = 0` fails. -/
theorem zero_cond {env : Env} {a : Sym} {v : Nat} (ha : a.eval env = BitVec.ofNat 64 v) (hv : 0 < v)
    (hv' : v < 2 ^ 64) (h : (SBool.cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)).eval env = true) : False := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, ha, BitVec.and_self,
    beq_iff_eq] at h
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv'] at this
  simp at this
  omega

/-- `⌈c / 8⌉`, as the code computes it. -/
theorem needS_eval {env : Env} {c : Nat} (h43 : env.vars 43 = BitVec.ofNat 64 c) (hc : c + 7 < 2 ^ 64) :
    (needS.eval env).toNat = (c + 7) / 8 := by
  simp only [needS, Sym.eval, BinOp.apply, low_W64, ext_W64, h43]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
  change ((BitVec.ofNat 64 c + 7#64) >>> 3).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show c < 2 ^ 64 by omega),
    show 7 % 2 ^ 64 = 7 from rfl, Nat.mod_eq_of_lt hc]

omit [Kraken.Labels] in
/-- The length's word, as a number. -/
theorem len_toNat {len : Nat} (h : len * 8 < 2 ^ 64) : (BitVec.ofNat 64 len).toNat = len := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

/-- The test `8 · len ≥ c` failed: `8 · len < c`. -/
theorem short_cond {env : Env} {len c : Nat} (hl : (Sym.load 8 24 8).eval env = BitVec.ofNat 64 len)
    (h43 : env.vars 43 = BitVec.ofNat 64 c) (hc : c < 2 ^ 64) (hlen : len * 8 < 2 ^ 64)
    (h : (SBool.cmp .ult .W64 (.bin .mul .W64 (.load 8 24 8) (.lit 8)) (.var 43)).not.eval env = false) :
    len * 8 < c := by
  have hl2 : env.load 8 24 8 = BitVec.ofNat 64 len := hl
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq,
    Sym.eval, BinOp.apply, ext_W64, hl2, h43] at h
  rwa [BitVec.toNat_mul, len_toNat hlen, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show Width.W64.bits = 64 from rfl, show 8 % 2 ^ 64 = 8 from rfl, Nat.mod_eq_of_lt hlen,
    Nat.mod_eq_of_lt hc] at h

/-- The test `need ≤ len`: as numbers. -/
theorem need_le_cond {env : Env} {len c : Nat} (hl : (Sym.load 8 24 8).eval env = BitVec.ofNat 64 len)
    (h43 : env.vars 43 = BitVec.ofNat 64 c) (hc : c + 7 < 2 ^ 64) (hlen : len * 8 < 2 ^ 64) {b : Bool}
    (h : (SBool.or (SBool.cmp .ult .W64 needS (.load 8 24 8)) (SBool.cmp .eq .W64 needS (.load 8 24 8))).eval
      env = b) : b = decide ((c + 7) / 8 ≤ len) := by
  have hn := needS_eval h43 hc
  have hl2 : env.load 8 24 8 = BitVec.ofNat 64 len := hl
  subst h
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Sym.eval, hl2]
  have he : (needS.eval env == BitVec.ofNat 64 len) = decide ((c + 7) / 8 = len) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h; have := congrArg BitVec.toNat h; rw [hn, len_toNat hlen] at this; exact this
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hn, len_toNat hlen]; exact h
  rw [he, hn, len_toNat hlen, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- The lines the tile needs at most the length while `8 · len` is below it: no run. -/
theorem need_cond {env : Env} {len c : Nat} (hl : (Sym.load 8 24 8).eval env = BitVec.ofNat 64 len)
    (h43 : env.vars 43 = BitVec.ofNat 64 c) (hc : c + 7 < 2 ^ 64) (hlen : len * 8 < 2 ^ 64)
    (h1 : (SBool.or (SBool.cmp .ult .W64 needS (.load 8 24 8)) (SBool.cmp .eq .W64 needS (.load 8 24 8))).eval
      env = true)
    (h2 : (SBool.cmp .ult .W64 (.bin .mul .W64 (.load 8 24 8) (.lit 8)) (.var 43)).not.eval env = false) :
    False := by
  have h1' := need_le_cond hl h43 hc hlen h1
  have h2' := short_cond hl h43 (by omega) hlen h2
  simp only [true_eq_decide_iff] at h1'
  omega

/-- The test `need - len > cap - len`, with `len < need` and `len ≤ cap`: `need > cap`. -/
theorem room_cond {env : Env} {len cap c : Nat} (hl : (Sym.load 8 24 8).eval env = BitVec.ofNat 64 len)
    (hcap : (Sym.load 8 8 8).eval env = BitVec.ofNat 64 cap) (h43 : env.vars 43 = BitVec.ofNat 64 c)
    (hc : c + 7 < 2 ^ 64) (hlen : len * 8 < 2 ^ 64) (hcl : cap < 2 ^ 64) (hlc : len ≤ cap)
    (hln : len < (c + 7) / 8) {b : Bool}
    (h : (SBool.and (SBool.cmp .ult .W64 (.bin .sub .W64 needS (.load 8 24 8))
        (.bin .sub .W64 (.load 8 8 8) (.load 8 24 8))).not
      (SBool.cmp .eq .W64 (.bin .sub .W64 needS (.load 8 24 8))
        (.bin .sub .W64 (.load 8 8 8) (.load 8 24 8))).not).eval env = b) :
    b = decide (cap < (c + 7) / 8) := by
  have hn := needS_eval h43 hc
  have hl2 : env.load 8 24 8 = BitVec.ofNat 64 len := hl
  have hc2 : env.load 8 8 8 = BitVec.ofNat 64 cap := hcap
  have hcn : (BitVec.ofNat 64 cap).toNat = cap := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcl
  have hs1 : (needS.eval env - BitVec.ofNat 64 len).toNat = (c + 7) / 8 - len := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn, len_toNat hlen]; omega), hn, len_toNat hlen]
  have hs2 : (BitVec.ofNat 64 cap - BitVec.ofNat 64 len).toNat = cap - len := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcn, len_toNat hlen]; omega), hcn, len_toNat hlen]
  subst h
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, Sym.eval, BinOp.apply, ext_W64, hl2, hc2]
  have he : (needS.eval env - BitVec.ofNat 64 len == BitVec.ofNat 64 cap - BitVec.ofNat 64 len) =
      decide ((c + 7) / 8 - len = cap - len) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h; have := congrArg BitVec.toNat h; rwa [hs1, hs2] at this
    · intro h; apply BitVec.eq_of_toNat_eq; rw [hs1, hs2]; exact h
  rw [he, hs1, hs2, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

end

public section
variable [Host] {k : Nat} {x : Ctx}

omit [Host] in
/-- The tile's length below `2^61`: its words are the output's. -/
theorem TS.chunk8 [Kraken.Labels] (hx : Ok x) {g : Nat → BitVec 64} {d : MachineData} (h : TS x g d) :
    8 * x.c.chunk ≤ 2 ^ 64 := by
  have hle := hx.tile_le h.2.2.2.1 h.2.2.1
  have hnw := hx.noWrapR _ out_mem
  unfold NoWrap at hnw
  have := Nat.le_add_left x.c.chunk (x.c.chunk * (g 30).toNat)
  dsimp only at hnw
  omega

/-- **`.L…_13`**: the borrow taken, to the lane loop with lines enough (`k192`), else to
`do_reserve_and_handle` past the capacity (`kRes`) or to the lines' growth (`k117`), each with the
scratch's lines `l` and length `len` at `.L…_13`, `8 · len` below the tile's length. -/
theorem c98_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c98 (PT x) g st (rtRel x.Rel)) {R : MachineState → Prop}
    (k192 : ∀ g' st', At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g' st' (rtRel x.Rel) → Eventually (step1 Host.exe) R st')
    (kRes : ∀ (l : BitVec 64 × Nat) (len : Nat) {st' : MachineState}, RtIn x st.data l len 0 →
      len * 8 < x.c.chunk → l.2 < (x.c.chunk + 7) / 8 → Match (c98.envAt k g st.data) w98.S8 st'.data →
      Stop.Ok (c98.envAt k g st.data) k st' (.call reserveLbl 379) → Eventually (step1 Host.exe) R st')
    (k117 : ∀ (l : BitVec 64 × Nat) (len : Nat) {st' : MachineState}, RtIn x st.data l len 0 →
      len * 8 < x.c.chunk → (x.c.chunk + 7) / 8 ≤ l.2 → Match (c98.envAt k g st.data) w98.S9 st'.data →
      st'.pc = Host.addrOf (k + 117) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨hHG, hlo, hhi, hdone, hmo, hrt, hdf⟩, hVG⟩ := hA.p
  obtain ⟨l, len, hIn⟩ := (rtNow_iff hx).mp hrt
  obtain ⟨-, -, hF0, -⟩ := id hIn
  let env := c98.envAt k g st.data
  have hb8 : env.regions[8]? = some (x.cell, 40) := by
    show some (g 29, 40) = _; rw [hHG.2.2.2.2.1]
  obtain ⟨hlen, -, hcap⟩ := cell_loads hb8 hF0
  obtain ⟨htr, hrw⟩ := val_loads (c := c98) hx rfl hVG hmo
  have h43 : env.vars 43 = BitVec.ofNat 64 x.c.chunk := hVG.2.2.2.2.2.2.2.1
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF0.2.2.2.2.2.2.1
  have hlenl : len ≤ l.2 := hF0.2.2.2.1.2
  have h8c := TS.chunk8 hx (g := g) (d := st.data) ⟨hHG, hVG, hlo, hhi, hdone, hmo, hdf⟩
  have hgeom := hx.geom
  have hlen8 : len * 8 < 2 ^ 64 := by omega
  have hc7 : x.c.chunk + 7 < 2 ^ 64 := by omega
  have hrw0 : 0 < x.c.rowWords := Nat.lt_of_le_of_lt (Nat.zero_le _) hgeom.1
  have hrwl : x.c.rowWords < 2 ^ 64 := hx.capture.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htrl : x.c.tileRows < 2 ^ 64 := hx.capture.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have zrw := fun h ↦ zero_cond (env := env) hrw hrw0 hrwl h
  have ztr := fun h ↦ zero_cond (env := env) htr hgeom.2.1 htrl h
  refine At2.walk hp hA w98 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl,
    trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact fun _ ⟨_, hc, _⟩ ↦ (gt_ge_false hc.1 hc.2.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (zrw hc.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (ztr hc.1).elim
  · exact fun st' ⟨hm, hc, hpc⟩ ↦ k192 _ _ (c98_c192 hx hA hm hc.2.2.2.1 hpc).choose_spec
  · exact fun _ ⟨_, hc, _⟩ ↦ (need_cond hlen h43 hc7 hlen8 hc.2.1 hc.2.2.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (zrw hc.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (ztr hc.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (need_cond hlen h43 hc7 hlen8 hc.2.2.2.1 hc.2.2.2.2.1).elim
  · intro st' ⟨hm, hc, hpc⟩
    have hs := short_cond hlen h43 (by omega) hlen8 hc.2.2.1
    have hn := need_le_cond hlen h43 hc7 hlen8 hc.2.1
    simp only [false_eq_decide_iff, Nat.not_le] at hn
    have hr := room_cond hlen hcap h43 hc7 hlen8 (by omega) hlenl hn hc.1
    simp only [true_eq_decide_iff] at hr
    exact kRes l len hIn hs hr hm hpc
  · intro st' ⟨hm, hc, hpc⟩
    have hs := short_cond hlen h43 (by omega) hlen8 hc.2.2.1
    have hn := need_le_cond hlen h43 hc7 hlen8 hc.2.1
    simp only [false_eq_decide_iff, Nat.not_le] at hn
    have hr := room_cond hlen hcap h43 hc7 hlen8 (by omega) hlenl hn hc.1
    simp only [false_eq_decide_iff, Nat.not_lt] at hr
    exact k117 l len hIn hs hr hm hpc

end

end ProverX64V3Clmul.Ntt.Transpose
