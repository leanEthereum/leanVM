module

public import ProverX64V3Clmul.Ntt.Transpose.Grow
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: the new lines

Within the capacity, `.L…_13` goes to `.L…_16` (`c117`, `c98_c117`); after `do_reserve_and_handle`
so does `c379` (`c379_c117`). There (`PG` at ghost `73`) the closure zeroes the new lines but the last
by `memset` (`c132`), then the last (`c138`, `P138`: the line `need - 1`, region `14`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne)
open ProverAsm.Statement.RawVec (ReserveSpecFor)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- **At `.L…_16`** (`c117`): the growth's facts at ghost `73`, and ghost `69` the same. -/
def P117 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PG x 73 (fun _ ↦ True) g d ∧ g 69 = g 73

/-- **After `memset`** (`c132`): the growth's facts at ghost `73`, ghost `72` the buffer. -/
def P132 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PG x 73 (· = g 72) g d

/-- **At the last new line** (`c138`): the tile's facts, the scratch borrowed at lines `l` enough for
the tile, the line `need - 1` (ghost `46`) at ghost `45`. -/
def P138 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  TS x g d ∧ ∃ l len, RtIn x d l len (2 ^ 64 - 1) ∧ needOf x ≤ l.2 ∧ len * 8 < x.c.chunk ∧
    g 46 = BitVec.ofNat 64 (needOf x - 1) ∧ g 45 = l.1 + BitVec.ofNat 64 (64 * (needOf x - 1))

end

public section

/-- **The length set**: a scratch whose cell but bytes `24` to `32` is kept, its length now `len'`. -/
theorem ScratchF.setLen {d d' : DataMem} {c : BitVec 64} {l : BitVec 64 × Nat} {f len len' : Nat}
    (h : ScratchF d c l f len) (hk : Kept d d') {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hr : ∀ i < scratchCellBytes, (i < 24 ∨ 32 ≤ i) → ¬ R (c + BitVec.ofNat 64 i))
    (hw : WordAt d' (c + 24#64) 8 len') (hle : len' ≤ l.2) : ScratchF d' c l f len' := by
  obtain ⟨h0, h8, h16, -, ⟨s, h32, hs32⟩, hal, hnw, hmap, hcm, hcnw⟩ := h
  have off : ∀ o n, o + n ≤ scratchCellBytes → (o + n ≤ 24 ∨ 32 ≤ o) → ∀ i < n,
      (d.get? (c + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome →
        ¬ R (c + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o n hon ho i hi _ ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]; exact hr _ (by omega) (by omega)
  exact ⟨h0.of_sameOutside hs fun i hi _ ↦ hr i (by unfold scratchCellBytes; omega) (by omega),
    h8.of_sameOutside hs (off 8 8 (by decide) (by decide)),
    h16.of_sameOutside hs (off 16 8 (by decide) (by decide)), ⟨hw, hle⟩,
    ⟨s, h32.of_sameOutside hs (off 32 1 (by decide) (by decide)), hs32⟩, hal, hnw,
    fun i hi ↦ hk _ (hmap i hi), fun i hi ↦ hk _ (hcm i hi), hcnw⟩

section
variable [Kraken.Labels]

/-- `v << 6`, `v` a line's index. -/
theorem shl6_eval {env : Env} {v : Sym} {i : Nat} (hv : v.eval env = BitVec.ofNat 64 i) :
    (Sym.bin .shl .W64 v (.lit 6)).eval env = BitVec.ofNat 64 (64 * i) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hv]
  rw [show shiftCount .W64 (BitVec.ofNat 64 6) = 6 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod,
    Nat.mul_comm]

/-- `v << 3`. -/
theorem shl3_eval {env : Env} {v : Sym} {i : Nat} (hv : v.eval env = BitVec.ofNat 64 i) :
    (Sym.bin .shl .W64 v (.lit 3)).eval env = BitVec.ofNat 64 (8 * i) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hv]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod,
    Nat.mul_comm]

omit [Kraken.Labels] in
/-- A 32-aligned address's low five bits. -/
theorem and31 {a : BitVec 64} (h : a.toNat % 32 = 0) : (a &&& BitVec.ofNat 64 31).toNat = 0 := by
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 31).toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact h

/-- `a > b` while `b ≥ a`: no run. -/
theorem gt_false {env : Env} {a b : Sym}
    (h : (SBool.and (SBool.cmp .ult .W64 a b).not (SBool.cmp .eq .W64 a b).not).eval env = true)
    (hle : (a.eval env).toNat ≤ (b.eval env).toNat) : False := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Bool.and_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, BitVec.ult, decide_eq_false_iff_not] at h
  exact h.2 (BitVec.eq_of_toNat_eq (by omega))

omit [Kraken.Labels] in
/-- `~a + b`, `a < b`: `b - a - 1`. -/
theorem not_add_ofNat {a b : Nat} (hab : a < b) (hb : b < 2 ^ 64) :
    ~~~(BitVec.ofNat 64 a) + BitVec.ofNat 64 b = BitVec.ofNat 64 (b - a - 1) := by
  apply BitVec.eq_of_toNat_eq
  have ha : a < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show b - a - 1 < 2 ^ 64 by omega)]
  omega

omit [Kraken.Labels] in
/-- `-64 + (a + (b + 64))` is `a + b`. -/
theorem m64_add (a b : BitVec 64) :
    BitVec.ofNat 64 18446744073709551552 + (a + (b + BitVec.ofNat 64 64)) = a + b := by
  rw [BitVec.add_comm b, ← BitVec.add_assoc a, BitVec.add_comm a, BitVec.add_assoc, ← BitVec.add_assoc,
    show BitVec.ofNat 64 18446744073709551552 + BitVec.ofNat 64 64 = 0#64 from rfl, BitVec.zero_add,
    BitVec.add_comm]

omit [Kraken.Labels] in
/-- An 8-byte write's bytes are its value's word. -/
theorem wordAt_of_write {d : DataMem} {a w : BitVec 64}
    (h : BytesAt d a ((List.range 8).map (Sym.byteOf w))) : WordAt d a 8 w.toNat := by
  refine wordAt_of_digits w.isLt fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

variable {x : Ctx}

/-- **Line `i` of the scratch as a cut's new region `14`**, born: data memory, not wrapping, apart
from the regions of `.L…_13`, outer memory or unmapped at the entry. -/
theorem fresh_line (hx : Ok x) {B : Cut2} (hc : B.rs.take 14 = rsV) (hlen : B.rs.length = 15)
    (hborn : 14 ∈ B.born) {g : Nat → BitVec 64} (hHG : HG x g) (hVG : VG x g) (e17 : g 17 = x.fb)
    (e5 : g 5 = x.a) (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset") {d : MachineData}
    {l : BitVec 64 × Nat} {len f : Nat} (hIn : RtIn x d l len f) {i : Nat} (hi : i < l.2)
    (hb : (B.regions g)[14]? = some (l.1 + BitVec.ofNat 64 (64 * i), 64)) :
    Fresh2 x.m0 d x.Out B g 14 := by
  obtain ⟨_, -, hF, -, hR⟩ := id hIn
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hmapL : Mapped d.dmem l.1 (64 * l.2) := hF.2.2.2.2.2.2.2.1
  have lin : ∀ j < 64, InRange (lineBlock l).1 (lineBlock l).2 (l.1 + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 j) :=
    fun j hj ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact inRange_self (by unfold lineBlock lineBytes; dsimp only; omega)
  refine fresh2_new hlen hborn hb (fun j hj ↦ by rw [ProverAsm.Runtime.add_ofNat_add]; exact hmapL _ (by omega))
    (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) (fun r2 b2 n2 hne hb2 _ ↦ ?_)
    fun j hj ↦ ?_
  · have hr2 : r2 < 14 := by
      rcases Nat.lt_or_ge r2 15 with h | h
      · omega
      · rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb2
        cases hb2
    obtain ⟨hn2, hnot⟩ := linesNotV hx hc hHG hVG e17 e5 e18 e19 hR hr2 hb2
    exact apart_of_ne (by decide) hn2 fun j hj k hk e ↦ hnot k hk (e ▸ lin j hj)
  · exact (hR.linesOut hx.tlsT (lin j hj)).imp id Option.isNone_iff_eq_none.mp

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **`.L…_13` to `.L…_16`**, with fewer lines than the tile needs but capacity enough. -/
theorem c98_c117 (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c98 (PT x) g st (rtRel x.Rel)) {l : BitVec 64 × Nat} {len : Nat}
    (hIn : RtIn x st.data l len 0) (hs : len * 8 < x.c.chunk) (hr : needOf x ≤ l.2) {st' : MachineState}
    (hm : Match (c98.envAt k g st.data) w98.S9 st'.data) (hpc : st'.pc = Host.addrOf (k + 117)) :
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c117 (P117 x) g' st' (rtRel x.Rel) := by
  obtain ⟨⟨hHG, hlo, hhi, hdone, hmo, -, hdf⟩, hVG⟩ := hA.p
  obtain ⟨_, _, hF0, _⟩ := id hIn
  let env := c98.envAt k g st.data
  have hb8 : env.regions[8]? = some (x.cell, 40) := by
    show some (g 29, 40) = _; rw [hHG.2.2.2.2.1]
  obtain ⟨hlen, -, -⟩ := cell_loads hb8 hF0
  have h43 : env.vars 43 = BitVec.ofNat 64 x.c.chunk := hVG.2.2.2.2.2.2.2.1
  have h8c := TS.chunk8 hx (g := g) (d := st.data) ⟨hHG, hVG, hlo, hhi, hdone, hmo, hdf⟩
  have hlen8 : len * 8 < 2 ^ 64 := by omega
  have hok := w98_9
  have hwi : writesWithin w98.S9 [(0, 16, 104), (8, 0, 8)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hW := hm.sameOutside_within hA.wf hwi
  obtain ⟨hIn1, hfoot⟩ := c98_borrow hx hA (by decide) hm hwi w98_9_flag hIn
  let g' := gOf [(69, .load 8 24 8), (73, .load 8 24 8), (70, v70S)] env
  have h73 : (g' 73).toNat = len := by
    show ((Sym.load 8 24 8).eval env).toNat = _; rw [hlen, len_toNat hlen8]
  have h70 : (g' 70).toNat = needOf x - len :=
    v70_toNat hlen h43 (by omega) hlen8 (by omega)
  have hmo' := hmo.trans hx hW hfoot
  refine ⟨g', hA.next (S := w98.S9) (B := c117) (σ := [(69, .load 8 24 8), (73, .load 8 24 8), (70, v70S)])
    (p := 14) (lim := [(0, 16, 104), (8, 0, 8)]) hm hpc hok (fresh2_none (by decide))
    (fun q hq ↦ aliasesV_eval (c := c117) (g' := g') hx rfl hHG hVG hmo' q
      (by rw [show c117.aliases = aliasesV from rfl] at hq; exact hq))
    (fun q hq ↦ by simp [c117, base] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w98_9_cov (H' := Hh x g') fun a h ↦ h) ⟨⟨⟨hHG, hVG, hlo, hhi,
      hdone.trans hx (Nat.le_of_lt hhi) hW hfoot, hmo', hm.df.trans hdf⟩, by rw [h73]; exact hs,
      BitVec.eq_of_toNat_eq (by rw [h70, h73, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]),
      l, by rw [h73]; exact hIn1, hr, trivial⟩, rfl⟩⟩

/-- **After `do_reserve_and_handle`, `.L…_16`**: the old length is the cell's. -/
theorem c379_c117 (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c379 (PG x 69 fun _ ↦ True) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out (Hh x) c117 (P117 x) g' st'
        (rtRel x.Rel)) st := by
  obtain ⟨⟨hHG, hVG, hlo, hhi, hdone, hmo, hdf⟩, hlt, h70, l, hIn, hr, -⟩ := hA.p
  obtain ⟨_, _, hF0, _⟩ := id hIn
  let env := c379.envAt k g st.data
  have hb8 : env.regions[8]? = some (x.cell, 40) := by
    show some (g 29, 40) = _; rw [hHG.2.2.2.2.1]
  obtain ⟨hlen, -, -⟩ := cell_loads hb8 hF0
  let g' := gOf [(73, .load 8 24 8)] env
  refine At2.walk hp hA w379 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ⟨g', ?_⟩, trivial⟩
  have hok := w379_0
  have hwi : writesWithin w379.S0 [] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hW := hm.sameOutside_within hA.wf hwi
  have hnone : ∀ a, InLim env [] a → Foot x a := fun a ⟨q, hq, _⟩ ↦ absurd hq List.not_mem_nil
  have h73 : gOf [(73, .load 8 24 8)] (c379.envAt k g st.data) 73 = g 69 := by
    show (Sym.load 8 24 8).eval env = _; rw [hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hmo' := hmo.trans hx hW hnone
  refine hA.next (S := w379.S0) (B := c117) (σ := [(73, .load 8 24 8)]) (p := 14) (lim := []) hm hpc hok
    (fresh2_none (by decide))
    (fun q hq ↦ aliasesV_eval (c := c117) (g' := g') hx rfl hHG hVG hmo' q
      (by rw [show c117.aliases = aliasesV from rfl] at hq; exact hq))
    (fun q hq ↦ by simp [c117, base] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w379_cov (H' := Hh x g') fun a h ↦ h) ⟨⟨⟨hHG, hVG, hlo, hhi,
      hdone.trans hx (Nat.le_of_lt hhi) hW hnone, hmo', hm.df.trans hdf⟩, by rw [h73]; exact hlt,
      by rw [h73]; exact h70, l, by
        rw [h73]
        exact hIn.frame hx (hm.kept_ro hA.wf) hW fun a ⟨q, hq, _⟩ ↦ absurd hq List.not_mem_nil, hr,
      trivial⟩, h73.symm⟩

/-- **An edge to the last new line** (`c138`) from a cut whose first fourteen regions are
`.L…_13`'s, writing nothing: the line `need - 1` at ghost `45`, its index at ghost `46`. -/
theorem to138 (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hh x) A P g st (rtRel x.Rel))
    (hTS : TS x g st.data) (e18 : g 18 = gotAddr "memcpy") (e19 : g 19 = gotAddr "memset")
    {a45 a46 : Sym} {S : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + 138)) (hok : edgeOk2 [(45, a45), (46, a46)] A c138 14 S [] = true)
    (hcov : (A.dirty ++ []).all (covered [(45, a45), (46, a46)] [] A c138) = true)
    {l : BitVec 64 × Nat} {len : Nat} (hIn : RtIn x st.data l len (2 ^ 64 - 1)) (hr : needOf x ≤ l.2)
    (hlt : len * 8 < x.c.chunk)
    (h45 : a45.eval (A.envAt k g st.data) = l.1 + BitVec.ofNat 64 (64 * (needOf x - 1)))
    (h46 : a46.eval (A.envAt k g st.data) = BitVec.ofNat 64 (needOf x - 1)) :
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c138 (P138 x) g' st' (rtRel x.Rel) := by
  obtain ⟨hHG, hVG, hlo, hhi, hdone, hmo, hdf⟩ := hTS
  let env := A.envAt k g st.data
  let g' := gOf [(45, a45), (46, a46)] env
  have hwi : writesWithin S [] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hW := hm.sameOutside_within hA.wf hwi
  have hnone : ∀ a, InLim env [] a → Foot x a := fun a ⟨q, hq, _⟩ ↦ absurd hq List.not_mem_nil
  have hIn' : RtIn x st'.data l len (2 ^ 64 - 1) :=
    hIn.frame hx (hm.kept_ro hA.wf) hW fun a ⟨q, hq, _⟩ ↦ absurd hq List.not_mem_nil
  have hmo' := hmo.trans hx hW hnone
  have hcpos := hx.chunk_pos
  have hneed : 0 < needOf x := by unfold needOf; omega
  obtain ⟨_, _, hF, _⟩ := id hIn
  have hal : l.1.toNat % 64 = 0 := hF.2.2.2.2.2.1
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hb14 : (c138.envAt k g' st'.data).regions[14]? = some (l.1 + BitVec.ofNat 64 (64 * (needOf x - 1)), 64) := by
    show some (g' 45, 64) = _; rw [show g' 45 = _ from h45]
  refine ⟨g', hA.next (S := S) (B := c138) (σ := [(45, a45), (46, a46)]) (p := 14) (lim := []) hm hpc hok
    (fresh_line hx (B := c138) (g := g') rfl rfl (by decide) hHG hVG (g17_eq hA : g 17 = x.fb)
      (hA.fixed.regs .rdi : g 5 = _) e18 e19 hIn' (i := needOf x - 1) (by omega) hb14)
    (fun q hq ↦ aliasesV_eval (c := c138) (g' := g') hx rfl hHG hVG hmo' q
      (by rw [show c138.aliases = aliasesV from rfl] at hq; exact hq))
    (fun q hq ↦ ?_)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) hcov (H' := Hh x g') fun a h ↦ h)
    ⟨⟨hHG, hVG, hlo, hhi, hdone.trans hx (Nat.le_of_lt hhi) hW hnone, hmo', hm.df.trans hdf⟩, l, len, hIn',
      hr, hlt, h46, h45⟩⟩
  rw [show c138.bounds = [alignFactAt 14 0 32] from rfl, List.mem_singleton] at hq
  subst hq
  simp only [alignFactAt, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [Env.base_eq hb14]
  show ((l.1 + BitVec.ofNat 64 (64 * (needOf x - 1)) + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 31).toNat < 1
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, and31]
  · decide
  · rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- **`.L…_16` with one line to add**: to its zeroing (`c138`). -/
theorem c117_c138 (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c117 (P117 x) g st (rtRel x.Rel)) {st' : MachineState}
    (hm : Match (c117.envAt k g st.data) w117.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + 138))
    (hc : (SBool.cmp .ult .W64 (.var 70) (.lit 2)).eval (c117.envAt k g st.data) = true) :
    ∃ g', At2 k x.m0 176 x.Out (Hh x) c138 (P138 x) g' st' (rtRel x.Rel) := by
  obtain ⟨⟨hTS, hlt, h70, l, hIn, hr, -⟩, -⟩ := hA.p
  obtain ⟨hHG, hVG, -, -, -, -, -⟩ := hTS
  obtain ⟨_, _, hF, _⟩ := id hIn
  let env := c117.envAt k g st.data
  have hb8 : env.regions[8]? = some (x.cell, 40) := by
    show some (g 29, 40) = _; rw [hHG.2.2.2.2.1]
  obtain ⟨-, hptr, -⟩ := cell_loads hb8 hF
  have hneed : (g 73).toNat < needOf x := by unfold needOf; omega
  have h70n : needOf x - (g 73).toNat < 2 := by
    have h := hc
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at h
    change (g 70).toNat < (BitVec.ofNat 64 2).toNat at h
    have hc := hx.chunk_lt
    rw [h70, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show needOf x - (g 73).toNat < 2 ^ 64 by
      unfold needOf; omega)] at h
    exact h
  have h73 : (Sym.var 73).eval env = BitVec.ofNat 64 (g 73).toNat := by
    show g 73 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine to138 hx hA hA.p.1.1 ((Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans
    (hA.m.labels _ 2 rfl)) ((Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans
    (hA.m.labels _ 3 rfl)) hm hpc w117_0 w117_0_cov hIn hr hlt ?_ ?_
  · show (Sym.load 8 16 8).eval env + (Sym.bin .shl .W64 (.var 73) (.lit 6)).eval env = _
    rw [hptr, shl6_eval h73, show (g 73).toNat = needOf x - 1 by omega]
  · show g 73 = _
    rw [show needOf x - 1 = (g 73).toNat by omega, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **After `memset`, the last new line** (`c138`). -/
theorem c132_c138 (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c132 (P132 x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out (Hh x) c138 (P138 x) g' st'
        (rtRel x.Rel)) st := by
  obtain ⟨hTS, hlt, h70, l, hIn, hr, h72⟩ := hA.p
  let env := c132.envAt k g st.data
  have hneed : (g 73).toNat < needOf x := by unfold needOf; omega
  have hnl : needOf x < 2 ^ 64 := by have := hx.chunk_lt; unfold needOf; omega
  have hsum : (Sym.bin .add .W64 (.var 73) (.var 70)).eval env = BitVec.ofNat 64 (needOf x) := by
    show g 73 + g 70 = _
    rw [h70]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show needOf x - (g 73).toNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt hnl]
    omega
  refine At2.walk hp hA w132 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  have hn1 : 1 ≤ needOf x := by omega
  refine to138 hx hA hTS ((Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans
    (hA.m.labels _ 2 rfl)) ((Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans
    (hA.m.labels _ 3 rfl)) hm hpc w132_0 w132_cov hIn hr hlt ?_ ?_
  · show BitVec.ofNat 64 18446744073709551552 + (g 72 + (Sym.bin .shl .W64
      (.bin .add .W64 (.var 73) (.var 70)) (.lit 6)).eval env) = _
    rw [shl6_eval hsum, ← h72, show 64 * needOf x = 64 * (needOf x - 1) + 64 by omega, BitVec.ofNat_add,
      m64_add]
  · show g 70 + g 73 - BitVec.ofNat 64 1 = _
    rw [BitVec.add_comm, show g 73 + g 70 = BitVec.ofNat 64 (needOf x) from hsum]
    have e1 : (BitVec.ofNat 64 (needOf x)).toNat = needOf x := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
    have hle1 : BitVec.ofNat 64 1 ≤ BitVec.ofNat 64 (needOf x) := by
      rw [BitVec.le_def, e1]; exact hn1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le hle1, e1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show needOf x - 1 < 2 ^ 64 by omega)]

/-- **`memset` on the new lines but the last**, from `.L…_16` with two lines or more to add. -/
theorem c117_c132 (hx : Ok x) (hset : MemsetSpec x.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c117 (P117 x) g st (rtRel x.Rel)) {st1 : MachineState}
    (hm : Match (c117.envAt k g st.data) w117.S1 st1.data)
    (hc : (SBool.cmp .ult .W64 (.var 70) (.lit 2)).eval (c117.envAt k g st.data) = false)
    (hpc : Stop.Ok (c117.envAt k g st.data) k st1 (.call "memset" 132)) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', At2 k x.m0 176 x.Out (Hh x) c132 (P132 x) g' st2
        (rtRel x.Rel)) st1 := by
  obtain ⟨⟨⟨hHG, hVG, hlo, hhi, hdone, hmo, hdf⟩, hlt, h70, l, hIn, hr, -⟩, h69⟩ := hA.p
  obtain ⟨σ, hrt, hF, hot, hR⟩ := id hIn
  let env := c117.envAt k g st.data
  let len := (g 73).toNat
  have h0 := hx.tlsT
  have hb8 : env.regions[8]? = some (x.cell, 40) := by
    show some (g 29, 40) = _; rw [hHG.2.2.2.2.1]
  obtain ⟨-, hptr, -⟩ := cell_loads hb8 hF
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have hmapL : Mapped st.data.dmem l.1 (64 * l.2) := hF.2.2.2.2.2.2.2.1
  have hneed : len < needOf x := by unfold needOf; omega
  have hnl : needOf x < 2 ^ 64 := by have := hx.chunk_lt; unfold needOf; omega
  have h8c := TS.chunk8 hx (g := g) (d := st.data) ⟨hHG, hVG, hlo, hhi, hdone, hmo, hdf⟩
  have h2 : 2 ≤ needOf x - len := by
    have h := hc
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at h
    change (BitVec.ofNat 64 2).toNat ≤ (g 70).toNat at h
    rw [h70, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show needOf x - len < 2 ^ 64 by omega)] at h
    exact h
  have hok := w117_1
  have hwi : writesWithin w117.S1 [(0, 0, 8)] = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf hwi
  have hk1 : KeptRel (rtRel x.Rel) x.m0.dmem st1.data.dmem := hA.kept.trans hk
  have hWs : ∀ a, InLim env [(0, 0, 8)] a → scratchRet x.m0 x.n a := fun a h ↦
    (hx.frameLim (c := c117) rfl (g17_eq hA) (by decide) h).1
  have hIn1 : RtIn x st1.data l len (2 ^ 64 - 1) := hIn.frame hx hk hW fun a h ↦ .inl (hWs a h)
  obtain ⟨σ1, hrt1, hF1, -, hR1⟩ := id hIn1
  have hrsp1 : rspOf st1.data = x.fb := (hm.regs .rsp _ w117_1_regs.1).trans (by
    show env.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (b := g 17) (n := 184) rfl, g17_eq hA,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have h73 : (Sym.var 73).eval env = BitVec.ofNat 64 len := by
    show g 73 = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrdi : reg st1.data .rdi = l.1 + BitVec.ofNat 64 (64 * len) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ w117_1_regs.2.1]
    show (Sym.load 8 16 8).eval env + (Sym.bin .shl .W64 (.var 73) (.lit 6)).eval env = _
    rw [hptr, shl6_eval h73]
  have hneedS : needS.eval env = BitVec.ofNat 64 (needOf x) := by
    apply BitVec.eq_of_toNat_eq
    rw [needS_eval hVG.2.2.2.2.2.2.2.1 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
    rfl
  have hrdx : (reg st1.data .rdx).toNat = 64 * (needOf x - len - 1) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ w117_1_regs.2.2.2]
    have hv : (Sym.bin .add .W64 (.un .not .W64 (.var 69)) needS).eval env =
        BitVec.ofNat 64 (needOf x - len - 1) := by
      show ~~~(g 69) + needS.eval env = _
      rw [h69, hneedS, show g 73 = BitVec.ofNat 64 len from h73]
      exact not_add_ofNat hneed hnl
    rw [shl6_eval hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrsi : (reg st1.data .rsi).toNat = 0 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ w117_1_regs.2.2.1]; rfl
  have hpre := RtPre.mono (hx.rtPreCall hrt1 hR1.2.2.2.1 hk1 hrsp1) (S' := x.S) (by omega)
  -- The bytes `memset` writes: lines of the scratch.
  have hd : ∀ i < 64 * (needOf x - len - 1), InRange (lineBlock l).1 (lineBlock l).2
      (l.1 + BitVec.ofNat 64 (64 * len) + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact inRange_self (by unfold lineBlock lineBytes; dsimp only; omega)
  have hdR : ∀ a, InRange (l.1 + BitVec.ofNat 64 (64 * len)) (64 * (needOf x - len - 1)) a →
      InRange (lineBlock l).1 (lineBlock l).2 a := fun a h ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange h
    exact hd i hi
  have hPc : MemsetPre st1.data ∧ StackOk st1.data x.S ∧ st1.data.df = false := by
    refine ⟨⟨ProverX64V3Clmul.Runtime.StackOk.mono hpre.1 (Nat.zero_le _), ?_, ?_, ?_⟩, hpre.1,
      hm.df.trans hdf⟩
    · show Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      intro i hi
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact hF1.2.2.2.2.2.2.2.1 _ (by unfold lineBytes; omega)
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hrdi, hrdx, hrsp1]
      refine apart_of_ne (by omega) (by decide) fun i hi j hj he ↦ ?_
      have hs := (hx.frameByte (i := j) (by omega)).2.1
      exact hx.stackNotRtMem hs (he ▸ hR1.2.1 0 h0 _ (by rw [lines0_zero]; exact hd i hi))
  have e18 : g 18 = gotAddr "memcpy" :=
    (Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans (hA.m.labels _ 2 rfl)
  have e19 : g 19 = gotAddr "memset" :=
    (Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans (hA.m.labels _ 3 rfl)
  refine (At2.call (H' := Hh x) (P' := P132 x) hA hm hpc hset hPc rfl (σ := [(72, .load 8 16 8)])
    (res := []) (resM := []) (p := 14) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a ↦ scratch st1.data x.S a ∨ InRange (lineBlock l).1 (lineBlock l).2 a) hok
    fun st2 ⟨⟨⟨dm, ⟨_, _, hso, hsaved⟩, hsc⟩, hkept⟩, hdf2⟩ ↦ ?_).mono fun st2 h ↦ ⟨_, h⟩
  rw [hrdi, hrdx] at hso
  have hsame : SameOutside st1.data.dmem st2.data.dmem
      (fun a ↦ InRange (lineBlock l).1 (lineBlock l).2 a ∨ scratch st1.data x.S a) :=
    fun a ha ↦ (hsc a fun h ↦ ha (.inr h)).trans (hso a fun h ↦ ha (.inl (hdR a h)))
  let g' := gC [(72, .load 8 16 8)] [] [] env st2.data
  have hW2 : ∀ a, InLim env [(0, 0, 8)] a ∨ (InRange (lineBlock l).1 (lineBlock l).2 a ∨
      scratch st1.data x.S a) → scratchRet x.m0 x.n a ∨ InRange (lineBlock l).1 (lineBlock l).2 a :=
    fun a h ↦ by
      rcases h with h | h | h
      · exact .inl (hWs a h)
      · exact .inr h
      · exact .inl (hx.calleeS hrsp1 h).2
  have hfoot : ∀ a, InLim env [(0, 0, 8)] a ∨ (InRange (lineBlock l).1 (lineBlock l).2 a ∨
      scratch st1.data x.S a) → Foot x a := fun a h ↦ by
    rcases hW2 a h with h | h
    · exact .inl h
    · exact (hR1.linesOut h0 h).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
  have hs2 := hW.trans hsame
  have hmo2 := hmo.trans hx hs2 hfoot
  refine ⟨⟨hsame.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_, Kept.toRel hkept,
      fun r hr ↦ hsaved.1 r hr⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide),
    fun q hq ↦ aliasesV_eval (c := c132) (g' := g') hx rfl hHG hVG hmo2 q
      (by rw [show c132.aliases = aliasesV from rfl] at hq; exact hq),
    fun q hq ↦ by simp [c132, base] at hq, fun a h ↦ ?_,
    ⟨⟨hHG, hVG, hlo, hhi, hdone.trans hx (Nat.le_of_lt hhi) hs2 hfoot, hmo2, hdf2⟩, hlt, h70, l,
      hIn.frame hx (hk.trans hkept) hs2 hW2, hr, hptr.symm⟩⟩
  · rcases h with h | h
    · exact .inr (.inl (.inr h))
    · exact .inr (.inl (.inl h))
  · rcases h with h | h
    · exact .inl (.inl (hx.calleeS hrsp1 h).1)
    · exact hR1.linesOut h0 h
  · have hr14 : r < 14 := by
      refine Nat.lt_of_not_le fun hc ↦ ?_
      have h' : (c117.regions g)[r]? = some (b, n) := hr
      rw [Cut.regions_get, List.getElem?_eq_none (by show 14 ≤ r; exact hc)] at h'
      cases h'
    rcases h with h | h
    · exact hA.outer r b n hr (by simp [c117, base]) i hi (.inl (hx.calleeS hrsp1 h).1)
    · exact (linesNotV hx (c := c117) rfl hHG hVG (g17_eq hA) (hA.fixed.regs .rdi) e18 e19 hR1 hr14 hr).2
        i hi h
  · rcases covered_cov (gC_gok _ [] [] env st2.data) w117_1_cov (H' := Hh x g') (fun a h ↦ h) a h with h | h
    · exact .inl h
    · exact .inr (.inl h)

/-- **`.L…_16` to the last new line** (`c138`), by `memset` with two lines or more to add. -/
theorem c117_step (hp : Placed code k) (hx : Ok x) (hset : MemsetSpec x.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hh x) c117 (P117 x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out (Hh x) c138 (P138 x) g' st'
        (rtRel x.Rel)) st := by
  refine At2.walk hp hA w117 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _
    (c117_c138 hx hA hm hpc hc.1), fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  exact Eventually.bind (c117_c132 hx hset hA hm hc.1 hpc) fun st2 ⟨_, h⟩ ↦ c132_c138 hp hx h

/-- The ranges of `c138`'s edge to the lane loop: the frame, the cell's length, the line. -/
@[expose] def lim138 : List (Nat × Nat × Nat) := [(0, 16, 128), (8, 24, 32), (14, 0, 64)]

/-- **The last new line to the lane loop** (`c138` to `c192`): the line zeroed, the length the
lines the tile needs. -/
theorem c138_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c138 (P138 x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g' st' (rtRel x.Rel)) st := by
  obtain ⟨⟨hHG, hVG, hlo, hhi, hdone, hmo, hdf⟩, l, len, hIn, hr, hlt, h46, h45⟩ := hA.p
  obtain ⟨σ, hrt, hF, hot, hR⟩ := id hIn
  let env := c138.envAt k g st.data
  have h0 := hx.tlsT
  have hb8 : env.regions[8]? = some (x.cell, 40) := by
    show some (g 29, 40) = _; rw [hHG.2.2.2.2.1]
  obtain ⟨-, hptr, -⟩ := cell_loads hb8 hF
  obtain ⟨htr, hrw⟩ := val_loads (c := c138) hx rfl hVG hmo
  have hcnw : NoWrap x.cell scratchCellBytes := hF.2.2.2.2.2.2.2.2.2
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF.2.2.2.2.2.2.1
  have h8c := TS.chunk8 hx (g := g) (d := st.data) ⟨hHG, hVG, hlo, hhi, hdone, hmo, hdf⟩
  have hcpos := hx.chunk_pos
  have hn1 : 1 ≤ needOf x := by unfold needOf; omega
  have hnl : 8 * needOf x < 2 ^ 64 := by unfold needOf; omega
  have hgeom := hx.geom
  have hrwl : x.c.rowWords < 2 ^ 64 := hx.capture.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htrl : x.c.tileRows < 2 ^ 64 := hx.capture.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv1 : (Sym.bin .add .W64 (.var 46) (.lit 1)).eval env = BitVec.ofNat 64 (needOf x) := by
    show g 46 + BitVec.ofNat 64 1 = _
    rw [h46, ← BitVec.ofNat_add, Nat.sub_add_cancel hn1]
  have e18 : g 18 = gotAddr "memcpy" :=
    (Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans (hA.m.labels _ 2 rfl)
  have e19 : g 19 = gotAddr "memset" :=
    (Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans (hA.m.labels _ 3 rfl)
  refine At2.walk hp hA w138 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · refine fun _ ⟨_, hc, _⟩ ↦ (gt_false hc.1 ?_).elim
    rw [shl3_eval hv1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
    show (g 43).toNat ≤ _
    rw [hVG.2.2.2.2.2.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.chunk_lt]
    unfold needOf; omega
  · exact fun _ ⟨_, hc, _⟩ ↦ (zero_cond hrw (Nat.lt_of_le_of_lt (Nat.zero_le _) hgeom.1) hrwl hc.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (zero_cond htr hgeom.2.1 htrl hc.1).elim
  intro st' ⟨hm, _, hpc⟩
  refine .done _ ?_
  have hok := w138_3
  have hwi : writesWithin w138.S3 lim138 = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf hwi
  have hb14 : env.regions[14]? = some (l.1 + BitVec.ofNat 64 (64 * (needOf x - 1)), 64) := by
    show some (g 45, 64) = _; rw [h45]
  have hlb : (l.1 + BitVec.ofNat 64 (64 * (needOf x - 1))).toNat = l.1.toNat + 64 * (needOf x - 1) :=
    toNat_add_ofNat _ _ (by omega)
  have h14 : ∀ a, InLim env [(14, 0, 64)] a → InRange (lineBlock l).1 (lineBlock l).2 a := fun a h ↦ by
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb14, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold lineBlock lineBytes; dsimp only; omega)]
    unfold lineBlock lineBytes
    dsimp only
    omega
  have hsplit : ∀ a, InLim env lim138 a →
      InLim env [(0, 16, 128)] a ∨ InLim env [(8, 24, 32)] a ∨ InLim env [(14, 0, 64)] a := fun a h ↦ by
    obtain ⟨q, hq, rest⟩ := h
    simp only [lim138, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl ⟨_, List.mem_singleton_self _, rest⟩
    · exact .inr (.inl ⟨_, List.mem_singleton_self _, rest⟩)
    · exact .inr (.inr ⟨_, List.mem_singleton_self _, rest⟩)
  have hWf : ∀ a, InLim env lim138 a → scratchRet x.m0 x.n a ∨
      InRange (lineBlock l).1 (lineBlock l).2 a ∨ InRange x.cell scratchCellBytes a := fun a h ↦ by
    rcases hsplit a h with h | h | h
    · exact .inl (hx.frameLim (c := c138) rfl (g17_eq hA) (by decide) h).1
    · exact .inr (.inr (cell_lim hb8 (by decide) h))
    · exact .inr (.inl (h14 a h))
  have hfoot : ∀ a, InLim env lim138 a → Foot x a := fun a h ↦ by
    rcases hWf a h with h | h | h
    · exact .inl h
    · exact (hR.linesOut h0 h).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨0, h0, .inl h⟩))
  have hlen' : WordAt st'.data.dmem (x.cell + 24#64) 8 (needOf x) := by
    have h := wordAt_of_write (hm.bytesAt_write hb8 (o := 24) (n := 8)
      (v := .bin .add .W64 (.var 46) (.lit 1)) (by decide) fun i hi ↦
        beq_iff_eq.mp (List.all_eq_true.mp w138_3_len i (List.mem_range.mpr hi)))
    rw [hv1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have hF' : ScratchF st'.data.dmem x.cell l (2 ^ 64 - 1) (needOf x) :=
    hF.setLen hk hW (fun i hi hi' hRw ↦ by
      have hc : InRange x.cell scratchCellBytes (x.cell + BitVec.ofNat 64 i) := inRange_self hi
      rcases hsplit _ hRw with h | h | h
      · exact (hx.linesOff _ (.inl hc)).1 (hx.frameLim (c := c138) rfl (g17_eq hA) (by decide) h).1
      · have := cell_lim_off hb8 hcnw hi h
        omega
      · have := (hR.1 0 h0).2.2 _ hc
        rw [lines0_zero] at this
        exact this.2 (h14 _ h)) hlen' hr
  have hIn' := RtIn.frame' hx hIn hk hW hWf hF'
  have e30 : gOf σ192 env 30 = g 30 := rfl
  refine to192 hx hA rfl hVG hmo e18 e19 hm hpc hok (fun a h ↦ ?_)
    ⟨hHG, hVG, hlo, hhi, hdone.trans hx (Nat.le_of_lt hhi) hW hfoot, hmo.trans hx hW hfoot,
      hm.df.trans hdf⟩ hIn' (by unfold needOf; omega) hptr
  rcases h with h | h
  · rw [show c138.dirty ++ [(0, 16, 128), (8, 24, 32), (14, 0, 64)] =
        (c138.dirty ++ [(0, 16, 128), (8, 24, 32)]) ++ [(14, 0, 64)] from rfl,
      inLim_append] at h
    rcases h with h | h
    · exact (covered_cov (ex := []) (fun _ _ ↦ rfl) w138_3_cov (H := fun _ ↦ False)
        (H' := Hh x (gOf σ192 env)) (fun _ h ↦ h.elim) a (.inl h)).imp_right .inl
    · exact (hR.linesOut h0 (h14 a h)).elim (fun h ↦ .inr (.inr h)) fun h ↦ .inr (.inl (.inr h))
  · exact .inr (.inl h)

/-- **From a tile's start to the lane loop**: `.L…_13` takes the borrow and grows the lines to the
tile, through `do_reserve_and_handle` (which may stop) and `memset`. -/
theorem c98_lane (hp : Placed code k) (hx : Ok x)
    (hres : ReserveSpecFor pcsReserveSym lineBytes lineBytes true x.rt x.S) (hset : MemsetSpec x.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hh x) c98 (PT x) g st (rtRel x.Rel)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ (∃ g', At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g' st' (rtRel x.Rel)) ∨ AtStop st') st := by
  have from117 : ∀ {g' st'}, At2 k x.m0 176 x.Out (Hh x) c117 (P117 x) g' st' (rtRel x.Rel) →
      Eventually (step1 Host.exe)
        (fun st' ↦ (∃ g', At2 k x.m0 176 x.Out (Hh x) c192 (PL x) g' st' (rtRel x.Rel)) ∨ AtStop st') st' :=
    fun h ↦ Eventually.bind (c117_step hp hx hset h) fun _ ⟨_, h⟩ ↦
      (c138_step hp hx h).mono fun _ h ↦ .inl h
  refine c98_step hp hx hA (fun _ _ h ↦ .done _ (.inl ⟨_, h⟩)) (fun l len {_} hIn hs _ hm hpc ↦ ?_)
    (fun l len {_} hIn hs hr hm hpc ↦ from117 (c98_c117 hx hA hIn hs hr hm hpc).choose_spec)
  exact Eventually.bind (c98_c379 hx hres hA hIn hs hm hpc) fun _ h ↦ h.elim
    (fun ⟨_, h⟩ ↦ Eventually.bind (c379_c117 hp hx h) fun _ ⟨_, h⟩ ↦ from117 h) fun h ↦ .done _ (.inr h)

end

end

end ProverX64V3Clmul.Ntt.Transpose
