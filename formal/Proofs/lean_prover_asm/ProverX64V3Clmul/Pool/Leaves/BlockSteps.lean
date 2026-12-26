module

public import ProverX64V3Clmul.Pool.Leaves.BlockTail

/-!
# `build_leaves`' trampoline: a block's copies, cut by cut

- `x1_step`, `x2_step`, `x3_step`: each copy's tail (`Ok.copyTail`), the levels with its part
  written (`Ok.lvAt_full`); after the last, the block done (`Pdone`);
- `m2_step`, `m4_step`: the fours' and the sixteens' heads (`Ok.copyHead`);
- `m3_step`, `m5_step`: their loops (`Ok.midSkip`, `Ok.midLoop`).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Sym.Lin ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Model.Bus.Leaves (Levels Stages LeafBlock writeAt)
open ProverAsm.Witness.X64.Tramp (Copied toNat_add_ofNat_of eq_add_of_inRange)
open LeanVM.Parameters (E)

public section

/-! ## The copies' numbers -/

theorem and_mask8 (y : BitVec 64) :
    (BinOp.apply .and .W64 y (BitVec.ofNat 64 mask8)).toNat = y.toNat - y.toNat % 8 := by
  rw [and_apply, BitVec.toNat_and, show (BitVec.ofNat 64 mask8).toNat = 2 ^ 3 * (2 ^ 61 - 1) from rfl,
    nat_and_low (a := 3) (k := 61) y.isLt]
  omega

theorem and8_ofNat {r : Nat} (hr : r < 2 ^ 64) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 mask8) = BitVec.ofNat 64 (r - r % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [and_mask8, toNat_ofNat_lt hr, toNat_ofNat_lt (by omega)]

section
variable [Kraken.Labels]

/-- `24 (pos / 4)` as the fours' loop computes it. -/
theorem q2_eval {env : Env} {pos : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 pos) (hp : pos < 2 ^ 60) :
    q2S.eval env = BitVec.ofNat 64 (24 * (pos / 4)) := by
  show BinOp.apply .add .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64 (env.vars 55) (env.vars 55))
      (BitVec.ofNat 64 mask8)) (BinOp.apply .mul .W64 (BinOp.apply .and .W64 (BinOp.apply .add .W64
      (env.vars 55) (env.vars 55)) (BitVec.ofNat 64 mask8)) (BitVec.ofNat 64 2)) = _
  rw [h55, add_ofNat, and8_ofNat (by omega), m3_eval]
  congr 1; omega

/-- `24 (pos / 16)` as the sixteens' loop computes it. -/
theorem q3_eval {env : Env} {pos : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 pos) (hp : pos < 2 ^ 60) :
    q3S.eval env = BitVec.ofNat 64 (24 * (pos / 16)) := by
  show BinOp.apply .add .W64 (BinOp.apply .and .W64 (BinOp.apply .shr .W64 (env.vars 55) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 mask8)) (BinOp.apply .mul .W64 (BinOp.apply .and .W64 (BinOp.apply .shr .W64
      (env.vars 55) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 mask8)) (BitVec.ofNat 64 2)) = _
  rw [h55, shr_ofNat (by omega) (by decide), and8_ofNat (by omega), m3_eval]
  congr 1; omega

/-- A loop's head as it recomputes it, from the buffer `B` and `Q = 24 pos'`. -/
theorem hlL_eval {env : Env} {gb : Nat} {QS nS : Sym} {B Q : BitVec 64} {n : Nat}
    (hB : env.vars gb = B) (hQ : QS.eval env = Q) (h8 : (B + Q).toNat % 8 = 0)
    (hn : nS.eval env = BitVec.ofNat 64 n) (hn' : n < 2 ^ 64) :
    (minS nS (alL (.bin .add .W64 (.var gb) QS) (.var gb) QS)).eval env =
      BitVec.ofNat 64 (min n (toAlign (B + Q).toNat)) :=
  head_eval hn (alL_eval (SS := .bin .add .W64 (.var gb) QS) (BS := .var gb) hB hQ
    (by show BinOp.apply .add .W64 (env.vars gb) (QS.eval env) = _; rw [hB, hQ, Lin.add_apply]) h8) hn'
    (by have := toAlign_lt (B + Q).toNat; omega)

end

theorem or_eval {B h : Nat} (hB : B % 64 = 0) (hBl : B < 2 ^ 64) (hh : h < 64) (D : BitVec 64) :
    BinOp.apply .add .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 B) (BitVec.ofNat 64 h)) D =
      D + BitVec.ofNat 64 (h + B) := by
  rw [or_add hB hBl hh, Lin.add_apply, BitVec.add_comm]

theorem ptr_shift (a : BitVec 64) (i c : Nat) :
    BitVec.ofNat 64 i + ((a + BitVec.ofInt 64 8) + BitVec.ofNat 64 c) = (a + BitVec.ofNat 64 (i + 8)) + BitVec.ofNat 64 c := by
  rw [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 i = u
  generalize BitVec.ofNat 64 8 = v
  generalize BitVec.ofNat 64 c = w
  ac_rfl

theorem src32 (a : BitVec 64) (o h : Nat) :
    BitVec.ofNat 64 h + (a + BitVec.ofNat 64 (o + 32)) = a + BitVec.ofNat 64 o + BitVec.ofNat 64 h + 32#64 := by
  rw [BitVec.ofNat_add]
  generalize BitVec.ofNat 64 h = u
  generalize BitVec.ofNat 64 o = v
  generalize (32#64 : BitVec 64) = w
  ac_rfl

/-- The tail's registers: its destination, its source and its length. -/
theorem tail_regs {l ci j gh gr gB : Nat} {g : Nat → BitVec 64} {y : LeavesJob}
    (h8 : (cDst y (tk g) ci j l).toNat % 8 = 0)
    (gH : g gh = BitVec.ofNat 64 (cH y (tk g) ci j l))
    (gR : g gr = BitVec.ofNat 64 (cN y (tk g) l - cH y (tk g) ci j l))
    (gBB : g gB = BitVec.ofNat 64 (cB y (tk g) ci j l)) :
    BinOp.apply .or .W64 (g gB) (g gh) = BitVec.ofNat 64 (cH y (tk g) ci j l + cB y (tk g) ci j l) ∧
      (BinOp.apply .and .W32 (g gr) (BitVec.ofNat 64 56)).toNat =
        cN y (tk g) l - (cH y (tk g) ci j l + cB y (tk g) ci j l) := by
  have hlen := lenOf_le y (tk g)
  have hcN := cN_eq (y := y) (t := tk g) (l := l)
  have hdl : lenOf y (tk g) / 4 ^ l ≤ lenOf y (tk g) := Nat.div_le_self _ _
  have hcH : cH y (tk g) ci j l < 64 := by
    have := toAlign_lt (cDst y (tk g) ci j l).toNat
    have : cH y (tk g) ci j l ≤ toAlign (cDst y (tk g) ci j l).toNat := Nat.min_le_right _ _
    omega
  have hcHN : cH y (tk g) ci j l ≤ cN y (tk g) l := Nat.min_le_left _ _
  have hm8 : (cN y (tk g) l - cH y (tk g) ci j l) % 8 = 0 := by
    have := cHB_mod8 (t := tk g) (ci := ci) (j := j) (l := l) h8
    unfold cB at this
    omega
  have hB : cB y (tk g) ci j l = (cN y (tk g) l - cH y (tk g) ci j l) - (cN y (tk g) l - cH y (tk g) ci j l) % 64 := rfl
  refine ⟨?_, ?_⟩
  · rw [gBB, gH, or_add (by rw [hB]; omega) (by omega) hcH]
  · rw [gR, and56_ofNat (by omega) hm8, toNat_ofNat_lt (by omega)]
    omega

theorem cDst_eq {y : LeavesJob} {t ci j l : Nat} :
    cDst y t ci j l = y.bases l (blkOf y t j).side + BitVec.ofNat 64 (24 * (posB y t ci j / 4 ^ l)) := rfl

section
variable [Host] {k : Nat} {x : Ctx}

/-- The block's position is below `2 ^ 60`: its leaves fit in a buffer of the output. -/
theorem Ok.pos_lt (hx : Ok x) {g : Nat → BitVec 64} {ci j : Nat} (hC : BlockCtx x g ci j)
    (hs : (blkOf x.y (tk g) j).side < 3) : posB x.y (tk g) ci j < 2 ^ 60 := by
  have hfit := hx.copyFit hC (l := 0)
  obtain ⟨hnw, -⟩ := hx.base_fit (l := 0) (by decide) hs
  unfold NoWrap at hnw
  simp only [cPos, pow_zero, Nat.div_one] at hfit
  omega



/-! ## The leaves' tail -/

theorem x1_bounds {g : Nat → BitVec 64} {ci j : Nat} (hC : BlockCtx x g ci j)
    (hs : (blkOf x.y (tk g) j).side < 3) : ∀ d : MachineData, x.y.ReadsAt d.dmem →
    ∀ q ∈ m2.bounds, (q.1.eval (m2.envAt k g d)).toNat < q.2 := by
  intro d hr
  exact ccut_bounds rfl rfl hC hr hs

/-- **The leaves' tail**: `memcpy` of it, then `m2` with the leaves written (`Pmc 1`), or a stop
entry. -/
theorem x1_step (hp : Placed code k) (hx : Ok x) (hms : MemcpySpec x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH x1 (Pmx x 0 53 56 54 57 58) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH m2 (Pmc x 1) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st') st := by
  obtain ⟨ci, j, h0, ⟨g53, g56, g54, g57, g55⟩, g58⟩ := hA.p
  obtain ⟨hC, -, -, -, -, -, -, ⟨f40, -, -, -⟩, hs⟩ := id h0
  have hregs := copy1_regs
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hregs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hrsp, hrdi, hrsi, hrdx⟩ := hregs
  obtain ⟨h8, -, -⟩ := hx.dstOut hC hs (l := 0) (by decide)
  obtain ⟨tor, tdx⟩ := tail_regs h8 g56 g54 g58
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX1 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have h0' := hx.pcbLow hA rfl hm low_wX1_S0 (by decide) h0 cHB_le
  have hin1 := (hx.leaf hA (.inl rfl) rfl hm (writes_call e_x1_m2)).2.2.1
  refine (hx.copyTail (B := m2) hms hA rfl rfl rfl rfl (by decide) h0' hin1 hm hpc rfl hrsp e_x1_m2 rfl rfl rfl
      (x1_bounds hC hs) ?_ ?_ ?_ fun d2 hfull _ ↦ ?_).mono fun st2 h ↦ h.imp_left fun h ↦ ⟨g, h, fun _ _ ↦ rfl⟩
  · show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show BinOp.apply .add .W64 (BinOp.apply .or .W64 (g 58) (g 56)) (g 53) = _
    rw [tor, g53, Lin.add_apply, BitVec.add_comm]
  · show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    show BinOp.apply .add .W64 (BinOp.apply .or .W64 (g 58) (g 56)) (g 40) = _
    rw [tor, f40, Lin.add_apply, BitVec.add_comm]; rfl
  · show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ hrdx]; exact tdx
  · obtain ⟨-, hrt2, hdf2, -, h1', h4', h16', hpg2, -⟩ := id hfull
    have hlv := hx.lvAt_full (l := 0) (by decide) hfull sizes_stB (lv' := lv1B x.y (tk g) ci j)
      (fun l' hl' s' _ h ↦ lv1B_get hl' h) lv1B_set
    exact ⟨ci, j, ⟨hC, hrt2, hdf2, LvCopy.start hlv _ _, h1', h4', h16', hpg2, hs⟩, g55⟩

/-! ## The fours' head -/

/-- The fours' destination, head and lengths, as the code forms them. -/
theorem c2_eval {c : Cut2} (hrs : c.rs = rsB) {g : Nat → BitVec 64} {d : MachineData} {ci j : Nat}
    (hC : BlockCtx x g ci j) (hr : x.y.ReadsAt d.dmem) (hs : (blkOf x.y (tk g) j).side < 3)
    (g55 : g 55 = BitVec.ofNat 64 (posB x.y (tk g) ci j)) (hp : posB x.y (tk g) ci j < 2 ^ 60)
    (h8 : (cDst x.y (tk g) ci j 1).toNat % 8 = 0) :
    (baseS sideS 24).eval (c.envAt k g d) = x.y.bases 1 (blkOf x.y (tk g) j).side ∧
      dst2S.eval (c.envAt k g d) = cDst x.y (tk g) ci j 1 ∧
      n2S.eval (c.envAt k g d) = BitVec.ofNat 64 (cN x.y (tk g) 1) ∧
      h2S.eval (c.envAt k g d) = BitVec.ofNat 64 (cH x.y (tk g) ci j 1) := by
  obtain ⟨-, -, ⟨-, -, -, -, -, f27, -, -, -, -⟩, -, ⟨-, -, f33, -⟩, -⟩ := id hC
  have hlen := lenOf_le x.y (tk g)
  have hb := baseS_eval (x := x) (env := c.envAt k g d) (S := sideS) (l := 1) (o := 24) (side_eval hrs hC hr)
    hs (by decide) rfl ((base_of (by rw [hrs]; rfl : c.rs[9]? = some (27, 72))).trans f27) hr
  have hq : (m24' (.bin .shr .W64 (.var 55) (.lit 2))).eval (c.envAt k g d) =
      BitVec.ofNat 64 (24 * (posB x.y (tk g) ci j / 4)) := m24'_eval (by
    show BinOp.apply .shr .W64 (g 55) (BitVec.ofNat 64 2) = _
    rw [g55, shr_ofNat (by omega) (by decide)])
  have hd : dst2S.eval (c.envAt k g d) = cDst x.y (tk g) ci j 1 := by
    show BinOp.apply .add .W64 ((baseS sideS 24).eval _) ((m24' (.bin .shr .W64 (.var 55) (.lit 2))).eval _) = _
    rw [hb, hq, Lin.add_apply, cDst_eq, pow_one]
  have hn : n2S.eval (c.envAt k g d) = BitVec.ofNat 64 (cN x.y (tk g) 1) := by
    rw [cN_eq, pow_one]; exact m24len4_eval f33 hlen
  refine ⟨hb, hd, hn, head_eval hn (al2_eval hd h8) (by rw [cN_eq]; omega)
    (by have := toAlign_lt (cDst x.y (tk g) ci j 1).toNat; omega)⟩

/-- **The fours' head**: `memcpy` of it into the side's fours, then `m3`, or a panic. -/
theorem m2_step (hp : Placed code k) (hx : Ok x) (hms : MemcpySpec x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH m2 (Pmc x 1) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH m3 (Pmh x 1 62 63 64 65) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st')
        st := by
  obtain ⟨ci, j, h0, g55⟩ := hA.p
  obtain ⟨hC, -, -, -, -, -, -, -, hs⟩ := id h0
  have hsr := stops_rsp
  simp only [Bool.and_eq_true, beq_iff_eq] at hsr
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have h17 := g17_of hA
  have hregs := copy2_regs
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hregs
  obtain ⟨hrsp, hrdi, hrsi, hrdx, hrbx, hr12, hr13, hr15, -⟩ := hregs
  obtain ⟨h8, -, -⟩ := hx.dstOut hC hs (l := 1) (by decide)
  have hpl := hx.pos_lt hC hs
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM2 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (hx.stopLeaf hp hA rfl hm hsr.1.2 (by decide) hpc).mono fun _ h ↦ .inr h,
     fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := m2.envAt k g st.data
  obtain ⟨hb, hd, hn, hh⟩ := c2_eval (c := m2) (k := k) (d := st.data) rfl hC hr hs g55 hpl h8
  have hcH : cH x.y (tk g) ci j 1 ≤ cN x.y (tk g) 1 := Nat.min_le_left _ _
  have hlen := lenOf_le x.y (tk g)
  have h0' := hx.pcbLow hA rfl hm low_wM2_S1 (by decide) h0 (Nat.zero_le _)
  have hin1 := (hx.leaf hA (.inl rfl) rfl hm (writes_call e_m2_m3)).2.2.1
  let σ := σOf wM2.S1 [(.rbx, 62), (.r12, 63), (.r13, 64), (.r15, 65)]
  have hkeep : KeepCtx g (gOf σ env) := keep_gOf (env := env) (by simp [σ, σOf_fst])
  have hpg : ∀ q ∈ [40, 41, 44, 46], gOf σ env q = g q := fun q hq ↦
    gOf_var (lookup_none_of (by
      rw [σOf_fst]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide))
  refine hx.copyHead (B := m3) hms hA rfl rfl rfl rfl (l := 1) (by decide) h0' hin1 hm hpc rfl hrsp e_m2_m3 rfl rfl rfl
    rfl ((hm.regs .rdi _ hrdi).trans hd) ?_
    (by show (st1.data.regs.get64 .rdx).toNat = _; rw [hm.regs .rdx _ hrdx, hh, toNat_ofNat_lt (by rw [cN_eq] at hcH; omega)])
    ⟨?_, ?_, ?_, ?_, ?_⟩ hkeep hpg
  · rw [show reg st1.data .rsi = _ from ptr_leaf (o := 3264) rfl hm hrsi, h17]; rfl
  · rw [gOf_some (e := dst2S) (by show List.lookup 62 (σOf _ _) = _; simp [σOf, hrbx])]; exact hd
  · rw [gOf_some (e := h2S) (by show List.lookup 63 (σOf _ _) = _; simp [σOf, hr12, List.lookup])]; exact hh
  · rw [gOf_some (e := .bin .sub .W64 n2S h2S) (by show List.lookup 64 (σOf _ _) = _; simp [σOf, hr13, List.lookup])]
    show BinOp.apply .sub .W64 (n2S.eval env) (h2S.eval env) = _
    rw [hn, hh, sub_ofNat hcH (by rw [cN_eq]; omega)]
  · rw [gOf_some (e := baseS sideS 24) (by show List.lookup 65 (σOf _ _) = _; simp [σOf, hr15, List.lookup])]; exact hb
  · exact (gOf_var (lookup_none_of (by rw [σOf_fst]; decide))).trans g55


/-! ## The fours' loop -/

omit [Host] in
theorem x2_labels : ∀ p ∈ x2.labels, nt2.labels.lookup p.1 = some p.2 := by decide
omit [Host] in
theorem x2_pure : ∀ w ∈ x2.words, w ∈ nt2.words ∧ pureS w.v = true := by decide
omit [Host] in
theorem x2_regs : ∀ p ∈ x2.regs, nt2.S.reg p.1 = some p.2 ∧ (p.1 ≠ ntB2.cr ∧ p.1 ≠ ntB2.clob) ∧
    pureS p.2 = true := by decide
omit [Host] in
theorem x2_words : ∀ w ∈ x2.words, w.off + w.n ≤ sizeAt nt2.toCut w.r := by decide

/-- **After the fours' head**: their loop when the rest holds a 64-byte block, then `x2`. -/
theorem m3_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH m3 (Pmh x 1 62 63 64 65) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 fsz x.Out NoH x2 (Pmx x 1 62 63 64 65 66) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') st := by
  obtain ⟨ci, j, h0, hG⟩ := hA.p
  obtain ⟨g62, g63, g64, g65, g55⟩ := id hG
  obtain ⟨hC, -, -, -, -, -, -, -, hs⟩ := id h0
  have h17 := g17_of hA
  have hregs := copy2_regs
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hregs
  obtain ⟨-, -, -, -, -, -, -, -, hrax0, hrax, hrcx, hrsi, hrdx, -⟩ := hregs
  have hcHN : cH x.y (tk g) ci j 1 ≤ cN x.y (tk g) 1 := Nat.min_le_left _ _
  have hlen := lenOf_le x.y (tk g)
  have hcN' := cN_eq (y := x.y) (t := tk g) (l := 1)
  have hrl : cN x.y (tk g) 1 - cH x.y (tk g) ci j 1 < 2 ^ 64 := by rw [hcN'] at hcHN ⊢; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM3 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ ⟨_, hx.midSkip (X := x2) (by decide) hA rfl rfl rfl rfl rfl rfl h0 hG hm low_wM3_S0 hrax0
      e_m3_x2 (by decide) (by decide) hc.1 hpc, keep_gOf (by simp [σOf_fst])⟩
  let env := m3.envAt k g st.data
  have hpos : 0 < cB x.y (tk g) ci j 1 := by
    have h1 : SBool.eval env (SBool.cmp .eq .W64 (.bin .and .W64 (.var 64) (.lit mask64)) (.lit 0)) = false := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 64) (BitVec.ofNat 64 mask64)) (BitVec.ofNat 64 0) = false at h1
    rw [g64, and64_ofNat hrl, eq_ofNat' (by omega) (by decide)] at h1
    simp only [decide_eq_false_iff_not] at h1
    exact Nat.pos_of_ne_zero h1
  obtain ⟨h8, -, -⟩ := hx.dstOut hC hs (l := 1) (by decide)
  have hpl := hx.pos_lt hC hs
  have hQ := q2_eval (env := env) g55 hpl
  have hBQ : x.y.bases 1 (blkOf x.y (tk g) j).side + BitVec.ofNat 64 (24 * (posB x.y (tk g) ci j / 4)) =
      cDst x.y (tk g) ci j 1 := by rw [cDst_eq, pow_one]
  have hn : n2S.eval env = BitVec.ofNat 64 (cN x.y (tk g) 1) := by
    rw [hcN', pow_one]; exact m24len4_eval hC.2.2.2.2.1.2.2.1 hlen
  have hh : hl2S.eval env = BitVec.ofNat 64 (cH x.y (tk g) ci j 1) := by
    have := hlL_eval (env := env) (gb := 65) g65 hQ (by rw [hBQ]; exact h8) hn (by rw [hcN']; omega)
    rw [hBQ] at this
    exact this
  let σ := σOf wM3.S1 [(.rax, 66), (.rcx, 67), (.rsi, 68), (.rdx, 69)]
  have hov : ∀ q, q ≠ 66 → q ≠ 67 → q ≠ 68 → q ≠ 69 → gOf σ env q = g q := fun q h1 h2 h3 h4 ↦
    gOf_var (lookup_none_of (by rw [σOf_fst]; simp [h1, h2, h3, h4]))
  have e66 : gOf σ env 66 = BitVec.ofNat 64 (cB x.y (tk g) ci j 1) := by
    rw [gOf_some (e := .bin .and .W64 (.var 64) (.lit mask64)) (by show List.lookup 66 (σOf _ _) = _; simp [σOf, hrax])]
    show BinOp.apply .and .W64 (g 64) (BitVec.ofNat 64 mask64) = _
    rw [g64, and64_ofNat hrl]; rfl
  have hrc : BinOp.apply .add .W64 (g 65) (BinOp.apply .add .W64 (q2S.eval env) (hl2S.eval env)) =
      cDst x.y (tk g) ci j 1 + BitVec.ofNat 64 (cH x.y (tk g) ci j 1) := by
    rw [hh, hQ, g65, Lin.add_apply, Lin.add_apply, ← BitVec.add_assoc, hBQ]
  have e67 : gOf σ env 67 = cDst x.y (tk g) ci j 1 + BitVec.ofNat 64 (cH x.y (tk g) ci j 1) := by
    rw [gOf_some (e := .bin .add .W64 (.var 65) (.bin .add .W64 q2S hl2S))
      (by show List.lookup 67 (σOf _ _) = _; simp [σOf, hrcx, List.lookup])]
    exact hrc
  have e68 : gOf σ env 68 = cDst x.y (tk g) ci j 1 + BitVec.ofNat 64 (cH x.y (tk g) ci j 1) + 32#64 := by
    rw [gOf_some (e := .bin .add .W64 (.lit 32) (.bin .add .W64 (.var 65) (.bin .add .W64 q2S hl2S)))
      (by show List.lookup 68 (σOf _ _) = _; simp [σOf, hrsi, List.lookup])]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32)
      (BinOp.apply .add .W64 (g 65) (BinOp.apply .add .W64 (q2S.eval env) (hl2S.eval env))) = _
    rw [hrc, Lin.add_apply, BitVec.add_comm]
  have e69 : gOf σ env 69 = off x.fb (cSo 1) + BitVec.ofNat 64 (cH x.y (tk g) ci j 1) + 32#64 := by
    rw [gOf_some (e := .bin .add .W64 hl2S (.ptr 0 3296))
      (by show List.lookup 69 (σOf _ _) = _; simp [σOf, hrdx, List.lookup])]
    show BinOp.apply .add .W64 (hl2S.eval env) (env.base 0 + BitVec.ofInt 64 3296) = _
    rw [hh, base_of (j := 17) (n := fsz + 8) rfl, h17, Lin.add_apply,
      show BitVec.ofInt 64 3296 = BitVec.ofNat 64 (3264 + 32) from rfl, src32]
    rfl
  have hne : ∀ q ∈ [62, 63, 64, 65, 55, 40, 41, 44, 46], gOf σ env q = g q := fun q hq ↦
    hov q (by simp at hq; omega) (by simp at hq; omega) (by simp at hq; omega) (by simp at hq; omega)
  refine (hx.midLoop (N := nt2) (X := x2) hp ntB2_ok ntB2_walk (by decide) hA rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl x2_labels rfl x2_pure x2_regs x2_words rfl rfl h0 hG hm low_wM3_S1 e_m3_nt2
    (by rw [σOf_fst]; decide) hne e66 hpos hpc ?_).mono fun st2 h ↦ ⟨_, h, keep_gOf (by simp [σOf_fst])⟩
  intro p hp' jj hj
  simp only [ntB2, ntBT, List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl | rfl <;> simp only [Sym.var.injEq] at hj <;> subst hj
  · exact ⟨_, rfl, e67⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, e68⟩
  · exact ⟨_, rfl, e69⟩
  · exact ⟨_, rfl, e66⟩


/-! ## The fours' tail -/

/-- **The fours' tail**: `memcpy` of it, then `m4` with the fours written (`Pmc 2`), or a stop
entry. -/
theorem x2_step (hp : Placed code k) (hx : Ok x) (hms : MemcpySpec x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH x2 (Pmx x 1 62 63 64 65 66) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH m4 (Pmc x 2) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st') st := by
  obtain ⟨ci, j, h0, ⟨g62, g63, g64, g65, g55⟩, g66⟩ := hA.p
  obtain ⟨hC, -, -, -, -, -, -, -, hs⟩ := id h0
  have h17 := g17_of hA
  have hregs := copy2_regs
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hregs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hrsp, hrdi, hrsi, hrdx⟩ := hregs
  obtain ⟨h8, -, -⟩ := hx.dstOut hC hs (l := 1) (by decide)
  obtain ⟨tor, tdx⟩ := tail_regs h8 g63 g64 g66
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX2 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have h0' := hx.pcbLow hA rfl hm low_wX2_S0 (by decide) h0 cHB_le
  have hin1 := (hx.leaf hA (.inl rfl) rfl hm (writes_call e_x2_m4)).2.2.1
  refine (hx.copyTail (B := m4) hms hA rfl rfl rfl rfl (by decide) h0' hin1 hm hpc rfl hrsp e_x2_m4 rfl rfl rfl
      (fun d hr ↦ ccut_bounds rfl rfl hC hr hs) ?_ ?_ ?_ fun d2 hfull _ ↦ ?_).mono
    fun st2 h ↦ h.imp_left fun h ↦ ⟨g, h, fun _ _ ↦ rfl⟩
  · show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show BinOp.apply .add .W64 (BinOp.apply .or .W64 (g 66) (g 63)) (g 62) = _
    rw [tor, g62, Lin.add_apply, BitVec.add_comm]
  · show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 3256) (BinOp.apply .add .W64
      ((x2.envAt k g st.data).base 0 + BitVec.ofInt 64 8) (BinOp.apply .or .W64 (g 66) (g 63))) = _
    rw [tor, base_of (j := 17) (n := fsz + 8) rfl, h17, Lin.add_apply, Lin.add_apply, ptr_shift]
    rfl
  · show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ hrdx]; exact tdx
  · obtain ⟨-, hrt2, hdf2, -, h1', h4', h16', hpg2, -⟩ := id hfull
    have hlv := hx.lvAt_full (l := 1) (by decide) hfull sizes_lv1B (lv' := lv2B x.y (tk g) ci j)
      (fun l' hl' s' _ h ↦ lv2B_get hl' h) lv2B_set
    exact ⟨ci, j, ⟨hC, hrt2, hdf2, LvCopy.start hlv _ _, h1', h4', h16', hpg2, hs⟩, g55⟩

/-! ## The sixteens' head -/

/-- The sixteens' destination, head and lengths, as the code forms them. -/
theorem c3_eval {c : Cut2} (hrs : c.rs = rsB) {g : Nat → BitVec 64} {d : MachineData} {ci j : Nat}
    (hC : BlockCtx x g ci j) (hr : x.y.ReadsAt d.dmem) (hs : (blkOf x.y (tk g) j).side < 3)
    (g55 : g 55 = BitVec.ofNat 64 (posB x.y (tk g) ci j)) (hp : posB x.y (tk g) ci j < 2 ^ 60)
    (h8 : (cDst x.y (tk g) ci j 2).toNat % 8 = 0) :
    (baseS sideS 48).eval (c.envAt k g d) = x.y.bases 2 (blkOf x.y (tk g) j).side ∧
      dst3S.eval (c.envAt k g d) = cDst x.y (tk g) ci j 2 ∧
      n3S.eval (c.envAt k g d) = BitVec.ofNat 64 (cN x.y (tk g) 2) ∧
      h3S.eval (c.envAt k g d) = BitVec.ofNat 64 (cH x.y (tk g) ci j 2) := by
  obtain ⟨-, -, ⟨-, -, -, -, -, f27, -, -, -, -⟩, -, ⟨-, -, f33, -⟩, -⟩ := id hC
  have hlen := lenOf_le x.y (tk g)
  have hb := baseS_eval (x := x) (env := c.envAt k g d) (S := sideS) (l := 2) (o := 48) (side_eval hrs hC hr)
    hs (by decide) rfl ((base_of (by rw [hrs]; rfl : c.rs[9]? = some (27, 72))).trans f27) hr
  have hq : (m24' (.bin .shr .W64 (.var 55) (.lit 4))).eval (c.envAt k g d) =
      BitVec.ofNat 64 (24 * (posB x.y (tk g) ci j / 4 ^ 2)) := m24'_eval (by
    show BinOp.apply .shr .W64 (g 55) (BitVec.ofNat 64 4) = _
    rw [g55, shr_ofNat (by omega) (by decide)]; rfl)
  have hd : dst3S.eval (c.envAt k g d) = cDst x.y (tk g) ci j 2 := by
    show BinOp.apply .add .W64 ((baseS sideS 48).eval _) ((m24' (.bin .shr .W64 (.var 55) (.lit 4))).eval _) = _
    rw [hb, hq, Lin.add_apply, cDst_eq]
  have hn : n3S.eval (c.envAt k g d) = BitVec.ofNat 64 (cN x.y (tk g) 2) := by
    rw [cN_eq]; exact m24wlen16_eval f33 hlen
  refine ⟨hb, hd, hn, head_eval hn (al2_eval hd h8) (by rw [cN_eq]; omega)
    (by have := toAlign_lt (cDst x.y (tk g) ci j 2).toNat; omega)⟩

/-- **The sixteens' head**: `memcpy` of it into the side's sixteens, then `m5`, or a panic. -/
theorem m4_step (hp : Placed code k) (hx : Ok x) (hms : MemcpySpec x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH m4 (Pmc x 2) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH m5 (Pmh x 2 71 72 73 74) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st')
        st := by
  obtain ⟨ci, j, h0, g55⟩ := hA.p
  obtain ⟨hC, -, -, -, -, -, -, -, hs⟩ := id h0
  have hsr := stops_rsp
  simp only [Bool.and_eq_true, beq_iff_eq] at hsr
  have hr := hx.readsAt hA rfl rfl fun _ h ↦ h
  have h17 := g17_of hA
  have hregs := copy3_regs
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hregs
  obtain ⟨hrsp, hrdi, hrsi, hrdx, hrbx, hrbp, hr13, hr15, -⟩ := hregs
  obtain ⟨h8, -, -⟩ := hx.dstOut hC hs (l := 2) (by decide)
  have hpl := hx.pos_lt hC hs
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM4 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (hx.stopLeaf hp hA rfl hm hsr.2 (by decide) hpc).mono fun _ h ↦ .inr h,
     fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := m4.envAt k g st.data
  obtain ⟨hb, hd, hn, hh⟩ := c3_eval (c := m4) (k := k) (d := st.data) rfl hC hr hs g55 hpl h8
  have hcH : cH x.y (tk g) ci j 2 ≤ cN x.y (tk g) 2 := Nat.min_le_left _ _
  have hlen := lenOf_le x.y (tk g)
  have h0' := hx.pcbLow hA rfl hm low_wM4_S1 (by decide) h0 (Nat.zero_le _)
  have hin1 := (hx.leaf hA (.inl rfl) rfl hm (writes_call e_m4_m5)).2.2.1
  let σ := σOf wM4.S1 [(.rbx, 71), (.rbp, 72), (.r13, 73), (.r15, 74)]
  have hkeep : KeepCtx g (gOf σ env) := keep_gOf (env := env) (by simp [σ, σOf_fst])
  have hpg : ∀ q ∈ [40, 41, 44, 46], gOf σ env q = g q := fun q hq ↦
    gOf_var (lookup_none_of (by
      rw [σOf_fst]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide))
  refine hx.copyHead (B := m5) hms hA rfl rfl rfl rfl (l := 2) (by decide) h0' hin1 hm hpc rfl hrsp e_m4_m5 rfl rfl rfl
    rfl ((hm.regs .rdi _ hrdi).trans hd) ?_
    (by show (st1.data.regs.get64 .rdx).toNat = _; rw [hm.regs .rdx _ hrdx, hh, toNat_ofNat_lt (by rw [cN_eq] at hcH; omega)])
    ⟨?_, ?_, ?_, ?_, ?_⟩ hkeep hpg
  · rw [show reg st1.data .rsi = _ from ptr_leaf (o := 192) rfl hm hrsi, h17]; rfl
  · rw [gOf_some (e := dst3S) (by show List.lookup 71 (σOf _ _) = _; simp [σOf, hrbx])]; exact hd
  · rw [gOf_some (e := h3S) (by show List.lookup 72 (σOf _ _) = _; simp [σOf, hrbp, List.lookup])]; exact hh
  · rw [gOf_some (e := .bin .sub .W64 n3S h3S) (by show List.lookup 73 (σOf _ _) = _; simp [σOf, hr13, List.lookup])]
    show BinOp.apply .sub .W64 (n3S.eval env) (h3S.eval env) = _
    rw [hn, hh, sub_ofNat hcH (by rw [cN_eq]; omega)]
  · rw [gOf_some (e := baseS sideS 48) (by show List.lookup 74 (σOf _ _) = _; simp [σOf, hr15, List.lookup])]; exact hb
  · exact (gOf_var (lookup_none_of (by rw [σOf_fst]; decide))).trans g55

/-! ## The sixteens' loop -/

omit [Host] in
theorem x3_labels : ∀ p ∈ x3.labels, nt3.labels.lookup p.1 = some p.2 := by decide
omit [Host] in
theorem x3_pure : ∀ w ∈ x3.words, w ∈ nt3.words ∧ pureS w.v = true := by decide
omit [Host] in
theorem x3_regs : ∀ p ∈ x3.regs, nt3.S.reg p.1 = some p.2 ∧ (p.1 ≠ ntB3.cr ∧ p.1 ≠ ntB3.clob) ∧
    pureS p.2 = true := by decide
omit [Host] in
theorem x3_words : ∀ w ∈ x3.words, w.off + w.n ≤ sizeAt nt3.toCut w.r := by decide

/-- **After the sixteens' head**: their loop when the rest holds a 64-byte block, then `x3`. -/
theorem m5_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH m5 (Pmh x 2 71 72 73 74) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 fsz x.Out NoH x3 (Pmx x 2 71 72 73 74 75) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') st := by
  obtain ⟨ci, j, h0, hG⟩ := hA.p
  obtain ⟨g71, g72, g73, g74, g55⟩ := id hG
  obtain ⟨hC, -, -, -, -, -, -, -, hs⟩ := id h0
  have h17 := g17_of hA
  have hregs := copy3_regs
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hregs
  obtain ⟨-, -, -, -, -, -, -, -, hrax0, hrax, hrcx, hrsi, hrdx, -⟩ := hregs
  have hcHN : cH x.y (tk g) ci j 2 ≤ cN x.y (tk g) 2 := Nat.min_le_left _ _
  have hlen := lenOf_le x.y (tk g)
  have hcN' := cN_eq (y := x.y) (t := tk g) (l := 2)
  have hdl : lenOf x.y (tk g) / 4 ^ 2 ≤ lenOf x.y (tk g) := Nat.div_le_self _ _
  have hrl : cN x.y (tk g) 2 - cH x.y (tk g) ci j 2 < 2 ^ 64 := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wM5 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ ⟨_, hx.midSkip (X := x3) (by decide) hA rfl rfl rfl rfl rfl rfl h0 hG hm low_wM5_S0 hrax0
      e_m5_x3 (by decide) (by decide) hc.1 hpc, keep_gOf (by simp [σOf_fst])⟩
  let env := m5.envAt k g st.data
  have hpos : 0 < cB x.y (tk g) ci j 2 := by
    have h1 : SBool.eval env (SBool.cmp .eq .W64 (.bin .and .W64 (.var 73) (.lit mask64)) (.lit 0)) = false := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 73) (BitVec.ofNat 64 mask64)) (BitVec.ofNat 64 0) = false at h1
    rw [g73, and64_ofNat hrl, eq_ofNat' (by omega) (by decide)] at h1
    simp only [decide_eq_false_iff_not] at h1
    exact Nat.pos_of_ne_zero h1
  obtain ⟨h8, -, -⟩ := hx.dstOut hC hs (l := 2) (by decide)
  have hpl := hx.pos_lt hC hs
  have hQ := q3_eval (env := env) g55 hpl
  have hBQ : x.y.bases 2 (blkOf x.y (tk g) j).side + BitVec.ofNat 64 (24 * (posB x.y (tk g) ci j / 16)) =
      cDst x.y (tk g) ci j 2 := by rw [cDst_eq]; rfl
  have hn : n3S.eval env = BitVec.ofNat 64 (cN x.y (tk g) 2) := by
    rw [hcN']; exact m24wlen16_eval hC.2.2.2.2.1.2.2.1 hlen
  have hh : hl3S.eval env = BitVec.ofNat 64 (cH x.y (tk g) ci j 2) := by
    have := hlL_eval (env := env) (gb := 74) g74 hQ (by rw [hBQ]; exact h8) hn (by omega)
    rw [hBQ] at this
    exact this
  let σ := σOf wM5.S1 [(.rax, 75), (.rcx, 76), (.rsi, 77), (.rdx, 78)]
  have hov : ∀ q, q ≠ 75 → q ≠ 76 → q ≠ 77 → q ≠ 78 → gOf σ env q = g q := fun q h1 h2 h3 h4 ↦
    gOf_var (lookup_none_of (by rw [σOf_fst]; simp [h1, h2, h3, h4]))
  have e75 : gOf σ env 75 = BitVec.ofNat 64 (cB x.y (tk g) ci j 2) := by
    rw [gOf_some (e := .bin .and .W64 (.var 73) (.lit mask64)) (by show List.lookup 75 (σOf _ _) = _; simp [σOf, hrax])]
    show BinOp.apply .and .W64 (g 73) (BitVec.ofNat 64 mask64) = _
    rw [g73, and64_ofNat hrl]; rfl
  have hrc : BinOp.apply .add .W64 (g 74) (BinOp.apply .add .W64 (q3S.eval env) (hl3S.eval env)) =
      cDst x.y (tk g) ci j 2 + BitVec.ofNat 64 (cH x.y (tk g) ci j 2) := by
    rw [hh, hQ, g74, Lin.add_apply, Lin.add_apply, ← BitVec.add_assoc, hBQ]
  have e76 : gOf σ env 76 = cDst x.y (tk g) ci j 2 + BitVec.ofNat 64 (cH x.y (tk g) ci j 2) := by
    rw [gOf_some (e := .bin .add .W64 (.var 74) (.bin .add .W64 q3S hl3S))
      (by show List.lookup 76 (σOf _ _) = _; simp [σOf, hrcx, List.lookup])]
    exact hrc
  have e77 : gOf σ env 77 = cDst x.y (tk g) ci j 2 + BitVec.ofNat 64 (cH x.y (tk g) ci j 2) + 32#64 := by
    rw [gOf_some (e := .bin .add .W64 (.lit 32) (.bin .add .W64 (.var 74) (.bin .add .W64 q3S hl3S)))
      (by show List.lookup 77 (σOf _ _) = _; simp [σOf, hrsi, List.lookup])]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32)
      (BinOp.apply .add .W64 (g 74) (BinOp.apply .add .W64 (q3S.eval env) (hl3S.eval env))) = _
    rw [hrc, Lin.add_apply, BitVec.add_comm]
  have e78 : gOf σ env 78 = off x.fb (cSo 2) + BitVec.ofNat 64 (cH x.y (tk g) ci j 2) + 32#64 := by
    rw [gOf_some (e := .bin .add .W64 hl3S (.ptr 0 224))
      (by show List.lookup 78 (σOf _ _) = _; simp [σOf, hrdx, List.lookup])]
    show BinOp.apply .add .W64 (hl3S.eval env) (env.base 0 + BitVec.ofInt 64 224) = _
    rw [hh, base_of (j := 17) (n := fsz + 8) rfl, h17, Lin.add_apply,
      show BitVec.ofInt 64 224 = BitVec.ofNat 64 (192 + 32) from rfl, src32]
    rfl
  have hne : ∀ q ∈ [71, 72, 73, 74, 55, 40, 41, 44, 46], gOf σ env q = g q := fun q hq ↦
    hov q (by simp at hq; omega) (by simp at hq; omega) (by simp at hq; omega) (by simp at hq; omega)
  refine (hx.midLoop (N := nt3) (X := x3) hp ntB3_ok ntB3_walk (by decide) hA rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl x3_labels rfl x3_pure x3_regs x3_words rfl rfl h0 hG hm low_wM5_S1 e_m5_nt3
    (by rw [σOf_fst]; decide) hne e75 hpos hpc ?_).mono fun st2 h ↦ ⟨_, h, keep_gOf (by simp [σOf_fst])⟩
  intro p hp' jj hj
  simp only [ntB3, ntBT, List.mem_cons, List.not_mem_nil, or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl | rfl <;> simp only [Sym.var.injEq] at hj <;> subst hj
  · exact ⟨_, rfl, e76⟩
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, e77⟩
  · exact ⟨_, rfl, e78⟩
  · exact ⟨_, rfl, e75⟩

/-! ## The sixteens' tail: the block done -/

/-- **The sixteens' tail**: `memcpy` of it, then `m6` with the block's chunk state (`Pdone`), or a
stop entry. -/
theorem x3_step (hp : Placed code k) (hx : Ok x) (hms : MemcpySpec x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 fsz x.Out NoH x3 (Pmx x 2 71 72 73 74 75) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k x.m0 fsz x.Out NoH m6 (Pdone x) g' st' (rtRel x.σ0.own) ∧ KeepCtx g g') ∨ AtStop st') st := by
  obtain ⟨ci, j, h0, ⟨g71, g72, g73, g74, g55⟩, g75⟩ := hA.p
  obtain ⟨hC, -, -, -, -, -, -, -, hs⟩ := id h0
  have hj : j < (grpOf x.y (tk g)).length := hC.2.2.2.2.2.1
  have h17 := g17_of hA
  have hregs := copy3_regs
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at hregs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hrsp, hrdi, hrsi, hrdx⟩ := hregs
  obtain ⟨h8, -, -⟩ := hx.dstOut hC hs (l := 2) (by decide)
  obtain ⟨tor, tdx⟩ := tail_regs h8 g72 g73 g75
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wX3 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have h0' := hx.pcbLow hA rfl hm low_wX3_S0 (by decide) h0 cHB_le
  have hin1 := (hx.leaf hA (.inl rfl) rfl hm (writes_call e_x3_m6)).2.2.1
  refine (hx.copyTail (B := m6) hms hA rfl rfl rfl rfl (by decide) h0' hin1 hm hpc rfl hrsp e_x3_m6 rfl rfl rfl
      (fun _ _ q hq ↦ absurd hq List.not_mem_nil) ?_ ?_ ?_ fun d2 hfull _ ↦ ?_).mono
    fun st2 h ↦ h.imp_left fun h ↦ ⟨g, h, fun _ _ ↦ rfl⟩
  · show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show BinOp.apply .add .W64 (BinOp.apply .or .W64 (g 75) (g 72)) (g 71) = _
    rw [tor, g71, Lin.add_apply, BitVec.add_comm]
  · show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi _ hrsi]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 184) (BinOp.apply .add .W64
      ((x3.envAt k g st.data).base 0 + BitVec.ofInt 64 8) (BinOp.apply .or .W64 (g 75) (g 72))) = _
    rw [tor, base_of (j := 17) (n := fsz + 8) rfl, h17, Lin.add_apply, Lin.add_apply, ptr_shift]
    rfl
  · show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx _ hrdx]; exact tdx
  · obtain ⟨-, hrt2, hdf2, -, h1', h4', h16', -, -⟩ := id hfull
    have hlv := hx.lvAt_full (l := 2) (by decide) hfull sizes_lv2B (lv' := (stB x.y (tk g) ci (j + 1)).1)
      (fun l' hl' s' _ h ↦ stB_succ_get hj hl' h) (stB_succ_set hj)
    obtain ⟨e1, e4, e16⟩ := stage_succ (y := x.y) (t := tk g) (ci := ci) hj
    refine ⟨ci, j, hC, hrt2, hdf2, hlv, ?_, ?_, ?_⟩
    · rw [e1]; exact h1'
    · rw [e4]; exact h4'
    · rw [e16]; exact h16'

end

end

end ProverX64V3Clmul.Pool.Leaves
