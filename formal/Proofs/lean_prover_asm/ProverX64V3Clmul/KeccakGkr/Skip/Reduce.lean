module

public import ProverX64V3Clmul.KeccakGkr.Skip.AddMulExec
public import ProverX64V3Clmul.KeccakGkr.Skip.Cofactor
public import ProverX64V3Clmul.Pool.GPowers.Ends
public import ProverX64V3Clmul.Pool.GPowers.Seed

/-!
# `skip_sums`' reductions (x86-64)

After `SkipBlock::run`, each task adds `get(slot(half, i))` times the group's weight
`groups[2 row + half]` into total `i` (`add_mul`, `prover.rs:383`), for `half < 2` and the 65
totals: the loops `b129`/`b130` (`half = 0`, slot `i < 64 ? i : 128`) and `b132`/`b133`
(`half = 1`, slot `i < 64 ? 64 + i : 129`). `b129` and `b132` check the group's index against
`groups.len()`; `b130` and `b133` are one total each (`AddMulExec.lean`).

- `red0_iter`: one total of the first loop.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Runtime (WordAt wordOf)
open ProverX64V3Clmul.Pool (load_eq_wordOf exec_at_ro pc_cond_false pc_cond_true)
open ProverX64V3Clmul.Pool.GPowers (wordAt_of_bytesAt ofNat_wordOf)

@[expose] public section

/-- Slot `s`'s sums of `sb` in the box at `box`: word `j` of `acc s k` at `128 s + 32 k + 8 j`. -/
def AccAt (d : DataMem) (box : BitVec 64) (sb : SkipBlock) : Prop :=
  ∀ s < 130, ∀ k < 4, ∀ j : Fin 4,
    WordAt d (box + BitVec.ofNat 64 (128 * s + 32 * k + 8 * j)) 8 (sb.acc s k j).toNat

/-- Total `i`'s seven words `tot` at `buf + 56 i`. -/
def TotAt (d : DataMem) (buf : BitVec 64) (i : Nat) (tot : ℕ → BitVec 64) : Prop :=
  ∀ t < 7, WordAt d (buf + BitVec.ofNat 64 (56 * i + 8 * t)) 8 (tot t).toNat

/-- **What a reduction reads** in `m`: the box's sums (`AccAt`), `groups`' header at `gv` (its
buffer `gp` and a length above the group's index `n`), the group's weight `gw` at `gp + 24 n`, the
stack's 40 bytes at RSP; the totals' 3640 bytes at `buf`, apart from all of them. -/
structure RedIn (m : MachineData) (sb : SkipBlock) (box buf gv gp : BitVec 64) (n : Nat)
    (gw : ℕ → BitVec 64) : Prop where
  acc : AccAt m.dmem box sb
  gvp : WordAt m.dmem (gv + 8#64) 8 gp.toNat
  gvn : ∃ nG, WordAt m.dmem (gv + 16#64) 8 nG ∧ n < nG
  grp : ∀ k < 3, WordAt m.dmem (gp + BitVec.ofNat 64 (24 * n + 8 * k)) 8 (gw k).toNat
  boxMap : Mapped m.dmem box 16640
  boxNw : NoWrap box 16640
  bufMap : Mapped m.dmem buf 3640
  bufNw : NoWrap buf 3640
  gvMap : Mapped m.dmem gv 24
  gvNw : NoWrap gv 24
  gMap : Mapped m.dmem (gp + BitVec.ofNat 64 (24 * n)) 24
  gNw : NoWrap (gp + BitVec.ofNat 64 (24 * n)) 24
  stkMap : Mapped m.dmem (reg m .rsp) 40
  stkNw : NoWrap (reg m .rsp) 40
  apBox : Apart buf 3640 box 16640
  apStk : Apart buf 3640 (reg m .rsp) 40
  apGv : Apart buf 3640 gv 24
  apG : Apart buf 3640 (gp + BitVec.ofNat 64 (24 * n)) 24

end

public section

variable [Host] {k : Nat}

theorem b129_at (hp : Placed code k) : b129.IsInfixAt Host.prog (k + b129Offset) :=
  b129_in_code.trans hp.1 (by decide)

theorem b130_at (hp : Placed code k) : b130.IsInfixAt Host.prog (k + b130Offset) :=
  b130_in_code.trans hp.1 (by decide)

omit [Host] in
/-- A word in an environment's region, from a `WordAt` there. -/
theorem load_of_wordAt [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {l o : Nat}
    {x : BitVec 64} (hb : env.regions[r]? = some (b, l))
    (hw : WordAt env.mem0 (b + BitVec.ofNat 64 o) 8 x.toNat) : env.load r o 8 = x := by
  have hbase : env.base r = b := by simp [Env.base, hb]
  rw [load_eq_wordOf, hbase, hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- A sub-range is mapped. -/
theorem mapped_sub {d : DataMem} {a : BitVec 64} {n o l : Nat} (h : Mapped d a n) (hl : o + l ≤ n) :
    Mapped d (a + BitVec.ofNat 64 o) l := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h (o + i) (by omega)

omit [Host] in
theorem noWrap_sub {a : BitVec 64} {n o l : Nat} (h : NoWrap a n) (hl : o + l ≤ n) (hl0 : 0 < l) :
    NoWrap (a + BitVec.ofNat 64 o) l := by
  unfold NoWrap at h ⊢; rw [toNat_add_ofNat _ _ (by omega)]; omega

omit [Host] in
/-- Sub-ranges of apart ranges are apart. -/
theorem apart_sub {a b : BitVec 64} {n m o l o' l' : Nat} (h : Apart a n b m) (ha : NoWrap a n)
    (hb : NoWrap b m) (hl : o + l ≤ n) (hl' : o' + l' ≤ m) (h0 : 0 < l) (h0' : 0 < l') :
    Apart (a + BitVec.ofNat 64 o) l (b + BitVec.ofNat 64 o') l' := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega

omit [Host] in
/-- `b130`'s slot: RDI's total `i`, slot `slot 0 i`, times `128`. -/
theorem slot0S_eval [Kraken.Labels] {env : Env} {i : Nat} (hi : i < 65)
    (h : env.regs .rdi = BitVec.ofNat 64 i) : slot0S.eval env = BitVec.ofNat 64 (128 * slot 0 i) := by
  simp only [slot0S, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, h]
  have hc : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 64) = decide (i < 64) := by
    simp [BitVec.ult]; omega
  by_cases h64 : i < 64
  · simp [hc, slot, h64, shiftCount, shiftMask, ext, low, Width.bits]
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
  · simp [hc, slot, h64, shiftCount, shiftMask, ext, low, Width.bits]

omit [Host] in
/-- `b133`'s slot: RDX's total `i`, slot `slot 1 i`, times `128`. -/
theorem slot1S_eval [Kraken.Labels] {env : Env} {i : Nat} (hi : i < 65)
    (h : env.regs .rdx = BitVec.ofNat 64 i) : slot1S.eval env = BitVec.ofNat 64 (128 * slot 1 i) := by
  simp only [slot1S, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, h]
  have hc : (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 64) = decide (i < 64) := by
    simp [BitVec.ult]; omega
  by_cases h64 : i < 64
  · simp [hc, slot, h64, shiftCount, shiftMask, ext, low, Width.bits]
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega
  · simp [hc, slot, h64, shiftCount, shiftMask, ext, low, Width.bits]

theorem label_56_eq (hp : Placed code k) :
    Kraken.Labels.label! ".LSkipClmulSkipBlockClosure1_56" = Host.addrOf (k + b129Offset) :=
  hp.label (j := b129Offset) (by decide +kernel)

/-- **One total of the first reduction**: from `b129` at total `i` (RDI), the totals' cursor RDX at
`buf + 56 i` and their end R13 at `buf + 56 · 65`, the group's index `n` in RAX and `&groups` at
`RSP + 32`, the machine reaches `b129` again (or `b131` after the last total) with RDI and RDX one
total on, total `i` `add_mul` of slot `slot 0 i`'s `get` and the group's weight, every other byte
kept. -/
theorem red0_iter (hp : Placed code k) {sb : SkipBlock} {box buf gv gp : BitVec 64} {n : Nat}
    {gw tot : ℕ → BitVec 64} {i : Nat} (hi : i < 65) (st : MachineState)
    (hpc : st.pc = Host.addrOf (k + b129Offset)) (hin : RedIn st.data sb box buf gv gp n gw)
    (hr15 : reg st.data .r15 = box) (hrax : reg st.data .rax = BitVec.ofNat 64 n)
    (hstk : WordAt st.data.dmem (reg st.data .rsp + 32#64) 8 gv.toNat)
    (hrdi : reg st.data .rdi = BitVec.ofNat 64 i) (hrdx : reg st.data .rdx = buf + BitVec.ofNat 64 (56 * i))
    (hr13 : reg st.data .r13 = buf + BitVec.ofNat 64 (56 * 65)) (htot : TotAt st.data.dmem buf i tot) :
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = (if i + 1 = 65 then Host.addrOf (k + b131Offset) else Host.addrOf (k + b129Offset)) ∧
      reg st'.data .rdi = BitVec.ofNat 64 (i + 1) ∧
      reg st'.data .rdx = buf + BitVec.ofNat 64 (56 * (i + 1)) ∧
      (∀ r ∈ [Reg64.rax, .rsp, .rbp, .r13, .r15], reg st'.data r = reg st.data r) ∧
      TotAt st'.data.dmem buf i (addMul 4 3 tot (getW sb (slot 0 i)) gw) ∧
      ∀ a, ¬ InRange (buf + BitVec.ofNat 64 (56 * i)) 56 a → st'.data.dmem.get? a = st.data.dmem.get? a)
      st := by
  set m := st.data with hm
  obtain ⟨nG, hnG, hnlt⟩ := hin.gvn
  have hnG64 : nG < 2 ^ 64 := hnG.2 ▸ ProverX64V3Clmul.Pool.GPowers.wordOf_lt _ _ 8
  -- The bound check, `b129`.
  let env1 : Env := { Env.ofMachine m [(reg m .rsp, 40), (gv, 24)] with roRegions := [0, 1] }
  have hwf1 : env1.WFRo := by
    refine Env.wf_of_ro ⟨⟨hin.stkMap, hin.stkNw⟩, ⟨hin.gvMap, hin.gvNw⟩, trivial⟩ ?_
    intro r r' _ _ _ _ hr _ h1 _
    have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (by simp only [env1, List.mem_cons, List.not_mem_nil]; omega) hr
  have hm1 : Match env1 chk0S m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg m .rsp = reg m .rsp + BitVec.ofInt 64 0
      simp
    · show env1.load 0 32 8 = gv + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
      exact load_of_wordAt (env := env1) rfl hstk
  obtain ⟨hx1, hmem1, hregs1⟩ := chk0_out
  refine exec_at_ro (b129_at hp) chk0.run hwf1 (fun _ h ↦ by rw [hx1] at h; cases h) hpc hm1
    fun st1 hm1' hpc1 ↦ ?_
  -- It falls through: the group's index is below `groups.len()`.
  have hpc1 : st1.pc = Host.addrOf (k + b130Offset) := by
    rw [hx1] at hpc1
    refine (pc_cond_false hpc1 ?_).trans (by rw [Nat.add_assoc, b129_next])
    have hl : env1.load 1 16 8 = BitVec.ofNat 64 nG := by
      rw [load_of_wordAt (env := env1) (x := BitVec.ofNat 64 nG) rfl
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnG64]; exact hnG)]
    have hr : env1.regs .rax = BitVec.ofNat 64 n := hrax
    simp only [SBool.eval, CmpOp.apply, Sym.eval, hl, hr, low_W64]
    simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnG64,
      Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), hnlt, decide_true, Bool.not_true]
  -- Memory and the registers but RSI as they were.
  have hmem1 : ∀ a, st1.data.dmem.get? a = m.dmem.get? a := fun a ↦
    hm1'.get?_mem0_ro hwf1 fun ⟨w, hw, _⟩ ↦ by rw [hmem1] at hw; cases hw
  have hreg1 : ∀ r, r ≠ .rsi → reg st1.data r = reg m r := by
    intro r hr
    have h := hm1'.regs r _ (hregs1 r (mem_allRegs r) hr)
    by_cases hs : r = .rsp
    · subst hs
      rw [chk0S_reg.1] at h
      refine h.trans ?_
      show env1.base 0 + BitVec.ofInt 64 0 = _
      simp [Env.base, env1, Env.ofMachine]
    · rw [chk0S_reg.2 r (mem_allRegs r) hs] at h
      exact h
  -- The total, `b130`, on slot `slot 0 i`.
  set s := slot 0 i with hs
  have hs130 : s < 130 := slot_lt (by omega) hi
  have hrsp1 := hreg1 .rsp (by decide)
  set d1 := st1.data with hd1
  have hw1 : ∀ {a : BitVec 64} {l x : Nat}, WordAt m.dmem a l x → WordAt d1.dmem a l x :=
    fun h ↦ wordAt_congr (fun i _ ↦ hmem1 _) h
  have hmap1 : ∀ {a : BitVec 64} {l : Nat}, Mapped m.dmem a l → Mapped d1.dmem a l :=
    fun h ↦ mapped_congr (fun i _ ↦ hmem1 _) h
  let gb := gp + BitVec.ofNat 64 (24 * n)
  let tb := buf + BitVec.ofNat 64 (56 * i)
  let ab := box + BitVec.ofNat 64 (128 * s)
  let env2 : Env := { Env.ofMachine d1 [(ab, 128), (reg m .rsp, 40), (gv, 24), (gb, 24), (tb, 56)]
    with roRegions := [0, 1, 2, 3] }
  have hab : 128 * s + 128 ≤ 16640 := by omega
  have htb : 56 * i + 56 ≤ 3640 := by omega
  have hwf2 : env2.WFRo := by
    refine Env.wf_of_ro ⟨⟨hmap1 (mapped_sub hin.boxMap hab), noWrap_sub hin.boxNw hab (by omega)⟩,
      ⟨hmap1 hin.stkMap, hin.stkNw⟩, ⟨hmap1 hin.gvMap, hin.gvNw⟩, ⟨hmap1 hin.gMap, hin.gNw⟩,
      ⟨hmap1 (mapped_sub hin.bufMap htb), noWrap_sub hin.bufNw htb (by omega)⟩, trivial⟩ ?_
    intro r r' b b' l l' hr hne h1 h2
    have hr5 : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4 : r = 4 := by simp only [env2, List.mem_cons, List.not_mem_nil] at hr; omega
    subst hr4
    simp only [env2, Env.ofMachine] at h1 h2
    obtain ⟨rfl, rfl⟩ := Option.some.inj h1 |> Prod.mk.inj
    have hr5' : r' < 5 := (List.getElem?_eq_some_iff.mp h2).1
    interval_cases r'
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h2 |> Prod.mk.inj
      exact apart_sub hin.apBox hin.bufNw hin.boxNw htb hab (by omega) (by omega)
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h2 |> Prod.mk.inj
      have := apart_sub hin.apStk hin.bufNw hin.stkNw htb (o' := 0) (l' := 40) (by omega) (by omega) (by omega)
      rwa [BitVec.add_zero] at this
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h2 |> Prod.mk.inj
      have := apart_sub hin.apGv hin.bufNw hin.gvNw htb (o' := 0) (l' := 24) (by omega) (by omega) (by omega)
      rwa [BitVec.add_zero] at this
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h2 |> Prod.mk.inj
      have := apart_sub hin.apG hin.bufNw hin.gNw htb (o' := 0) (l' := 24) (by omega) (by omega) (by omega)
      rwa [BitVec.add_zero] at this
    · exact absurd rfl hne
  have hz : BitVec.ofInt 64 0 = 0#64 := by decide
  have hm2 : Match env2 red0S d1 := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, ?_, trivial⟩
    · show reg d1 .rsp = reg m .rsp + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero, hrsp1]
    · show acc0S.eval env2 = ab + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero, acc0S, eval_mkAdd64, eval_mkBin,
        slot0S_eval hi (show reg d1 .rdi = _ from (hreg1 .rdi (by decide)).trans hrdi)]
      show reg d1 .r15 + BinOp.apply .mul .W64 _ (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.mul_one, hreg1 .r15 (by decide), hr15]
      rfl
    · show env2.load 1 32 8 = gv + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero]
      exact load_of_wordAt (env := env2) rfl (hw1 hstk)
    · show grp0S.eval env2 = gb + BitVec.ofInt 64 0
      have hgp : env2.load 2 8 8 = gp := load_of_wordAt (env := env2) rfl (hw1 hin.gvp)
      have hr : env2.regs .rax = BitVec.ofNat 64 n := (hreg1 .rax (by decide)).trans hrax
      rw [hz, BitVec.add_zero, grp0S, eval_mkAdd64, eval_mkBin]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hgp, hr, gb]
      bv_omega
    · show reg d1 .rdx = tb + BitVec.ofInt 64 0
      rw [hz, BitVec.add_zero, hreg1 .rdx (by decide), hrdx]
  -- What the run reads: the slot's sums, the group's weight, the total.
  have hld : ∀ kk < 4, ∀ j : Fin 4, env2.load 0 (32 * kk + 8 * j) 8 = sb.acc s kk j := by
    intro kk hk j
    refine load_of_wordAt (env := env2) rfl ?_
    have := hw1 (hin.acc s hs130 kk hk j)
    rwa [show box + BitVec.ofNat 64 (128 * s + 32 * kk + 8 * j) =
      ab + BitVec.ofNat 64 (32 * kk + 8 * j) by
        simp only [ab]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]] at this
  have hgw : ∀ kk < 3, env2.load 3 (8 * kk) 8 = gw kk := by
    intro kk hk
    refine load_of_wordAt (env := env2) rfl ?_
    have := hw1 (hin.grp kk hk)
    rwa [show gp + BitVec.ofNat 64 (24 * n + 8 * kk) = gb + BitVec.ofNat 64 (8 * kk) by
      simp only [gb]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at this
  have htt : ∀ t < 7, env2.load 4 (8 * t) 8 = tot t := by
    intro t ht
    refine load_of_wordAt (env := env2) rfl ?_
    have := hw1 (htot t ht)
    rwa [show buf + BitVec.ofNat 64 (56 * i + 8 * t) = tb + BitVec.ofNat 64 (8 * t) by
      simp only [tb]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at this
  have hrdx2' : env2.regs .rdx = tb := (hreg1 .rdx (by decide)).trans hrdx
  have hr132 : env2.regs .r13 = buf + BitVec.ofNat 64 (56 * 65) := (hreg1 .r13 (by decide)).trans hr13
  -- The run.
  obtain ⟨hx2, hmem2, hrdi2, hrdx2, -, hkeep2⟩ := red0_out
  refine exec_at_ro (b130_at hp) red0.run hwf2 (fun _ h ↦ by rw [hx2] at h; cases h) hpc1 hm2
    fun st2 hm2' hpc2 ↦ .done _ ⟨?_, ?_, ?_, fun r hr ↦ ?_, fun t ht ↦ ?_, fun a ha ↦ ?_⟩
  -- Back to `b129`, or on to `b131` after the last total.
  · rw [hx2] at hpc2
    have hbnw := hin.bufNw
    unfold NoWrap at hbnw
    have hc : (BitVec.ofNat 64 56 + tb == buf + BitVec.ofNat 64 (56 * 65)) = decide (i + 1 = 65) := by
      have e1 : BitVec.ofNat 64 56 + tb = buf + BitVec.ofNat 64 (56 * (i + 1)) := by
        simp only [tb]
        rw [show 56 * (i + 1) = 56 * i + 56 by ring, BitVec.ofNat_add]
        ac_rfl
      rw [e1]
      by_cases h65 : i + 1 = 65
      · simp only [h65, decide_true, beq_iff_eq]
      · simp only [h65, decide_false, beq_eq_false_iff_ne, ne_eq]
        intro h
        have := congrArg BitVec.toNat (add_left_cancel h)
        simp only [BitVec.toNat_ofNat] at this
        omega
    by_cases h65 : i + 1 = 65
    · simp only [h65, ↓reduceIte]
      refine (pc_cond_false hpc2 ?_).trans (by rw [Nat.add_assoc, b130_next])
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hrdx2', hr132]
      rw [hc]; simp [h65]
    · simp only [h65, ↓reduceIte]; rw [← label_56_eq hp]
      refine pc_cond_true hpc2 ?_
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hrdx2', hr132]
      rw [hc]; simp [h65]
  -- RDI and RDX one total on.
  · rw [NativeRustcX64.reg, hm2'.regs .rdi _ hrdi2]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show env2.regs .rdi = BitVec.ofNat 64 i from (hreg1 .rdi (by decide)).trans hrdi,
      BitVec.ofNat_add]
  · rw [NativeRustcX64.reg, hm2'.regs .rdx _ hrdx2]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hrdx2', tb]
    rw [show 56 * (i + 1) = 56 * i + 56 by ring, BitVec.ofNat_add]
    ac_rfl
  -- The kept registers.
  · have h := hm2'.regs r _ (hkeep2 r hr)
    by_cases hs : r = .rsp
    · subst hs
      rw [red0S_reg.1] at h
      refine h.trans ?_
      show env2.base 1 + BitVec.ofInt 64 0 = _
      simp [Env.base, env2, Env.ofMachine, m]
    · rw [red0S_reg.2 r (mem_allRegs r) hs] at h
      exact h.trans (hreg1 r (by rintro rfl; simp at hr))
  -- Total `i`: `add_mul`.
  · have hb := hm2'.bytesAt_write (r := 4) (o := 8 * t) (n := 8) rfl (by omega)
      (fun j hj ↦ by rw [hmem2]; exact amMem_find t ht j hj)
    rw [amWords_get (env := env2) sb s hld hgw htt t ht] at hb
    have := wordAt_of_bytesAt hb
    rwa [show tb + BitVec.ofNat 64 (8 * t) = buf + BitVec.ofNat 64 (56 * i + 8 * t) by
      simp only [tb]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at this
  -- Every other byte kept.
  · rw [hm2'.get?_mem0_ro hwf2 ?_]
    · exact hmem1 a
    rintro ⟨w, hw, b, sz, hb, h1, h2⟩
    rw [hmem2] at hw
    obtain ⟨hr4, hle⟩ := amMem_written w hw
    rw [hr4] at hb
    simp only [env2, Env.ofMachine] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    have hbnw := hin.bufNw
    unfold NoWrap at hbnw
    have htbn : (buf + BitVec.ofNat 64 (56 * i)).toNat = buf.toNat + 56 * i :=
      toNat_add_ofNat _ _ (by omega)
    have htbn' : tb.toNat = buf.toNat + 56 * i := htbn
    refine ha ?_
    unfold InRange
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
    omega

end

end ProverX64V3Clmul.KeccakGkr.Skip
