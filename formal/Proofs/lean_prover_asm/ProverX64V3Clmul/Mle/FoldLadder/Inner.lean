module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.FoldLadder.Exec
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Block
public import ProverX64V3Clmul.Mle.EqEval.Facts
public import ProverX64V3Clmul.Mle.FillDbl.BlockLoop
public import ProverX64V3Clmul.Mle.FillDbl.LevelStep
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import ProverAsm.FieldLanes64.Sites.E_314883
public meta import ProverAsm.FieldLanes64.Sites.E_314883

/-!
# `fold_ladder`'s inner loop (x86-64)

One pass of `fold_ladder` for the coordinate `p` over `half` entries, in place: from `L5` (44)
with `i < half` entries done (`AtL5`), `wPre` loads `cur[2i]` and `cur[2i + 1]` and their sum,
the inlined product (`E_314883`, directives 56 to 94) computes `cur[2i] + p · (cur[2i] + cur[2i + 1])`
(`interp`), and `wPost` stores it at `cur[i]` (`inner_run`). The loop's bounds checks never fail:
`2i` is below the length, rounded down to even (`R11`) or up (`R10`). At the end the buffer holds
`ladderPass p half cur` (`ladderPass_eq`).

Every state keeps `Base`: the registers the run fixes at the entry (RSP, the length in RSI, the
end of `point` in RDI, the buffer in R9, the checks' bounds in R10 and R11, the reduction's table
in XMM0), and memory: the entry's (`m1`, after the pushes) but for the buffer's first `len`
entries.
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Field.MultilinearFoldLadder
open ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Mle.EqEval (EAt get_xmm regs_get_low lane_get_xmm load_of_wordAt' ofNat_toNat_eq)
open ProverX64V3Clmul.Mle.FillDbl (eAt_of_agree addr_ofNat_add wordAt_of_find)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)

/-! ## The model -/

public section

/-- `ladderPass` entry by entry: the first `len` entries interpolated, the rest kept. -/
theorem ladderPass_eq (p : E) (len : Nat) (cur : ProverAsm.Mle.Buf E) (x : Nat) :
    ProverAsm.Mle.ladderPass p len cur x =
      if x < len then ProverAsm.Mle.interp (cur (2 * x)) (cur (2 * x + 1)) p else cur x := by
  split
  · exact ProverAsm.Mle.ladderPass_apply p len cur ‹_›
  · rename_i hx
    unfold ProverAsm.Mle.ladderPass ProverAsm.Mle.forRange
    revert hx
    induction len with
    | zero => intro; rfl
    | succ n ih =>
      intro hx
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only
      rw [Function.update_of_ne (by omega), ih (by omega)]

end

@[expose] public section

/-- The buffer's first `len` entries hold `cur`. -/
def BufAt (d : DataMem) (buf : BitVec 64) (len : Nat) (cur : ProverAsm.Mle.Buf E) : Prop :=
  ∀ x < len, EAt d (buf + BitVec.ofNat 64 (24 * x)) (cur x)

end

/-! ## The run's invariant -/

@[expose] public section

/-- What every state of the run keeps, from `m1` (the entry's memory after the pushes). -/
structure Base [Kraken.Labels] (F buf pend : BitVec 64) (len : Nat) (m1 d : MachineData) : Prop where
  rsp : reg d .rsp = F + 8#64
  rsi : reg d .rsi = BitVec.ofNat 64 len
  rdi : reg d .rdi = pend
  r9 : reg d .r9 = buf
  r10 : (reg d .r10).toNat = (len + 1) / 2 * 2
  r11 : (reg d .r11).toNat = len / 2 * 2
  x0 : d.zmms.get (AvxReg.xmm .mm0) = ProverAsm.FieldE.gSpill
  df : d.df = false
  kept : Kept m1.dmem d.dmem
  same : SameOutside m1.dmem d.dmem (InRange buf (24 * len))

/-- At `L5` (44), entry `i` of the pass for `p` over `half` entries next, `ax` RAX. -/
structure AtL5 [Host] (k : Nat) (F buf pend ax : BitVec 64) (len : Nat) (m1 : MachineData) (p : E)
    (cur : ProverAsm.Mle.Buf E) (half i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 44)
  base : Base F buf pend len m1 st.data
  rax : reg st.data .rax = ax
  r14 : reg st.data .r14 = BitVec.ofNat 64 half
  r15 : reg st.data .r15 = BitVec.ofNat 64 (2 * half)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (2 * i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (24 * i)
  x1 : st.data.zmms.get (AvxReg.xmm .mm1) =
    pair (ProverAsm.Mle.F192.ofE p).c0 (ProverAsm.Mle.F192.ofE p).c1
  x2 : st.data.zmms.get (AvxReg.xmm .mm2) =
    pair (ProverAsm.Mle.F192.ofE p).c2
      ((ProverAsm.Mle.F192.ofE p).c0 ^^^ (ProverAsm.Mle.F192.ofE p).c1)
  x3 : st.data.zmms.get (AvxReg.xmm .mm3) =
    pair ((ProverAsm.Mle.F192.ofE p).c0 ^^^ (ProverAsm.Mle.F192.ofE p).c2)
      ((ProverAsm.Mle.F192.ofE p).c1 ^^^ (ProverAsm.Mle.F192.ofE p).c2)
  hi : i < half
  hhalf : 2 * half ≤ len
  buf : BufAt st.data.dmem buf len fun x ↦
    if x < i then ProverAsm.Mle.interp (cur (2 * x)) (cur (2 * x + 1)) p else cur x

end

/-! ## Facts of the walks -/

public section

/-- The vector registers `rs` atoms describe the machine's. -/
theorem match_withAtoms [Kraken.Labels] {env : Env} {m : MachineData}
    (henv : ∀ r, env.zmms r = m.zmms.get512 r) :
    ∀ (rs : List RegMm) {S : SState}, Match env S m → Match env (withAtoms S rs) m
  | [], _, hm => hm
  | r :: rs, _, hm =>
    match_withAtoms henv rs (hm.withVReg r (by rw [← henv r]; exact vecOk_vreg r))

/-- An XMM register kept as its atoms. -/
theorem xmm_of_atoms [Kraken.Labels] {env : Env} {S : SState} {d d' : MachineData} {X : RegMm}
    (henv : ∀ r, env.zmms r = d.zmms.get512 r) (hm : Match env S d')
    (hv : S.vreg X = some (mkLanes 8 (.vreg X))) :
    d'.zmms.get (AvxReg.xmm X) = d.zmms.get (AvxReg.xmm X) := by
  rw [get_xmm, get_xmm, hm.vregs X _ hv 0 (by decide), hm.vregs X _ hv 1 (by decide)]
  simp only [vlaneAt, mkLanes, List.getD, List.map, List.range, List.range.loop,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Sym.eval, henv]

/-- An XMM register whose two lanes the executor knows. -/
theorem xmm_of_vreg [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} {X : RegMm}
    {s0 s1 : Sym} (hm : Match env S d) (hv : S.vreg X = some [s0, s1]) :
    d.zmms.get (AvxReg.xmm X) = pair (s0.eval env) (s1.eval env) := by
  rw [get_xmm, hm.vregs X _ hv 0 (by decide), hm.vregs X _ hv 1 (by decide)]
  rfl

theorem xr_eval [Kraken.Labels] (env : Env) (a b : Sym) : (xr a b).eval env = a.eval env ^^^ b.eval env := by
  simp only [xr, Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- An element's words, loaded from a region. -/
theorem eAt_loads [Kraken.Labels] {env : Env} {r o : Nat} {x : E}
    (h : EAt env.mem0 (env.base r + BitVec.ofNat 64 o) x) :
    env.load r o 8 = (ProverAsm.Mle.F192.ofE x).c0 ∧ env.load r (o + 8) 8 = (ProverAsm.Mle.F192.ofE x).c1 ∧
      env.load r (o + 16) 8 = (ProverAsm.Mle.F192.ofE x).c2 := by
  obtain ⟨h0, h1, h2⟩ := h
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_ofNat_add] at h1
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_ofNat_add] at h2
  exact ⟨(load_of_wordAt' h0).trans (ofNat_toNat_eq _), (load_of_wordAt' h1).trans (ofNat_toNat_eq _),
    (load_of_wordAt' h2).trans (ofNat_toNat_eq _)⟩

theorem cmp_eq_regs [Kraken.Labels] {env : Env} {a b : Reg64}
    (h : (SBool.cmp .eq .W64 (.reg a) (.reg b)).eval env = true) : env.regs a = env.regs b := by
  simpa [SBool.eval, Sym.eval, CmpOp.apply, low_W64] using h

theorem toNat_add_of {a : BitVec 64} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt h]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem b8_len : b8.length = 52 := by decide +kernel

theorem site_eq : slice b8 7 39 = ProverAsm.FieldLanes64.Sites.E_314883.e314883Prog := by
  decide +kernel

theorem b8_offset : b8Offset = 49 := rfl

end

/-! ## One entry, and the pass -/

public section

variable [Host] {k : Nat} {F buf pend ax : BitVec 64} {len : Nat} {m1 : MachineData} {p : E}
  {cur : ProverAsm.Mle.Buf E}

/-- **The pass**: from `L5` with `i < half` entries done, the rest, to `L2` (26) with the buffer
holding `ladderPass p half cur`. -/
theorem inner_run (hp : Placed code k) (hbm : Mapped m1.dmem buf (24 * len))
    (hbnw : NoWrap buf (24 * len)) {half : Nat} {R : MachineState → Prop}
    (cont : ∀ st, st.pc = Host.addrOf (k + 26) → Base F buf pend len m1 st.data →
      reg st.data .rax = ax → reg st.data .r14 = BitVec.ofNat 64 half →
      BufAt st.data.dmem buf len (ProverAsm.Mle.ladderPass p half cur) → Eventually (step1 Host.exe) R st) :
    ∀ n i (st : MachineState), half - i = n → AtL5 k F buf pend ax len m1 p cur half i st →
      Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => intro i st h L; have := L.hi; omega
  | succ n ih =>
  intro i st hn L
  obtain ⟨hpc, B, hax, h14, h15, hrcx, h12, hx1, hx2, hx3, hi, hhalf, hbuf⟩ := L
  set d := st.data with hd
  have hbnw' := hbnw
  unfold NoWrap at hbnw'
  -- `cur[2i]` and `cur[2i + 1]`, not yet overwritten.
  have hlo : EAt d.dmem (buf + BitVec.ofNat 64 (24 * (2 * i))) (cur (2 * i)) := by
    simpa only [show ¬ 2 * i < i from by omega, ite_false] using hbuf (2 * i) (by omega)
  have hhi : EAt d.dmem (buf + BitVec.ofNat 64 (24 * (2 * i + 1))) (cur (2 * i + 1)) := by
    simpa only [show ¬ 2 * i + 1 < i from by omega, ite_false] using hbuf (2 * i + 1) (by omega)
  -- The walk to the product.
  set A := buf + BitVec.ofNat 64 (48 * i) with hA
  have hAt : A.toNat = buf.toNat + 48 * i := toNat_add_of (by omega)
  have hAm : Mapped d.dmem A 48 := fun j hj ↦ by
    rw [hA, addr_ofNat_add]
    exact B.kept _ (hbm _ (by omega))
  let env : Env := { Env.ofMachine d [(A, 48)] (fun _ ↦ 0) 0 with roRegions := [0] }
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨hAm, by show A.toNat + 48 ≤ 2 ^ 64; omega⟩, trivial⟩
    fun q q' _ _ _ _ _ hne h1 h2 ↦ by
      have := (List.getElem?_eq_some_iff.mp h1).1
      have := (List.getElem?_eq_some_iff.mp h2).1
      simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
      omega
  have hm : Match env loopS d := by
    have h0 := match_ofMachine_ro (m := d) (regions := [(A, 48)]) (vars := fun _ ↦ 0) (ret := 0)
      (ro := [0]) (sregions := [48]) (known := []) (labels := []) (bounds := [])
      (aliases := [(.bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .r12) (.lit 2)), 0, 0)])
      ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    · exact match_withAtoms (fun _ ↦ rfl) _ h0
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg d .r9 + reg d .r12 * BitVec.ofNat 64 2 = A + BitVec.ofInt 64 0
      rw [B.r9, h12, ← BitVec.ofNat_mul, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
        show 24 * i * 2 = 48 * i by ring]
  -- The bounds' registers.
  have hrcxT : (reg d .rcx).toNat = 2 * i := by
    rw [hrcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine walk_then hp wPre hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · -- `2i = R10`: never.
    have hc := cmp_eq_regs h.2.1.1
    have := congrArg BitVec.toNat hc
    change (reg d .r10).toNat = (reg d .rcx).toNat at this
    rw [B.r10, hrcxT] at this
    omega
  · -- `2i = R11`: never.
    have hc := cmp_eq_regs h.2.1.1
    have := congrArg BitVec.toNat hc
    change (reg d .r11).toNat = (reg d .rcx).toNat at this
    rw [B.r11, hrcxT] at this
    omega
  -- The operands of `interp`.
  obtain ⟨hm1, -, hpc1⟩ := h
  obtain ⟨hmem1, hbx1, hbp1, hkeep1, hv0, hv1, hv2, hv3, hv4, hv5, hv6⟩ := preBody
  have hd1 : st'.data.dmem = d.dmem := hm1.dmem_eq_ro hwf hmem1
  have hk1 : ∀ r ∈ [Reg64.rax, .rcx, .rsp, .rsi, .rdi, .r9, .r10, .r11, .r12, .r14, .r15],
      reg st'.data r = reg d r := fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep1 hr
  set lo := ProverAsm.Mle.F192.ofE (cur (2 * i)) with hlodef
  set hiF := ProverAsm.Mle.F192.ofE (cur (2 * i + 1)) with hhidef
  have hlo' := eAt_loads (env := env) (r := 0) (o := 0) (by
    show EAt d.dmem (A + BitVec.ofNat 64 0) _
    rw [hA, addr_ofNat_add, show 48 * i + 0 = 24 * (2 * i) by ring]
    exact hlo)
  have hhi' := eAt_loads (env := env) (r := 0) (o := 24) (by
    show EAt d.dmem (A + BitVec.ofNat 64 24) _
    rw [hA, addr_ofNat_add, show 48 * i + 24 = 24 * (2 * i + 1) by ring]
    exact hhi)
  simp only [Nat.zero_add, Nat.reduceAdd] at hlo' hhi'
  have hl : ∀ o, (Sym.load 0 o 8).eval env = env.load 0 o 8 := fun _ ↦ rfl
  -- The product, on Kraken's semantics.
  obtain ⟨d1, pc1⟩ := st'
  simp only at hpc1 hd1 hk1 hm1
  have hpc1' : pc1 = Host.addrOf (k + 56) := hpc1
  subst hpc1'
  have hk8 : b8.IsInfixAt Host.prog (k + b8Offset) := b8_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hkE : ProverAsm.FieldLanes64.Sites.E_314883.e314883Prog.IsInfixAt Host.prog (k + 56) := by
    have := hk8.slice' 7 39 (by rw [b8_len]; decide)
    rwa [site_eq, b8_offset] at this
  have hlE : ProverAsm.FieldLanes64.Sites.E_314883.e314883Prog.length = 39 := by decide
  refine eventually_trans _ _ _ _ (eventually_of_directives hkE
    (Q := Eventually (step1 Host.exe) R) ?_) fun _ h ↦ h
  rw [hlE, sizesFrom_eq_ofFn]
  -- The site multiplies `a = p` (XMM1 to XMM3) by `b = lo + hi` (XMM6, XMM5, RBP) and adds `c = lo`.
  refine ProverAsm.FieldLanes64.Sites.E_314883.e314883_spec _ d1 _ _ _ (ProverAsm.Mle.F192.ofE p)
    (lo.add hiF) lo ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ fun regs z sf hregs2 hz2 hval ↦ ?_
  · show d1.zmms.get (AvxReg.xmm .mm1) = _
    rw [xmm_of_atoms (fun _ ↦ rfl) hm1 hv1]
    exact hx1
  · show d1.zmms.get (AvxReg.xmm .mm3) = _
    rw [xmm_of_atoms (fun _ ↦ rfl) hm1 hv3]
    exact hx3
  · show d1.zmms.get (AvxReg.xmm .mm2) = _
    rw [xmm_of_atoms (fun _ ↦ rfl) hm1 hv2]
    exact hx2
  · show d1.zmms.get (AvxReg.xmm .mm6) = _
    rw [xmm_of_vreg hm1 hv6, xr_eval, xr_eval, hl, hl, hl, hl, hlo'.1, hlo'.2.1, hhi'.1, hhi'.2.1]
    rfl
  · show d1.zmms.get (AvxReg.xmm .mm5) = _
    rw [xmm_of_vreg hm1 hv5, xr_eval, hl, hl, hhi'.2.2, hlo'.2.2, BitVec.xor_comm]
    rfl
  · show d1.regs.get (Reg.low .rbp .W64) = _
    rw [regs_get_low]
    refine (hm1.regs _ _ hbp1).trans ?_
    rw [xr_eval, hl, hl, hhi'.2.2, hlo'.2.2, BitVec.xor_comm]
    rfl
  · show d1.zmms.get (AvxReg.xmm .mm4) = _
    rw [xmm_of_vreg hm1 hv4, hl, hl, hlo'.1, hlo'.2.1]
  · show d1.regs.get (Reg.low .rbx .W64) = _
    rw [regs_get_low]
    refine (hm1.regs _ _ hbx1).trans ?_
    rw [hl, hlo'.2.2]
  · show d1.zmms.get (AvxReg.xmm .mm0) = _
    rw [xmm_of_atoms (fun _ ↦ rfl) hm1 hv0]
    exact B.x0
  have hfold := foldl_sizesFrom hkE
  rw [hlE, sizesFrom_eq_ofFn] at hfold
  simp only [Kraken.Effects.All]
  rw [hfold]
  -- The store, from 95.
  set d2 : MachineData := { d1 with regs, zmms := z, status := sf } with hd2
  have hk2 : ∀ r, r ≠ .r8 → r ≠ .r13 → r ≠ .rdx → reg d2 r = reg d1 r := fun r h1 h2 h3 ↦
    hregs2 r h2 h1 h3
  have hz2' : ∀ X, X ≠ .mm4 → X ≠ .mm5 → X ≠ .mm6 → X ≠ .mm7 → X ≠ .mm8 → X ≠ .mm9 → X ≠ .mm10 →
      d2.zmms.get (AvxReg.xmm X) = d1.zmms.get (AvxReg.xmm X) := fun X h1 h2 h3 h4 h5 h6 h7 ↦ by
    show z.get (AvxReg.xmm X) = d1.zmms.get (AvxReg.xmm X)
    rw [get_xmm, get_xmm, hz2 X h1 h2 h3 h4 h5 h6 h7]
  set Bp := buf + BitVec.ofNat 64 (24 * i) with hBp
  have hBt : Bp.toNat = buf.toNat + 24 * i := toNat_add_of (by omega)
  have hBm : Mapped d2.dmem Bp 24 := fun j hj ↦ by
    show (d1.dmem.get? _).isSome
    rw [hd1, hBp, addr_ofNat_add]
    exact B.kept _ (hbm _ (by omega))
  let env' : Env := Env.ofMachine d2 [(Bp, 24)] (fun _ ↦ 0) 0
  have hwf' : env'.WF :=
    Env.wf_of ⟨⟨hBm, by show Bp.toNat + 24 ≤ 2 ^ 64; omega⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hr9 : reg d2 .r9 = buf := (hk2 .r9 nofun nofun nofun).trans ((hk1 .r9 (by simp)).trans B.r9)
  have hr12 : reg d2 .r12 = BitVec.ofNat 64 (24 * i) :=
    (hk2 .r12 nofun nofun nofun).trans ((hk1 .r12 (by simp)).trans h12)
  have hm' : Match env' storeS d2 := by
    have h0 := match_ofMachine (m := d2) (regions := [(Bp, 24)]) (vars := fun _ ↦ 0) (ret := 0)
      (sregions := [24]) (known := []) (labels := []) (bounds := [])
      (aliases := [(.bin .add .W64 (.reg .r9) (.reg .r12), 0, 0)])
      ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    · exact match_withAtoms (fun _ ↦ rfl) _ h0
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg d2 .r9 + reg d2 .r12 = Bp + BitVec.ofInt 64 0
      rw [hr9, hr12, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  obtain ⟨hmem3, hcx3, h123, hkeep3, hw0, hw1, hw2, hw3⟩ := postStep
  -- The new entry's value.
  have hvalE : F192.toE ⟨(z.get (AvxReg.xmm .mm4)).lane 64 0, (z.get (AvxReg.xmm .mm4)).lane 64 1,
      regs.get64 .r13⟩ = ProverAsm.Mle.interp (cur (2 * i)) (cur (2 * i + 1)) p := by
    rw [← regs_get_low, hval, toE_add, ProverAsm.Mle.interp, ProverAsm.Mle.mulE_eq]
    simp only [lo, hiF, ProverAsm.Mle.F192.toE_ofE]
    ring
  -- The step's effect, at either leaf.
  have step : ∀ st3 : MachineState, Match env' wPost.S0 st3.data →
      Base F buf pend len m1 st3.data ∧ reg st3.data .rax = ax ∧
      reg st3.data .r14 = BitVec.ofNat 64 half ∧ reg st3.data .r15 = BitVec.ofNat 64 (2 * half) ∧
      reg st3.data .rcx = BitVec.ofNat 64 (2 * (i + 1)) ∧ reg st3.data .r12 = BitVec.ofNat 64 (24 * (i + 1)) ∧
      st3.data.zmms.get (AvxReg.xmm .mm1) = d.zmms.get (AvxReg.xmm .mm1) ∧
      st3.data.zmms.get (AvxReg.xmm .mm2) = d.zmms.get (AvxReg.xmm .mm2) ∧
      st3.data.zmms.get (AvxReg.xmm .mm3) = d.zmms.get (AvxReg.xmm .mm3) ∧
      BufAt st3.data.dmem buf len (fun x ↦
        if x < i + 1 then ProverAsm.Mle.interp (cur (2 * x)) (cur (2 * x + 1)) p else cur x) := by
    intro st3 hm3
    have hk3 : ∀ r ∈ [Reg64.rax, .rsp, .rsi, .rdi, .r9, .r10, .r11, .r14, .r15], reg st3.data r = reg d r :=
      fun r hr ↦ by
        rw [reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hkeep3 hr]
        show reg d2 r = reg d r
        have h' : r ∈ [Reg64.rax, .rcx, .rsp, .rsi, .rdi, .r9, .r10, .r11, .r12, .r14, .r15] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
          tauto
        exact (hk2 r (by rintro rfl; simp at hr) (by rintro rfl; simp at hr)
          (by rintro rfl; simp at hr)).trans (hk1 r h')
    have hx : ∀ X, X ≠ .mm4 → X ≠ .mm5 → X ≠ .mm6 → X ≠ .mm7 → X ≠ .mm8 → X ≠ .mm9 → X ≠ .mm10 →
        wPost.S0.vreg X = some (mkLanes 8 (.vreg X)) →
        wPre.S2.vreg X = some (mkLanes 8 (.vreg X)) →
        st3.data.zmms.get (AvxReg.xmm X) = d.zmms.get (AvxReg.xmm X) :=
      fun X h1 h2 h3 h4 h5 h6 h7 hp3 hp1 ↦ by
        rw [xmm_of_atoms (fun _ ↦ rfl) hm3 hp3, hz2' X h1 h2 h3 h4 h5 h6 h7,
          xmm_of_atoms (fun _ ↦ rfl) hm1 hp1]
    have hs3 : SameOutside d2.dmem st3.data.dmem (InRange Bp 24) := fun q hq ↦
      hm3.get?_mem0 hwf' fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
        rw [hmem3] at hw
        obtain ⟨hr, hwn⟩ := storeWrites_in w hw
        rw [hr] at hb
        simp only [env', Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [Runtime.inRange_iff (by omega)]
        omega)
    have hd2' : d2.dmem = d.dmem := hd1
    refine ⟨⟨(hk3 .rsp (by simp)).trans B.rsp, (hk3 .rsi (by simp)).trans B.rsi,
      (hk3 .rdi (by simp)).trans B.rdi, (hk3 .r9 (by simp)).trans B.r9,
      by rw [hk3 .r10 (by simp)]; exact B.r10, by rw [hk3 .r11 (by simp)]; exact B.r11,
      (hx .mm0 nofun nofun nofun nofun nofun nofun nofun hw0 hv0).trans B.x0,
      hm3.df.trans (show d2.df = d.df from hm1.df) |>.trans B.df,
      fun q h ↦ hm3.kept hwf' q (by show (d2.dmem.get? q).isSome = true; rw [hd2']; exact B.kept q h),
      fun q hq ↦ ?_⟩,
      (hk3 .rax (by simp)).trans hax, (hk3 .r14 (by simp)).trans h14,
      (hk3 .r15 (by simp)).trans h15, ?_, ?_,
      hx .mm1 nofun nofun nofun nofun nofun nofun nofun hw1 hv1,
      hx .mm2 nofun nofun nofun nofun nofun nofun nofun hw2 hv2,
      hx .mm3 nofun nofun nofun nofun nofun nofun nofun hw3 hv3, fun x hx' ↦ ?_⟩
    · rw [hs3 q fun h ↦ hq (by
        rw [Runtime.inRange_iff (by omega)] at h ⊢
        rw [hBt] at h
        omega), hd2']
      exact B.same q hq
    · refine (hm3.regs _ _ hcx3).trans ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show BitVec.ofNat 64 2 + reg d2 .rcx = _
      rw [hk2 .rcx nofun nofun nofun, hk1 .rcx (by simp), hrcx, ← BitVec.ofNat_add]
      congr 1
      ring
    · refine (hm3.regs _ _ h123).trans ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show BitVec.ofNat 64 24 + reg d2 .r12 = _
      rw [hr12, ← BitVec.ofNat_add]
      congr 1
      ring
    · by_cases hxi : x = i
      · rw [hxi]
        simp only [show i < i + 1 from by omega, ite_true]
        show EAt st3.data.dmem Bp _
        have hw : ∀ o (v : Sym), o + 8 ≤ 24 → (∀ t < 8, findWrite 0 (o + t) storeWrites = some (v, t)) →
            WordAt st3.data.dmem (Bp + BitVec.ofNat 64 o) 8 (v.eval env').toNat :=
          fun o v ho hf ↦ wordAt_of_find (q := 0) hm3 rfl ho fun t ht ↦ by rw [hmem3]; exact hf t ht
        have e0 := hw 0 _ (by omega) fun t ht ↦ (storeWrites_find t ht).1
        have e1 := hw 8 _ (by omega) fun t ht ↦ (storeWrites_find t ht).2.1
        have e2 := hw 16 _ (by omega) fun t ht ↦ (storeWrites_find t ht).2.2
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e0
        rw [← hvalE]
        unfold EAt
        rw [EqEval.ofE_toE]
        refine ⟨?_, ?_, ?_⟩
        · convert e0 using 2
          show _ = lane64 (z.get512 .mm4) 0
          rw [← lane_get_xmm _ _ 0 (by decide)]
        · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
          convert e1 using 2
          show _ = lane64 (z.get512 .mm4) 1
          rw [← lane_get_xmm _ _ 1 (by decide)]
        · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]
          exact e2
      · have hagree : ∀ t < 24, st3.data.dmem.get? (buf + BitVec.ofNat 64 (24 * x) + BitVec.ofNat 64 t) =
            d.dmem.get? (buf + BitVec.ofNat 64 (24 * x) + BitVec.ofNat 64 t) := fun t ht ↦ by
          rw [hs3 _ fun h ↦ ?_, hd2']
          have ht' := toNat_add_of (a := buf) (i := 24 * x + t) (by omega)
          rw [addr_ofNat_add, Runtime.inRange_iff (by omega), hBt, ht'] at h
          rcases Nat.lt_or_gt_of_ne hxi with h' | h' <;> omega
        have := eAt_of_agree (hbuf x hx') hagree
        by_cases hlt : x < i
        · simpa only [hlt, show x < i + 1 from by omega, ite_true] using this
        · simpa only [hlt, show ¬ x < i + 1 from by omega, ite_false] using this
  refine walk_then hp wPost hwf'.toWFRo ⟨trivial, trivial, trivial⟩
    (by show _ = Host.addrOf (k + 95); rw [show k + 56 + 39 = k + 95 by omega]) hm'
    ⟨fun st3 h ↦ ?_, fun st3 h ↦ ?_, trivial⟩
  · -- `i + 1 < half`: the next entry.
    obtain ⟨hm3, hc3, hpc3⟩ := h
    obtain ⟨B3, hax3, h143, h153, hcx3', h123', hx13, hx23, hx33, hbuf3⟩ := step st3 hm3
    have hne : i + 1 ≠ half := fun he ↦ by
      have hc : (!(SBool.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.lit 2) (.reg .rcx))).eval env') = true :=
        hc3.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hc
      apply hc
      show reg d2 .r15 = BitVec.ofNat 64 2 + reg d2 .rcx
      rw [hk2 .r15 nofun nofun nofun, hk1 .r15 (by simp), h15, hk2 .rcx nofun nofun nofun,
        hk1 .rcx (by simp), hrcx, ← BitVec.ofNat_add, ← he]
      congr 1
      ring
    exact ih (i + 1) st3 (by omega) ⟨hpc3, B3, hax3, h143, h153, hcx3', h123', hx13.trans hx1,
      hx23.trans hx2, hx33.trans hx3, by omega, hhalf, hbuf3⟩
  · -- `i + 1 = half`: the pass done.
    obtain ⟨hm3, hc3, hpc3⟩ := h
    obtain ⟨B3, hax3, h143, -, -, -, -, -, -, hbuf3⟩ := step st3 hm3
    have he : i + 1 = half := by
      have hc : (!(SBool.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.lit 2) (.reg .rcx))).eval env') = false :=
        hc3.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Bool.not_eq_false',
        beq_iff_eq] at hc
      change reg d2 .r15 = BitVec.ofNat 64 2 + reg d2 .rcx at hc
      rw [hk2 .r15 nofun nofun nofun, hk1 .r15 (by simp), h15, hk2 .rcx nofun nofun nofun,
        hk1 .rcx (by simp), hrcx, ← BitVec.ofNat_add] at hc
      have := ofNat_inj (by omega) (by omega) hc
      omega
    refine cont st3 hpc3 B3 hax3 h143 fun x hx' ↦ ?_
    rw [ladderPass_eq, ← he]
    exact hbuf3 x hx'

end

end ProverX64V3Clmul.Mle.FoldLadder
