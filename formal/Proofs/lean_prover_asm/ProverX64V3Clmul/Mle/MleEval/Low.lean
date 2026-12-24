module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.MleEval.Exec
public import ProverX64V3Clmul.Mle.FoldLadder.Inner
public import ProverAsm.Mle.Eval

/-!
# `mle_eval`'s `fold_low_k` loop (x86-64)

For one or two coordinates, `mle_eval` folds the table by the first coordinate `p`
(`fold_low_k`, inlined): entry `i < n` of the buffer is `interp_k(table[2i], table[2i + 1], p)`
(`ProverAsm.Mle.foldLowK`). From `L37` (192) with `i` entries written (`AtL37`), `wKPre` loads the
two words and their sum, the inlined `mul_base` (`kProg`, directives 199 to 223, `k_spec`)
multiplies the coordinate by the sum, and `wKPost` adds the low word and stores the entry
(`low_step`); `low_run` runs the loop to its end at 268. The loop's bounds check (to `L38`) never
fails: `2i` is below the table's even length.

Every state keeps `LowBase`: the registers the loop does not write, the coordinate and the
reduction's table in XMM6, XMM0 and XMM1, and memory: the head's (`m1`) but for the buffer's `n`
entries.
-/

namespace ProverX64V3Clmul.Mle.MleEval

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Field.MultilinearMleEval
open ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Mle.EqEval (EAt get_xmm regs_get_low lane_get_xmm load_of_wordAt' ofNat_toNat_eq)
open ProverX64V3Clmul.Mle.FillDbl (eAt_of_agree addr_ofNat_add wordAt_of_find)
open ProverX64V3Clmul.Pool.GPowers (reg_of_keepsAll)
open ProverX64V3Clmul.Mle.FoldLadder (match_withAtoms xmm_of_atoms cmp_eq_regs toNat_add_of ofNat_inj)

@[expose] public section

/-- What the loop keeps from `m1`, its head's first state: the registers it does not write, the
coordinate `a` in XMM6 and XMM0, the reduction's table in XMM1, the direction flag; memory but the
buffer's `n` entries. -/
structure LowBase [Kraken.Labels] (buf : BitVec 64) (n : Nat) (a : F192) (m1 d : MachineData) :
    Prop where
  regs : ∀ r ∈ [Reg64.rbx, .rcx, .rsi, .rsp, .rdi, .rbp, .r12, .r14, .r15], reg d r = reg m1 r
  x6 : d.zmms.get (AvxReg.xmm .mm6) = pair a.c0 a.c1
  x0 : d.zmms.get (AvxReg.xmm .mm0) = pair a.c2 0
  x1 : d.zmms.get (AvxReg.xmm .mm1) = gSpill
  df : d.df = false
  kept : Kept m1.dmem d.dmem
  same : SameOutside m1.dmem d.dmem (InRange buf (24 * n))

/-- At `L37` (192), `i < n` entries `vals` written. -/
structure AtL37 [Host] (k : Nat) (buf : BitVec 64) (n : Nat) (a : F192) (vals : Nat → E)
    (m1 : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 192)
  base : LowBase buf n a m1 st.data
  rax : reg st.data .rax = BitVec.ofNat 64 (2 * i)
  rdx : reg st.data .rdx = buf + BitVec.ofNat 64 (24 * i + 16)
  hi : i < n
  vals : ∀ x < i, EAt st.data.dmem (buf + BitVec.ofNat 64 (24 * x)) (vals x)

end

public section

/-- An XMM register whose low lane the executor knows: its high lane is zero. -/
theorem xmm_of_vreg1 [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} {X : RegMm}
    {s0 : Sym} (hm : Match env S d) (hv : S.vreg X = some [s0]) :
    d.zmms.get (AvxReg.xmm X) = pair (s0.eval env) 0 := by
  rw [get_xmm, hm.vregs X _ hv 0 (by decide), hm.vregs X _ hv 1 (by decide)]
  rfl

/-- A register a walk keeps. -/
theorem reg_of_keepsAll' {S : SState} {rs : List Reg64}
    (h : ProverX64V3Clmul.Pool.GPowers.keepsAll S rs = true) (r : Reg64) (hr : r ∈ rs) :
    S.reg r = some (.reg r) := by
  unfold ProverX64V3Clmul.Pool.GPowers.keepsAll at h
  simpa using List.all_eq_true.mp h r hr

/-- `F192`'s word of an `F64`. -/
theorem toE_ofK (x : BitVec 64) : F192.toE ⟨x, 0, 0⟩ = ofK (kOf x) := rfl

/-- **An entry of `fold_low_k`**: the product's words, the low word added to the first, are
`interp_k(lo, hi, p)`. -/
theorem interpK_words (p : E) (lo hi : K) (c0 c1 c2 : BitVec 64)
    (h : F192.toE ⟨c0, c1, c2⟩ = (ProverAsm.Mle.F192.ofE p).toE * ofK (kOf (lo.lane.toBitVec ^^^ hi.lane.toBitVec))) :
    F192.toE ⟨c0 ^^^ lo.lane.toBitVec, c1, c2⟩ = ProverAsm.Mle.interpK lo hi p := by
  have hadd : (⟨c0 ^^^ lo.lane.toBitVec, c1, c2⟩ : F192) = F192.add ⟨c0, c1, c2⟩ ⟨lo.lane.toBitVec, 0, 0⟩ := by
    simp [F192.add]
  rw [hadd, toE_add, h, toE_ofK, kOf_xor, kOf_lane, kOf_lane, ProverAsm.Mle.F192.toE_ofE,
    ProverAsm.Mle.interpK, ProverAsm.Mle.mulBase_eq]
  ring

end

public section

variable [Host] {k : Nat} {buf F tp : BitVec 64} {n : Nat} {p : E} {m1 : MachineData}

/-- **The loop**: from `L37` after `i < n` entries, the rest, to 268 with every entry written,
RCX the word at `F + 16` (the point, which `L41` passes on). The table's `2n` words `tab` at
`tp` (R12) and the frame's `168` bytes at `F` (RSP `F + 8`) are data memory apart from the
buffer. -/
theorem low_run (hp : Placed code k) {tab : Nat → K} {ptv : Nat}
    (hn : 0 < n) (hn63 : 2 * n < 2 ^ 63)
    (hbm : Mapped m1.dmem buf (24 * n)) (hbnw : NoWrap buf (24 * n))
    (htp : reg m1 .r12 = tp) (htm : ∀ j < 2 * n, WordAt m1.dmem (tp + BitVec.ofNat 64 (8 * j)) 8 (tab j).lane.toNat)
    (htnw : NoWrap tp (16 * n)) (htap : Apart tp (16 * n) buf (24 * n))
    (hrsp : reg m1 .rsp = F + 8#64) (hFm : Mapped m1.dmem F 168) (hFnw : NoWrap F 168)
    (hFap : Apart F 168 buf (24 * n)) (hpt : WordAt m1.dmem (F + 16#64) 8 ptv)
    (hrcx : reg m1 .rcx = BitVec.ofNat 64 (2 * n)) (hrsi : reg m1 .rsi = BitVec.ofNat 64 (2 * n))
    {R : MachineState → Prop}
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + 268) →
      (∀ r ∈ [Reg64.rbx, .rsi, .rsp, .rdi, .rbp, .r12, .r14, .r15], reg st.data r = reg m1 r) →
      reg st.data .rcx = BitVec.ofNat 64 ptv → st.data.df = false → Kept m1.dmem st.data.dmem →
      SameOutside m1.dmem st.data.dmem (InRange buf (24 * n)) →
      (∀ x < n, EAt st.data.dmem (buf + BitVec.ofNat 64 (24 * x))
        (ProverAsm.Mle.interpK (tab (2 * x)) (tab (2 * x + 1)) p)) →
      Eventually (step1 Host.exe) R st) :
    ∀ e i (st : MachineState), n - i = e →
      AtL37 k buf n (ProverAsm.Mle.F192.ofE p)
        (fun x ↦ ProverAsm.Mle.interpK (tab (2 * x)) (tab (2 * x + 1)) p) m1 i st →
      Eventually (step1 Host.exe) R st := by
  intro e
  induction e with
  | zero => intro i st h L; have := L.hi; omega
  | succ e ih =>
  intro i st he L
  obtain ⟨hpc, B, hax, hdx, hi, hvals⟩ := L
  set a := ProverAsm.Mle.F192.ofE p with hadef
  set d := st.data with hd
  have hbnw' : buf.toNat + 24 * n ≤ 2 ^ 64 := hbnw
  have htnw' : tp.toNat + 16 * n ≤ 2 ^ 64 := htnw
  have hFnw' : F.toNat + 168 ≤ 2 ^ 64 := hFnw
  have hreg : ∀ r ∈ [Reg64.rbx, .rcx, .rsi, .rsp, .rdi, .rbp, .r12, .r14, .r15], reg d r = reg m1 r :=
    B.regs
  -- The two words `table[2i]`, `table[2i + 1]`, as at the head: the table is apart from the buffer.
  set A := tp + BitVec.ofNat 64 (16 * i) with hA
  have hAt : A.toNat = tp.toNat + 16 * i := toNat_add_of (by omega)
  have hagT : ∀ j < 16, d.dmem.get? (A + BitVec.ofNat 64 j) = m1.dmem.get? (A + BitVec.ofNat 64 j) :=
    fun j hj ↦ B.same _ fun hin ↦ by
      have hap := htap
      unfold Apart at hap
      rw [Runtime.inRange_iff (by omega), toNat_add_of (by rw [hAt]; omega), hAt] at hin
      omega
  have hAm : Mapped d.dmem A 16 := fun j hj ↦ by
    rw [hagT j hj, hA, addr_ofNat_add]
    exact (htm (2 * i + j / 8) (by omega)).1 (j % 8) (by omega) |> fun h ↦ by
      rwa [addr_ofNat_add, show 8 * (2 * i + j / 8) + j % 8 = 16 * i + j by omega] at h
  let env : Env := { Env.ofMachine d [(A, 16)] (fun _ ↦ 0) 0 with roRegions := [0] }
  have hwf : env.WFRo := Env.wf_of_ro ⟨⟨hAm, by show A.toNat + 16 ≤ 2 ^ 64; omega⟩, trivial⟩
    fun q q' _ _ _ _ _ hne h1 h2 ↦ by
      have := (List.getElem?_eq_some_iff.mp h1).1
      have := (List.getElem?_eq_some_iff.mp h2).1
      simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at *
      omega
  have hm : Match env kPreS d := by
    have h0 := match_ofMachine_ro (m := d) (regions := [(A, 16)]) (vars := fun _ ↦ 0) (ret := 0)
      (ro := [0]) (sregions := [16]) (known := []) (labels := []) (bounds := [])
      (aliases := [(.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .rax) (.lit 8)), 0, 0)])
      ⟨rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩
    · exact match_withAtoms (fun _ ↦ rfl) _ h0
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg d .r12 + reg d .rax * BitVec.ofNat 64 8 = A + BitVec.ofInt 64 0
      rw [hreg .r12 (by simp), htp, hax, ← BitVec.ofNat_mul, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero, show 2 * i * 8 = 16 * i by ring]
  have hrcxN : reg d .rcx = BitVec.ofNat 64 (2 * n) := (hreg .rcx (by simp)).trans hrcx
  refine walk_then hp wKPre hwf ⟨trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' h ↦ ?_, fun st' h ↦ ?_, trivial⟩
  · -- `2i = 2n`: never.
    have hc := cmp_eq_regs h.2.1.1
    change reg d .rcx = reg d .rax at hc
    rw [hrcxN, hax] at hc
    have := ofNat_inj (by omega) (by omega) hc
    omega
  -- The operands: `lo` in R8, `lo ^ hi` in R9 and XMM2.
  obtain ⟨hm1, -, hpc1⟩ := h
  obtain ⟨hmem1, hr81, hr91, hkeep1, hv21, hv01, hv11, hv61, -⟩ := kPre_out
  have hd1 : st'.data.dmem = d.dmem := hm1.dmem_eq_ro hwf hmem1
  have hk1 : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r12, .r13, .r14, .r15],
      reg st'.data r = reg d r := fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm1.regs r v h) hkeep1 hr
  set lo := tab (2 * i) with hlodef
  set hiK := tab (2 * i + 1) with hhidef
  have hw : ∀ o (x : K), o + 8 ≤ 16 → WordAt m1.dmem (A + BitVec.ofNat 64 o) 8 x.lane.toNat →
      env.load 0 o 8 = x.lane.toBitVec := fun o x ho h ↦ by
    refine (load_of_wordAt' (env := env) (r := 0) (off := o) (h.of_agree fun t ht ↦ ?_)).trans ?_
    · rw [addr_ofNat_add]; exact hagT _ (by omega)
    · simp
  have hlo : env.load 0 0 8 = lo.lane.toBitVec := hw 0 lo (by omega) (by
    rw [hA, addr_ofNat_add, show 16 * i + 0 = 8 * (2 * i) by ring]; exact htm _ (by omega))
  have hhi : env.load 0 8 8 = hiK.lane.toBitVec := hw 8 hiK (by omega) (by
    rw [hA, addr_ofNat_add, show 16 * i + 8 = 8 * (2 * i + 1) by ring]; exact htm _ (by omega))
  obtain ⟨d1, pc1⟩ := st'
  simp only at hpc1 hd1 hk1 hm1
  have hpc1' : pc1 = Host.addrOf (k + 199) := hpc1
  subst hpc1'
  -- The product, on Kraken's semantics.
  have hkK : kProg.IsInfixAt Host.prog (k + 199) := by
    have := hp.1.slice' 199 25 (by have := code_len; omega)
    rwa [k_eq] at this
  have hlK : kProg.length = 25 := by decide
  refine eventually_trans _ _ _ _ (eventually_of_directives hkK
    (Q := Eventually (step1 Host.exe) R) ?_) fun _ h ↦ h
  rw [hlK, sizesFrom_eq_ofFn]
  refine k_spec _ d1 _ _ _ a (lo.lane.toBitVec ^^^ hiK.lane.toBitVec) ?_ ?_ ?_ ?_
    fun regs z sf hregs2 hz2 hval ↦ ?_
  · show d1.zmms.get (AvxReg.xmm .mm6) = _
    rw [xmm_of_atoms (fun _ ↦ rfl) hm1 hv61]; exact B.x6
  · show d1.zmms.get (AvxReg.xmm .mm0) = _
    rw [xmm_of_atoms (fun _ ↦ rfl) hm1 hv01]; exact B.x0
  · show d1.zmms.get (AvxReg.xmm .mm2) = _
    rw [xmm_of_vreg1 hm1 hv21]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show pair (env.load 0 8 8 ^^^ env.load 0 0 8) 0 = _
    rw [hlo, hhi, BitVec.xor_comm]
  · show d1.zmms.get (AvxReg.xmm .mm1) = _
    rw [xmm_of_atoms (fun _ ↦ rfl) hm1 hv11]; exact B.x1
  have hfold := foldl_sizesFrom hkK
  rw [hlK, sizesFrom_eq_ofFn] at hfold
  simp only [Kraken.Effects.All]
  rw [hfold]
  -- The store, from 224.
  set d2 : MachineData := { d1 with regs, zmms := z, status := sf } with hd2
  have hk2 : ∀ r, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → r ≠ .r13 → reg d2 r = reg d1 r :=
    fun r h1 h2 h3 h4 ↦ hregs2 r h1 h2 h3 h4
  have hz2' : ∀ X, X ≠ .mm2 → X ≠ .mm3 → X ≠ .mm4 → X ≠ .mm5 →
      d2.zmms.get (AvxReg.xmm X) = d1.zmms.get (AvxReg.xmm X) := fun X h1 h2 h3 h4 ↦ by
    show z.get (AvxReg.xmm X) = d1.zmms.get (AvxReg.xmm X)
    rw [get_xmm, get_xmm, hz2 X h1 h2 h3 h4]
  have hd2' : d2.dmem = d.dmem := hd1
  have hr2 : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r12, .r14, .r15],
      reg d2 r = reg d r := fun r hr ↦ by
    refine (hk2 r ?_ ?_ ?_ ?_).trans (hk1 r ?_) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢ <;>
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  set Bp := buf + BitVec.ofNat 64 (24 * i) with hBp
  have hBt : Bp.toNat = buf.toNat + 24 * i := toNat_add_of (by omega)
  have hBm : Mapped d2.dmem Bp 24 := fun j hj ↦ by
    rw [hd2', hBp, addr_ofNat_add]
    exact B.kept _ (hbm _ (by omega))
  have hagF : ∀ j < 168, d.dmem.get? (F + BitVec.ofNat 64 j) = m1.dmem.get? (F + BitVec.ofNat 64 j) :=
    fun j hj ↦ B.same _ fun hin ↦ by
      have hap := hFap
      unfold Apart at hap
      rw [Runtime.inRange_iff (by omega), toNat_add_of (by omega)] at hin
      omega
  have hFm2 : Mapped d2.dmem F 168 := fun j hj ↦ by
    rw [hd2']; exact B.kept _ (hFm j hj)
  let env' : Env := Env.ofMachine d2 [(Bp, 24), (F, 168)] (fun _ ↦ 0) 0
  have hwf' : env'.WF := by
    refine Env.wf_of ⟨⟨hBm, by show Bp.toNat + 24 ≤ 2 ^ 64; omega⟩, ⟨hFm2, hFnw⟩, trivial⟩
      (List.pairwise_pair.mpr ?_)
    show Apart Bp 24 F 168
    have hap := hFap
    unfold Apart at hap ⊢
    rw [hBt]
    omega
  have hm' : Match env' kPostS d2 := by
    have h0 := match_ofMachine (m := d2) (regions := [(Bp, 24), (F, 168)]) (vars := fun _ ↦ 0)
      (ret := 0) (sregions := [24, 168]) (known := [(.rsp, .ptr 1 8)]) (labels := []) (bounds := [])
      (aliases := [(.reg .rdx, 0, 16)]) ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · exact match_withAtoms (fun _ ↦ rfl) _ h0
    · show reg d2 .rsp = F + BitVec.ofInt 64 8
      rw [hr2 .rsp (by simp), hreg .rsp (by simp), hrsp]; rfl
    · show reg d2 .rdx = Bp + BitVec.ofInt 64 16
      rw [hr2 .rdx (by simp), hdx, hBp, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl,
        addr_ofNat_add]
  obtain ⟨hmem0, hmem1', hax3, hdx3, hkeep3, hcx3, hsp3, hsp30, hkeep3', hvv⟩ := kPost_out
  -- The new entry's value.
  have hr8 : reg d2 .r8 = lo.lane.toBitVec := by
    rw [hk2 .r8 nofun nofun nofun nofun, show reg d1 .r8 = _ from hm1.regs _ _ hr81]
    exact hlo
  have hvalE : F192.toE ⟨regs.get64 .r9 ^^^ reg d2 .r8, (z.get (AvxReg.xmm .mm3)).lane 64 1,
      regs.get64 .r13⟩ = ProverAsm.Mle.interpK lo hiK p := by
    rw [hr8]
    refine interpK_words p lo hiK _ _ _ ?_
    rw [← regs_get_low, ← regs_get_low]
    exact hval
  -- The step's effect, at either leaf.
  have step : ∀ (S' : SState) (st3 : MachineState), S' ∈ [wKPost.S0, wKPost.S1] →
      Match env' S' st3.data → S'.mem = kWrites →
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], S'.reg r = some (.reg r)) →
      S'.reg .rsp = some (.ptr 1 8) →
      (∀ r ∈ [Reg64.rbx, .rsp, .rbp, .r12, .r14, .r15], reg st3.data r = reg m1 r) ∧
      st3.data.zmms.get (AvxReg.xmm .mm6) = pair a.c0 a.c1 ∧
      st3.data.zmms.get (AvxReg.xmm .mm0) = pair a.c2 0 ∧
      st3.data.zmms.get (AvxReg.xmm .mm1) = gSpill ∧ st3.data.df = false ∧
      Kept m1.dmem st3.data.dmem ∧ SameOutside m1.dmem st3.data.dmem (InRange buf (24 * n)) ∧
      ∀ x < i + 1, EAt st3.data.dmem (buf + BitVec.ofNat 64 (24 * x))
        (ProverAsm.Mle.interpK (tab (2 * x)) (tab (2 * x + 1)) p) := by
    intro S' st3 hS' hm3 hmem3 hkeep3 hsp3
    obtain ⟨hv0, hv1, hv6⟩ := hvv S' hS'
    have hk3 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st3.data r = reg d2 r :=
      fun r hr ↦ hm3.regs _ _ (hkeep3 r hr)
    have hx : ∀ X, X ≠ .mm2 → X ≠ .mm3 → X ≠ .mm4 → X ≠ .mm5 →
        S'.vreg X = some (mkLanes 8 (.vreg X)) → wKPre.S1.vreg X = some (mkLanes 8 (.vreg X)) →
        st3.data.zmms.get (AvxReg.xmm X) = d.zmms.get (AvxReg.xmm X) :=
      fun X h1 h2 h3 h4 hp3 hp1 ↦ by
        rw [xmm_of_atoms (fun _ ↦ rfl) hm3 hp3, hz2' X h1 h2 h3 h4, xmm_of_atoms (fun _ ↦ rfl) hm1 hp1]
    have hs3 : SameOutside d2.dmem st3.data.dmem (InRange Bp 24) := fun q hq ↦
      hm3.get?_mem0 hwf' fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hq (by
        rw [hmem3] at hw
        obtain ⟨hr, hwn⟩ := kWrites_in w hw
        rw [hr] at hb
        simp only [env', Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [Runtime.inRange_iff (by omega)]
        omega)
    refine ⟨fun r hr ↦ ?_, (hx .mm6 nofun nofun nofun nofun hv6 hv61).trans B.x6,
      (hx .mm0 nofun nofun nofun nofun hv0 hv01).trans B.x0,
      (hx .mm1 nofun nofun nofun nofun hv1 hv11).trans B.x1,
      hm3.df.trans (show d2.df = d.df from hm1.df) |>.trans B.df,
      fun q h ↦ hm3.kept hwf' q (by show (d2.dmem.get? q).isSome = true; rw [hd2']; exact B.kept q h),
      fun q hq ↦ ?_, fun x hx' ↦ ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ((hk3 .rbx (by simp)).trans (hr2 .rbx (by simp))).trans (hreg .rbx (by simp))
      · exact ((hm3.regs _ _ hsp3).trans (by
          show F + BitVec.ofInt 64 8 = reg m1 .rsp
          rw [hrsp]; rfl))
      · exact ((hk3 .rbp (by simp)).trans (hr2 .rbp (by simp))).trans (hreg .rbp (by simp))
      · exact ((hk3 .r12 (by simp)).trans (hr2 .r12 (by simp))).trans (hreg .r12 (by simp))
      · exact ((hk3 .r14 (by simp)).trans (hr2 .r14 (by simp))).trans (hreg .r14 (by simp))
      · exact ((hk3 .r15 (by simp)).trans (hr2 .r15 (by simp))).trans (hreg .r15 (by simp))
    · rw [hs3 q fun h ↦ hq (by
        rw [Runtime.inRange_iff (by omega)] at h ⊢
        rw [hBt] at h
        omega), hd2']
      exact B.same q hq
    · by_cases hxi : x = i
      · subst hxi
        show EAt st3.data.dmem Bp _
        have hw : ∀ o (v : Sym), o + 8 ≤ 24 → (∀ t < 8, findWrite 0 (o + t) kWrites = some (v, t)) →
            WordAt st3.data.dmem (Bp + BitVec.ofNat 64 o) 8 (v.eval env').toNat :=
          fun o v ho hf ↦ wordAt_of_find (q := 0) hm3 rfl ho fun t ht ↦ by rw [hmem3]; exact hf t ht
        have e0 := hw 0 _ (by omega) fun t ht ↦ (kWrites_find t ht).1
        have e1 := hw 8 _ (by omega) fun t ht ↦ (kWrites_find t ht).2.1
        have e2 := hw 16 _ (by omega) fun t ht ↦ (kWrites_find t ht).2.2
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e0
        rw [← hvalE]
        unfold EAt
        rw [EqEval.ofE_toE]
        refine ⟨?_, ?_, ?_⟩
        · convert e0 using 2
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
          rfl
        · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl]
          convert e1 using 2
          show _ = lane64 (z.get512 .mm3) 1
          rw [← lane_get_xmm _ _ 1 (by decide)]
        · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]
          exact e2
      · have hagree : ∀ t < 24, st3.data.dmem.get? (buf + BitVec.ofNat 64 (24 * x) + BitVec.ofNat 64 t) =
            d.dmem.get? (buf + BitVec.ofNat 64 (24 * x) + BitVec.ofNat 64 t) := fun t ht ↦ by
          rw [hs3 _ fun h ↦ ?_, hd2']
          have ht' := toNat_add_of (a := buf) (i := 24 * x + t) (by omega)
          rw [addr_ofNat_add, Runtime.inRange_iff (by omega), hBt, ht'] at h
          rcases Nat.lt_or_gt_of_ne hxi with h' | h' <;> omega
        exact eAt_of_agree (hvals x (by omega)) hagree
  have hrsiE : reg d2 .rsi = BitVec.ofNat 64 (2 * n) :=
    (hr2 .rsi (by simp)).trans ((hreg .rsi (by simp)).trans hrsi)
  have hraxE : reg d2 .rax = BitVec.ofNat 64 (2 * i) := (hr2 .rax (by simp)).trans hax
  refine walk_then hp wKPost hwf'.toWFRo ⟨trivial, trivial, trivial⟩
    (by show _ = Host.addrOf (k + 224); rw [show k + 199 + 25 = k + 224 by omega]) hm'
    ⟨fun st3 h ↦ ?_, fun st3 h ↦ ?_, trivial⟩
  · -- `i + 1 < n`: the next entry.
    obtain ⟨hm3, hc3, hpc3⟩ := h
    obtain ⟨hr3, hx63, hx03, hx13, hdf3, hkept3, hsame3, hvals3⟩ := step _ st3 (by simp) hm3 hmem0
      (fun r hr ↦ reg_of_keepsAll' hkeep3 r (by simp at hr ⊢; tauto)) hsp30
    have hne : i + 1 ≠ n := fun he ↦ by
      have hc : (!(SBool.cmp .eq .W64 (.reg .rsi) (.bin .add .W64 (.lit 2) (.reg .rax))).eval env') = true :=
        hc3.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hc
      apply hc
      show reg d2 .rsi = BitVec.ofNat 64 2 + reg d2 .rax
      rw [hrsiE, hraxE, ← BitVec.ofNat_add, ← he]
      congr 1
      ring
    refine ih (i + 1) st3 (by omega) ⟨hpc3, ⟨fun r hr ↦ ?_, hx63, hx03, hx13, hdf3, hkept3, hsame3⟩,
      ?_, ?_, by omega, hvals3⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hr3 .rbx (by simp)
      · exact (hm3.regs _ _ (reg_of_keepsAll' hkeep3 .rcx (by simp))).trans
          ((hr2 .rcx (by simp)).trans (hreg .rcx (by simp)))
      · exact (hm3.regs _ _ (reg_of_keepsAll' hkeep3 .rsi (by simp))).trans
          ((hr2 .rsi (by simp)).trans (hreg .rsi (by simp)))
      · exact hr3 .rsp (by simp)
      · exact (hm3.regs _ _ (reg_of_keepsAll' hkeep3 .rdi (by simp))).trans
          ((hr2 .rdi (by simp)).trans (hreg .rdi (by simp)))
      · exact hr3 .rbp (by simp)
      · exact hr3 .r12 (by simp)
      · exact hr3 .r14 (by simp)
      · exact hr3 .r15 (by simp)
    · refine (hm3.regs _ _ hax3).trans ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show BitVec.ofNat 64 2 + reg d2 .rax = _
      rw [hraxE, ← BitVec.ofNat_add]
      congr 1
      ring
    · refine (hm3.regs _ _ hdx3).trans ?_
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      show BitVec.ofNat 64 24 + reg d2 .rdx = _
      rw [hr2 .rdx (by simp), hdx, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 * i + 16 + 24 = 24 * (i + 1) + 16 by ring]
  · -- `i + 1 = n`: the loop's end.
    obtain ⟨hm3, hc3, hpc3⟩ := h
    obtain ⟨hr3, -, -, -, hdf3, hkept3, hsame3, hvals3⟩ := step _ st3 (by simp) hm3 hmem1'
      (fun r hr ↦ reg_of_keepsAll' hkeep3' r (by simp at hr ⊢; tauto)) hsp3
    have he : i + 1 = n := by
      have hc : (!(SBool.cmp .eq .W64 (.reg .rsi) (.bin .add .W64 (.lit 2) (.reg .rax))).eval env') = false :=
        hc3.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, Bool.not_eq_false',
        beq_iff_eq] at hc
      change reg d2 .rsi = BitVec.ofNat 64 2 + reg d2 .rax at hc
      rw [hrsiE, hraxE, ← BitVec.ofNat_add] at hc
      have := ofNat_inj (by omega) (by omega) hc
      omega
    refine cont st3 hpc3 (fun r hr ↦ ?_) ?_ hdf3 hkept3 hsame3 (fun x hx' ↦ hvals3 x (by omega))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hr3 .rbx (by simp)
      · exact (hm3.regs _ _ (reg_of_keepsAll' hkeep3' .rsi (by simp))).trans
          ((hr2 .rsi (by simp)).trans (hreg .rsi (by simp)))
      · exact hr3 .rsp (by simp)
      · exact (hm3.regs _ _ (reg_of_keepsAll' hkeep3' .rdi (by simp))).trans
          ((hr2 .rdi (by simp)).trans (hreg .rdi (by simp)))
      · exact hr3 .rbp (by simp)
      · exact hr3 .r12 (by simp)
      · exact hr3 .r14 (by simp)
      · exact hr3 .r15 (by simp)
    · refine (hm3.regs _ _ hcx3).trans ?_
      show env'.load 1 16 8 = _
      refine load_of_wordAt' (hpt.of_agree fun t ht ↦ ?_)
      show d2.dmem.get? _ = _
      rw [hd2', show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_ofNat_add]
      exact hagF _ (by omega)

end

end ProverX64V3Clmul.Mle.MleEval
