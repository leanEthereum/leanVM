module

public import ProverX64V3Clmul.Mle.FoldLadder.Pair

/-!
# `fold_ladder`'s run: the entry (x86-64)

`entry_spec`: from the entry (`wEntry`, region 0 the frame, region 1 the vector, region 2 the
reduction's table), the prologue stores the vector's and the result's addresses and the six pushed
registers (`Ctx`), and the run is at the first coordinate's `Head` with the table `cs`, or, with no
coordinate, at `End`.
-/

namespace ProverX64V3Clmul.Mle.FoldLadder

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.Field.MultilinearFoldLadder ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll wordAt16)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt load_eq_wordOf' spillWord)
open ProverAsm.FieldE (F192 pair)
open ProverAsm.Mle (Buf foldLadder ladderPass)

public section

theorem frame8 [Kraken.Labels] {m0 : MachineData} :
    stackBelow m0 80 + BitVec.ofInt 64 8 = rspOf m0 - 72#64 := by
  unfold stackBelow
  rw [show BitVec.ofInt 64 8 = 8#64 by decide]
  bv_omega

/-- The frame is apart from a range apart from the stack the call may use. -/
theorem Ctx.frame_apart [Kraken.Labels] {c : Call} (hT : c.S + 80 ≤ (rspOf c.m0).toNat)
    {a : BitVec 64} {n : Nat} (h : Apart a n (rspOf c.m0 - BitVec.ofNat 64 (c.S + 80)) (c.S + 88)) :
    Apart (stackBelow c.m0 80) 88 a n := by
  have hs := KeccakGkr.toNat_sub_of_le (r := rspOf c.m0) hT
  have hF := Calib.stackBelow_toNat (m0 := c.m0) (F := 80) (by omega)
  exact KeccakGkr.apart_symm (apart_sub h (by rw [hs, hF]; omega) (by rw [hs, hF]; omega))

variable [Host] {k : Nat} {c : Call}

/-- **The entry**: the frame's words stored; the first coordinate's head, or the end with no
coordinate. -/
theorem entry_spec (hp : Placed code k) (hdk : DfKept) (V : c.Pre) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ m1, Ctx c m1 ∧
      (Head k c m1 0 (curBuf c.cs) c.len st ∨ End k c m1 (curBuf c.cs) st)) ⟨c.m0, Host.addrOf k⟩ := by
  have hT := V.pre.1.1
  have htop := V.pre.1.2.1
  have hst80 : StackOk c.m0 80 := ProverX64V3Clmul.Runtime.StackOk.mono V.pre.1 (by omega)
  have hF := Calib.stackBelow_toNat (m0 := c.m0) (F := 80) (by omega)
  have hfw : c.fw.toNat = (rspOf c.m0).toNat - 64 :=
    KeccakGkr.toNat_sub_of_le (r := rspOf c.m0) (S := 64) (by omega)
  let env : Env := { Env.ofMachine c.m0 [(stackBelow c.m0 80, 88), (reg c.m0 .rsi, 24),
    (addrOf spillConst, 16)] with roRegions := [1, 2] }
  have hb0 : env.regions[0]? = some (stackBelow c.m0 80, 88) := rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hst80.2.2, Calib.frame_noWrap hst80⟩, ⟨V.hdr, V.hdrNW⟩,
      ⟨V.spill.1, V.spillNW⟩, trivial⟩ ?_
    intro q q' b b' n n' hq hne h1 h2
    have hq3 : q < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hq' : q' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hq0 : q = 0 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    subst hq0
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases (by omega : q' = 1 ∨ q' = 2) with rfl | rfl <;>
      simp only [env, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact Ctx.frame_apart (c := c) hT V.hdrStack
    · exact Ctx.frame_apart (c := c) hT V.spillStack
  have hm : Match env entryS c.m0 := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, trivial⟩
      trivial
    · show rspOf c.m0 = stackBelow c.m0 80 + BitVec.ofInt 64 80
      rw [show BitVec.ofInt 64 80 = BitVec.ofNat 64 80 from rfl, stackBelow, BitVec.sub_add_cancel]
    · show reg c.m0 .rsi = reg c.m0 .rsi + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · show ((BinOp.apply .and .W64 (env.base 2 + BitVec.ofInt 64 0) (BitVec.ofNat 64 15))).toNat < 1
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      rw [show (15 : Nat) % 2 ^ 64 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have := V.spillA
      show ((addrOf spillConst).toNat + (BitVec.ofInt 64 0).toNat) % 2 ^ 64 % 2 ^ 4 < 1
      rw [show (BitVec.ofInt 64 0).toNat = 0 from rfl, Nat.add_zero,
        Nat.mod_eq_of_lt (addrOf spillConst).isLt]
      omega
  refine Eventually.bind (walk_df hp hdk wEntry hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial) (by rw [Nat.add_zero]) hm)
    fun st1 ⟨lf, hlf, hh, hdf⟩ ↦ .done _ ?_
  -- The frame's words, memory the same elsewhere.
  have hC : ∀ S, EntryOk S → Match env S st1.data → Ctx c st1.data ∧ Frm c st1.data st1 := by
    intro S hS hm1
    obtain ⟨hsaved, h16, h24, hw, hrsp, hrsi⟩ := hS
    have hsame : SameOutside c.m0.dmem st1.data.dmem (InRange c.fw 64) := by
      intro a ha
      refine hm1.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ ha ?_
      obtain ⟨hr, h16', h80⟩ := hw w hw'
      rw [hr, hb0] at hbs
      cases hbs
      rw [Runtime.inRange_iff (by omega), hfw]
      rw [hF] at h1 h2
      omega
    have hkept : Kept c.m0.dmem st1.data.dmem := hm1.kept_ro hwf
    have hword : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 88 → (∀ j < 8, findWrite 0 (o + j) S.mem = some (v, j)) →
        KeccakF.WordAt st1.data.dmem (stackBelow c.m0 80 + BitVec.ofNat 64 o) (v.eval env) :=
      fun ho hf ↦ hm1.bytesAt_write hb0 ho hf
    refine ⟨⟨V, hsame, hkept, fun q hq ↦ ?_, ?_, hword (by decide) h24⟩, ⟨?_, ?_, by rw [hdf]; exact V.df,
      fun _ _ ↦ rfl, fun _ h ↦ h⟩⟩
    · have hq2 : q.2 + 8 ≤ 88 := by
        simp only [savedAt, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact hword hq2 (hsaved q hq)
    · have := hword (o := 16) (by decide) h16
      rwa [show (Sym.ptr 1 0).eval env = reg c.m0 .rsi from by
        show reg c.m0 .rsi + BitVec.ofInt 64 0 = _
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]] at this
    · show st1.data.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hrsp]
      exact frame8
    · refine (hm1.regs .rsi _ hrsi).trans ?_
      exact KeccakF.load_of_wordAt V.wlen
  have hlenE : env.load 1 16 8 = c.lenBV := KeccakF.load_of_wordAt V.wlen
  have hcond : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)).eval env =
      decide (c.ps.length = 0) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self]
    rw [show env.regs .rcx = BitVec.ofNat 64 c.ps.length from V.plen, ofNat_eq_zero (by
      have := V.ptsNW; omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl <;> obtain ⟨hm1, hc, hpc1⟩ := hh <;>
    simp only [CondsOk, AllOf, hcond, and_true, decide_eq_true_eq, decide_eq_false_iff_not] at hc
  · -- No coordinate: the end.
    obtain ⟨C, F⟩ := hC _ entry_ok.1 hm1
    refine ⟨st1.data, C, .inr ⟨F, hpc1, C.tab0, ?_⟩⟩
    rw [List.length_eq_zero_iff.mp hc]
    rfl
  · -- The first coordinate's head.
    obtain ⟨C, F⟩ := hC _ entry_ok.2 hm1
    obtain ⟨hrax, hrdi, hr9, hr10, hr11, hr14, l0, l1⟩ := entry30
    have hlo : env.load 2 0 8 = BitVec.ofNat 64 (spillWord % 2 ^ 64) := by
      rw [load_eq_wordOf']
      congr 1
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact (wordAt16 V.spill).1
    have hhi : env.load 2 8 8 = BitVec.ofNat 64 (spillWord / 2 ^ 64) := by
      rw [load_eq_wordOf']
      congr 1
      exact (wordAt16 V.spill).2
    have hbuf : env.load 1 8 8 = c.buf := KeccakF.load_of_wordAt V.wbuf
    refine ⟨st1.data, C, .inl ⟨⟨F, ?_, ?_, ?_, ?_, ?_⟩, hpc1, ?_, by omega, ?_, C.tab0, ?_⟩⟩
    · refine (hm1.regs .rdi _ hrdi).trans ?_
      simp only [rdiS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      show reg c.m0 .rdx + (reg c.m0 .rcx + reg c.m0 .rcx * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = _
      rw [V.plen, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
      congr 2
      ring
    · exact (hm1.regs .r9 _ hr9).trans hbuf
    · show (st1.data.regs.get64 .r10).toNat = _
      rw [hm1.regs .r10 _ hr10]
      simp only [r10S, Sym.eval, BinOp.apply, low_W64, ext_W64, hlenE]
      rw [evenDown_toNat, C.lenBV_eq, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt C.len_lt]
    · show (st1.data.regs.get64 .r11).toNat = _
      rw [hm1.regs .r11 _ hr11]
      simp only [r11S, Sym.eval, BinOp.apply, low_W64, ext_W64, hlenE]
      rw [evenDown_toNat, V.len]
    · rw [xmm_of_lanes hm1 l0 l1]
      simp only [Sym.eval]
      rw [hlo, hhi, EqEval.pair_spillWord]
    · refine (hm1.regs .rax _ hrax).trans ?_
      show reg c.m0 .rdx = reg c.m0 .rdx + BitVec.ofNat 64 (24 * 0)
      rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact (hm1.regs .r14 _ hr14).trans (hlenE.trans C.lenBV_eq)
    · exact ⟨by rw [List.drop_zero], le_rfl⟩

end

end ProverX64V3Clmul.Mle.FoldLadder
