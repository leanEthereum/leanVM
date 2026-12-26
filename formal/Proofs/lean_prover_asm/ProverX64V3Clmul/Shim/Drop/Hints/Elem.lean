module

public import ProverX64V3Clmul.Shim.Drop.Hints.Bucket

/-!
# The hint map's drop: an `RHint`

The drop of the `j`th `RHint` of the `t`th full bucket, from `b13` to `b12`, and the loop over a
bucket's `RHint`s:

- `jt_target`: the jump through `.LJTI11_0` goes to the tag's target (`hintsJtTargets`);
- `elem_b13`: the jump, then `b10` (`Print`: the `String` at byte `8`), `b14` (`AllocArm`,
  `WitnessStack`, `WitnessHeap`: the `Vec` or `String` at `16`) with `b15`, or straight to `b12`;
  `b11` frees the buffer when its capacity is not zero. The blocks given back: `rhintBlocks`;
- `elem_b12`: the next `RHint`, or the bucket's end (`b17`);
- `elems`: all the bucket's `RHint`s, by induction on those left.
-/

namespace ProverX64V3Clmul.Shim.Drop.Hints

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End ProverX64V3Clmul.Isa.IsaRHintHashMap

public section

/-- The jump table's targets, by class of tag. -/
theorem jt_label {j : Nat} (hj : j < 16) :
    hintsJtTargets[j]'(by simp [hintsJtTargets]; omega) =
      if j = 15 then label_8 else if j = 4 ∨ j = 6 ∨ j = 7 then label_9 else label_11 := by
  interval_cases j <;> rfl

/-- An `RHint`'s blocks, by its tag `w`. -/
theorem rhintBlocks_eq (d : DataMem) (e : BitVec 64) :
    rhintBlocks d e =
      if wordOf d e 4 = 15 then vecBlock 1 (fieldOf d e 1) (fieldOf d e 2)
      else if wordOf d e 4 = 4 then vecBlock 4 (fieldOf d e 2) (fieldOf d e 3)
      else if wordOf d e 4 = 6 ∨ wordOf d e 4 = 7 then vecBlock 1 (fieldOf d e 2) (fieldOf d e 3)
      else [] := by
  unfold rhintBlocks
  split <;> simp_all

/-- An element one further on. -/
theorem elem_succ (p : BitVec 64) (j : Nat) :
    BitVec.ofNat 64 40 + (p + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 16) =
      p + BitVec.ofNat 64 (40 * (j + 1)) + BitVec.ofNat 64 16 := by
  rw [show 40 * (j + 1) = 40 * j + 40 by omega, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (40 * j) = x
  bv_omega

/-- A count one less, its word. -/
theorem sub1_word {x : BitVec 64} {n : Nat} (hx : x.toNat = n) (h1 : 1 ≤ n) :
    (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)).toNat = n - 1 ∧
      CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
        decide (n = 1) := by
  have hn : n < 2 ^ 64 := hx ▸ x.isLt
  obtain rfl : x = BitVec.ofNat 64 n := by rw [← hx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨sub1_toNat h1 hn, sub1_eq0 h1 hn⟩

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {h : BitVec 64}
  {m0 mp : MachineData} {st : MachineState} {t g B : Nat}

/-- `El` at a state with the same callee-saved registers and frame words. -/
theorem El.keep {j : Nat} {st' : MachineState} (L : El m0 h t g B j st)
    (hr : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], st'.data.regs.get64 r = st.data.regs.get64 r)
    (hw : ∀ off ∈ [8, 16, 24, 32, 40], wordOf st'.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf st.data.dmem (fb m0 + BitVec.ofNat 64 off) 8) : El m0 h t g B j st' where
  toBk := L.toBk.keep (fun r hr' ↦ hr r (reg_sub (by decide) hr')) hw
  hj := L.hj
  r14 := (hr _ (by simp)).trans L.r14
  r12 := by rw [hr _ (by simp)]; exact L.r12

/-- `El` after a block with the given registers' symbolic values kept and no write. -/
theorem El.keep_run {j : Nat} {st' : MachineState} {env : Env} {S0 S' : SState} (L : El m0 h t g B j st)
    (hm : Match env S0 st.data) (hm' : Match env S' st'.data)
    (hk : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp], S'.reg r = S0.reg r ∧ (S0.reg r).isSome = true)
    (hw : ∀ off ∈ [8, 16, 24, 32, 40], wordOf st'.data.dmem (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf st.data.dmem (fb m0 + BitVec.ofNat 64 off) 8) : El m0 h t g B j st' :=
  L.keep (fun r hr ↦ reg_kept hm hm' (hk r hr).1 (hk r hr).2) hw

section
variable (C : Cx k rt S Sf σ h m0 mp)
include C

/-- **The jump table's target**: at an `RHint` `e` whose tag is `w`, the jump's address is `w`'s
target. -/
theorem Cx.jt_target {d : List Blk} (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st)
    {e : BitVec 64} {ret : BitVec 64} {w : Nat} (hw : w < 16) (htag : wordOf st.data.dmem e 4 = w) :
    Int64.ofBitVec (jtTarget.eval (E m0 st.data [(e, 40), (jtA, 64), got] ret)) =
      Kraken.label! (hintsJtTargets[w]'(by simp [hintsJtTargets]; omega)) := by
  obtain ⟨-, -, hjt⟩ := C.jt
  obtain ⟨v, hbytes, hv⟩ := hjt w hw
  have hidx : ((Sym.bin .mul .W64 (.load 1 0 4) (.lit 4)).eval (E m0 st.data [(e, 40), (jtA, 64), got] ret)).toNat =
      4 * w := by
    show (BinOp.apply .mul .W64 ((E m0 st.data [(e, 40), (jtA, 64), got] ret).load 1 0 4) (BitVec.ofNat 64 4)).toNat = _
    rw [load_rest (r := 0) rfl, BitVec.add_zero, htag]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  -- The four bytes at the table's entry are `v`'s, as at the entry.
  have hword : wordOf st.data.dmem (jtA + BitVec.ofNat 64 (4 * w)) 4 = v.toNat := by
    have hw' := wordAt_of_digits (d := m0.dmem) (a := jtA + BitVec.ofNat 64 (4 * w)) (n := 4)
      (v := v.toNat) (by simpa using v.isLt) fun i hi ↦
        (hbytes i (by simpa using hi)).trans (by
          simp only [List.getElem_map, List.getElem_range, Option.some.injEq]
          apply UInt8.toNat.inj
          simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
          omega)
    rw [← hw'.2]
    exact T.wordOf_obj C.V C.P (o := (jtA, 64)) (by simp [objs])
      (within_add (C.V.obj (jtA, 64) (by simp [objs])).2.1 (by omega) (by decide))
  have hload : (Sym.loadx 2 0 (.bin .mul .W64 (.load 1 0 4) (.lit 4)) 4).eval
      (E m0 st.data [(e, 40), (jtA, 64), got] ret) = BitVec.ofNat 64 v.toNat := by
    show (E m0 st.data [(e, 40), (jtA, 64), got] ret).load 2 (0 + _) 4 = _
    rw [hidx, load_rest (r := 1) rfl, Nat.zero_add]
    exact congrArg _ hword
  show Int64.ofBitVec (BinOp.apply .add .W64 ((E m0 st.data [(e, 40), (jtA, 64), got] ret).base 2 + BitVec.ofInt 64 0)
    (UnOp.apply (.sext .W32) .W64 _)) = _
  rw [hload]
  simp only [BinOp.apply, UnOp.apply, low, ext]
  have hsx : ((BitVec.ofNat 64 v.toNat).setWidth 32).signExtend 64 = v.signExtend 64 := by
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp
  rw [BitVec.setWidth_eq, hsx]
  show Int64.ofBitVec (jtA + BitVec.ofInt 64 0 + v.signExtend 64) = _
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hv]
  rfl

end

/-! ## An `RHint` -/

section
variable (C : Cx k rt S Sf σ h m0 mp)
include C

/-- The return address of `b11`'s call. -/
abbrev r11 : BitVec 64 := (Host.addrOf (k + b11Offset + b11.length)).toBitVec

/-- The environment at an `RHint`. -/
abbrev rhE (m : MachineData) (e : BitVec 64) : Env := E m0 m [(e, 40), (jtA, 64), got] (r11 (k := k))

/-- **An `RHint`'s environment**: well formed, and `rhS` matches at any state of the run with R14
sixteen bytes into it and R15 the jump table. -/
theorem Cx.rh_env {t j j' : Nat} (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp
      (pre m0 h t ++ ups (rbk m0 h t) j') st) (ht : t < itm m0 h) (hj : j < vlen m0 h t)
    (hj' : j' ≤ vlen m0 h t)
    (h14 : st.data.regs.get64 .r14 = elem m0 h t j + BitVec.ofNat 64 16)
    (h15 : st.data.regs.get64 .r15 = jtA) :
    (rhE (k := k) (m0 := m0) st.data (elem m0 h t j)).WF ∧
      Match (rhE (k := k) (m0 := m0) st.data (elem m0 h t j)) rhS st.data := by
  refine ⟨wf3 (C.frmOk T) (C.elArea T ht hj ((C.vec_blk ht (by omega)).2.2 j' hj')) (C.jtArea T) (C.gotArea T) (apart_symm (C.jt_el ht hj))
    (C.el_got ht hj) C.jt_got, m_rh T.rsp _ h14 h15 ?_ fun _ hi ↦ C.got_byte T hi⟩
  have := C.el_word T ht hj hj' (off := 0) (n := 4) (by decide) (by decide)
  rw [BitVec.add_zero] at this
  rw [this]
  exact (C.vec ht).2 j hj

omit C in
/-- The frame words of a block that writes nothing. -/
theorem words_nil {S' : SState} (hmem : S'.mem = []) {d d' : DataMem}
    (hfw : ∀ off, off + 8 ≤ hF.P + 16 → (∀ w ∈ S'.mem, w.r = 0 ∧ (w.off + w.n ≤ off ∨ off + 8 ≤ w.off)) →
      wordOf d' (fb m0 + BitVec.ofNat 64 off) 8 = wordOf d (fb m0 + BitVec.ofNat 64 off) 8) :
    ∀ off ∈ [8, 16, 24, 32, 40], wordOf d' (fb m0 + BitVec.ofNat 64 off) 8 =
      wordOf d (fb m0 + BitVec.ofNat 64 off) 8 := fun off hoff ↦
  hfw off (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide) (by rw [hmem]; simp)

omit [Host] C in
/-- The blocks given back with the `j`th `RHint`. -/
theorem pfx_rh {t j : Nat} {b : Blk} (hb : rbk m0 h t j = [b]) :
    pre m0 h t ++ ups (rbk m0 h t) j ++ [b] = pre m0 h t ++ ups (rbk m0 h t) (j + 1) := by
  rw [ups_succ, hb, List.append_assoc]

omit [Host] C in
theorem pfx_nil {t j : Nat} (h0 : rbk m0 h t j = []) :
    pre m0 h t ++ ups (rbk m0 h t) (j + 1) = pre m0 h t ++ ups (rbk m0 h t) j := by
  rw [ups_succ, h0, List.append_nil]

/-- **`b11`**: the call of `free` on the `RHint`'s buffer `b`, its only block; then `b12`. -/
theorem Cx.rh_free {t j : Nat} (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp
      (pre m0 h t ++ ups (rbk m0 h t) j) st) (L : El m0 h t g B j st) {S0 S' : SState} {b : Blk}
    {m : MachineData} (hdm : st.data.dmem = m.dmem)
    (hwf : (rhE (k := k) (m0 := m0) m (elem m0 h t j)).WF)
    (hm : Match (rhE (k := k) (m0 := m0) m (elem m0 h t j)) S0 st.data)
    (hx : exec b11 S0 = some (S', .call "free")) (hmem : S'.mem = [⟨0, 0, 8, .retAddr⟩])
    (hrsp : S'.reg .rsp = some (.ptr 0 0)) (hkeep : keeps S0 S' = true) {o : Nat}
    (hrdi : S'.reg .rdi = some (.load 1 o 8)) (ho : o + 8 ≤ 40)
    (hb1 : b.1 = BitVec.ofNat 64 (wordOf m0.dmem (elem m0 h t j + BitVec.ofNat 64 o) 8))
    (hrb : rbk m0 h t j = [b]) (hpc : st.pc = Host.addrOf (k + b11Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp (pre m0 h t ++ ups (rbk m0 h t) (j + 1)) st' →
      El m0 h t g B j st' → st'.pc = Host.addrOf (k + b12Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hd : st.data.dmem = (rhE (k := k) (m0 := m0) m (elem m0 h t j)).mem0 := hdm
  have hp : pre m0 h t ++ ups (rbk m0 h t) j ++ b :: [] <+: hintsBlocks m0.dmem h := by
    rw [pfx_rh hrb]
    exact C.pfx_elem L.ht L.hj
  refine T.call C.V C.P C.hdk C.hSf C.hfree (b11_in_code.trans C.hp.1 (List.cons_ne_nil _ _)) hx hwf rfl hm
    hd rfl hmem hrsp hkeep hrdi ?_ hpc hp fun st3 T3 hpc3 hsv hloc ↦ ?_
  · show (rhE (k := k) (m0 := m0) m (elem m0 h t j)).load 1 o 8 = _
    rw [load_rest (r := 0) rfl, ← hdm, C.el_word T L.ht L.hj L.hj.le ho (by decide), hb1]
  · rw [pfx_rh hrb] at T3
    refine cont st3 T3 (L.keep (fun r hr ↦ hsv r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)) fun off hoff ↦ C.loc_word hloc (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; omega) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff; omega)) ?_
    rw [hpc3, Nat.add_assoc, b11_next]

/-- A field of the `j`th `RHint`, loaded in its environment. -/
theorem Cx.rh_load {t j j' : Nat} (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp
      (pre m0 h t ++ ups (rbk m0 h t) j') st) (L : El m0 h t g B j st) (hj' : j' ≤ vlen m0 h t)
    {f : Nat} (hf : f < 5) :
    (rhE (k := k) (m0 := m0) st.data (elem m0 h t j)).load 1 (8 * f) 8 =
      BitVec.ofNat 64 (fieldOf m0.dmem (elem m0 h t j) f) := by
  rw [load_rest (r := 0) rfl, C.el_word T L.ht L.hj hj' (by omega) (by decide)]
  rfl

/-- **`b13` and the `RHint`'s arm**: the jump on its tag; its buffer, if it owns one, freed; then
`b12`. -/
theorem Cx.elem_b13 {j : Nat} (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp
      (pre m0 h t ++ ups (rbk m0 h t) j) st) (L : El m0 h t g B j st)
    (hpc : st.pc = Host.addrOf (k + b13Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp (pre m0 h t ++ ups (rbk m0 h t) (j + 1)) st' →
      El m0 h t g B j st' → st'.pc = Host.addrOf (k + b12Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hjv := L.hj.le
  obtain ⟨hwf, hm⟩ := C.rh_env T L.ht L.hj hjv L.r14 L.scan.r15
  have hw16 := (C.vec L.ht).2 j L.hj
  have htag : wordOf st.data.dmem (elem m0 h t j) 4 = wordOf m0.dmem (elem m0 h t j) 4 := by
    have := C.el_word T L.ht L.hj hjv (off := 0) (n := 4) (by decide) (by decide)
    simpa only [BitVec.add_zero] using this
  -- `b13` up to the jump.
  refine C.run T ((List.dropLast_prefix _).trans b13_in_code) b13_ne (q13_exit ▸ q13.run)
    (fun _ h ↦ by cases h) hwf hm (by rw [q13_mem]; simp) ⟨q13_regs.2.1.trans (by decide), by decide⟩ hpc
    fun st1 T1 hm1 _ hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  have hj1 : [⸨dir| jmp *%rax⸩].IsInfixAt Host.prog (k + (b13Offset + b13.dropLast.length)) := by
    rw [← b13_last]
    exact (infix_drop b13_in_code _).trans C.hp.1 (by rw [b13_last]; simp)
  rw [Nat.add_assoc] at hpc1
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1
  subst hpc1
  refine Eventually.bind (stepJmpVal_ok (p := []) hj1 hwf.toWFRo hm1 q13_jmp) fun st2 ⟨hm2, hpc2⟩ ↦ ?_
  rw [C.jt_target T hw16 htag, jt_label hw16] at hpc2
  -- The state at the arm: as at `b13`.
  have hdm2 : st2.data.dmem = st.data.dmem := hm2.dmem_eq hwf q13_mem
  have T2 : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp (pre m0 h t ++ ups (rbk m0 h t) j) st2 :=
    T.keep (reg_kept hm hm2 (q13_regs.2.1.trans (by decide)) (by decide)) hdm2 (hm2.df.trans hm.df.symm)
  have L2 : El m0 h t g B j st2 := L.keep_run hm hm2
    (fun r hr ↦ ⟨q13_regs.2.2 r (reg_sub (by decide) hr), by revert r; decide⟩)
    (fun off _ ↦ by rw [hdm2])
  obtain ⟨hwf2, hm2'⟩ := C.rh_env T2 L.ht L.hj hjv L2.r14 L2.scan.r15
  have hrb := rhintBlocks_eq m0.dmem (elem m0 h t j)
  have hld := fun {f : Nat} (hf : f < 5) ↦ C.rh_load T2 L2 hjv hf
  by_cases h15 : wordOf m0.dmem (elem m0 h t j) 4 = 15
  · -- `Print`: its `String` at byte `8`.
    simp only [h15, ↓reduceIte, C.lbl label_8_at, label_8_eq] at hpc2 hrb
    refine C.run T2 b10_in_code (List.cons_ne_nil _ _) (q10_exit ▸ q10.run) (fun _ h ↦ by cases h) hwf2 hm2'
      (by rw [q10_mem]; simp) ⟨(q10_14_regs .rsp (by simp)).1, by decide⟩ hpc2 fun st3 T3 hm3 hfw3 hpc3 ↦ ?_
    have L3 : El m0 h t g B j st3 := L2.keep_run hm2' hm3
      (fun r hr ↦ ⟨(q10_14_regs r (reg_sub (by decide) hr)).1, by revert r; decide⟩) (words_nil q10_mem hfw3)
    have hc : (SBool.cmp .eq .W64 (.load 1 8 8) (.lit 0)).eval (rhE (k := k) (m0 := m0) st2.data (elem m0 h t j)) =
        decide (fieldOf m0.dmem (elem m0 h t j) 1 = 0) := by
      simp only [SBool.eval, Sym.eval]
      rw [hld (f := 1) (by decide), eq0, toNat_field]
    simp only [PcOk, hc] at hpc3
    by_cases hc0 : fieldOf m0.dmem (elem m0 h t j) 1 = 0
    · simp only [hc0, decide_true, ↓reduceIte, C.lbl label_11_at, label_11_eq] at hpc3
      have h0 : rbk m0 h t j = [] := by
        show rhintBlocks m0.dmem (elem m0 h t j) = _
        rw [hrb]; simp [vecBlock, hc0]
      exact cont st3 (by rw [pfx_nil h0]; exact T3) L3 hpc3
    · simp only [hc0, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b10_next] at hpc3
      exact C.rh_free (b := (BitVec.ofNat 64 (fieldOf m0.dmem (elem m0 h t j) 2),
          fieldOf m0.dmem (elem m0 h t j) 1)) T3 L3 (hm3.dmem_eq hwf2 q10_mem) hwf2 hm3 (q11a_exit ▸ q11a.run) q11a_mem
        q11a_regs.1 q11a_keeps q11a_regs.2 (by decide) rfl (by show rhintBlocks m0.dmem (elem m0 h t j) = _; rw [hrb]; simp [vecBlock, hc0])
        hpc3 cont
  by_cases h467 : wordOf m0.dmem (elem m0 h t j) 4 = 4 ∨ wordOf m0.dmem (elem m0 h t j) 4 = 6 ∨
      wordOf m0.dmem (elem m0 h t j) 4 = 7
  · -- `AllocArm`, `WitnessStack`, `WitnessHeap`: the `Vec` or `String` at byte `16`.
    simp only [h15, h467, ↓reduceIte, C.lbl label_9_at, label_9_eq] at hpc2
    refine C.run T2 b14_in_code (List.cons_ne_nil _ _) (q14_exit ▸ q14.run) (fun _ h ↦ by cases h) hwf2 hm2'
      (by rw [q14_mem]; simp) ⟨(q10_14_regs .rsp (by simp)).2, by decide⟩ hpc2 fun st3 T3 hm3 hfw3 hpc3 ↦ ?_
    have L3 : El m0 h t g B j st3 := L2.keep_run hm2' hm3
      (fun r hr ↦ ⟨(q10_14_regs r (reg_sub (by decide) hr)).2, by revert r; decide⟩) (words_nil q14_mem hfw3)
    have hc : (SBool.not (.cmp .eq .W64 (.load 1 16 8) (.lit 0))).eval
        (rhE (k := k) (m0 := m0) st2.data (elem m0 h t j)) = !decide (fieldOf m0.dmem (elem m0 h t j) 2 = 0) := by
      simp only [SBool.eval, Sym.eval]
      rw [hld (f := 2) (by decide), eq0, toNat_field]
    have hrb' : rbk m0 h t j = vecBlock (if wordOf m0.dmem (elem m0 h t j) 4 = 4 then 4 else 1)
        (fieldOf m0.dmem (elem m0 h t j) 2) (fieldOf m0.dmem (elem m0 h t j) 3) := by
      show rhintBlocks m0.dmem (elem m0 h t j) = _
      rw [hrb]
      rcases h467 with h4 | h4 | h4 <;> simp [h4]
    simp only [PcOk, hc] at hpc3
    by_cases hc0 : fieldOf m0.dmem (elem m0 h t j) 2 = 0
    · simp only [hc0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc,
        b14_next] at hpc3
      have h0 : rbk m0 h t j = [] := by rw [hrb', hc0]; rfl
      -- `b15`: on to `b12`.
      refine C.run T3 b15_in_code (List.cons_ne_nil _ _) (q15_exit ▸ q15.run) (fun _ h ↦ by cases h)
        (wf0 (ret := 0) (C.frmOk T3)) (m_n T3.rsp 0) (by rw [q15_mem]; simp)
        ⟨(q15_16_regs .rsp (by simp)).1, by decide⟩ hpc3 fun st4 T4 hm4 hfw4 hpc4 ↦ ?_
      simp only [PcOk, C.lbl label_11_at, label_11_eq] at hpc4
      exact cont st4 (by rw [pfx_nil h0]; exact T4) (L3.keep_run (m_n T3.rsp 0) hm4
        (fun r hr ↦ ⟨(q15_16_regs r (reg_sub (by decide) hr)).1, by revert r; decide⟩)
        (words_nil q15_mem hfw4)) hpc4
    · simp only [hc0, decide_false, Bool.not_false, ↓reduceIte, C.lbl label_10_at, label_10_eq] at hpc3
      exact C.rh_free (b := (BitVec.ofNat 64 (fieldOf m0.dmem (elem m0 h t j) 3),
          (if wordOf m0.dmem (elem m0 h t j) 4 = 4 then 4 else 1) * fieldOf m0.dmem (elem m0 h t j) 2))
        T3 L3 (hm3.dmem_eq hwf2 q14_mem) hwf2 hm3 (q11b_exit ▸ q11b.run) q11b_mem
        q11b_regs.1 q11b_keeps q11b_regs.2 (by decide) rfl (by rw [hrb']; simp [vecBlock, hc0])
        hpc3 cont
  · -- The other tags own no block.
    simp only [h15, h467, ↓reduceIte, C.lbl label_11_at, label_11_eq] at hpc2
    have h0 : rbk m0 h t j = [] := by
      show rhintBlocks m0.dmem (elem m0 h t j) = _
      rw [hrb]
      have h4 : wordOf m0.dmem (elem m0 h t j) 4 ≠ 4 := fun h ↦ h467 (.inl h)
      have h67 : ¬ (wordOf m0.dmem (elem m0 h t j) 4 = 6 ∨ wordOf m0.dmem (elem m0 h t j) 4 = 7) :=
        fun h ↦ h467 (.inr h)
      simp only [h15, h4, h67, ↓reduceIte]
    exact cont st2 (by rw [pfx_nil h0]; exact T2) L2 hpc2

/-! ## The next `RHint` -/

/-- **`b12`**: the `RHint`s left one less, the cursor on 40 bytes; the last done, the bucket's end
(`b17`), else the next `RHint` (`b13`). -/
theorem Cx.elem_b12 {j : Nat} {d : List Blk} (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st)
    (L : El m0 h t g B j st) (hpc : st.pc = Host.addrOf (k + b12Offset)) {R : MachineState → Prop}
    (last : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st' → Bk m0 h t g B st' →
      j + 1 = vlen m0 h t → st'.pc = Host.addrOf (k + b17Offset) → Eventually (step1 Host.exe) R st')
    (next : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp d st' → El m0 h t g B (j + 1) st' →
      st'.pc = Host.addrOf (k + b13Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine C.run T b12_in_code (List.cons_ne_nil _ _) (q12_exit ▸ q12.run) (fun _ h ↦ by cases h)
    (wf0 (ret := 0) (C.frmOk T)) (m_n T.rsp 0) (by rw [q12_mem]; simp) ⟨q12_regs.1, rfl⟩ hpc
    fun st' T' hm' hfw hpc' ↦ ?_
  obtain ⟨-, hr12, hr14, hk⟩ := q12_regs
  have hw := words_nil (m0 := m0) q12_mem hfw
  have K : Bk m0 h t g B st' := L.toBk.keep (fun r hr ↦ hm'.regs r _ (hk r (reg_sub (by decide) hr))) hw
  obtain ⟨hs, hc⟩ := sub1_word L.r12 (show 1 ≤ vlen m0 h t - j by have := L.hj; omega)
  have hcv : (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r12) (.lit 1)) (.lit 0)).eval (E m0 st.data []) =
      decide (j + 1 = vlen m0 h t) := by
    simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
    rw [hc]
    have := L.hj
    simp only [decide_eq_decide]
    omega
  simp only [PcOk, hcv] at hpc'
  by_cases hl : j + 1 = vlen m0 h t
  · simp only [hl, decide_true, ↓reduceIte, C.lbl label_12_at, label_12_eq] at hpc'
    exact last st' T' K hl hpc'
  · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b12_next] at hpc'
    refine next st' T' { toBk := K, hj := by have := L.hj; omega, r14 := ?_, r12 := ?_ } hpc'
    · rw [hm'.regs _ _ hr14]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st.data.regs.get64 .r14) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [L.r14]
      exact elem_succ _ _
    · rw [hm'.regs _ _ hr12]
      show (BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1)).toNat = _
      rw [hs]
      omega

/-- **A bucket's `RHint`s** from the `j`th, by induction on those left: their blocks given back, at
the bucket's end (`b17`). -/
theorem Cx.elems {j : Nat} (T : Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp
      (pre m0 h t ++ ups (rbk m0 h t) j) st) (L : El m0 h t g B j st)
    (hpc : st.pc = Host.addrOf (k + b13Offset)) {R : MachineState → Prop}
    (cont : ∀ st', Tail hF rt S σ (hintsBlocks m0.dmem h) m0 mp
        (pre m0 h t ++ ups (rbk m0 h t) (vlen m0 h t)) st' → Bk m0 h t g B st' →
      st'.pc = Host.addrOf (k + b17Offset) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨N, hN⟩ : ∃ N, vlen m0 h t - j = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing j st with
  | _ N ih =>
  refine C.elem_b13 T L hpc fun st1 T1 L1 hpc1 ↦ C.elem_b12 T1 L1 hpc1 (fun st2 T2 K2 hl hpc2 ↦ ?_)
    fun st2 T2 L2 hpc2 ↦ ih (vlen m0 h t - (j + 1)) (by have := L.hj; omega) T2 L2 hpc2 rfl
  rw [hl] at T2
  exact cont st2 T2 K2 hpc2

end

end

end ProverX64V3Clmul.Shim.Drop.Hints
