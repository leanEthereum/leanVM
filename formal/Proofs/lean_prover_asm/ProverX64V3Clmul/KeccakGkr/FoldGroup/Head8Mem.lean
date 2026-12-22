module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head8

/-!
# `fold_group::<8>`'s head: the columns and `memset` (x86-64)

`stepB`: from the first load (`AtA`), the walk `wB` stores the slot's 64 words as the 8 columns,
checks the `BitFold`, and calls `memset` on the words' buffer (`AtM` after it), or stops.
`head8`: `HeadSpec 8`, from `stepA`, `stepB`, `stepC`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit (KsAt UsizeAt off)

public section

/-- The 8 bytes at an environment's region `r`, offset `o`, holding the word `x`: its load is `x`. -/
theorem load_of_wordAt [Kraken.Labels] {env : Env} {r o : Nat} {x : BitVec 64}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 x.toNat) : env.load r o 8 = x := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The bytes of a word at an environment's region `r`, offset `o`. -/
theorem get?_of_wordAt [Kraken.Labels] {env : Env} {r o : Nat} {x : BitVec 64}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 x.toNat) {t : Nat} (ht : t < 8) :
    env.mem0.get? (env.base r + BitVec.ofNat 64 (o + t)) = some (byteOf x t) := by
  rw [← load_of_wordAt h, byteOf_load ht (le_refl 8)]
  have hs := h.1 t ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hs
  revert hs
  cases env.mem0.get? (env.base r + BitVec.ofNat 64 (o + t)) <;> simp

theorem addN {a : BitVec 64} {x : Nat} (h : a.toNat + x < 2 ^ 64) :
    (a + BitVec.ofNat 64 x).toNat = a.toNat + x :=
  toNat_add_ofNat a x h

/-- A byte as `byteN`. -/
theorem toNat_byteOf (x : BitVec 64) (t : Nat) : (byteOf x t).toNat = byteN x.toNat t := by
  simp [byteOf, byteN, UInt8.toNat_ofNat']

/-- A register at a pointer of region `0`. -/
theorem reg_ptr0 [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Reg64} {o : Int} (h : S.reg r = some (.ptr 0 o)) :
    reg m r = env.base 0 + BitVec.ofInt 64 o :=
  hm.regs r _ h

/-- A register at a constant. -/
theorem reg_lit [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Reg64} {c : Nat} (h : S.reg r = some (.lit c)) : reg m r = BitVec.ofNat 64 c :=
  hm.regs r _ h

/-- An address in a range from a sub-range. -/
theorem inRange_of_sub {a : BitVec 64} {x n m : Nat} (hm : a.toNat + m ≤ 2 ^ 64) (hx : x + n ≤ m)
    {p : BitVec 64} (hp : InRange (a + BitVec.ofNat 64 x) n p) : InRange a m p := by
  by_cases hn : n = 0
  · subst hn
    exact absurd hp (by unfold InRange; omega)
  have hax : (a + BitVec.ofNat 64 x).toNat = a.toNat + x := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hp ⊢
  rw [hax] at hp
  omega

variable [Host] {k S S' : Nat}

/-- **From the first load to `memset`'s return**: the columns, the `BitFold`'s checks, `memset`. -/
theorem stepB (hp : Placed C8 k) (hdk : DfKept) (hS : frame 8 + S' ≤ S) (hset : MemsetSpec S')
    {ws : List E} {cs : List K} {n : Nat} {slots : List Nat} {start : Nat} {out : BitVec 64}
    {m0 : MachineData} {st : MachineState} (h : AtA k S ws cs n slots start out m0 st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtStop st' ∨ ∃ nib, AtM k S ws cs n slots start out nib m0 st') st := by
  obtain ⟨nib, hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, hmask, hgot, hgotN, houtM,
    houtN, houtAp, hrd, hargD, houtS⟩ := h.pre
  obtain ⟨hlen, htop24, hr8, hr9, hout⟩ := hargs
  obtain ⟨h32, h40, h48, hfN, hnibN, hnib⟩ := hbf
  have hS8 : 2240 + S' ≤ S := by have := hS; simp only [frame] at this; omega
  have hrspS : S ≤ (rspOf m0).toNat := hst.1
  have htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hbase : (base8 m0).toNat = (rspOf m0).toNat - 2240 :=
    KeccakGkr.toNat_sub_of_le (by omega)
  have hB : ∀ x, x < 2256 → (base8 m0 + BitVec.ofNat 64 x).toNat = (base8 m0).toNat + x :=
    fun x hx ↦ addN (by omega)
  have hB2208 : (base8 m0 + 2208#64).toNat = (base8 m0).toNat + 2208 := addN (by omega)
  have hR8 : (rspOf m0 + 8#64).toNat = (rspOf m0).toNat + 8 := addN (by omega)
  set f := reg m0 .rdi with hf
  set cp := reg m0 .rsi with hcp
  set idx := idx8 slots n start with hidx
  have hfits := h.fits
  have hcsN : cp.toNat + 8 * cs.length ≤ 2 ^ 64 := by have := hks.1; unfold NoWrap at this; omega
  -- the slot's words' address
  obtain ⟨W, hWdef⟩ : ∃ W, W = cp + BitVec.ofNat 64 (8 * idx) := ⟨_, rfl⟩
  have hWN : W.toNat = cp.toNat + 8 * idx := by rw [hWdef]; exact addN (by omega)
  have hW : reg st.data .rsi + reg st.data .rcx * 8#64 = W := by
    rw [h.regs .rsi (by simp), h.rcx, show (8#64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_mul, Nat.mul_comm, hWdef]
  -- the data is apart from the frame and the stack arguments
  have hfrD : ∀ p, DataFp 8 f nib cp cs.length p → ¬ InRange (base8 m0) 2256 p := by
    intro p hd hin
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hin
    by_cases hlo : p.toNat < (rspOf m0).toNat + 8
    · refine (hrd p (.inl hd)).1 ?_
      rw [KeccakGkr.scratchRet_iff hrspS hst.2.1]
      omega
    · refine hargD p (.inl ?_) hd
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hR8]; omega), hR8]
      omega
  have hdat : ∀ p, DataFp 8 f nib cp cs.length p → st.data.dmem.get? p = m0.dmem.get? p :=
    fun p hd ↦ h.same p fun hin ↦ hfrD p hd
      (inRange_of_sub (x := 2208) (m := 2256) (by omega) (by omega) hin)
  have hd1 : ∀ i < 24, DataFp 8 f nib cp cs.length (f + 32#64 + BitVec.ofNat 64 i) := fun i hi ↦
    .inl (inRange_off (by decide) hi)
  have hd2 : ∀ i < 512, DataFp 8 f nib cp cs.length (W + BitVec.ofNat 64 i) := fun i hi ↦ by
    refine .inr (.inr (.inl ?_))
    rw [hWdef, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_off (by omega) (by omega)
  have hd3 : ∀ i < 8, DataFp 8 f nib cp cs.length (gotAddr "memset" + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (.inr (.inr (inRange_off (by decide) hi))))
  -- the environment
  let env : Env := { Env.ofMachine st.data [(base8 m0, 2256), (f + 32#64, 24), (W, 512),
      (gotAddr "memset", 8)] (fun _ ↦ 0) (Host.addrOf (k + 138)).toBitVec with
    roRegions := [1, 2, 3] }
  have hf32 : (f + 32#64).toNat = f.toNat + 32 := by
    have := hfN; unfold NoWrap at this; exact addN (x := 32) (by omega)
  have hfrM : Mapped m0.dmem (base8 m0) 2256 := fun i hi ↦ by
    by_cases hi8 : i < 2248
    · exact stack_mapped hst (a := 2240) (n := 2248) (by omega) (le_refl _) i hi8
    · have := hout.1 (i - 2248) (by omega)
      rwa [show rspOf m0 + 8#64 + BitVec.ofNat 64 (i - 2248) = base8 m0 + BitVec.ofNat 64 i by
        apply BitVec.eq_of_toNat_eq
        rw [hB i hi, BitVec.add_assoc, ← BitVec.ofNat_add, addN (by omega)]
        omega] at this
  have hbfM : Mapped m0.dmem (f + 32#64) 24 := fun i hi ↦ by
    rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i by omega) with h' | h' | h'
    · exact UsizeAt.mapped h32 i h'
    · have := UsizeAt.mapped h40 (i - 8) (by omega)
      rwa [show off f 40 + BitVec.ofNat 64 (i - 8) = f + 32#64 + BitVec.ofNat 64 i by
        simp only [off]; bv_omega] at this
    · have := UsizeAt.mapped h48 (i - 16) (by omega)
      rwa [show off f 48 + BitVec.ofNat 64 (i - 16) = f + 32#64 + BitVec.ofNat 64 i by
        simp only [off]; bv_omega] at this
  have hWM : Mapped m0.dmem W 512 := fun i hi ↦ by
    have := ks_get hks (i := idx + i / 8) (c := i % 8) (by omega) (Nat.mod_lt _ (by decide))
    rw [show 8 * (idx + i / 8) + i % 8 = 8 * idx + i by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, ← hWdef] at this
    rw [this]
    rfl
  have hwf : env.WFRo := by
    have hN0 : NoWrap (base8 m0) 2256 := by unfold NoWrap; omega
    have hN1 : NoWrap (f + 32#64) 24 := by have := hfN; unfold NoWrap at this ⊢; omega
    have hN2 : NoWrap W 512 := by unfold NoWrap; omega
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ h.mapped _ (hfrM i hi), hN0⟩,
      ⟨fun i hi ↦ h.mapped _ (hbfM i hi), hN1⟩,
      ⟨fun i hi ↦ h.mapped _ (hWM i hi), hN2⟩,
      ⟨fun i hi ↦ h.mapped _ (hgot.1 i hi), hgotN⟩, trivial⟩ ?_
    intro q q' b b' n n' hq hne h1 h2
    have hq4 : q < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hq4' : q' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : q = 0 := by simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases (show q' = 1 ∨ q' = 2 ∨ q' = 3 by omega) with rfl | rfl | rfl <;>
      simp only [env, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2 <;>
      refine apart_of_bytes (by decide) (by decide) fun i hi hin ↦ hfrD _ ?_ hin
    · exact hd1 i hi
    · exact hd2 i hi
    · exact hd3 i hi
  have hm0 : Match env { init [2256, 24, 512, 8] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 (-32))] [] []
      [(wordsA, 2, 0), (.label "memset@GOTPCREL", 3, 0)] with roRegions := [1, 2, 3] } st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
      ⟨?_, ?_, trivial⟩
    · show rspOf st.data = base8 m0 + BitVec.ofInt 64 8
      rw [h.rsp]
      rfl
    · show reg st.data .rdi = f + 32#64 + BitVec.ofInt 64 (-32)
      rw [h.regs .rdi (by simp), show BitVec.ofInt 64 (-32) = -32#64 from rfl, BitVec.add_assoc,
        show (32#64 + -32#64) = 0#64 from rfl, BitVec.add_zero]
    · show wordsA.eval env = W + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ← hW]
      simp only [wordsA, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
    · show (Kraken.Labels.label! "memset@GOTPCREL").toBitVec = gotAddr "memset" + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
  have hgotS : WordAt st.data.dmem (gotAddr "memset") 8 (Kraken.label! "memset").toBitVec.toNat :=
    hgot.of_agree fun i hi ↦ hdat _ (hd3 i hi)
  have hm : Match env sB st.data := hm0.withKnownBytes fun i hi ↦ by
    have := get?_of_wordAt (env := env) (r := 3) (o := 0) (x := (Kraken.Labels.label! "memset").toBitVec)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hgotS) hi
    exact this
  have hBN : NoWrap (base8 m0) 2248 := by unfold NoWrap; omega
  have hkept : ∀ {m : MachineData} {S : SState}, Match env S m → Kept m0.dmem m.dmem :=
    fun hm' p hp ↦ hm'.kept_ro hwf p (h.mapped p hp)
  refine Eventually.bind (walk_df hp hdk wB hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl
    · trivial
    · trivial
    · exact (rfl : (Host.addrOf (k + 138)).toBitVec = _)) h.pc hm)
    fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl <;> obtain ⟨hm1, -, hpc1⟩ := hh
  · exact Eventually.mono (stop_at hp wP15 (by simp [stopEntries]) hBN hpc1
      (rsp_ptr8 hm1 wB_stops.1) fun i hi ↦ hkept hm1 _ (hfrM i (by omega))) fun _ h ↦ .inl h
  · exact Eventually.mono (stop_at hp wP16 (by simp [stopEntries]) hBN hpc1
      (rsp_ptr8 hm1 wB_stops.2) fun i hi ↦ hkept hm1 _ (hfrM i (by omega))) fun _ h ↦ .inl h
  obtain ⟨hcols, hwr, -, hrsp2, hrdi2, hrdx2, hrsi2, hrbx2, hr14, hr12, hr15, hkeep2⟩ := wB_memset
  -- the call of `memset`
  have hb0 : env.base 0 = base8 m0 := rfl
  have hrspB : rspOf st1.data = base8 m0 := by
    show reg st1.data .rsp = _
    rw [reg_ptr0 hm1 hrsp2, hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdst : reg st1.data .rdi = base8 m0 + BitVec.ofNat 64 672 := by
    rw [reg_ptr0 hm1 hrdi2, hb0]
    rfl
  have hlen1 : (reg st1.data .rdx).toNat = 1536 := by rw [reg_lit hm1 hrdx2]; rfl
  have hsi : (reg st1.data .rsi).toNat = 0 := by rw [reg_lit hm1 hrsi2]; rfl
  have hfr1 : Mapped st1.data.dmem (base8 m0) 2256 := fun i hi ↦ hkept hm1 _ (hfrM i hi)
  have hS'M : Mapped m0.dmem (base8 m0 - BitVec.ofNat 64 S') (S' + 8) := by
    have := stack_mapped hst (a := 2240 + S') (n := S' + 8) (by omega) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 (2240 + S') = base8 m0 - BitVec.ofNat 64 S' by
      apply BitVec.eq_of_toNat_eq
      rw [KeccakGkr.toNat_sub_of_le (by omega), KeccakGkr.toNat_sub_of_le (by omega)]
      omega] at this
  have hPc : MemsetPre st1.data ∧ StackOk st1.data S' ∧ st1.data.df = false := by
    refine ⟨⟨⟨Nat.zero_le _, by rw [hrspB]; omega, fun i hi ↦ ?_⟩, ?_, ?_, ?_⟩,
      ⟨by rw [hrspB]; omega, by rw [hrspB]; omega, by rw [hrspB]; exact fun i hi ↦ hkept hm1 _ (hS'M i hi)⟩,
      hdf1.trans h.df⟩
    · rw [hrspB, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact hfr1 i (by omega)
    · rw [hdst, hlen1]
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hfr1 _ (by omega)
    · rw [hdst, hlen1]
      unfold NoWrap
      rw [hB 672 (by decide)]
      omega
    · rw [hdst, hlen1, hrspB]
      unfold Apart
      rw [hB 672 (by decide)]
      omega
  refine call_leaf (env := env) hpc1 hset hPc
    fun st3 hpc3 hrsp3 ⟨⟨⟨d, ⟨_, hbytes, hso, hsaved⟩, hsc⟩, hkept3⟩, hdf3⟩ ↦ .done _ (.inr ⟨nib, ?_⟩)
  rw [hdst, hlen1] at hbytes hso
  rw [hsi] at hbytes
  -- memory after `memset`
  have hscr : ∀ p, scratch st1.data S' p ↔ (base8 m0).toNat - S' ≤ p.toNat ∧ p.toNat < (base8 m0).toNat :=
    fun p ↦ by rw [KeccakGkr.scratch_iff (by rw [hrspB]; omega), hrspB]
  have hmsR : ∀ p, InRange (base8 m0 + BitVec.ofNat 64 672) 1536 p ↔
      (base8 m0).toNat + 672 ≤ p.toNat ∧ p.toNat < (base8 m0).toNat + 2208 := fun p ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hB 672 (by decide)]; omega), hB 672 (by decide)]
  have h31 : ∀ p, ¬ scratch st1.data S' p → ¬ InRange (base8 m0 + BitVec.ofNat 64 672) 1536 p →
      st3.data.dmem.get? p = st1.data.dmem.get? p := fun p h1 h2 ↦ (hsc p h1).trans (hso p h2)
  have h31F : ∀ x < 2256, (x < 672 ∨ 2208 ≤ x) →
      st3.data.dmem.get? (base8 m0 + BitVec.ofNat 64 x) =
        st1.data.dmem.get? (base8 m0 + BitVec.ofNat 64 x) := fun x hx hx' ↦
    h31 _ (by rw [hscr, hB x hx]; omega) (by rw [hmsR, hB x hx]; omega)
  have hnw : ∀ p, (base8 m0).toNat + 672 ≤ p.toNat ∨ p.toNat < (base8 m0).toNat →
      ¬ Written env wB.S2 p := by
    rintro p hp ⟨w, hw, b, sz, hb, h1, h2⟩
    obtain ⟨hr, hn⟩ := hwr w hw
    rw [hr] at hb
    cases hb
    omega
  have h1S : ∀ p, (base8 m0).toNat + 672 ≤ p.toNat ∨ p.toNat < (base8 m0).toNat →
      st1.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ hm1.get?_mem0_ro hwf (hnw p hp)
  have hsv : ∀ r, calleeSaved r = true → reg st3.data r = reg st1.data r := fun r hr ↦ hsaved.1 r hr
  have hrbp3 : reg st3.data .rbp = reg m0 .rbp := (hsv .rbp rfl).trans
    ((Match.reg_kept hm1 hkeep2 (List.mem_cons_self)).trans (h.regs .rbp (by simp)))
  have hr133 : reg st3.data .r13 = reg m0 .r13 := (hsv .r13 rfl).trans
    ((Match.reg_kept hm1 hkeep2 (List.mem_cons_of_mem _ List.mem_cons_self)).trans
      (h.regs .r13 (by simp)))
  refine ⟨h.pre, ⟨h32, h40, h48, hfN, hnibN, hnib⟩, hrd, hpc3, by rw [hrsp3, hrspB], ?_, ?_, ?_, ?_, ?_,
    ?_, hrbp3, hr133, ?_, ?_, ?_, hdf3⟩
  · -- the columns
    intro j hj q hq
    have hx : 160 + 64 * j + q < 672 := by omega
    rw [h31F _ (by omega) (.inl hx), hm1.mem 0 (base8 m0) 2256 rfl _ (by omega)]
    have hc := List.all_eq_true.mp (List.all_eq_true.mp hcols j (List.mem_range.mpr hj)) q
      (List.mem_range.mpr hq)
    unfold memByte
    cases hfw : findWrite 0 (160 + 64 * j + q) wB.S2.mem with
    | none => rw [hfw] at hc; simp at hc
    | some vt =>
      obtain ⟨v, t⟩ := vt
      rw [hfw] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      obtain ⟨ht, hb⟩ := hc
      show some (byteOf (v.eval env) t) = _
      have hs := ProverAsm.Model.KeccakGkr.stepOf_lt hq
      have hval := bnorm_sound (env := env) v t _ ht hb
      simp only [BRef.val] at hval
      rw [load_byteN env 2 _ hj] at hval
      have hmem : env.mem0.get? (env.base 2 + BitVec.ofNat 64
          (8 * ProverAsm.Model.KeccakGkr.stepOf q + j)) =
          some ((cs[idx + ProverAsm.Model.KeccakGkr.stepOf q].lane >>> (8 * j).toUInt64).toUInt8) := by
        show st.data.dmem.get? (W + _) = _
        rw [hdat _ (hd2 _ (by omega)), hWdef, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 8 * idx + (8 * ProverAsm.Model.KeccakGkr.stepOf q + j) =
            8 * (idx + ProverAsm.Model.KeccakGkr.stepOf q) + j by omega]
        exact ks_get hks (by omega) hj
      rw [hmem, Option.getD_some] at hval
      have hc0 : j / 8 < slots.length := by rw [hlen]; omega
      have hlt : idx + ProverAsm.Model.KeccakGkr.stepOf q < cs.length := by omega
      have hget : cs.toArray.getD (idx + ProverAsm.Model.KeccakGkr.stepOf q) 0 =
          cs[idx + ProverAsm.Model.KeccakGkr.stepOf q] := by
        unfold Array.getD
        simp [hlt]
      rw [colsOf_eq 8 _ _ _ _ hj hq]
      simp only [hc0, ↓reduceIte]
      rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj,
        show slots.getD 0 0 * n + start = idx from rfl, hget]
      exact congrArg some (UInt8.toNat_inj.mp ((toNat_byteOf _ _).trans hval.symm))
  · -- the words' buffer
    intro i hi
    rw [hsc _ (by rw [hscr, hB _ (by omega)]; omega)]
    have := hbytes i (by rw [List.length_replicate]; exact hi)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem_replicate] at this
    exact this
  · -- R14
    rw [hsv .r14 rfl]
    have := hm1.regs .r14 _ hr14
    refine this.trans (load_of_wordAt ?_)
    show WordAt st.data.dmem (f + 32#64 + BitVec.ofNat 64 0) 8 nib.toNat
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (UsizeAt.wordAt h32).of_agree fun i hi ↦ hdat _ (by
      have := hd1 i (by omega); exact this)
  · exact (hsv .r12 rfl).trans (reg_lit hm1 hr12)
  · rw [hsv .r15 rfl, reg_ptr0 hm1 hr15, hb0]
    rfl
  · -- RBX: `out`
    rw [hsv .rbx rfl]
    have := hm1.regs .rbx _ hrbx2
    refine this.trans (load_of_wordAt ?_)
    show WordAt st.data.dmem (base8 m0 + BitVec.ofNat 64 2248) 8 out.toNat
    rw [show base8 m0 + BitVec.ofNat 64 2248 = rspOf m0 + 8#64 by
      apply BitVec.eq_of_toNat_eq
      rw [hB 2248 (by decide), hR8]
      omega]
    refine hout.of_agree fun i hi ↦ h.same _ fun hin ↦ ?_
    have e1 : (rspOf m0 + 8#64 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat + 8 + i := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, addN (by omega)]
      omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hB2208]; omega), e1, hB2208] at hin
    omega
  · -- the pushes
    intro q hq
    have hq8 : 2208 ≤ q.2 ∧ q.2 + 8 ≤ 2240 := by
      simp only [pushWrites, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide
    refine (h.pushes q hq).of_agree fun i hi ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, h31F _ (by omega) (.inr (by omega)),
      h1S _ (by rw [hB _ (by omega)]; omega)]
  · -- memory outside the scratch stack
    intro p hp
    rw [KeccakGkr.scratch_iff hrspS] at hp
    rw [h31 p (by rw [hscr]; omega) (by rw [hmsR]; omega), h1S p (by omega)]
    exact h.same p fun hin ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hB2208]; omega), hB2208] at hin
      omega
  · exact fun p hp ↦ hkept3 p (hkept hm1 p hp)

/-- **`fold_group::<8>`'s head**: from the entry, the cut or a stop. -/
theorem head8 (hp : Placed C8 k) (hdk : DfKept) (hS : frame 8 + S' ≤ S) (hset : MemsetSpec S') :
    HeadSpec 8 k S := by
  intro ws cs n slots start out m0 hpre
  refine (stepA hp hdk hS hpre).bind fun st h ↦ ?_
  rcases h with hs | hA
  · exact .done _ (.inr hs)
  refine (stepB hp hdk hS hset hA).bind fun st2 h2 ↦ ?_
  rcases h2 with hs | ⟨nib, hM⟩
  · exact .done _ (.inr hs)
  exact (stepC hp hdk hS hM).mono fun _ h ↦ .inl ⟨nib, h⟩

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
