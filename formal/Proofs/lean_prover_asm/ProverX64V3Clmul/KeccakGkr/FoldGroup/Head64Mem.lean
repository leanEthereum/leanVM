module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head64

/-!
# `fold_group::<64>`'s head: the checks, `memset` and the mask (x86-64)

- `stepM64`: past the slot loop (`Inv64 8`), the walk `wM64` checks the `BitFold` and calls
  `memset` on the words' buffer (`AtM64` after it), or stops.
- `stepC64`: from `memset`'s return, the mask (`wC64`), at the cut (`ColsAt`).
- `head64`: `HeadSpec 64`, from `stepA64`, `loop64`, `stepM64`, `stepC64`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit (KsAt UsizeAt off)

@[expose] public section

/-- **At `memset`'s return**: RSP the frame's offset `8`; the columns at frame offset `152`, the
words' buffer at `4256` zero; R14 the nibble entries, R12 `0`, R15 the frame's offset `184`, RBX
`out`; memory the entry's outside the call's stack. -/
structure AtM64 [Host] (k S : Nat) (ws : List E) (cs : List K) (n : Nat) (slots : List Nat)
    (start : Nat) (out nib : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop where
  pre : FoldGroupPre 64 S ws cs n slots start out m0
  nibAt : FoldBitFoldAt m0.dmem 64 (reg m0 .rdi) nib ws
  readNib : ∀ p, ReadFp 64 (reg m0 .rdi) nib (reg m0 .rsi) cs.length m0 p →
    ¬ scratchRet m0 S p ∧ ¬ InRange out outBytes p
  pc : st.pc = Host.addrOf (k + 283)
  rsp : rspOf st.data = base64 m0 + 8#64
  cols : ∀ j < 64, ∀ q < 64, st.data.dmem.get? (base64 m0 + BitVec.ofNat 64 (152 + 64 * j + q)) =
    some (colsOf 64 cs.toArray n slots start j q)
  words : ∀ i < 1536, st.data.dmem.get? (base64 m0 + BitVec.ofNat 64 (4256 + i)) = some 0
  r14 : reg st.data .r14 = nib
  r12 : reg st.data .r12 = 0#64
  r15 : reg st.data .r15 = base64 m0 + 184#64
  rbx : reg st.data .rbx = out
  rbp : reg st.data .rbp = reg m0 .rbp
  r13 : reg st.data .r13 = reg m0 .r13
  pushes : ∀ q ∈ pushWrites64,
    WordAt st.data.dmem (base64 m0 + BitVec.ofNat 64 q.2) 8 (reg m0 q.1).toNat
  same : SameOutside m0.dmem st.data.dmem (scratch m0 S)
  mapped : Kept m0.dmem st.data.dmem
  df : st.data.df = false

end

public section

/-- **The data is not the frame**: a byte the instance reads that is not the call's stack nor an
argument is not one of the frame's `5848` bytes (the frame, the return address and the stack
arguments). -/
theorem frame64_not_data {m0 : MachineData} {S : Nat} (hst : StackOk m0 S) (hS : 5824 ≤ S)
    (htop24 : (rspOf m0).toNat + 24 ≤ 2 ^ 64) {D : BitVec 64 → Prop}
    (hrd : ∀ p, D p → ¬ scratchRet m0 S p) (hargD : ∀ p, ArgsFp 64 m0 p → ¬ D p) :
    ∀ p, D p → ¬ InRange (base64 m0) 5848 p := by
  intro p hd hin
  have hbase := base64_toNat hst hS
  have hrspS : S ≤ (rspOf m0).toNat := hst.1
  have hR8 : (rspOf m0 + 8#64).toNat = (rspOf m0).toNat + 8 := addN (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hbase] at hin
  by_cases hlo : p.toNat < (rspOf m0).toNat + 8
  · refine hrd p hd ?_
    rw [KeccakGkr.scratchRet_iff hrspS hst.2.1]
    omega
  · refine hargD p (.inl ?_) hd
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hR8]; omega), hR8]
    omega

/-- The `BitFold`'s words `32` to `56` are mapped. -/
theorem bitFold_mapped {d : DataMem} {f : BitVec 64} {a b c : Nat} (h32 : UsizeAt d (off f 32) a)
    (h40 : UsizeAt d (off f 40) b) (h48 : UsizeAt d (off f 48) c) :
    Mapped d (f + 32#64) 24 := fun i hi ↦ by
  rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i by omega) with h' | h' | h'
  · exact UsizeAt.mapped h32 i h'
  · have := UsizeAt.mapped h40 (i - 8) (by omega)
    rwa [show off f 40 + BitVec.ofNat 64 (i - 8) = f + 32#64 + BitVec.ofNat 64 i by
      simp only [off]; bv_omega] at this
  · have := UsizeAt.mapped h48 (i - 16) (by omega)
    rwa [show off f 48 + BitVec.ofNat 64 (i - 16) = f + 32#64 + BitVec.ofNat 64 i by
      simp only [off]; bv_omega] at this

variable [Host] {k S S' : Nat} {ws : List E} {cs : List K} {n : Nat} {slots : List Nat}
  {start : Nat} {out : BitVec 64} {m0 : MachineData}

/-- **Past the slot loop to `memset`'s return**: the `BitFold`'s checks, `memset`. -/
theorem stepM64 (hp : Placed C64 k) (hdk : DfKept) (hS : frame 64 + S' ≤ S) (hset : MemsetSpec S')
    {st : MachineState} (h : Inv64 S ws cs n slots start out m0 8 st)
    (hpc : st.pc = Host.addrOf (k + 267)) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtStop st' ∨ ∃ nib, AtM64 k S ws cs n slots start out nib m0 st') st := by
  obtain ⟨nib, hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, hmask, hgot, hgotN, houtM,
    houtN, houtAp, hrd, hargD, houtS⟩ := id h.pre
  obtain ⟨hlen, htop24, hr9, hnw, hsl, hstart, hout⟩ := hargs
  obtain ⟨h32, h40, h48, hfN, hnibN, hnib⟩ := hbf
  have hS8 := frame64_le hS
  have hS58 := h.frameLe
  have hrspS : S ≤ (rspOf m0).toNat := hst.1
  have htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hbase := base64_toNat hst hS58
  set f := reg m0 .rdi with hf
  have hfrD := frame64_not_data hst hS58 htop24 (D := DataFp 64 f nib (reg m0 .rsi) cs.length)
    (fun p hd ↦ (hrd p (.inl hd)).1) hargD
  have hdat : ∀ p, DataFp 64 f nib (reg m0 .rsi) cs.length p →
      st.data.dmem.get? p = m0.dmem.get? p := fun p hd ↦ h.get?_of_not (hrd p (.inl hd)).1
  have hd1 : ∀ i < 24, DataFp 64 f nib (reg m0 .rsi) cs.length (f + 32#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inl (inRange_off (by decide) hi)
  have hd3 : ∀ i < 8, DataFp 64 f nib (reg m0 .rsi) cs.length (gotAddr "memset" + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (.inr (.inr (inRange_off (by decide) hi))))
  let env : Env := { Env.ofMachine st.data [(base64 m0, 5848), (f + 32#64, 24),
      (gotAddr "memset", 8)] (fun _ ↦ 0) (Host.addrOf (k + 283)).toBitVec with roRegions := [1, 2] }
  have hfrM : Mapped m0.dmem (base64 m0) 5848 := frame64_mapped hst hS58 hstart hout
  have hbfM : Mapped m0.dmem (f + 32#64) 24 := bitFold_mapped h32 h40 h48
  have hBN : NoWrap (base64 m0) 5848 := by unfold NoWrap; omega
  have hwf : env.WFRo := by
    have hN1 : NoWrap (f + 32#64) 24 := by
      have := hfN; unfold NoWrap at this ⊢; rw [addN (by omega)]; omega
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ h.mapped _ (hfrM i hi), hBN⟩,
      ⟨fun i hi ↦ h.mapped _ (hbfM i hi), hN1⟩,
      ⟨fun i hi ↦ h.mapped _ (hgot.1 i hi), hgotN⟩, trivial⟩ ?_
    intro q q' b b' z z' hq hne h1 h2
    have hq3 : q < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hq3' : q' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : q = 0 := by simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases (show q' = 1 ∨ q' = 2 by omega) with rfl | rfl <;>
      simp only [env, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2 <;>
      refine apart_of_bytes (by decide) (by decide) fun i hi hin ↦ hfrD _ ?_ hin
    · exact hd1 i hi
    · exact hd3 i hi
  have hm0 : Match env { init [5848, 24, 8] [(.rsp, .ptr 0 8), (.rdi, .ptr 1 (-32))] [] []
      [(.label "memset@GOTPCREL", 2, 0)] with roRegions := [1, 2] } st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial
      ⟨?_, trivial⟩
    · show rspOf st.data = base64 m0 + BitVec.ofInt 64 8
      rw [h.rsp]
      rfl
    · show reg st.data .rdi = f + 32#64 + BitVec.ofInt 64 (-32)
      rw [h.regs .rdi (by simp [loopRegs]), show BitVec.ofInt 64 (-32) = -32#64 from rfl,
        BitVec.add_assoc, show (32#64 + -32#64) = 0#64 from rfl, BitVec.add_zero]
    · show (Kraken.Labels.label! "memset@GOTPCREL").toBitVec = gotAddr "memset" + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
  have hgotS : WordAt st.data.dmem (gotAddr "memset") 8 (Kraken.label! "memset").toBitVec.toNat :=
    hgot.of_agree fun i hi ↦ hdat _ (hd3 i hi)
  have hm : Match env sM64 st.data := hm0.withKnownBytes fun i hi ↦
    get?_of_wordAt (env := env) (r := 2) (o := 0) (x := (Kraken.Labels.label! "memset").toBitVec)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hgotS) hi
  refine Eventually.bind (walk_df hp hdk wM64 hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl
    · trivial
    · trivial
    · exact (rfl : (Host.addrOf (k + 283)).toBitVec = _)) hpc hm)
    fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl <;> obtain ⟨hm1, -, hpc1⟩ := hh
  · exact Eventually.mono (stopAt hp wPan17 (by simp [stopEntries]) (by decide) hBN hpc1
      (rsp_ptr8 hm1 wM64_stops.1) fun i hi ↦ hm1.kept_ro hwf _ (h.mapped _ (hfrM i hi)))
      fun _ h ↦ .inl h
  · exact Eventually.mono (stopAt hp wPan18 (by simp [stopEntries]) (by decide) hBN hpc1
      (rsp_ptr8 hm1 wM64_stops.2) fun i hi ↦ hm1.kept_ro hwf _ (h.mapped _ (hfrM i hi)))
      fun _ h ↦ .inl h
  obtain ⟨hwr, hrsp2, hrdi2, hrdx2, hrsi2, hrbx2, hr14, hr12, hr15, hkeep2⟩ := wM64_memset
  have hb0 : env.base 0 = base64 m0 := rfl
  have hrspB : rspOf st1.data = base64 m0 := by
    show reg st1.data .rsp = _
    rw [reg_ptr0 hm1 hrsp2, hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hdst : reg st1.data .rdi = base64 m0 + BitVec.ofNat 64 4256 := by
    rw [reg_ptr0 hm1 hrdi2, hb0]
    rfl
  have hlen1 : (reg st1.data .rdx).toNat = 1536 := by rw [reg_lit hm1 hrdx2]; rfl
  have hsi : (reg st1.data .rsi).toNat = 0 := by rw [reg_lit hm1 hrsi2]; rfl
  have hS'M : Mapped m0.dmem (base64 m0 - BitVec.ofNat 64 S') (S' + 4256 + 1536) := by
    have := stack_mapped hst (a := 5824 + S') (n := S' + 4256 + 1536) (by omega) (by omega)
    rwa [show rspOf m0 - BitVec.ofNat 64 (5824 + S') = base64 m0 - BitVec.ofNat 64 S' by
      apply BitVec.eq_of_toNat_eq
      rw [KeccakGkr.toNat_sub_of_le (by omega), KeccakGkr.toNat_sub_of_le (by omega), hbase]
      omega] at this
  -- the walk writes the frame's first `24` bytes alone
  have h1S : ∀ p, (base64 m0).toNat + 24 ≤ p.toNat ∨ p.toNat < (base64 m0).toNat →
      st1.data.dmem.get? p = st.data.dmem.get? p := by
    rintro p hp
    refine hm1.get?_mem0_ro hwf ?_
    rintro ⟨w, hw, b, sz, hb, h1, h2⟩
    obtain ⟨hr, hn⟩ := hwr w hw
    rw [hr] at hb
    cases hb
    omega
  have hbB : ∀ x, x < 5848 → (base64 m0 + BitVec.ofNat 64 x).toNat = (base64 m0).toNat + x :=
    fun x hx ↦ addN (by omega)
  refine memset_leaf hset hpc1 hrspB hdst hlen1 hsi (by decide) (by omega) (by omega)
    (fun i hi ↦ hm1.kept_ro hwf _ (h.mapped _ (hS'M i hi))) (hdf1.trans h.df)
    fun st3 hpc3 hrsp3 hzero hso hsv hkept3 hdf3 ↦ .done _ (.inr ⟨nib, ?_⟩)
  have hrbp3 : reg st3.data .rbp = reg m0 .rbp := (hsv .rbp rfl).trans
    ((Match.reg_kept hm1 hkeep2 List.mem_cons_self).trans (h.regs .rbp (by simp [loopRegs])))
  have hr133 : reg st3.data .r13 = reg m0 .r13 := (hsv .r13 rfl).trans
    ((Match.reg_kept hm1 hkeep2 (List.mem_cons_of_mem _ List.mem_cons_self)).trans
      (h.regs .r13 (by simp [loopRegs])))
  refine ⟨h.pre, ⟨h32, h40, h48, hfN, hnibN, hnib⟩, hrd, hpc3, hrsp3, ?_, ?_, ?_, ?_,
    ?_, ?_, hrbp3, hr133, ?_, ?_, ?_, hdf3⟩
  · -- the columns
    intro j hj q hq
    rw [hso _ (by rw [hbB _ (by omega)]; omega) (by rw [hbB _ (by omega)]; omega),
      h1S _ (by rw [hbB _ (by omega)]; omega)]
    exact h.cols j (by omega) q hq
  · -- the words' buffer
    exact hzero
  · -- R14
    rw [hsv .r14 rfl]
    refine (hm1.regs .r14 _ hr14).trans (load_of_wordAt ?_)
    show WordAt st.data.dmem (f + 32#64 + BitVec.ofNat 64 0) 8 nib.toNat
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (UsizeAt.wordAt h32).of_agree fun i hi ↦ hdat _ (hd1 i (by omega))
  · exact (hsv .r12 rfl).trans (reg_lit hm1 hr12)
  · rw [hsv .r15 rfl, reg_ptr0 hm1 hr15, hb0]
    rfl
  · -- RBX: `out`
    rw [hsv .rbx rfl]
    refine (hm1.regs .rbx _ hrbx2).trans (load_of_wordAt ?_)
    show WordAt st.data.dmem (base64 m0 + BitVec.ofNat 64 5840) 8 out.toNat
    rw [show base64 m0 + BitVec.ofNat 64 5840 = rspOf m0 + 16#64 from base64_add_rsp m0 16]
    refine hout.of_agree fun i hi ↦ h.get?_of_not ?_
    rw [KeccakGkr.scratchRet_iff hrspS htop, BitVec.add_assoc, ← BitVec.ofNat_add,
      addN (by omega)]
    omega
  · -- the pushes
    intro q hq
    have hq8 := pushWrites64_range q hq
    refine (h.pushes q hq).of_agree fun i hi ↦ ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hso _ (by rw [hbB _ (by omega)]; omega)
      (by rw [hbB _ (by omega)]; omega), h1S _ (by rw [hbB _ (by omega)]; omega)]
  · -- memory outside the call's stack
    intro p hp
    rw [KeccakGkr.scratch_iff hrspS] at hp
    rw [hso p (by omega) (by omega), h1S p (by omega)]
    exact h.same p fun hin ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hin
      omega
  · exact fun p hp ↦ hkept3 p (hm1.kept_ro hwf p (h.mapped p hp))

/-- **From `memset`'s return to the cut**: R14 moved to the nibble entries' second half, the mask
broadcast. -/
theorem stepC64 (hp : Placed C64 k) (hdk : DfKept) (hS : frame 64 + S' ≤ S) {out nib : BitVec 64}
    {st : MachineState} (h : AtM64 k S ws cs n slots start out nib m0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ ColsAt 64 k S ws cs n slots start out nib m0 st') st := by
  obtain ⟨nib', hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, hmask, hgot, hgotN, houtM,
    houtN, houtAp, hrd, hargD, houtS⟩ := h.pre
  obtain ⟨hlen, htop24, hr9, hnw, hsl, hstart, hout⟩ := hargs
  have hS58 : 5824 ≤ S := by have := frame64_le hS; omega
  have hbase := base64_toNat hst hS58
  have hrspS : S ≤ (rspOf m0).toNat := hst.1
  have htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  set f := reg m0 .rdi with hf
  have hmD : DataFp 64 f nib' (reg m0 .rsi) cs.length (addrOf (maskLabel 64)) :=
    .inr (.inr (.inr (.inl rfl)))
  have hmS : ¬ scratch m0 S (addrOf (maskLabel 64)) := fun hc ↦
    (hrd _ (.inl hmD)).1 (scratchRet_of_scratch' hc)
  let env : Env := { Env.ofMachine st.data [(base64 m0, 5848), (addrOf (maskLabel 64), 1)] with
    roRegions := [1] }
  have hBN : NoWrap (base64 m0) 5848 := by unfold NoWrap; omega
  have hfrM : Mapped m0.dmem (base64 m0) 5848 := frame64_mapped hst hS58 hstart hout
  have hfrD := frame64_not_data hst hS58 htop24 (D := DataFp 64 f nib' (reg m0 .rsi) cs.length)
    (fun p hd ↦ (hrd p (.inl hd)).1) hargD
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ h.mapped _ (hfrM i hi), hBN⟩,
      ⟨fun i hi ↦ h.mapped _ (by
          obtain rfl : i = 0 := by omega
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hmask]; rfl),
        by unfold NoWrap; have := (addrOf (maskLabel 64)).isLt; omega⟩, trivial⟩ ?_
    intro q q' b b' z z' hq hne h1 h2
    have hq2 : q < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' : q' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : q = 0 := by simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    obtain rfl : q' = 1 := by omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    refine apart_of_bytes (by decide) (by decide) fun i hi hin ↦ ?_
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hin
    exact hfrD _ hmD hin
  have hm : Match env sC64 st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show rspOf st.data = base64 m0 + BitVec.ofInt 64 8
    rw [h.rsp]
    rfl
  obtain ⟨hmem3, hrsp3, hr14, hkeep3, hmm0⟩ := wC64_head
  refine (walk_df hp hdk wC64 hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    subst hlf; trivial) h.pc hm).mono fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := hh
  have hsame : ∀ a, st1.data.dmem.get? a = st.data.dmem.get? a := fun a ↦
    hm1.get?_mem0_ro hwf fun ⟨w, hw, _⟩ ↦ by rw [hmem3] at hw; cases hw
  have hrsp1 : rspOf st1.data = base64 m0 + 8#64 := rsp_ptr8 hm1 hrsp3
  have hreg : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], reg st1.data r = reg st.data r :=
    fun r hr ↦ Match.reg_kept hm1 hkeep3 hr
  refine ⟨h.pre, by simp only [frame]; omega, h.nibAt, h.readNib, hpc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, by rw [hdf1]; exact h.df⟩
  · have hfb : frameBytes 64 = 5816 := rfl
    rw [hrsp1, hfb]
    apply BitVec.eq_of_toNat_eq
    rw [show (8#64) = BitVec.ofNat 64 8 from rfl, addN (by omega), hbase,
      KeccakGkr.toNat_sub_of_le (by omega)]
    omega
  · intro j hj q hq
    rw [hsame, hrsp1, base64_add8, show 8 + (colsOff 64 + 64 * j + q) = 152 + 64 * j + q by
      simp only [colsOff]; omega]
    exact h.cols j hj q hq
  · intro i hi
    rw [hsame, hrsp1, base64_add8, show 8 + (wordsOff 64 + i) = 4256 + i by
      simp only [wordsOff]; omega]
    exact h.words i hi
  · have := hm1.regs .r14 _ hr14
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this
    show reg st1.data .r14 = nib + 480#64
    refine this.trans ?_
    show BitVec.ofNat 64 480 + reg st.data .r14 = _
    rw [h.r14, BitVec.add_comm]
  · exact (hreg .r12 (by simp)).trans h.r12
  · show reg st1.data .r15 = rspOf st1.data + BitVec.ofNat 64 (144 + 32)
    rw [hreg .r15 (by simp), h.r15, hrsp1, base64_add8]
  · exact (hreg .rbx (by simp)).trans h.rbx
  · have hv := hm1.vregs .mm0 _ hmm0
    refine mask_eq hv ?_
    show st.data.dmem.get? (addrOf (maskLabel 64) + BitVec.ofNat 64 0) = some 15
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h.same _ hmS, hmask]
  · intro i hi
    have hw : ∀ q ∈ pushWrites64, ∀ a, a = base64 m0 + BitVec.ofNat 64 q.2 →
        WordAt st1.data.dmem a 8 (reg m0 q.1).toNat := fun q hq a ha ↦ by
      subst ha
      exact (h.pushes q hq).of_agree fun j _ ↦ hsame _
    have ha : ∀ x, x ≤ 5824 →
        rspOf m0 - BitVec.ofNat 64 x = base64 m0 + BitVec.ofNat 64 (5824 - x) := fun x hx ↦ by
      apply BitVec.eq_of_toNat_eq
      rw [base64, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat]
      omega
    simp only [pushed, List.length_cons, List.length_nil] at hi
    rw [ha _ (by omega)]
    match i, hi with
    | 0, _ => exact hw (.r15, 5816) (by simp [pushWrites64]) _ rfl
    | 1, _ => exact hw (.r14, 5808) (by simp [pushWrites64]) _ rfl
    | 2, _ => exact hw (.r12, 5800) (by simp [pushWrites64]) _ rfl
    | 3, _ => exact hw (.rbx, 5792) (by simp [pushWrites64]) _ rfl
  · intro r hr hnp
    cases r <;> simp [calleeSaved, pushed] at hr hnp
    · exact (hreg .rbp (by simp)).trans h.rbp
    · exact (hreg .r13 (by simp)).trans h.r13
  · exact fun a ha ↦ (hsame a).trans (h.same a ha)
  · exact fun a ha ↦ by rw [hsame]; exact h.mapped a ha

/-- **`fold_group::<64>`'s head**: from the entry, the cut or a stop. -/
theorem head64 (hp : Placed C64 k) (hdk : DfKept) (hS : frame 64 + S' ≤ S) (hset : MemsetSpec S') :
    HeadSpec 64 k S := by
  intro ws cs n slots start out m0 hpre
  refine (stepA64 hp hdk hS hpre).bind fun st ⟨hpc, hA⟩ ↦ ?_
  refine (loop64 hp hdk 8 0 st (by omega) (by decide) hA hpc).bind fun st2 h2 ↦ ?_
  rcases h2 with hs | ⟨hpc2, h2⟩
  · exact .done _ (.inr hs)
  refine (stepM64 hp hdk hS hset h2 hpc2).bind fun st3 h3 ↦ ?_
  rcases h3 with hs | ⟨nib, hM⟩
  · exact .done _ (.inr hs)
  exact (stepC64 hp hdk hS hM).mono fun _ h ↦ .inl ⟨nib, h⟩

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
