module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head16Cols

/-!
# `fold_group::<16>`'s head: the `BitFold`'s checks, `memset`, the mask (x86-64)

- `stepT`: past the slot loop (`AtPast`), the `BitFold`'s checks and the `memset` of the words'
  buffer (`wT`): a stop, or `memset`'s return (`AtM`).
- `stepC`: the nibble entries' second half, the mask, the columns' upper half (`wC`), at the cut.
- `head16`: `HeadSpec 16`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup.H16

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.FoldGroup
open ProverAsm.Statement.Commit (KsAt UsizeAt off)

@[expose] public section

/-- **At `memset`'s return**: the invariant with the 16 columns, the words' buffer at the frame's
`176` zero, RBX the nibble entries, R15 `0`. -/
structure AtM [Host] (k S : Nat) (ws : List E) (cs : List K) (n : Nat) (slots : List Nat)
    (start : Nat) (out nib : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop
    extends Inv S ws cs n slots start out m0 16 st where
  nibAt : FoldBitFoldAt m0.dmem 16 (reg m0 .rdi) nib ws
  readNib : ∀ p, ReadFp 16 (reg m0 .rdi) nib (reg m0 .rsi) cs.length m0 p →
    ¬ scratchRet m0 S p ∧ ¬ InRange out outBytes p
  pc : st.pc = Host.addrOf (k + 162)
  words : ∀ i < 1536, st.data.dmem.get? (base m0 + BitVec.ofNat 64 (176 + i)) = some 0
  rbx : reg st.data .rbx = nib
  r15 : reg st.data .r15 = 0#64

end

public section

/-- The `BitFold`'s words `32` to `56` are mapped. -/
theorem bitFold_mapped {d : DataMem} {N : Nat} {f nib : BitVec 64} {ws : List E}
    (h : FoldBitFoldAt d N f nib ws) : Mapped d (f + 32#64) 24 := fun i hi ↦ by
  obtain ⟨h32, h40, h48, hfN, -⟩ := h
  rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i by omega) with h' | h' | h'
  · exact UsizeAt.mapped h32 i h'
  · have := UsizeAt.mapped h40 (i - 8) (by omega)
    rwa [show off f 40 + BitVec.ofNat 64 (i - 8) = f + 32#64 + BitVec.ofNat 64 i by
      simp only [off]; bv_omega] at this
  · have := UsizeAt.mapped h48 (i - 16) (by omega)
    rwa [show off f 48 + BitVec.ofNat 64 (i - 16) = f + 32#64 + BitVec.ofNat 64 i by
      simp only [off]; bv_omega] at this

variable [Host] {k S S' : Nat}

/-- **Past the slot loop to `memset`'s return**: the `BitFold`'s checks, the `memset` of the words'
buffer. -/
theorem stepT (hp : Placed C k) (hdk : DfKept) (hS : frame 16 + S' ≤ S) (hset : MemsetSpec S')
    {ws : List E} {cs : List K} {n : Nat} {slots : List Nat} {start : Nat} {out : BitVec 64}
    {m0 : MachineData} {st : MachineState} (h : AtPast k S ws cs n slots start out m0 st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtStop st' ∨ ∃ nib, AtM k S ws cs n slots start out nib m0 st') st := by
  obtain ⟨hI, hpc⟩ := h
  have hpre' := hI.pre
  obtain ⟨nib, hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, hmask, hgot, hgotN, houtM,
    houtN, houtAp, hrd, hargD, houtS⟩ := hpre'
  obtain ⟨hlen, htop24, hnw, hsl, hr9, hout⟩ := hargs
  obtain ⟨hS16, -, hrspS, hbase, hfrM⟩ := frame_facts hS hI.pre
  have hbf' := hbf
  obtain ⟨h32, h40, h48, hfN, hnibN, hnib⟩ := hbf'
  set f := reg m0 .rdi with hf
  have hB : ∀ x < 2800, (base m0 + BitVec.ofNat 64 x).toNat = (base m0).toNat + x :=
    fun x hx ↦ addN (by omega)
  -- the data the walk reads: off the frame and as at the entry
  have hoff : ∀ p, DataFp 16 f nib (reg m0 .rsi) cs.length p →
      ¬ ((base m0).toNat - S' ≤ p.toNat ∧ p.toNat < (base m0).toNat + 2800) := fun p hd ↦
    read_off hst htop24 hS16 hbase (hrd _ (.inl hd)).1 fun h ↦ hargD _ (.inl h) hd
  have hdat : ∀ p, DataFp 16 f nib (reg m0 .rsi) cs.length p → st.data.dmem.get? p = m0.dmem.get? p :=
    fun p hd ↦ hI.same p fun hc ↦ (hrd _ (.inl hd)).1 (scratchRet_of_scratch' hc)
  have hd1 : ∀ i < 24, DataFp 16 f nib (reg m0 .rsi) cs.length (f + 32#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inl (inRange_off (by decide) hi)
  have hd3 : ∀ i < 8, DataFp 16 f nib (reg m0 .rsi) cs.length (gotAddr "memset" + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (.inr (.inr (inRange_off (by decide) hi))))
  -- the walk
  let env : Env := { Env.ofMachine st.data [(base m0, 200), (f + 32#64, 24), (gotAddr "memset", 8)]
    (fun _ ↦ 0) (Host.addrOf (k + 162)).toBitVec with roRegions := [1, 2] }
  have hBN : NoWrap (base m0) 200 := by unfold NoWrap; omega
  have hfr : Mapped st.data.dmem (base m0) 200 := fun j hj ↦ hI.mapped _ (hfrM j (by omega))
  have hwf : env.WFRo := by
    have hN1 : NoWrap (f + 32#64) 24 := by
      have := hfN; unfold NoWrap at this ⊢; rw [addN (by omega)]; omega
    refine Env.wf_of_ro ⟨⟨hfr, hBN⟩, ⟨fun i hi ↦ hI.mapped _ (bitFold_mapped hbf i hi), hN1⟩,
      ⟨fun i hi ↦ hI.mapped _ (hgot.1 i hi), hgotN⟩, trivial⟩ ?_
    intro q q' b b' n n' hq hne h1 h2
    have hq3 : q < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hq3' : q' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : q = 0 := by simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases (show q' = 1 ∨ q' = 2 by omega) with rfl | rfl <;>
      simp only [env, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
    · exact apart_of_outside (by decide) (by decide) (by omega) fun i hi h ↦
        hoff _ (hd1 i hi) (by omega)
    · exact apart_of_outside (by decide) (by decide) (by omega) fun i hi h ↦
        hoff _ (hd3 i hi) (by omega)
  have hm0 : Match env { init [200, 24, 8] [(.rsp, .ptr 0 8)] [] [] [(gotS, 2, 0)] with
      roRegions := [1, 2] } st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show rspOf st.data = base m0 + BitVec.ofInt 64 8
      rw [hI.rsp]
      rfl
    · show (Kraken.Labels.label! "memset@GOTPCREL").toBitVec = gotAddr "memset" + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
  have hgotS : WordAt st.data.dmem (gotAddr "memset") 8 (Kraken.label! "memset").toBitVec.toNat :=
    hgot.of_agree fun i hi ↦ hdat _ (hd3 i hi)
  have hm : Match env sT st.data := (hm0.withKnownBytes fun i hi ↦ by
      have := get?_of_wordAt (env := env) (r := 2) (o := 0)
        (x := (Kraken.Labels.label! "memset").toBitVec)
        (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hgotS) hi
      exact this).withKnownBytes fun i hi ↦ by
    have hfp : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 8) 8 (Sym.eval env (.ptr 1 (-32))).toNat := by
      show WordAt st.data.dmem (base m0 + 8#64) 8 (f + 32#64 + BitVec.ofInt 64 (-32)).toNat
      rw [show BitVec.ofInt 64 (-32) = -32#64 from rfl, BitVec.add_assoc,
        show (32#64 + -32#64) = 0#64 from rfl, BitVec.add_zero]
      exact hI.fp
    exact get?_of_wordAt hfp hi
  have hb0 : env.base 0 = base m0 := rfl
  have hkept : ∀ {m : MachineData} {S : SState}, Match env S m → Kept m0.dmem m.dmem :=
    fun hm' p hp ↦ hm'.kept_ro hwf p (hI.mapped p hp)
  refine Eventually.bind (walk_df hp hdk wT hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl
    · trivial
    · trivial
    · exact (rfl : (Host.addrOf (k + 162)).toBitVec = _)) hpc hm)
    fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl <;> obtain ⟨hm1, -, hpc1⟩ := hh
  · exact Eventually.mono (stopAt hp wP16 (by simp [stopEntries]) (by decide) hBN hpc1
      ((rsp_ptr8 hm1 wT_stops.1).trans (by rw [hb0])) fun j hj ↦ hm1.kept_ro hwf _ (hfr j hj))
      fun _ h ↦ .inl h
  · exact Eventually.mono (stopAt hp wP17 (by simp [stopEntries]) (by decide) hBN hpc1
      ((rsp_ptr8 hm1 wT_stops.2).trans (by rw [hb0])) fun j hj ↦ hm1.kept_ro hwf _ (hfr j hj))
      fun _ h ↦ .inl h
  obtain ⟨hrsp2, hrdi2, hrdx2, hrsi2, hrbx2, hr152, hwr, hkeep2⟩ := wT_memset
  have hrspB : rspOf st1.data = base m0 := by
    show reg st1.data .rsp = _
    rw [reg_ptr0 hm1 hrsp2, hb0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hS'M : Mapped st1.data.dmem (base m0 - BitVec.ofNat 64 S') (S' + 176 + 1536) := by
    have := stack_mapped hst (a := 2784 + S') (n := S' + 1712) (by omega) (by omega)
    rw [show rspOf m0 - BitVec.ofNat 64 (2784 + S') = base m0 - BitVec.ofNat 64 S' by
      apply BitVec.eq_of_toNat_eq
      rw [KeccakGkr.toNat_sub_of_le (by omega), KeccakGkr.toNat_sub_of_le (by omega)]
      omega] at this
    exact fun i hi ↦ hkept hm1 _ (this i hi)
  have h1S : ∀ a, ¬ ((base m0).toNat ≤ a.toNat ∧ a.toNat < (base m0).toNat + 8) →
      ¬ ((base m0).toNat + 32 ≤ a.toNat ∧ a.toNat < (base m0).toNat + 40) →
      st1.data.dmem.get? a = st.data.dmem.get? a := fun a h1 h2 ↦
    hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, hlo, hhi⟩ ↦ by
      obtain ⟨hr, hn⟩ := hwr w hw
      rw [hr] at hb
      cases hb
      omega
  refine memset_leaf (env := env) hset hpc1 hrspB (by rw [reg_ptr0 hm1 hrdi2, hb0]; rfl)
    (by rw [reg_lit hm1 hrdx2]; rfl) (by rw [reg_lit hm1 hrsi2]; rfl) (by decide) (by omega)
    (by omega) hS'M (hdf1.trans hI.df) fun st2 hpc2 hrsp3 hzero hso hsv hkept2 hdf2 ↦ ?_
  have h21 : ∀ a, ¬ ((base m0).toNat - S' ≤ a.toNat ∧ a.toNat < (base m0).toNat + 8) →
      ¬ ((base m0).toNat + 32 ≤ a.toNat ∧ a.toNat < (base m0).toNat + 40) →
      ¬ ((base m0).toNat + 176 ≤ a.toNat ∧ a.toNat < (base m0).toNat + 1712) →
      st2.data.dmem.get? a = st.data.dmem.get? a := fun a h1 h2 h3 ↦
    (hso a (by omega) (by omega)).trans (h1S a (by omega) h2)
  have hkeepR : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14], reg st2.data r = reg st.data r := by
    intro r hr
    rw [hsv r (by simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> rfl)]
    exact Match.reg_kept hm1 hkeep2 hr
  have hagree : ∀ x, 2736 ≤ x ∨ (8 ≤ x ∧ x + 8 ≤ 32) → x + 8 ≤ 2800 → ∀ j < 8,
      st2.data.dmem.get? (base m0 + BitVec.ofNat 64 x + BitVec.ofNat 64 j) =
        st.data.dmem.get? (base m0 + BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun x hx hx' j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have := hB (x + j) (by omega)
    exact h21 _ (by omega) (by omega) (by omega)
  refine .done _ (.inr ⟨nib, ⟨⟨hI.pre, hrsp3, (hkeepR .rbp (by simp)).trans hI.rbp,
    (hkeepR .r12 (by simp)).trans hI.r12, (hkeepR .r13 (by simp)).trans hI.r13,
    (hkeepR .r14 (by simp)).trans hI.r14, hI.fp.of_agree fun j hj ↦ ?_,
    fun q hq ↦ (hI.pushes q hq).of_agree fun j hj ↦ ?_, fun j hj q hq ↦ ?_, fun a ha ↦ ?_,
    fun a ha ↦ hkept2 a (hkept hm1 a ha), hdf2⟩, hbf, hrd, hpc2, hzero, ?_, ?_⟩⟩)
  · have := hagree 8 (.inr (by omega)) (by omega) j hj
    exact this
  · have hq8 : 2736 ≤ q.2 ∧ q.2 + 8 ≤ 2784 := by
      simp only [pushWrites, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hagree q.2 (.inl hq8.1) (by omega) j hj
  · have := hB (1712 + 64 * j + q) (by omega)
    rw [h21 _ (by omega) (by omega) (by omega)]
    exact hI.cols j hj q hq
  · have ha' := ha
    rw [KeccakGkr.scratch_iff hrspS] at ha'
    rw [h21 a (by omega) (by omega) (by omega)]
    exact hI.same a ha
  · -- RBX: the nibble entries' address
    rw [hsv .rbx rfl]
    refine (hm1.regs .rbx _ hrbx2).trans (load_of_wordAt ?_)
    show WordAt st.data.dmem (f + 32#64 + BitVec.ofNat 64 0) 8 nib.toNat
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact (UsizeAt.wordAt h32).of_agree fun i hi ↦ hdat _ (hd1 i (by omega))
  · exact (hsv .r15 rfl).trans (reg_lit hm1 hr152)

/-- **From `memset`'s return to the cut**: RBX the nibble entries' second half, the mask, RDX the
columns' upper half. -/
theorem stepC (hp : Placed C k) (hdk : DfKept) (hS : frame 16 + S' ≤ S) {ws : List E}
    {cs : List K} {n : Nat} {slots : List Nat} {start : Nat} {out nib : BitVec 64}
    {m0 : MachineData} {st : MachineState} (h : AtM k S ws cs n slots start out nib m0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ ColsAt 16 k S ws cs n slots start out nib m0 st') st := by
  have hpre' := h.pre
  obtain ⟨nib', hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, hmask, hgot, hgotN, houtM,
    houtN, houtAp, hrd, hargD, houtS⟩ := hpre'
  obtain ⟨hlen, htop24, hnw, hsl, hr9, hout⟩ := hargs
  obtain ⟨hS16, -, hrspS, hbase, hfrM⟩ := frame_facts hS h.pre
  set f := reg m0 .rdi with hf
  have hmD : DataFp 16 f nib' (reg m0 .rsi) cs.length (addrOf (maskLabel 16)) :=
    .inr (.inr (.inr (.inl rfl)))
  have hmS : ¬ scratch m0 S (addrOf (maskLabel 16)) := fun hc ↦
    (hrd _ (.inl hmD)).1 (scratchRet_of_scratch' hc)
  have hmoff := read_off (S' := S') hst htop24 hS16 hbase (hrd _ (.inl hmD)).1
    fun hc ↦ hargD _ (.inl hc) hmD
  let env : Env := { Env.ofMachine st.data [(base m0, 200), (addrOf (maskLabel 16), 1)] with
    roRegions := [1] }
  have hBN : NoWrap (base m0) 200 := by unfold NoWrap; omega
  have hfr : Mapped st.data.dmem (base m0) 200 := fun j hj ↦ h.mapped _ (hfrM j (by omega))
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨hfr, hBN⟩,
      ⟨fun i hi ↦ h.mapped _ (by
          obtain rfl : i = 0 := by omega
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hmask]; rfl),
        by unfold NoWrap; have := (addrOf (maskLabel 16)).isLt; omega⟩, trivial⟩ ?_
    intro q q' b b' n n' hq hne h1 h2
    have hq2 : q < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' : q' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : q = 0 := by simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    obtain rfl : q' = 1 := by omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact apart_of_outside (by decide) (by decide) (by omega) fun i hi hin ↦ by
      obtain rfl : i = 0 := by omega
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hin
      exact hmoff (by omega)
  have hm : Match env sC st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show rspOf st.data = base m0 + BitVec.ofInt 64 8
    rw [h.rsp]
    rfl
  obtain ⟨hmem3, hrsp3, hrbx3, hrdx3, hkeep3, hmm0⟩ := wC_head
  refine (walk_df hp hdk wC hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    subst hlf; trivial) h.pc hm).mono fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := hh
  have hsame : ∀ a, st1.data.dmem.get? a = st.data.dmem.get? a := fun a ↦
    hm1.get?_mem0_ro hwf fun ⟨w, hw, _⟩ ↦ by rw [hmem3] at hw; cases hw
  have hrsp1 : rspOf st1.data = base m0 + 8#64 := (rsp_ptr8 hm1 hrsp3).trans (h.rsp.symm ▸ rfl)
  have hreg : ∀ r ∈ [Reg64.rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg st.data r :=
    fun r hr ↦ Match.reg_kept hm1 hkeep3 hr
  refine ⟨h.pre, by simp only [frame]; omega, h.nibAt, h.readNib, hpc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, by rw [hdf1]; exact h.df⟩
  · rw [hrsp1]
    apply BitVec.eq_of_toNat_eq
    rw [show (8#64) = BitVec.ofNat 64 8 from rfl, addN (by omega), hbase,
      KeccakGkr.toNat_sub_of_le (by simp only [frameBytes, pushed, locals, List.length_cons, List.length_nil]; omega)]
    simp only [frameBytes, pushed, locals, List.length_cons, List.length_nil]
    omega
  · intro j hj q hq
    rw [hsame, hrsp1, base_add, show 8 + (colsOff 16 + 64 * j + q) = 1712 + 64 * j + q by
      simp only [colsOff]; omega]
    exact h.cols j hj q hq
  · intro i hi
    rw [hsame, hrsp1, base_add, show 8 + (wordsOff 16 + i) = 176 + i by simp only [wordsOff]; omega]
    exact h.words i hi
  · have := hm1.regs .rbx _ hrbx3
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this
    show reg st1.data .rbx = nib + 480#64
    refine this.trans ?_
    show BitVec.ofNat 64 480 + reg st.data .rbx = _
    rw [h.rbx, BitVec.add_comm]
  · exact (hreg .r15 (by simp)).trans h.r15
  · show reg st1.data .rdx = rspOf st1.data + BitVec.ofNat 64 (1704 + 32)
    rw [reg_ptr0 hm1 hrdx3, hrsp1, base_add]
    rfl
  · exact (hreg .r14 (by simp)).trans h.r14
  · have hv := hm1.vregs .mm0 _ hmm0
    refine mask_eq hv ?_
    show st.data.dmem.get? (addrOf (maskLabel 16) + BitVec.ofNat 64 0) = some 15
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h.same _ hmS, hmask]
  · intro i hi
    have hw : ∀ q ∈ pushWrites, ∀ a, a = base m0 + BitVec.ofNat 64 q.2 →
        WordAt st1.data.dmem a 8 (reg m0 q.1).toNat := fun q hq a ha ↦ by
      subst ha
      exact (h.pushes q hq).of_agree fun j _ ↦ hsame _
    have ha : ∀ x, x ≤ 2784 → rspOf m0 - BitVec.ofNat 64 x = base m0 + BitVec.ofNat 64 (2784 - x) :=
      fun x hx ↦ by
        apply BitVec.eq_of_toNat_eq
        rw [base, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat]
        omega
    simp only [pushed, List.length_cons, List.length_nil] at hi
    rw [ha _ (by omega)]
    match i, hi with
    | 0, _ => exact hw (.rbp, 2776) (by simp [pushWrites]) _ rfl
    | 1, _ => exact hw (.r15, 2768) (by simp [pushWrites]) _ rfl
    | 2, _ => exact hw (.r14, 2760) (by simp [pushWrites]) _ rfl
    | 3, _ => exact hw (.r13, 2752) (by simp [pushWrites]) _ rfl
    | 4, _ => exact hw (.r12, 2744) (by simp [pushWrites]) _ rfl
    | 5, _ => exact hw (.rbx, 2736) (by simp [pushWrites]) _ rfl
  · intro r hr hnp
    cases r <;> simp [calleeSaved, pushed] at hr hnp
  · exact fun a ha ↦ (hsame a).trans (h.same a ha)
  · exact fun a ha ↦ by rw [hsame]; exact h.mapped a ha

/-- **`fold_group::<16>`'s head**: from the entry, the cut or a stop. -/
theorem head16 (hp : Placed C k) (hdk : DfKept) (hS : frame 16 + S' ≤ S) (hset : MemsetSpec S') :
    HeadSpec 16 k S := by
  intro ws cs n slots start out m0 hpre
  have hpost : ∀ st, (AtStop st ∨ ∃ nib, AtM k S ws cs n slots start out nib m0 st) →
      Eventually (step1 Host.exe) (fun st ↦
        (∃ nib, ColsAt 16 k S ws cs n slots start out nib m0 st) ∨ AtStop st) st := by
    rintro st (hs | ⟨nib, hM⟩)
    · exact .done _ (.inr hs)
    · exact (stepC hp hdk hS hM).mono fun _ h ↦ .inl ⟨nib, h⟩
  refine (stepA hp hdk hS hset hpre).bind fun st0 h0 ↦ ?_
  refine (stepL1 hp hdk hS h0).bind fun st1 h1 ↦ ?_
  rcases h1 with hs | h1
  · exact .done _ (.inr hs)
  refine (stepL2 hp hdk hS h1).bind fun st2 h2 ↦ ?_
  rcases h2 with ⟨-, h2⟩ | ⟨h, -⟩
  · refine (stepL1 hp hdk hS h2).bind fun st3 h3 ↦ ?_
    rcases h3 with hs | h3
    · exact .done _ (.inr hs)
    refine (stepL2 hp hdk hS h3).bind fun st4 h4 ↦ ?_
    rcases h4 with ⟨h, -⟩ | ⟨-, h4⟩
    · exact absurd h (by decide)
    exact (stepT hp hdk hS hset h4).bind hpost
  · exact absurd h (by decide)

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup.H16
