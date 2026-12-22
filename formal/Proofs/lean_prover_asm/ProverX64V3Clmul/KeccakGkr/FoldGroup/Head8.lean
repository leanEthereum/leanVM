module

public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Head8Exec
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.HeadFacts

/-!
# `fold_group::<8>`'s head (x86-64)

From the entry to the cut (`HeadSpec 8`):

- `stepA`: the prologue and the slot's bounds checks (`wA`): a stop, or the first load with the
  slot's 64 words inside `committed` (`AtA`).
- `stepB`: the columns, the `BitFold`'s checks (`wB`): a stop, or the call of `memset` (`AtB`).
- `stepM`: `memset` zeroes the words' buffer (`AtM`).
- `stepC`: the mask (`wC`), at the cut (`ColsAt`).
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit (KsAt UsizeAt off)

@[expose] public section

/-- The frame's base: `2240` below the entry's RSP. -/
def base8 (m0 : MachineData) : BitVec 64 := rspOf m0 - 2240#64

/-- The slot's word index. -/
def idx8 (slots : List Nat) (n start : Nat) : Nat := slots.getD 0 0 * n + start

/-- **At the first load**: the pushes stored, RSP the frame's offset `8`, RCX the slot's word index,
which with its 64 words is inside `committed`; the other registers the entry's; memory the entry's
outside the pushes. -/
structure AtA [Host] (k S : Nat) (ws : List E) (cs : List K) (n : Nat) (slots : List Nat)
    (start : Nat) (out : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop where
  pre : FoldGroupPre 8 S ws cs n slots start out m0
  pc : st.pc = Host.addrOf (k + 13)
  rsp : rspOf st.data = base8 m0 + 8#64
  rcx : reg st.data .rcx = BitVec.ofNat 64 (idx8 slots n start)
  fits : idx8 slots n start + 64 ≤ cs.length
  regs : ∀ r ∈ [Reg64.rdx, .rbx, .rbp, .rsi, .rdi, .r8, .r9, .r12, .r13, .r14, .r15],
    reg st.data r = reg m0 r
  pushes : ∀ q ∈ pushWrites, WordAt st.data.dmem (base8 m0 + BitVec.ofNat 64 q.2) 8 (reg m0 q.1).toNat
  same : SameOutside m0.dmem st.data.dmem (InRange (base8 m0 + 2208#64) 32)
  mapped : Kept m0.dmem st.data.dmem
  df : st.data.df = false

end

public section

theorem rsp_ptr8 [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    (h : S.reg .rsp = some (.ptr 0 8)) : rspOf m = env.base 0 + 8#64 := by
  have := hm.regs .rsp _ h
  simp only [Sym.eval] at this
  exact this

/-- At a panic's block with RSP the frame's offset `8`, the frame mapped: the machine stops. -/
theorem stop_at [Host] {k : Nat} {j j' : Nat} {cs : List (SBool × Bool)} {S : SState} {l : Label}
    (hp : Placed C8 k) (hw : run C8 (jumpTable C8) [] j stackS = some [⟨cs, S, .call l j'⟩])
    (hl : l ∈ stopEntries) {B : BitVec 64} (hBN : NoWrap B 2248) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) (hrsp : rspOf st.data = B + 8#64)
    (hM : Mapped st.data.dmem B 2248) :
    Eventually (step1 Host.exe) AtStop st := by
  have e : rspOf st.data - 8#64 = B := by rw [hrsp, BitVec.add_sub_cancel]
  exact stop_block hp hw hl hpc (by rw [e]; exact fun i hi ↦ hM i (by omega))
    (by rw [e]; unfold NoWrap at hBN ⊢; omega)

variable [Host] {k S S' : Nat}

theorem stepA (hp : Placed C8 k) (hdk : DfKept) (hS : frame 8 + S' ≤ S) {ws : List E}
    {cs : List K} {n : Nat} {slots : List Nat} {start : Nat} {out : BitVec 64} {m0 : MachineData}
    (hpre : FoldGroupPre 8 S ws cs n slots start out m0) :
    Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨ AtA k S ws cs n slots start out m0 st)
      ⟨m0, Kraken.label! (label 8)⟩ := by
  obtain ⟨nib, hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, hmask, hgot, hgotN, houtM,
    houtN, houtAp, hrd, hargD, houtS⟩ := hpre
  obtain ⟨hlen, hr8, hr9, hout⟩ := hargs
  obtain ⟨h32, h40, h48, hfN, hnibN, hnib⟩ := hbf
  have hS8 : 2240 ≤ S := by have := hS; simp only [frame] at this; omega
  have hrspS : S ≤ (rspOf m0).toNat := hst.1
  have htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hbase : (base8 m0).toNat = (rspOf m0).toNat - 2240 :=
    KeccakGkr.toNat_sub_of_le (by omega)
  set f := reg m0 .rdi with hf
  let env : Env := { Env.ofMachine m0 [(base8 m0, 2248), (f + 32#64, 24)] with roRegions := [1] }
  have hfr : ∀ p, InRange (base8 m0) 2248 p → scratchRet m0 S p := fun p h ↦
    scratchRet_of_below hst hS8 h
  have hf32 : (f + 32#64).toNat = f.toNat + 32 := by
    have := hfN; unfold NoWrap at this; bv_omega
  have hbfM : Mapped m0.dmem (f + 32#64) 24 := fun i hi ↦ by
    rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i by omega) with h | h | h
    · exact UsizeAt.mapped h32 i h
    · have := UsizeAt.mapped h40 (i - 8) (by omega)
      rwa [show off f 40 + BitVec.ofNat 64 (i - 8) = f + 32#64 + BitVec.ofNat 64 i by
        simp only [off]; bv_omega] at this
    · have := UsizeAt.mapped h48 (i - 16) (by omega)
      rwa [show off f 48 + BitVec.ofNat 64 (i - 16) = f + 32#64 + BitVec.ofNat 64 i by
        simp only [off]; bv_omega] at this
  have hwf : env.WFRo := by
    have hN0 : NoWrap (base8 m0) 2248 := by unfold NoWrap; omega
    have hN1 : NoWrap (f + 32#64) 24 := by
      have := hfN; unfold NoWrap at this ⊢; omega
    refine Env.wf_of_ro ⟨⟨stack_mapped hst hS8 (by omega), hN0⟩, ⟨hbfM, hN1⟩, trivial⟩ ?_
    intro q q' b b' n n' hq hne h1 h2
    have hq2 : q < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' : q' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : q = 0 := by simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    obtain rfl : q' = 1 := by omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    refine apart_of_bytes (by decide) (by decide) fun i hi hin ↦ ?_
    have hd : DataFp 8 f nib (reg m0 .rsi) cs.length (f + 32#64 + BitVec.ofNat 64 i) :=
      .inl (by rw [show off f 32 = f + 32#64 from rfl]; exact inRange_off (by decide) hi)
    exact (hrd _ (.inl hd)).1 (hfr _ hin)
  have hm : Match env sA m0 := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show rspOf m0 = base8 m0 + BitVec.ofInt 64 2240
      rw [show BitVec.ofInt 64 2240 = 2240#64 from rfl, base8, BitVec.sub_add_cancel]
    · show f = f + 32#64 + BitVec.ofInt 64 (-32)
      rw [show BitVec.ofInt 64 (-32) = -32#64 from rfl, BitVec.add_assoc,
        show (32#64 + -32#64) = 0#64 from rfl, BitVec.add_zero]
  have hb0 : env.base 0 = base8 m0 := rfl
  have hBN : NoWrap (base8 m0) 2248 := by unfold NoWrap; omega
  have hkept : ∀ {m : MachineData} {S : SState}, Match env S m → Kept m0.dmem m.dmem :=
    fun hm' ↦ hm'.kept_ro hwf
  have hfrM : Mapped m0.dmem (base8 m0) 2248 := stack_mapped hst hS8 (by omega)
  have hidx : (Sym.bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .rcx) (.reg .r8))).eval env =
      BitVec.ofNat 64 (idx8 slots n start) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show NativeRustcX64.reg m0 .r9 + NativeRustcX64.reg m0 .rcx * NativeRustcX64.reg m0 .r8 = _
    have e : ∀ (x : BitVec 64) (v : Nat), x.toNat = v → x = BitVec.ofNat 64 v := fun x v h ↦ by
      rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [e _ _ hr9, e _ _ hrcx, e _ _ hr8, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, idx8,
      Nat.mul_comm n, Nat.add_comm]
  have hidxLt : idx8 slots n start < 2 ^ 64 := hslot _ (by
    have : 0 < slots.length := by rw [hlen]; decide
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this])
  have hrdxE : (Sym.reg .rdx).eval env = BitVec.ofNat 64 cs.length := by
    show NativeRustcX64.reg m0 .rdx = _
    rw [← hrdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcsLt : cs.length < 2 ^ 64 := by rw [← hrdx]; exact (NativeRustcX64.reg m0 .rdx).isLt
  have hpc0 : Kraken.label! (label 8) = Host.addrOf (k + 0) :=
    hp.label (l := label 8) (j := 0) (by decide)
  refine Eventually.bind (walk_df hp hdk wA hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> trivial) hpc0 hm)
    fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl <;> obtain ⟨hm1, hc, hpc1⟩ := hh
  · exact Eventually.mono (stop_at hp wP13 (by simp [stopEntries]) hBN hpc1
      ((rsp_ptr8 hm1 wA_stops).trans (by rw [hb0])) fun i hi ↦ hkept hm1 _ (hfrM i hi)) fun _ h ↦ .inl h
  · exact Eventually.mono (stop_at hp wP2 (by simp [stopEntries]) hBN hpc1
      ((rsp_ptr8 hm1 wA_at13.2.2.1).trans (by rw [hb0])) fun i hi ↦ hkept hm1 _ (hfrM i hi)) fun _ h ↦ .inl h
  · obtain ⟨hpush, hwr, hrsp1, hrcx1, hkeep1, hrdi1⟩ := wA_at13
    have hsubE : (Sym.bin .sub .W64 (.reg .rdx)
        (.bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .rcx) (.reg .r8)))).eval env =
        BitVec.ofNat 64 cs.length - BitVec.ofNat 64 (idx8 slots n start) := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at hidx hrdxE ⊢
      rw [hidx, hrdxE]
    simp only [CondsOk, AllOf, SBool.eval, CmpOp.apply, low_W64, and_true, Bool.or_eq_false_iff,
      hidx, hrdxE, hsubE] at hc
    obtain ⟨⟨hlt63, heq63⟩, hge⟩ := hc
    have hle : idx8 slots n start ≤ cs.length := by
      rw [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hcsLt, Nat.mod_eq_of_lt hidxLt] at hge
      omega
    have hsub : (BitVec.ofNat 64 cs.length - BitVec.ofNat 64 (idx8 slots n start)).toNat =
        cs.length - idx8 slots n start := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcsLt,
        Nat.mod_eq_of_lt hidxLt]
      omega
    have hfits : idx8 slots n start + 64 ≤ cs.length := by
      rw [BitVec.ult, decide_eq_false_iff_not, hsub] at hlt63
      have h63 : cs.length - idx8 slots n start ≠ 63 := fun h ↦ by
        rw [beq_eq_false_iff_ne] at heq63
        exact heq63 (BitVec.eq_of_toNat_eq (by rw [hsub, h]; rfl))
      simp only [Sym.eval, BitVec.toNat_ofNat] at hlt63
      rw [show (63 : Nat) % 2 ^ Width.W64.bits = 63 from rfl] at hlt63
      omega
    have hregs : ∀ r ∈ [Reg64.rdx, .rbx, .rbp, .rsi, .rdi, .r8, .r9, .r12, .r13, .r14, .r15],
        NativeRustcX64.reg st1.data r = NativeRustcX64.reg m0 r := by
      intro r hr
      by_cases hrdi : r = .rdi
      · subst hrdi
        have := hm1.regs .rdi _ hrdi1
        simp only [Sym.eval] at this
        refine this.trans ?_
        show f + 32#64 + BitVec.ofInt 64 (-32) = f
        rw [show BitVec.ofInt 64 (-32) = -32#64 from rfl, BitVec.add_assoc,
          show (32#64 + -32#64) = 0#64 from rfl, BitVec.add_zero]
      · exact Match.reg_kept hm1 hkeep1 (by simp at hr ⊢; tauto)
    have hwrIn : ∀ a, Written env wA.S1 a → InRange (base8 m0 + 2208#64) 32 a := by
      rintro a ⟨w, hw, b, sz, hb, h1, h2⟩
      obtain ⟨hr, ho, hn⟩ := hwr w hw
      rw [hr] at hb
      cases hb
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by
        rw [show base8 m0 + 2208#64 = base8 m0 + BitVec.ofNat 64 2208 from rfl,
          toNat_add_ofNat _ _ (by omega)]; omega),
        show base8 m0 + 2208#64 = base8 m0 + BitVec.ofNat 64 2208 from rfl,
        toNat_add_ofNat _ _ (by omega)]
      omega
    refine .done _ (.inr ⟨⟨nib, hst, hdf, hwsl, ⟨h32, h40, h48, hfN, hnibN, hnib⟩, hks, hrdx, hrcx,
      ⟨hlen, hr8, hr9, hout⟩, hslot, hmask, hgot, hgotN, houtM, houtN, houtAp, hrd, hargD, houtS⟩,
      hpc1, (rsp_ptr8 hm1 hrsp1).trans (by rw [hb0]), ?_, hfits, hregs, ?_,
      fun a ha ↦ (hm1.get?_mem0_ro hwf fun hw ↦ ha (hwrIn a hw)), hkept hm1,
      by rw [hdf1]; exact hdf⟩)
    · have := hm1.regs .rcx _ hrcx1
      exact this.trans hidx
    · intro q hq
      have hq8 : q.2 + 8 ≤ 2248 := by
        simp only [pushWrites, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> decide
      exact wordAt_of_byteOfs (hm1.bytesAt_write (b := base8 m0) (sz := 2248) rfl hq8 (hpush q hq))
end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
