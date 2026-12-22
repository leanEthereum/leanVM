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

/-- **At `memset`'s return**: RSP the frame's offset `8`; the columns at frame offset `160`, the
words' buffer at `672` zero; R14 the nibble entries, R12 `0`, R15 the frame's offset `192`, RBX
`out`; memory the entry's outside the frame. -/
structure AtM [Host] (k S : Nat) (ws : List E) (cs : List K) (n : Nat) (slots : List Nat)
    (start : Nat) (out nib : BitVec 64) (m0 : MachineData) (st : MachineState) : Prop where
  pre : FoldGroupPre 8 S ws cs n slots start out m0
  nibAt : FoldBitFoldAt m0.dmem 8 (reg m0 .rdi) nib ws
  readNib : ∀ p, ReadFp 8 (reg m0 .rdi) nib (reg m0 .rsi) cs.length m0 p →
    ¬ scratchRet m0 S p ∧ ¬ InRange out outBytes p
  pc : st.pc = Host.addrOf (k + 138)
  rsp : rspOf st.data = base8 m0 + 8#64
  cols : ∀ j < 8, ∀ q < 64, st.data.dmem.get? (base8 m0 + BitVec.ofNat 64 (160 + 64 * j + q)) =
    some (colsOf 8 cs.toArray n slots start j q)
  words : ∀ i < 1536, st.data.dmem.get? (base8 m0 + BitVec.ofNat 64 (672 + i)) = some 0
  r14 : reg st.data .r14 = nib
  r12 : reg st.data .r12 = 0#64
  r15 : reg st.data .r15 = base8 m0 + 192#64
  rbx : reg st.data .rbx = out
  rbp : reg st.data .rbp = reg m0 .rbp
  r13 : reg st.data .r13 = reg m0 .r13
  pushes : ∀ q ∈ pushWrites, WordAt st.data.dmem (base8 m0 + BitVec.ofNat 64 q.2) 8 (reg m0 q.1).toNat
  same : SameOutside m0.dmem st.data.dmem (scratch m0 S)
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

/-- **The mask**: four lanes of the byte `15` at the label make `maskYmm`. -/
theorem mask_eq [Kraken.Labels] {env : Env} {z : BitVec 512} (h : VecOk env maskLanes z)
    (h15 : (env.mem0.get? (env.base 1 + BitVec.ofNat 64 0)) = some 15) :
    z.setWidth 256 = maskYmm := by
  have hb : low .W8 (env.load 1 0 1) = 15#8 := by
    apply BitVec.eq_of_toNat_eq
    have := byteOf_load (env := env) (r := 1) (off := 0) (n := 1) (t := 0) (by decide) (by decide)
    rw [h15] at this
    rw [toNat_low]
    have := congrArg UInt8.toNat this
    simp only [byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Option.getD_some] at this
    simpa [UInt8.toNat_ofNat] using this
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_setWidth, maskYmm, getLsbD_ofLanes8 _ _ _ _ hk]
  have hl := h (k / 64) (by omega)
  have hv : vlaneAt maskLanes (k / 64) = rep8 (mkUn .trunc .W8 (.load 1 0 1)) := by
    have h4 : k / 64 < 4 := by omega
    unfold vlaneAt maskLanes mkLanes
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h4]
    rfl
  rw [hv, eval_rep8] at hl
  have := congrArg (fun x ↦ x.getLsbD (k % 64)) hl
  simp only [getLsbD_lane64, getLsbD_rep8bv _ _ (Nat.mod_lt _ (by decide))] at this
  simp only [show k % 64 < 64 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and,
    show 64 * (k / 64) + k % 64 = k by omega, Sym.eval, hb, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 64)]
    at this
  simp only [show k < 256 from hk, decide_true, Bool.true_and]
  exact this

theorem scratchRet_of_scratch' {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch scratchRet InRange at *
  omega

/-- An offset from the frame's offset `8`. -/
theorem base8_add (m0 : MachineData) (x : Nat) :
    base8 m0 + 8#64 + BitVec.ofNat 64 x = base8 m0 + BitVec.ofNat 64 (8 + x) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

variable [Host] {k S S' : Nat}

theorem stepA (hp : Placed C8 k) (hdk : DfKept) (hS : frame 8 + S' ≤ S) {ws : List E}
    {cs : List K} {n : Nat} {slots : List Nat} {start : Nat} {out : BitVec 64} {m0 : MachineData}
    (hpre : FoldGroupPre 8 S ws cs n slots start out m0) :
    Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨ AtA k S ws cs n slots start out m0 st)
      ⟨m0, Kraken.label! (label 8)⟩ := by
  obtain ⟨nib, hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, hmask, hgot, hgotN, houtM,
    houtN, houtAp, hrd, hargD, houtS⟩ := hpre
  obtain ⟨hlen, htop24, hr8, hr9, hout⟩ := hargs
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
      ⟨hlen, htop24, hr8, hr9, hout⟩, hslot, hmask, hgot, hgotN, houtM, houtN, houtAp, hrd, hargD, houtS⟩,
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
/-- **From `memset`'s return to the cut**: R14 moved to the nibble entries' second half, the mask
broadcast. -/
theorem stepC (hp : Placed C8 k) (hdk : DfKept) (hS : frame 8 + S' ≤ S) {ws : List E}
    {cs : List K} {n : Nat} {slots : List Nat} {start : Nat} {out nib : BitVec 64} {m0 : MachineData}
    {st : MachineState} (h : AtM k S ws cs n slots start out nib m0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ ColsAt 8 k S ws cs n slots start out nib m0 st') st := by
  obtain ⟨nib', hst, hdf, hwsl, hbf, hks, hrdx, hrcx, hargs, hslot, hmask, hgot, hgotN, houtM,
    houtN, houtAp, hrd, hargD, houtS⟩ := h.pre
  have hS8 : 2240 ≤ S := by have := hS; simp only [frame] at this; omega
  have hrspS : S ≤ (rspOf m0).toNat := hst.1
  have htop : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hbase : (base8 m0).toNat = (rspOf m0).toNat - 2240 :=
    KeccakGkr.toNat_sub_of_le (by omega)
  set f := reg m0 .rdi with hf
  have hmD : DataFp 8 f nib' (reg m0 .rsi) cs.length (addrOf (maskLabel 8)) := .inr (.inr (.inr (.inl rfl)))
  have hmS : ¬ scratch m0 S (addrOf (maskLabel 8)) := fun hc ↦ (hrd _ (.inl hmD)).1 (scratchRet_of_scratch' hc)
  let env : Env := { Env.ofMachine st.data [(base8 m0, 2248), (addrOf (maskLabel 8), 1)] with
    roRegions := [1] }
  have hBN : NoWrap (base8 m0) 2248 := by unfold NoWrap; omega
  have hfrM : Mapped m0.dmem (base8 m0) 2248 := stack_mapped hst hS8 (by omega)
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi ↦ h.mapped _ (hfrM i hi), hBN⟩,
      ⟨fun i hi ↦ h.mapped _ (by
          obtain rfl : i = 0 := by omega
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hmask]; rfl),
        by unfold NoWrap; have := (addrOf (maskLabel 8)).isLt; omega⟩, trivial⟩ ?_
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
    obtain rfl : i = 0 := by omega
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hin
    exact (hrd _ (.inl hmD)).1 (scratchRet_of_below hst (a := 2240) hS8 hin)
  have hm : Match env sC st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    show rspOf st.data = base8 m0 + BitVec.ofInt 64 8
    rw [h.rsp]
    rfl
  obtain ⟨hmem3, hrsp3, hr14, hkeep3, hmm0⟩ := wC_head
  refine (walk_df hp hdk wC hwf (fun lf hlf ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    subst hlf; trivial) h.pc hm).mono fun st1 ⟨lf, hlf, hh, hdf1⟩ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := hh
  have hsame : ∀ a, st1.data.dmem.get? a = st.data.dmem.get? a := fun a ↦
    hm1.get?_mem0_ro hwf fun ⟨w, hw, _⟩ ↦ by rw [hmem3] at hw; cases hw
  have hrsp1 : rspOf st1.data = base8 m0 + 8#64 := (rsp_ptr8 hm1 hrsp3).trans rfl
  have hreg : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], reg st1.data r = reg st.data r :=
    fun r hr ↦ Match.reg_kept hm1 hkeep3 hr
  refine ⟨h.pre, by simp only [frame]; omega, h.nibAt, h.readNib, hpc1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, by rw [hdf1]; exact h.df⟩
  · rw [hrsp1]
    apply BitVec.eq_of_toNat_eq
    rw [show (8#64) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by omega), hbase,
      KeccakGkr.toNat_sub_of_le (by simp only [frameBytes, pushed, locals, List.length_cons, List.length_nil]; omega)]
    simp only [frameBytes, pushed, locals, List.length_cons, List.length_nil]
    omega
  · intro j hj q hq
    rw [hsame, hrsp1, base8_add, show 8 + (colsOff 8 + 64 * j + q) = 160 + 64 * j + q by
      simp only [colsOff]; omega]
    exact h.cols j hj q hq
  · intro i hi
    rw [hsame, hrsp1, base8_add, show 8 + (wordsOff 8 + i) = 672 + i by simp only [wordsOff]; omega]
    exact h.words i hi
  · have := hm1.regs .r14 _ hr14
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64] at this
    show reg st1.data .r14 = nib + 480#64
    refine this.trans ?_
    show BitVec.ofNat 64 480 + reg st.data .r14 = _
    rw [h.r14, BitVec.add_comm]
  · exact (hreg .r12 (by simp)).trans h.r12
  · show reg st1.data .r15 = rspOf st1.data + BitVec.ofNat 64 (152 + 32)
    rw [hreg .r15 (by simp), h.r15, hrsp1, base8_add]
  · exact (hreg .rbx (by simp)).trans h.rbx
  · have hv := hm1.vregs .mm0 _ hmm0
    refine mask_eq hv ?_
    show st.data.dmem.get? (addrOf (maskLabel 8) + BitVec.ofNat 64 0) = some 15
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h.same _ hmS, hmask]
  · intro i hi
    have hw : ∀ q ∈ pushWrites, ∀ a, a = base8 m0 + BitVec.ofNat 64 q.2 →
        WordAt st1.data.dmem a 8 (reg m0 q.1).toNat := fun q hq a ha ↦ by
      subst ha
      exact (h.pushes q hq).of_agree fun j _ ↦ hsame _
    have ha : ∀ x, x ≤ 2240 → rspOf m0 - BitVec.ofNat 64 x = base8 m0 + BitVec.ofNat 64 (2240 - x) :=
      fun x hx ↦ by
        apply BitVec.eq_of_toNat_eq
        rw [base8, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_sub]
        simp only [BitVec.toNat_ofNat]
        omega
    simp only [pushed, List.length_cons, List.length_nil] at hi
    rw [ha _ (by omega)]
    match i, hi with
    | 0, _ => exact hw (.r15, 2232) (by simp [pushWrites]) _ rfl
    | 1, _ => exact hw (.r14, 2224) (by simp [pushWrites]) _ rfl
    | 2, _ => exact hw (.r12, 2216) (by simp [pushWrites]) _ rfl
    | 3, _ => exact hw (.rbx, 2208) (by simp [pushWrites]) _ rfl
  · intro r hr hnp
    cases r <;> simp [calleeSaved, pushed] at hr hnp
    · exact (hreg .rbp (by simp)).trans h.rbp
    · exact (hreg .r13 (by simp)).trans h.r13
  · exact fun a ha ↦ (hsame a).trans (h.same a ha)
  · exact fun a ha ↦ by rw [hsame]; exact h.mapped a ha

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
