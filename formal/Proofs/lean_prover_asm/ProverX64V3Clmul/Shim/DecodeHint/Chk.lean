module

public import ProverX64V3Clmul.Shim.DecodeHint.Tail
public meta import ProverX64V3Clmul.Shim.DecodeHint.Cuts
public meta import Elf.X64.Sym.WalkCmd

/-!
# `decode_hint`: the check of the unused words

At `chk` (`.LBB18_61`'s test of a word, directive `290`) the hint is built in registers
(`fldsOf`), R9 the offset `8 j` of the next word to check, the words from `2 + used` to `j` zero
(`ChkP`). Its walk (`wChk`): the last word zero, the hint stored (`stored_of`) and the return
(`ok_done`); another word zero, `chk` again; a word not zero, the status `BAD_INPUT` and the jump
through `.LJTI18_1` on the tag (`relJt_jump`) to the hint's free, `jE t` (`ErrP`): `.LBB18_116`
(`543`) returns, `.LBB18_64` (`300`) frees a `Vec`'s buffer, `.LBB18_110` (`514`) `Print`'s
label's, each by the tail call of `free` (`free_done`) when it has one. `chk_final`: from `chk`,
`decode_hint`'s end.
-/

namespace ProverX64V3Clmul.Shim.DecodeHint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent objAddrs frameRs NoH RtAt okq WrIn handed_kept)
open ProverX64V3Clmul.Shim.Start (DecodeHintPre StatusRHintAt recWords)
open ProverX64V3Clmul.Shim.StartK (DecodeHintPost)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At eval_eqn eval_eq0 toNat_trunc32 eval_orhl_lo
  eval_orhl_hi eval_lohi_lo eval_lohi_hi eval_or eval_not)
open ProverAsm.Model.End (fieldOf vecBlock)
open ProverAsm.Model.End.Repr (restrict restrict_of_mem)
open ProverAsm.Model.Shim (Consumes badInput)
open ProverAsm.Runtime.X64.FinishGrow (inRange_nat)
open ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint (code)

set_option Elab.async false

@[expose] public section

sym_walk wChk := run code (jumpTable code) cuts chk.i chk.S
sym_walk wJ543 := run code (jumpTable code) cuts (jE 543).i (jE 543).S
sym_walk wJ300 := run code (jumpTable code) cuts (jE 300).i (jE 300).S
sym_walk wJ514 := run code (jumpTable code) cuts (jE 514).i (jE 514).S

/-- The hint's words in `chk`'s ghosts. -/
def fldsOf (g : Nat → BitVec 64) : Flds :=
  ⟨(g 29).toNat, (g 23).toNat % 2 ^ 32, (g 24).toNat % 2 ^ 32, (g 25).toNat % 2 ^ 32,
    (g 26).toNat % 2 ^ 32, (g 27).toNat % 2 ^ 32, (g 22).toNat, (g 30).toNat⟩

/-- The slice of sizes at `arm` in `d`: `rest` left, past the sizes used. -/
def ArmAt (m0 : MachineData) (arms rest : List Nat) (d : DataMem) : Prop :=
  fieldOf d (reg m0 .r8) 1 = rest.length ∧
    fieldOf d (reg m0 .r8) 0 = (fieldOf m0.dmem (reg m0 .r8) 0 + 8 * (arms.length - rest.length)) % 2 ^ 64

/-- The hint's block: live, handed out, at a pointer not null and of bytes. -/
def BlkOk (S : Nat) (σ0 σ1 : RtState) (m0 d : MachineData) (f : Flds) : Prop :=
  σ1.live = blkOf f ++ σ0.live ∧ ∀ b ∈ blkOf f, Handed S σ0 σ1 (fun _ ↦ False) m0 d b.1 b.2 ∧
    b.1 ≠ 0 ∧ 0 < b.2

/-- **At `chk`**: the runtime at `σ1`; the match on the kind gave the hint `h`, using `used` words,
on the answers `orc`; R9 at word `j`, the words from `2 + used` before it zero; the hint's words in
the registers (`fldsOf`), its buffers in memory, its block live. -/
def ChkP [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (names : List String) (arms : List Nat)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ1 orc h used rest j, RtH rt σ0 m0 σ1 d ∧ NoGift σ0 σ1 m0 ∧
    Consumes (armPart (recOf (w m0)) names arms) orc (.ok (h, used, rest)) ∧
    (g 28).toNat = 8 * j ∧ 2 + used ≤ j ∧ j < 11 ∧ (∀ i, 2 + used ≤ i → i < j → w m0 i = 0) ∧
    (g 29).toNat < 16 ∧ (g 24).toNat < 2 ^ 32 ∧ HintAt (fldsOf g) d.dmem h ∧
    BlkOk S σ0 σ1 m0 d (fldsOf g) ∧ ArmAt m0 arms rest d.dmem

/-- `.LJTI18_1`'s targets' directives, by tag. -/
def jt1At : List Nat := [543, 543, 543, 543, 300, 543, 300, 300, 543, 543, 543, 543, 543, 543, 543, 514]

/-- **At a free of the hint** (`jE t`): the status `BAD_INPUT` at `out`, the runtime at `σ1`, the
hint's block live, `t` its tag's target. -/
def ErrP [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (names : List String) (arms : List Nat)
    (m0 : MachineData) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ1 orc, RtH rt σ0 m0 σ1 d ∧ NoGift σ0 σ1 m0 ∧
    Consumes (ProverAsm.Model.Shim.decodeHint (recOf (w m0)) names arms) orc (.error badInput) ∧
    StatusRHintAt d.dmem (reg m0 .rdi) (.error badInput) ∧ (g 29).toNat < 16 ∧ (g 24).toNat < 2 ^ 32 ∧
    jt1At.getD (g 29).toNat 0 = t ∧ BlkOk S σ0 σ1 m0 d (fldsOf g)

end

public section

/-! ## Arithmetic -/

theorem hi32_lt (x : BitVec 64) : x.toNat / 2 ^ 32 < 2 ^ 32 :=
  Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact x.isLt)

theorem add_small [Kraken.Labels] (x : BitVec 64) (n : Nat) (h : x.toNat + n < 2 ^ 32) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 n)).toNat = x.toNat + n := by
  show (ext .W64 (low .W64 x + low .W64 (BitVec.ofNat 64 n))).toNat = _
  rw [low_W64, low_W64, ext_W64, toNat_add_ofNat _ _ (Nat.lt_trans h (Nat.pow_lt_pow_right
    (by decide) (by decide)))]

/-- A word is its halves. -/
theorem halves (v : Nat) : v = v % 2 ^ 32 + v / 2 ^ 32 * 2 ^ 32 := by omega

theorem lt64_of_halves {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a + b * 2 ^ 32 < 2 ^ 64 :=
  calc a + b * 2 ^ 32 ≤ (2 ^ 32 - 1) + (2 ^ 32 - 1) * 2 ^ 32 :=
        Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega))
    _ < 2 ^ 64 := by decide

theorem fldsOf_w16 (g : Nat → BitVec 64) : (fldsOf g).w16 < 2 ^ 64 :=
  lt64_of_halves (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem ofNat_ne0 {p : Nat} (hp : p ≠ 0) (hlt : p < 2 ^ 64) : BitVec.ofNat 64 p ≠ 0 := fun h ↦
  hp (by have := congrArg BitVec.toNat h; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this)

theorem or_eq0 {a b : Nat} : a ||| b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h ↦ ⟨by have := @Nat.left_le_or a b; omega, by have := @Nat.right_le_or a b; omega⟩,
    fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩

/-! ## The hint's block -/

theorem vecBlock_pos {size cap ptr : Nat} (hp : ptr ≠ 0) (hlt : ptr < 2 ^ 64) (hs : 0 < size) :
    ∀ b ∈ vecBlock size cap ptr, b.1 ≠ 0 ∧ 0 < b.2 := by
  intro b hb
  unfold vecBlock at hb
  split at hb
  · cases hb
  · rw [List.mem_singleton] at hb
    subst hb
    exact ⟨ofNat_ne0 hp hlt, Nat.mul_pos hs (Nat.pos_of_ne_zero ‹_›)⟩

/-- **The hint's block** is at a pointer not null, of bytes. -/
theorem blk_pos {f : Flds} {d : DataMem} {h : ProverAsm.Model.Execute.RHint} (hh : HintAt f d h)
    (h24 : f.w24 < 2 ^ 64) (h16 : f.w16 < 2 ^ 64) : ∀ b ∈ blkOf f, b.1 ≠ 0 ∧ 0 < b.2 := by
  intro b hb
  cases h
  case allocArm =>
    obtain ⟨ht, -, -, -, hv⟩ := hh
    simp only [blkOf, ht] at hb
    exact vecBlock_pos hv.2.2.1 h24 (by decide) b hb
  case witnessStack =>
    obtain ⟨ht, -, -, -, hv⟩ := hh
    simp only [blkOf, ht] at hb
    exact vecBlock_pos hv.2.2.1 h24 (by decide) b hb
  case witnessHeap =>
    obtain ⟨ht, -, -, -, -, hv⟩ := hh
    simp only [blkOf, ht] at hb
    exact vecBlock_pos hv.2.2.1 h24 (by decide) b hb
  case print =>
    obtain ⟨ht, -, -, -, hne, -⟩ := hh
    simp only [blkOf, ht] at hb
    exact vecBlock_pos hne h16 (by decide) b hb
  all_goals simp only [blkOf, hh.1, List.not_mem_nil] at hb

/-- A tag with no block. -/
theorem blkOf_nil {f : Flds} (h4 : f.tag ≠ 4) (h6 : f.tag ≠ 6) (h7 : f.tag ≠ 7) (h15 : f.tag ≠ 15) :
    blkOf f = [] := by
  unfold blkOf
  split <;> first | rfl | (exfalso; omega)

/-! ## The stored hint -/

/-- **`.LBB18_65`'s stores**: the tag and `u32` at `0` and `4`, the words at `8` to `32`, give the
words `f`. -/
theorem stored_of [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d)
    {b : BitVec 64} (hr : env.regions[1]? = some (b, 40)) (hmap : Mapped d.dmem b 40)
    {vt v4 v8 v16 v24 v32 : Sym} {f : Flds}
    (h0 : ∀ i < 4, findWrite 1 (0 + i) Sy.mem = some (vt, 0 + i))
    (h4 : ∀ i < 4, findWrite 1 (4 + i) Sy.mem = some (v4, 0 + i))
    (h8 : ∀ i < 8, findWrite 1 (8 + i) Sy.mem = some (v8, i))
    (h16 : ∀ i < 8, findWrite 1 (16 + i) Sy.mem = some (v16, i))
    (h24 : ∀ i < 8, findWrite 1 (24 + i) Sy.mem = some (v24, i))
    (h32 : ∀ i < 8, findWrite 1 (32 + i) Sy.mem = some (v32, i))
    (et : (vt.eval env).toNat % 2 ^ 32 = f.tag) (e4 : (v4.eval env).toNat % 2 ^ 32 = f.u4)
    (e8 : (v8.eval env).toNat % 2 ^ 32 = f.u8) (e12 : (v8.eval env).toNat / 2 ^ 32 % 2 ^ 32 = f.u12)
    (e16 : (v16.eval env).toNat % 2 ^ 32 = f.u16)
    (e20 : (v16.eval env).toNat / 2 ^ 32 % 2 ^ 32 = f.u20)
    (e24 : (v24.eval env).toNat = f.w24) (e32 : (v32.eval env).toNat = f.w32) :
    Stored d.dmem b f := by
  have lo : ∀ (o : Nat) (v : Sym), o + 8 ≤ 40 → (∀ i < 8, findWrite 1 (o + i) Sy.mem = some (v, i)) →
      u32At d.dmem b o = (v.eval env).toNat % 2 ^ 32 := fun o v ho hf ↦ by
    rw [u32_out hm hr (o := o) (s := 0) (by omega) fun i hi ↦ by
      simpa only [Nat.zero_add] using hf i (by omega)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  have hi : ∀ (o : Nat) (v : Sym), o + 8 ≤ 40 → (∀ i < 8, findWrite 1 (o + i) Sy.mem = some (v, i)) →
      u32At d.dmem b (o + 4) = (v.eval env).toNat / 2 ^ 32 % 2 ^ 32 := fun o v ho hf ↦ by
    rw [u32_out hm hr (o := o + 4) (s := 4) (by omega) fun i hi ↦ by
      have := hf (4 + i) (by omega)
      rwa [show o + (4 + i) = o + 4 + i by omega] at this]
  have w : ∀ (o : Nat) (v : Sym), o + 8 ≤ 40 → (∀ i < 8, findWrite 1 (o + i) Sy.mem = some (v, i)) →
      u64At d.dmem b o = (v.eval env).toNat := fun o v ho hf ↦ u64_out hm hr ho hf
  have split : ∀ v : Sym, (v.eval env).toNat =
      (v.eval env).toNat % 2 ^ 32 + (v.eval env).toNat / 2 ^ 32 % 2 ^ 32 * 2 ^ 32 := fun v ↦ by
    rw [Nat.mod_eq_of_lt (hi32_lt _)]
    exact halves _
  refine ⟨hmap, ?_, ?_, lo 8 v8 (by decide) h8 |>.trans e8, hi 8 v8 (by decide) h8 |>.trans e12,
    lo 16 v16 (by decide) h16 |>.trans e16, hi 16 v16 (by decide) h16 |>.trans e20,
    (lo 24 v24 (by decide) h24).trans (by rw [e24]), (hi 24 v24 (by decide) h24).trans (by rw [e24]),
    (lo 32 v32 (by decide) h32).trans (by rw [e32]), (hi 32 v32 (by decide) h32).trans (by rw [e32]),
    (w 8 v8 (by decide) h8).trans (by rw [split v8, e8, e12]),
    (w 16 v16 (by decide) h16).trans (by rw [split v16, e16, e20]),
    (w 24 v24 (by decide) h24).trans e24, (w 32 v32 (by decide) h32).trans e32⟩
  · rw [u32_out hm hr (o := 0) (s := 0) (by decide) h0]
    simpa only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] using et
  · rw [u32_out hm hr (o := 4) (s := 0) (by decide) h4]
    simpa only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] using e4

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {names : List String} {arms : List Nat}
  {m0 : MachineData} {k : Nat}

omit [Host] in
/-- **The arm slice in memory that agrees on it.** -/
theorem ArmAt.congr {rest : List Nat} {d d' : DataMem} (h : ArmAt m0 arms rest d)
    (he : Agree d d' (reg m0 .r8) 16) : ArmAt m0 arms rest d' := by
  obtain ⟨h1, h0⟩ := h
  refine ⟨Eq.trans ?_ h1, Eq.trans ?_ h0⟩
  · exact (he.sub (k := 8) (m := 8) (by decide)).word
  · exact (he.sub (k := 0) (m := 8) (by decide)).word

/-- `arm`'s bytes are off the stack. -/
theorem arm_not_scr (hpre : DecodeHintPre rt S σ0 names arms m0) {i : Nat} (hi : i < 16) :
    ¬ scratchRet m0 S (reg m0 .r8 + BitVec.ofNat 64 i) := fun hs ↦ by
  obtain ⟨-, hnw, hap, -⟩ := hpre.1.2.2.1 (reg m0 .r8, 16) (by simp [objAddrs])
  obtain ⟨hS0, hS1, -⟩ := hpre.1.2.1.1
  unfold NoWrap at hnw
  unfold Apart at hap
  dsimp only at hnw hap
  unfold scratchRet at hs
  rw [inRange_iff (by rw [ProverAsm.Runtime.X64.FinishGrow.rsp_sub hS0]; omega),
    ProverAsm.Runtime.X64.FinishGrow.rsp_sub hS0, toNat_add_ofNat _ _ (by omega)] at hs
  rw [ProverAsm.Runtime.X64.FinishGrow.rsp_sub hS0] at hap
  omega

/-! ## A successful return -/

section
variable {c : Cut2} {ex : List (BitVec 64 × Nat)} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {lim : List (Nat × Nat × Nat)}

/-- **A `ret` leaf that stores the hint**: the words `f` at `out` hold `h`, its block handed out
and live, the slice at `arm` past the sizes used, `decodeHint` giving `h` and `rest`: `Done`. -/
theorem ok_done (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) H c P g st (rtRel σ0.own)) (hH : ∀ a, H g a → Unm m0 a)
    (hreg : (c.envAt k g st.data).regions = regs8 m0 ++ ex)
    (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk frameSize c.toCut Sy (.var 16) lim = true)
    (hL : (c.dirty ++ lim).all (okq frameSize objs [1, 2]) = true)
    (hL' : (c.dirty ++ lim).all (fun q => q.1 != 0 || decide (q.2.2 ≤ frameSize)) = true)
    (hlimq : lim.all (okq frameSize objs [1]) = true) (hdf : st.data.df = false) {σ1 : RtState}
    (hrt : RtH rt σ0 m0 σ1 st.data)
    (hng : NoGift σ0 σ1 m0) {f : Flds} {h : ProverAsm.Model.Execute.RHint} {rest : List Nat}
    {orc : List Bool} (hst : Stored st'.data.dmem (reg m0 .rdi) f)
    (hh : HintAt f st.data.dmem h) (hblk : BlkOk S σ0 σ1 m0 st.data f)
    (harm : ArmAt m0 arms rest st.data.dmem)
    (hdec : Consumes (ProverAsm.Model.Shim.decodeHint (recOf (w m0)) names arms) orc (.ok (h, rest))) :
    Done rt S σ0 names arms m0 st' := by
  obtain ⟨h1, h2, hdf', hrt', hpost, hk⟩ := exit8 hpre hS (wr := [1, 2]) (by decide) hA hreg hm hpc hok hL
    hL' hdf hrt
  have hwl : writesWithin Sy lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  have keep := fun a hs ho ↦ leaf_keep (a := a) hpre hS hA hreg hm hwl hlimq hs ho
  have hag : ∀ b ∈ blkOf f, Agree st.data.dmem st'.data.dmem b.1 b.2 := fun b hb i hi ↦
    keep _ ((hblk.2 b hb).1.2.2 i hi).2.2 (blk_off_out hpre hS (hblk.2 b hb).1 hi (le_refl _))
  have hrb : ProverAsm.Model.End.rhintBlocks st'.data.dmem (reg m0 .rdi) = blkOf f :=
    rhintBlocks_of_stored hst
  have hnwo : NoWrap (reg m0 .rdi) 40 := (hpre.1.2.2.1 (reg m0 .rdi, 40) (by simp [objAddrs])).2.1
  have hres : ∀ b ∈ (reg m0 .rdi, 40) :: blkOf f,
      Agree st'.data.dmem (restrict st'.data.dmem ((reg m0 .rdi, 40) :: blkOf f)) b.1 b.2 := by
    intro b hb i hi
    have hnw : NoWrap b.1 b.2 := by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hnwo
      · exact (hblk.2 b hb).1.2.1
    unfold NoWrap at hnw
    exact restrict_of_mem hb hi (by omega)
  have harm' : ArmAt m0 arms rest st'.data.dmem := harm.congr fun i hi ↦
    keep _ (arm_not_scr hpre hi) (arm_off_out hpre hi)
  refine ⟨h1, h2, hdf', σ1, post_of hH hpost, hng, hrt'.2, orc, .ok (h, rest), hdec, ?_, harm'.1, harm'.2,
    ?_, ?_⟩
  · show ProverAsm.Model.End.Repr.RHintAt _ _ h
    rw [hrb]
    exact rhintAt_of_stored (hst.congr (hres _ (List.mem_cons_self ..)))
      ((hh.congr hag).congr fun b hb ↦ hres b (List.mem_cons_of_mem _ hb))
  · rw [hrb]
    exact fun b hb ↦ handed_kept (hblk.2 b hb).1 hk
  · rw [hrb]
    exact hblk.1

end

/-! ## The jump through `.LJTI18_1` -/

omit [Host] in
theorem jt1_code : ∀ t < 16, ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint.code[jt1At.getD t 0]? = some (.label (decodeHintErrJt.getD t "")) := by
  decide +kernel

omit [Host] in
theorem jt1At_cases : ∀ t < 16, jt1At.getD t 0 = 543 ∨ jt1At.getD t 0 = 300 ∨
    jt1At.getD t 0 = 514 := by decide

omit [Host] in
theorem jt1At_543 : ∀ t < 16, jt1At.getD t 0 = 543 → t ≠ 4 ∧ t ≠ 6 ∧ t ≠ 7 ∧ t ≠ 15 := by decide

omit [Host] in
theorem jt1At_300 : ∀ t < 16, jt1At.getD t 0 = 300 → t = 4 ∨ t = 6 ∨ t = 7 := by decide

omit [Host] in
theorem jt1At_514 : ∀ t < 16, jt1At.getD t 0 = 514 → t = 15 := by decide

/-! ## The frees -/

section
variable {Sf : Nat} {g : Nat → BitVec 64} {st : MachineState}

/-- **`.LBB18_116`**: the hint has no block; the return with the error. -/
theorem j543_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) (jE 543) (ErrP rt S σ0 names arms m0 543) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  obtain ⟨hdf, σ1, orc, hrt, hng, hdec, hout, h27, -, ht, hblk⟩ := hA.p
  have hreg : ((jE 543).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  refine At2.walk hp hA wJ543 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, hdf', hrt', hpost, -⟩ := exit8 hpre hS (wr := [1, 2]) (lim := []) (by decide) hA hreg hm
    hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) hdf hrt
  obtain ⟨n4, n6, n7, n15⟩ := jt1At_543 _ h27 ht
  have hnil : blkOf (fldsOf g) = [] := blkOf_nil n4 n6 n7 n15
  exact .done _ ⟨h1, h2, hdf', σ1, post_of (fun _ h ↦ h) hpost, hng, hrt'.2, orc, .error badInput, hdec,
    status_congr hout fun i _ ↦ same_nil hA hm (by decide +kernel) _, by rw [hblk.1, hnil, List.nil_append]⟩

/-- **`.LBB18_64`**: a `Vec`'s buffer (`AllocArm`'s sizes, a witness hint's name), freed by the
tail call of `free` when its capacity is not zero. -/
theorem j300_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) (jE 300) (ErrP rt S σ0 names arms m0 300) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  obtain ⟨hdf, σ1, orc, hrt, hng, hdec, hout, h27, -, ht, hblk⟩ := hA.p
  have hreg : ((jE 300).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have htag : (fldsOf g).tag = 4 ∨ (fldsOf g).tag = 6 ∨ (fldsOf g).tag = 7 := jt1At_300 _ h27 ht
  -- the capacity, `w16`, from the condition `trunc32 r8 | trunc32 rdi`
  have hcap : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .or .W64 (.un .trunc .W32 (.var 27))
      (.un .trunc .W32 (.var 26))) (.lit 0)).eval ((jE 300).envAt k g st.data) = b →
      (b = true ↔ (fldsOf g).w16 = 0) := fun {b} hb ↦ by
    rw [← hb, eval_eq0, eval_or, toNat_trunc32, toNat_trunc32, decide_eq_true_iff, or_eq0]
    show ((g 27).toNat % 2 ^ 32 = 0 ∧ (g 26).toNat % 2 ^ 32 = 0) ↔
      (g 26).toNat % 2 ^ 32 + (g 27).toNat % 2 ^ 32 * 2 ^ 32 = 0
    omega
  refine At2.walk hp hA wJ300 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the capacity not zero: the tail call of `free`
    have h0 : (fldsOf g).w16 ≠ 0 := fun h ↦ by
      have := (hcap (b := false) (by
        have := hc.1; simp only [eval_not, Bool.not_eq_true'] at this; exact this)).mpr h
      cases this
    have hb : ∃ sz, blkOf (fldsOf g) = [(BitVec.ofNat 64 (g 22).toNat, sz * (fldsOf g).w16)] := by
      unfold blkOf vecBlock
      rcases htag with h | h | h <;> exact ⟨_, by rw [h]; simp only [h0, ↓reduceIte]; rfl⟩
    obtain ⟨sz, hb⟩ := hb
    have hmem := List.mem_singleton_self (BitVec.ofNat 64 (g 22).toNat, sz * (fldsOf g).w16)
    rw [← hb] at hmem
    obtain ⟨hh, hp0, -⟩ := hblk.2 _ hmem
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hh hp0
    exact free_done hpre hS hfree hSf hA (fun _ h ↦ h) hreg hm (lim := []) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hpc ((hm.df).trans hdf) hrt hng
      (hm.regs .rdi (.var 22) rfl) hp0
      (by rw [hblk.1, hb, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl)
      hh (status_congr hout fun i _ ↦ same_nil hA hm (by decide +kernel) _) hdec
  · -- the capacity zero: no block, the return
    have h0 : (fldsOf g).w16 = 0 := by
      have := hc.1
      simp only [eval_not, Bool.not_eq_false'] at this
      exact (hcap this).mp rfl
    have hnil : blkOf (fldsOf g) = [] := by
      unfold blkOf vecBlock
      rcases htag with h | h | h <;> (rw [h]; simp only [h0, ↓reduceIte])
    obtain ⟨h1, h2, hdf', hrt', hpost, -⟩ := exit8 hpre hS (wr := [1, 2]) (lim := []) (by decide) hA hreg hm
      hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) hdf hrt
    exact .done _ ⟨h1, h2, hdf', σ1, post_of (fun _ h ↦ h) hpost, hng, hrt'.2, orc, .error badInput, hdec,
      status_congr hout fun i _ ↦ same_nil hA hm (by decide +kernel) _, by rw [hblk.1, hnil, List.nil_append]⟩

/-- **`.LBB18_110`**: `Print`'s label, freed by the tail call of `free` when its capacity is not
zero. -/
theorem j514_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) (jE 514) (ErrP rt S σ0 names arms m0 514) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  obtain ⟨hdf, σ1, orc, hrt, hng, hdec, hout, h27, h22, ht, hblk⟩ := hA.p
  have hreg : ((jE 514).envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have htag : (fldsOf g).tag = 15 := jt1At_514 _ h27 ht
  have hcap : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .or .W64 (.bin .shl .W64 (.var 25) (.lit 32))
      (.var 24)) (.lit 0)).eval ((jE 514).envAt k g st.data) = b →
      (b = true ↔ (fldsOf g).w8 = 0) := fun {b} hb ↦ by
    have e : ∀ n, (Sym.var n).eval ((jE 514).envAt k g st.data) = g n := fun _ ↦ rfl
    have hlo := eval_orhl_lo ((jE 514).envAt k g st.data) (.var 24) (.var 25)
    have hhi := eval_orhl_hi ((jE 514).envAt k g st.data) (.var 24) (.var 25) h22
    rw [Nat.mod_eq_of_lt (hi32_lt _)] at hhi
    simp only [e] at hlo hhi
    rw [← hb, eval_eq0, decide_eq_true_iff]
    show _ ↔ (g 24).toNat % 2 ^ 32 + (g 25).toNat % 2 ^ 32 * 2 ^ 32 = 0
    omega
  refine At2.walk hp hA wJ514 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the capacity zero: no block, the return
    have h0 : (fldsOf g).w8 = 0 := (hcap hc.1).mp rfl
    have hnil : blkOf (fldsOf g) = [] := by
      unfold blkOf vecBlock
      rw [htag]
      simp only [h0, ↓reduceIte]
    obtain ⟨h1, h2, hdf', hrt', hpost, -⟩ := exit8 hpre hS (wr := [1, 2]) (lim := []) (by decide) hA hreg hm
      hpc (by decide +kernel) (by decide +kernel) (by decide +kernel) hdf hrt
    exact .done _ ⟨h1, h2, hdf', σ1, post_of (fun _ h ↦ h) hpost, hng, hrt'.2, orc, .error badInput, hdec,
      status_congr hout fun i _ ↦ same_nil hA hm (by decide +kernel) _, by rw [hblk.1, hnil, List.nil_append]⟩
  · -- the label's buffer: the tail call of `free`
    have h0 : (fldsOf g).w8 ≠ 0 := fun h ↦ by
      have := (hcap (b := false) hc.1).mpr h
      cases this
    have hp : ((Sym.bin .or .W64 (.un .trunc .W32 (.var 26)) (.bin .shl .W64 (.var 27) (.lit 32))).eval
        ((jE 514).envAt k g st.data)) = BitVec.ofNat 64 (fldsOf g).w16 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fldsOf_w16 g)]
      have hlo := eval_lohi_lo ((jE 514).envAt k g st.data) (.var 26) (.var 27)
      have hhi := eval_lohi_hi ((jE 514).envAt k g st.data) (.var 26) (.var 27)
      rw [Nat.mod_eq_of_lt (hi32_lt _)] at hhi
      have := halves ((Sym.bin .or .W64 (.un .trunc .W32 (.var 26))
        (.bin .shl .W64 (.var 27) (.lit 32))).eval ((jE 514).envAt k g st.data)).toNat
      rw [hlo, hhi] at this
      exact this
    have hb : blkOf (fldsOf g) = [(BitVec.ofNat 64 (fldsOf g).w16, 1 * (fldsOf g).w8)] := by
      unfold blkOf vecBlock
      rw [htag]
      simp only [h0, ↓reduceIte]
    have hmem := List.mem_singleton_self (BitVec.ofNat 64 (fldsOf g).w16, 1 * (fldsOf g).w8)
    rw [← hb] at hmem
    obtain ⟨hh, hp0, -⟩ := hblk.2 _ hmem
    exact free_done hpre hS hfree hSf hA (fun _ h ↦ h) hreg hm (lim := []) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) hpc ((hm.df).trans hdf) hrt hng
      ((hm.regs .rdi _ rfl).trans hp) hp0 (by rw [hblk.1, hb]; rfl)
      hh (status_congr hout fun i _ ↦ same_nil hA hm (by decide +kernel) _) hdec

end

/-! ## The check -/

section
variable {Sf : Nat} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}

/-- **`chk`'s two tests**: R9 past the last word, the word at R9 zero. -/
theorem chk_conds (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) chk (ChkP rt S σ0 names arms m0) g st (rtRel σ0.own))
    {j : Nat} (h26 : (g 28).toNat = 8 * j) (hj2 : j < 11) :
    ((Sym.bin .add .W64 (.var 28) (.lit 8)).eval (chk.envAt k g st.data)).toNat = (g 28).toNat + 8 ∧
    (∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .add .W64 (.var 28) (.lit 8)) (.lit 88)).eval
      (chk.envAt k g st.data) = b → (b = true ↔ j = 10)) ∧
    (∀ {b : Bool}, (SBool.cmp .eq .W64 (.loadx 3 0 (.var 28) 8) (.lit 0)).eval
      (chk.envAt k g st.data) = b → (b = true ↔ w m0 j = 0)) := by
  have hreg : (chk.envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  have hadd : ((Sym.bin .add .W64 (.var 28) (.lit 8)).eval (chk.envAt k g st.data)).toNat =
      (g 28).toNat + 8 := add_small (g 28) 8 (by omega)
  have hld : ((Sym.loadx 3 0 (.var 28) 8).eval (chk.envAt k g st.data)).toNat = w m0 j := by
    have := toNat_rec hpre hS hA hreg (by decide) (hu_rec (fun _ h ↦ h) hpre hS) (o := 8 * j) (by omega)
      (by omega)
    rw [show 8 * j / 8 = j by omega] at this
    show ((chk.envAt k g st.data).load 3 (0 + (g 28).toNat) 8).toNat = _
    rw [h26, Nat.zero_add]
    exact this
  refine ⟨hadd, fun {b} hb ↦ ?_, fun {b} hb ↦ ?_⟩
  · rw [← hb, eval_eqn _ _ (by decide), hadd, decide_eq_true_iff]
    omega
  · rw [← hb, eval_eq0, hld, decide_eq_true_iff]

/-- **The last word zero**: the hint stored, the return. -/
theorem chk_ret (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) chk (ChkP rt S σ0 names arms m0) g st (rtRel σ0.own))
    (hm : Match (chk.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (chk.envAt k g st.data)))
    (hc1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 28) (.lit 8)) (.lit 88)).eval (chk.envAt k g st.data) = true)
    (hc2 : (SBool.cmp .eq .W64 (.loadx 3 0 (.var 28) 8) (.lit 0)).eval (chk.envAt k g st.data) = true)
    (hok : exitOk frameSize chk.toCut Sy (.var 16) [(1, 0, 40)] = true)
    (h0 : ∀ i < 4, findWrite 1 (0 + i) Sy.mem = some (.un .trunc .W32 (.var 29), 0 + i))
    (h4 : ∀ i < 4, findWrite 1 (4 + i) Sy.mem = some (.un .trunc .W32 (.var 23), 0 + i))
    (h8 : ∀ i < 8, findWrite 1 (8 + i) Sy.mem =
      some (.bin .or .W64 (.bin .shl .W64 (.var 25) (.lit 32)) (.var 24), i))
    (h16 : ∀ i < 8, findWrite 1 (16 + i) Sy.mem =
      some (.bin .or .W64 (.un .trunc .W32 (.var 26)) (.bin .shl .W64 (.var 27) (.lit 32)), i))
    (h24 : ∀ i < 8, findWrite 1 (24 + i) Sy.mem = some (.var 22, i))
    (h32 : ∀ i < 8, findWrite 1 (32 + i) Sy.mem = some (.var 30, i)) :
    Done rt S σ0 names arms m0 st' := by
  obtain ⟨hdf, σ1, orc, h, used, rest, j, hrt, hng, hcons, h26, hj1, hj2, hz, h27, h22, hh, hblk,
    harm⟩ := hA.p
  have hreg : (chk.envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  obtain ⟨-, hlast, hwz⟩ := chk_conds hpre hS hA h26 hj2
  have hj : j = 10 := (hlast hc1).mp rfl
  have hw : w m0 j = 0 := (hwz hc2).mp rfl
  have hz11 : Zero11 (w m0) (2 + used) := fun i h1 h2 ↦ by
    rcases Nat.lt_or_ge i j with hi | hi
    · exact hz i h1 hi
    · rw [show i = j by omega]; exact hw
  have hdec : Consumes (ProverAsm.Model.Shim.decodeHint (recOf (w m0)) names arms) orc
      (.ok (h, rest)) := by
    have := consumes_armPart_ok hcons
    dsimp only at this
    simpa only [hz11, ite_true] using this
  have hr1 : (chk.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 40) := by rw [hreg]; rfl
  have hmap : Mapped st'.data.dmem (reg m0 .rdi) 40 := fun i hi ↦ (hm.kept_ro hA.wf) _
    (have ho := hpre.1.2.2.1 (reg m0 .rdi, 40) (by simp [objAddrs])
     hA.kept.getRt (ho.2.2.2.1 i hi) (ho.1 i hi))
  have hst : Stored st'.data.dmem (reg m0 .rdi) (fldsOf g) :=
    stored_of hm hr1 hmap h0 h4 h8 h16 h24 h32
      (by rw [toNat_trunc32, Nat.mod_mod]; exact Nat.mod_eq_of_lt (show (g 29).toNat < 2 ^ 32 by omega))
      (by rw [toNat_trunc32, Nat.mod_mod]; rfl) (eval_orhl_lo _ _ _)
      (eval_orhl_hi _ _ _ h22) (eval_lohi_lo _ _ _) (eval_lohi_hi _ _ _) rfl rfl
  exact ok_done hpre hS hA (fun _ h ↦ h) hreg hm hpc hok (by decide) (by decide) (by decide) hdf hrt hng hst hh
    hblk harm hdec

/-- The ghosts at the next word. -/
abbrev σN : List (Nat × Sym) := [(28, .bin .add .W64 (.var 28) (.lit 8))]

/-- **Another word zero**: `chk` at the next word. -/
theorem chk_next (hpre : DecodeHintPre rt S σ0 names arms m0) (hS : frameSize ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) chk (ChkP rt S σ0 names arms m0) g st (rtRel σ0.own))
    (hm : Match (chk.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + chk.i))
    (hc1 : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 28) (.lit 8)) (.lit 88)).eval (chk.envAt k g st.data) = false)
    (hc2 : (SBool.cmp .eq .W64 (.loadx 3 0 (.var 28) 8) (.lit 0)).eval (chk.envAt k g st.data) = true)
    (hok : edgeOk2 σN chk chk 8 Sy [] = true)
    (hcv : (chk.dirty ++ []).all (covered σN [] chk chk) = true)
    (hwl : writesWithin Sy [] = true) :
    At2 k m0 frameSize (OutD σ0 S m0) (HU m0) chk (ChkP rt S σ0 names arms m0)
      (gOf σN (chk.envAt k g st.data)) st' (rtRel σ0.own) ∧
      88 - (gOf σN (chk.envAt k g st.data) 28).toNat < 88 - (g 28).toNat := by
  obtain ⟨hdf, σ1, orc, h, used, rest, j, hrt, hng, hcons, h26, hj1, hj2, hz, h27, h22, hh, hblk,
    harm⟩ := hA.p
  have hreg : (chk.envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  obtain ⟨hadd, hlast, hwz⟩ := chk_conds hpre hS hA h26 hj2
  have hj : j ≠ 10 := fun h ↦ by have := (hlast hc1).mpr h; cases this
  have hw : w m0 j = 0 := (hwz hc2).mp rfl
  have h26' : (gOf σN (chk.envAt k g st.data) 28).toNat = (g 28).toNat + 8 := hadd
  have heq := same_nil hA hm hwl
  have hag : ∀ a n, Agree st.data.dmem st'.data.dmem a n := fun a n i _ ↦ heq _
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hfl : fldsOf (gOf σN (chk.envAt k g st.data)) = fldsOf g := rfl
  refine ⟨At2.next hA hm hpc hok (fresh2_none (by decide))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) ?_
    (covered_cov (fun _ _ ↦ rfl) hcv fun _ h ↦ h) ?_, by omega⟩
  · intro q hq
    simp only [chk, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · show (gOf σN (chk.envAt k g st.data) 28).toNat < 81
      omega
    · exact h27
    · show ((Sym.un .trunc .W32 (.var 29)).eval (chk.envAt k _ st'.data)).toNat < 16
      rw [toNat_trunc32]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h27
  · rw [ChkP, hfl]
    refine ⟨(hm.df).trans hdf, σ1, orc, h, used, rest, j + 1,
      leaf_rt hpre hS hA hreg hm hwl (by decide) hrt, hng, hcons, by omega, by omega, by omega,
      fun i h1 h2 ↦ ?_, h27, h22, hh.congr fun b _ ↦ hag b.1 b.2,
      ⟨hblk.1, fun b hb ↦ ⟨handed_kept (hblk.2 b hb).1 hk, (hblk.2 b hb).2⟩⟩, harm.congr (hag _ _)⟩
    rcases Nat.lt_or_ge i j with hi | hi
    · exact hz i h1 hi
    · rw [show i = j by omega]; exact hw

/-- The jump through `.LJTI18_1` on the tag. -/
abbrev jmp1 : Sym :=
  .bin .add .W64 (.label ".LJTI18_1") (.un (.sext .W32) .W64
    (.loadx 5 0 (.bin .mul .W64 (.un .trunc .W32 (.var 29)) (.lit 4)) 4))

/-- **A word not zero**: `BAD_INPUT`, the jump through `.LJTI18_1` on the tag to the hint's free. -/
theorem chk_jump (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S)
    (hA : At2 k m0 frameSize (OutD σ0 S m0) (HU m0) chk (ChkP rt S σ0 names arms m0) g st (rtRel σ0.own))
    (hm : Match (chk.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec (jmp1.eval (chk.envAt k g st.data)))
    (hc1 : (SBool.cmp .eq .W64 (.loadx 3 0 (.var 28) 8) (.lit 0)).eval (chk.envAt k g st.data) = false)
    (hwl : writesWithin Sy [(1, 0, 8)] = true)
    (hbad : ∀ i < 8, findWrite 1 i Sy.mem = some (.lit 8589934591, i))
    (hok : ∀ t ∈ [543, 300, 514], edgeOk2 [] chk (jE t) 8 Sy [(1, 0, 8)] = true)
    (hcv : ∀ t ∈ [543, 300, 514], (chk.dirty ++ [(1, 0, 8)]).all (covered [] [] chk (jE t)) = true) :
    Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st' := by
  obtain ⟨hdf, σ1, orc, h, used, rest, j, hrt, hng, hcons, h26, hj1, hj2, hz, h27, h22, hh, hblk,
    harm⟩ := hA.p
  have hreg : (chk.envAt k g st.data).regions = regs8 m0 ++ [] := cut_regions (ex := []) rfl hA rfl
  obtain ⟨-, -, hwz⟩ := chk_conds hpre hS hA h26 hj2
  have hw : w m0 j ≠ 0 := fun h ↦ by have := (hwz hc1).mpr h; cases this
  have hnz : ¬ Zero11 (w m0) (2 + used) := fun h ↦ hw (h j hj1 hj2)
  have hdec : Consumes (ProverAsm.Model.Shim.decodeHint (recOf (w m0)) names arms) orc
      (.error badInput) := by
    have := consumes_armPart_ok hcons
    dsimp only at this
    simpa only [hnz, ite_false] using this
  have hlab : (chk.envAt k g st.data).base 5 = (Kraken.label! ".LJTI18_1").toBitVec :=
    hA.m.labels ".LJTI18_1" 5 rfl
  have hjmp := relJt_jump hpre.2.2.2.2.2.2.2.2.2.2.2 (j := (g 29).toNat) (by exact h27)
    (by omega) hlab (fun i hi ↦ by
      have := ros_kept hpre hS hA hreg (by decide) (fun _ h ↦ h) (x := (labAddr ".LJTI18_1", 64))
        (by simp [ros]) (i := 4 * (g 29).toNat + i) (by show _ < 64; omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add])
    (x := .un .trunc .W32 (.var 29)) (by
      rw [toNat_trunc32]; exact Nat.mod_eq_of_lt (show (g 29).toNat < 2 ^ 32 by omega))
  have htgt : st'.pc = Host.addrOf (k + jt1At.getD (g 29).toNat 0) :=
    hpc.trans (hjmp.trans (hp.label (jt1_code _ h27)))
  have hrt' := leaf_rt hpre hS hA hreg hm hwl (by decide) hrt
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hr1 : (chk.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 40) := by rw [hreg]; rfl
  have hout := bad_out hm hr1 hbad
  have hblk' : BlkOk S σ0 σ1 m0 st'.data (fldsOf g) :=
    ⟨hblk.1, fun b hb ↦ ⟨handed_kept (hblk.2 b hb).1 hk, (hblk.2 b hb).2⟩⟩
  have hnext : ∀ t ∈ [543, 300, 514], jt1At.getD (g 29).toNat 0 = t →
      At2 k m0 frameSize (OutD σ0 S m0) (HU m0) (jE t) (ErrP rt S σ0 names arms m0 t)
        (gOf [] (chk.envAt k g st.data)) st' (rtRel σ0.own) := fun t ht ht' ↦
    At2.next hA hm (by rw [← ht'] at *; exact htgt) (hok t ht) (fresh2_none (Nat.le_of_eq rfl))
      (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
      (covered_cov (fun _ _ ↦ rfl) (hcv t ht) fun _ h ↦ h)
      ⟨(hm.df).trans hdf, σ1, orc, hrt', hng, hdec, hout, h27, h22, ht', hblk'⟩
  rcases jt1At_cases _ h27 with ht | ht | ht
  · exact j543_final hp hpre hS (hnext 543 (by simp) ht)
  · exact j300_final hp hpre hS hfree hSf (hnext 300 (by simp) ht)
  · exact j514_final hp hpre hS hfree hSf (hnext 514 (by simp) ht)

end

/-- **From `chk`**, `decode_hint`'s end: by the words left to check. -/
theorem chk_final (hp : Placed code k) (hpre : DecodeHintPre rt S σ0 names arms m0)
    (hS : frameSize ≤ S) {Sf : Nat} (hfree : FreeSpec rt Sf) (hSf : Sf ≤ S) :
    ∀ (N : Nat) (g : Nat → BitVec 64) (st : MachineState), 88 - (g 28).toNat = N →
      At2 k m0 frameSize (OutD σ0 S m0) (HU m0) chk (ChkP rt S σ0 names arms m0) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Done rt S σ0 names arms m0) st := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g st hN hA
  refine At2.walk hp hA wChk ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ (chk_ret hpre hS hA hm hpc hc.1 hc.2.1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel))
  · obtain ⟨hA', hlt⟩ := chk_next hpre hS hA hm hpc hc.1 hc.2.1 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    exact ih _ (hN ▸ hlt) _ _ rfl hA'
  · exact chk_jump hp hpre hS hfree hSf hA hm hpc hc.1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)

end

end ProverX64V3Clmul.Shim.DecodeHint
