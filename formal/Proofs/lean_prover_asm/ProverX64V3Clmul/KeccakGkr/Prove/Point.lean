module

public import ProverX64V3Clmul.KeccakGkr.Prove.Calls
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksShape

/-!
# `Witness::prove`'s point: its buffer (x86-64)

From `sample_vec`'s return (`c64`) to the point's buffer (`c104`): the point's length
`L = n_log - 4 + seg_len` (`ptLen`), `malloc(24 L)` (`c94`), and a stop where it fails.

- `PK.write`, `PK.rtCall`: the facts from the segment on survive the function's writes on its stack
  and a runtime call that gives nothing back;
- `RunAt.rd_get`: the read bytes keep their values;
- `c64_step`, `c94_step`: the steps.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile

@[expose] public section

variable [Kraken.Labels]

/-- The point's length: `n_log - 4` instance variables and the segment's. -/
def ptLen (c : Call) : Nat := c.w.shape.nLog - 4 + (segment c).length

/-- **After the point's `malloc`** (`c94`): `PK`, the point's length (ghost `40`), the instance's
buffer (ghost `41`), and the buffer (ghost `38`): null, or a block of `24 L` bytes of the run. -/
structure P94 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g40 : g 40 = BitVec.ofNat 64 (ptLen c)
  inst : ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.F192At c.Rd) c.m0.dmem
    (g 41).toNat c.output.instance
  res : (g 38 = 0 ∧ PK c (segBl c g) g d) ∨
    (g 38 ≠ 0 ∧ (g 38).toNat % 8 = 0 ∧ PK c ((g 38, 24 * ptLen c) :: segBl c g) g d)

end

public section

variable [Kraken.Labels] {c : Call}

/-! ## Values -/

omit [Kraken.Labels] in
theorem ofNat_sub4 {a : Nat} (h : 4 ≤ a) :
    BitVec.ofNat 64 18446744073709551612 + BitVec.ofNat 64 a = BitVec.ofNat 64 (a - 4) := by
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have e : 18446744073709551612 + a = (a - 4) + 2 ^ 64 := by
    rw [show (2 : Nat) ^ 64 = 18446744073709551612 + 4 from rfl]
    omega
  rw [e, Nat.add_mod_right]

theorem lenS_eval {env : Env} (h37 : env.vars 37 = BitVec.ofNat 64 (segment c).length)
    (h31 : env.vars 31 = BitVec.ofNat 64 c.w.shape.nLog) (h4 : 4 ≤ c.w.shape.nLog) :
    lenS.eval env = BitVec.ofNat 64 (ptLen c) := by
  simp only [lenS, Sym.eval, BinOp.apply, low_W64, ext_W64, h37, h31]
  rw [← BitVec.ofNat_add, ofNat_sub4 (by omega), ptLen]
  congr 1
  omega

theorem times24_eval {env : Env} {x : Sym} {L : Nat} (hx : x.eval env = BitVec.ofNat 64 L) :
    (times24 x).eval env = BitVec.ofNat 64 (24 * L) := by
  simp only [times24, Sym.eval, BinOp.apply, low_W64, ext_W64, hx]
  rw [show (BitVec.ofNat 64 8 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

/-! ## Memory -/

omit [Kraken.Labels] in
theorem bytesIn_agree {R : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64} {bs : List UInt8}
    (h : ProverAsm.Statement.BytesIn R d a bs)
    (hag : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ProverAsm.Statement.BytesIn R d' a bs :=
  ⟨bytesAt_agree h.1 hag, h.2⟩

omit [Kraken.Labels] in
theorem natAt_agree {R : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64} {n v : Nat}
    (h : ProverAsm.Statement.NatAt R d a n v)
    (hag : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ProverAsm.Statement.NatAt R d' a n v :=
  ⟨h.1, bytesIn_agree h.2 fun i hi ↦ hag i (by simpa [ProverAsm.Statement.leBytes] using hi)⟩

omit [Kraken.Labels] in
theorem f192At_agree {R : BitVec 64 → Prop} {d d' : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E}
    (h : ProverAsm.Statement.F192At R d a x)
    (hag : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ProverAsm.Statement.F192At R d' a x :=
  ⟨natAt_agree h.1 fun i hi ↦ hag i (by omega),
    natAt_agree h.2.1 fun i hi ↦ by
      rw [ProverAsm.Statement.at', add_add_ofNat]; exact hag _ (by omega),
    natAt_agree h.2.2 fun i hi ↦ by
      rw [ProverAsm.Statement.at', add_add_ofNat]; exact hag _ (by omega)⟩

omit [Kraken.Labels] in
/-- **A slice of `F192`s survives** writes off its bytes. -/
theorem sliceE_agree {R : BitVec 64 → Prop} {d d' : DataMem} {ptr : Nat} {xs : List LeanVM.Parameters.E}
    (h : ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.F192At R) d ptr xs)
    (hag : ∀ i < 24 * xs.length, d'.get? (BitVec.ofNat 64 ptr + BitVec.ofNat 64 i) =
      d.get? (BitVec.ofNat 64 ptr + BitVec.ofNat 64 i)) :
    ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.F192At R) d' ptr xs := by
  obtain ⟨h0, hal, hle, he⟩ := h
  refine ⟨h0, hal, hle, fun i hi ↦ f192At_agree (he i hi) fun j hj ↦ ?_⟩
  rw [BitVec.ofNat_add, add_add_ofNat]
  exact hag _ (by
    have : 24 * i + 24 ≤ 24 * xs.length := by
      have := Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hi); omega
    omega)

namespace ProvePre

variable (he : Entry c)
include he

/-- A byte of a block of the run is not on the call's stack. -/
theorem block_not_stack {lines : Nat → BitVec 64 × Nat} {bl : List Region}
    {sp : Sponge} {σc : RtState} {d : MachineData} (h : RunAt c lines bl sp σc d)
    {b : Region} (hb : b ∈ bl) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    ¬scratchRet c.m0 c.n p :=
  (he.born_off ((h.blocks b hb).2 p hp)).1

end ProvePre

/-- **The read bytes keep their values** along the run. -/
theorem RunAt.rd_get (he : Entry c) {lines : Nat → BitVec 64 × Nat}
    {bl : List Region} {sp : Sponge} {σc : RtState} {d : MachineData}
    (h : RunAt c lines bl sp σc d) {p : BitVec 64} (hp : c.Rd p)
    (hm : (c.m0.dmem.get? p).isSome) : d.dmem.get? p = c.m0.dmem.get? p := by
  obtain ⟨ho, hs, -, hps, -⟩ := he.rd p hp
  exact h.frame.get_eq ho (fun hw ↦ hw.elim hs fun hw ↦ hw.elim hps fun hw ↦
    (he.rdX p hp).1 (.inl hw)) (fun hg ↦ (he.oldLine_off hg).2.2.1 hp) hm

/-- The segment's slice's bytes are in its block. -/
theorem seg_bytes {bl : List Region} {g : Nat → BitVec 64} {d : MachineData} (h : PK c bl g d)
    {i : Nat} (hi : i < 24 * (segment c).length) :
    ∃ b ∈ segBl c g, InRange b.1 b.2 (BitVec.ofNat 64 (g 36).toNat + BitVec.ofNat 64 i) := by
  unfold segBl
  split
  · rename_i h0
    have : (segment c).length = 0 := by rw [length_sampledN]; exact h0
    omega
  · refine ⟨_, List.mem_singleton_self _, ?_⟩
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hle := h.seg.2.2.1
    have hcap := h.cap.1
    unfold InRange
    simp only
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    have : 24 * (segment c).length ≤ 24 * (g 35).toNat := Nat.mul_le_mul_left _ hcap
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

end

/-! ## The facts across a step -/

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
theorem segBl_congr {g g' : Nat → BitVec 64} (h35 : g' 35 = g 35) (h36 : g' 36 = g 36) :
    segBl c g' = segBl c g := by
  unfold segBl; rw [h35, h36]

theorem segN_le5 (he : Entry c) : segN c ≤ 5 := by
  have hd0 := he.shape.depth_pos
  have hdvd := he.shape.depth_dvd
  have hd24 : c.w.shape.depth ≤ 24 := Nat.le_of_dvd (by decide) hdvd
  unfold segN ProverAsm.Model.KeccakGkr.Shape.segLog ProverAsm.Model.KeccakGkr.Shape.segments
  simp only
  generalize c.w.shape.depth = d at hd0 hd24 hdvd
  interval_cases d <;> first | (exfalso; revert hdvd; decide) | decide

/-- The point's length: at least `5`, below `64`. -/
theorem ptLen_bounds (he : Entry c) : 5 ≤ ptLen c ∧ ptLen c < 64 := by
  have h9 := he.shape.nLog_ge
  have h59 := he.nLog59
  have h5 := segN_le5 he
  have hl : (segment c).length = segN c := length_sampledN _ _
  unfold ptLen
  omega

omit [Kraken.Labels] in
theorem lookup_none' {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, q.1 ≠ j) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨a, v⟩ := q
    have ha : a ≠ j := h _ List.mem_cons_self
    simp only [List.lookup, show (j == a) = false from beq_false_of_ne (Ne.symm ha)]
    exact ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)

/-- **A ghost a call keeps**: none of `σ`'s, the results' or the memory results'. -/
theorem gC_keep {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
    {resM : List (Nat × Nat × Nat)} {env : Env} {d : MachineData} {j : Nat}
    (hσ : ∀ q ∈ σ, q.1 ≠ j) (hr : ∀ q ∈ res, q.2 ≠ j) (hM : ∀ q ∈ resM, q.2.2 ≠ j) :
    gC σ res resM env d j = env.vars j := by
  unfold gC
  rw [List.find?_eq_none.mpr fun q hq h ↦ hr q hq (by simpa using h),
    List.find?_eq_none.mpr fun q hq h ↦ hM q hq (by simpa using h)]
  simp only [sv, lookup_none' hσ, Option.getD_none, Sym.eval]

/-- **The facts survive a runtime call** from the frame (RSP `2000` below the entry's): its effect
a `Frame` from the call that writes the callee's stack and gives `G'` (bytes the runtime owned or
that were unmapped at the entry, none shared and none of the run's blocks), each live block kept;
the run's blocks then `bl'`, the segment's among them. -/
theorem PK.call (he : Entry c) {bl : List Region} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : PK c bl g d) {lines : Nat → BitVec 64 × Nat} {σc : RtState}
    (hr : RunAt c lines bl (sp1 c) σc d)
    (hsg : ∀ b ∈ segBl c g, b ∈ bl) (hr1 : rspOf d = rspOf c.m0 - BitVec.ofNat 64 2000)
    {σ2 : RtState} {G' : BitVec 64 → Prop} (hf : Frame c.rt σc σ2 (scratch d c.S) G' d d')
    (hG' : ∀ p, G' p → (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines d.dmem p ∧
      ¬PsBytes c p)
    (hGb : ∀ b ∈ segBl c g, ∀ p, InRange b.1 b.2 p → ¬G' p)
    (hlive : ∀ b ∈ σc.live, b ∈ σ2.live ∨ (b.2 ≠ 0 ∧ ∀ p, InRange b.1 b.2 p → G' p ∧
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p)))
    (hnew : ∀ b ∈ σ2.live, b ∈ σc.live ∨ ∀ p, InRange b.1 b.2 p → ¬c.X.Shared lines d.dmem p)
    {bl' : List Region}
    (hbl' : ∀ b ∈ bl', b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p →
      (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines d.dmem p ∧ ¬PsBytes c p)
    (hdisj : bl'.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) (hdf : d'.df = false) :
    PK c bl' g d' := by
  have hW' : ∀ p, scratch d c.S p → scratchRet c.m0 c.n p ∨ InRange (reg c.m0 .rdx) psSize p :=
    fun p hp ↦ .inl (he.scratch_call hr1 hp)
  -- The transcript's blocks stay live: none of their bytes is given.
  have hpl : ∀ b ∈ c.h.blocks, b ∈ σ2.live := fun b hb ↦
    (hlive b (hr.psLive he b hb)).resolve_right fun ⟨hne, hg⟩ ↦
      (hG' _ (hg b.1 (inRange_first (Nat.pos_of_ne_zero hne))).1).2.2
        (.inr ⟨b, hb, inRange_first (Nat.pos_of_ne_zero hne)⟩)
  have hps := hr.ps_call he hf (fun p hp hps ↦ (he.psBytes_off hps).1 (he.scratch_call hr1 hp))
    (fun p hp ↦ (hG' p hp).2.2) hpl
  refine ⟨hdf, h.g30, h.g31, ⟨lines, σ2, hr.call he hf hW' (fun p hp ↦ ⟨(hG' p hp).1,
      (hG' p hp).2.1⟩) hlive hnew hbl' hps⟩,
    sliceE_agree h.seg fun i hi ↦ hf.2.2.2.1 _ fun hx ↦ ?_, h.len, h.cap, hdisj, h.segCap0⟩
  obtain ⟨b, hb, hin⟩ := seg_bytes h hi
  obtain ⟨hno, hmap⟩ := hr.block_off (hsg b hb) hin
  rcases hx with hx | hx | hx | hx
  · exact hno hx
  · exact he.block_not_stack hr (hsg b hb) hin (he.scratch_call hr1 hx)
  · exact hGb b hb _ hin hx
  · exact not_isNone_of_isSome hmap hx

/-- `PK` with other ghosts, the same at `30`, `31` and `35` to `37`. -/
theorem PK.congr {bl : List Region} {g g' : Nat → BitVec 64} {d : MachineData} (h : PK c bl g d)
    (h30 : g' 30 = g 30) (h31 : g' 31 = g 31) (h35 : g' 35 = g 35) (h36 : g' 36 = g 36)
    (h37 : g' 37 = g 37) : PK c bl g' d :=
  ⟨h.df, h30.trans h.g30, h31.trans h.g31, h.run, by rw [h36]; exact h.seg, h37.trans h.len,
    by rw [h35]; exact h.cap, h.disj, by rw [h35]; exact h.segCap0⟩

/-- A number in read bytes at the entry is there along the run. -/
theorem natAt_rd (he : Entry c) {lines : Nat → BitVec 64 × Nat}
    {bl : List Region} {sp : Sponge} {σc : RtState} {d : MachineData}
    (h : RunAt c lines bl sp σc d) {a : BitVec 64} {n v : Nat}
    (hv : ProverAsm.Statement.NatAt c.Rd c.m0.dmem a n v) :
    ProverAsm.Statement.NatAt c.Rd d.dmem a n v := by
  refine natAt_agree hv fun i hi ↦ h.rd_get he ?_ ?_
  · have := hv.2.2 i (by simpa [ProverAsm.Statement.leBytes] using hi)
    exact this
  · have := hv.2.1 i (by simpa [ProverAsm.Statement.leBytes] using hi)
    rw [this]; rfl

/-- **A ghost an edge keeps**: none of `σ`'s. -/
theorem gOf_keep {σ : List (Nat × Sym)} {env : Env} {j : Nat} (hσ : ∀ q ∈ σ, q.1 ≠ j) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, lookup_none' hσ, Option.getD_none, Sym.eval]

/-- The frame's range the walks write (`lim0`) is on the call's stack. -/
theorem lim0_stack (he : Entry c) {env : Env} (h0 : env.regions[0]? = some (c.base, 2016))
    {p : BitVec 64} (hp : InLim env lim0 p) : scratchRet c.m0 c.n p := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := hp
  simp only [lim0, List.mem_singleton] at hq
  subst hq
  rw [h0] at hb
  cases hb
  rw [he.stack_iff]
  simp only at hlo hhi
  omega

/-- **The facts survive writes on the stack or in the run's blocks** that miss the segment. -/
theorem PK.writeB (he : Entry c) {bl : List Region} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : PK c bl g d) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p ∨ ∃ b ∈ bl, InRange b.1 b.2 p)
    (hseg : ∀ p, W p → ∀ b ∈ segBl c g, ¬InRange b.1 b.2 p) (hdf : d'.df = d.df) :
    PK c bl g d' := by
  obtain ⟨lines, σc, hr⟩ := h.run
  refine ⟨hdf.trans h.df, h.g30, h.g31, ⟨lines, σc, hr.write he hk hs hW⟩,
    sliceE_agree h.seg fun i hi ↦ hs _ fun hw ↦ ?_, h.len, h.cap, h.disj, h.segCap0⟩
  obtain ⟨b, hb, hin⟩ := seg_bytes h hi
  exact hseg _ hw b hb hin

/-- **The facts survive writes on the stack.** -/
theorem PK.write (he : Entry c) {bl : List Region} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : PK c bl g d) (hsg : ∀ b ∈ segBl c g, b ∈ bl) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p) (hdf : d'.df = d.df) : PK c bl g d' := by
  obtain ⟨lines, σc, hr⟩ := h.run
  exact h.writeB he hk hs (fun p hp ↦ .inl (hW p hp))
    (fun p hp b hb hin ↦ he.block_not_stack hr (hsg b hb) hin (hW p hp)) hdf

end

/-! ## The point's `malloc` -/

public section

variable [Host] {k : Nat} {c : Call}

/-- **From `c64`**: a stop, or the point's `malloc` returned (`c94`). The leaf at `104` needs
`24 L = 0`, which `5 ≤ L < 64` excludes. -/
theorem c64_step (hp : Placed WitnessProve.code k) (he : Entry c) (hmal : MallocSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c64 (P64 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c94 (P94 c) g' st' (rtRel (RelC c))) st := by
  have hP := hA.p
  obtain ⟨r0, r3, c1, c2, cW⟩ := w64_ok
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  obtain ⟨hL5, hL64⟩ := ptLen_bounds he
  have h9 := he.shape.nLog_ge
  let env := c64.envAt k g st.data
  have hlen : lenS.eval env = BitVec.ofNat 64 (ptLen c) := lenS_eval hP.len hP.g31 (by omega)
  have h24 : (times24 lenS).eval env = BitVec.ofNat 64 (24 * ptLen c) := times24_eval hlen
  refine At2.walk hp hA w64 ⟨trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, _, hpc⟩ ↦ ?_,
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r3 (by decide) hpc).mono fun _ h ↦ .inl h,
      trivial⟩
  · -- `24 L = 0`: impossible.
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (times24 lenS) (times24 lenS)) (.lit 0)).eval
        env = true := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64] at hz
    rw [show (times24 lenS).eval (c64.envAt k g st.data) = _ from h24, BitVec.and_self,
      beq_iff_eq] at hz
    have := congrArg BitVec.toNat hz
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · -- the point's `malloc`.
    have hb0 := region0 hA (A := c64) rfl
    have hr1 : rspOf st1.data = rspOf c.m0 - BitVec.ofNat 64 2000 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ c1]
      show env.base 0 + BitVec.ofInt 64 8 = _
      rw [Env.base_eq hb0]
      exact sub_add_8 _
    have hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (24 * ptLen c) :=
      (hm.regs .rdi _ c2).trans h24
    have hs1 : SameOutside st.data.dmem st1.data.dmem (InLim env lim0) :=
      hm.sameOutside_within hA.wf cW
    have hP1 : PK c (segBl c g) g st1.data :=
      hP.write he (fun _ h ↦ h) (hm.kept_ro hA.wf) hs1 (fun p hp ↦ lim0_stack he hb0 hp)
        (hm.df.trans rfl)
    obtain ⟨lines1, σc, hrun1⟩ := hP1.run
    have hpre : RtPre c.rt c.S σc st1.data := hrun1.rtPre he hr1
    refine (At2.call hA hm hpc (hmal σc) ⟨hpre, by
      have hb := ptLen_bounds he
      show (st1.data.regs.get64 .rdi).toNat > 0
      rw [hdi]
      show (BitVec.ofNat 64 (24 * ptLen c)).toNat > 0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega, hP1.df⟩ rfl (σ := σ94) (res := [(.rax, 38)])
      (resM := []) (p := 8) (lim := lim0) (clim := [cstk]) (cp := []) (Rc := RcOf c env) e94
      fun st2 hq ↦ ?_).mono fun _ h ↦ .inr ⟨_, h⟩
    obtain ⟨⟨σ2, hpost, hres⟩, hdf2⟩ := hq
    set g' := gC σ94 [(.rax, 38)] [] env st2.data with hgdef
    have hg : ∀ j, j ≠ 38 → j ≠ 40 → j ≠ 41 → g' j = g j := by
      intro j j1 j2 j3
      refine gC_keep (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun q hq ↦ by cases hq
      · simp only [σ94, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact Ne.symm j2
        · exact Ne.symm j3
      · simp only [List.mem_singleton] at hq
        subst hq
        exact Ne.symm j1
    have hg38 : g' 38 = reg st2.data .rax := rfl
    have hg40 : g' 40 = lenS.eval env := rfl
    have hg41 : g' 41 = (Sym.load 4 8 8).eval env := rfl
    have hlive2 : ∀ b ∈ σc.live, b ∈ σ2.live := fun b hb ↦ by
      rcases hres with ⟨-, hl⟩ | ⟨-, -, -, hl⟩ <;> rw [hl]
      · exact hb
      · exact List.mem_cons_of_mem _ hb
    have hn : (reg st1.data .rdi).toNat = 24 * ptLen c := by
      show (st1.data.regs.get64 .rdi).toNat = _
      rw [hdi, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (show 24 * ptLen c < 1536 by omega) (by decide))]
    have hseg : ∀ b ∈ segBl c g, b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p →
        (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines1 st1.data.dmem p ∧
          ¬PsBytes c p :=
      fun b hb ↦ ⟨hlive2 b (hrun1.blocks b hb).1, fun p hp ↦
        ⟨(hrun1.blocks b hb).2 p hp, hrun1.blOff b hb p hp⟩⟩
    have hPK : ∀ {bl'}, (∀ b ∈ bl', b ∈ σ2.live ∧ ∀ p, InRange b.1 b.2 p →
        (c.σ.own p ∨ Unm c.m0 p ∨ oldLine c p) ∧ ¬c.X.Shared lines1 st1.data.dmem p ∧
          ¬PsBytes c p) →
        (bl'.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) → PK c bl' g' st2.data := fun hbl' hdj ↦
      (PK.call he hP1 hrun1 (fun _ h ↦ h) hr1 (Frame.of_post hpost) (fun _ h ↦ h.elim)
        (fun _ _ _ _ h ↦ h) (fun b hb ↦ .inl (hlive2 b hb)) (hrun1.disp.new_off ⟨hpost, hres⟩) hbl' hdj hdf2).congr (hg 30 (by decide) (by decide) (by decide))
        (hg 31 (by decide) (by decide) (by decide)) (hg 35 (by decide) (by decide) (by decide))
        (hg 36 (by decide) (by decide) (by decide)) (hg 37 (by decide) (by decide) (by decide))
    have hsegc : segBl c g' = segBl c g :=
      segBl_congr (hg 35 (by decide) (by decide) (by decide))
        (hg 36 (by decide) (by decide) (by decide))
    -- The instance's buffer, from the output claim at R9.
    obtain ⟨_, σ0, hrun0⟩ := hP.run
    obtain ⟨icap, iptr, -, hip, -, -, -, hisl⟩ := he.output.1
    have hb4 : env.base 4 + BitVec.ofNat 64 8 = reg c.m0 .r9 + BitVec.ofNat 64 8 := by
      have h4 : env.regions[4]? = some (reg c.m0 .r9, 96) := by
        rw [regions_onEntry hA ⟨rfl, rfl⟩]; rfl
      rw [Env.base_eq h4]
    have hld : (Sym.load 4 8 8).eval env = BitVec.ofNat 64 iptr :=
      load_of_wordAt hb4 (wordAt_of_natAt (natAt_rd he hrun0 hip))
    have hiptr : iptr < 2 ^ 64 := Nat.lt_of_lt_of_le hip.1 (by norm_num)
    refine ⟨callEff_rt he hA rfl hrun1
        hr1 (List.mem_singleton_self _) (Wx := fun _ ↦ False)
        (fun _ h ↦ h.elim) (fun p hp ↦ .inl (regByte he hA ⟨rfl, rfl⟩ hp)) hpost.1.2 hpost.2.2.2.1 hpost.1.1 _ _,
      fun q hq ↦ (by cases hq), fresh2_none (Nat.le_refl _), fun q hq ↦ (by cases hq),
      fun q hq ↦ ?_, fun a h ↦ (covered_cov (gC_gok σ94 [(.rax, 38)] [] env st2.data) e94_cov
        (H' := NoH g') (fun a h ↦ h) a h).elim .inl fun h ↦ .inr (.inl h),
      ⟨by rw [hg40, hlen], by rw [hg41, hld, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiptr]; exact hisl,
        ?_⟩⟩
    · simp only [c94, base, List.mem_singleton] at hq
      subst hq
      refine align0 he ?_
      show (c94.regions g')[0]? = _
      rw [Cut.regions_get]
      show some (g' 17, 2016) = _
      rw [hg 17 (by decide) (by decide) (by decide), hA.fixed.base_eq]
    · rw [hsegc, hg38]
      rcases hres with ⟨h0, hl⟩ | ⟨hne, hh, hal, hl⟩
      · exact .inl ⟨h0, hPK hseg hP1.disj⟩
      · refine .inr ⟨hne, by
          have := hal 3 (by decide) (by rw [hn]; omega)
          simpa using this, hPK (fun b hb ↦ ?_) (List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hP1.disj⟩)⟩
        swap
        · -- the new block is apart from the segment's: its bytes were the runtime's or unmapped.
          rw [← hn]
          obtain ⟨hlb, -⟩ := hrun1.blocks b hb
          have hpos : 0 < b.2 := by
            unfold segBl at hb; split at hb
            · exact absurd hb List.not_mem_nil
            · rename_i hn0
              rw [List.mem_singleton] at hb; subst hb
              have := hP1.cap.1
              have : (segment c).length = segN c := length_sampledN _ _
              simp only; omega
          refine apart_of_bytes (by omega) hpos fun i hi hin ↦ ?_
          obtain ⟨j, hj, he'⟩ := eq_add_of_inRange hin
          obtain ⟨hno, hmap⟩ := hrun1.block_off hb (inRange_of_lt _ hi)
          rcases (hh.2.2 j hj).1 with h | h | h
          · exact hno (he' ▸ h)
          · exact not_isNone_of_isSome hmap (he' ▸ h)
          · exact h
        rcases List.mem_cons.mp hb with rfl | hb
        · rw [← hn]
          refine ⟨by rw [hl]; exact List.mem_cons_self, fun p hp ↦ ?_⟩
          obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
          have hb' := (hh.2.2 j hj).1
          have hborn : c.σ.own _ ∨ Unm c.m0 _ ∨ oldLine c _ := hrun1.born (hb'.imp_right fun h ↦
            h.elim id fun h ↦ h.elim)
          exact ⟨hborn, hrun1.off_of_born he (hb'.imp_right fun h ↦
            h.elim id fun h ↦ h.elim)⟩
        · exact hseg b hb

end

/-! ## The point's buffer -/

@[expose] public section

variable [Kraken.Labels]

/-- **The point's buffer** (`c104`): the buffer (ghost `38`) a block of `24 L` bytes of the run,
its capacity (ghost `39`) and length `L` (ghost `40`), the instance's buffer (ghost `41`). -/
structure P104 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g39 : g 39 = BitVec.ofNat 64 (ptLen c)
  g40 : g 40 = BitVec.ofNat 64 (ptLen c)
  inst : ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.F192At c.Rd) c.m0.dmem
    (g 41).toNat c.output.instance
  ne : g 38 ≠ 0
  al : (g 38).toNat % 8 = 0
  pk : PK c ((g 38, 24 * ptLen c) :: segBl c g) g d

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **From `c94`**: the buffer is null, a stop; else the point's buffer (`c104`). -/
theorem c94_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c94 (P94 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c104 (P104 c) g' st' (rtRel (RelC c))) st := by
  have hP := hA.p
  refine At2.walk hp hA w94 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm w94_ok (by decide) hpc).mono fun _ h ↦ .inl h,
      trivial⟩
  let env := c94.envAt k g st.data
  have hne : g 38 ≠ 0 := by
    have hz : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.var 38) (.var 38)) (.lit 0))).eval
        env = true := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      Bool.not_eq_true', beq_eq_false_iff_ne] at hz
    exact hz
  have hpk : (g 38).toNat % 8 = 0 ∧ PK c ((g 38, 24 * ptLen c) :: segBl c g) g st.data := by
    rcases hP.res with ⟨h0, -⟩ | ⟨-, h⟩
    · exact absurd h0 hne
    · exact h
  have hb0 := region0 hA (A := c94) rfl
  have hk : ∀ j, j ≠ 39 → gOf [(39, .var 40)] env j = g j := fun j hj ↦
    gOf_keep fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; exact Ne.symm hj
  have hpk' := (hpk.2.write he (fun b hb ↦ List.mem_cons_of_mem _ hb) (hm.kept_ro hA.wf)
    (hm.sameOutside_within hA.wf (w94_leaf0)) (fun p hp ↦ lim0_stack he hb0 hp)
    hm.df).congr (hk 30 (by decide)) (hk 31 (by decide)) (hk 35 (by decide)) (hk 36 (by decide))
    (hk 37 (by decide))
  refine .done _ (.inr ⟨_, At2.nextF (B := c104) (P' := P104 c) (H' := NoH) hA hm hpc e104
    (fresh2_none (Nat.le_refl _)) (fun q hq ↦ by cases hq) (fun q hq ↦ ?_)
    (covered_cov (fun _ _ ↦ rfl) e104_cov fun a h ↦ h)
    ⟨hP.g40, by rw [hk 40 (by decide)]; exact hP.g40, by rw [hk 41 (by decide)]; exact hP.inst,
      by rw [hk 38 (by decide)]; exact hne, by rw [hk 38 (by decide)]; exact hpk.1, ?_⟩⟩)
  · simp only [c104, base, List.mem_singleton] at hq
    subst hq
    refine align0 he ?_
    show (c104.regions (gOf [(39, .var 40)] env))[0]? = _
    rw [Cut.regions_get]
    show some (gOf [(39, .var 40)] env 17, 2016) = _
    rw [hk 17 (by decide), hA.fixed.base_eq]
  · rw [hk 38 (by decide), segBl_congr (hk 35 (by decide)) (hk 36 (by decide))]
    exact hpk'

end

end ProverX64V3Clmul.KeccakGkr.Prove
