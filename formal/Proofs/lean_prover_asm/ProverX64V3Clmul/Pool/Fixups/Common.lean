module

public import ProverX64V3Clmul.Pool.Fixups.States
public import ProverX64V3Clmul.Calib.Run
public import ProverAsm.Runtime.FinishSite
public import ProverAsm.Runtime.RegsIn

/-!
# What the fixups trampoline's proofs share (x86-64)

- `fenv m st rs ro`: the environment of a machine state `st` in a run from `m`: region 0 the frame
  (`stackBelow m 208`, 216 bytes: the 208 below `m`'s RSP and the return address), then the regions
  `rs`, those of `ro` read-only; `fenv_wf`: it is well formed when the frame is mapped and does not
  wrap, and each further region is mapped, does not wrap and is apart from the frame.
- `load_eval`: a symbolic load is the word memory holds there.
- `apart_of_bytes`: two ranges that do not wrap are apart when no byte of the second lies in the
  first.
- `FrameOk`: the stack's facts a run needs from the trampoline's precondition: the frame mapped
  and not wrapping, and apart from the job's bytes `J`.
- `MemAt m F fx D d`: memory `d` is `D` outside the frame; `D` keeps what the trampoline reads as
  in `m`, and `m`'s mapped bytes.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverAsm.Runtime (WordAt wordOf u32Byte u32Byte_mod FixupsLayout FixupsInv EnvIn)

@[expose] public section

/-- The environment of `st` in a run from `m`: the frame, then `rs`, `ro` read-only. -/
abbrev fenv (m st : MachineData) (rs : List (BitVec 64 × Nat)) (ro : List Nat)
    (vars : Nat → BitVec 64 := fun _ ↦ 0) (ret : BitVec 64 := 0) : Env :=
  { Env.ofMachine st ((stackBelow m 208, 216) :: rs) vars ret with roRegions := ro }

/-- The frame's region: 216 bytes from 208 below `m`'s RSP. -/
def InFrame (m : MachineData) (p : BitVec 64) : Prop := InRange (stackBelow m 208) 216 p

/-- The stack's facts a run from `m` needs: the frame mapped in `d`, not wrapping, its bytes not
`J`'s. -/
structure FrameOk (m : MachineData) (J : BitVec 64 → Prop) (d : DataMem) : Prop where
  mapped : Mapped d (stackBelow m 208) 216
  noWrap : NoWrap (stackBelow m 208) 216
  apart : ∀ p, InFrame m p → ¬ J p

/-- Memory `d` is `D` outside the frame; `D` keeps what the trampoline reads as in `m`, and `m`'s
mapped bytes. -/
structure MemAt [Kraken.Labels] (m : MachineData) (F : FixupsLayout) (D d : DataMem) : Prop where
  out : ∀ p, ¬ InFrame m p → d.get? p = D.get? p
  reads : ∀ p, F.Reads p → D.get? p = m.dmem.get? p
  kept : Kept m.dmem D

end

public section

/-! ## Words and loads -/

/-- A load of `n ≤ 8` bytes is the runtime's little-endian `wordOf` of them. -/
theorem load_eq_wordOfN [Kraken.Labels] (env : Env) (r off n : Nat) :
    env.load r off n =
      BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) n) := by
  have ha : ∀ i, env.base r + BitVec.ofNat 64 (off + i) =
      env.base r + BitVec.ofNat 64 off + BitVec.ofNat 64 i := fun i ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [Env.load, ofBytes_natCast, natOfBytes_map_range, BitVec.ofInt_natCast, wordOf]
  simp only [ha]

/-- **A symbolic load is the word there.** -/
theorem load_eval [Kraken.Labels] {env : Env} {r off n v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) n v) :
    (Sym.load r off n).eval env = BitVec.ofNat 64 v := by
  show env.load r off n = _
  rw [load_eq_wordOfN, h.2]

/-- A `u32` sum's bytes: the executor's 32-bit add of two words is `u32Byte` of their sum. -/
theorem byteOf_add32 (x y : Nat) {i : Nat} (hi : i < 4) :
    byteOf (BinOp.apply .add .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y)) i =
      u32Byte (y + x) i := by
  rw [u32Byte_mod _ _ hi, byteOf]
  congr 1
  simp only [BinOp.apply, toNat_ext, BitVec.toNat_add, toNat_low, BitVec.toNat_ofNat, Width.bits]
  rw [show 2 ^ (8 * i) = 256 ^ i by rw [Nat.pow_mul]]
  congr 1
  omega

/-- A register a state keeps as its atom is the environment's. -/
theorem reg_of_keepsAll [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    {rs : List Reg64} (hregs : ∀ r v, S.reg r = some v → reg m r = v.eval env)
    (h : keepsAll S rs = true) {r : Reg64} (hr : r ∈ rs) : reg m r = env.regs r := by
  have := List.all_eq_true.mp h r hr
  simp only [beq_iff_eq] at this
  exact hregs r _ this

/-- A word of `n` bytes is below `256 ^ n`. -/
theorem wordOfN_lt (d : DataMem) (a : BitVec 64) (n : Nat) : wordOf d a n < 256 ^ n := by
  unfold wordOf
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.pow_zero, Nat.lt_one_iff]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.pow_succ]
    have := ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt
    have h := Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ this)
    omega

theorem wordAt_lt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) : v < 256 ^ n :=
  h.2 ▸ wordOfN_lt d a n

/-- A region's first word, as a load at offset `0`. -/
theorem load0_eval [Kraken.Labels] {env : Env} {r n v : Nat}
    (h : WordAt env.mem0 (env.base r) n v) : (Sym.load r 0 n).eval env = BitVec.ofNat 64 v :=
  load_eval (by
    rw [show env.base r + BitVec.ofNat 64 0 = env.base r from BitVec.add_zero _]; exact h)

/-! ## Ranges -/

/-- **Two ranges apart**: the first does not wrap, the second is not empty, and none of its bytes
lies in the first. -/
theorem apart_of_bytes {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ i < k, ¬ InRange a n (b + BitVec.ofNat 64 i)) :
    Apart a n b k := by
  unfold Apart
  unfold NoWrap at ha
  by_contra hc
  rcases Nat.lt_or_ge b.toNat a.toNat with hlt | hge
  · -- `a` is a byte of the second range.
    refine h (a.toNat - b.toNat) (by omega) ?_
    rw [inRange_iff ha, toNat_add_ofNat _ _ (by omega)]
    omega
  · refine h 0 hk ?_
    rw [show b + BitVec.ofNat 64 0 = b from BitVec.add_zero b, inRange_iff ha]
    omega

/-- A range none of whose bytes is the last address `2 ^ 64 - 1` does not wrap: a wrapping range
holds the byte `2 ^ 64 - 1 - a` past its start. -/
theorem noWrap_of_low {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, (a + BitVec.ofNat 64 i).toNat + 1 < 2 ^ 64) : NoWrap a n := by
  unfold NoWrap
  refine Nat.le_of_not_lt fun hc ↦ ?_
  have ha := a.isLt
  have hi := h (2 ^ 64 - 1 - a.toNat) (by omega)
  rw [toNat_add_ofNat _ _ (by omega)] at hi
  omega

theorem inRange_self_add {a : BitVec 64} {n i : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) :=
  ProverAsm.Runtime.inRange_add_ofNat a hi hn

/-! ## The environment -/

/-- **The environment is well formed**: the frame mapped and not wrapping, each further region
mapped, not wrapping and apart from the frame, and those further regions read-only unless there is
one. -/
theorem fenv_wf [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hf : Mapped st.dmem (stackBelow m 208) 216) (hnf : NoWrap (stackBelow m 208) 216)
    (hrs : ∀ e ∈ rs, Mapped st.dmem e.1 e.2 ∧ NoWrap e.1 e.2 ∧ Apart (stackBelow m 208) 216 e.1 e.2)
    (hro : rs.length ≤ 1 ∨ ∀ r, 1 ≤ r → r ≤ rs.length → r ∈ ro) :
    (fenv m st rs ro vars ret).WFRo := by
  have hget : ∀ r b n, (fenv m st rs ro vars ret).regions[r]? = some (b, n) →
      (r = 0 ∧ b = stackBelow m 208 ∧ n = 216) ∨ (1 ≤ r ∧ r ≤ rs.length ∧ (b, n) ∈ rs) := by
    intro r b n h
    simp only [Env.ofMachine] at h
    rcases r with _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    · simp only [List.getElem?_cons_succ] at h
      exact .inr ⟨by omega, by have := (List.getElem?_eq_some_iff.mp h).1; omega,
        List.mem_of_getElem? h⟩
  refine ⟨fun r b n h ↦ ?_, fun r b n h ↦ ?_, fun r r' b b' n n' hw hne h h' ↦ ?_⟩
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, -, he⟩
    · exact hnf
    · exact (hrs _ he).2.1
  · rcases hget r b n h with ⟨-, rfl, rfl⟩ | ⟨-, -, he⟩
    · exact hf
    · exact (hrs _ he).1
  · have hsym : ∀ {a x c y}, Apart a x c y → Apart c y a x := fun h ↦ by
      unfold Apart at h ⊢; omega
    rcases hget r b n h with ⟨rfl, rfl, rfl⟩ | ⟨h1, h2, he⟩ <;>
      rcases hget r' b' n' h' with ⟨rfl, rfl, rfl⟩ | ⟨h1', h2', he'⟩
    · exact absurd rfl hne
    · exact (hrs _ he').2.2
    · exact hsym (hrs _ he).2.2
    · exfalso
      rcases hro with hl | hr
      · omega
      · exact hw (hr r h1 h2)

/-- The frame's 216 bytes are among those a run may read and write. -/
@[expose] def FrameIn (Rd Wr : BitVec 64 → Prop) (m : MachineData) : Prop :=
  ∀ i < 216, Rd (stackBelow m 208 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m 208 + BitVec.ofNat 64 i)

/-- **The environment within `Rd` and `Wr`**: the frame, and the further regions, all read-only, within `Rd`. -/
theorem fenv_in [Kraken.Labels] {Rd Wr : BitVec 64 → Prop} {m st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} (hfr : FrameIn Rd Wr m)
    (hrs : ∀ e ∈ rs, ∀ i < e.2, Rd (e.1 + BitVec.ofNat 64 i)) (hro : ∀ r, 1 ≤ r → r ≤ rs.length → r ∈ ro) :
    EnvIn Rd Wr (fenv m st rs ro vars ret) := by
  intro r b n h i hi
  simp only [Env.ofMachine] at h
  rcases r with _ | r
  · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(hfr i hi).1, fun _ ↦ (hfr i hi).2⟩
  · simp only [List.getElem?_cons_succ] at h
    exact ⟨hrs _ (List.mem_of_getElem? h) i hi,
      fun hn ↦ absurd (hro (r + 1) (by omega) (by have := (List.getElem?_eq_some_iff.mp h).1; omega)) hn⟩

/-- The frame alone. -/
theorem fenv_in0 [Kraken.Labels] {Rd Wr : BitVec 64 → Prop} {m st : MachineData} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hfr : FrameIn Rd Wr m) : EnvIn Rd Wr (fenv m st [] [] vars ret) :=
  fenv_in hfr (fun _ h ↦ absurd h List.not_mem_nil) fun _ h1 h2 ↦ absurd h1 (by simp at h2; omega)

/-- The frame and one read-only region. -/
theorem fenv_in1 [Kraken.Labels] {Rd Wr : BitVec 64 → Prop} {m st : MachineData} {b : BitVec 64} {n : Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (hfr : FrameIn Rd Wr m) (h : ∀ i < n, Rd (b + BitVec.ofNat 64 i)) :
    EnvIn Rd Wr (fenv m st [(b, n)] [1] vars ret) :=
  fenv_in hfr (fun e he ↦ by obtain rfl := List.mem_singleton.1 he; exact h) fun r h1 h2 ↦ by
    simp only [List.length_cons, List.length_nil] at h2
    simp only [List.mem_singleton]
    omega

/-- The frame and one region read and written. -/
theorem fenv_inRw [Kraken.Labels] {Rd Wr : BitVec 64 → Prop} {m st : MachineData} {b : BitVec 64} {n : Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (hfr : FrameIn Rd Wr m)
    (h : ∀ i < n, Rd (b + BitVec.ofNat 64 i) ∧ Wr (b + BitVec.ofNat 64 i)) :
    EnvIn Rd Wr (fenv m st [(b, n)] [] vars ret) :=
  .of ⟨fun i hi ↦ ⟨(hfr i hi).1, fun _ ↦ (hfr i hi).2⟩, fun i hi ↦ ⟨(h i hi).1, fun _ ↦ (h i hi).2⟩, trivial⟩

/-- RSP at the frame's offset `8`: `RSP` 200 below `m`'s. -/
theorem fenv_rsp [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (h : rspOf st = stackBelow m 200) :
    reg st .rsp = (Sym.ptr 0 8).eval (fenv m st rs ro vars ret) := by
  show rspOf st = stackBelow m 208 + BitVec.ofInt 64 8
  rw [h, stackBelow, stackBelow]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

/-- A register at a region's base plus `o`. -/
theorem fenv_ptr [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) {x : BitVec 64} {o : Int} (h : x = b + BitVec.ofInt 64 o) :
    x = (Sym.ptr (r + 1) o).eval (fenv m st rs ro vars ret) := by
  show x = Env.base _ (r + 1) + BitVec.ofInt 64 o
  rw [h]
  simp [Env.base, Env.ofMachine, hr]

/-- The base of region `r + 1`. -/
theorem fenv_base [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (hr : rs[r]? = some (b, n)) : (fenv m st rs ro vars ret).base (r + 1) = b := by
  simp [Env.base, Env.ofMachine, hr]

theorem fenv_base0 [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (fenv m st rs ro vars ret).base 0 = stackBelow m 208 := rfl

/-- A frame word: frame offset `o` is region offset `o + 8`. -/
theorem frame_word [Kraken.Labels] {m st : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {o n v : Nat}
    (h : WordAt st.dmem (stackBelow m 208 + BitVec.ofNat 64 o) n v) :
    (Sym.load 0 o n).eval (fenv m st rs ro vars ret) = BitVec.ofNat 64 v :=
  load_eval h

/-! ## The frame -/

theorem stackBelow_200 (m : MachineData) : stackBelow m 200 = stackBelow m 208 + 8#64 := by
  simp only [stackBelow]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The frame from the precondition's stack, `S ≥ 208` bytes. -/
theorem frameOk_of {m : MachineData} {S : Nat} (hS : 208 ≤ S) (hst : StackOk m S)
    {J : BitVec 64 → Prop} (hJ : ∀ p, ProverAsm.Runtime.scratchRet m S p → ¬ J p) :
    FrameOk m J m.dmem := by
  have h208 : 208 ≤ (rspOf m).toNat := by have := hst.1; omega
  have hb := ProverX64V3Clmul.Calib.stackBelow_toNat (m0 := m) h208
  have hbS := ProverX64V3Clmul.Calib.stackBelow_toNat (m0 := m) (F := S) hst.1
  have hnw : NoWrap (stackBelow m 208) 216 := by
    unfold NoWrap; rw [hb]; have := hst.2.1; omega
  refine ⟨fun i hi ↦ ?_, hnw, fun p hp ↦ hJ p ?_⟩
  · have := hst.2.2 (S - 208 + i) (by omega)
    rw [show rspOf m - BitVec.ofNat 64 S = stackBelow m S from rfl] at this
    have he : stackBelow m 208 + BitVec.ofNat 64 i =
        stackBelow m S + BitVec.ofNat 64 (S - 208 + i) := by
      have := hst.1
      have := hst.2.1
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), hb, hbS]
      omega
    rw [he]
    exact this
  · unfold InFrame at hp
    rw [inRange_iff hnw, hb] at hp
    unfold ProverAsm.Runtime.scratchRet
    have := hst.1
    have := hst.2.1
    rw [show rspOf m - BitVec.ofNat 64 S = stackBelow m S from rfl,
      inRange_iff (by rw [hbS]; omega), hbS]
    omega

/-- **A range of `J`'s bytes is apart from the frame.** -/
theorem FrameOk.apart_of {m : MachineData} {J : BitVec 64 → Prop} {d : DataMem}
    (hf : FrameOk m J d) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (hJ : ∀ i < n, J (a + BitVec.ofNat 64 i)) :
    Apart (stackBelow m 208) 216 a n :=
  apart_of_bytes hf.noWrap (by decide) hn
    fun i hi hin ↦ hf.apart _ hin (hJ i hi)

/-! ## Memory -/

/-- What the trampoline reads is `m`'s. -/
theorem MemAt.get_reads [Kraken.Labels] {m : MachineData} {F : FixupsLayout} {D d : DataMem}
    (h : MemAt m F D d) {p : BitVec 64} (hr : F.Reads p) (hf : ¬ InFrame m p) :
    d.get? p = m.dmem.get? p :=
  (h.out p hf).trans (h.reads p hr)

/-! ## Leaves -/

/-- The leaf's RSP: the frame's offset `8`. -/
theorem leaf_rsp [Kraken.Labels] {m st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (fenv m st rs ro vars ret) S st')
    (h : S.reg .rsp = some (.ptr 0 8)) : rspOf st' = stackBelow m 200 := by
  rw [rspOf, hm.regs .rsp _ h, stackBelow_200]
  rfl

/-- The frame stays mapped. -/
theorem leaf_frame [Kraken.Labels] {m st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (fenv m st rs ro vars ret) S st')
    (hwf : (fenv m st rs ro vars ret).WFRo) (hf : Mapped st.dmem (stackBelow m 208) 216) :
    Mapped st'.dmem (stackBelow m 208) 216 :=
  fun i hi ↦ hm.kept_ro hwf _ (hf i hi)

/-- **A leaf writes only the frame within `[lo, hi)`**: memory outside the frame and the frame
outside `[lo, hi)` are as before. -/
theorem frame_keep [Kraken.Labels] {m st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (fenv m st rs ro vars ret).WFRo) (hm : Match (fenv m st rs ro vars ret) S st')
    (hnf : NoWrap (stackBelow m 208) 216) {lo hi : Nat} (hb216 : hi ≤ 216)
    (hb : memIn S lo hi = true) :
    (∀ p, ¬ InFrame m p → st'.dmem.get? p = st.dmem.get? p) ∧
      (∀ i, i < 216 → (i < lo ∨ hi ≤ i) →
        st'.dmem.get? (stackBelow m 208 + BitVec.ofNat 64 i) =
          st.dmem.get? (stackBelow m 208 + BitVec.ofNat 64 i)) := by
  have hw : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi := fun w hw ↦ by
    have := List.all_eq_true.mp hb w hw
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hr0 : ∀ (bb : BitVec 64) sz, (fenv m st rs ro vars ret).regions[0]? = some (bb, sz) →
      bb = stackBelow m 208 ∧ sz = 216 := fun bb sz h ↦ by
    simp only [Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  unfold NoWrap at hnf
  refine ⟨fun p hp ↦ hm.get?_mem0_ro hwf fun ⟨w, hwm, bb, sz, hbs, h1, h2⟩ ↦ hp ?_,
    fun i hi1 hi2 ↦ hm.get?_mem0_ro hwf fun ⟨w, hwm, bb, sz, hbs, h1, h2⟩ ↦ ?_⟩
  · obtain ⟨hwr, -, hwb⟩ := hw w hwm
    rw [hwr] at hbs
    obtain ⟨rfl, rfl⟩ := hr0 _ _ hbs
    unfold InFrame
    rw [inRange_iff hnf]
    omega
  · obtain ⟨hwr, hwl, hwb⟩ := hw w hwm
    rw [hwr] at hbs
    obtain ⟨rfl, rfl⟩ := hr0 _ _ hbs
    rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

/-- **A leaf's standard facts** (`LeafOk`). -/
theorem leaf_std [Kraken.Labels] {m st st' : MachineData} {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hwf : (fenv m st rs ro vars ret).WFRo) (hm : Match (fenv m st rs ro vars ret) S st')
    (hnf : NoWrap (stackBelow m 208) 216) (hf : Mapped st.dmem (stackBelow m 208) 216)
    {lo hi : Nat} (hb216 : hi ≤ 216) {keep : List Reg64} (hok : LeafOk S lo hi keep = true) :
    rspOf st' = stackBelow m 200 ∧ Mapped st'.dmem (stackBelow m 208) 216 ∧
      (∀ p, ¬ InFrame m p → st'.dmem.get? p = st.dmem.get? p) ∧
      (∀ i, i < 216 → (i < lo ∨ hi ≤ i) →
        st'.dmem.get? (stackBelow m 208 + BitVec.ofNat 64 i) =
          st.dmem.get? (stackBelow m 208 + BitVec.ofNat 64 i)) ∧
      (∀ r ∈ keep, reg st' r = reg st r) ∧ st'.df = st.df := by
  simp only [LeafOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hrsp, hb⟩, hk⟩ := hok
  obtain ⟨h1, h2⟩ := frame_keep hwf hm hnf hb216 hb
  exact ⟨leaf_rsp hm hrsp, leaf_frame hm hwf hf, h1, h2,
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm.regs r v h) hk hr, hm.df⟩

/-- **A write's word**: where a write of `v` covers the `n` bytes at `off` of region `r`, they are
`v`'s value's word. -/
theorem wordAt_of_write [Kraken.Labels] {env : Env} {S : SState} {st : MachineData}
    (hm : Match env S st) {r off n : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) (hle : off + n ≤ sz) {v : Sym}
    (hw : ∀ i < n, findWrite r (off + i) S.mem = some (v, i)) {x : Nat}
    (hv : v.eval env = BitVec.ofNat 64 x) (hx : x < 256 ^ n) (hn : n ≤ 8) :
    WordAt st.dmem (b + BitVec.ofNat 64 off) n x := by
  refine ProverAsm.Runtime.wordAt_of_digits hx fun i hi ↦ ?_
  have h := hm.bytesAt_write hb hle hw i (by simp; exact hi)
  rw [h]
  simp only [List.getElem_map, List.getElem_range, byteOf, hv, BitVec.toNat_ofNat]
  have h64 : 256 ^ n ≤ 2 ^ 64 := by
    calc 256 ^ n ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hn
      _ = 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt (by omega), Nat.pow_mul]

/-- A word that memory holds where it is `m`'s. -/
theorem word_of_agree {d d' : DataMem} {R : BitVec 64 → Prop}
    (hag : ∀ p, R p → d'.get? p = d.get? p) {a : BitVec 64} {n v : Nat} (hw : WordAt d a n v)
    (hin : ∀ i < n, R (a + BitVec.ofNat 64 i)) : WordAt d' a n v :=
  hw.of_agree fun i hi ↦ hag _ (hin i hi)

end

end ProverX64V3Clmul.Pool.Fixups
