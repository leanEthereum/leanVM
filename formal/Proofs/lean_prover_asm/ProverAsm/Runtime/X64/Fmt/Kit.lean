module

public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Runtime.X64.FormatConfined
public import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Commit.X64.Finish.Kit

/-!
# What the proofs of `format!`'s functions share

The functions that `format_inner` reaches (`core::fmt::write`, the `Display::fmt`s, `Formatter::pad` and
`pad_integral`, `String`'s `write_str` with its growth) keep a frame of `F` bytes below the entry's RSP and call
each other and the runtime with the rest of the `S` bytes of stack.

- `Out`: the bytes a function leaves to its callees: the runtime's at the entry, the stack below the frame, what its
  callees write for it (`X`), and what was not data memory at the entry.
- `RtIn`: the runtime along the function. It owns only what it owned at the entry, what was not data memory then, and
  the buffer `Y` that the function gave back.
- `Own`: a region that the function reads or writes besides its frame. `entry1`: the entry.
- `rtIn_leaf`: a walk's writes keep it; `rtPre_callee`: a callee's precondition; `call1`: a call; `next1`, `nextRd`: an
  edge, the second with new regions that the function only reads.
-/

namespace ProverAsm.Runtime.X64.Fmt

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub rtPre_stack_ok rtPre_callee_stack rtPre_callee_scratch
  callee_stackOk_of)

set_option Elab.async false

@[expose] public section

/-- **A contract under `tr` whose run may end at a stop of `Stp`.** -/
def SpecOr [Host] (tr : Steps) (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually tr
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st) ⟨m, entry⟩

/-- No stop. -/
def Never (_ : MachineState) : Prop := False

/-- **`format_inner`'s stop**, for a template of `M` bytes and a text of `n`: an allocation failure's entry; with both
at most `2 ^ 60`, a failed allocation and not a capacity overflow. -/
def FStop [Kraken.Labels] (M n : Nat) (st : MachineState) : Prop :=
  AtAllocFailure st ∧ (M ≤ 2 ^ 60 ∧ n ≤ 2 ^ 60 → AllocStop st)

/-- **`format_inner`'s contract** under `tr`, with the stop `FStop`. -/
def FormatInnerSpecS [Host] (tr : Steps) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ ps args ts, SpecOr tr (FStop (fmtTemplate ps).length (fmtText ps ts).length) (Kraken.label! fmtInnerLabel)
    (FormatInnerPre rt S σ ps args ts) (FormatInnerPost rt S σ (fmtText ps ts))

/-- The bytes a function with a frame of `F` bytes leaves to its callees. -/
def Out (σ0 : RtState) (S F : Nat) (X : BitVec 64 → Prop) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - F) a ∨ X a ∨ Unm m0 a

/-- The bytes a function may release to the operating system: the runtime's at the entry, and the buffer `Y` it
regrows. -/
def Rl (σ0 : RtState) (Y : BitVec 64 → Prop) (p : BitVec 64) : Prop := σ0.own p ∨ Y p

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The runtime at `σ` in `d`: its state, the threads as at the entry, and its memory what it owned at the entry, what
was not data memory then, or in `Y`. -/
def RtIn [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (Y : BitVec 64 → Prop) (σ : RtState)
    (d : DataMem) : Prop :=
  (RtAt rt σ d ∧ SameThreads σ0 σ) ∧ ∀ p, σ.own p → σ0.own p ∨ Unm m0 p ∨ Y p

end

public section

/-! ## The stack -/

section
variable {m0 : MachineData} {S F : Nat} {a : BitVec 64}

theorem scratch_iff (hs : StackOk m0 S) :
    scratch m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  have h0 := hs.1
  have h1 := hs.2.1
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub h0]; omega), rsp_sub h0]
  omega

theorem scratchRet_iff (hs : StackOk m0 S) :
    scratchRet m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  have h0 := hs.1
  have h1 := hs.2.1
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub h0]; omega), rsp_sub h0]
  omega

/-- The stack below the frame. -/
theorem below_iff (hs : StackOk m0 S) (hF : F ≤ S) :
    InRange (rspOf m0 - BitVec.ofNat 64 S) (S - F) a ↔
      (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - F := by
  have h0 := hs.1
  have h1 := hs.2.1
  rw [inRange_iff (by rw [rsp_sub h0]; omega), rsp_sub h0]
  omega

theorem scratch_ret (hs : StackOk m0 S) (h : scratch m0 S a) : scratchRet m0 S a := by
  rw [scratch_iff hs] at h
  rw [scratchRet_iff hs]
  omega

/-- The frame's byte `i`. -/
theorem frame_toNat (hs : StackOk m0 S) (hF : F ≤ S) {i : Nat} (hi : i < F + 8) :
    (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - F + i := by
  have h0 := hs.1
  have h1 := hs.2.1
  have h2 := rsp_sub (x := rspOf m0) (n := F) (by omega)
  rw [toNat_add_ofNat _ _ (by omega), h2]

end

/-! ## What a function may release -/

section
variable {S F : Nat} {σ0 : RtState} {m0 : MachineData} {X Y : BitVec 64 → Prop} {p : BitVec 64} {d d' : DataMem}

/-- Such a byte is data memory at the entry. -/
theorem mapped_of_not_out (h : ¬Out σ0 S F X m0 p) : (m0.dmem.get? p).isSome := by
  unfold Out Unm at h
  simp only [not_or, Option.isNone_iff_eq_none] at h
  exact Option.isSome_iff_ne_none.mpr h.2.2.2

/-- What the runtime may own along the function is left to the callees. -/
theorem out_of_old (hYX : ∀ p, Y p → X p) (h : σ0.own p ∨ Unm m0 p ∨ Y p) : Out σ0 S F X m0 p :=
  h.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr h))) fun h ↦ .inr (.inr (.inl (hYX p h)))

theorem old_of_rl (h : Rl σ0 Y p) : σ0.own p ∨ Unm m0 p ∨ Y p := h.imp_right .inr

theorem rl_of_old (h : σ0.own p ∨ Unm m0 p ∨ Y p) : Rl σ0 Y p ∨ Unm m0 p :=
  h.elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim .inr fun h ↦ .inl (.inr h)

/-- **What is no data memory now** was none at the entry, or may have been released. -/
theorem old_of_none (hk : KeptRel (rtRel (Rl σ0 Y)) m0.dmem d) (h : (d.get? p).isNone) :
    σ0.own p ∨ Unm m0 p ∨ Y p :=
  (hk.isNoneRt h).elim old_of_rl fun h ↦ .inr (.inl h)

/-- What a callee entered at `d` takes, from the function's entry. -/
theorem old_step (hk : KeptRel (rtRel (Rl σ0 Y)) m0.dmem d) (h : σ0.own p ∨ (d.get? p).isNone ∨ Y p) :
    σ0.own p ∨ Unm m0 p ∨ Y p :=
  h.elim .inl fun h ↦ h.elim (old_of_none hk) fun h ↦ .inr (.inr h)

/-- **A byte not left to the callees** stays data memory. -/
theorem kept_out (hYX : ∀ p, Y p → X p) (hk : KeptRel (rtRel (Rl σ0 Y)) m0.dmem d) (h : ¬Out σ0 S F X m0 p) :
    (d.get? p).isSome :=
  hk.getRt (fun h' ↦ h (out_of_old hYX (old_of_rl h'))) (mapped_of_not_out h)

end

/-! ## A cut's regions -/

section
variable [Host] {k S Sf F : Nat} {rt : Runtime} {σ0 σ : RtState} {m0 : MachineData} {X Y : BitVec 64 → Prop}
  {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {Sy : SState}

/-- Region 0 is the frame. -/
theorem reg0 (hA : At2 k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y))) (h0 : A.rs[0]? = some (17, F + 8)) :
    (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8) := by
  show (A.regions g)[0]? = _
  rw [Cut.regions_get, h0]
  show some (g 17, F + 8) = _
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

/-- A pointer into the frame. -/
theorem ptr0 (hA : At2 k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y))) (h0 : A.rs[0]? = some (17, F + 8)) (o : Nat) :
    (Sym.ptr 0 o).eval (A.envAt k g st.data) = rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o := by
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) = _
  rw [Env.base_eq (reg0 hA h0), BitVec.ofInt_natCast]

/-- The ranges a walk may write: each within its region, on the frame or on a region of `W`. -/
@[expose] def limOk (W : List Nat) (A : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ decide (q.2.2 ≤ sizeAt A.toCut q.1) && (q.1 == 0 || W.contains q.1)

/-- **A byte a walk writes is the function's**, and none of a GOT slot's. -/
theorem lim_ok (hpre : RtPre rt S σ0 m0) (hF : F ≤ S) (hA : At2 k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y)))
    (h0 : A.rs[0]? = some (17, F + 8)) (hb : A.born = []) {W : List Nat}
    (hW : ∀ r ∈ W, ∀ q n, (A.regions g)[r]? = some (q, n) → GotApart q n) {lim : List (Nat × Nat × Nat)}
    (hl : limOk W A lim = true) {a : BitVec 64} (h : InLim (A.envAt k g st.data) lim a) :
    ¬Out σ0 S F X m0 a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i := by
  obtain ⟨q, hq, b, sz, hbr, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem] at hq'
  rw [sizeAt_of (c := A.toCut) (g := g) hbr] at hq'
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
  have hnw := hA.wf.noWrap q.1 b sz hbr
  refine ⟨hA.outer q.1 b sz hbr (by rw [hb]; exact List.not_mem_nil) i hi, fun l hl t ht he ↦ ?_⟩
  rcases hq'.2 with hz | hw
  · rw [hz, reg0 hA h0, Option.some.injEq, Prod.mk.injEq] at hbr
    obtain ⟨rfl, rfl⟩ := hbr
    refine hpre.2.2.2.2.2 l hl t ht ?_
    have := hpre.1.1
    rw [← he, scratchRet_iff hpre.1, frame_toNat hpre.1 hF hi]
    omega
  · refine hW q.1 hw b sz hbr l hl t ht ?_
    rw [← he]
    exact inRange_add hi

/-- **The runtime across a walk's writes.** -/
theorem rtIn_leaf (hpre : RtPre rt S σ0 m0) (hF : F ≤ S) (hYX : ∀ p, Y p → X p)
    (hA : At2 k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y))) (h0 : A.rs[0]? = some (17, F + 8)) (hb : A.born = [])
    {W : List Nat} (hW : ∀ r ∈ W, ∀ q n, (A.regions g)[r]? = some (q, n) → GotApart q n)
    (hm : Match (A.envAt k g st.data) Sy st1.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : limOk W A lim = true) (h : RtIn rt σ0 m0 Y σ st.data.dmem) :
    RtIn rt σ0 m0 Y σ st1.data.dmem := by
  have hso := hm.sameOutside_within hA.wf hw
  have hlim := fun a (h : InLim (A.envAt k g st.data) lim a) ↦ lim_ok hpre hF hA h0 hb hW hl h
  refine ⟨⟨⟨rt.inv_frame σ _ _ h.1.1.1 fun a ha ↦ hso a fun hin ↦ ?_,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept h.1.1.2.1 (hm.kept_ro hA.wf),
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside h.1.1.2.2 hso fun l hl i hi hin ↦ (hlim _ hin).2 l hl i hi rfl⟩,
    h.1.2⟩, h.2⟩
  exact (hlim _ hin).1 ((h.2 a ha).elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inr (.inr h)))
    fun h ↦ .inr (.inr (.inl (hYX a h))))

omit [Host] in
/-- What the runtime may own along the function is not on the stack. -/
theorem own_off [Kraken.Labels] (hpre : RtPre rt S σ0 m0) (hY : ∀ p, Y p → ¬scratchRet m0 S p) {p : BitVec 64}
    (h : σ0.own p ∨ Unm m0 p ∨ Y p) : ¬scratchRet m0 S p := fun hs ↦ by
  obtain ⟨hm, ho⟩ := rtPre_stack_ok hpre hs
  rcases h with h | h | h
  · exact ho h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm
  · exact hY p h hs

omit [Host] in
/-- **A callee's runtime precondition**, entered `F` bytes below the entry's RSP. -/
theorem rtPre_callee [Kraken.Labels] (hpre : RtPre rt S σ0 m0) (hSf : Sf + F ≤ S)
    (hY : ∀ p, Y p → ¬scratchRet m0 S p) {d1 : MachineData} (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 F)
    (hk : KeptRel (rtRel (Rl σ0 Y)) m0.dmem d1.dmem) (h : RtIn rt σ0 m0 Y σ d1.dmem) : RtPre rt Sf σ d1 :=
  ⟨callee_stackOk_of hpre.1.1 hpre.1.2.1 hSf hd fun _ hs ↦
      hk.getRt (fun h ↦ own_off hpre hY (old_of_rl h) hs) (rtPre_stack_ok hpre hs).1, h.1.1.1, h.1.1.2.1,
    fun p hp ho ↦ own_off hpre hY (h.2 p ho) (rtPre_callee_stack hpre hSf hd hp).1, h.1.1.2.2,
    fun l hl i hi hs ↦ hpre.2.2.2.2.2 l hl i hi (rtPre_callee_stack hpre hSf hd hs).1⟩

/-- RSP at a call's leaf. -/
theorem rsp_leaf (hA : At2 k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y))) (h0 : A.rs[0]? = some (17, F + 8))
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hr : Sy.reg .rsp = some (.ptr 0 0)) :
    rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F := by
  rw [show rspOf st1.data = _ from hm.regs .rsp _ hr]
  exact (ptr0 hA h0 0).trans (BitVec.add_zero _)

/-! ## The entry -/

omit [Host] in
/-- The frame is apart from bytes off the stack. -/
theorem frame_apart (hs : StackOk m0 S) (hF : F ≤ S) {q : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, ¬scratchRet m0 S (q + BitVec.ofNat 64 i)) :
    Apart q n (rspOf m0 - BitVec.ofNat 64 F) (F + 8) := by
  refine Classical.byContradiction fun hap ↦ ?_
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn (by omega) hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  have h5 := hs.1
  have h6 := rsp_sub (x := rspOf m0) (n := F) (by omega)
  exact h i hi ((scratchRet_iff hs).mpr (by omega))

/-- A region that a function uses besides its frame: some bytes, not wrapping, off the stack, none of those left to
the callees. -/
@[expose] def Own (σ0 : RtState) (S F : Nat) (X : BitVec 64 → Prop) (m0 : MachineData) (x : BitVec 64 × Nat) : Prop :=
  0 < x.2 ∧ NoWrap x.1 x.2 ∧
    ∀ i < x.2, ¬Out σ0 S F X m0 (x.1 + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (x.1 + BitVec.ofNat 64 i)

/-- **The entry's regions**: the frame, the registers' objects, the labels'. -/
theorem entry_regs {rest : List (Nat × Nat)} {labs : List (Label × Nat)} {lw : List Write} {ret : Nat}
    {ro : List Nat} (hrest : ∀ p ∈ rest, p.1 < 18) :
    (Cut2.entry F rest labs lw ret ro).regions (entryG m0 F labs) =
      (rspOf m0 - BitVec.ofNat 64 F, F + 8) :: ((rest.map fun p ↦ (fixedG m0 F p.1, p.2)) ++
        labs.map fun q ↦ ((Kraken.label! q.1).toBitVec, q.2)) := by
  show ((17, F + 8) :: (rest ++ labs.mapIdx fun j q ↦ (18 + j, q.2))).map
    (fun p ↦ (entryG m0 F labs p.1, p.2)) = _
  rw [List.map_cons, List.map_append]
  refine congrArg₂ _ ?_ (congrArg₂ _ (List.map_congr_left fun p hp ↦ by rw [entryG_low (hrest p hp)])
    (List.ext_getElem (by simp) fun j h1 h2 ↦ ?_))
  · rw [entryG_low (show 17 < 18 by decide)]
    rfl
  · have hj : j < labs.length := by simpa using h2
    simp only [List.getElem_map, List.getElem_mapIdx]
    refine congrArg₂ _ ?_ rfl
    unfold entryG
    rw [dite_eq_left ⟨by omega, by omega⟩]
    simp only [show 18 + j - 18 = j by omega]

/-- **The entry**: the regions besides the frame the function's (`Own`), those it writes apart from every other. -/
theorem entry1 (hpre : RtPre rt S σ0 m0) (hF : F ≤ S) (hX : ∀ p, X p → ¬scratchRet m0 S p)
    {rest : List (Nat × Nat)} {labs : List (Label × Nat)} {lw : List Write} {ret : Nat} {ro : List Nat}
    {rs0 : List (BitVec 64 × Nat)} (hrs : (Cut2.entry F rest labs lw ret ro).regions (entryG m0 F labs) =
      (rspOf m0 - BitVec.ofNat 64 F, F + 8) :: rs0)
    (hr : ∀ x ∈ rs0, Own σ0 S F X m0 x)
    (hap : ∀ (r r' : Nat) x x', r + 1 ∉ ro → r ≠ r' → rs0[r]? = some x → rs0[r']? = some x' →
      Apart x.1 x.2 x'.1 x'.2)
    (hk : ∀ w ∈ lw, ∀ i < w.n, m0.dmem.get? (((Cut2.entry F rest labs lw ret ro).envAt k (entryG m0 F labs) m0).base
      w.r + BitVec.ofNat 64 (w.off + i)) =
        some (byteOf (w.v.eval ((Cut2.entry F rest labs lw ret ro).envAt k (entryG m0 F labs) m0)) i))
    (hP : P (entryG m0 F labs) m0) :
    At2 k m0 F (Out σ0 S F X m0) NoH (Cut2.entry F rest labs lw ret ro) P (entryG m0 F labs)
      ⟨m0, Host.addrOf k⟩ (rtRel (Rl σ0 Y)) := by
  have h5 := hpre.1.1
  have h6 := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have h7 := hpre.1.2.1
  have hfr : ∀ i < F + 8, ¬Out σ0 S F X m0 (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i) := fun i hi h ↦ by
    have ht := frame_toNat hpre.1 hF hi
    have hs : scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i) :=
      (scratchRet_iff hpre.1).mpr (by omega)
    obtain ⟨hm, ho⟩ := rtPre_stack_ok hpre hs
    rcases h with h | h | h | h
    · exact ho h
    · rw [below_iff hpre.1 hF] at h
      omega
    · exact hX _ h hs
    · unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm
  have hout : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      ((Cut2.entry F rest labs lw ret ro).regions (entryG m0 F labs))[r]? = some (b, n) →
        ∀ i < n, ¬Out σ0 S F X m0 (b + BitVec.ofNat 64 i) := fun r b n h i hi ↦ by
    rw [hrs] at h
    rcases r with _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hfr i hi
    · rw [List.getElem?_cons_succ] at h
      exact ((hr _ (List.mem_of_getElem? h)).2.2 i hi).1
  refine (At2.entry2 ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ mapped_of_not_out (hout r b n h i hi),
    fun r r' b b' n n' hro hne h h' ↦ ?_⟩ hk hout hP).toRel
  · change ((Cut2.entry F rest labs lw ret ro).regions (entryG m0 F labs))[r]? = some (b, n) at h
    rw [hrs] at h
    rcases r with _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      omega
    · rw [List.getElem?_cons_succ] at h
      exact (hr _ (List.mem_of_getElem? h)).2.1
  · change ((Cut2.entry F rest labs lw ret ro).regions (entryG m0 F labs))[r]? = some (b, n) at h
    change ((Cut2.entry F rest labs lw ret ro).regions (entryG m0 F labs))[r']? = some (b', n') at h'
    change r ∉ ro at hro
    rw [hrs] at h h'
    have hfa : ∀ x ∈ rs0, Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 F) (F + 8) := fun x hx ↦
      frame_apart hpre.1 hF (hr x hx).1 fun i hi ↦ ((hr x hx).2.2 i hi).2
    rcases r with _ | r <;> rcases r' with _ | r'
    · exact absurd rfl hne
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [List.getElem?_cons_succ] at h'
      exact Or.symm (hfa _ (List.mem_of_getElem? h'))
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rw [List.getElem?_cons_succ] at h
      exact hfa _ (List.mem_of_getElem? h)
    · rw [List.getElem?_cons_succ] at h h'
      exact hap r r' (b, n) (b', n') hro (fun he ↦ hne (by rw [he])) h h'

omit [Host] in
/-- **A GOT slot** is the function's to read. -/
theorem own_got [Kraken.Labels] (hpre : RtPre rt S σ0 m0) (hF : F ≤ S)
    (hX : ∀ p, X p → ∀ l ∈ runtimeSyms, ∀ i < 8, p ≠ gotAddr l + BitVec.ofNat 64 i) {l : Label}
    (hl : l ∈ runtimeSyms) : Own σ0 S F X m0 (gotAddr l, 8) := by
  obtain ⟨hw, hnw, ho⟩ := hpre.2.2.2.2.1.1 l hl
  refine ⟨Nat.succ_pos 7, hnw, fun i hi ↦ ⟨?_, hpre.2.2.2.2.2 l hl i hi⟩⟩
  show ¬Out σ0 S F X m0 (gotAddr l + BitVec.ofNat 64 i)
  rintro (h | h | h | h)
  · exact ho i hi h
  · rw [below_iff hpre.1 hF] at h
    exact hpre.2.2.2.2.2 l hl i hi ((scratchRet_iff hpre.1).mpr (by omega))
  · exact hX _ h l hl i hi rfl
  · have := hw.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

omit [Host] in
/-- A region off the GOT slots is apart from each. -/
theorem got_apart [Kraken.Labels] {q : BitVec 64} {n : Nat} (hn : 0 < n) (h : GotApart q n) {l : Label}
    (hl : l ∈ runtimeSyms) : Apart q n (gotAddr l) 8 :=
  ProverAsm.Bus.X64.LayoutTables.apart_of_pt hn (by decide) fun i hi j hj he ↦
    h l hl j hj (he ▸ inRange_add hi)

/-- The object at RDI, region 1. -/
theorem reg1 {n : Nat} (hA : At2 k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y))) (h1 : A.rs[1]? = some (5, n)) :
    (A.envAt k g st.data).regions[1]? = some (reg m0 .rdi, n) := by
  show (A.regions g)[1]? = _
  rw [Cut.regions_get, h1]
  exact congrArg (fun x ↦ some (x, n)) (hA.fixed.regs .rdi)

/-! ## Edges and calls -/

/-- **An edge without new regions.** -/
theorem next1 (hA : At2 k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y)))
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B B.rs.length Sy lim = true) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hcov : (A.dirty ++ lim).all (covered σs [] A B) = true)
    (hP : P' (gOf σs (A.envAt k g st.data)) st1.data) :
    At2 k m0 F (Out σ0 S F X m0) NoH B P' (gOf σs (A.envAt k g st.data)) st1 (rtRel (Rl σ0 Y)) :=
  hA.next hm hpc hok (fresh2_none (Nat.le_refl _)) (by rw [hal]; exact fun _ h ↦ by cases h)
    (by rw [hbd]; exact fun _ h ↦ by cases h)
    (fun _ h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov (h.elim id False.elim))) hP

/-- **An edge whose new regions the function only reads**: from region `p` on, off the stack and none of the bytes
left to the callees. -/
theorem nextRd (hpre : RtPre rt S σ0 m0) (hF : F ≤ S) (hYX : ∀ p, Y p → X p) (hA : At2 k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y)))
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {p : Nat} (hp : 1 ≤ p)
    (hok : edgeOk2 σs A B p Sy lim = true) (h0 : B.rs[0]? = some (17, F + 8))
    (hro : (List.range B.rs.length).all (fun r ↦ r == 0 || B.ro.contains r) = true) (hb : B.born = [])
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf σs (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σs (A.envAt k g st.data)) st1.data)).toNat < q.2)
    (hcov : (A.dirty ++ lim).all (covered σs [] A B) = true)
    (hnew : ∀ r, p ≤ r → ∀ x, (B.regions (gOf σs (A.envAt k g st.data)))[r]? = some x → Own σ0 S F X m0 x)
    (hP : P' (gOf σs (A.envAt k g st.data)) st1.data) :
    At2 k m0 F (Out σ0 S F X m0) NoH B P' (gOf σs (A.envAt k g st.data)) st1 (rtRel (Rl σ0 Y)) := by
  have hkm := hA.kept.trans (hm.kept_ro hA.wf)
  refine hA.next hm hpc hok (fun r hr q n hq ↦ ?_) hal hbd
    (fun _ h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) hcov (h.elim id False.elim))) hP
  obtain ⟨hn, hnw, hby⟩ := hnew r hr (q, n) hq
  have hlt := regions_lt hq
  have hmem : ∀ r' < B.rs.length, r' = 0 ∨ r' ∈ B.ro := fun r' hr' ↦ by
    have := List.all_eq_true.mp hro r' (List.mem_range.mpr hr')
    simpa using this
  refine ⟨fun i hi ↦ kept_out hYX hkm (hby i hi).1, hnw, fun r2 b2 n2 hne hq2 hdis ↦ ?_,
    fun _ i hi ↦ (hby i hi).1,
    fun h ↦ by rw [hb] at h; cases h⟩
  · have hr1 : r ∈ B.ro := (hmem r hlt).resolve_left (by omega)
    have h2 : r2 = 0 := (hmem r2 (regions_lt hq2)).resolve_right fun h ↦
      hdis.elim (fun h' ↦ h' hr1) fun h' ↦ h' h
    subst h2
    have hbase : (B.regions (gOf σs (A.envAt k g st.data)))[0]? =
        some (rspOf m0 - BitVec.ofNat 64 F, F + 8) := by
      rw [Cut.regions_get, h0]
      have h17 : gOf σs (A.envAt k g st.data) 17 = g 17 := by
        simp only [edgeOk2, Bool.and_eq_true] at hok
        simp only [gOf, fixed_sv hok.1.1.1.1.1.1.1.1 (show 17 < 18 by decide)]
        rfl
      show some (gOf σs (A.envAt k g st.data) 17, F + 8) = _
      rw [h17, ← hA.fixed.base, BitVec.add_sub_cancel]
    rw [hbase, Option.some.injEq, Prod.mk.injEq] at hq2
    obtain ⟨rfl, rfl⟩ := hq2
    exact frame_apart hpre.1 hF hn fun i hi ↦ (hby i hi).2

/-- **A call without new regions**: the callee's contract may end at a stop; on its return it changed memory only in the
ranges `clim` and in the bytes left to it. -/
theorem call1 {tr : Steps} (hYX : ∀ p, Y p → X p) (hA : At2 k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y))) (hb : A.born = [])
    (hm : Match (A.envAt k g st.data) Sy st1.data) {l : Label} {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} {Stp : MachineState → Prop} (hspec : SpecOr tr Stp (Kraken.label! l) Pc Qc)
    (hPc : Pc st1.data)
    (hi : B.i = i) {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res resM A B B.rs.length Sy lim clim [] = true) (hal : B.aliases = []) (hbd : B.bounds = [])
    (hcov : (A.dirty ++ lim ++ clim).all (covered σs (exOf res resM) A B) = true)
    (hQ : ∀ d2, Qc st1.data d2 → (∀ r, calleeSaved r = true → d2.regs.get64 r = st1.data.regs.get64 r) ∧
      KeptOff (fun p ↦ σ0.own p ∨ Unm m0 p ∨ Y p) st1.data.dmem d2.dmem ∧ SameOutside st1.data.dmem d2.dmem fun a ↦
      InLim (A.envAt k g st.data) clim a ∨ Out σ0 S F X m0 a)
    (hP : ∀ d2, Qc st1.data d2 → P' (gC σs res resM (A.envAt k g st.data) d2) d2) :
    Eventually tr (fun st2 ↦
      At2 k m0 F (Out σ0 S F X m0) NoH B P' (gC σs res resM (A.envAt k g st.data) st2.data) st2 (rtRel (Rl σ0 Y)) ∨ Stp st2) st1 := by
  refine call_leafSR hpc hspec hPc (fun _ hpc2 hsp2 hq ↦ .done _ (.inl
    (At2.call_result (Rc := Out σ0 S F X m0) hA hm hi hok hpc2 hsp2 hq fun st2 hq ↦ ?_))) fun _ h ↦ .done _ (.inr h)
  obtain ⟨hsv, hk, hso⟩ := hQ st2.data hq
  exact ⟨⟨hso.mono fun a h ↦ h.elim .inl fun h ↦ .inr (.inl h), fun a h ↦ .inl h,
      fun r b n hr j hj ↦ hA.outer r b n hr (by rw [hb]; exact List.not_mem_nil) j hj,
      hk.map_rt fun p hp ↦ ⟨out_of_old hYX hp, rl_of_old hp⟩, hsv⟩,
    (fun _ h ↦ by cases h), fresh2_none (Nat.le_refl _), (by rw [hal]; exact fun _ h ↦ by cases h),
    (by rw [hbd]; exact fun _ h ↦ by cases h),
    (fun a h ↦ .inl (covered_all (ex := exOf res resM) (gC_gok _ _ _ _ _) hcov (h.elim id False.elim))),
    hP st2.data hq⟩

/-- **A `ret` leaf**: the return, the saved registers, and memory changed only on the frame, in the regions of `W`
(`w`) and in the bytes left to the callees. -/
theorem exit1 (hpre : RtPre rt S σ0 m0) (hF : F ≤ S) (hA : At2 k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y)))
    (h0 : A.rs[0]? = some (17, F + 8)) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : st1.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk F A.toCut Sy (.var 16) lim = true) {w : BitVec 64 → Prop}
    (hl : ∀ q ∈ A.dirty ++ lim, q.1 = 0 ∧ q.2.2 ≤ F ∨
      ∀ b n, (A.regions g)[q.1]? = some (b, n) → q.2.2 ≤ n ∧ ∀ p, InRange b n p → w p) :
    st1.pc = retOf m0 ∧ rspOf st1.data = rspOf m0 + 8#64 ∧ SavedOff (Rl σ0 Y) m0 st1.data ∧
      SameOutside m0.dmem st1.data.dmem fun p ↦
        σ0.own p ∨ scratch m0 S p ∨ (w p ∨ X p) ∨ (m0.dmem.get? p).isNone := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  refine ⟨h1, h2, ⟨h3.regs, h3.kept.off⟩, h4.mono fun p h ↦ ?_⟩
  have h5 := hpre.1.1
  rcases h with ⟨q, hq, b, n, hb, hlo, hhi⟩ | h | (h | h | h | h) | h
  · rcases hl q hq with ⟨hz, hle⟩ | h
    · rw [hz, reg0 hA h0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have h6 := rsp_sub (x := rspOf m0) (n := F) (by omega)
      exact .inr (.inl ((scratch_iff hpre.1).mpr (by omega)))
    · obtain ⟨hle, hw⟩ := h b n hb
      exact .inr (.inr (.inl (.inl (hw p ((inRange_iff (hA.wf.noWrap q.1 b n hb)).mpr (by omega))))))
  · exact h.elim
  · exact .inl h
  · exact .inr (.inl ((scratch_iff hpre.1).mpr (by rw [below_iff hpre.1 hF] at h; omega)))
  · exact .inr (.inr (.inl (.inr h)))
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inr h))

/-- `exit1` for a function that also writes the object at RDI, region 1. -/
theorem exitR (hpre : RtPre rt S σ0 m0) (hF : F ≤ S) (hA : At2 k m0 F (Out σ0 S F X m0) NoH A P g st (rtRel (Rl σ0 Y)))
    (h0 : A.rs[0]? = some (17, F + 8)) {n : Nat} (h1 : A.rs[1]? = some (5, n))
    (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : st1.pc = Int64.ofBitVec ((Sym.var 16).eval (A.envAt k g st.data))) {lim : List (Nat × Nat × Nat)}
    (hok : exitOk F A.toCut Sy (.var 16) lim = true)
    (hl : (A.dirty ++ lim).all (fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ F)) || (q.1 == 1 && decide (q.2.2 ≤ n))) = true) :
    st1.pc = retOf m0 ∧ rspOf st1.data = rspOf m0 + 8#64 ∧ SavedOff (Rl σ0 Y) m0 st1.data ∧
      SameOutside m0.dmem st1.data.dmem fun p ↦
        σ0.own p ∨ scratch m0 S p ∨ (InRange (reg m0 .rdi) n p ∨ X p) ∨ (m0.dmem.get? p).isNone := by
  refine exit1 hpre hF hA h0 hm hpc hok fun q hq ↦ ?_
  have h := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  refine h.imp id fun ⟨hz, hle⟩ b n' hb ↦ ?_
  rw [hz] at hb
  have hr := (reg1 hA h1).symm.trans hb
  rw [Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  exact ⟨hle, fun _ hp ↦ hp⟩

end

/-! ## Words -/

/-- An address's base in the entry's regions. -/
theorem base_of {env : Env} {r : Nat} {x0 : BitVec 64 × Nat} {rs0 : List (BitVec 64 × Nat)}
    (hrs : env.regions = x0 :: rs0) {x : BitVec 64 × Nat} (h : rs0[r]? = some x) : env.base (r + 1) = x.1 :=
  Env.base_eq (n := x.2) (by rw [hrs, List.getElem?_cons_succ]; exact h)

/-- The bytes of a word, as a cut knows them. -/
theorem word_byte {d : DataMem} {q x : BitVec 64} (h : WordAt d q 8 x.toNat) {i : Nat} (hi : i < 8) :
    d.get? (q + BitVec.ofNat 64 i) = some (byteOf x i) := by
  rw [WordAt.byte h hi, byteOf, Nat.pow_mul]

/-- A load of the cut's memory, a word. -/
theorem load_word {env : Env} {r o v : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 o) 8 v)
    (hv : v < 2 ^ 64) : (env.load r o 8).toNat = v := by
  rw [ProverAsm.Runtime.X64.Reserve.load_wordAt h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

end

end ProverAsm.Runtime.X64.Fmt
