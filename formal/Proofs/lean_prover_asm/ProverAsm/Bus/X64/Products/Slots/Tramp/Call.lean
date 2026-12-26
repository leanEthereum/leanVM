module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.Head
public import ProverAsm.Runtime.X64.GotSlots

/-!
# A slot trampoline's call of its closure

Memory along the claim relates to `dT`, the memory after `__tls_get_addr`, as `Mid` says, its
expected memory `eT i` the claim's tasks before `i` run on `dT`. `task_call`: a call of the closure
on task `i`, its buffer at `fb + buf` in the frame, under its contract (`SlotTaskSpec`, the outputs as
`OutsOk` says): back at the return address or at a stop entry; on return, the task's value at the
buffer, `Mid` of `eT (i + 1)`, the frame kept above the return address but for the buffer.
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open LeanVM.Parameters

@[expose] public section

/-- The memory expected after the claim's tasks before `i`, from `dT`. -/
def eT (out : Nat → DataMem → DataMem) (c : Claim) (dT : DataMem) (i : Nat) : DataMem :=
  loopEff out { c with stop := i } dT

end

public section

section
variable {out : Nat → DataMem → DataMem} {outW : Nat → BitVec 64 → Prop} {c : Claim} {dT : DataMem}

theorem eT_start : eT out c dT c.start = dT := by
  simp [eT, loopEff]

theorem eT_succ {i : Nat} (h : c.start ≤ i) : eT out c dT (i + 1) = out i (eT out c dT i) := by
  unfold eT loopEff
  simp only
  rw [show i + 1 - c.start = (i - c.start) + 1 by omega, List.range'_1_concat, List.foldl_append,
    show c.start + (i - c.start) = i by omega]
  rfl

theorem eT_stop : eT out c dT c.stop = loopEff out c dT := rfl

theorem eT_same (h : OutLocal out outW) {i : Nat} {p : BitVec 64}
    (hp : ∀ j, c.start ≤ j → j < i → ¬ outW j p) : (eT out c dT i).get? p = dT.get? p :=
  loopEff_same h _ dT fun ⟨j, h1, h2, h3⟩ ↦ hp j h1 h2 h3

theorem eT_kept (h : OutLocal out outW) (i : Nat) : Kept dT (eT out c dT i) := loopEff_kept h _ dT

end

/-- `GotAt` at a callee's call, its stack inside the caller's, the slots' bytes the same. -/
theorem gotAt_of [Kraken.Labels] {m st : MachineData} {S S' : Nat} {areas : List (BitVec 64 × Nat)}
    {syms : List Label} (h : GotAt m S areas syms)
    (hb : ∀ l ∈ syms, ∀ i < 8, st.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      m.dmem.get? (gotAddr l + BitVec.ofNat 64 i))
    (hlo : (rspOf m - BitVec.ofNat 64 S).toNat ≤ (rspOf st - BitVec.ofNat 64 S').toNat)
    (hhi : (rspOf st - BitVec.ofNat 64 S').toNat + (S' + 8) ≤ (rspOf m - BitVec.ofNat 64 S).toNat + (S + 8)) :
    GotAt st S' areas syms := by
  refine ⟨fun l hl ↦ ?_, h.2⟩
  obtain ⟨hby, hnw, hap, har⟩ := h.1 l hl
  refine ⟨fun i hi ↦ ?_, hnw, ?_, har⟩
  · rw [hb l hl i (by rw [Int.toBytes_length] at hi; exact hi)]
    exact hby i hi
  · unfold Apart at hap ⊢
    omega

section
variable [Kraken.Labels] {n S S' : Nat} {y : SlotView} {cell : BitVec 64} {tasks : Nat}
  {P : DataMem → Prop} {inputs W : BitVec 64 → Prop} {σ : RtState} {c : Claim} {m : MachineData}

/-- The runtime's precondition at the claim's start. -/
theorem Ctx.rtPre (hx : Ctx n S S' y cell tasks P inputs W σ c m) {rt : Runtime}
    (hrt : RtAt rt σ m.dmem) : RtPre rt S σ m :=
  ⟨hx.st, hrt.1, hrt.2.1, fun p hp ↦ (hx.offRt p (.inr hp)).1, hrt.2.2,
    fun l hl i hi h ↦ (hx.offRt _ (.inr h)).2 l hl i hi (by simp [InRange])⟩

/-- A byte of a GOT slot is no job byte. -/
theorem Ctx.got_notJS (hx : Ctx n S S' y cell tasks P inputs W σ c m) {l : Label} (hl : l ∈ runtimeSyms)
    {i : Nat} (hi : i < 8) : ¬ JS y cell inputs W (gotAddr l + BitVec.ofNat 64 i) := fun h ↦
  (hx.offRt _ (.inl h)).2 l hl i hi (by simp [InRange])

theorem Ctx.got_notRet (hx : Ctx n S S' y cell tasks P inputs W σ c m) {l : Label} (hl : l ∈ runtimeSyms)
    {i : Nat} (hi : i < 8) : ¬ scratchRet m S (gotAddr l + BitVec.ofNat 64 i) := fun h ↦
  (hx.offRt _ (.inr h)).2 l hl i hi (by simp [InRange])

end

section
variable [Host] {n S S' : Nat} {y : SlotView} {cell : BitVec 64} {tasks : Nat}
  {P : DataMem → Prop} {inputs W : BitVec 64 → Prop} {σ : RtState} {c : Claim} {m : MachineData}
  {val : Nat → List E} {out : Nat → DataMem → DataMem} {outs : Nat → List (BitVec 64 × Nat)}
  {Q : Nat → DataMem → Prop}

/-- **A call of the closure** on task `i`, its buffer at `fb + buf`: at a stop entry, or back at
the return address with RSP `fb + 8`, the callee-saved registers kept, task `i`'s value at the
buffer, memory `Mid` of `eT (i + 1)`, the frame from `fb + 8` kept but for the buffer. -/
theorem task_call {cl : Label} (hcl : SlotTaskSpec S' cl y tasks P inputs val outs Q)
    (hok : OutsOk y tasks W val out outs Q) (hx : Ctx n S S' y cell tasks P inputs W σ c m)
    {rt : Runtime} (hrt : RtAt rt σ m.dmem) {dT : DataMem} (hT : MemOk n S σ m dT)
    {st : MachineState} (hpc : st.pc = Kraken.label! cl) (hrsp : rspOf st.data = fb n m)
    {buf : Nat} (hb1 : 8 ≤ buf) (hb2 : buf + 32 * n + 48 ≤ fr n)
    (hrdi : reg st.data .rdi = fb n m + BitVec.ofNat 64 buf) (hrsi : reg st.data .rsi = y.env)
    {i : Nat} (hi1 : c.start ≤ i) (hi2 : i < c.stop) (hrdx : reg st.data .rdx = BitVec.ofNat 64 i)
    (hmid : Mid S y c.worker m (eT out c dT i) st.data.dmem) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧
      rspOf st'.data = fb n m + 8#64 ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧
      EsAt st'.data.dmem (fb n m + BitVec.ofNat 64 buf) (val i) ∧
      Mid S y c.worker m (eT out c dT (i + 1)) st'.data.dmem ∧
      (∀ o, 8 ≤ o → o < fr n + 8 → (o < buf ∨ buf + 32 * n ≤ o) →
        st'.data.dmem.get? (fb n m + BitVec.ofNat 64 o) = st.data.dmem.get? (fb n m + BitVec.ofNat 64 o)) ∧
      st'.data.df = false) ∨ AtStop st') st := by
  have hS := hx.hS
  have h1 := hx.rsp_ge
  have h2 := hx.rsp_lt
  have hfb := hx.fb_toNat
  have hfr : 48 ≤ fr n := by unfold fr; omega
  have hk32 : 24 * y.k = 32 * n := by have := hx.hk; omega
  have hn0 := hx.hn
  have hiT : i < tasks := lt_of_lt_of_le hi2 hx.claim.2.1
  have hi64 : i < 2 ^ 64 := by have := hx.rdx; have := (reg m .rdx).isLt; omega
  have hloc := hok.loc
  -- Memory at the call, against the claim's start.
  have hkept : KeptOff σ.own m.dmem st.data.dmem := fun q hno hq ↦
    hmid.2 q (eT_kept hloc i q (hT.kept q hno hq))
  have hsame : ∀ p, ¬ Low m S p → ¬ y.SlotB c.worker p → ¬ W p → ¬ scratch m S p → ¬ σ.own p →
      (m.dmem.get? p).isSome → st.data.dmem.get? p = m.dmem.get? p := fun p hl hs hw hsc ho hm ↦ by
    rw [hmid.1 p fun h ↦ h.elim hl hs, eT_same hloc fun j _ hj hw' ↦ hw (hok.inW j (by omega) p hw')]
    exact hT.same p hsc ho hm
  have hJsame : ∀ p, JS y cell inputs W p → ¬ y.Slots p → ¬ W p → st.data.dmem.get? p = m.dmem.get? p :=
    fun p hp hs hw ↦ hsame p (hx.JS_notLow hp) (fun h ↦ hs (hx.slotB_slots h)) hw
      (fun h ↦ hx.JS_off hp (by rw [scratch_iff hx.st] at h; omega)) (hx.offRt p (.inl hp)).1 (hx.JS_mapped hp)
  -- The callee's stack, inside the trampoline's below its saved registers.
  have hrspN : (rspOf st.data).toNat = (rspOf m).toNat - fr n := by rw [hrsp, hfb]
  have hst : StackOk st.data S' := by
    have hstk : ∀ j < S' + 8, ¬ σ.own (rspOf st.data - BitVec.ofNat 64 S' + BitVec.ofNat 64 j) ∧
        (m.dmem.get? (rspOf st.data - BitVec.ofNat 64 S' + BitVec.ofNat 64 j)).isSome := fun j hj ↦ by
      have hm := hx.st.2.2 (S - fr n - S' + j) (by omega)
      have hsr : scratchRet m S (rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fr n - S' + j)) :=
        inRange_add_lt (by omega) (by omega)
      have hof := (hx.offRt _ (.inr hsr)).1
      have e := stack_shift (a := rspOf m) (S := S) (F := fr n) (S' := S') (j := j) (by omega) (by omega)
      rw [e] at hm hof
      rw [hrsp]
      exact ⟨hof, hm⟩
    refine ⟨by omega, by omega, fun j hj ↦ hkept _ (hstk j hj).1 (hstk j hj).2⟩
  have hstkN : (rspOf st.data - BitVec.ofNat 64 S').toNat = (rspOf m).toNat - fr n - S' := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hrspN]; omega
  have hretLow : ∀ p, scratchRet st.data S' p → Low m S p := fun p h ↦ by
    rw [scratchRet_iff hst, hrspN] at h
    rw [low_iff hx]
    omega
  have hretRet : ∀ p, scratchRet st.data S' p → scratchRet m S p := fun p h ↦ by
    have := (low_iff hx).mp (hretLow p h)
    rw [scratchRet_iff hx.st]
    omega
  -- The buffer, in the frame below the saved registers.
  have hbufN : ∀ p, InRange (fb n m + BitVec.ofNat 64 buf) (24 * y.k) p ↔
      (rspOf m).toNat - fr n + buf ≤ p.toNat ∧ p.toNat < (rspOf m).toNat - fr n + buf + 32 * n := by
    intro p
    rw [Sym.inRange_iff (by rw [hx.fb_add_toNat (by omega)]; omega), hx.fb_add_toNat (by omega), hk32]
  have hbufLow : ∀ p, InRange (fb n m + BitVec.ofNat 64 buf) (24 * y.k) p → Low m S p := fun p h ↦ by
    rw [hbufN] at h
    rw [low_iff hx]
    omega
  have hbufJS : ∀ p, InRange (fb n m + BitVec.ofNat 64 buf) (24 * y.k) p → ¬ JS y cell inputs W p :=
    fun p h hj ↦ hx.JS_notLow hj (hbufLow p h)
  have hbufNW : NoWrap (fb n m + BitVec.ofNat 64 buf) (24 * y.k) := by
    unfold NoWrap; rw [hx.fb_add_toNat (by omega)]; omega
  have hWJS : ∀ p, InRegions (outs i) p → JS y cell inputs W p := fun p h ↦
    .inr (.inr (.inr (hok.inW i hiT p h)))
  have hstkNW : NoWrap (rspOf st.data - BitVec.ofNat 64 S') (S' + 8) := by
    unfold NoWrap; rw [hstkN]; omega
  have hstkIn : ∀ p, InRange (rspOf st.data - BitVec.ofNat 64 S') (S' + 8) p → scratchRet st.data S' p :=
    fun p h ↦ h
  -- A region of job bytes is off the callee's stack.
  have hoffJS : ∀ {a : BitVec 64} {k : Nat}, NoWrap a k → 0 < k →
      (∀ j < k, JS y cell inputs W (a + BitVec.ofNat 64 j)) → OffStack st.data S' a k := fun hnw hk hj ↦
    ⟨hnw, apart_symm (apart_of_not_inRange hstkNW (by omega) hk fun j hj' hin ↦
      hx.J _ (hretRet _ (hstkIn _ hin)) (hj j hj'))⟩
  have hin1 : ∀ x : BitVec 64, InRange x 1 x := fun x ↦ by simp [InRange]
  have hinR : ∀ {a : BitVec 64} {k j : Nat}, NoWrap a k → j < k → InRange a k (a + BitVec.ofNat 64 j) :=
    fun {a _ _} hnw hj ↦ inRange_add_lt hj (by unfold NoWrap at hnw; omega)
  have hrW : ∀ r ∈ outs i, ∀ j < r.2, JS y cell inputs W (r.1 + BitVec.ofNat 64 j) := fun r hr j hj ↦
    hWJS _ ⟨r, hr, inRange_add_lt hj (by have := hok.noWrap i hiT r hr; unfold NoWrap at this; omega)⟩
  -- The closure's precondition.
  let outs' := (reg st.data .rdi, 24 * y.k) :: outs i
  have hpre : TaskPre S' inputs P outs' st.data := by
    refine ⟨hdf, hst, by rw [hrspN]; have := hx.al; have := fr_mod n; omega, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro tb htb
      obtain ⟨hby, hnw, hal⟩ := hx.ro tb htb
      have hin : ∀ j < tb.2.length, RodataBytes ((Kraken.label! tb.1).toBitVec + BitVec.ofNat 64 j) :=
        fun j hj ↦ ⟨_, List.mem_map_of_mem htb, hinR hnw hj⟩
      have hby' : BytesAt st.data.dmem (Kraken.label! tb.1).toBitVec tb.2 := fun j hj ↦ by
        rw [hJsame _ (.inr (.inl (hin j hj))) (hx.ap _ (.inr (hin j hj))).1 (hx.ap _ (.inr (hin j hj))).2]
        exact hby j hj
      refine ⟨⟨hby', hal⟩, fun j hj ↦ by rw [hby' j hj]; rfl, hnw, ?_⟩
      unfold stackOf
      exact apart_symm (apart_of_not_inRange hstkNW (by omega) (rodata_pos tb htb) fun j hj hin' ↦
        hx.J _ (hretRet _ (hstkIn _ hin')) (.inr (.inl (hin j hj))))
    · intro p hp ⟨r, hr, hpr⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [hrdi] at hpr
        exact hbufJS p hpr (.inr (.inl hp))
      · exact (hx.ap p (.inr hp)).2 (hok.inW i hiT p ⟨r, hr, hpr⟩)
    · have hl : ["memcpy", "memset"].Sublist runtimeSyms := by decide
      have hg := (RtPre.gotAt (hx.rtPre hrt) hl (areas := outs') (by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · rw [hrdi]
          refine ⟨hbufNW, by omega, fun l hl' j hj h ↦ ?_⟩
          exact (hx.offRt _ (.inr (by
            have := (hbufN _).mp h
            rw [scratchRet_iff hx.st]; omega))).2 l hl' j hj (hin1 _)
        · refine ⟨hok.noWrap i hiT r hr, hok.pos i hiT r hr, fun l hl' j hj h ↦ ?_⟩
          exact (hx.offRt _ (.inl (hWJS _ ⟨r, hr, h⟩))).2 l hl' j hj (hin1 _))).1
      refine gotAt_of hg (fun l hl' j hj ↦ ?_) (by rw [hstkN, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
        (by rw [hstkN, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega)
      have hlR : l ∈ runtimeSyms := hl.subset hl'
      have hnJ := hx.got_notJS hlR hj
      have hnR := hx.got_notRet hlR hj
      refine hsame _ (fun h ↦ hnR ?_) (fun h ↦ hnJ (hx.slotB_JS h)) (fun h ↦ hnJ (.inr (.inr (.inr h))))
        (fun h ↦ hnR ?_) ((hrt.2.2.1 l hlR).2.2 j hj) ((hrt.2.2.1 l hlR).1.1 j hj)
      · have := (low_iff hx).mp h; rw [scratchRet_iff hx.st]; omega
      · have := (scratch_iff hx.st).mp h; rw [scratchRet_iff hx.st]; omega
    · intro d' hd'
      exact hx.reads d' fun p hp ↦ (hd' p hp).trans
        (hJsame p (.inr (.inr (.inl hp))) (hx.ap p (.inl hp)).1 (hx.ap p (.inl hp)).2)
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨fun j hj ↦ hkept _ ?_ ?_, ?_⟩
        · show ¬ σ.own (reg st.data .rdi + BitVec.ofNat 64 j)
          rw [hrdi, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hx.frame_off (by omega)
        · show (m.dmem.get? (reg st.data .rdi + BitVec.ofNat 64 j)).isSome
          rw [hrdi, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hx.frame_mapped _ (by omega)
        · show OffStack st.data S' (reg st.data .rdi) (24 * y.k)
          rw [hrdi]
          refine ⟨hbufNW, Or.inr ?_⟩
          rw [hstkN, hx.fb_add_toNat (by omega)]
          omega
      · exact ⟨fun j hj ↦ hkept _ (hx.offRt _ (.inl (hrW r hr j hj))).1 (hx.JS_mapped (hrW r hr j hj)),
          hoffJS (hok.noWrap i hiT r hr) (hok.pos i hiT r hr) (hrW r hr)⟩
    · refine List.Pairwise.cons (fun r hr ↦ ?_) (hok.apart i hiT)
      show Apart (reg st.data .rdi) (24 * y.k) r.1 r.2
      rw [hrdi]
      exact apart_of_not_inRange hbufNW (by omega) (hok.pos i hiT r hr) fun j hj hin ↦
        hbufJS _ hin (hrW r hr j hj)
    · intro p hp
      refine ⟨fun h ↦ hx.J p (hretRet p h) (.inr (.inr (.inl hp))), fun ⟨r, hr, hpr⟩ ↦ ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [hrdi] at hpr
        exact hbufJS p hpr (.inr (.inr (.inl hp)))
      · exact (hx.ap p (.inl hp)).2 (hok.inW i hiT p ⟨r, hr, hpr⟩)
  have hP : TaskPre S' inputs P outs' st.data ∧ reg st.data .rsi = y.env ∧ (reg st.data .rdx).toNat = i :=
    ⟨hpre, hrsi, by rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]⟩
  refine Eventually.bind (SpecOrStop.apply' (hcl i hiT) hpc hP) fun st' h ↦ h.elim (fun ⟨hpc', hrsp', hpost⟩ ↦ ?_)
    fun hs ↦ .done _ (.inr hs)
  obtain ⟨hdf', hsv, hso, ⟨hes, hq⟩⟩ := hpost
  have hscrLow : ∀ p, scratch st.data S' p → Low m S p := fun p h ↦ by
    rw [scratch_iff hst, hrspN] at h
    rw [low_iff hx]
    omega
  refine .done _ (.inl ⟨hpc', by rw [hrsp', hrsp], fun r hr ↦ hsv.1 r hr, by rw [← hrdi]; exact hes, ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩,
    fun o ho1 ho2 ho3 ↦ hso _ fun h ↦ ?_, hdf'⟩)
  · rw [eT_succ hi1]
    by_cases hw : InRegions (outs i) p
    · exact hok.post i hiT _ _ hq p hw
    · rw [hloc.same i _ p hw, hso p fun h ↦ h.elim (fun ⟨r, hr, hpr⟩ ↦ ?_) (fun h ↦ hp (.inl (hscrLow p h)))]
      · exact hmid.1 p hp
      · rcases List.mem_cons.mp hr with rfl | hr
        · rw [hrdi] at hpr; exact hp (.inl (hbufLow p hpr))
        · exact hw ⟨r, hr, hpr⟩
  · rw [eT_succ hi1] at hq
    by_cases hw : InRegions (outs i) q
    · rw [hok.post i hiT _ _ ‹_› q hw]; exact hq
    · rw [hloc.same i _ q hw] at hq
      exact hsv.2 q (hmid.2 q hq)
  · have hoN := hx.fb_add_toNat ho2
    rcases h with ⟨r, hr, hpr⟩ | h
    · rcases List.mem_cons.mp hr with rfl | hr
      · rw [hrdi, hbufN, hoN] at hpr; omega
      · exact hx.frame_notJS (by rw [Sym.inRange_iff hx.frame_noWrap, hoN, hfb]; omega)
          (hWJS _ ⟨r, hr, hpr⟩)
    · rw [scratch_iff hst, hrspN, hoN] at h; omega

end

end

end ProverAsm.Bus.X64.Products.Tramp
