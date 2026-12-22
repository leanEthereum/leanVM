module

public import ProverX64V3Clmul.Pool.MleEvalPar.Entry

/-!
# The trampoline's calls of the row evaluation (x86-64)

Memory in a claim's run relates to `dT`, the memory after `__tls_get_addr`, as `Mid` says: the
same but in the stack below the saved registers (`Low`) and the worker's slot. `J_same`: a job
byte outside the slot is as at the claim's start. `eval_call`: a call of the row evaluation on row
`i` under its contract (`EvalSpec`) writes row `i`'s value, of the claim's start memory, to its
output in the frame, and keeps `Mid`.
-/

namespace ProverX64V3Clmul.Pool.MleEvalPar

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Pool.Closure0Closure1
open ProverAsm.Runtime

@[expose] public section

/-- The trampoline's stack below its saved registers: `S - 48` bytes from `S` below the entry's
RSP, up to `fb m + 104`. -/
def Low (m : MachineData) (S : Nat) (p : BitVec 64) : Prop :=
  InRange (rspOf m - BitVec.ofNat 64 S) (S - 48) p

/-- Memory in the claim's run, from `dT` (after `__tls_get_addr`): the same but in `Low` and the
worker's slot, its mapped memory kept. -/
def Mid (S : Nat) (y : MleLayout) (w : Nat) (m : MachineData) (dT d : DataMem) : Prop :=
  SameOutside dT d (fun p ↦ Low m S p ∨ InRange (y.slot w) 32 p) ∧ Kept dT d

end

public section

section
variable [Kraken.Labels] {S S' : Nat} {y : MleLayout} {cell : BitVec 64} {σ : RtState}
  {m : MachineData} {c : Claim}

/-- A job byte is in no `Low`. -/
theorem J_notLow (hx : Ctx S S' y cell σ m c) {p : BitVec 64} (hp : MleJ y cell p) : ¬ Low m S p :=
  fun h ↦ hx.J p (by
    have := hx.st.1
    unfold Low scratchRet InRange at *
    omega) hp

/-- A byte the row evaluation reads is as at the claim's start, in a memory `Mid` relates to
`dT`, `dT` as `MemOk` says. -/
theorem J_same (hx : Ctx S S' y cell σ m c) {dT d : DataMem} (hT : MemOk S σ (fun _ ↦ False) m dT)
    (hmid : Mid S y c.worker m dT d) {p : BitVec 64} (hp : MleJ y cell p)
    (hs : ¬ InRange (y.slot c.worker) 32 p) : d.get? p = m.dmem.get? p := by
  rw [hmid.1 p fun h ↦ h.elim (J_notLow hx hp) hs]
  refine hT.same p (fun h ↦ hx.J p ?_ hp) (hx.Joff p hp) (J_mapped hx hp) id
  unfold scratch scratchRet InRange at *
  omega

/-- What the row evaluation reads are job bytes. -/
theorem evalJ_J {p : BitVec 64} (h : EvalJ y p) : MleJ y cell p := by
  rcases h with h | h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))

end

section
variable [Host] {S S' : Nat} {y : MleLayout} {cell : BitVec 64} {σ : RtState}
  {m : MachineData} {c : Claim}

/-- **A call of the row evaluation** on row `i`, its output at `fb + o` in the frame: back at the
return address with RSP `fb + 16`, the callee-saved registers kept, row `i`'s value at the output,
memory changed only at the output and below `fb + 8`. -/
theorem eval_call (hev : EvalSpec S') (hx : Ctx S S' y cell σ m c) {dT : DataMem}
    (hT : MemOk S σ (fun _ ↦ False) m dT) {st : MachineState} {next : Int64}
    (hpc : st.pc = Kraken.label! mleEval) (hret : retOf st.data = next)
    (hrsp : rspOf st.data = fb m + 8#64) {o : Nat} (ho1 : 16 ≤ o) (ho2 : o + 24 ≤ 104)
    (hrdi : reg st.data .rdi = fb m + BitVec.ofNat 64 o) (hrsi : reg st.data .rsi = y.mc)
    {i : Nat} (hi : i < c.stop) (hrdx : reg st.data .rdx = BitVec.ofNat 64 i)
    (hmid : Mid S y c.worker m dT st.data.dmem) (hdf : st.data.df = false)
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = next → rspOf st'.data = fb m + 16#64 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      WordAt st'.data.dmem (fb m + BitVec.ofNat 64 o) 24 (mleEv y m.dmem i).toNat →
      Mid S y c.worker m dT st'.data.dmem →
      (∀ p, ¬ InRange (fb m + BitVec.ofNat 64 o) 24 p →
        ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S - 144) p → st'.data.dmem.get? p = st.data.dmem.get? p) →
      st'.data.df = false → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hS := hx.hS
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hiR : i < y.rows := lt_of_lt_of_le hi hx.claim.2.1
  have hiH : i < 2 ^ 64 := by
    have := hx.inv.ok.rows_le
    have := hx.inv.ok.hp_lt
    omega
  have hd : ∀ q, MleJ y cell q → ¬ InRange (y.slot c.worker) 32 q → st.data.dmem.get? q = m.dmem.get? q :=
    fun q hq hs ↦ J_same hx hT hmid hq hs
  have hReads : ∀ q, y.Reads q → st.data.dmem.get? q = m.dmem.get? q := fun q hq ↦
    hd q (.inr (.inl hq)) fun h ↦ hx.inv.ok.apart q (slot_in hx.inv.ok hx.claim.2.2 h) hq
  have hkept : Kept m.dmem st.data.dmem := fun q hq ↦ hmid.2 q (hT.kept q hq)
  have hinv : MleInv y st.data.dmem := hx.inv.of_agree hkept fun q hq ↦ hd q
    (by rcases hq with h | h | h | h
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl h))))))
    (by
      rcases hq with ⟨w, hw, h⟩ | h | h | h
      · intro hs
        refine (hx.inv.words_apart w hw).2 (q - w.1).toNat (by unfold InRange at h; omega) ?_
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        exact slot_in hx.inv.ok hx.claim.2.2 hs
      · intro hs
        have : q = y.lvp := by unfold InRange at h; bv_omega
        subst this
        exact hx.inv.lv_apart (slot_in hx.inv.ok hx.claim.2.2 hs)
      · intro hs
        refine hx.inv.const_apart (q - addrOf mleConst).toNat (by unfold InRange at h; omega) ?_
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        exact slot_in hx.inv.ok hx.claim.2.2 hs
      · intro hs
        refine hx.inv.tls_apart (q - addrOf mleTlsIndex).toNat (by unfold InRange at h; omega) ?_
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        exact slot_in hx.inv.ok hx.claim.2.2 hs)
  have hfm : Mapped st.data.dmem (fb m) 160 := fun j hj ↦ hkept _ (frame_mapped hx j hj)
  have hstk : StackOk st.data S' := by
    refine ⟨by rw [hrsp]; unfold fb stackBelow; bv_omega, by rw [hrsp]; unfold fb stackBelow; bv_omega,
      fun j hj ↦ hkept _ ?_⟩
    have := hx.st.2.2 (S - 144 - S' + j) (by omega)
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 144 - S' + j) =
      rspOf st.data - BitVec.ofNat 64 S' + BitVec.ofNat 64 j by rw [hrsp]; unfold fb stackBelow; bv_omega] at this
  have hscr : ∀ p, scratchRet st.data S' p → scratchRet m S p := fun p hp ↦ by
    unfold scratchRet InRange at *
    rw [hrsp] at hp
    unfold fb stackBelow at hp
    bv_omega
  have hout : ∀ p, InRange (fb m + BitVec.ofNat 64 o) 24 p → InRange (fb m) 160 p := fun p hp ↦ by
    unfold InRange fb stackBelow at *
    bv_omega
  have hpre : EvalPre y S' i st.data := by
    refine ⟨hrsi, by rw [hrdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiH], hiR, hstk, hinv, ?_, ?_,
      ?_, ?_, hdf⟩
    · rw [hrdi]
      intro j hj
      have := hfm (o + j) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hrdi]
      unfold NoWrap fb stackBelow
      bv_omega
    · intro p hp hj
      rw [hrdi] at hp
      exact frame_notJ hx (hout p hp) (evalJ_J hj)
    · intro p hp
      refine ⟨fun hj ↦ hx.J p (hscr p hp) (evalJ_J hj), fun h ↦ ?_⟩
      rw [hrdi] at h
      unfold scratchRet at hp
      unfold InRange at hp h
      rw [hrsp] at hp
      unfold fb stackBelow at hp h
      bv_omega
  refine Eventually.bind (Spec.apply (hev y i) hpc hpre) fun st' ⟨hpc', hrsp', hpost⟩ ↦ ?_
  obtain ⟨hw, hso, hsv, hdf'⟩ := hpost
  rw [hrdi, (mleEv_local hx.inv.ok) st.data.dmem m.dmem hReads i hiR] at hw
  have hlow : ∀ p, InRange (fb m + BitVec.ofNat 64 o) 24 p ∨ scratch st.data S' p →
      Low m S p := fun p hp ↦ by
    unfold Low scratch InRange at *
    rw [hrsp] at hp
    unfold fb stackBelow at hp
    rcases hp with hp | hp <;> bv_omega
  refine cont st' (hpc'.trans hret) (by rw [hrsp', hrsp, BitVec.add_assoc]; rfl)
    (fun r hr ↦ hsv.1 r hr) hw ⟨fun p hp ↦ ?_, fun q hq ↦ hsv.2 _ (hmid.2 q hq)⟩
    (fun p h1 h2 ↦ hso p fun h ↦ ?_) hdf'
  · rw [hso p fun h ↦ hp (.inl (hlow p (by rw [hrdi] at h; exact h)))]
    exact hmid.1 p hp
  · rw [hrdi] at h
    rcases h with h | h
    · exact h1 h
    · refine h2 ?_
      unfold scratch InRange at *
      rw [hrsp] at h
      unfold fb stackBelow at h
      bv_omega

end

end

end ProverX64V3Clmul.Pool.MleEvalPar
