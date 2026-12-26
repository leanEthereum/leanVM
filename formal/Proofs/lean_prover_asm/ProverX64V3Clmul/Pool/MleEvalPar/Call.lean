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
variable [Kraken.Labels] {S S' : Nat} {y : MleLayout} {cell : BitVec 64}
  {m : MachineData} {c : Claim}

/-- A job byte is in no `Low`. -/
theorem J_notLow (hx : Ctx S S' y cell m c) {p : BitVec 64} (hp : MleJ y cell p) : ¬ Low m S p :=
  fun h ↦ hx.J p (by
    have := hx.st.1
    unfold Low scratchRet InRange at *
    omega) hp

/-- A byte the row evaluation reads is as at the claim's start, in a memory `Mid` relates to
`dT`, `dT` as `MemIn` says. -/
theorem J_same (hx : Ctx S S' y cell m c) {dT d : DataMem} (hT : MemIn S y cell c.worker m dT)
    (hmid : Mid S y c.worker m dT d) {p : BitVec 64} (hp : MleJ y cell p)
    (hs : ¬ y.Slots p) : d.get? p = m.dmem.get? p := by
  rw [hmid.1 p fun h ↦ h.elim (J_notLow hx hp) fun h ↦ hs (slot_in hx.inv.ok hx.claim.2.2 h)]
  exact hT.same p hp (.inl hs)

/-- What the row evaluation reads are job bytes. -/
theorem evalJ_J {p : BitVec 64} (h : EvalJ y p) : MleJ y cell p := by
  rcases h with h | h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))

/-- What the row evaluation reads is no slot. -/
theorem evalJ_notSlot {d : DataMem} (hinv : MleInv y d) {p : BitVec 64} (h : EvalJ y p) : ¬ y.Slots p := by
  rcases h with h | h | h | h
  · exact fun hs ↦ hinv.ok.apart p hs h
  · exact inv_notSlot hinv (.inl h)
  · exact inv_notSlot hinv (.inr (.inl h))
  · exact inv_notSlot hinv (.inr (.inr (.inl h)))

end

section
variable [Host] {S S' : Nat} {y : MleLayout} {cell : BitVec 64}
  {m : MachineData} {c : Claim} {Rd Wr : BitVec 64 → Prop}

/-- **A call of the row evaluation** on row `i`, its output at `fb + o` in the frame: back at the
return address with RSP `fb + 16`, the callee-saved registers kept, row `i`'s value at the output,
memory changed only at the output and below `fb + 8`. -/
theorem eval_call (hev : EvalSpec S') (hx : Ctx S S' y cell m c) (ha : MleIn S y cell c.worker m Rd Wr) {dT : DataMem}
    (hT : MemIn S y cell c.worker m dT) {st : MachineState} {next : Int64}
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
      st'.data.df = false → Eventually (step1Acc Rd Wr Host.exe) R st') :
    Eventually (step1Acc Rd Wr Host.exe) R st := by
  have hS := hx.hS
  have h1 := hx.st.1
  have h2 := hx.st.2.1
  have hiR : i < y.rows := lt_of_lt_of_le hi hx.claim.2.1
  have hiH : i < 2 ^ 64 := by
    have := hx.inv.ok.rows_le
    have := hx.inv.ok.hp_lt
    omega
  have hReads : ∀ q, y.Reads q → st.data.dmem.get? q = m.dmem.get? q := fun q hq ↦
    J_same hx hT hmid (.inr (.inl hq)) fun h ↦ hx.inv.ok.apart q h hq
  have hkept : ∀ q, scratchRet m S q ∨ MleJ y cell q → (st.data.dmem.get? q).isSome := fun q hq ↦ hmid.2 q (hT.kept q hq)
  have hinv : MleInv y st.data.dmem := mleInv_of_mapped hx.inv
    (fun q hq ↦ hkept q (.inr (by
      rcases hq with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact inv_inJ (.inr (.inr (.inl h)))
      · exact inv_inJ (.inr (.inr (.inr h))))))
    fun q hq ↦ J_same hx hT hmid (inv_inJ hq) (inv_notSlot hx.inv hq)
  have hfm : Mapped st.data.dmem (fb m) 160 := fun j hj ↦
    hkept _ (.inl (frame_inStack hx.st (by omega) hj))
  obtain ⟨hstk, hscr⟩ := call_stack hS hx.st hrsp fun p hp ↦ hkept p (.inl hp)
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
  have hein : EvalIn y S' st.data Rd Wr := by
    refine ⟨fun p hp ↦ ha.rd p (evalJ_J hp) (evalJ_notSlot hx.inv hp), fun p hp ↦ ?_, fun p hp ↦ ha.stk p (hscr p hp)⟩
    rw [hrdi] at hp
    exact ha.stk p (frame_inStack' hx.st (by omega) (hout p hp))
  refine Eventually.bindR (hev.apply hpc hpre hein) fun st' ⟨hpc', hrsp', hpost⟩ ↦ ?_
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
