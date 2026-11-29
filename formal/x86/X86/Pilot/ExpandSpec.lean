module

public import X86.Pilot.ExpandMul

/-!
# `constraints::expand`'s pool task (`New_call_23`): the contract

The steps joined: the term loop (`Sym.loop` on the terms left, `termLoop`), an item (`itemStep`), the item loop
(`Sym.loop` on the items left), with `partial::<F64>`'s, `mul_base_unreduced`'s (with its frame) and `reduce`'s
contracts as hypotheses.
-/

namespace X86.Pilot.ExpandSpec

open X86.Sym X86.Code.F.New_call_23 X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv
  X86.Pilot.ExpandCase X86.Pilot.ExpandCalls2

@[expose] public section

variable [Host]

/-- **The term loop**: from any term's head, `reduce`'s return. -/
theorem termLoop {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partL) Partial.Pre Partial.Post)
    (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData} (hpre : Pre m) {v t : Nat}
    {st : MachineState} (hH : TH k m v t st) : Eventually (step1 Host.exe) (AtR k m v) st := by
  refine Sym.loop (Q := AtR k m v) (fun n st => ∃ t, TH k m v t st ∧ n = (linOf m (cOf m v)).2 - t)
    (fun n st hI => ?_) ⟨t, hH, rfl⟩
  obtain ⟨t, hH, hn⟩ := hI
  have htl := hH.tw.tl
  have after : ∀ s, AtM2 k m v t s → Eventually (step1 Host.exe)
      (fun s' => AtR k m v s' ∨ ∃ n' < n, ∃ t', TH k m v t' s' ∧ n' = (linOf m (cOf m v)).2 - t') s := fun s hM =>
    Eventually.mono (ExpandMul.mStep hp hred hpre s hM) fun s' h => h.elim
      (fun hT => .inr ⟨(linOf m (cOf m v)).2 - (t + 1), by omega, t + 1, hT, rfl⟩) .inl
  exact Eventually.bind (ExpandTerm.tStep hp hpart hpre st hH) fun s1 h1 => h1.elim
    (fun hV => Eventually.bind (ExpandMul.vStep hp hmbu hpre s1 hV) after)
    (fun hQ => Eventually.bind (ExpandMul.qStep hp hmbu hpre s1 hQ) after)

/-- **An item**: from its head, the next item's head or the exit. -/
theorem itemStep {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partL) Partial.Pre Partial.Post)
    (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData} (hpre : Pre m) {v : Nat}
    {st : MachineState} (hO : OH k m v st) :
    Eventually (step1 Host.exe) (fun st' => OH k m (v + 1) st' ∨ EX k m st') st := by
  have store : ∀ s, AtR k m v s → Eventually (step1 Host.exe) (fun st' => OH k m (v + 1) st' ∨ EX k m st') s :=
    fun s hR => ExpandStore.rStep hp hpre s hR
  exact Eventually.bind (ExpandHead.headStep hp hpre st hO) fun s1 hD =>
    Eventually.bind (dStep hp hpre s1 hD) fun s2 h2 => h2.elim
      (fun hJ => Eventually.bind (ExpandLin.jStep hp hred hpre s2 hJ) fun s3 h3 => h3.elim
        (fun hT => Eventually.bind (termLoop hp hpart hmbu hred hpre hT) store) (store s3))
      (fun hOd => Eventually.bind (ExpandOdd.oStep hp hpart hpre s2 hOd) fun s3 h3 => h3.elim
        (ExpandOdd.o2Step hp hpre s3) (ExpandOdd.o3Step hp hpre s3))

/-- **The contract**: placed anywhere, the task writes each item's sixteen words, `partial::<F64>`'s,
`mul_base_unreduced`'s (with its frame) and `reduce`'s contracts assumed. -/
theorem spec {k : Nat} (hp : Placed code k) (hpart : Spec (Labels.label partL) Partial.Pre Partial.Post)
    (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS)
    (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have done : ∀ s, EX k m s → Eventually (step1 Host.exe) (Ret m) s := fun s hX => ExpandTask.exitStep hp hpre s hX
  refine Eventually.bind (ExpandHead.entry hp hpre) fun st h => h.elim (fun hO => ?_) (done st)
  refine Sym.loop (Q := Ret m) (fun n st => ∃ v, OH k m v st ∧ n = eOf m - v) (fun n st hI => ?_) ⟨_, hO, rfl⟩
  obtain ⟨v, hO, hn⟩ := hI
  have hlt := hO.lt
  exact Eventually.bind (itemStep hp hpart hmbu hred hpre hO) fun s h => h.elim
    (fun hO' => .done _ (.inr ⟨eOf m - (v + 1), by omega, v + 1, hO', rfl⟩))
    fun hX => Eventually.mono (done s hX) fun _ h => .inl h

end

end X86.Pilot.ExpandSpec
