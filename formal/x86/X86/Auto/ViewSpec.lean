module

public import X86.Auto.ViewFree

/-!
# View-native contracts and tail jumps

A view-native contract states its precondition as `Sep` over its cells (the window with the return slot first, then
the `&mut` cells; the `&` cells read-only) plus pure facts, and its postcondition as `PostB` (an `Eff` over the cells it
writes, `Saved`, one fresh block added to the registry) or `PostN` (only its cells written, `Saved`), plus the
contents (vector views). A caller builds the precondition from `Sep.sub` and takes the postcondition by
`Views.callB`/`Views.callN`, with no bridge.

A tail jump (`TailAt`: the jump's state is the entry's: memory, RSP, DF, the callee-saved registers) is
`At2H.tailAt` from a walk that writes nothing, then `tailV`: the callee's `Spec` at that state is the function's.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot

@[expose] public section

section
variable [AllocModel]

/-- **A callee's postcondition with one fresh block** `(p, n)`: its writes inside `F` (its window first), the registry
and bytes that were not data memory; `Saved`; the block fresh and added to the registry. -/
structure PostB (d d' : MachineData) (F : List Rng) (p : BitVec 64) (n : Nat) : Prop where
  eff : Eff d.dmem d'.dmem F
  saved : Saved d d'
  fresh : Fresh d.dmem d'.dmem p n
  adds : Adds d.dmem d'.dmem p n

/-- **A callee's postcondition with no allocation**: only its cells `F` written; `Saved`. -/
structure PostN (d d' : MachineData) (F : List Rng) : Prop where
  same : SameOutside d.dmem d'.dmem fun a => ∃ c ∈ F, In c a
  saved : Saved d d'

variable {d0 : DataMem} {d d' : MachineData} {own ro B F G : List Rng}

theorem PostN.eff (h : PostN d d' F) : Eff d.dmem d'.dmem F := ⟨h.same.mono fun _ h => .inl h, h.saved.2.1⟩

/-- **A call with a fresh block**, by its view-native postcondition. -/
theorem Views.callB (hV : Views d0 d.dmem own ro B) {p : BitVec 64} {n : Nat} (hq : PostB d d' F p n) {I : List Nat}
    (hF : All2 (WIn (own ++ B)) I F) (hn : 0 < n) :
    Views d0 d'.dmem own ro (B ++ [(p, n)]) ∧ ∀ i c, (own ++ B)[i]? = some c → i ∉ I → SameOn d.dmem d'.dmem c :=
  hV.call hq.eff hF hq.fresh hq.adds hn

/-- **A call with no allocation**, by its view-native postcondition. -/
theorem Views.callN (hV : Views d0 d.dmem own ro B) (hq : PostN d d' F) {I : List Nat}
    (hF : All2 (WIn (own ++ B)) I F) :
    Views d0 d'.dmem own ro B ∧ ∀ i c, (own ++ B)[i]? = some c → i ∉ I → SameOn d.dmem d'.dmem c :=
  hV.leaf hq.eff hq.same hF

/-- An effect inside cells `F`, each within a cell of `G`, is an effect inside `G`. -/
theorem Eff.wi {d d' : DataMem} (he : Eff d d' F) {I : List Nat} (hw : All2 (WIn G) I F)
    (hnw : ∀ c ∈ G, NoWrap c.1 c.2) : Eff d d' G := by
  refine ⟨he.same.mono fun a h => ?_, he.kept⟩
  rcases h with ⟨c, hc, h⟩ | h | h
  · obtain ⟨_, _, X, hX, hw'⟩ := forall₂_mem hw hc
    have hm := List.mem_of_getElem? hX
    exact .inl ⟨X, hm, in_wi hw' (hnw X hm) h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

omit [AllocModel] in
/-- A vector view with its items' meaning changed where they agree. -/
theorem VecV.congrF {α : Type} {D : RustStd.Dec α} {d : DataMem} {h p : BitVec 64} {cap len : Nat} {f f' : Nat → α}
    (hv : VecV D d h p cap len f) (he : ∀ i < len, f i = f' i) : VecV D d h p cap len f' :=
  ⟨hv.nz, hv.capEq, hv.ptrEq, hv.lenEq, hv.le, fun i hi => (hv.get i hi).trans (he i hi)⟩

theorem PostB.wi {p : BitVec 64} {n : Nat} (h : PostB d d' F p n) {I : List Nat} (hw : All2 (WIn G) I F)
    (hnw : ∀ c ∈ G, NoWrap c.1 c.2) : PostB d d' G p n := ⟨h.eff.wi hw hnw, h.saved, h.fresh, h.adds⟩

end

/-! ## Tail jumps -/

/-- **A tail jump's state**: the entry's memory, RSP, DF and callee-saved registers. -/
structure TailAt (m d : MachineData) : Prop where
  mem : d.dmem = m.dmem
  rsp : rspOf d = rspOf m
  cs : ∀ r, calleeSaved r = true → reg d r = reg m r
  df : d.df = m.df

section
variable [XHostV] {k fsz : Nat} {m0 : MachineData} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
  {d : MachineData}

/-- A register a walk left as at the entry. -/
theorem At2H.regKept (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S d) {r : Reg64}
    (h : S.reg r = some (.var r.idx)) : reg d r = reg m0 r :=
  (hm.regs r _ h).trans (by rw [ev_var, vars_envAt]; exact hA.fixed.regs r)

/-- **A walk from the entry that writes nothing** ends in the entry's state (`TailAt`). -/
theorem At2H.tailAt (hA : At2H k m0 fsz O A P g st) (hst : st.data = m0) (hr : A.rs[0]? = some (17, fsz + 8))
    (hm : Match (A.envAt k g st.data) S d) (h0 : limOf S = []) (hsp : S.reg .rsp = some (.ptr 0 (fsz : Nat)))
    (hcs : [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun r => S.reg r == some (.var r.idx)) = true) :
    TailAt m0 d := by
  have hcs' : ∀ r, calleeSaved r = true → S.reg r = some (.var r.idx) := fun r hr => by
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hcs
    cases r <;> simp [calleeSaved] at hr <;> simp only [hcs]
  refine ⟨?_, ?_, fun r hr => At2H.regKept hA hm (hcs' r hr), hm.df.trans (hst ▸ rfl)⟩
  · refine Std.ExtHashMap.ext_getElem? fun a => ?_
    have := (hm.sameOutside_within hA.wf (writesWithin_limOf S)) a fun ⟨p, hp, _⟩ => by rw [h0] at hp; cases hp
    subst hst
    rw [show (A.envAt k g st.data).mem0 = st.data.dmem from rfl] at this
    simpa [Std.ExtHashMap.get?_eq_getElem?] using this
  · exact (At2H.reg0 hA hr hm fsz hsp).trans (below_add _ _)

omit [XHostV] in
theorem TailAt.saved {m d d' : MachineData} (ht : TailAt m d) (h : Saved d d') : Saved m d' :=
  ⟨fun r hr => (h.1 r hr).trans (ht.cs r hr), ht.mem ▸ h.2.1, h.2.2.trans ht.df⟩

variable [AllocModel] in
omit [XHostV] in
/-- A callee's postcondition at the tail state is one at the entry. -/
theorem PostB.tail {m d d' : MachineData} {F : List Rng} {p : BitVec 64} {n : Nat} (ht : TailAt m d)
    (h : PostB d d' F p n) : PostB m d' F p n :=
  ⟨ht.mem ▸ h.eff, ht.saved h.saved, ht.mem ▸ h.fresh, ht.mem ▸ h.adds⟩

variable [AllocModel] in
omit [XHostV] in
theorem Sep.tail {m d : MachineData} {own ro : List Rng} (ht : TailAt m d) (h : Sep m.dmem own ro) :
    Sep d.dmem own ro := ht.mem ▸ h

/-- **The tail jump**: the callee's contract at the entry's state is the function's. -/
theorem tailV {m d : MachineData} {e : Int64} {Pc : MachineData → Prop} {Qc Q : MachineData → MachineData → Prop}
    (hspec : Spec e Pc Qc) (ht : TailAt m d) (hP : Pc d) (hQ : ∀ d', Qc d d' → Q m d') :
    Eventually (stepX) (fun st => st.pc = X86.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨d, e⟩ :=
  (hspec d hP).mono fun _ ⟨h1, h2, h3⟩ =>
    ⟨by rw [h1]; unfold X86.retOf; rw [ht.rsp, ht.mem], by rw [h2, ht.rsp], hQ _ h3⟩

end

end

end X86.Auto.V
