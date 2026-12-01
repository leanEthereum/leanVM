module

public import X86.Auto.Rules
public import X86.Auto.Frame

/-!
# A stack callee that also writes frame ranges above its window or the caller's regions

`At2H.callStack` takes a callee writing only its window (`K` bytes below its entry RSP). `At2H.callStackW` also lets it
write ranges `W` (`(r, lo, hi)`, bytes `[lo, hi)` of the cut's region `r`): frame bytes above the window
(`memcpy(frame + 96, …)`, `absorb(frame + 72, …)`) and caller regions (`absorb(self, …)`, `keccak_f(self + 24)`), each
covered by the target's dirty ranges and off the heap (`callOkSW`, decided). Named values born at the call (`σ0`:
values the walk computed and keeps in callee-saved registers) are the rule's `σ0`. The callee's precondition gets no
footprint fact (a dirty caller region is not in the frame): the caller's invariant carries what it needs.
-/

namespace X86.Auto

open X86.Sym X86.Cfg

@[expose] public section

/-- A call leaf of a callee writing its window (`K` bytes below its RSP) and ranges `W`, named values `σ0` born. -/
def callOkSW (σ0 : List (Nat × Sym)) (fsz K : Nat) (W : List (Nat × Nat × Nat)) (res : List (Reg64 × Nat))
    (A B : Cut2H) (S : SState) : Bool :=
  callOk2H σ0 res [] A B (relinE σ0 A.toCut B.toCut S) (limOf S) ((0, rspOff S - K, rspOff S) :: W) &&
    S.reg .rsp == some (.ptr 0 (rspOff S : Int)) && decide (K ≤ rspOff S) && decide (rspOff S ≤ fsz) &&
    (fsz - rspOff S) % 16 == 0 && A.rs[0]? == some (17, fsz + 8) && decide (B.heap.length ≤ A.heap.length) &&
    aliasVarOk B && offHeap A (limOf S) && offHeap A W && !isH A 0

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **A call of a stack callee writing ranges `W` of the caller's regions**: its precondition from the window's place
and the alignment; its effect inside the window and `W`; back at `B` with `P'`, the heap ranges kept. -/
theorem At2H.callStackW (hA : At2H k m0 fsz O A P g st) {l : Label} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} {K : Nat} (hspec : Spec (Labels.label l) Pc Qc) {σ0 : List (Nat × Sym)}
    {W : List (Nat × Nat × Nat)} {res : List (Reg64 × Nat)} {i : Nat} {cs : List (SBool × Bool)}
    (hok : callOkSW σ0 fsz K W res A B S = true) (hi : B.i = i)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      st1.data.df = m0.df → K ≤ (rspOf st1.data).toNat →
      Within (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) →
      (rspOf st1.data).toNat % 16 = (rspOf m0).toNat % 16 → Pc st1.data)
    (hfr : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data → Qc st1.data st2.data →
      SameOutside st1.data.dmem st2.data.dmem (fun a => InRange (rspOf st1.data - BitVec.ofNat 64 K) K a ∨
        InLim (A.envAt k g st.data) W a) ∧ Saved st1.data st2.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data → Qc st1.data st2.data →
      KeepH (A.H k g st.data) st.data.dmem st2.data.dmem →
      P' (gCH σ0 res [] A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => At2H k m0 fsz O B P'
        (gCH σ0 res [] A B (relinE σ0 A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkSW, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcall, hsp⟩, hK⟩, hof⟩, hal⟩, hr0⟩, hhl⟩, hali⟩, hoh⟩, hoW⟩, h0⟩ := hok
  intro st1 ⟨hm, _, hpc⟩
  have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) := by
    show (A.regions g)[0]? = _
    rw [Cut.regions_get, hr0]
    rfl
  have hnw0 := hA.wf.noWrap 0 _ _ hb0
  have hbase : g 17 + BitVec.ofNat 64 fsz = rspOf m0 := hA.fixed.base
  have hrsp : rspOf st1.data = g 17 + BitVec.ofNat 64 (rspOff S) := (hm.regs .rsp _ hsp).trans (eval_ptr hb0 _)
  have hm0 : (rspOf m0).toNat = (g 17).toNat + fsz := by rw [← hbase, toNat_add_ofNat _ _ (by omega)]
  have h1 : (rspOf st1.data).toNat = (g 17).toNat + rspOff S := by rw [hrsp, toNat_add_ofNat _ _ (by omega)]
  have hlo : rspOf m0 - BitVec.ofNat 64 fsz = g 17 := by rw [← hbase, BitVec.add_sub_cancel]
  have hw : (rspOf st1.data - BitVec.ofNat 64 K).toNat = (g 17).toNat + (rspOff S - K) := by
    rw [toNat_below (by omega)]
    omega
  have hPc' := hPc st1 hm (hA.kept.trans (hm.kept hA.wf)) (hm.df.trans hA.df) (by omega) (by
    rw [hlo]
    unfold Within
    omega) (by omega)
  have hwin : ∀ a, InRange (rspOf st1.data - BitVec.ofNat 64 K) K a →
      InLim (A.envAt k g st.data) [(0, rspOff S - K, rspOff S)] a := fun a h => by
    rw [inRange_iff (by omega), hw] at h
    exact ⟨_, List.mem_singleton_self _, g 17, fsz + 8, hb0, (by simp only; omega), (by simp only; omega)⟩
  have hoff : offHeap A [(0, rspOff S - K, rspOff S)] = true := by
    simp only [offHeap, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, h0, true_and]
    unfold sizeAt
    rw [hr0]
    simp only [Option.map_some, Option.getD_some]
    omega
  refine At2H.call hA (relinE_match σ0 A.toCut B.toCut hm) hpc hspec hPc' hi hcall fun st2 hq => ⟨?_, ?_, hB st1 st2
    hm hq fun x hx a ha => ?_⟩
  · rw [List.drop_eq_nil_of_le hhl]
    obtain ⟨hf, hs⟩ := hfr st1 st2 hm hq
    refine CallEffH.nil (hf.mono fun a h => .inl ?_) hs
    rcases h with h | ⟨q, hq, h⟩
    · obtain ⟨q, hq, h⟩ := hwin a h
      exact ⟨q, List.mem_cons.mpr (.inl (List.mem_singleton.mp hq)), h⟩
    · exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
  · exact aliases_var hali _ _ _
  · refine ((hfr st1 st2 hm hq).1 a fun h => h.elim (fun h => At2H.offHeap_byte hA hoff hx ha (hwin a h))
      fun h => At2H.offHeap_byte hA hoW hx ha h).trans ?_
    exact At2H.keepLeaf hA hm hoh (writesWithin_limOf S) x hx a ha

/-- **Bytes `[lo, hi)` of region `r` a leaf misses** (`avoid`, decided), kept. -/
theorem At2H.leafKeep (hA : At2H k m0 fsz O A P g st) {st' : MachineState}
    (hm : Match (A.envAt k g st.data) S st'.data) {r j sz lo hi : Nat} (hr : A.rs[r]? = some (j, sz)) (hhi : hi ≤ sz)
    (hav : avoid A.toCut r lo hi (limOf S) = true) :
    ∀ a, InRange (g j + BitVec.ofNat 64 lo) (hi - lo) a → st'.data.dmem.get? a = st.data.dmem.get? a := by
  have hb : (A.envAt k g st.data).regions[r]? = some (g j, sz) := by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hr]
    rfl
  intro a ha
  refine (hm.sameOutside_within hA.wf (writesWithin_limOf S)) a fun ⟨q, hq, b, n, hb', h1, h2⟩ => ?_
  have hq' := List.all_eq_true.mp hav q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hq'
  have hnw := hA.wf.noWrap r _ _ hb
  have hlt : lo < hi := by
    rcases Nat.lt_or_ge lo hi with h | h
    · exact h
    · unfold InRange at ha; omega
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at ha
  have hb2 : (A.regions g)[q.1]? = some (b, n) := hb'
  have hs := sizeAt_of hb2
  by_cases hqr : q.1 = r
  · rw [hqr, hb, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rcases hq'.1 with (h | h) | h
    · exact h hqr
    · omega
    · omega
  · have hd := hA.wf.disjoint q.1 r b (g j) n sz hqr hb' hb
    omega

end

end

end X86.Auto
