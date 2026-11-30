module

public import X86.Auto.StdAlloc

/-!
# Two call rules `eq_table_serial` needs (generic; candidates for `X86/Auto`)

- `At2H.callStackV`: `At2H.callStack` whose return cut keeps regions reached by their base ghost (`aliasVarOk`: a
  caller's buffer the skeleton keeps, `Skel.regions`); `callOkS` asks no alias at all.
- `At2H.callocH`: `calloc(k, s)` (libc's, never null), as `At2H.mallocH`: its block of `k * s` bytes the new heap
  range.
-/

namespace X86.Auto

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

/-- `callOkS` with the return cut's aliases those of regions by their base ghost, the dirty ranges any regions'
(the callee's precondition and effect see the caller's frame as `LeafFoot`). -/
def callOkSV (fsz K : Nat) (res : List (Reg64 × Nat)) (A B : Cut2H) (S : SState) : Bool :=
  callOk2H [] res [] A B (relinE [] A.toCut B.toCut S) (limOf S) [(0, rspOff S - K, rspOff S)] &&
    S.reg .rsp == some (.ptr 0 (rspOff S : Int)) && decide (K ≤ rspOff S) && decide (rspOff S ≤ fsz) &&
    (fsz - rspOff S) % 16 == 0 && A.rs[0]? == some (17, fsz + 8) && decide (B.heap.length ≤ A.heap.length) &&
    aliasVarOk B && offHeap A (limOf S) && !isH A 0

section
variable [XHost] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A B : Cut2H}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}

/-- **A call of a `StackSpec` callee**, the return cut's regions by their base ghosts (`At2H.callStack`). -/
theorem At2H.callStackV (hA : At2H k m0 fsz O A P g st) {l : Label} {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop} {K : Nat} (hc : StackSpec l Pc Qc K)
    {res : List (Reg64 × Nat)} {i : Nat} {cs : List (SBool × Bool)} (hok : callOkSV fsz K res A B S = true)
    (hi : B.i = i)
    (hPc : ∀ st1 : MachineState, Match (A.envAt k g st.data) S st1.data → Kept m0.dmem st1.data.dmem →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data O S) → st1.data.df = m0.df →
      K ≤ (rspOf st1.data).toNat →
      Within (rspOf st1.data - BitVec.ofNat 64 K) (K + 8) (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) →
      (rspOf st1.data).toNat % 16 = (rspOf m0).toNat % 16 → Pc st1.data)
    (hB : ∀ st1 st2 : MachineState, Match (A.envAt k g st.data) S st1.data →
      SameOutside m0.dmem st1.data.dmem (LeafFoot A k g st.data O S) → Qc st1.data st2.data →
      KeepH (A.H k g st.data) st.data.dmem st2.data.dmem →
      P' (gCH [] res [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2.data) :
    ∀ st1, Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call l i⟩ st1 →
      Eventually (stepX) (fun st2 => At2H k m0 fsz O B P'
        (gCH [] res [] A B (relinE [] A.toCut B.toCut S) (A.envAt k g st.data) st2.data) st2) st1 := by
  simp only [callOkSV, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcall, hsp⟩, hK⟩, hof⟩, hal⟩, hr0⟩, hhl⟩, hali⟩, hoh⟩, h0⟩ := hok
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
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept hA.wf)
  have hfoot := At2H.leafFoot hA hm
  have hPc' := hPc st1 hm hk1 hfoot (hm.df.trans hA.df) (by omega) (by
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
  refine At2H.call hA (relinE_match [] A.toCut B.toCut hm) hpc hc.spec hPc' hi hcall fun st2 hq => ⟨?_,
    aliases_var hali _ _ _, hB st1 st2 hm hfoot hq fun x hx a ha => ?_⟩
  · rw [List.drop_eq_nil_of_le hhl]
    exact CallEffH.nil ((hc.frame _ _ hq).1.mono fun a h => .inl (hwin a h)) (hc.frame _ _ hq).2
  · refine ((hc.frame _ _ hq).1 a fun h => At2H.offHeap_byte hA hoff hx ha (hwin a h)).trans ?_
    exact At2H.keepLeaf hA hm hoh (writesWithin_limOf S) x hx a ha

variable [AllocModel] {c : Nat} {J : List (BitVec 64 × Nat)} {st1 : MachineState}

/-- **A call to `calloc(k, s)`** (libc's, never null) with outer ranges `allocO ++ J`, `J`'s bytes data memory at the
cut: `B`'s new heap range the block of `k * s` bytes (`At2H.mallocH`). -/
theorem At2H.callocH (hA : At2H k m0 fsz (allocO m0 fsz c ++ J) A P g st) (hw : AllocWin m0 fsz c)
    (hJ : ∀ o ∈ J, o.2 = 1 ∧ (st.data.dmem.get? o.1).isSome)
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "calloc" i))
    (hcal : Spec (Labels.label "calloc") CallocPre (Success CallocPost)) (hi : B.i = i) {σ0 : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2H σ0 res resM A B S lim [] = true) (hfc : frameCall A.toCut S fsz = true)
    (hB : ∀ st2 : MachineState, Success CallocPost st1.data st2.data →
      heapOf (B.heap.drop A.heap.length) (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        [(reg st2.data .rax, (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat)] ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      P' (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (stepX)
      (fun st2 => At2H k m0 fsz (allocO m0 fsz c ++ J) B P'
        (gCH σ0 res resM A B S (A.envAt k g st.data) st2.data) st2) st1 := by
  obtain ⟨hK0, hWm, hWn, hWg, hWo⟩ := At2H.winJ hA hw hm hfc (K := stack) (by omega)
  have hdf : st1.data.df = false := (hm.df.trans hA.df).trans hw.df
  have hk1 := hm.kept hA.wf
  refine At2H.call hA hm hpc hcal ⟨hK0, hWm, hWn, hWg, hdf⟩ hi hok fun st2 hq => ?_
  obtain ⟨hX, hal, hP⟩ := hB st2 hq
  obtain ⟨⟨-, hok2, hsv⟩, h0⟩ := hq
  obtain ⟨-, hF, -, -, -, hfr⟩ := hok2 h0
  obtain ⟨hnw, hnone, hmap, hreg⟩ := hF
  refine ⟨?_, hal, hP⟩
  rw [hX]
  refine CallEffH.one (hfr.mono fun a ha => ?_) hsv hnone hmap hnw fun hn o ho => ?_
  · rcases ha with ha | ha | ha
    · exact .inr (.inr ha)
    · exact .inr (.inl ⟨_, List.mem_append_left _ (reg_memO m0 fsz c), ha⟩)
    · exact .inr (.inl (by
        obtain ⟨o, ho, h⟩ := hWo a ha
        exact ⟨o, List.mem_append_left _ ho, h⟩))
  · rcases List.mem_append.mp ho with ho | ho
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · have hs := sep_fresh (hw.map.of_kept (hA.kept.trans hk1)) hnone
        show Apart _ _ (winBase m0 fsz c) (stack + c)
        by_cases h0c : stack + c = 0
        · -- an empty window: apart from the block as the frame above it is
          simp only [frameCall, Bool.and_eq_true, beq_iff_eq] at hfc
          have hb0 : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) := by
            show (A.regions g)[0]? = _
            rw [Cut.regions_get, hfc.1]
            rfl
          have hf := sep_fresh ((show Mapped st.data.dmem (g 17) (fsz + 8) from hA.wf.mapped 0 _ _ hb0).of_kept hk1)
            hnone
          have hbase : g 17 + BitVec.ofNat 64 fsz = rspOf m0 := hA.fixed.base
          have hwb : winBase m0 fsz c = g 17 := by
            unfold winBase
            rw [h0c, Nat.zero_add, ← hbase, BitVec.add_sub_cancel]
          rw [hwb, h0c]
          unfold SepH at hf
          unfold Apart at hf ⊢
          omega
        unfold SepH at hs
        rcases hs with hs | hs | hs
        · omega
        · omega
        · unfold Apart at hs ⊢
          omega
      · exact hreg
    · obtain ⟨h1, h2⟩ := hJ o ho
      have hs := sep_fresh (y := o.1) (m := 1) (fun i hi => by
        rw [show i = 0 by omega, BitVec.add_zero]
        exact hk1 _ h2) hnone
      rw [h1]
      unfold SepH at hs
      rcases hs with hs | hs | hs
      · omega
      · omega
      · unfold Apart at hs ⊢
        omega

end

end

end X86.Auto
