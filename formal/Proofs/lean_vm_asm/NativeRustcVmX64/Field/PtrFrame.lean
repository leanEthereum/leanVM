module

public import NativeRustcVmX64.Field.Call
public import NativeRustcVm.Arrays.ReadLemmas

namespace NativeRustcVmX64.Field

open NativeRustcX64 NativeRustcX64.Sym
open NativeRustcVm (EWAt ewOf WordAt wordBytes)

@[expose] public section

/-- The extra regions hold the input(s) while preparing calls, or the result during stores. -/
abbrev ptrEnv (m0 m : MachineData) (F : Nat) (rs : List (BitVec 64 × Nat))
    (ro : List Nat) (ret : BitVec 64) (vars : Nat → BitVec 64 := fun _ ↦ 0) : Env :=
  { Env.ofMachine m ((stackBelow m0 F, F + 8) :: rs) vars ret with roRegions := ro }
/-- The live frame, with the saved registers at their actual slots. Local bytes below the saved
registers may change before the next call. -/
abbrev Live (m0 m : MachineData) (F N o : Nat) (used : List Reg64)
    (slots : List (Reg64 × Nat)) : Prop :=
  Fr m0 m F N o used m ∧ Slots m0 m F slots

end

public section

variable {m0 m m' : MachineData} {F N : Nat} {used : List Reg64} {slots : List (Reg64 × Nat)}

/-- An external argument is apart from the part of the stack that is used as a symbolic region. -/
theorem arg_apart (g : Geo m0 F N) {p : BitVec 64} (h : EWArgOk m0 p N) :
    Apart (stackBelow m0 F) (F + 8) p 24 := by
  have ha := h.2.2
  unfold Apart at *
  rw [g.base, g.below] at *
  have := g.sp
  have := g.le
  omega

private theorem live_readable {p : BitVec 64} (hp : EWArgOk m0 p N) (hk : Kept m0.dmem m.dmem) :
    Mapped m.dmem p 24 ∧ NoWrap p 24 :=
  ⟨fun i hi ↦ hk _ (hp.1 i hi), hp.2.1⟩

/-- The stack and one extension-field argument. -/
theorem ptr_wf_one (g : Geo m0 F N) (hk : Kept m0.dmem m.dmem) {p : BitVec 64}
    (hp : EWArgOk m0 p N) {ret : BitVec 64} {vars : Nat → BitVec 64} :
    (ptrEnv m0 m F [(p, 24)] [] ret vars).WF :=
  Env.wf_of ⟨⟨fun i hi ↦ hk _ (g.okF.2.2 i hi), frame_noWrap g.okF⟩, live_readable hp hk, trivial⟩
    (List.pairwise_pair.mpr (arg_apart g hp))

/-- The two read-only arguments may overlap one another: only the frame is writable. -/
theorem ptr_wf_two (g : Geo m0 F N) (hk : Kept m0.dmem m.dmem) {a b : BitVec 64}
    (ha : EWArgOk m0 a N) (hb : EWArgOk m0 b N) {ret : BitVec 64} :
    (ptrEnv m0 m F [(a, 24), (b, 24)] [1, 2] ret).WFRo := by
  refine Env.wf_of_ro ⟨⟨fun i hi ↦ hk _ (g.okF.2.2 i hi), frame_noWrap g.okF⟩,
    live_readable ha hk, live_readable hb hk, trivial⟩ ?_
  intro r r' p p' n n' hro hne hr hr'
  have h0 : r = 0 := by
    change ([(stackBelow m0 F, F + 8), (a, 24), (b, 24)] : List _)[r]? = _ at hr
    cases r with
    | zero => rfl
    | succ r =>
      cases r with
      | zero => exact (hro List.mem_cons_self).elim
      | succ r =>
        cases r with
        | zero => exact (hro (List.mem_cons_of_mem _ List.mem_cons_self)).elim
        | succ r => simp at hr
  subst r
  change some (stackBelow m0 F, F + 8) = some (p, n) at hr
  cases hr
  cases r' with
  | zero => exact (hne rfl).elim
  | succ r =>
    cases r with
    | zero => cases hr'; exact arg_apart g ha
    | succ r =>
      cases r with
      | zero => cases hr'; exact arg_apart g hb
      | succ r => simp at hr'

/-- An unchanged input word in a state that only changed its private stack. -/
theorem arg_ewOf (g : Geo m0 F N) {p : BitVec 64} (ha : EWArgOk m0 p N)
    (hs : SameOutside m0.dmem m.dmem (InRange (stackBelow m0 N) N)) :
    ewOf m.dmem p = ewOf m0.dmem p := by
  apply NativeRustcVm.ewOf_congr
  intro i hi
  apply hs _
  have hn : p.toNat + 24 ≤ 2 ^ 64 := ha.2.1
  rw [inRange_N g, toNat_add_ofNat _ _ (by omega)]
  have hap := ha.2.2
  unfold Apart at hap
  rw [g.below] at hap
  have := g.sp
  omega

private theorem wordBytes_eq_map (w : UInt64) :
    wordBytes w = (List.range 8).map (byteOf w.toBitVec) := by
  rw [NativeRustcVm.wordBytes_eq]
  rfl

/-- Reading an argument's limb in the environment. -/
theorem loadWord {E : Env} {r o : Nat} {w : UInt64}
    (h : WordAt E.mem0 (E.base r + BitVec.ofNat 64 o) w) : E.load r o 8 = w.toBitVec := by
  unfold WordAt at h
  rw [wordBytes_eq_map] at h
  rw [Env.load_of_bytesAt (by simp) h, ofInt_ofBytes_byteOf']

section
variable [Kraken.Labels]

/-- Bytes of an exact word store, expressed in the common field representation. -/
theorem storeWord {E : Env} {S : SState} (hm : Match E S m) {b : BitVec 64}
    {r o sz : Nat} {v : Sym} {w : UInt64} (hb : E.regions[r]? = some (b, sz))
    (hle : o + 8 ≤ sz) (hw : ∀ i < 8, findWrite r (o + i) S.mem = some (v, i))
    (hv : v.eval E = w.toBitVec) : WordAt m.dmem (b + BitVec.ofNat 64 o) w := by
  have h := hm.bytesAt_write hb hle hw
  rw [hv, ← wordBytes_eq_map] at h
  exact h

/-- Use an initialized word as an atom of a symbolic block, without counting it as a write. -/
theorem knownWord {E : Env} {S : SState} (hm : Match E S m) {r o : Nat} {v : Sym}
    (h : WordAt E.mem0 (E.base r + BitVec.ofNat 64 o) (.ofBitVec (v.eval E))) :
    Match E (S.withKnownBytes r o 8 v) m := by
  have hw : BytesAt E.mem0 (E.base r + BitVec.ofNat 64 o)
      ((List.range 8).map (byteOf (v.eval E))) := by
    change NativeRustcVm.BytesAt _ _ _
    simpa only [WordAt, wordBytes_eq_map, UInt64.toBitVec_ofBitVec] using h
  refine hm.withKnownBytes fun i hi ↦ ?_
  rw [← addr_add, hw i (by simp [hi])]
  simp

/-- A frame-only block may update locals, but not the old saved register slots. -/
theorem Live.frameBlock (g : Geo m0 F N) {o : Nat}
    (h : Live m0 m F N o used slots) {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64}
    {S : SState} {o' L : Nat} (hm : Match (ptrEnv m0 m F rs ro ret) S m')
    (hwf : (ptrEnv m0 m F rs ro ret).WFRo)
    (hsp : S.reg .rsp = some (.ptr 0 (o' : Int))) (hkeep : keepsExcept used S = true)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L) (hL : L ≤ F)
    (hs : ∀ p ∈ slots, L ≤ p.2) : Live m0 m' F N o' used slots := by
  have hwrite : ∀ {p}, Written (ptrEnv m0 m F rs ro ret) S p →
      (rspOf m0).toNat - F ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat - F + L := by
    intro p hp
    obtain ⟨w, hw', b, sz, hb, h1, h2⟩ := hp
    obtain ⟨hr, ho⟩ := hw w hw'
    rw [hr] at hb
    change some (stackBelow m0 F, F + 8) = some (b, sz) at hb
    cases hb
    rw [g.base] at h1 h2
    omega
  refine ⟨⟨?_, ?_, fun _ _ _ ↦ rfl, ?_, fun p hp ↦ hm.kept_ro hwf _ (h.1.kept p hp)⟩,
    fun p hp ↦ ?_⟩
  · show m'.regs.get64 .rsp = _
    rw [hm.regs _ _ hsp]
    exact congrArg (stackBelow m0 F + ·) (BitVec.ofInt_natCast _ _)
  · intro r hr hn
    exact (hm.regs r _ (keepsExcept_reg hkeep hr hn)).trans (h.1.regs r hr hn)
  · intro p hp
    rw [hm.get?_mem0_ro hwf fun hw' ↦ hp ?_]
    · exact h.1.same p hp
    · have hwr := hwrite hw'
      rw [inRange_N g]
      have := g.sp
      have := g.le
      omega
  · obtain ⟨hl, hh, hv⟩ := h.2 p hp
    refine ⟨hl, hh, fun i hi ↦ ?_⟩
    simp only [List.length_map, List.length_range] at hi
    rw [addr_add, hm.get?_mem0_ro hwf fun hw' ↦ ?_, ← addr_add]
    · exact hv i (by simp [hi])
    · have hwr := hwrite hw'
      rw [g.addr (by omega)] at hwr
      have := hs p hp
      omega

omit [Kraken.Labels] in
/-- Once a call has returned, its saved slots can be read directly in the new state. -/
theorem Live.afterCall (g : Geo m0 F N) (h : Live m0 m F N 0 used slots)
    {C : Nat} (hC : F + C ≤ N) (hsp : rspOf m' = rspOf m + 8#64)
    (hsv : Saved m m') (hso : SameOutside m.dmem m'.dmem (InRange (stackBelow m C) C)) :
    Live m0 m' F N 8 used slots := by
  have h' := h.1.call g hC hsp hsv hso
  refine ⟨{ h' with frame := fun _ _ _ ↦ rfl }, fun p hp ↦ ?_⟩
  obtain ⟨hl, hh, hv⟩ := h.2 p hp
  refine ⟨hl, hh, fun i hi ↦ ?_⟩
  simp only [List.length_map, List.length_range] at hi
  rw [addr_add, h'.frame _ (by omega) (by omega), ← addr_add]
  exact hv i (by simp [hi])

/-- A pointer-reading prologue prepares the saved slots, possibly including the first call. -/
theorem Live.start (g : Geo m0 F N) {rs : List (BitVec 64 × Nat)} {ro : List Nat}
    {ret : BitVec 64} {S : SState} {o : Nat}
    (hm : Match (ptrEnv m0 m0 F rs ro ret) S m) (hwf : (ptrEnv m0 m0 F rs ro ret).WFRo)
    (hsp : S.reg .rsp = some (.ptr 0 (o : Int))) (hkeep : keepsExcept used S = true)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F)
    (hs : ∀ p ∈ slots, 8 ≤ p.2 ∧ p.2 + 8 ≤ F ∧
      ∀ i < 8, findWrite 0 (p.2 + i) S.mem = some (.reg p.1, i)) :
    Live m0 m F N o used slots := by
  have h : Live m0 m0 F N F used [] :=
    ⟨⟨by simpa using (frame_add (m0 := m0) F 0).symm,
      fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ h ↦ h⟩,
      fun _ hp ↦ (List.not_mem_nil hp).elim⟩
  refine ⟨(h.frameBlock g hm hwf hsp hkeep hw le_rfl (by simp)).1, fun p hp ↦ ?_⟩
  obtain ⟨hl, hh, hv⟩ := hs p hp
  exact ⟨hl, hh, hm.bytesAt_write (r := 0) (sz := F + 8) rfl (by omega) hv⟩

end

section
variable [Host]

/-- Continue a block at its checked address with a read-only pointer environment. -/
theorem exec_at_ptr {E : Env} {ds : List Directive} {j : Nat} {S S' : SState} {x : Exit}
    {st : MachineState} {R : MachineState → Prop}
    (hk : ds.IsInfixAt Host.prog j) (hr : exec ds S = some (S', x)) (hwf : E.WFRo)
    (hret : ∀ l, x = .call l → E.ret = (Host.addrOf (j + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf j) (hm : Match E S st.data)
    (cont : ∀ st', Match E S' st'.data → PcOk E x (Host.addrOf (j + ds.length)) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  cases hpc
  exact exec_then_ro hk hr hwf hret hm cont

/-- Return from a block writing only through the result pointer and restoring the saved slots. -/
theorem Live.finishIn (g : Geo m0 F N) (h : Live m0 m F N 8 used slots)
    {p : BitVec 64} {extra : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState}
    {st : MachineState} {next : Int64} {vars : Nat → BitVec 64}
    (hwf : (ptrEnv m0 m F ((p, 24) :: extra) [] ret vars).WF)
    (hm : Match (ptrEnv m0 m F ((p, 24) :: extra) [] ret vars) S st.data)
    (hc : PcOk (ptrEnv m0 m F ((p, 24) :: extra) [] ret vars) (.ret (.load 0 F 8)) next st)
    (hsp : S.reg .rsp = some (.ptr 0 ((F + 8 : Nat) : Int)))
    (hr : restores slots used S = true)
    (hw : ∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 24) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      SameOutside m0.dmem st.data.dmem (fun a ↦ InRange p 24 a ∨ InRange (stackBelow m0 N) N a) ∧
      Saved m0 st.data := by
  let E := ptrEnv m0 m F ((p, 24) :: extra) [] ret vars
  have hnoWrap : NoWrap p 24 := hwf.noWrap 1 p 24 rfl
  simp only [restores, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hr
  obtain ⟨hslots, hregs⟩ := hr
  have hload : E.load 0 F 8 = (frameEnv m0 m F (ret := ret)).load 0 F 8 := rfl
  refine ⟨?_, ?_, fun a ha ↦ ?_, fun r hcs ↦ ?_, fun a ha ↦ hm.kept hwf _ (h.1.kept a ha)⟩
  · simp only [PcOk] at hc
    rw [hc]
    change Int64.ofBitVec (E.load 0 F 8) = retOf m0
    rw [hload]
    exact load_ret g.okF (g.ret_same h.1.same)
  · show st.data.regs.get64 .rsp = _
    rw [hm.regs _ _ hsp]
    exact frame_rsp F 8
  · rw [hm.get?_mem0 hwf fun hw' ↦ ?_]
    · exact h.1.same _ (fun h' ↦ ha (Or.inr h'))
    · obtain ⟨w, hw₁, b, sz, hb, h1, h2⟩ := hw'
      obtain ⟨hr, hn⟩ := hw w hw₁
      rw [hr] at hb
      change some (p, 24) = some (b, sz) at hb
      cases hb
      apply ha ∘ Or.inl
      rw [inRange_iff hnoWrap]
      omega
  · have hh := hregs r (mem_allRegs r)
    simp only [hcs, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at hh
    rcases hh with ⟨q, hq, he⟩ | ⟨hu, hS⟩
    · rw [← he, hm.regs q.1 _ (hslots q hq)]
      exact load_slot h.1 h.2 (vars := fun _ ↦ 0) (ret := ret) hq
    · rw [hm.regs r _ (beq_iff_eq.mp hS)]
      exact h.1.regs r hcs (fun hu' ↦ hu r hu' rfl)

/-- Return to the caller with only the result and private stack writable. -/
theorem Live.finish (g : Geo m0 F N) (h : Live m0 m F N 8 used slots)
    {p : BitVec 64} (hp : EWArgOk m0 p N) {ret : BitVec 64} {S : SState}
    {st : MachineState} {next : Int64}
    (hm : Match (ptrEnv m0 m F [(p, 24)] [] ret) S st.data)
    (hc : PcOk (ptrEnv m0 m F [(p, 24)] [] ret) (.ret (.load 0 F 8)) next st)
    (hsp : S.reg .rsp = some (.ptr 0 ((F + 8 : Nat) : Int)))
    (hr : restores slots used S = true)
    (hw : ∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 24) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      SameOutside m0.dmem st.data.dmem (fun a ↦ InRange p 24 a ∨ InRange (stackBelow m0 N) N a) ∧
      Saved m0 st.data :=
  h.finishIn g (ptr_wf_one g h.1.kept hp) hm hc hsp hr hw

/-- Apply a stack-only callee such as `clmul` or `ksquare`, retaining the saved slots. -/
theorem Live.invoke (g : Geo m0 F N) {st : MachineState}
    (h : Live m0 st.data F N 0 used slots)
    {E : Env} {l : Label} {next : Int64} (hpc : PcOk E (.call l) next st) {C : Nat}
    (hC : F + C ≤ N) {Q : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) (fun d ↦ StackOk d C) Q)
    (hQ : ∀ m m', Q m m' → SameOutside m.dmem m'.dmem (InRange (stackBelow m C) C) ∧ Saved m m')
    {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = next → Q st.data st'.data → Live m0 st'.data F N 8 used slots →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  call_then hpc hspec (h.1.stackOk g hC) fun st' hpc' hsp hq ↦
    cont st' hpc' hq (h.afterCall g hC hsp (hQ _ _ hq).2 (hQ _ _ hq).1)

end

/-- Read the three limbs corresponding to a memory representation of an extension element. -/
theorem loadEW {E : Env} {r : Nat} {x : NativeVm.Model.EW}
    (h : EWAt E.mem0 (E.base r) x) :
    E.load r 0 8 = x.c0.toBitVec ∧ E.load r 8 8 = x.c1.toBitVec ∧
      E.load r 16 8 = x.c2.toBitVec := by
  obtain ⟨h0, h1, h2⟩ := NativeRustcVm.ewAt_iff.mp h
  rw [← BitVec.add_zero (E.base r)] at h0
  exact ⟨loadWord h0, loadWord h1, loadWord h2⟩

end

end NativeRustcVmX64.Field
