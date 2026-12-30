module

public import NativeRustcVmX64.Whir.LanesOf.Exec
public import NativeRustcVmX64.Whir.MathFrame

namespace NativeRustcVmX64.Whir.LanesOf

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir
open NativeRustcVmX64.Vm.LanesOf
open NativeRustcVm (Region wordOf ewOf)
open NativeRustcVmX64.Transcript (frameEnv)

@[expose] public section

/-- The row. -/
abbrev rowOf (m0 : MachineData) : BitVec 64 := reg m0 .rsi
/-- The lanes. -/
abbrev outOf (m0 : MachineData) : BitVec 64 := reg m0 .rcx
/-- The row's word count. -/
abbrev lenOf (m0 : MachineData) : Nat := (reg m0 .rdx).toNat
/-- The triples' count. -/
abbrev nOf (m0 : MachineData) : Nat := lenOf m0 / 3
/-- The row's word `i` at the entry. -/
def rowW (m0 : MachineData) (i : Nat) : UInt64 :=
  wordOf m0.dmem (rowOf m0 + BitVec.ofNat 64 (8 * i))
/-- Level `0`'s lane `j`: the row's word `j`, zero past the row. -/
def l0 (m0 : MachineData) (j : Nat) : EW := if j < lenOf m0 then EW.ofK (rowW m0 j) else 0
/-- A later level's lane `j`: the row's triple `j`. -/
def tripleL (m0 : MachineData) (j : Nat) : EW := ⟨rowW m0 (3 * j), rowW m0 (3 * j + 1), rowW m0 (3 * j + 2)⟩
/-- The model's lanes. -/
def lanesM (m0 : MachineData) : Array EW :=
  NativeVm.Model.lanesOf (reg m0 .rdi).toNat (wordSlice m0 (rowOf m0) (lenOf m0))
/-- The output. -/
def outs (m0 : MachineData) : List Region := [⟨outOf m0, lanesBytes⟩]

/-- The lanes `f` below `c` written. -/
def Lanes (m0 : MachineData) (f : Nat → EW) (c : Nat) (st : MachineData) : Prop :=
  ∀ j < c, NativeRustcVm.EWAt st.dmem (outOf m0 + BitVec.ofNat 64 (24 * j)) (f j)

/-- The body keeps the saved RBX and the return address; the first `c` lanes are written. -/
structure Body (m0 : MachineData) (f : Nat → EW) (c : Nat) (st : MachineData) : Prop where
  fr : Transcript.Frame m0 8 slots 0 st
  same : ChangesIn m0 st lanesOfStack (outs m0)
  lanes : Lanes m0 f c st

/-- `lanes_of`'s postcondition, reached. -/
abbrev Post (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ LanesOfPost m0 st.data

end

public section

theorem lanesBytes_eq : lanesBytes = 1536 := rfl
theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 8 := by decide


/-! ## The model -/

/-- **Level `0`'s lanes**: the row's words, then zeros. -/
theorem lanes_l0 {m0 : MachineData} (h0 : (reg m0 .rdi).toNat = 0) (hlen : lenOf m0 ≤ 64) :
    (lanesM m0).size = 64 ∧ ∀ j (h : j < (lanesM m0).size), (lanesM m0)[j] = l0 m0 j := by
  have hw : (wordSlice m0 (rowOf m0) (lenOf m0)).size = lenOf m0 := by simp [wordSlice]
  have hs : (lanesM m0).size = 64 := by
    simp [lanesM, NativeVm.Model.lanesOf, h0, hw, LeanVM.Parameters.Whir.initialFold]
    omega
  refine ⟨hs, fun j h ↦ ?_⟩
  simp only [lanesM, NativeVm.Model.lanesOf, h0, ↓reduceIte, Array.getElem_append, Array.size_map, hw,
    Array.getElem_map, Array.getElem_replicate, l0]
  split
  · simp [wordSlice, rowW, NativeRustcVm.wordsOf]
  · rfl

/-- **A later level's lanes**: the row's triples. -/
theorem lanes_triple {m0 : MachineData} (h0 : (reg m0 .rdi).toNat ≠ 0) :
    (lanesM m0).size = nOf m0 ∧
      ∀ j (h : j < (lanesM m0).size), (lanesM m0)[j] = tripleL m0 j := by
  have hs : (lanesM m0).size = nOf m0 := by
    simp [lanesM, NativeVm.Model.lanesOf, h0, wordSlice, extRow, nOf]
  refine ⟨hs, fun j h ↦ ?_⟩
  rw [hs] at h
  have h1 : 3 * j + 2 < lenOf m0 := by unfold nOf at h; omega
  simp [lanesM, NativeVm.Model.lanesOf, h0, wordSlice, extRow, tripleL, rowW, NativeRustcVm.wordsOf,
    Array.getD_eq_getD_getElem?, h1, show 3 * j + 1 < lenOf m0 by omega, show 3 * j < lenOf m0 by omega]

/-! ## Memory -/

section
variable {m0 st st' : MachineData}

theorem pre_stack (hpre : LanesOfPre m0) : StackOk m0 8 := hpre.1
theorem pre_len (hpre : LanesOfPre m0) : lenOf m0 ≤ 64 := hpre.2.1

/-- The row and the lanes: readable, apart from the stack and from each other. -/
theorem pre_row (hpre : LanesOfPre m0) : WhirIn m0 (rowOf m0) (8 * lenOf m0) 8 := hpre.2.2.1
theorem pre_out (hpre : LanesOfPre m0) : WhirIn m0 (outOf m0) 1536 8 := hpre.2.2.2.1
theorem pre_apart (hpre : LanesOfPre m0) : Apart (outOf m0) 1536 (rowOf m0) (8 * lenOf m0) :=
  hpre.2.2.2.2

/-- **The row's words** in a body: apart from the lanes and the stack. -/
theorem row_word (hpre : LanesOfPre m0) (hc : ChangesIn m0 st lanesOfStack (outs m0)) {i : Nat}
    (hi : i < lenOf m0) : wordOf st.dmem (rowOf m0 + BitVec.ofNat 64 (8 * i)) = rowW m0 i := by
  have hr := pre_row hpre
  have ho := pre_out hpre
  refine NativeRustcVm.wordOf_congr fun b hb ↦ ?_
  rw [addr_add]
  refine hc _ fun h ↦ h.elim (fun ⟨r, hr', hp⟩ ↦ ?_) (fun h ↦ ?_)
  · simp only [outs, List.mem_singleton] at hr'
    subst hr'
    exact Arrays.not_inRange_of_apart (Arrays.apart_symm (pre_apart hpre)) hr.1.2 ho.1.2
      (by omega) hp
  · exact Arrays.not_inRange_of_apart (Arrays.apart_mono hr.2 (n'' := 8) (by decide)) hr.1.2
      (NativeRustcVm.NoWrap.mono (Transcript.frame_noWrap (pre_stack hpre) le_rfl) (by decide))
      (by omega) h

theorem Lanes.of_dmem {f : Nat → EW} {c : Nat} (h : Lanes m0 f c st) (hd : st'.dmem = st.dmem) :
    Lanes m0 f c st' := by
  unfold Lanes; rw [hd]; exact h

theorem lanes_zero (f : Nat → EW) : Lanes m0 f 0 st := fun _ h ↦ absurd h (by omega)

/-- **Lanes written** from `c`, `w` of them: the earlier ones kept. -/
theorem Lanes.extend {f : Nat → EW} {c w : Nat} (h : Lanes m0 f c st)
    (hnw : NativeRustcVm.NoWrap (outOf m0) 1536) (hcw : c + w ≤ 64)
    (hs : SameOutside st.dmem st'.dmem (InRange (outOf m0 + BitVec.ofNat 64 (24 * c)) (24 * w)))
    (hn : ∀ t < w,
      NativeRustcVm.EWAt st'.dmem (outOf m0 + BitVec.ofNat 64 (24 * (c + t))) (f (c + t))) :
    Lanes m0 f (c + w) st' := by
  intro j hj
  by_cases hjc : j < c
  · intro b hb
    have hb24 : b < 24 := by rwa [NativeRustcVm.length_ewBytes] at hb
    rw [hs _ fun hin ↦ ?_]
    · exact h j hjc b hb
    · unfold NativeRustcVm.NoWrap at hnw
      rw [addr_add, Sym.inRange_iff (NativeRustcVm.NoWrap.sub hnw (by omega)),
        toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hin
      omega
  · have := hn (j - c) (by omega)
    rwa [show c + (j - c) = j by omega] at this

/-- A lane is stored as three consecutive words. -/
theorem ewAt_write [Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) {b : BitVec 64} {n : Nat} {v : Nat → Nat → Sym}
    {r : Nat} (hb : env.regions[r]? = some (b, 24 * n)) (hw : WriteOk r S n v) {j : Nat} (hj : j < n) :
    NativeRustcVm.EWAt m.dmem (b + BitVec.ofNat 64 (24 * j))
      ⟨UInt64.ofBitVec ((v j 0).eval env), UInt64.ofBitVec ((v j 1).eval env),
        UInt64.ofBitVec ((v j 2).eval env)⟩ := by
  rw [NativeRustcVm.ewAt_iff]
  refine ⟨Transcript.wordAt_write hm hb (by omega) (hw.2 _ hj 0 (by decide)), ?_, ?_⟩
  · rw [addr_add]
    exact Transcript.wordAt_write hm hb (by omega) (hw.2 _ hj 1 (by decide))
  · rw [addr_add]
    exact Transcript.wordAt_write hm hb (by omega) (hw.2 _ hj 2 (by decide))

/-- A row word an environment loads: region `r` the row from word `o`. -/
theorem load_row (hpre : LanesOfPre m0) (hc : ChangesIn m0 st lanesOfStack (outs m0)) {env : Env}
    (hd : env.mem0 = st.dmem) {r o t : Nat} (hb : env.base r = rowOf m0 + BitVec.ofNat 64 (8 * o))
    (ht : o + t < lenOf m0) :
    UInt64.ofBitVec (env.load r (8 * t) 8) = rowW m0 (o + t) := by
  rw [Arrays.load8_eq, hd, hb, addr_add, show 8 * o + 8 * t = 8 * (o + t) by omega,
    row_word hpre hc ht]

/-! ## Environments -/

/-- The saved RBX and return address are mapped, without wrapping. -/
theorem frame_ok8 (hpre : LanesOfPre m0) (hk : Kept m0.dmem st.dmem) :
    NativeRustcVm.Mapped st.dmem (stackBelow m0 8) (8 + 8) ∧
      NativeRustcVm.NoWrap (stackBelow m0 8) (8 + 8) :=
  ⟨fun i hi ↦ hk _ ((pre_stack hpre).2.2 i hi), Transcript.frame_noWrap (pre_stack hpre) le_rfl⟩

/-- **A loop turn's environment**: the frame, `n` bytes of the row from byte `o`, `n'` bytes of
the lanes from byte `c`. -/
theorem wf3 (hpre : LanesOfPre m0) (hk : Kept m0.dmem st.dmem) {o n c n' : Nat}
    (hrow : o + n ≤ 8 * lenOf m0) (hout : c + n' ≤ 1536) (hn : 0 < n) (hn' : 0 < n')
    {vars : Nat → BitVec 64} {ret : BitVec 64} :
    (frameEnv m0 st 8 [(rowOf m0 + BitVec.ofNat 64 o, n), (outOf m0 + BitVec.ofNat 64 c, n')]
      vars ret).WF := by
  have hr := pre_row hpre
  have ho := pre_out hpre
  have hap := pre_apart hpre
  have hS := pre_stack hpre
  have hr' := Readable.keep (Readable.sub hr.1 hrow) hk
  have ho' := Readable.keep (Readable.sub ho.1 hout) hk
  have h1 : (rowOf m0).toNat + 8 * lenOf m0 ≤ 2 ^ 64 := hr.1.2
  have h2 : (outOf m0).toNat + 1536 ≤ 2 ^ 64 := ho.1.2
  have hrs : Apart (rowOf m0) (8 * lenOf m0) (stackBelow m0 8) (8 + 8) := hr.2
  have hos : Apart (outOf m0) 1536 (stackBelow m0 8) (8 + 8) := ho.2
  unfold Apart at hap hrs hos
  have e1 : (rowOf m0 + BitVec.ofNat 64 o).toNat = (rowOf m0).toNat + o :=
    toNat_add_ofNat _ _ (by omega)
  have e2 : (outOf m0 + BitVec.ofNat 64 c).toNat = (outOf m0).toNat + c :=
    toNat_add_ofNat _ _ (by omega)
  refine Transcript.frame_wf (frame_ok8 hpre hk) (Transcript.rest2_ok ⟨hr'.1, hr'.2⟩ ⟨ho'.1, ho'.2⟩
    fun _ h ↦ h) (Transcript.pairwise3 ?_ ?_ ?_)
  · show NativeRustcVm.Apart (stackBelow m0 8) (8 + 8) (rowOf m0 + BitVec.ofNat 64 o) n
    unfold NativeRustcVm.Apart; rw [e1]; omega
  · show NativeRustcVm.Apart (stackBelow m0 8) (8 + 8) (outOf m0 + BitVec.ofNat 64 c) n'
    unfold NativeRustcVm.Apart; rw [e2]; omega
  · show NativeRustcVm.Apart (rowOf m0 + BitVec.ofNat 64 o) n (outOf m0 + BitVec.ofNat 64 c) n'
    unfold NativeRustcVm.Apart; rw [e1, e2]; omega

/-- The frame's environment alone. -/
theorem wf1 (hpre : LanesOfPre m0) (hk : Kept m0.dmem st.dmem) {vars : Nat → BitVec 64}
    {ret : BitVec 64} : (frameEnv m0 st 8 [] vars ret).WF :=
  Transcript.frame_wf (frame_ok8 hpre hk) (fun _ h ↦ absurd h List.not_mem_nil)
    (List.pairwise_singleton _ _)

/-! ## Changes -/

/-- The initial push writes only its eight-byte saved-register slot. -/
theorem pro_same [Labels] {S : SState} (hpre : LanesOfPre m0)
    (hm : Match (frameEnv m0 m0 8 []) S st) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 8) :
    ChangesIn m0 st lanesOfStack (outs m0) := by
  have hwf := wf1 (st := m0) (vars := fun _ ↦ 0) (ret := 0) hpre fun _ h ↦ h
  have hs := Transcript.sameOutside_low hwf hm (r := 0) rfl (by omega) hw
  exact fun p hp ↦ hs p fun h ↦ hp (.inr h)

/-- **A block writing only lanes**: region `2` from byte `c` of the lanes, below `len`. -/
theorem same_lanes [Labels] {S : SState} {rest0 : BitVec 64 × Nat} {c n' len : Nat}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (hpre : LanesOfPre m0)
    (hc : ChangesIn m0 st lanesOfStack (outs m0))
    (hwf : (frameEnv m0 st 8 [rest0, (outOf m0 + BitVec.ofNat 64 c, n')] vars ret).WF)
    (hm : Match (frameEnv m0 st 8 [rest0, (outOf m0 + BitVec.ofNat 64 c, n')] vars ret) S st')
    (hw : ∀ w ∈ S.mem, w.r = 2 ∧ w.off + w.n ≤ len) (hlen : len ≤ n') (hcl : c + len ≤ 1536) :
    ChangesIn m0 st' lanesOfStack (outs m0) ∧
      SameOutside st.dmem st'.dmem (InRange (outOf m0 + BitVec.ofNat 64 c) len) := by
  have hso := Transcript.sameOutside_low hwf hm (r := 2) rfl hlen hw
  refine ⟨fun p hp ↦ ?_, hso⟩
  rw [hso p fun h ↦ hp (.inl ⟨_, List.mem_singleton_self _, ?_⟩)]
  · exact hc p hp
  · exact NativeRustcVm.InRange.of_sub h (pre_out hpre).1.2 (by rw [lanesBytes_eq]; omega)

end


section
variable {m0 st st' : MachineData}

/-- A register-only block preserves the written prefix and the saved RBX. -/
theorem Body.keep [Labels] {f : Nat → EW} {n : Nat} {S : SState} (hb : Body m0 f n st)
    (hpre : LanesOfPre m0) (hm : Match (frameEnv m0 st 8 []) S st')
    (h : Transcript.MidOk 8 0 slots S = true ∧ S.mem = []) : Body m0 f n st' := by
  have hwf := wf1 (st := st) (vars := fun _ ↦ 0) (ret := 0) hpre hb.fr.kept
  have hd := hm.dmem_eq hwf h.2
  exact ⟨hb.fr.of_block hwf hm h.1 slots_le, fun b hb' ↦ hd ▸ hb.same b hb', hb.lanes.of_dmem hd⟩

/-- Match a block that reads only registers and has RSP at the saved RBX. -/
theorem Body.match_body [Labels] {f : Nat → EW} {n : Nat} (hb : Body m0 f n st) :
    Match (frameEnv m0 st 8 []) bodyS st :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial

/-- The window belongs to the output and extends the prefix by its certified stores. -/
theorem Body.extend [Labels] {f : Nat → EW} {n w : Nat} {S : SState} {r : BitVec 64 × Nat}
    {v : Nat → Nat → Sym} (hb : Body m0 f n st) (hpre : LanesOfPre m0) (hcap : n + w ≤ 64)
    (hwf : (frameEnv m0 st 8 [r, (outOf m0 + BitVec.ofNat 64 (24 * n), 24 * w)]).WF)
    (hm : Match (frameEnv m0 st 8 [r, (outOf m0 + BitVec.ofNat 64 (24 * n), 24 * w)]) S st')
    (hw : WriteOk 2 S w v) (hmid : Transcript.MidOk 8 0 slots S = true)
    (hlanes : ∀ j < w, f (n + j) =
      let e := frameEnv m0 st 8 [r, (outOf m0 + BitVec.ofNat 64 (24 * n), 24 * w)]
      ⟨UInt64.ofBitVec ((v j 0).eval e), UInt64.ofBitVec ((v j 1).eval e),
        UInt64.ofBitVec ((v j 2).eval e)⟩) : Body m0 f (n + w) st' := by
  obtain ⟨hs, hsame⟩ := same_lanes hpre hb.same hwf hm hw.1 le_rfl (by omega)
  refine ⟨hb.fr.of_block hwf hm hmid slots_le, hs, hb.lanes.extend (pre_out hpre).1.2 hcap hsame ?_⟩
  intro j hj
  rw [hlanes j hj, show 24 * (n + j) = 24 * n + 24 * j by omega, ← addr_add]
  exact ewAt_write hm rfl hw hj

end

/-- Modular address arithmetic for the compiler's negative displacements. -/
theorem add_sub_offset (base : BitVec 64) {i j : Nat} (h : j ≤ i) :
    (base + BitVec.ofNat 64 i) - BitVec.ofNat 64 j = base + BitVec.ofNat 64 (i - j) := by
  conv_lhs => rw [show i = (i - j) + j by omega, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]

/-- A register still holding an entry argument can also be expressed with its natural value. -/
theorem reg_nat (m : MachineData) (r : Reg64) : reg m r = BitVec.ofNat 64 (reg m r).toNat := by simp


/-- The window and the arguments used to read its source and write its destination. -/
abbrev window (m0 st : MachineData) (o n w stride : Nat) : Env :=
  frameEnv m0 st 8 [(rowOf m0 + BitVec.ofNat 64 (8 * o), stride * w),
    (outOf m0 + BitVec.ofNat 64 (24 * n), 24 * w)]

section
variable {m0 st st' : MachineData}

/-- The packed loop writes exactly the next triples of the row. -/
theorem copy_body [Labels] {S : SState} {n w : Nat} (hpre : LanesOfPre m0)
    (hb : Body m0 (tripleL m0) n st) (hn : n + w ≤ nOf m0)
    (hwf : (window m0 st (3 * n) n w 24).WF)
    (hm : Match (window m0 st (3 * n) n w 24) S st') (hw : WriteOk 2 S w copyVal)
    (hmid : Transcript.MidOk 8 0 slots S = true) : Body m0 (tripleL m0) (n + w) st' := by
  have hlen := pre_len hpre
  have hn' : 3 * (n + w) ≤ lenOf m0 := by unfold nOf at hn; omega
  refine hb.extend hpre (by omega) hwf hm hw hmid ?_
  intro j hj
  dsimp only
  have eval (t : Nat) (ht : t < 3) :
      UInt64.ofBitVec ((copyVal j t).eval (window m0 st (3 * n) n w 24)) = rowW m0 (3 * (n + j) + t) := by
    change UInt64.ofBitVec ((window m0 st (3 * n) n w 24).load 1 (24 * j + 8 * t) 8) = _
    rw [show 24 * j + 8 * t = 8 * (3 * j + t) by omega,
      load_row hpre hb.same rfl (r := 1) (o := 3 * n) (t := 3 * j + t) rfl (by omega),
      show 3 * n + (3 * j + t) = 3 * (n + j) + t by omega]
  change tripleL m0 (n + j) =
    ⟨UInt64.ofBitVec ((copyVal j 0).eval (window m0 st (3 * n) n w 24)),
      UInt64.ofBitVec ((copyVal j 1).eval (window m0 st (3 * n) n w 24)),
      UInt64.ofBitVec ((copyVal j 2).eval (window m0 st (3 * n) n w 24))⟩
  rw [eval 0 (by decide), eval 1 (by decide), eval 2 (by decide)]
  rfl

/-- The level `0` windows embed the row's words in limb zero. -/
theorem word_body [Labels] {S : SState} {n w : Nat} (hpre : LanesOfPre m0)
    (hb : Body m0 (l0 m0) n st) (hn : n + w ≤ lenOf m0)
    (hwf : (window m0 st n n w 8).WF)
    (hm : Match (window m0 st n n w 8) S st') (hw : WindowOk 2 S w wordVal) :
    Body m0 (l0 m0) (n + w) st' := by
  have hlen := pre_len hpre
  refine hb.extend hpre (by omega) hwf hm hw.2 hw.1 ?_
  intro j hj
  have h := load_row (env := window m0 st n n w 8) (r := 1) (o := n) (t := j) hpre hb.same rfl rfl (by omega)
  change l0 m0 (n + j) = ⟨UInt64.ofBitVec ((window m0 st n n w 8).load 1 (8 * j) 8), 0, 0⟩
  rw [h, l0, ite_eq_left (show n + j < lenOf m0 by omega)]
  rfl

/-- A zero lane written past the row. -/
theorem zero_body [Labels] {S : SState} {n : Nat} (hpre : LanesOfPre m0)
    (hb : Body m0 (l0 m0) n st) (hn : lenOf m0 ≤ n) (hcap : n < 64)
    (hwf : (frameEnv m0 st 8 [(outOf m0 + BitVec.ofNat 64 (24 * n), 24 * 1)]).WF)
    (hm : Match (frameEnv m0 st 8 [(outOf m0 + BitVec.ofNat 64 (24 * n), 24 * 1)]) S st')
    (hw : WindowOk 1 S 1 zeroVal) : Body m0 (l0 m0) (n + 1) st' := by
  have hso := Transcript.sameOutside_low hwf hm (r := 1) rfl le_rfl hw.2.1
  refine ⟨hb.fr.of_block hwf hm hw.1 slots_le, fun p hp ↦ ?_,
    hb.lanes.extend (pre_out hpre).1.2 (by omega) hso fun j hj ↦ ?_⟩
  · rw [hso p fun h ↦ hp (.inl ⟨_, List.mem_singleton_self _, ?_⟩)]
    · exact hb.same p hp
    · exact NativeRustcVm.InRange.of_sub h (pre_out hpre).1.2
        (show 24 * n + 24 * 1 ≤ lanesBytes by rw [lanesBytes_eq]; omega)
  · have h0 : j = 0 := by omega
    subst h0
    have h := ewAt_write hm (r := 1) rfl hw.2 (j := 0) (by omega)
    rw [l0, ite_eq_right (show ¬ n + 0 < lenOf m0 by omega), Nat.add_zero]
    rw [Nat.mul_zero, BitVec.add_zero] at h
    exact h

end

/-! ## The end -/

section
variable {m0 st : MachineData}

/-- **The postcondition**: the model's `n` lanes written, their count in RAX. -/
theorem post_some {f : Nat → EW} {n : Nat} (hc : ChangesIn m0 st lanesOfStack (outs m0))
    (hs : Saved m0 st) (hl : Lanes m0 f n st) (hsz : (lanesM m0).size = n)
    (hf : ∀ j (h : j < (lanesM m0).size), (lanesM m0)[j] = f j)
    (hax : (reg st .rax).toNat = n) : LanesOfPost m0 st := by
  refine ⟨hax.trans hsz.symm, ?_, hc, hs⟩
  show NativeRustcVm.EWsAt st.dmem (outOf m0) (lanesM m0).toList
  refine NativeRustcVm.ewsAt_iff.mpr fun i hi ↦ ?_
  have hi' : i < (lanesM m0).size := by simpa using hi
  rw [Array.getElem_toList, hf i hi']
  exact hl i (by omega)

end

/-! ## Values -/

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bv_beq_ofNat (x : BitVec 64) {n : Nat} (h : n < 2 ^ 64) :
    (x == BitVec.ofNat 64 n) = decide (x.toNat = n) := by
  rw [bv_beq_toNat, toNat_ofNat_lt h]

theorem ult_lit (x : BitVec 64) {n : Nat} (h : n < 2 ^ 64) :
    x.ult (BitVec.ofNat 64 n) = decide (x.toNat < n) := ult_ofNat h

/-- `b5`'s R8: `8 len - 8`, the last word's byte offset. -/
theorem r8_eq (x : BitVec 64) (h : x.toNat < 65) (h0 : 0 < x.toNat) :
    x * BitVec.ofNat 64 8 + BitVec.ofNat 64 18446744073709551608 =
      BitVec.ofNat 64 (8 * (x.toNat - 1)) := by
  have hx : x * BitVec.ofNat 64 8 =
      BitVec.ofNat 64 (8 * (x.toNat - 1)) + BitVec.ofNat 64 8 := by
    conv_lhs =>
      rw [← show BitVec.ofNat 64 x.toNat = x by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    omega
  rw [hx, BitVec.add_assoc,
    show BitVec.ofNat 64 8 + BitVec.ofNat 64 18446744073709551608 = 0#64 by decide,
    BitVec.add_zero]

/-! ## Loops -/

section
variable [Host]

/-- **A loop's turns**: from turn `i` at `pc` until `Q`. -/
theorem run_loop {L : Nat → MachineData → Prop} {Q : MachineState → Prop} {pc : Int64}
    (B : Nat) (hB : ∀ i st, L i st → i < B)
    (ht : ∀ i st, L i st →
      Eventually (step1 Host.exe) (fun s ↦ Q s ∨ (L (i + 1) s.data ∧ s.pc = pc)) ⟨st, pc⟩)
    {i : Nat} {st : MachineData} (h0 : L i st) : Eventually (step1 Host.exe) Q ⟨st, pc⟩ :=
  Sym.loop (tr := step1 Host.exe) (Q := Q)
    (fun n s ↦ ∃ i, n = B - i ∧ s.pc = pc ∧ L i s.data)
    (fun n s ⟨i, hn, hpc, hL⟩ ↦ by
      obtain ⟨d, pc'⟩ := s
      simp only at hpc
      subst hpc
      have := hB i d hL
      refine (ht i d hL).mono fun s' h ↦ ?_
      rcases h with h | ⟨hL', hpc'⟩
      · exact .inl h
      · exact .inr ⟨B - (i + 1), by omega, i + 1, rfl, hpc', hL'⟩)
    (n := B - i) ⟨i, rfl, rfl, h0⟩

/-- Continue at the placed offset selected by the preceding block. -/
theorem continueAt {s : MachineState} {pc : Int64} {Q : MachineState → Prop}
    (hpc : s.pc = pc) (h : Eventually (step1 Host.exe) Q ⟨s.data, pc⟩) :
    Eventually (step1 Host.exe) Q s := by
  obtain ⟨d, pc'⟩ := s
  cases hpc
  exact h

variable {k : Nat}

theorem inf (hp : Placed code k) {b : List Directive} {j : Nat} (hb : b.IsInfixAt code j)
    (hne : b ≠ []) : b.IsInfixAt Host.prog (k + j) :=
  hb.trans hp.1 hne

/-- **A return from a body** (`b8` or `b13`, run from `bodyS`, writing nothing): the `n` lanes the
model asks for, RAX then `n`. -/
theorem done (hp : Placed code k) {m0 : MachineData} (hpre : LanesOfPre m0) {f : Nat → EW}
    {n : Nat} {st : MachineData} (hb : Body m0 f n st) (hsz : (lanesM m0).size = n)
    (hf : ∀ j (h : j < (lanesM m0).size), (lanesM m0)[j] = f j) {b : List Directive} {j : Nat}
    (hbi : b.IsInfixAt code j) (hne : b ≠ []) {S : SState}
    (hrun : exec b bodyS = some (S, .ret (.load 0 8 8)))
    (he : NativeRustcVmX64.Transcript.EpiOk 8 slots S = true ∧ S.mem = [])
    (hax : ∀ d : MachineData, Match (frameEnv m0 st 8 [] (fun _ ↦ 0) 0) S d →
      (reg d .rax).toNat = n) :
    Eventually (step1 Host.exe) (Post m0) ⟨st, Host.addrOf (k + j)⟩ := by
  have hwf := wf1 (st := st) (vars := fun _ ↦ 0) (ret := 0) hpre hb.fr.kept
  have hm : Match (frameEnv m0 st 8 [] (fun _ ↦ 0) 0) bodyS st :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb.fr.rsp_eval, trivial⟩ trivial trivial trivial
  refine exec_then (inf hp hbi hne) hrun hwf (by intro l h; cases h) hm
    fun st' hm' hpc ↦ .done _ ?_
  obtain ⟨hs, hrsp⟩ := Transcript.Frame.epilogue hb.fr hwf hm' he.1
  have hd : st'.data.dmem = st.dmem := hm'.dmem_eq hwf he.2
  refine ⟨?_, hrsp, post_some (fun p hp ↦ by rw [hd]; exact hb.same p hp) hs
    (hb.lanes.of_dmem hd) hsz hf (hax _ hm')⟩
  have hr := Transcript.Frame.load_ret (rest := []) (vars := fun _ ↦ 0) (ret := 0) hb.fr (pre_stack hpre) le_rfl
  simp only [PcOk, Sym.eval] at hpc
  exact Eq.trans hpc hr

end

end

end NativeRustcVmX64.Whir.LanesOf
