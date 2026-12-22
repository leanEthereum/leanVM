module

public import NativeRustcVmX64.Top.Seed.Exec
public import NativeRustcVmX64.Top.Basic
public import NativeRustcVmX64.Got
public import Bridge.NativeRustcVmX64.Code.Vm.Seed.Names
public meta import NativeRustcVmX64.Spec.Top
public meta import NativeRustcVmX64.Top.Seed.Exec

/-!
# `seed` on x86-64

**`seed_spec`**: rustc's `seed`, placed anywhere in the program, meets its contract (`SeedPre`,
`SeedPost`) given the contracts of `memset`, `keccak_f` and `memcpy`. Its 224-byte frame (R14, RBX
pushed at its bytes 208 to 223) holds the state from its byte 8: the IV (`b0`), zeros (`memset`),
the public input (`b1`); `keccak_f` permutes it in place, `b2` and `memcpy` copy it to the output,
`b3` restores the registers. The indirect `memset` and `memcpy` calls read loader-supplied GOT
bytes the frame does not touch.
-/

namespace NativeRustcVmX64.Top.Seed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Seed NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeRustcVmX64.Top NativeVm.Model LeanVM.Semantics LeanVM.Parameters

public section

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 224 := by native_decide
theorem slots_ge : ∀ p ∈ slots, 208 ≤ p.1 := by native_decide
theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide

/-- The frame's base. -/
abbrev fb (m0 : MachineData) : BitVec 64 := stackBelow m0 224

/-- The state `seed` permutes: the IV, the public input, zeros. -/
theorem seed_state (I P : Vector UInt64 4) :
    (Vector.ofFn (n := 25) fun i ↦
      if h : i.val < 4 then I[i.val] else if h' : i.val < 8 then P[i.val - 4] else 0).toList =
      I.toList ++ P.toList ++ List.replicate 17 0 := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [Vector.toList_ofFn, List.getElem_ofFn]
  have hl : (I.toList ++ P.toList).length = 8 := by simp
  by_cases ha : i < 4
  · simp only [ha, ↓reduceDIte]
    rw [List.getElem_append_left (by rw [hl]; omega), List.getElem_append_left (by simp; omega)]
    simp
  · by_cases hb : i < 8
    · simp only [ha, hb, ↓reduceDIte]
      rw [List.getElem_append_left (by rw [hl]; omega),
        List.getElem_append_right (by simp; omega)]
      simp
    · simp only [ha, hb, ↓reduceDIte]
      rw [List.getElem_append_right (by rw [hl]; omega), List.getElem_replicate]

/-- Zero bytes are zero words. -/
theorem wordsAt_zeros {d : DataMem} {a : BitVec 64} (k : Nat)
    (h : NativeRustcVm.BytesAt d a (List.replicate (8 * k) 0)) :
    NativeRustcVm.WordsAt d a (List.replicate k 0) := by
  have e : ∀ k, (List.replicate k (0 : UInt64)).flatMap NativeRustcVm.wordBytes =
      List.replicate (8 * k) 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.flatMap_cons, ih, show 8 * (k + 1) = 8 + 8 * k by omega,
        ← List.replicate_append_replicate]
      rfl
  unfold NativeRustcVm.WordsAt
  rw [e]
  exact h

variable [Labels] in
/-- Four words a block copied from region 1 to the frame's offset `o`. -/
theorem copied {env : Env} {Sy : SState} {d : MachineData}
    {m0 : MachineData} {F : Nat}
    (hm : Match env Sy d) (hb0 : env.regions[0]? = some (stackBelow m0 F, F + 8)) {o : Nat} (ho : o + 32 ≤ F + 8)
    (hw : ∀ q < 4, ∀ i < 8, findWrite 0 (o + 8 * q + i) Sy.mem = some (.load 1 (8 * q) 8, i))
    {P : Vector UInt64 4}
    (hP : ∀ q (hq : q < P.toList.length), (Sym.load 1 (8 * q) 8).eval env = (P.toList[q]).toBitVec) :
    NativeRustcVm.WordsAt d.dmem (off (stackBelow m0 F) o) P.toList := by
  refine wordsAt_iff.mpr fun q hq ↦ ?_
  have hq4 : q < 4 := by simpa using hq
  have h := wordAt_write hm (r := 0) (o := o + 8 * q) hb0 (by omega) (hw q hq4)
  rw [hP q hq, UInt64.ofBitVec_toBitVec] at h
  rw [off_off]
  exact h

variable [Host] {k : Nat}

/-- **`seed` meets its contract.** -/
theorem seed_spec (hp : Placed code k)
    (hmemset : Spec (Labels.label NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hkf : Spec (Labels.label NativeRustcVmX64.Vm.KeccakF.entryLabel) KeccakFPre KeccakFPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost) :
    Spec (Labels.label NativeRustcVmX64.Vm.Seed.entryLabel) SeedPre SeedPost := by
  intro m0 hpre
  unfold NativeRustcVmX64.Vm.Seed.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.Seed.entry_at]
  obtain ⟨hst, hrc, ⟨hivM, hivN⟩, ⟨hpubM, hpubN⟩, ⟨houtM, houtN⟩, hdI, hdP, hdO, hgot⟩ := hpre
  set out := reg m0 .rdi with hout
  set iv := reg m0 .rsi with hiv
  set pub := reg m0 .rdx with hpub
  set a := off (fb m0) 8 with ha
  have hss : seedStack = 704 := rfl
  have hkf' : keccakFStack = 480 := rfl
  have hn : seedStack ≤ (rspOf m0).toNat := hst.1
  have h8 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hst.2.1
  have hfnw := frame_noWrap (F := 224) hst (by native_decide)
  have hBn : (fb m0).toNat = (rspOf m0).toNat - 224 := stackBelow_toNat (by omega)
  have hBn' : (stackBelow m0 224).toNat = (rspOf m0).toNat - 224 := hBn
  have hoff : ∀ j, j < 232 → (off (fb m0) j).toNat = (rspOf m0).toNat - 224 + j := fun j hj ↦ by
    rw [toNat_off (by omega), hBn]
  have hsbn : (stackBelow m0 seedStack).toNat = (rspOf m0).toNat - 704 :=
    stackBelow_toNat (by omega)
  have hivN' : iv.toNat + 32 ≤ 2 ^ 64 := hivN
  have hpubN' : pub.toNat + 32 ≤ 2 ^ 64 := hpubN
  have houtN' : out.toNat + 200 ≤ 2 ^ 64 := houtN
  have hIA := apart_of_pair hdI
  have hPA := apart_of_pair hdP
  have hOA := apart_of_pair hdO
  simp only [stackR] at hIA hPA hOA
  unfold NativeRustcVm.Apart at hIA hPA hOA
  rw [hsbn, hss] at hIA hPA hOA
  have hrcN := hrc.2.1
  have hrcA := hrc.2.2
  unfold NativeRustcVm.Apart at hrcA
  unfold NativeRustcVm.NoWrap at hrcN
  rw [hsbn, hss] at hrcA
  have ha_n : a.toNat = (rspOf m0).toNat - 216 := by rw [ha, hoff 8 (by native_decide)]; omega
  have hFm : ∀ d : MachineData, Kept m0.dmem d.dmem →
      NativeRustcVm.Mapped d.dmem (fb m0) (224 + 8) :=
    fun d hk ↦ Mapped.keeps (frame_mapped hst (by native_decide)) hk
  have hstk : ∀ q, (rspOf m0).toNat - 704 ≤ q.toNat → q.toNat < (rspOf m0).toNat →
      NativeRustcVm.InRange (stackBelow m0 seedStack) seedStack q := by
    intro q h1 h2
    rw [inR (by unfold NativeRustcVm.NoWrap; omega), hsbn, hss]
    omega
  -- The loader slots, apart from the frame and the stack.
  have hgf : ∀ l ∈ ["memcpy", "memset"], NativeRustcVm.Apart (gotAddr l) 8 (fb m0) 232 := by
    intro l hl
    have hs := (hgot.1 l hl).2.2.1
    change NativeRustcVm.Apart (gotAddr l) 8 (stackBelow m0 seedStack) (seedStack + 8) at hs
    unfold NativeRustcVm.Apart at hs ⊢
    rw [hsbn, hss] at hs
    rw [hBn]
    omega
  have hgk : ∀ {d d' : MachineData} {W : BitVec 64 → Prop},
      NativeRustcVm.SameOutside d.dmem d'.dmem W →
      (∀ q, W q → (rspOf m0).toNat - 704 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat) →
      ∀ l ∈ ["memcpy", "memset"], ∀ i < 8,
        d'.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
          d.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
    intro d d' W hs hw l hl i hi
    apply hs
    intro h
    have hq := hw _ h
    obtain ⟨_, hgn, hgs, _⟩ := hgot.1 l hl
    change NativeRustcVm.Apart (gotAddr l) 8 (stackBelow m0 seedStack) (seedStack + 8) at hgs
    have hgn' : (gotAddr l).toNat + 8 ≤ 2 ^ 64 := hgn
    rw [NativeRustcVm.toNat_add_ofNat (by omega)] at hq
    unfold NativeRustcVm.Apart at hgs
    rw [hsbn, hss] at hgs
    omega
  -- `b0`: the prologue, the IV to the state, `call memset`.
  have hga := fun x hx ↦ (hgot.1 "memset" (by simp)).2.2.2 x hx
  have hgI := hga (iv, 32) (by simp)
  have hwf0 : (frameEnv m0 m0 224 [(iv, 32), (gotAddr "memset", 8)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.Seed.b0Offset + b0.length)).toBitVec).WF :=
    frame_wf ⟨frame_mapped hst (by native_decide), hfnw⟩
      (by
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact ⟨hivM, hivN⟩
        · exact ⟨hgot.mapped (by simp), (hgot.1 "memset" (by simp)).2.1⟩)
      (by
        have h1 := hgf "memset" (by simp)
        unfold NativeRustcVm.Apart at h1
        unfold NativeRustcX64.Apart at hgI
        dsimp only at hgI
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr ?_⟩
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> unfold NativeRustcVm.Apart <;> dsimp only <;> omega
        · unfold NativeRustcVm.Apart; dsimp only; omega)
  have hm0 : Match (frameEnv m0 m0 224 [(iv, 32), (gotAddr "memset", 8)] (fun _ ↦ 0)
      (Host.addrOf (k + NativeRustcVmX64.Vm.Seed.b0Offset + b0.length)).toBitVec) entryS m0 := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
        ⟨match_rsp, known_ptr (i := 1) rfl rfl, trivial⟩ trivial trivial
        ⟨by simp [Sym.eval, Env.base, gotAddr], trivial⟩
    · intro i hi
      simpa [Sym.eval, Env.base, frameEnv] using hgot.byte (by simp : "memset" ∈ _) hi
  refine exec_then (b0_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b0 hwf0 (fun _ _ ↦ rfl)
    hm0 fun st1 hm1 hpc1 ↦ ?_
  obtain ⟨hpro, hw1, hiv1, hrdi1, hrdx1, hrsi1, hrbx1, hr141⟩ := ok_b0
  have hf1 : Frame m0 224 slots 0 st1.data :=
    Frame.of_prologue Frame.entry hwf0 hm1 hpro slots_le slots_cs
  have hs1 : NativeRustcVm.SameOutside m0.dmem st1.data.dmem
      (NativeRustcVm.InRange (fb m0) 224) :=
    sameOutside_low hwf0 hm1 (r := 0) rfl (by native_decide) hw1
  have hR1 : ∀ q, NativeRustcVm.InRange (fb m0) 224 q →
      (fb m0).toNat ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 224 := fun q h ↦ by
    rw [inR (by unfold NativeRustcVm.NoWrap; omega)] at h; exact h
  have hsp1 : rspOf st1.data = fb m0 := by rw [hf1.sp, off_zero]
  have eRdi1 : reg st1.data .rdi = off (fb m0) 72 := (hm1.regs .rdi _ hrdi1).trans (eval_ptr0 72)
  have eRdx1 : reg st1.data .rdx = BitVec.ofNat 64 136 := hm1.regs .rdx _ hrdx1
  have eRsi1 : reg st1.data .rsi = BitVec.ofNat 64 0 := hm1.regs .rsi _ hrsi1
  have eRbx1 : reg st1.data .rbx = out := hm1.regs .rbx _ hrbx1
  have eR141 : reg st1.data .r14 = pub := hm1.regs .r14 _ hr141
  have hI1 : ∀ I : Vector UInt64 4, NativeRustcVm.WordsAt m0.dmem iv I.toList →
      NativeRustcVm.WordsAt st1.data.dmem a I.toList := fun I hI ↦
    copied hm1 rfl (by native_decide) hiv1 fun q hq ↦ by
      exact load_ofMachine (r := 1) rfl ((wordsAt_iff.mp hI) q hq)
  have hpre1 : MemsetPre st1.data := by
    unfold MemsetPre
    simp only [eRdi1, eRdx1, show (BitVec.ofNat 64 136).toNat = 136 from rfl]
    refine ⟨stackOk_callee hst hf1.kept hsp1 (by omega), mapped_off (hFm _ hf1.kept)
      (by native_decide), by unfold NativeRustcX64.NoWrap; rw [hoff 72 (by native_decide)]; omega, ?_⟩
    rw [hsp1]
    unfold NativeRustcX64.Apart
    rw [hoff 72 (by native_decide), hBn]
    omega
  refine call_then hpc1 hmemset hpre1 fun st2 hpc2 hrsp2 hpost2 ↦ ?_
  obtain ⟨-, hz2, hs2, hsv2⟩ := hpost2
  simp only [eRdi1, eRdx1, eRsi1] at hz2 hs2
  have hR2 : ∀ q, NativeRustcVm.InRange (off (fb m0) 72) (BitVec.ofNat 64 136).toNat q →
      (fb m0).toNat + 72 ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 208 := by
    intro q h
    rw [show (BitVec.ofNat 64 136).toNat = 136 from rfl,
      inR (by unfold NativeRustcVm.NoWrap; rw [hoff 72 (by native_decide)]; omega),
      hoff 72 (by native_decide)] at h
    omega
  have hf2 : Frame m0 224 slots 8 st2.data :=
    Frame.call_low hf1 hsv2 hrsp2 hs2 (fun q h ↦ Or.inl (hR2 q h).2) slots_ge (by native_decide) hfnw
      slots_le
  -- `b1`: the public input to the state, `call keccak_f`.
  have hwf2 := frame_wf (m0 := m0) (d := st2.data) (F := 224) (rest := [(pub, 32)])
    (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.Seed.b1Offset + b1.length)).toBitVec)
    ⟨hFm _ hf2.kept, hfnw⟩
    (fun x hx ↦ by
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨Mapped.keeps hpubM hf2.kept, hpubN⟩)
    (List.pairwise_pair.mpr (by unfold NativeRustcVm.Apart; dsimp only; rw [hBn]; omega))
  refine exec_at (b1_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b1 hwf2 (fun _ _ ↦ rfl)
    (hpc2.trans rfl)
    (match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hf2.rsp_eval, known_ptr (i := 1) rfl ((hsv2.1 .r14 rfl).trans eR141), trivial⟩ trivial
      trivial trivial) fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hmid3, hw3, hwr3, hrdi3, hrbx3, hr143⟩ := ok_b1
  have hf3 : Frame m0 224 slots 0 st3.data := Frame.of_block hf2 hwf2 hm3 hmid3 slots_le
  have hsp3 : rspOf st3.data = fb m0 := by rw [hf3.sp, off_zero]
  have hs3 : NativeRustcVm.SameOutside st2.data.dmem st3.data.dmem
      (fun q ↦ Touch (fb m0) 232 (fun j ↦ j < 8 ∨ 40 ≤ j ∧ j < 72) q) :=
    sameOutside_W hwf2 hm3 (r := 0) rfl fun w hw ↦ by
      obtain ⟨hr, hb⟩ := hw3 w hw
      exact ⟨hr, by omega, fun j h1 h2 ↦ by omega⟩
  have hs3' : ∀ q, Touch (fb m0) 232 (fun j ↦ j < 8 ∨ 40 ≤ j ∧ j < 72) q →
      (fb m0).toNat ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 72 := by
    rintro q ⟨j, hj, hW, rfl⟩
    rw [hoff j hj]
    omega
  have eRdi3 : reg st3.data .rdi = a := (hm3.regs .rdi _ hrdi3).trans (eval_ptr0 8)
  have eRbx3 : reg st3.data .rbx = out :=
    (hm3.regs .rbx _ hrbx3).trans ((hsv2.1 .rbx rfl).trans eRbx1)
  have eR143 : reg st3.data .r14 = a := (hm3.regs .r14 _ hr143).trans (eval_ptr0 8)
  -- The state in the frame.
  have hst3 : ∀ I P : Vector UInt64 4, NativeRustcVm.WordsAt m0.dmem iv I.toList →
      NativeRustcVm.WordsAt m0.dmem pub P.toList →
      NativeRustcVm.WordsAt st3.data.dmem a
        (Vector.ofFn (n := 25) fun i ↦ if h : i.val < 4 then I[i.val]
          else if h' : i.val < 8 then P[i.val - 4] else 0).toList := by
    intro I P hI hP
    rw [seed_state, NativeRustcVm.wordsAt_append_iff, NativeRustcVm.wordsAt_append_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h2 : NativeRustcVm.WordsAt st2.data.dmem a I.toList :=
        (hI1 I hI).of_sameOutside hs2 fun i hi h ↦ by
          rw [NativeRustcVm.length_wordsBytes, Vector.length_toList] at hi
          have := hR2 _ h
          rw [NativeRustcVm.toNat_add_ofNat (by omega)] at this
          omega
      have h2' : NativeRustcVm.BytesAt st2.data.dmem (off (fb m0) 8)
          (I.toList.flatMap NativeRustcVm.wordBytes) := h2
      exact keep_off h2' hs3 fun j h1 h2 ↦ by
        rw [NativeRustcVm.length_wordsBytes, Vector.length_toList] at h2
        exact not_touch (by unfold NativeRustcVm.NoWrap; omega) (by omega) (by omega)
    · have hP2 : NativeRustcVm.WordsAt st2.data.dmem pub P.toList := by
        have hnp : ∀ i, i < 32 → ∀ q, q = pub + BitVec.ofNat 64 i →
            ¬ ((fb m0).toNat ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 224) := by
          intro i hi q hq h
          rw [hq, NativeRustcVm.toNat_add_ofNat (by omega)] at h
          omega
        have h1 := hP.of_sameOutside hs1 fun i hi h ↦ by
          rw [NativeRustcVm.length_wordsBytes, Vector.length_toList] at hi
          exact hnp i (by omega) _ rfl (hR1 _ h)
        exact h1.of_sameOutside hs2 fun i hi h ↦ by
          rw [NativeRustcVm.length_wordsBytes, Vector.length_toList] at hi
          have := hR2 _ h
          exact hnp i (by omega) _ rfl ⟨by omega, by omega⟩
      have hw := copied hm3 rfl (by native_decide) hwr3 (P := P) fun q hq ↦ by
        exact load_ofMachine (r := 1) rfl ((wordsAt_iff.mp hP2) q hq)
      simp only [Vector.length_toList, ha, off_add]
      exact hw
    · simp only [List.length_append, Vector.length_toList, ha, off_add]
      have hz : List.replicate (BitVec.ofNat 64 136).toNat (UInt8.ofNat (BitVec.ofNat 64 0).toNat) =
          List.replicate (8 * 17) (0 : UInt8) := rfl
      rw [hz] at hz2
      refine wordsAt_zeros 17 (keep_off (o := 72) hz2 hs3
        fun j h1 h2 ↦ ?_)
      simp only [List.length_replicate] at h2
      exact not_touch (by unfold NativeRustcVm.NoWrap; omega) (by omega) (by omega)
  -- `keccak_f`, in place.
  have hR3 : ∀ q, (NativeRustcVm.InRange (fb m0) 224 q ∨
      NativeRustcVm.InRange (off (fb m0) 72) (BitVec.ofNat 64 136).toNat q ∨
      Touch (fb m0) 232 (fun j ↦ j < 8 ∨ 40 ≤ j ∧ j < 72) q) →
      (fb m0).toNat ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 224 := by
    rintro q (h | h | h)
    · exact hR1 q h
    · have := hR2 q h; omega
    · have := hs3' q h; omega
  have hrc3 : ∀ i < 192, st3.data.dmem.get? (rcAddr + BitVec.ofNat 64 i) =
      m0.dmem.get? (rcAddr + BitVec.ofNat 64 i) := by
    intro i hi
    have hq : (rcAddr + BitVec.ofNat 64 i).toNat = rcAddr.toNat + i :=
      NativeRustcVm.toNat_add_ofNat (by omega)
    refine (hs3 _ fun h ↦ ?_).trans ((hs2 _ fun h ↦ ?_).trans (hs1 _ fun h ↦ ?_))
    · have := hR3 _ (Or.inr (Or.inr h)); omega
    · have := hR3 _ (Or.inr (Or.inl h)); omega
    · have := hR3 _ (Or.inl h); omega
  have hgk3 : ∀ l ∈ ["memcpy", "memset"], ∀ i < 8,
      st3.data.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
        m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi ↦
    (hgk hs3 (fun q h ↦ by have := hR3 q (Or.inr (Or.inr h)); omega) l hl i hi).trans
      ((hgk hs2 (fun q h ↦ by have := hR3 q (Or.inr (Or.inl h)); omega) l hl i hi).trans
        (hgk hs1 (fun q h ↦ by have := hR3 q (Or.inl h); omega) l hl i hi))
  have hpre3 : KeccakFPre st3.data := by
    unfold KeccakFPre
    simp only [eRdi3]
    refine ⟨stackOk_callee hst hf3.kept hsp3 (by omega),
      RcAt.callee hrc hrc3 hsp3 hn (by omega),
      mapped_off (hFm _ hf3.kept) (by native_decide), by unfold NativeRustcX64.NoWrap; omega, ?_, ?_, ?_⟩
    · rw [stackBelow_callee hsp3 (by omega)]
      unfold NativeRustcX64.Apart
      rw [stackBelow_toNat (by omega)]
      omega
    · unfold NativeRustcX64.Apart
      omega
    · have hdn := stackBelow_callee hsp3 (show 224 + keccakFStack ≤ (rspOf m0).toNat by omega)
      refine (hgot.transport hgk3 (fun l hl ↦ ?_) (fun l hl x hx ↦ ?_)).symbols
        (show ["memcpy"].Sublist ["memcpy", "memset"] by simp)
      · have hs := (hgot.1 l hl).2.2.1
        change NativeRustcVm.Apart (gotAddr l) 8 (stackBelow m0 seedStack) (seedStack + 8) at hs
        change NativeRustcVm.Apart (gotAddr l) 8 (stackBelow st3.data keccakFStack)
          (keccakFStack + 8)
        rw [hdn]
        unfold NativeRustcVm.Apart at hs ⊢
        rw [hsbn, hss] at hs
        rw [stackBelow_toNat (by omega)]
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · have hs := hgf l hl
          unfold NativeRustcVm.Apart at hs
          change (gotAddr l).toNat + 8 ≤ a.toNat ∨ a.toNat + 200 ≤ (gotAddr l).toNat
          omega
        · exact (hgot.1 l hl).2.2.2 _ (by simp)
  refine call_then hpc3 hkf hpre3 fun st4 hpc4 hrsp4 hpost4 ↦ ?_
  obtain ⟨hkf4, hs4, hsv4⟩ := hpost4
  simp only [eRdi3] at hkf4 hs4
  have hR4 : ∀ q, (NativeRustcVm.InRange a 200 q ∨
      NativeRustcVm.InRange (stackBelow st3.data keccakFStack) keccakFStack q) →
      (rspOf m0).toNat - 704 ≤ q.toNat ∧ q.toNat < (fb m0).toNat + 208 := by
    rintro q (h | h)
    · rw [inR (by unfold NativeRustcVm.NoWrap; omega)] at h
      omega
    · have := callee_nat hsp3 (by omega) h
      omega
  have hf4 : Frame m0 224 slots 8 st4.data :=
    Frame.call_low hf3 hsv4 hrsp4 hs4 (fun q h ↦ Or.inl (hR4 q h).2) slots_ge (by native_decide) hfnw
      slots_le
  -- `b2`: `call memcpy`.
  have hgk4 : ∀ l ∈ ["memcpy", "memset"], ∀ i < 8,
      st4.data.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
        m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi ↦
    (hgk hs4 (fun q h ↦ by have := hR4 q h; omega) l hl i hi).trans (hgk3 l hl i hi)
  have hwf4 := frame_wf (m0 := m0) (d := st4.data) (F := 224)
    (rest := [(gotAddr "memcpy", 8)]) (vars := fun _ ↦ 0)
    (ret := (Host.addrOf (k + NativeRustcVmX64.Vm.Seed.b2Offset + b2.length)).toBitVec)
    ⟨hFm _ hf4.kept, hfnw⟩
    (by
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact ⟨Mapped.keeps (hgot.mapped (by simp)) hf4.kept, (hgot.1 "memcpy" (by simp)).2.1⟩)
    (List.pairwise_pair.mpr (hgf "memcpy" (by simp)).symm)
  have hm4 : Match
      (frameEnv m0 st4.data 224 [(gotAddr "memcpy", 8)] (fun _ ↦ 0)
        (Host.addrOf (k + NativeRustcVmX64.Vm.Seed.b2Offset + b2.length)).toBitVec)
      (gotS "memcpy") st4.data := by
    apply Match.withKnownBytes
    · exact match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf4.rsp_eval, trivial⟩ trivial trivial
        ⟨(BitVec.add_zero _).symm, trivial⟩
    · intro i hi
      have hb := (hgk4 "memcpy" (by simp) i hi).trans (hgot.byte (by simp) hi)
      simpa [frameEnv, Env.base, Sym.eval] using hb
  refine exec_at (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b2 hwf4 (fun _ _ ↦ rfl)
    (hpc4.trans rfl) hm4 fun st5 hm5 hpc5 ↦ ?_
  obtain ⟨hmid5, hw5, hrdi5, hrsi5, hrdx5⟩ := ok_b2
  have hf5 : Frame m0 224 slots 0 st5.data := Frame.of_block hf4 hwf4 hm5 hmid5 slots_le
  have hsp5 : rspOf st5.data = fb m0 := by rw [hf5.sp, off_zero]
  have hs5 : NativeRustcVm.SameOutside st4.data.dmem st5.data.dmem
      (NativeRustcVm.InRange (fb m0) 8) :=
    sameOutside_low hwf4 hm5 (r := 0) rfl (by native_decide) hw5
  have eRdi5 : reg st5.data .rdi = out :=
    (hm5.regs .rdi _ hrdi5).trans ((hsv4.1 .rbx rfl).trans eRbx3)
  have eRsi5 : reg st5.data .rsi = a :=
    (hm5.regs .rsi _ hrsi5).trans ((hsv4.1 .r14 rfl).trans eR143)
  have eRdx5 : (reg st5.data .rdx).toNat = 200 := by
    rw [show reg st5.data .rdx = _ from hm5.regs .rdx _ hrdx5]; rfl
  have hpre5 : MemcpyPre st5.data := by
    unfold MemcpyPre
    simp only [eRdi5, eRsi5, eRdx5]
    refine ⟨stackOk_callee hst hf5.kept hsp5 (by omega), Mapped.keeps houtM hf5.kept,
      mapped_off (hFm _ hf5.kept) (by native_decide), houtN, by unfold NativeRustcX64.NoWrap; omega,
      by unfold NativeRustcX64.Apart; omega, ?_⟩
    rw [hsp5]
    unfold NativeRustcX64.Apart
    omega
  refine call_then hpc5 hmemcpy hpre5 fun st6 hpc6 hrsp6 hpost6 ↦ ?_
  obtain ⟨-, hcp6, hs6, hsv6⟩ := hpost6
  simp only [eRdi5, eRsi5, eRdx5] at hcp6 hs6
  have hf6 : Frame m0 224 slots 8 st6.data :=
    Frame.call hf5 hsv6 hrsp6 hs6 (fun q h h' ↦ by
      rw [NativeRustcVmX64.inRange_iff, inR (by unfold NativeRustcVm.NoWrap; omega)] at h
      rw [inR hfnw, hBn] at h'
      omega) hfnw slots_le
  -- `b3`: the epilogue.
  have hwf6 := frame_wf (m0 := m0) (d := st6.data) (F := 224) (rest := []) (vars := fun _ ↦ 0)
    (ret := 0) ⟨hFm _ hf6.kept, hfnw⟩ (by simp) (List.pairwise_singleton _ _)
  refine exec_at (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) exit_b3 hwf6 nofun
    (hpc6.trans rfl)
    (match_ofMachine ⟨rfl, trivial⟩ ⟨hf6.rsp_eval, trivial⟩ trivial trivial trivial)
    fun st7 hm7 hpc7 ↦ ?_
  obtain ⟨hepi, hmem7⟩ := ok_b3
  obtain ⟨hsv7, hrsp7⟩ := Frame.epilogue hf6 hwf6 hm7 hepi
  have hd7 : st7.data.dmem = st6.data.dmem := hm7.dmem_eq hwf6 hmem7
  simp only [PcOk] at hpc7
  refine .done _ ⟨by rw [hpc7]; exact hf6.load_ret hst (by native_decide), hrsp7, ?_, ?_, hsv7⟩
  · intro I P hI hP
    rw [hd7]
    have h4 := hkf4 _ (hst3 I P hI hP)
    have h5 : NativeRustcVm.BytesAt st5.data.dmem a
        ((keccakF1600 (Vector.ofFn (n := 25) fun i ↦ if h : i.val < 4 then
          I[i.val] else if h' : i.val < 8 then P[i.val - 4] else 0)).toList.flatMap
          NativeRustcVm.wordBytes) :=
      h4.of_sameOutside hs5 fun i hi h ↦ by
        rw [NativeRustcVm.length_wordsBytes, Vector.length_toList] at hi
        rw [inR (by unfold NativeRustcVm.NoWrap; omega), hBn,
          NativeRustcVm.toNat_add_ofNat (by omega)] at h
        omega
    have e := NativeRustcX64.Hasher.bytesOf_of_bytesAt h5
    rw [NativeRustcVm.length_wordsBytes, Vector.length_toList] at e
    rw [e] at hcp6
    exact hcp6
  · intro q hq
    simp only [not_or] at hq
    obtain ⟨hqo, hqs⟩ := hq
    have hqs' : ¬ ((rspOf m0).toNat - 704 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat) :=
      fun h ↦ hqs (hstk q h.1 h.2)
    rw [hd7, hs6 q hqo, hs5 q fun h ↦ hqs' (by
        rw [inR (by unfold NativeRustcVm.NoWrap; omega), hBn] at h
        omega),
      hs4 q fun h ↦ hqs' (by have := hR4 q h; omega),
      hs3 q fun h ↦ hqs' (by have := hR3 q (Or.inr (Or.inr h)); omega),
      hs2 q fun h ↦ hqs' (by have := hR3 q (Or.inr (Or.inl h)); omega),
      hs1 q fun h ↦ hqs' (by have := hR3 q (Or.inl h); omega)]

end

end NativeRustcVmX64.Top.Seed
