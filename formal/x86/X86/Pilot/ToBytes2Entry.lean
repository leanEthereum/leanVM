module

public import X86.Pilot.ToBytes2Count

/-!
# `AggregateClaims::to_bytes`: the counts

`entry`: the prologue, the empty vector, leanXMSS's count appended, then its loop's head or the cut 49. `c49`: from the
cut 49, leanSPHINCS's count appended, then its loop's head or the tail's cut 86.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym X86.Code.F.To_bytes_2 X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Cfg X86.Pilot.MallocKit

@[expose] public section

section
variable [AllocModel]

/-- `self`'s bytes miss `Xf`. -/
theorem self_not {m : MachineData} (h : Pre m) : ∀ j < 81, ¬Xf m (selfOf m + BitVec.ofNat 64 j) := by
  intro j hj hx
  have sN := h.sNw
  have sW := h.sW
  have sG := h.sG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at sN b0
  unfold Apart at sW sG
  simp only [Nat.reducePow, ← Nat.add_assoc] at sN sW sG b0
  have hj' : (selfOf m + BitVec.ofNat 64 j).toNat = (selfOf m).toNat + j := toNat_add_ofNat _ _ (by omega)
  rcases hx with hx | hx | hx
  · rw [winR h, hj'] at hx
    omega
  · rw [inRange_iff (by omega), hj'] at hx
    omega
  · have := h.sMap j hj
    rw [hx] at this
    exact absurd this (by decide)

/-- `self`'s words as at the entry. -/
theorem self_word {m : MachineData} (h : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Xf m)) {o : Nat}
    (ho : o + 8 ≤ 81) : word d (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
  hf.word fun j hj => by rw [← add_ofNat_add]; exact self_not h _ (by omega)

/-- The scratch's numbers: part of region 0 apart from the callee's window, the header and the registry. -/
theorem scratch_ok {m : MachineData} (h : Pre m) {o n : Nat} (h1 : 48 ≤ o) (h2 : o + n ≤ 184) (hn : 0 < n) :
    Mapped m.dmem (B m + BitVec.ofNat 64 o) n ∧ NoWrap (B m + BitVec.ofNat 64 o) n ∧
      Apart (B m + BitVec.ofNat 64 o) n (Wc m) (stack + 256) ∧ Apart (B m + BitVec.ofNat 64 o) n (V m) 24 ∧
      Apart (B m + BitVec.ofNat 64 o) n base size := by
  obtain ⟨hW, hB, hE, -⟩ := geo h
  obtain ⟨fM, fN, fG⟩ := frame_ok h (Kept.refl m.dmem)
  have h0 := h.sp
  have e := bN h (o := o) (by omega)
  have hV : (V m).toNat = (B m).toNat + 24 := by unfold V; rw [toNat_add_ofNat _ _ (by omega)]
  have fG' := fG
  unfold Apart at fG'
  refine ⟨fM.shift (by omega), fN.shift (by omega) hn, ?_, ?_, ?_⟩ <;> unfold Apart <;> rw [e]
  · omega
  · rw [hV]
    omega
  · omega

end

section
variable [AllocModel] [Host]

/-- **The entry**: the prologue, `Vec::new()`, leanXMSS's count appended, then its loop's head or the cut 49. -/
theorem entry {k : Nat} (hp : Placed code k) (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.Post)
    {m : MachineData} (hpre : Pre m) :
    Eventually (step1 Host.exe) (fun st => ((cnt1 m).toNat = 0 ∧ AtC k m (le8 (cnt1 m)) 49 st) ∨
      Head k m (le8 (cnt1 m)) (ptr1 m) (cnt1 m).toNat 29 0 st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  have h0 := hpre.sp
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre (Kept.refl m.dmem)
  have sM : Mapped m.dmem (selfOf m) 24 := hpre.sMap.mono (by decide)
  have sN : NoWrap (selfOf m) 24 := hpre.sNw.mono (by decide)
  have sW := hpre.sW
  unfold Apart at sW
  simp only [← Nat.add_assoc] at sW
  have hrsp : rspOf m = B m + BitVec.ofNat 64 184 := (below_add _ _).symm
  let E := Env.ofMachine m [(B m, 192), (selfOf m, 24)] (fun _ => 0) (Host.addrOf (k + 21)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨sM, sN⟩] [hB, hW, sW, h0]
  have hm : Match E S0 m := by
    match_with using [S0] [hrsp] [hal]
    show reg m .rsi = _
    rw [Env.base_eq (b := selfOf m) (n := 24) rfl, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  refine walk_then hp w0 hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  ok_split w0_ok with bx0 dx0 si0 di0 sp0 r15_0 l48 l24 l32 l40 l80 l88 l136 l144 l152 l160 l168 l176 l184 hww hrg
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hW0 : ∀ o, o + 8 ≤ 192 →
      word st1.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 192) (by rw [hrg]; rfl) rfl ho
  have hL1 : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 1) rfl sM ho
  have hV : (V m).toNat = (B m).toNat + 24 := by unfold V; rw [toNat_add_ofNat _ _ (by omega)]
  have fG' := fG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at fG'
  unfold NoWrap at b0
  have hcap : word st1.data.dmem (V m) = 0 := by rw [V, hW0 24 (by decide), l24]; rfl
  have hlen : word st1.data.dmem (V m + BitVec.ofNat 64 16) = 0 := by
    rw [V, ← add_ofNat_add, hW0 40 (by decide), l40]
    rfl
  have hM1 : Mid m [] st1.data := by
    refine ⟨⟨fun pr hpr => ?_, hm1.df, hk1⟩,
      ⟨⟨(hdr_mapped hpre).of_kept hk1, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_⟩,
      (frR hm1 hwf hww (r := 0) rfl (by decide)).mono fun q ⟨pr, hpr, h1, h2⟩ => ?_⟩
    · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hW0 80 (by decide)).trans (by rw [l80]; rfl)
      · exact (hW0 88 (by decide)).trans (by rw [l88]; rfl)
      · exact (hW0 136 (by decide)).trans (by rw [l136]; rfl)
      · exact (hW0 144 (by decide)).trans (by rw [l144]; rfl)
      · exact (hW0 152 (by decide)).trans (by rw [l152]; rfl)
      · exact (hW0 160 (by decide)).trans (by rw [l160]; rfl)
      · exact (hW0 168 (by decide)).trans (by rw [l168]; rfl)
      · exact (hW0 176 (by decide)).trans (by rw [l176]; rfl)
      · refine (hW0 184 (by decide)).trans ?_
        rw [l184, hrsp]
        exact load_eq (r := 0) rfl fM (by decide)
    · unfold NoWrap
      omega
    · unfold Apart
      omega
    · unfold Apart
      omega
    · unfold lenW capW
      rw [hcap, hlen]
      decide
    · unfold capW
      rw [hcap]
      decide
    · intro hc
      exact absurd (by unfold capW; rw [hcap]; rfl) hc
    · unfold lenW
      rw [hlen]
      rfl
    · intro i hi
      unfold capW at hi
      rw [hcap] at hi
      exact absurd hi (Nat.not_lt_zero _)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      refine .inl ((winR hpre).mpr ?_)
      rcases hpr with rfl | rfl | rfl | rfl <;> simp only at h1 h2 <;> omega
  obtain ⟨cM, cN, cW, cV, cG⟩ := scratch_ok hpre (o := 48) (n := 8) (by decide) (by decide) (by decide)
  refine extCall (src := B m + BitVec.ofNat 64 48) (n := 8) hpre hse hpc1 hM1
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 24))
    ((reg_of hm1 si0).trans (eval_ptr rfl 48))
    ((reg_of hm1 dx0).trans ((eval_ptr rfl 56).trans (add_ofNat_add _ 48 8))) (by decide) cM cN cW cV cG
    (by decide) fun st2 hpc2 hsp2 hM2 hcs2 => ?_
  have hcnt : bytesOf st1.data.dmem (B m + BitVec.ofNat 64 48) 8 = le8 (cnt1 m) := by
    rw [bytes8 (cM.of_kept hk1), hW0 48 (by decide), l48]
    show le8 (E.load 1 16 8) = _
    rw [hL1 16 (by decide)]
    rfl
  rw [hcnt, List.nil_append] at hM2
  refine afterCount hp hpre wC21' st2 hpc2 hsp2 hM2 ?_ ?_
  · refine (hcs2 .rbx rfl).trans ((reg_of hm1 bx0).trans ?_)
    show E.load 1 16 8 = _
    exact hL1 16 (by decide)
  · refine (hcs2 .r15 rfl).trans ((reg_of hm1 r15_0).trans ?_)
    show E.load 1 8 8 = _
    exact hL1 8 (by decide)

/-- **From the cut 49**: leanSPHINCS's count appended, then its loop's head or the tail's cut 86. -/
theorem c49 {k : Nat} (hp : Placed code k) (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.Post)
    {m : MachineData} (hpre : Pre m) {bs : List UInt8} (hlen : bs.length + 8 ≤ 2 ^ 60) (st : MachineState)
    (hA : AtC k m bs 49 st) :
    Eventually (step1 Host.exe) (fun st' => ((cnt2 m).toNat = 0 ∧ AtC k m (bs ++ le8 (cnt2 m)) 86 st') ∨
      Head k m (bs ++ le8 (cnt2 m)) (ptr2 m) (cnt2 m).toNat 66 0 st') st := by
  obtain ⟨hW, hB, hE, hal⟩ := geo hpre
  have h0 := hpre.sp
  have hk := hA.mid.cf.kept
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre hk
  have sM : Mapped st.data.dmem (selfOf m) 48 := (hpre.sMap.mono (by decide)).of_kept hk
  have sN : NoWrap (selfOf m) 48 := hpre.sNw.mono (by decide)
  have sW := hpre.sW
  unfold Apart at sW
  simp only [← Nat.add_assoc] at sW
  have h88 : word st.data.dmem (B m + BitVec.ofNat 64 88) = selfOf m :=
    hA.mid.cf.words (88, selfOf m) (by simp [ws])
  let E := Env.ofMachine st.data [(B m, 192), (selfOf m, 48)] (fun _ => 0) (Host.addrOf (k + 58)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨sM, sN⟩] [hB, hW, sW, h0]
  have hm : Match E S49 st.data := by
    match_with using [S49] [hA.rsp] [hal]
    show E.load 0 88 8 = _
    rw [load_eq (r := 0) rfl fM (by decide), h88, Env.base_eq (b := selfOf m) (n := 48) rfl,
      show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  refine walk_then hp w49 hwf ⟨rfl, trivial⟩ hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  ok_split w49_ok with bx0 dx0 si0 di0 sp0 r15_0 l48 hww hrg
  have hM1 := hA.mid.walk hpre hm1 hwf hww rfl (by decide) (by simp [wordsAvoid, ws, hdrW])
  have hk1 := hM1.cf.kept
  have hL1 : ∀ o, o + 8 ≤ 48 → E.load 1 o 8 = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl sM ho).trans (self_word hpre hA.mid.fr (by omega))
  obtain ⟨cM, cN, cW, cV, cG⟩ := scratch_ok hpre (o := 48) (n := 8) (by decide) (by decide) (by decide)
  refine extCall (src := B m + BitVec.ofNat 64 48) (n := 8) hpre hse hpc1 hM1
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 24))
    ((reg_of hm1 si0).trans (eval_ptr rfl 48))
    ((reg_of hm1 dx0).trans ((eval_ptr rfl 56).trans (add_ofNat_add _ 48 8))) (by decide) cM cN cW cV cG
    hlen fun st2 hpc2 hsp2 hM2 hcs2 => ?_
  have hcnt : bytesOf st1.data.dmem (B m + BitVec.ofNat 64 48) 8 = le8 (cnt2 m) := by
    rw [bytes8 (cM.of_kept hk1), hm1.word hwf (r := 0) (sz := 192) (by rw [hrg]; rfl) rfl (by decide), l48]
    show le8 (E.load 1 40 8) = _
    rw [hL1 40 (by decide)]
    rfl
  rw [hcnt] at hM2
  refine afterCount hp hpre wC58 st2 hpc2 hsp2 hM2 ?_ ?_
  · refine (hcs2 .rbx rfl).trans ((reg_of hm1 bx0).trans ?_)
    show E.load 1 40 8 = _
    exact hL1 40 (by decide)
  · refine (hcs2 .r15 rfl).trans ((reg_of hm1 r15_0).trans ?_)
    show E.load 1 32 8 = _
    exact hL1 32 (by decide)

end

end

end X86.Pilot.ToBytes2
