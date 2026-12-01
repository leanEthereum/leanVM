module

public import X86.Pilot.FromElemF128Defs
public meta import X86.Sym

/-!
# `<F128 as SpecFromElem>::from_elem`: `spec_extend_with` and the return

`AtS`: the machine at `spec_extend_with(&v, n, 0)`, `v = Vec { cap: n, ptr: p, len: 0 }` on the stack. `sewPre`: its
precondition. `afterS`: its contract over the entry's names (`AfS`). `fromS`: the return walk and the contract.
-/

namespace X86.Pilot.FromElemF128

open X86.Sym X86.Code.F.From_elem_7ea7f35c X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit
  X86.Pilot.RustAllocKit

@[expose] public section

section
variable [AllocModel]

/-- At `spec_extend_with(&v, n, 0)`: `v = Vec { cap: n, ptr: p, len: 0 }` in the frame, `p` dangling for `n = 0`,
else a fresh live block of `16 n` bytes. -/
structure AtS [XHostV] (k : Nat) (m : MachineData) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Labels.label sewL
  ret : retOf st.data = Host.addrOf (k + 40)
  rsp : rspOf st.data = R 64 m
  rdi : reg st.data .rdi = slot m
  rsi : reg st.data .rsi = reg m .rsi
  rdx : reg st.data .rdx = 0
  rbx : reg st.data .rbx = outOf m
  r15 : reg st.data .r15 = slot m
  ks : ∀ q ∈ kept3, reg st.data q = reg m q
  cap : word st.data.dmem (slot m) = reg m .rsi
  ptr : word st.data.dmem (slot m + BitVec.ofNat 64 8) = p
  len : word st.data.dmem (slot m + BitVec.ofNat 64 16) = 0
  own : nOf m ≠ 0 → p ≠ 0 ∧ Fresh m.dmem st.data.dmem p (16 * nOf m) ∧ live st.data.dmem p = some (16 * nOf m)
  p8 : nOf m = 0 → p = 8#64
  lv : ∀ q, q ≠ p → live st.data.dmem q = live m.dmem q
  f : SameOutside m.dmem st.data.dmem (fun q => InRange (R 64 m) 64 q ∨ InRange base size q ∨
    InRange (W m) (stack + 232) q ∨ m.dmem.get? q = none)
  cf : CallFrame m (R 64 m) (ws m) st.data

theorem ws_eq {m : MachineData} (h : Pre m) {d : MachineData} (hsp : rspOf d = R 64 m) :
    SpecExtendWith.WS d = W m := by
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  have := h.sp
  apply BitVec.eq_of_toNat_eq
  unfold SpecExtendWith.WS
  rw [hsp, toNat_below (by omega), hR, hW]
  omega

omit [AllocModel] in
theorem r72 (m : MachineData) : R 64 m + BitVec.ofNat 64 72 = rspOf m + 8#64 := by
  unfold R
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

variable [XHostV]

theorem sewPre {k : Nat} {m : MachineData} (h : Pre m) {p : BitVec 64} {st : MachineState} (hA : AtS k m p st) :
    SpecExtendWith.Pre st.data := by
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  have h0 := h.sp
  have hal := h.al
  have hn16 := h.n16
  have hk := hA.cf.kept
  have eW := ws_eq h hA.rsp
  have hsl : SpecExtendWith.selfOf st.data = slot m := hA.rdi
  have hcap : capW st.data.dmem (slot m) = nOf m := by unfold capW; rw [hA.cap]; rfl
  have hlen : lenW st.data.dmem (slot m) = 0 := by unfold lenW; rw [hA.len]; rfl
  have hptr : ptrW st.data.dmem (slot m) = p := hA.ptr
  obtain ⟨sM, sN, sG, -⟩ := sub h (b := slot m) (k := 24) (by omega) (by omega)
  have hle : stack + 240 ≤ stack + 304 := by omega
  refine ⟨by rw [hA.rsp]; omega, by rw [hA.rsp]; omega, by rw [eW]; exact (h.wMap.mono hle).of_kept hk,
    by rw [eW]; exact h.wNw.mono hle, by rw [eW]; exact h.wG.mono hle (Nat.le_refl _), ?_, ?_, hA.cf.df.trans h.df⟩
  · rw [hsl, eW]
    refine ⟨sM.of_kept hk, sN, sG, by unfold Apart; omega, by rw [hlen]; exact Nat.zero_le _,
      by rw [hcap]; omega, fun hc => ?_⟩
    rw [hcap] at hc
    rw [hcap, hptr, Nat.mul_comm (nOf m) 16]
    obtain ⟨hp0, hF, hlv⟩ := hA.own hc
    exact ⟨hp0, hlv, hF.2.2.1, hF.1, hF.2.2.2,
      (AllocZeroed.fresh_apart hF (by omega) h.wMap (by omega) h.wNw).mono (Nat.le_refl _) hle,
      AllocZeroed.fresh_apart hF (by omega) sM (by decide) sN⟩
  · intro hg
    exfalso
    unfold SpecExtendWith.capOf SpecExtendWith.lenOf SpecExtendWith.nOf SpecExtendWith.nB at hg
    rw [hsl, hcap, hlen, hA.rsi] at hg
    unfold nOf at hg
    omega

/-- What `spec_extend_with` leaves, over the entry's names. -/
structure AfS (m : MachineData) (d : DataMem) : Prop where
  room : nOf m ≤ capW d (slot m)
  capOk : capW d (slot m) * 16 < 2 ^ 63
  fresh : capW d (slot m) ≠ 0 → ptrW d (slot m) ≠ 0 ∧
    Fresh m.dmem d (ptrW d (slot m)) (capW d (slot m) * 16) ∧ live d (ptrW d (slot m)) = some (capW d (slot m) * 16)
  len : word d (slot m + BitVec.ofNat 64 16) = reg m .rsi
  el : ∀ t < nOf m, word d (ptrW d (slot m) + BitVec.ofNat 64 (16 * t)) = 0 ∧
    word d (ptrW d (slot m) + BitVec.ofNat 64 (16 * t + 8)) = 0
  lv : ∀ q, q ≠ ptrW d (slot m) → q ≠ 8#64 → (m.dmem.get? q).isSome → live d q = live m.dmem q
  f : SameOutside m.dmem d (fun q => InRange base size q ∨ InRange (W m) (stack + 296) q ∨ m.dmem.get? q = none)
  k : Kept m.dmem d
  words : WordsAt d (R 64 m) (ws m)

theorem afterS {k : Nat} {m : MachineData} (h : Pre m) {p : BitVec 64} {st : MachineState} (hA : AtS k m p st)
    {d2 : MachineData} (hq : SpecExtendWith.Post st.data d2) : AfS m d2.dmem := by
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  obtain ⟨fM, fN, fG, -⟩ := h.frame
  have h0 := h.sp
  have hk := hA.cf.kept
  have eW := ws_eq h hA.rsp
  have hsl : SpecExtendWith.selfOf st.data = slot m := hA.rdi
  have hcap : capW st.data.dmem (slot m) = nOf m := by unfold capW; rw [hA.cap]; rfl
  have hlen : lenW st.data.dmem (slot m) = 0 := by unfold lenW; rw [hA.len]; rfl
  have hptr : ptrW st.data.dmem (slot m) = p := hA.ptr
  have hnn : SpecExtendWith.nOf st.data = nOf m := by
    unfold SpecExtendWith.nOf SpecExtendWith.nB; rw [hA.rsi]; rfl
  have hlo : SpecExtendWith.lenOf st.data = 0 := by unfold SpecExtendWith.lenOf; rw [hsl, hlen]
  have hval : SpecExtendWith.valOf st.data = 0 := hA.rdx
  obtain ⟨hroom, hl2, hel, hf2, hsv⟩ := hq
  unfold SpecExtendWith.Chg SpecExtendWith.Old SpecExtendWith.ptrOf at hf2
  unfold SpecExtendWith.Old SpecExtendWith.ptrOf at hsv
  rw [hsl, hnn] at hroom
  rw [hsl, hlo, hnn, Nat.zero_add] at hl2
  rw [hsl, hlo, hnn] at hel
  simp only [Nat.zero_add, hval] at hel
  rw [hsl, eW, hptr] at hf2
  rw [hsl, hptr] at hsv
  have notOld : ∀ q, (m.dmem.get? q).isSome → ¬InRange p (oszW 16 st.data.dmem (slot m)) q := by
    intro q hq hx
    unfold oszW at hx
    rw [hcap] at hx
    by_cases hn : nOf m = 0
    · simp only [hn, ↓reduceIte] at hx
      exact absurd hx (Nat.not_lt_zero _)
    · simp only [hn, ↓reduceIte] at hx
      obtain ⟨-, hF, -⟩ := hA.own hn
      exact RustAlloc.not_fresh hF hq (by rw [Nat.mul_comm]; exact hx)
  have hF2 : capW d2.dmem (slot m) ≠ 0 → ptrW d2.dmem (slot m) ≠ 0 ∧
      Fresh m.dmem d2.dmem (ptrW d2.dmem (slot m)) (capW d2.dmem (slot m) * 16) ∧
      live d2.dmem (ptrW d2.dmem (slot m)) = some (capW d2.dmem (slot m) * 16) := by
    intro hc
    obtain ⟨h0', hnw, hmp, hg, hlv⟩ := hroom.buf hc
    refine ⟨h0', ⟨hnw, fun i hi => ?_, hmp, hg⟩, hlv⟩
    rcases hm : m.dmem.get? (ptrW d2.dmem (slot m) + BitVec.ofNat 64 i) with _ | x
    · rfl
    · exfalso
      have hq : (m.dmem.get? (ptrW d2.dmem (slot m) + BitVec.ofNat 64 i)).isSome := by rw [hm]; rfl
      have h1 := hroom.fresh i hi (by rw [hptr]; exact notOld _ hq)
      have h2 := hk _ hq
      rw [h1] at h2
      exact absurd h2 (by decide)
  have notNew : ∀ q, (m.dmem.get? q).isSome →
      ¬InRange (ptrW d2.dmem (slot m)) (capW d2.dmem (slot m) * 16) q := by
    intro q hq hx
    have hc : capW d2.dmem (slot m) ≠ 0 := by
      intro h0; rw [h0, Nat.zero_mul] at hx; exact absurd hx (Nat.not_lt_zero _)
    exact RustAlloc.not_fresh (hF2 hc).2.1 hq hx
  have hqp : ∀ q, q ≠ 8#64 → (m.dmem.get? q).isSome → q ≠ p := by
    intro q h2 hq e
    by_cases hn : nOf m = 0
    · exact h2 (e.trans (hA.p8 hn))
    · obtain ⟨-, hF, -⟩ := hA.own hn
      have h1 := hF.2.1 0 (by omega)
      rw [BitVec.add_zero, ← e] at h1
      rw [h1] at hq
      exact absurd hq (by decide)
  have wN := h.wNw
  have sN : NoWrap (slot m) 24 := (sub h (b := slot m) (k := 24) (by omega) (by omega)).2.1
  have hn64 : BitVec.ofNat 64 (nOf m) = reg m .rsi := BitVec.eq_of_toNat_eq (by unfold nOf; simp)
  refine ⟨by have := hroom.room; rw [hlen] at this; omega, hroom.capOk, hF2, hl2.trans hn64, hel,
    fun q h1 h2 hq => (hroom.liveK q (by rw [hptr]; exact hqp q h2 hq) h1).trans (hA.lv q (hqp q h2 hq)),
    (hA.f.trans hf2).mono fun q hq => ?_, fun q hq => hsv.2.1 q (notOld q hq) (hk q hq),
    hA.cf.words.keep hf2 fun pr hpr i hi hx => ?_⟩
  · have none_of : ¬(m.dmem.get? q).isSome → m.dmem.get? q = none := fun hn => by
      cases hm : m.dmem.get? q
      · rfl
      · rw [hm] at hn; exact absurd rfl hn
    rcases hq with (hq | hq | hq | hq) | (hq | hq | hq | hq | hq)
    · rw [inRange_iff (fN.mono (by omega)), hR] at hq
      exact .inr (.inl ((inRange_iff (wN.mono (by omega))).mpr (by rw [hW]; omega)))
    · exact .inl hq
    · exact .inr (.inl (hq.mono (by omega)))
    · exact .inr (.inr hq)
    · rw [inRange_iff sN, hs] at hq
      exact .inr (.inl ((inRange_iff (wN.mono (by omega))).mpr (by rw [hW]; omega)))
    · exact .inr (.inr (none_of fun hs' => notOld q hs' hq))
    · exact .inr (.inr (none_of fun hs' => notNew q hs' hq))
    · exact .inl hq
    · exact .inr (.inl (hq.mono (by omega)))
  · have ho : 40 ≤ pr.1 ∧ pr.1 ≤ 64 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have ha : (R 64 m + BitVec.ofNat 64 (pr.1 + i)).toNat = (R 64 m).toNat + (pr.1 + i) :=
      toNat_add_ofNat _ _ (by omega)
    have hq : (m.dmem.get? (R 64 m + BitVec.ofNat 64 (pr.1 + i))).isSome := fM _ (by omega)
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff sN, ha, hs, hR] at hx; omega
    · exact notOld _ hq hx
    · exact notNew _ hq hx
    · exact not_inRange_of_apart fG fN base_nw (by omega) hx
    · rw [inRange_iff (wN.mono (by omega)), ha, hW, hR] at hx; omega

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- **From `spec_extend_with`'s call**: its contract, then `v` moved to `out` and the return. -/
theorem fromS {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label sewL) SpecExtendWith.Pre SpecExtendWith.Post) {m : MachineData} (h : Pre m)
    {p : BitVec 64} {st : MachineState} (hA : AtS k m p st) : Eventually (stepX) (Ret m) st := by
  refine call_leaf (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) (i := 40) ⟨hA.pc, hA.ret⟩ hse
    (sewPre h hA) fun st2 hpc2 hsp2 hq => ?_
  have hAf := afterS h hA hq
  have hsv := hq.2.2.2.2
  have hreg : ∀ q, calleeSaved q = true → reg st2.data q = reg st.data q := hsv.1
  obtain ⟨hW, hR, hs, hE⟩ := fz h
  obtain ⟨fM, fN, fG, fO⟩ := h.frame
  have hk2 := hAf.k
  have fM2 : Mapped st2.data.dmem (R 64 m) 72 := fM.of_kept hk2
  have oM2 : Mapped st2.data.dmem (outOf m) 24 := h.oMap.of_kept hk2
  let EC := Env.ofMachine st2.data [(R 64 m, 72), (outOf m, 24)] (fun _ => 0) 0
  have hwf : EC.WF := Env.wf_of ⟨⟨fM2, fN⟩, ⟨oM2, h.oNw⟩, trivial⟩ (List.pairwise_pair.mpr fO)
  have hsp2' : rspOf st2.data = R 64 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hA.rsp])
  have h15 : reg st2.data .r15 = slot m := (hreg .r15 rfl).trans hA.r15
  have hbx : reg st2.data .rbx = outOf m := (hreg .rbx rfl).trans hA.rbx
  have hm : Match EC SC st2.data := by
    have h0 : Match EC (init [72, 24] [(.r15, .ptr 0 16), (.rsp, .ptr 0 8)]) st2.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h15.trans (eval_ptr rfl 16).symm, hsp2'.trans (eval_ptr rfl 8).symm,
        trivial⟩ trivial trivial trivial
    refine h0.withAlias ?_
    show reg st2.data .rbx = EC.base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, hbx, show (BitVec.ofInt 64 0 : BitVec 64) = 0 by decide]
    exact (BitVec.add_zero _).symm
  ok_split wC_ok with hspC hpopC hc0 hc8 hc16 hwwC hrC
  refine walk_then hp wC hwf (by walk_ret) hpc2 hm ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (outOf m) 24) := by
    have h' := hm3.sameOutside_range hwf hwwC (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl h.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf
  have hWo : ∀ o, o + 8 ≤ 24 → word st3.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wC.S0.mem 1 o 8).eval EC := fun o ho => hm3.word hwf (r := 1) (sz := 24) (by rw [hrC]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 72 → (Sym.load 0 o 8).eval EC = word st2.data.dmem (R 64 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM2 ho
  have hsl : ∀ o, R 64 m + BitVec.ofNat 64 (16 + o) = slot m + BitVec.ofNat 64 o := fun o => by
    unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hcapO : capO m st3.data = capW st2.data.dmem (slot m) := by
    unfold capO capW
    have e := hWo 0 (by decide)
    rw [BitVec.add_zero] at e
    rw [e, hc0, hL 16 (by decide)]
    rfl
  have hptrO : ptrO m st3.data = ptrW st2.data.dmem (slot m) := by
    unfold ptrO ptrW
    rw [hWo 8 (by decide), hc8, hL 24 (by decide), ← hsl 8]
  have hlenO : word st3.data.dmem (outOf m + BitVec.ofNat 64 16) = reg m .rsi := by
    rw [hWo 16 (by decide), hc16, hL 32 (by decide),
      show R 64 m + BitVec.ofNat 64 32 = slot m + BitVec.ofNat 64 16 from hsl 16]
    exact hAf.len
  have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun i hi hx =>
    not_inRange_of_apart h.oG.symm base_nw h.oNw hi hx
  refine ⟨exit_ret (r := 0) rfl fM2 (o := 64) (by decide) (hAf.words (64, word m.dmem (rspOf m)) (by simp [ws]))
    hpc3, exit_rsp hm3 rfl hspC (k := 72) (r72 m), ?_⟩
  unfold Post
  rw [hcapO, hptrO]
  refine ⟨hlenO, hAf.room, hAf.capOk, fun hc => ?_, fun t ht => ?_,
    fun q h1 h2 hq => (hlv3 q).trans (hAf.lv q h1 h2 hq), (hAf.f.trans hf3).mono fun q hq => ?_,
    ⟨exit_saved hm3 rfl fM2 hpopC (fun pr hpr => ?_) (fun q hq hq' => ?_), hk2.trans hk3,
      hm3.df.trans (hsv.2.2.trans hA.cf.df)⟩⟩
  · obtain ⟨a, hF, hl⟩ := hAf.fresh hc
    exact ⟨a, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk3, hF.2.2.2⟩, (hlv3 _).trans hl⟩
  · have hroom := hAf.room
    have hc : capW st2.data.dmem (slot m) ≠ 0 := by omega
    obtain ⟨-, hF, -⟩ := hAf.fresh hc
    have hA' := AllocZeroed.fresh_apart hF (by omega) h.oMap (by decide) h.oNw
    have kw : ∀ o, o + 8 ≤ capW st2.data.dmem (slot m) * 16 →
        word st3.data.dmem (ptrW st2.data.dmem (slot m) + BitVec.ofNat 64 o) =
          word st2.data.dmem (ptrW st2.data.dmem (slot m) + BitVec.ofNat 64 o) := fun o ho =>
      hf3.word fun j hj hx => not_inRange_of_apart hA' hF.1 h.oNw (i := o + j) (by omega)
        (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hx)
    rw [kw _ (by omega), kw _ (by omega)]
    exact hAf.el t ht
  · rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr hq))
    · exact .inl hq
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl | rfl
    · exact ⟨by decide, hAf.words (40, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hAf.words (48, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hAf.words (56, reg m .r15) (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp) hq'
    · exact (hreg _ rfl).trans (hA.ks _ (by simp [kept3]))
    · exact (hreg _ rfl).trans (hA.ks _ (by simp [kept3]))
    · exact (hreg _ rfl).trans (hA.ks _ (by simp [kept3]))
    · exact absurd (by simp) hq'
    · exact absurd (by simp) hq'

end

end

end X86.Pilot.FromElemF128
