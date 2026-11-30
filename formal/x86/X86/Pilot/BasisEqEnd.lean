module

public import X86.Pilot.BasisEqMc

/-!
# `eq_part`: the result, `free(eq)`, the contract

`w59` stores the result's `Vec` through RBX, pops the frame and, `eq`'s capacity being `2^(mid - start)` (so the
zero-capacity return is excluded), jumps to `free(eq.ptr)` with the caller's return address on the stack: `free`'s
contract returns to the caller (`Eventually.bind`), the table's bytes no longer data memory.
-/

namespace X86.Pilot.BasisEq

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Basis_eq_part_396ddf76
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)
open X86.Pilot.FromSums (eqL inR_ex none_of_kept)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The result and the tail jump to `free`**. -/
theorem toEnd {k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre m) {q p : BitVec 64} {c : Nat} (st : MachineState) (hA : A59 k m q p c st) :
    Eventually (stepX) (Ret m) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hA.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have hF := hA.fresh
  have hpF := hA.pfresh
  have aO := apartR hpre hpre.oW
  have hOm := hpre.oMap.of_kept hk
  have hk1p := Nat.one_le_two_pow (n := kOf m)
  have hKt : 2 ^ kOf m < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := k58 hpre; omega)
  let E := Env.ofMachine st.data [(R 112 m, 120), (outOf m, 24)] (fun _ => 0) (Host.addrOf (k + 59)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hOm, hpre.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aO.symm)
  have h0 : Match E (init [120, 24] [(.r12, .ptr 0 40), (.rsp, .ptr 0 8)]) st.data := match_ofMachine
    ⟨rfl, rfl, trivial⟩ ⟨hA.r12.trans (eval_ptr rfl 40).symm, hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩
    trivial trivial trivial
  have hm : Match E S59 st.data := h0.withAlias (by
    show st.data.regs.get64 .rbx = _
    rw [Env.base_eq (b := outOf m) (n := 24) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact hA.rbx)
  have hl16 : E.load 0 16 8 = BitVec.ofNat 64 (2 ^ kOf m) := (load_eq (r := 0) rfl hFm (by decide)).trans hA.w16
  refine walk_then hp w59 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  refine ⟨fun st1 hl => ?_, fun ⟨d1, pc1⟩ hl => ?_⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (E.load 0 16 8) (BitVec.ofNat 64 0) = true := hl.2.1.1
    rw [hl16, eqNat hKt (by decide), decide_eq_true_eq] at h
    omega_only [h, hk1p]
  have hm1 : Match E w59.S1 d1 := hl.1
  have hpc1 : pc1 = Labels.label "free" := hl.2.2
  subst hpc1
  ok_split w59_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25
    o26 o27 o28 o29
  have hf1 : SameOutside st.data.dmem d1.dmem (InRange (outOf m) 24) := by
    have h := hm1.sameOutside_range hwf o28 (r := 1) (sz := 24) (lo := 0) (hi := 24) rfl hpre.oNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hk1 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  have hkm : Kept m.dmem d1.dmem := hk.trans hk1
  have hsp1 : rspOf d1 = rspOf m := (hm1.regs .rsp _ o20).trans ((eval_ptr rfl 112).trans (r_add 112 m))
  have hdi : reg d1 .rdi = q := (hm1.regs .rdi _ o18).trans hA.r14
  have hRw : ∀ o, o + 8 ≤ 120 → word d1.dmem (R 112 m + BitVec.ofNat 64 o) =
      word st.data.dmem (R 112 m + BitVec.ofNat 64 o) := fun o ho => hf1.word fun j hj h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact not_inRange_of_apart aO.symm hFn hpre.oNw (by omega) h
  have hld : ∀ o, o + 8 ≤ 120 → (Sym.load 0 o 8).eval E = word st.data.dmem (R 112 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hFm ho
  have hsv1 : ∀ r, calleeSaved r = true → d1.regs.get64 r = m.regs.get64 r := by
    intro r hr
    have := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hm1.regs .rbx _ o17).trans ((hld 64 (by decide)).trans (hA.cf.word_at (by simp [ws])))
    · exact (hm1.regs .rbp _ o19).trans ((hld 104 (by decide)).trans (hA.cf.word_at (by simp [ws])))
    · exact (hm1.regs .r12 _ o21).trans ((hld 72 (by decide)).trans (hA.cf.word_at (by simp [ws])))
    · exact (hm1.regs .r13 _ o22).trans ((hld 80 (by decide)).trans (hA.cf.word_at (by simp [ws])))
    · exact (hm1.regs .r14 _ o23).trans ((hld 88 (by decide)).trans (hA.cf.word_at (by simp [ws])))
    · exact (hm1.regs .r15 _ o24).trans ((hld 96 (by decide)).trans (hA.cf.word_at (by simp [ws])))
  have hW : ∀ o, o + 8 ≤ 24 → word d1.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym w59.S1.mem 1 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 1) (sz := 24) (by rw [o29]; rfl) rfl ho
  have hlv1 : ∀ a, live d1.dmem a = live st.data.dmem a :=
    MallocKit.live_eq hf1 fun i hi h => not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi h
  have eWin : (win d1).toNat = (rspOf m).toNat - stack := by
    unfold win
    rw [hsp1, toNat_below (by omega_only [g0])]
  obtain ⟨wM0, wN⟩ := win_part hpre (d := m.dmem) (fun _ h => h) (b := win d1) (n := stack + 8)
    (by omega_only [eWin, g0]) (by omega_only [eWin, g0])
  have wG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at wG
  unfold NoWrap at b0
  rw [g1] at wG
  have hlvq : live d1.dmem q = some (16 * 2 ^ kOf m) := by rw [hlv1]; exact hA.lq
  have hP : FreePre d1 := by
    refine ⟨⟨by rw [hsp1]; omega_only [g0], wM0.of_kept hkm, wN,
      by unfold Apart; rw [eWin]; omega_only [wG, g0, b0], hm1.df.trans (hA.cf.df.trans hpre.stk.df)⟩,
      .inr ⟨16 * 2 ^ kOf m, ?_⟩⟩
    rw [hdi]
    exact ⟨hlvq, hF.2.2.1.of_kept hk1, hF.1, hF.2.2.2,
      AllocZeroed.fresh_apart hF (by omega_only [hk1p]) wM0 (by omega_only []) wN⟩
  refine Eventually.bind (hfree d1 hP) fun st2 ⟨hpc2, hsp2, hq⟩ => .done _ ?_
  have hnz : reg d1 .rdi ≠ 0 := by rw [hdi]; exact hA.q0
  obtain ⟨-, -, hlvo, hfr2, hso⟩ := hq.2 (16 * 2 ^ kOf m) (by rw [hdi]; exact hlvq) hnz
  rw [hdi] at hlvo hfr2 hso
  have winW : ∀ x, InRange (win d1) stack x → InRange (W 408 m) (stack + 408) x := fun x h =>
    inW_sub hpre (by omega_only []) (by omega_only [eWin, g0]) (by omega_only [eWin, g0]) h
  have hwo : ∀ o, o + 8 ≤ 24 → word st2.data.dmem (outOf m + BitVec.ofNat 64 o) =
      word d1.dmem (outOf m + BitVec.ofNat 64 o) := fun o ho => hfr2.word fun j hj h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases h with h | h | h
    · exact RustAlloc.not_fresh hF (hpre.oMap _ (by omega)) h
    · exact not_inRange_of_apart hpre.oG hpre.oNw base_nw (by omega) h
    · exact not_inRange_of_apart (hpre.oW.mono (Nat.le_refl _) (by omega_only [])) hpre.oNw
        (hpre.stk.wNw.mono (by omega_only [])) (by omega) (winW _ h)
  have hpk : ∀ o, o + 8 ≤ c * 16 → word st2.data.dmem (p + BitVec.ofNat 64 o) =
      word st.data.dmem (p + BitVec.ofNat 64 o) := fun o ho => (hf1.trans hfr2).word fun j hj h => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases h with h | h | h | h
    · exact fresh_out hpF hpre.oMap (by omega) h
    · exact not_inRange_of_apart hA.pq hpF.1 hF.1 (by omega) h
    · exact not_inRange_of_apart hpF.2.2.2 hpF.1 base_nw (by omega) h
    · exact fresh_out hpF wM0 (by omega) (inR_mono h (by omega_only []))
  have hc' : word st2.data.dmem (outOf m) = BitVec.ofNat 64 c := by
    have h := (hwo 0 (by decide)).trans (hW 0 (by decide))
    rw [BitVec.add_zero, o26, hld 40 (by decide)] at h
    exact h.trans hA.w40
  have hp' : word st2.data.dmem (outOf m + BitVec.ofNat 64 8) = p := by
    rw [hwo 8 (by decide), hW 8 (by decide), o25, hld 48 (by decide)]
    exact hA.w48
  have hl' : word st2.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenR m) := by
    rw [hwo 16 (by decide), hW 16 (by decide), o27, hld 56 (by decide)]
    exact hA.w56
  have hcap : capO m st2.data = c := by
    unfold capO
    rw [hc', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hA.c63; omega_only [this])]
  have hptr : ptrO m st2.data = p := hp'
  have hl1 : 1 ≤ lenR m := Nat.one_le_two_pow
  have hcl := hA.cl
  have hc0 : 0 < c * 16 := by omega_only [hcl, hl1]
  have hpq0 : p ≠ q := fun he => by
    have h := hA.pq
    unfold Apart at h
    rw [he] at h
    omega_only [h, hc0, hk1p]
  have hret : word d1.dmem (rspOf m) = word m.dmem (rspOf m) := by
    have h := (hRw 112 (by decide)).trans (hA.cf.word_at (o := 112) (v := word m.dmem (rspOf m)) (by simp [ws]))
    rwa [r_add] at h
  refine ⟨?_, by rw [hsp2, hsp1], hl', by rw [hcap]; exact hcl, by rw [hcap]; exact hA.c63,
    by rw [hptr]; exact hA.p0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpc2]
    show Int64.ofBitVec (word d1.dmem (rspOf d1)) = Int64.ofBitVec (word m.dmem (rspOf m))
    rw [hsp1, hret]
  · rw [hptr, hcap]
    exact ⟨hpF.1, hpF.2.1, fun i hi => hso.2.1 _ (not_inRange_of_apart hA.pq hpF.1 hF.1 hi)
      (hpF.2.2.1.of_kept hk1 i hi), hpF.2.2.2⟩
  · rw [hptr, hcap, hlvo p hpq0, hlv1]
    exact hA.lp
  · rw [hptr]
    intro j hj
    obtain ⟨t0, t1⟩ := hA.tbl j hj
    refine ⟨(hpk _ (by omega_only [hj, hcl])).trans t0, ?_⟩
    rw [← add_ofNat_add, hpk _ (by omega_only [hj, hcl]), add_ofNat_add]
    exact t1
  · intro a hne ha
    have hqa : a ≠ q := fun he => by
      have h := hF.2.1 0 (by omega_only [hk1p])
      rw [BitVec.add_zero, ← he] at h
      rw [h] at ha
      exact absurd ha (by decide)
    rw [hlvo a hqa, hlv1]
    exact hA.lv a ha
  · refine ((hA.fr.trans hf1).trans hfr2).mono fun a h => ?_
    rcases h with ((h | h | h) | h) | (h | h | h)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · exact .inl h
    · obtain ⟨u, hu, rfl⟩ := inR_ex h
      exact .inr (.inr (.inr (hF.2.1 u hu)))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (winW _ h)))
  · exact ⟨fun r hr => (hso.1 r hr).trans (hsv1 r hr), fun x hx => hso.2.1 x (RustAlloc.not_fresh hF hx) (hkm x hx),
      hso.2.2.trans (hm1.df.trans hA.cf.df)⟩

/-- **The contract**: placed anywhere, `eq_part(point, offset, bits)` returns `eq_table_serial` of the point's
coordinates `start..mid` placed at `at << (mid - start)` in a zeroed vector of length `2^(end - start)`. -/
theorem spec {k : Nat} (hp : Placed code k) (heq : Spec (Labels.label eqL) EqTableSerial.Pre EqTableSerial.Post)
    (hfe : Spec (Labels.label feL) FromElemF128.Pre NC35Body.FeLv)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (toEq hp heq hpre) fun st ⟨q, hA⟩ => ?_
  refine Eventually.bind (toFe hp hfe hpre st hA) fun st2 ⟨p, c, hB⟩ => ?_
  refine Eventually.bind (toMc hp hmc hpre st2 hB) fun st3 hC => ?_
  exact toEnd hp hfree hpre st3 hC

end

end

end X86.Pilot.BasisEq
