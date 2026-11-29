module

public import X86.Pilot.ClaimListsCall2

/-!
# Pilot: `statement::claim_lists`

The entry (`wA`), the first vector (`rCall1`, `turn1`) to `Mid`, the second (`fromMid`: `midRet`, or `toAtC`,
`fromAtC`, `turn2`) to the return. `__rust_alloc`'s contract with a nonnull result (`MallocKit.NonNull`).
-/

namespace X86.Pilot.ClaimLists

open X86.Sym X86.Code.F.Statement_claim_lists X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.ClaimListsOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [Host]

/-- **The second `__rust_alloc(64 n2, 1)`**, from `wM`'s call leaf to `AtC`. -/
theorem toAtC {k : Nat} (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData}
    (hpre : Pre m) {p1 : BitVec 64} {st st1 : MachineState} (hM : Mid k m p1 st)
    (hm1 : Match (EM k m st.data) wM.S2 st1.data)
    (hpc1 : st1.pc = Labels.label raL ∧ retOf st1.data = Host.addrOf (k + 86)) (hn : n2 m ≠ 0) :
    Eventually (step1 Host.exe) (fun st' => ∃ p2, AtC k m p1 p2 st') st1 := by
  have hk0 := hM.cf.kept
  have hwf := E3_wf hpre hk0 (ret := (Host.addrOf (k + 86)).toBitVec)
  ok_split wM_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 hdi2 hsi2 hsp2 hbx2 h122 h142 hks2 ho0 ho8 ho16 hww2 hrg2
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hb := hpre.b2
  have hf1 := frM hpre hk0 hm1 hww2 (by decide)
  have hk01 := hm1.kept hwf
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
  have hsp1 : rspOf st1.data = R 176 m := (reg_of hm1 hsp2).trans ((eval_ptr rfl 8).trans (g8 m))
  have hL : ∀ o, o + 8 ≤ 48 → (Sym.load 2 o 8).eval (EM k m st.data) = word m.dmem (cl m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 2) rfl (hpre.cMap.of_kept hk0) ho).trans (hdr_keep hpre hM.ph hM.frame ho)
  have hm0 := (stk hpre hk0 (b := G m) (n := 192) (by omega) (by omega)).1
  have hLG : ∀ o, o + 8 ≤ 192 → (Sym.load 0 o 8).eval (EM k m st.data) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hm0 ho
  have hdi : (reg st1.data .rdi).toNat = 64 * n2 m := by
    rw [show reg st1.data .rdi = _ from reg_of hm1 hdi2]
    show (BinOp.apply .shl .W64 ((Sym.load 2 40 8).eval (EM k m st.data)) (BitVec.ofNat 64 6)).toNat = _
    rw [hL 40 (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    unfold n2 l2 at hb ⊢
    omega
  have hsi : (reg st1.data .rsi).toNat = 1 := by rw [show reg st1.data .rsi = _ from reg_of hm1 hsi2]; rfl
  have hpre1 := rustAllocPre hpre.stk hsp1 hk1 (hm1.df.trans hM.cf.df) (by unfold RustAlloc.alignOf; rw [hsi]; rfl)
  refine call_leaf (env := EM k m st.data) (k := k) (i := 86) hpc1 hra hpre1 fun st2 hpc2 hsp2' hq => ?_
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
  obtain ⟨hF, -, hadd, hfr⟩ := hok h0
  unfold RustAlloc.sizeOf at hF hadd hfr
  rw [hdi] at hF hadd hfr
  rw [hpre.stk.atCall hsp1] at hfr
  refine .done _ ⟨reg st2.data .rax, ?_⟩
  obtain ⟨yG, yW, yC, yB⟩ := YM_facts hpre
  have b0 := base_nw (self := ‹AllocModel›)
  have kG := hpre.stk.wG
  have oW := hpre.oW
  have onw := hpre.oNw
  have wnw := hpre.stk.wNw
  unfold NoWrap at b0 onw wnw
  unfold Apart at kG oW
  have hO : ∀ o, o + 8 ≤ 48 → word st2.data.dmem (outOf m + BitVec.ofNat 64 o) =
      word st1.data.dmem (outOf m + BitVec.ofNat 64 o) := fun o ho => hfr.word fun b hb hx =>
    miss2 hpre hF (hpre.oMap.of_kept hk1) hpre.oNw hpre.oG hpre.oW
      (by rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
          omega)
      (by rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
          omega) hx
  have hWo : ∀ o, o + 8 ≤ 48 → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wM.S2.mem 1 o 8).eval (EM k m st.data) := fun o ho =>
    hm1.word hwf (r := 1) (sz := 48) (by rw [hrg2]; rfl) rfl ho
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 fun j hj hx => yG _ hx
    ((inRange_iff base_nw).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
  -- The first block at the call.
  have hB1 : ∀ hn1 : n1 m ≠ 0, Mapped st1.data.dmem p1 (64 * n1 m) ∧ NoWrap p1 (64 * n1 m) ∧
      Apart p1 (64 * n1 m) base size ∧ Apart p1 (64 * n1 m) (WR 176 m) (stack + 216) := fun hn1 => by
    obtain ⟨-, hF1, -⟩ := hM.ph.2 hn1
    obtain ⟨-, -, a3, a4⟩ := blk_apart hpre hF1 hn1
    exact ⟨hF1.2.2.1.of_kept hk01, hF1.1, a4, a3⟩
  have e0 := hO 0 (by decide)
  rw [BitVec.add_zero] at e0
  have e0' := hWo 0 (by decide)
  rw [BitVec.add_zero] at e0'
  have hap : n1 m ≠ 0 → Apart p1 (64 * n1 m) (reg st2.data .rax) (64 * n2 m) := fun hn1 =>
    (AllocZeroed.fresh_apart hF (by omega) (hB1 hn1).1 (by omega) (hB1 hn1).2.1).symm
  refine ⟨hpc2, hn, ?_, (hsv.1 .rbx rfl).trans ((reg_of hm1 hbx2).trans (ptr0 rfl)),
    (hsv.1 .r12 rfl).trans ((reg_of hm1 h122).trans (hL 40 (by decide))),
    (hsv.1 .r14 rfl).trans ((reg_of hm1 h142).trans (hL 32 (by decide))), rfl,
    fun q hq => (hsv.1 q (by
      simp only [kept2, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> rfl)).trans ((reg_all hm1 hks2 hq).trans (hM.ks q hq)), ?_,
    by rw [e0, e0', ho0, hLG 24 (by decide), hM.l24],
    by rw [hO 8 (by decide), hWo 8 (by decide), ho8, hLG 32 (by decide), hM.l32],
    by rw [hO 16 (by decide), hWo 16 (by decide), ho16]; exact hM.r15,
    (hM.ph.keep hf1 (fun q hq => ?_) hk01).keep hfr (fun q hq => ?_) hsv.2.1, h0,
    ⟨hF.1, fun i hi => ?_, hF.2.2.1, hF.2.2.2⟩, hap, ⟨fun hn1 => ?_, fun _ => hadd.1, fun q h1 h2 => ?_⟩,
    ((hM.frame.trans hf1).trans hfr).mono fun q hq => ?_⟩
  · rw [hsp2', hsp1, ← g8, BitVec.add_assoc]
    rfl
  · refine (hM.cf.walk (st := st1) hm1 hwf hww2 (r := 0) (sz := 192) rfl rfl fun q hq hne b sz' hb => ?_).call hsv
      hfr fun pr hpr j hj hx => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact absurd rfl hne
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        unfold Apart
        dsimp only
        omega
    · have ho : 152 ≤ pr.1 ∧ pr.1 ≤ 184 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl | rfl | rfl <;> simp
      have ha : (G m + BitVec.ofNat 64 pr.1 + BitVec.ofNat 64 j).toNat = (G m).toNat + pr.1 + j := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      rcases hx with hx | hx | hx
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        exact RustAlloc.not_fresh hF ((stk hpre hk1 (b := G m) (n := 192) (by omega) (by omega)).1
          (pr.1 + j) (by omega)) hx
      · rw [inRange_iff base_nw, ha] at hx; omega
      · rw [inRange_iff (hpre.stk.wNw.mono (by omega)), ha] at hx; omega
  · have hn1 : n1 m ≠ 0 := by intro h; rw [h] at hq; unfold InRange at hq; omega
    exact yB _ _ _ (hM.ph.2 hn1).2.1 q hq
  · have hn1 : n1 m ≠ 0 := by intro h; rw [h] at hq; unfold InRange at hq; omega
    obtain ⟨m1, nw1, g1, w1⟩ := hB1 hn1
    rw [inRange_iff nw1] at hq
    exact miss2 hpre hF m1 nw1 g1 w1 hq.1 hq.2
  · rcases hm : m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with _ | x
    · rfl
    · have := hk1 _ (by rw [hm]; rfl)
      rw [hF.2.1 i hi] at this
      exact absurd this (by decide)
  · have hne : p1 ≠ reg st2.data .rax := by
      intro h
      have a := hap hn1
      rw [h] at a
      unfold Apart at a
      omega
    rw [hadd.2 p1 hne, hlv1]
    exact hM.live1 hn1
  · rw [hadd.2 q (h2.resolve_left hn), hlv1]
    exact hM.live q h1
  · rcases hq with ((hq | hq | hq) | hq) | hq | hq | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
    · exact yW _ _ _ hq
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr (hq.mono (by omega)))))

/-- **The second loop**: from a head, the return. -/
theorem loop2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {p1 p2 : BitVec 64}
    {st : MachineState} (hH : Head2 k m p1 p2 0 st) : Eventually (step1 Host.exe) (Ret m) st :=
  Sym.loop (Q := Ret m) (fun n st => ∃ i, n = n2 m - i ∧ Head2 k m p1 p2 i st)
    (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (turn2 hp hpre st hH) fun st' h =>
      h.elim (fun hH' => .inr ⟨n2 m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩) .inl)
    ⟨0, rfl, hH⟩

/-- **From `Mid`**: the second phase, to the return. -/
theorem fromMid {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre m)
    {p1 : BitVec 64} {st : MachineState} (hM : Mid k m p1 st) : Eventually (step1 Host.exe) (Ret m) st := by
  have hk0 := hM.cf.kept
  have hwf := E3_wf hpre hk0 (ret := (Host.addrOf (k + 86)).toBitVec)
  have g := hpre.geo
  have gg := g.g
  have glo := g.lo
  have gtop := g.top
  have gal := g.al
  have hb := hpre.b2
  have hm : Match (EM k m st.data) SM st.data := by match_auto using [SM] [hM.rsp, hM.rbx, hM.r14]
  have hLl : (Sym.load 2 40 8).eval (EM k m st.data) = l2 m :=
    (load_eq (r := 2) rfl (hpre.cMap.of_kept hk0) (by decide)).trans (hdr_keep hpre hM.ph hM.frame (by decide))
  have hx : 64 * ((Sym.load 2 40 8).eval (EM k m st.data)).toNat < 2 ^ 63 := by rw [hLl]; exact hb
  walk_leaves hp wM hwf hM.pc hm []
  · have hn : n2 m = 0 := by have := (zt _ hc.1).mp rfl; rw [hLl] at this; exact this
    exact .done _ (midRet hpre hM hn hm' hpc')
  · exfalso
    have h1 := (zt _ hc.1)
    have h2 := (zt6 _ hx hc.2.1).mp rfl
    simp only [Bool.false_eq_true, false_iff] at h1
    exact h1 h2
  · have hn : n2 m ≠ 0 := by
      have h := zt6 _ hx hc.1
      simp only [Bool.false_eq_true, false_iff] at h
      rw [hLl] at h
      exact h
    exact Eventually.bind (toAtC hra hpre hM hm' hpc' hn) fun st2 ⟨p2, hA⟩ =>
      Eventually.bind (fromAtC hp hpre hA) fun st3 hH => loop2 hp hpre hH
  · exfalso
    have h : _ = false := hc.1
    rw [chk2_ok (.load 2 40 8) (.reg .rcx) (.reg .rax) hx hM.rcx] at h
    exact absurd h (by decide)

/-- **The first loop**: from a head, `Mid`. -/
theorem loop1 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {p : BitVec 64}
    {st : MachineState} (hH : Head1 k m p 0 st) : Eventually (step1 Host.exe) (Mid k m p) st :=
  Sym.loop (Q := Mid k m p) (fun n st => ∃ i, n = n1 m - i ∧ Head1 k m p i st)
    (fun _ st ⟨i, hn, hH⟩ => Eventually.mono (turn1 hp hpre st hH) fun st' h =>
      h.elim (fun hH' => .inr ⟨n1 m - (i + 1), by have := hH.lt; omega, i + 1, rfl, hH'⟩) .inl)
    ⟨0, rfl, hH⟩

/-- **`statement::claim_lists`**: placed anywhere, given `__rust_alloc` with a nonnull result, it returns both
lists' copies in `out`. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hwf := E3_wf hpre (Kept.refl m.dmem) (ret := (Host.addrOf (k + 23)).toBitVec)
  have g := hpre.geo
  have gg := g.g
  have glo := g.lo
  have gtop := g.top
  have gal := g.al
  have hb := hpre.b1
  have h184 : G m + BitVec.ofNat 64 184 = rspOf m := below_add _ _
  have h0 : Match (EA k m) (init [192, 48, 48] [(.rsp, .ptr 0 184), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)]) m :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 184).trans h184).symm, (ptr0 rfl).symm,
      (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have hm : Match (EA k m) SA m := h0.withAlign (by align_omega)
  have hLl : (Sym.load 2 16 8).eval (EA k m) = l1 m := load_eq (r := 2) rfl hpre.cMap (by decide)
  have hx : 64 * ((Sym.load 2 16 8).eval (EA k m)).toNat < 2 ^ 63 := by rw [hLl]; exact hb
  walk_leaves hp wA hwf rfl hm []
  · exfalso
    have h2 := chk1_ok (E := EA k m) (.load 2 16 8) (.reg .rcx) hx
    have h : (SBool.not _).eval (EA k m) = true := hc.1
    revert h
    rw [show ∀ c : SBool, (SBool.not c).eval (EA k m) = !(c.eval (EA k m)) from fun _ => rfl, h2]
    decide
  · have hn : n1 m = 0 := by have := (zt _ hc.1).mp rfl; rw [hLl] at this; exact this
    exact fromMid hp hra hpre (mid0 hpre hn hm' hpc')
  · exfalso
    have h1 := (zt _ hc.1)
    have h2 := (zt6 _ hx hc.2.1).mp rfl
    simp only [Bool.false_eq_true, false_iff] at h1
    exact h1 h2
  · have hn : n1 m ≠ 0 := by
      have h := zt6 _ hx hc.1
      simp only [Bool.false_eq_true, false_iff] at h
      rw [hLl] at h
      exact h
    exact Eventually.bind (rCall1 hp hra hpre hm' hpc' hn) fun st2 ⟨p, hH⟩ =>
      Eventually.bind (loop1 hp hpre hH) fun st3 hM => fromMid hp hra hpre hM

end

end

end X86.Pilot.ClaimLists
