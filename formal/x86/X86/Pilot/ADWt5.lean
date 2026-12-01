module

public import X86.Pilot.ADWt4

/-!
# `aggregate_deferred_claims`'s weights: after `axpy` (`A493`, `ax_post2`)
-/

namespace X86.Pilot.ADWt

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.SampleVecModel

@[expose] public section

theorem wtsTo_len (g : V) (I : In) (lw : List V) (i : Nat) : (wtsTo g I lw i).length = I.nW / blk := by
  unfold wtsTo
  generalize List.range i = l
  suffices h : ∀ w : List V, (l.foldl (fun w i => (List.range w.length).map fun r =>
      w.getD r 0 ^^^ mulF128 g (lw.getD i 0) ((eqT g ((I.pt i).drop 10)).getD r 0)) w).length = w.length by
    rw [h]; simp
  induction l with
  | nil => intro w; rfl
  | cons a l ih => intro w; rw [List.foldl_cons, ih]; simp

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **After `axpy`** (493) at claim `i`: RBX the table's block, the weights of claims `≤ i`. -/
structure A493 (k K : Nat) (m : MachineData) (n i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 493)
  bd : Body K m st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  lt : i < nc m
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (40 * i)
  r12 : st.data.regs.get64 .r12 = ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (8 + 16 * i)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (40 * nc m)
  rbx : st.data.regs.get64 .rbx = ptrAt st.data.dmem (fa m 256)
  ws : WordsAt st.data.dmem (G m) (ws5 m st.data.dmem)
  fs : FsAt m st.data.dmem (rlo gS (inOf m) n 10).2.2.1
  hp : Heap K m st.data.dmem (hs5 m) [blkR st.data.dmem (fa m 256) 16]
  ms : vecV st.data.dmem (fa m 232) = ofW (BitVec.ofNat 64 n) :: (rlo gS (inOf m) n 10).1
  cs : vecV st.data.dmem (fa m 56) = (rlo gS (inOf m) n 10).2.1
  lo : Lo m n st.data.dmem
  rw : vecV st.data.dmem (fa m 128) = rows0 gS (inOf m) n
  wt : vecV st.data.dmem (fa m 80) = wtsTo gS (inOf m) (rlo gS (inOf m) n 10).2.2.2.2 (i + 1)
  ev : VecAt st.data.dmem (fa m 256) 16
  ec : capAt st.data.dmem (fa m 256) ≠ 0

/-- The weights' length at the weights' loop. -/
theorem wt_len (hpre : Pre K Kc m) {d : DataMem} {lw : List V} {i : Nat}
    (h : vecV d (fa m 80) = wtsTo gS (inOf m) lw i) :
    lenAt d (fa m 80) = 2 ^ (vars m - 10) := by
  rw [← vecV_len, h, wtsTo_len, ADHigh.inOf_nW, hpre.pow2]
  have := ADHigh.pow_blk (v := vars m) (j := 0) (by have := hpre.v17; omega)
  simpa using this

/-- **After `axpy`**: `A493` from `A485` through the walk (the return slot) and `axpy`'s postcondition. -/
theorem ax_post2 (hpre : Pre K Kc m) {k n i : Nat} {st st1 st2 : MachineState}
    (hA : A485 k K m n i st) (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m)
    (hdi1 : reg st1.data .rdi = ptrAt st.data.dmem (fa m 80))
    (hr81 : reg st1.data .r8 = ptrAt st.data.dmem (fa m 256))
    (hsi1 : reg st1.data .rsi = BitVec.ofNat 64 (2 ^ (vars m - 10)))
    (hcx1 : reg st1.data .rcx = st.data.regs.get64 .r15) (hdx1 : reg st1.data .rdx = st.data.regs.get64 .r14)
    (hbx1 : st1.data.regs.get64 .rbx = ptrAt st.data.dmem (fa m 256))
    (h121 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12)
    (h131 : st1.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (himg1 : X86.Code.ImageLoaded st1.data) (hpc2 : st2.pc = Host.addrOf (k + 493))
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq : FieldAxpy.Post st1.data st2.data) :
    A493 k K m n i st2 := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hi := hA.lt
  have hv40 := hpre.v40
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hN := wt_len hpre hA.wt
  generalize hNd : 2 ^ (vars m - 10) = N at hN hsi1
  have hNl : N ≤ 2 ^ 30 := by rw [← hNd]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hN0 : 0 < N := by rw [← hNd]; exact Nat.two_pow_pos _
  -- `y`: the weights' block.
  obtain ⟨hyM, hyN, ey, hyW, hyB⟩ := el_part hpre hA.hp (v := fa m 80) (by simp [hs5, hs3]) (o := 0) (n := 16 * N)
    (by omega) (by omega)
  rw [BitVec.add_zero] at hyM hyN ey hyB
  generalize hpy : ptrAt st.data.dmem (fa m 80) = py at hyM hyN ey hyW hyB hdi1
  have hyN' := hyN
  unfold NoWrap at hyN'
  have hv80 := hA.hp.vec (fa m 80) (by simp [hs5, hs3])
  have hc80 : capAt st.data.dmem (fa m 80) ≠ 0 := by have := hv80.le; omega
  have hle80 : N ≤ capAt st.data.dmem (fa m 80) := by have := hv80.le; omega
  have hleE : N ≤ capAt st.data.dmem (fa m 256) := by have := hA.ev.le; have := hA.el; omega
  have eb80 : blkR st.data.dmem (fa m 80) 16 = (py, capAt st.data.dmem (fa m 80) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hc80, hpy]
  have hyG : Apart py (16 * N) base size := by
    obtain ⟨-, -, -, -, hB, -⟩ := hv80.own hc80
    rw [hpy] at hB
    have := hv80.le
    unfold Apart at hB ⊢
    omega
  unfold Apart at hyG
  have bn := AllocModel.base_nw
  unfold NoWrap at bn
  obtain ⟨hout, hso, hsv2⟩ := hq
  have hn1 : FieldAxpy.n st1.data = N := by
    unfold FieldAxpy.n; rw [hsi1, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hF1 : (FieldAxpy.F st1.data).toNat = (R0 m).toNat - 64 := by
    unfold FieldAxpy.F; rw [hsp1, toNat_below (by omega)]
  have hY : ∀ q, (InLim m [(0, 0, 8)] q ∨ (InRange (FieldAxpy.y st1.data) (16 * FieldAxpy.n st1.data) q ∨
      InRange (FieldAxpy.F st1.data) 64 q)) → ((R0 m).toNat - 64 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8) ∨
      (py.toNat ≤ q.toNat ∧ q.toNat < py.toNat + 16 * N) := fun q h => by
    rcases h with h | h | h
    · have := hlim q h; exact .inl ⟨by omega, by omega⟩
    · rw [hn1, show FieldAxpy.y st1.data = _ from hdi1, inRange_iff hyN] at h; exact .inr h
    · rw [inRange_iff (by omega), hF1] at h; exact .inl ⟨by omega, by omega⟩
  have hf := hf1.trans hso
  have hk := hk1.trans hsv2.2.1
  have hYb : ∀ q, (InLim m [(0, 0, 8)] q ∨ (InRange (FieldAxpy.y st1.data) (16 * FieldAxpy.n st1.data) q ∨
      InRange (FieldAxpy.F st1.data) 64 q)) → Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨
      m.dmem.get? q = none ∨ InRange (sBlk m).1 (sBlk m).2 q := fun q h => by
    rcases hY q h with h | h
    · exact .inl (lo_nat hpre (by omega) (by omega))
    · have e : q = py + BitVec.ofNat 64 (q.toNat - py.toNat) := by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
      rcases hyB _ (show q.toNat - py.toNat < 16 * N by omega) with ⟨s, hs', hin⟩ | h'
      · rw [List.mem_singleton] at hs'; subst hs'; rw [← e] at hin; exact .inr (.inr (.inr (.inr hin)))
      · rw [← e] at h'; exact .inr (.inr (.inr (.inl h')))
  have hlv : ∀ q, live st2.data.dmem q = live st.data.dmem q := live_eq hf fun j hj hx => by
    have e : (base + BitVec.ofNat 64 j).toNat = base.toNat + j := toNat_add_ofNat _ _ (by omega)
    rcases hY _ hx with h | h
    · exact win_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
    · rw [e] at h; omega
  have hB2 : Body K m st2 := ADHigh.body_rd (pc := st2.pc) hpre hA.bd hf hYb (R := fun _ => False)
    (KeptOut.of_kept hk _) (fun _ h => h.elim) (hsv2.2.2.trans hdf1) (by rw [hsp2, hsp1, ← r0_8]) fun q _ _ => hlv q
  -- Region 0 above the return slot is not written.
  have hfr : ∀ q, (R0 m).toNat + 8 ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q a b => hf q fun hy => by
    rcases hY q hy with h | h <;> omega
  have hwd : ∀ o, o + 8 ≤ 1000 → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o b => word_congr fun j hj =>
      hfr _ (by rw [faI_nat hpre (by omega)]; omega) (by rw [faI_nat hpre (by omega)]; omega)
  -- The headers.
  have hvn := hpre.sNw
  unfold NoWrap at hvn
  have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
    (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  unfold Apart at aSW
  have aS80 := heap_fix hA.hp (v := fa m 80) (by simp [hs5, hs3]) (r := (sv m, 24)) (by simp [fixL])
  rw [eb80] at aS80
  have aS80' := aS80 (by dsimp only; omega) (by simp)
  dsimp only at aS80'
  unfold Apart at aS80'
  have hhd : ∀ v ∈ hs5 m, ∀ o, o ≤ 16 → word st2.data.dmem (v + BitVec.ofNat 64 o) =
      word st.data.dmem (v + BitVec.ofNat 64 o) := fun v hv o ho => by
    rcases hs5_hdr v hv with rfl | ⟨o', rfl, ho'⟩
    · refine word_congr fun j hj => hf _ fun hy => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hy
      have e : (sv m + BitVec.ofNat 64 (o + j)).toNat = (sv m).toNat + (o + j) := toNat_add_ofNat _ _ (by omega)
      rcases hY _ hy with h | h <;> rw [e] at h <;> omega
    · rw [fa_off]; exact hwd _ (by omega)
  have hH2 := heap_walk hA.hp hk hlv fun v hv => ⟨by have := hhd v hv 0 (by decide); rwa [BitVec.add_zero] at this,
    hhd v hv 8 (by decide), by unfold lenAt; rw [hhd v hv 16 (by decide)]; exact (hA.hp.vec v hv).le⟩
  have hp256 : ptrAt st2.data.dmem (fa m 256) = ptrAt st.data.dmem (fa m 256) := by
    unfold ptrAt; rw [fa_off]; exact hwd 264 (by decide)
  have hblk256 : blkR st2.data.dmem (fa m 256) 16 = blkR st.data.dmem (fa m 256) 16 := by
    unfold blkR blkAt capAt; rw [hwd 256 (by decide), hp256]
  -- The other vectors' elements and the table's.
  have hsep := hA.hp.sep
  have hP := (List.pairwise_append.mp (List.pairwise_append.mp hsep).1).1
  rw [show hs5 m = [sv m, fa m 232, fa m 56, fa m 104, fa m 128, fa m 208] ++ [fa m 80] from rfl, List.map_append,
    List.pairwise_append] at hP
  have hne : ∀ o, o + 24 ≤ 256 → o ≠ 80 → fa m o ≠ fa m 80 := fun o ho1 ho2 he => by
    have := congrArg BitVec.toNat he
    rw [(fa_win hpre (o := o) (n := 24) (by omega)).1, (fa_win hpre (o := 80) (n := 24) (by decide)).1] at this
    omega
  have hnesv : sv m ≠ fa m 80 := fun he => by
    have := congrArg BitVec.toNat he
    rw [(fa_win hpre (o := 80) (n := 24) (by decide)).1] at this
    omega
  have hvk : ∀ v ∈ hs5 m, v ≠ fa m 80 → vecV st2.data.dmem v = vecV st.data.dmem v := fun v hv hne => by
    refine vecV_keep hf (fun j hj hy => ?_) fun j hj hy => ?_
    · have := hhd v hv 0 (by decide)
      rcases hs5_hdr v hv with rfl | ⟨o', rfl, ho'⟩
      · have e : (sv m + BitVec.ofNat 64 j).toNat = (sv m).toNat + j := toNat_add_ofNat _ _ (by omega)
        rcases hY _ hy with h | h <;> rw [e] at h <;> omega
      · rcases hY _ hy with h | h <;> rw [faI_nat hpre (by omega)] at h <;> omega
    · obtain ⟨-, -, hout'⟩ := elem_ok hpre hA.hp hv hj
      have hV := hA.hp.vec v hv
      have hle := hV.le
      have hc : capAt st.data.dmem v ≠ 0 := by omega
      obtain ⟨-, -, -, hNv, -, -⟩ := hV.own hc
      unfold NoWrap at hNv
      have eb : blkR st.data.dmem v 16 = (ptrAt st.data.dmem v, capAt st.data.dmem v * 16) := by
        unfold blkR blkAt; rw [ite_eq_right hc]
      have hmem : blkR st.data.dmem v 16 ∈ [sv m, fa m 232, fa m 56, fa m 104, fa m 128, fa m 208].map
          (blkR st.data.dmem · 16) := by
        refine List.mem_map_of_mem (f := (blkR st.data.dmem · 16)) ?_
        simp only [hs5, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases hv with h | h | h | h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · exact .inr (.inr (.inr (.inr (.inr h))))
        · exact absurd h hne
      have ha := hP.2.2 _ hmem _ (List.mem_map_of_mem (List.mem_singleton_self _))
      rw [eb, eb80] at ha
      have ha' := ha (by dsimp only; omega) (by dsimp only; omega)
      dsimp only at ha'
      unfold Apart at ha'
      have e : (ptrAt st.data.dmem v + BitVec.ofNat 64 j).toNat = (ptrAt st.data.dmem v).toNat + j :=
        toNat_add_ofNat _ _ (by omega)
      rcases hY _ hy with h | h <;> rw [e] at h <;> omega
  -- The table.
  have hvE := hA.ev
  have hcE : capAt st.data.dmem (fa m 256) ≠ 0 := by have := hvE.le; have := hA.el; omega
  obtain ⟨-, -, -, hNE, -, -⟩ := hvE.own hcE
  have ebE : blkR st.data.dmem (fa m 256) 16 = (ptrAt st.data.dmem (fa m 256), capAt st.data.dmem (fa m 256) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hcE]
  unfold NoWrap at hNE
  have aEW := ex_fix hA.hp (x := blkR st.data.dmem (fa m 256) 16) (List.mem_cons_self ..)
    (r := (W K m, stack + K + 8)) (by simp [fixL])
  have aEA := ex_fix hA.hp (x := blkR st.data.dmem (fa m 256) 16) (List.mem_cons_self ..)
    (r := (rspOf m + 8#64, 16)) (by simp [fixL])
  have aEy := hs_ex hA.hp (v := fa m 80) (by simp [hs5, hs3]) (x := blkR st.data.dmem (fa m 256) 16)
    (List.mem_cons_self ..)
  rw [ebE] at aEW aEA aEy
  rw [eb80] at aEy
  have aEW' := aEW (by dsimp only; omega) (by show stack + K + 8 ≠ 0; omega)
  have aEA' := aEA (by dsimp only; omega) (by simp)
  have aEy' := aEy (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at aEW' aEA' aEy'
  unfold Apart at aEW' aEA' aEy'
  clear aEW aEA aEy
  have hin : ∀ r < lenAt st.data.dmem (fa m 80), word128 st2.data.dmem (ptrAt st.data.dmem (fa m 80) +
      BitVec.ofNat 64 (16 * r)) = word128 st.data.dmem (ptrAt st.data.dmem (fa m 80) + BitVec.ofNat 64 (16 * r)) ^^^
        mulF128 gS ((rlo gS (inOf m) n 10).2.2.2.2.getD i 0) ((eqT gS (((inOf m).pt i).drop 10)).getD r 0) :=
    fun r hr' => by
    rw [hN] at hr'
    rw [hpy]
    have hyA : FieldAxpy.yAt st1.data r = py + BitVec.ofNat 64 (16 * r) := by
      unfold FieldAxpy.yAt; rw [show FieldAxpy.y st1.data = _ from hdi1]
    have hxA : FieldAxpy.xAt st1.data r = ptrAt st.data.dmem (fa m 256) + BitVec.ofNat 64 (16 * r) := by
      unfold FieldAxpy.xAt; rw [show FieldAxpy.x st1.data = _ from hr81]
    have hw1y : word128 st1.data.dmem (py + BitVec.ofNat 64 (16 * r)) =
        word128 st.data.dmem (py + BitVec.ofNat 64 (16 * r)) := word128_congr fun j hj => hf1 _ fun hx => by
      have := hlim _ hx
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        at this
      omega
    have hw1x : word128 st1.data.dmem (ptrAt st.data.dmem (fa m 256) + BitVec.ofNat 64 (16 * r)) =
        (eqT gS (((inOf m).pt i).drop 10)).getD r 0 := by
      rw [← hA.evv, vecV_get (by rw [hA.el, hNd]; exact hr')]
      refine word128_congr fun j hj => hf1 _ fun hx => ?_
      have := hlim _ hx
      have e1 : (ptrAt st.data.dmem (fa m 256) + BitVec.ofNat 64 (16 * r)).toNat =
          (ptrAt st.data.dmem (fa m 256)).toNat + 16 * r := toNat_add_ofNat _ _ (by omega)
      rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1] at this
      omega
    have hav : FieldAxpy.aV st1.data = (rlo gS (inOf m) n 10).2.2.2.2.getD i 0 := by
      unfold FieldAxpy.aV; rw [hcx1, hdx1]; exact hA.pv
    have := hout r (by rw [hn1]; exact hr')
    rw [hyA] at this
    rw [this]
    unfold FieldAxpy.out
    rw [hyA, hxA, hw1y, hw1x, hav, show word128 st1.data.dmem FieldMul.tableAddr = gS from ADEqT.gOf_eq himg1]
  have hp80 : ptrAt st2.data.dmem (fa m 80) = ptrAt st.data.dmem (fa m 80) := by
    unfold ptrAt; rw [fa_off]; exact hwd 88 (by decide)
  have hl80 : lenAt st2.data.dmem (fa m 80) = lenAt st.data.dmem (fa m 80) := by
    unfold lenAt; rw [fa_off, hwd 96 (by decide)]
  have hp104 : ptrAt st2.data.dmem (fa m 104) = ptrAt st.data.dmem (fa m 104) := by
    unfold ptrAt; rw [fa_off]; exact hwd 112 (by decide)
  refine ⟨hpc2, hB2, hA.nonce, hi, by rw [hsv2.1 .rbp rfl, hbp1]; exact hA.rbp,
    by rw [hsv2.1 .r12 rfl, h121, hp104]; exact hA.r12, by rw [hsv2.1 .r13 rfl, h131]; exact hA.r13,
    by rw [hsv2.1 .rbx rfl, hbx1, hp256], ?_,
    fsAt_keep hA.fs hf fun j hj hx => by
      have e := fs_nat hpre hj
      rcases hY _ hx with h | h <;> rw [e] at h <;> omega,
    by rw [hblk256]; exact hH2, (hvk _ (by simp [hs5, hs3]) (hne 232 (by decide) (by decide))).trans hA.ms,
    (hvk _ (by simp [hs5, hs3]) (hne 56 (by decide) (by decide))).trans hA.cs,
    ⟨(hvk _ (by simp [hs5, hs3]) hnesv).trans hA.lo.us,
      (hvk _ (by simp [hs5, hs3]) (hne 104 (by decide) (by decide))).trans hA.lo.lw,
      (hvk _ (by simp [hs5, hs3]) (hne 208 (by decide) (by decide))).trans hA.lo.le⟩,
    (hvk _ (by simp [hs5, hs3]) (hne 128 (by decide) (by decide))).trans hA.rw,
    wts_succ gS (inOf m) _ hA.wt hp80 hl80 hin,
    VecAt.keep hA.ev (hwd 256 (by decide)) hp256 (by unfold lenAt; rw [fa_off, hwd 272 (by decide)]) hlv hk,
    by unfold capAt at hcE ⊢; rw [hwd 256 (by decide)]; exact hcE⟩
  · rw [ws5_eq fun o ho => hwd o (by omega)]
    intro p hp
    rw [← hA.ws p hp]
    exact hwd p.1 (by have := ws5_le hp; omega)

end

end

end X86.Pilot.ADWt
