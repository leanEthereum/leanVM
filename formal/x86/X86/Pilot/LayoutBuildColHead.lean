module

public import X86.Pilot.LayoutBuildColDefs

/-!
# `cpu::layout::build`: a filled column's entry (`colPick`, `colMid`)

`wK0` from `AtC c` (`c < tw`): the chain's next entry, the head's while `c < skip`'s start, else the tail's (the
slice's end never reached: the dispatch leaves refuted), the next cursors at 80 and 48 (`AtK`); `wK1` from 465: the
window's length the height (`Checks.cols`), its pointer the first chunk (`AtIk 0`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildKWalks X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

theorem cmpT {x y : BitVec 64} (h : CmpOp.apply .eq .W64 x y = true) : x = y := by
  simpa [CmpOp.apply, low_W64] using h

theorem cmpF {x y : BitVec 64} (h : CmpOp.apply .eq .W64 x y = false) : x ≠ y := by
  simpa [CmpOp.apply, low_W64] using h

theorem andT {x : BitVec 64} (h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = true) :
    x = 0#64 := by
  rw [andz] at h
  exact beq_iff_eq.mp h

theorem andF {x : BitVec 64} (h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = false) :
    x ≠ 0#64 := by
  rw [andz] at h
  simpa using h

theorem lcol_fin : ∀ t : Fin 6, bases.getD t.val 0 + widths.getD t.val 0 ≤ 158 ∧
    tbase t.val = bases.getD t.val 0 ∧ twid t.val = widths.getD t.val 0 ∧ skipS t.val + skl t.val = skipE t.val ∧
    skipE t.val ≤ twid t.val ∧
    tw t.val + skl t.val = twid t.val ∧ skipS t.val < tw t.val := by
  decide +kernel

section
variable [AllocModel] [XHost]

/-- The windows' entries as numbers. -/
theorem wpN {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {d : MachineData} (hb : Body D V m B d) {x : Nat} (hx : x < 158) :
    (B.Wp + BitVec.ofNat 64 (16 * x)).toNat = B.Wp.toNat + 16 * x ∧ 1 ≤ B.Wp.toNat ∧
      B.Wp.toNat + 16 * 158 ≤ 2 ^ 64 := by
  have nc := h.ck.nc
  have wO := hb.own' (p := B.Wp) (n := 16 * ncol m) (by simp [Bufs.list])
  obtain ⟨w0, -, -, wnw, -, -⟩ := wO.2 (by rw [nc]; decide)
  unfold NoWrap at wnw
  rw [nc, show nCols = 158 from rfl] at wnw
  have w1 : 1 ≤ B.Wp.toNat := by
    refine Nat.pos_of_ne_zero fun h0 => w0 ?_
    exact BitVec.eq_of_toNat_eq (by simpa using h0)
  exact ⟨toNat_add_ofNat _ _ (by omega), w1, wnw⟩

/-- The slice's end: its number, or 0 when the windows end at the top of memory. -/
theorem wpE {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {d : MachineData} (hb : Body D V m B d) {x : Nat} (hx : x ≤ 158) :
    (B.Wp + BitVec.ofNat 64 (16 * x)).toNat = B.Wp.toNat + 16 * x ∨
      ((B.Wp + BitVec.ofNat 64 (16 * x)).toNat = 0 ∧ B.Wp.toNat + 16 * x = 2 ^ 64) := by
  obtain ⟨-, -, wnw⟩ := wpN h hb (x := 0) (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 16 * x < 2 ^ 64 by omega)]
  rcases Nat.lt_or_ge (B.Wp.toNat + 16 * x) (2 ^ 64) with hl | hl
  · exact .inl (Nat.mod_eq_of_lt hl)
  · have e : B.Wp.toNat + 16 * x = 2 ^ 64 := by omega
    rw [e, Nat.mod_self]
    exact .inr ⟨rfl, rfl⟩

omit [AllocModel] [XHost] in
/-- Past `skip`'s start, the tail cursor is the column's entry. -/
theorem rs_went {B : Bufs} {t c : Nat} (hs : skipS t ≤ c) (h1 : skipS t + skl t = skipE t) :
    rs B t c = went B t c := by
  unfold rs went lcol
  simp only [show ¬c < skipS t by omega, ↓reduceIte]
  congr 2
  omega

omit [AllocModel] [XHost] in
theorem hd_went {B : Bufs} {t c : Nat} (hs : c < skipS t) : hd B t c = went B t c := by
  unfold hd went lcol
  simp only [show c ≤ skipS t by omega, show c < skipS t from hs, ↓reduceIte]

omit [AllocModel] [XHost] in
theorem hd_zero {B : Bufs} {t c : Nat} (hs : skipS t < c) : hd B t c = 0#64 := by
  simp only [hd, show ¬c ≤ skipS t by omega, ↓reduceIte]

omit [AllocModel] [XHost] in
theorem rs_succ {B : Bufs} {t c : Nat} (hs : skipS t ≤ c) :
    rs B t c + BitVec.ofNat 64 16 = rs B t (c + 1) := by
  unfold rs
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

omit [AllocModel] [XHost] in
theorem hd_succ {B : Bufs} {t c : Nat} (hs : c < skipS t) :
    hd B t c + BitVec.ofNat 64 16 = hd B t (c + 1) := by
  unfold hd
  simp only [show c ≤ skipS t by omega, show c + 1 ≤ skipS t by omega, ↓reduceIte]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * (tbase t + c) + 16 = 16 * (tbase t + (c + 1)) by omega]

omit [AllocModel] [XHost] in
theorem rs_head {B : Bufs} {t c : Nat} (hs : c < skipS t) : rs B t c = rs B t (c + 1) := by
  unfold rs
  congr 3
  omega

/-- **To `AtK`** after `wK0`'s leaf to 465, given the entry, the cursors' words and the registers. -/
theorem toK {D k : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {c : Nat} {st : MachineState}
    (h : Pre D TP m) (hA : AtC D V k m B t Pd pcap T vp c st) (hc : c < tw t) {S : SState} {ret : BitVec 64}
    (hww : writesWithin S [(0, 56, 64), (0, 88, 96)] = true) {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) ret) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + 465)) (hsp : rspOf st1.data = F m) (hrdx : reg st1.data .rdx = went B t c)
    (hrbx : reg st1.data .rbx = reg st.data .rbx) (hr12 : reg st1.data .r12 = reg st.data .r12)
    (w80 : word st1.data.dmem (F m + BitVec.ofNat 64 80) = hd B t (c + 1))
    (w48 : word st1.data.dmem (F m + BitVec.ofNat 64 48) = rs B t (c + 1)) :
    AtK D V k m B t Pd pcap T vp c st1 := by
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) ret).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hk01 := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf hww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ (fws m B ++ LT m t Pd pcap ++ (LCt m B t T ++
      [(72, B.Wp + BitVec.ofNat 64 (16 * (tbase t + twid t))), (16, BitVec.ofNat 64 (nT m t)),
        (536, BitVec.ofNat 64 (nT m t))]))) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.bd.cf.words p) (hT.fw p), hT.bd.cf.df, hk0⟩
  have cf1 := cfW cfx hm1 hwf hww rfl (by simp [wordsAvoid, sh, ws, fws, LT, LCt]) (by decide)
  have ord1 : OrdAt t st1.data.dmem (F m) := ordWithin rfl b0n (by decide) (hm1.sameOutside_within hwf hww) hT.ordAt
  have fw' : WordsAt st1.data.dmem (F m) (fws m B ++ LT m t Pd pcap ++ LK m B t T c) := by
    intro p hp
    have hcw : ∀ q ∈ fws m B ++ LT m t Pd pcap ++ (LCt m B t T ++
        [(72, B.Wp + BitVec.ofNat 64 (16 * (tbase t + twid t))), (16, BitVec.ofNat 64 (nT m t)),
          (536, BitVec.ofNat 64 (nT m t))]), word st1.data.dmem (F m + BitVec.ofNat 64 q.1) = q.2 :=
      fun q hq => cf1.words q (List.mem_append_right _ hq)
    simp only [LK, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    · exact hcw p (List.mem_append_left _ (List.mem_append.mpr hp))
    · exact hcw p (by simp [hp])
    · exact hcw p (by simp [hp])
    · exact hcw p (by simp [hp])
    · exact hcw p (by simp [hp])
    · subst hp
      exact w80
    · subst hp
      exact w48
  exact ⟨hpc, hc, hsp, hrdx, hrbx.trans hA.rbx, hr12.trans hA.r12,
    TS.frame h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1 fw' ord1,
    TS.tasksFrame h hT hf1 (by omega) hA.tasks⟩

/-- **The column's entry**: `wK0` from `AtC c`, `c < tw`. -/
theorem colPick {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k) {m : MachineData} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {c : Nat} {st : MachineState}
    (h : Pre D TP m) (hA : AtC D V k m B t Pd pcap T vp c st) (hc : c < tw t) :
    Eventually stepX (AtK D V k m B t Pd pcap T vp c) st := by
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.ts
  have hk0 := hT.bd.cf.kept
  have t6 := hT.t6
  obtain ⟨tsum, etb, etw, sse, sew, tws, stw⟩ := lcol_fin ⟨t, t6⟩
  dsimp only at tsum etb etw sse sew tws stw
  have hW := fun x (hx : x < 158) => (wpN h hT.bd (x := x) hx).1
  obtain ⟨-, w1, wnw⟩ := wpN h hT.bd (x := 0) (by decide)
  have tw7 := (tw_fin ⟨t, t6⟩).1
  let E := Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 529)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match E SK0 st.data := by match_with using [SK0] [hrsp] []
  have fwA := hT.fw
  have l80 : E.load 0 80 8 = B.Wp + BitVec.ofNat 64 (16 * (tbase t + twid t)) := by
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by decide), show 80 = 72 + 8 from rfl, ← f_b0]
    exact fwA (72, _) (by simp)
  have hrdx : st.data.regs.get64 .rdx = hd B t c := hA.rdx
  have hrcx : st.data.regs.get64 .rcx = B.Wp + BitVec.ofNat 64 (16 * (tbase t + skipS t)) := hA.rcx
  have hr14 : st.data.regs.get64 .r14 = rs B t c := hA.r14
  -- The cursors as numbers.
  have eS := hW (tbase t + skipS t) (by omega)
  have eE := wpE h hT.bd (x := tbase t + twid t) (by omega)
  have hdN : c ≤ skipS t → (hd B t c).toNat = B.Wp.toNat + 16 * (tbase t + c) := fun hcs => by
    simp only [hd, hcs, ↓reduceIte]
    exact hW _ (by omega)
  have hd0 : skipS t < c → hd B t c = 0#64 := fun hcs => by
    simp only [hd, show ¬c ≤ skipS t by omega, ↓reduceIte]
  have rsN : skipS t ≤ c → (rs B t c).toNat = B.Wp.toNat + 16 * (tbase t + skipE t + (c - skipS t)) := fun hcs => by
    unfold rs
    exact hW _ (by omega)
  ok_split wK0_ok with a_cs a_k a_ax a_dx a_si a_di a_sp a_ra a_368 a_360 a_352 a_344 a_336 a_328 a_320 a_312
    a_304 a_296 a_288 a_280 a_272 a_ww a_rg b_k b_dx b_sp b_88 b_56 b_ww b_rg c_k c_sp c_56 c_88 c_ww c_rg
  walk_open hp wK0 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have e14 := cmpT (show CmpOp.apply .eq .W64 (st.data.regs.get64 .r14) (E.load 0 80 8) = true from hc1.1)
    have e0 := andT (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rdx)
      (st.data.regs.get64 .rdx)) (BitVec.ofNat 64 0) = true from hc1.2.1)
    rw [hrdx] at e0
    rw [hr14, l80] at e14
    have hcs : skipS t < c := by
      refine Classical.byContradiction fun hn => ?_
      have := hdN (by omega)
      rw [e0] at this
      simp at this
      omega
    have := congrArg BitVec.toNat e14
    rw [rsN (by omega)] at this
    omega
  · -- The tail, past `skip`'s start.
    have e0 := andT (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rdx)
      (st.data.regs.get64 .rdx)) (BitVec.ofNat 64 0) = true from hc1.2.1)
    rw [hrdx] at e0
    have hcs : skipS t < c := by
      refine Classical.byContradiction fun hn => ?_
      have := hdN (by omega)
      rw [e0] at this
      simp at this
      omega
    have hrg : wK0.S1.regions[0]? = some 760 := by rw [b_rg]; rfl
    refine .done _ (toK h hA hc b_ww hm1 hpc1 ((hm1.regs .rsp _ b_sp).trans ((eval_ptr rfl 8).trans (fB hN)))
      (((hm1.regs .rdx _ b_dx).trans hr14).trans (rs_went (by omega) sse)) (keepR' hm1 b_k (by simp))
      (keepR' hm1 b_k (by simp)) ?_ ?_)
    · rw [fword hm1 hwf rfl hrg (o := 80) (by decide), b_88, hd_zero (by omega)]
      rfl
    · rw [fword hm1 hwf rfl hrg (o := 48) (by decide), b_56, ← rs_succ (by omega)]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 16) = _
      rw [hr14]
      simp only [BinOp.apply, low_W64, ext_W64]
  · exfalso
    have e14 := cmpT (show CmpOp.apply .eq .W64 (st.data.regs.get64 .r14) (E.load 0 80 8) = true from hc1.1)
    have er := cmpT (show CmpOp.apply .eq .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rcx) = true
      from hc1.2.1)
    rw [hrdx, hrcx] at er
    rw [hr14, l80] at e14
    have hcs : c = skipS t := by
      by_cases hle : c ≤ skipS t
      · have := congrArg BitVec.toNat er
        rw [hdN hle, eS] at this
        omega
      · rw [hd0 (by omega)] at er
        have := congrArg BitVec.toNat er
        rw [eS] at this
        simp at this
        omega
    have := congrArg BitVec.toNat e14
    rw [rsN (by omega)] at this
    omega
  · -- The tail, at `skip`'s start.
    have er := cmpT (show CmpOp.apply .eq .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rcx) = true
      from hc1.2.1)
    rw [hrdx, hrcx] at er
    have hcs : c = skipS t := by
      by_cases hle : c ≤ skipS t
      · have := congrArg BitVec.toNat er
        rw [hdN hle, eS] at this
        omega
      · rw [hd0 (by omega)] at er
        have := congrArg BitVec.toNat er
        rw [eS] at this
        simp at this
        omega
    have hrg : wK0.S1.regions[0]? = some 760 := by rw [b_rg]; rfl
    refine .done _ (toK h hA hc b_ww hm1 hpc1 ((hm1.regs .rsp _ b_sp).trans ((eval_ptr rfl 8).trans (fB hN)))
      (((hm1.regs .rdx _ b_dx).trans hr14).trans (rs_went (by omega) sse)) (keepR' hm1 b_k (by simp))
      (keepR' hm1 b_k (by simp)) ?_ ?_)
    · rw [fword hm1 hwf rfl hrg (o := 80) (by decide), b_88, hd_zero (by omega)]
      rfl
    · rw [fword hm1 hwf rfl hrg (o := 48) (by decide), b_56, ← rs_succ (by omega)]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 16) = _
      rw [hr14]
      simp only [BinOp.apply, low_W64, ext_W64]
  · -- The head.
    have er := cmpF (show CmpOp.apply .eq .W64 (st.data.regs.get64 .rdx) (st.data.regs.get64 .rcx) = false
      from hc1.1)
    have e0 := andF (show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (st.data.regs.get64 .rdx)
      (st.data.regs.get64 .rdx)) (BitVec.ofNat 64 0) = false from hc1.2.1)
    rw [hrdx, hrcx] at er
    rw [hrdx] at e0
    have hcs : c < skipS t := by
      have hle : c ≤ skipS t := Classical.byContradiction fun hn => e0 (hd_zero (by omega))
      refine Nat.lt_of_le_of_ne hle fun e => er ?_
      apply BitVec.eq_of_toNat_eq
      rw [hdN hle, eS, e]
    have hrg : wK0.S2.regions[0]? = some 760 := by rw [c_rg]; rfl
    refine .done _ (toK h hA hc c_ww hm1 hpc1 ((hm1.regs .rsp _ c_sp).trans ((eval_ptr rfl 8).trans (fB hN)))
      ((keepR' hm1 c_k (by simp)).trans (hrdx.trans (hd_went hcs))) (keepR' hm1 c_k (by simp))
      (keepR' hm1 c_k (by simp)) ?_ ?_)
    · rw [fword hm1 hwf rfl hrg (o := 80) (by decide), c_88, ← hd_succ hcs]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64 16) = _
      rw [hrdx]
      simp only [BinOp.apply, low_W64, ext_W64]
    · rw [fword hm1 hwf rfl hrg (o := 48) (by decide), c_56, ← rs_head hcs]
      exact hr14

end

end

end X86.Pilot.LayoutBuild
