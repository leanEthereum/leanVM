module

public import X86.Pilot.ADRows19
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the copy (435 to 444)

A turn of `v435` copies the buffer's entry `t` into row `3 P + t` (`turn435`); after the last the rows are the model's
`rows0`: `B444`.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADRw X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The rows copied** (444). -/
structure B444 (k K : Nat) (m : MachineData) (n : Nat) (P : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 444)
  rc : RC K m n st
  hp : Heap K m st.data.dmem (hs6 m) [(P, 208 * per m)]
  pn : NoWrap P (208 * per m)
  pm : Mapped st.data.dmem P (208 * per m)
  le : vecV st.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1
  rw : vecV st.data.dmem (fa m 128) = rows0 gS (inOf m) n
  rbx : st.data.regs.get64 .rbx = P
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 (16 * per m)
  ws : WordsAt st.data.dmem (G m) [(0, BitVec.ofNat 64 (13 * per m)), (32, ptrAt st.data.dmem (fa m 208))]

/-- **After a copy turn**: the next head, or after the last the rows copied. -/
theorem turn_post (hpre : Pre K Kc m) {k n t : Nat} {P : BitVec 64} {st st1 : MachineState} (hA : L435 k K m n P t st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (ptrAt st.data.dmem (fa m 128) +
      BitVec.ofNat 64 (16 * (3 * per m + t))) 16))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = G m)
    (hnew : word128 st1.data.dmem (ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * (3 * per m + t))) =
      (rows0 gS (inOf m) n).getD (3 * per m + t) 0)
    (hcx : st1.data.regs.get64 .rcx = P + BitVec.ofNat 64 (16 * (t + 1)))
    (hax : st1.data.regs.get64 .rax = ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * (3 * per m + (t + 1))))
    (h12 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12)
    (h13 : st1.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hbx : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hsi : st1.data.regs.get64 .rsi = st.data.regs.get64 .rsi) :
    (t + 1 < 13 * per m → st1.pc = Host.addrOf (k + 435) → L435 k K m n P (t + 1) st1) ∧
      (t + 1 = 13 * per m → st1.pc = Host.addrOf (k + 444) → B444 k K m n P st1) := by
  obtain ⟨hB1, hH1, hvk, hfr, hP, hrw⟩ := cp_mem hpre hA hf1 hk1 hdf1 hsp1
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, hs', hr, h8⟩ := geo hpre
  have hl := hA.tl
  have hrc : RC K m n st1 := RC.keep hpre hA.rc hB1 (fun v hv => hvk v (List.mem_append_left _ hv)) fun q hq => by
    unfold InFr at hq; exact hfr q (by omega) (by omega)
  have hwd : ∀ o, o + 8 ≤ 1000 → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    word_congr fun j hj => by
      have e := faI_nat hpre (o := o) (i := j) (by omega)
      exact hfr _ (by omega) (by omega)
  have hp128 : ptrAt st1.data.dmem (fa m 128) = ptrAt st.data.dmem (fa m 128) := by
    unfold ptrAt; rw [fa_off]; exact hwd 136 (by decide)
  have hp208 : ptrAt st1.data.dmem (fa m 208) = ptrAt st.data.dmem (fa m 208) := by
    unfold ptrAt; rw [fa_off]; exact hwd 216 (by decide)
  have hl128 : lenAt st1.data.dmem (fa m 128) = lenAt st.data.dmem (fa m 128) := by
    unfold lenAt; rw [fa_off, hwd (128 + 16) (by decide)]
  have hrows : ∀ r < 16 * per m, word128 st1.data.dmem (ptrAt st1.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * r)) =
      if r < 3 * per m + (t + 1) then (rows0 gS (inOf m) n).getD r 0 else 0 := fun r hr => by
    rw [hp128]
    by_cases he : r = 3 * per m + t
    · subst he; rw [hnew, ite_eq_left (by omega)]
    · rw [hrw r hr he, hA.rows r hr]
      by_cases h3 : r < 3 * per m + t
      · rw [ite_eq_left h3, ite_eq_left (by omega)]
      · rw [ite_eq_right h3, ite_eq_right (by omega)]
  have hdots : ∀ i < 13 * per m, word128 st1.data.dmem (P + BitVec.ofNat 64 (16 * i)) =
      (rows0 gS (inOf m) n).getD (3 * per m + i) 0 := fun i hi => by
    rw [← hA.dots i hi]
    exact ADFam.word128_agree fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hP _ (by omega)
  have hws : WordsAt st1.data.dmem (G m) [(0, BitVec.ofNat 64 (13 * per m)), (32, ptrAt st1.data.dmem (fa m 208))] := by
    rw [hp208]; intro p hp; rw [← hA.ws p hp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact hwd _ (by dsimp only; omega)
  have hle : vecV st1.data.dmem (fa m 208) = eqT gS (rlo gS (inOf m) n 10).2.1 :=
    (hvk _ (List.mem_append_right _ (List.mem_singleton_self _))).trans hA.le
  have hpm : Mapped st1.data.dmem P (208 * per m) := fun j hj => by rw [hP j hj]; exact hA.pm j hj
  refine ⟨fun ht hpc => ⟨hpc, hrc, hH1, hA.p0, hpm, hA.pn, hle, ht, by rw [hl128]; exact hA.rl, hrows,
    hdots, hcx, by rw [hax, hp128], by rw [h13]; exact hA.r13, by rw [h12, hp128]; exact hA.r12,
    hbx.trans hA.rbx, hsi.trans hA.rsi, hws⟩, fun ht hpc => ⟨hpc, hrc, hH1, hA.pn, hpm, hle, ?_,
    hbx.trans hA.rbx, hsi.trans hA.rsi, hws⟩⟩
  have hlen : lenAt st1.data.dmem (fa m 128) = 16 * per m := by rw [hl128]; exact hA.rl
  have hr0l := rows0_len (m := m) n
  have eN := (per_facts hpre).1
  apply List.ext_getElem
  · rw [vecV_len, hlen, hr0l]; omega
  · intro r h1' h2'
    rw [vecV_len, hlen] at h1'
    rw [gd (by rw [vecV_len, hlen]; exact h1'), gd h2', vecV_get (by rw [hlen]; exact h1'), hrows r h1',
      ite_eq_left (by omega)]

/-- **A copy turn** (435 to 435 or 444). -/
theorem turn435 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n t : Nat} {P : BitVec 64} {st : MachineState}
    (hA : L435 k K m n P t st) :
    Eventually stepX (fun st' => L435 k K m n P (t + 1) st' ∨ (t + 1 = 13 * per m ∧ B444 k K m n P st')) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, hs', hr, h8⟩ := geo hpre
  obtain ⟨eN, p8, p26, -⟩ := per_facts hpre
  have hl := hA.tl
  have hR := r0_map hpre hA.rc.bd.ko
  have hm128 : fa m 128 ∈ hs6 m := List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨eM, eN', eE, eW, -⟩ := el_part hpre hA.hp hm128 (o := 16 * (3 * per m + t)) (n := 16) (by decide)
    (by rw [hA.rl]; omega)
  have hrp := (el_part hpre hA.hp hm128 (o := 0) (n := 256 * per m) (by omega) (by rw [hA.rl]; omega)).2.1
  rw [BitVec.add_zero] at hrp
  unfold NoWrap at hrp eN'
  have hpn := hA.pn
  unfold NoWrap at hpn
  have hPx : (P, 208 * per m) ∈ [(P, 208 * per m)] := List.mem_singleton_self _
  have aPW := ex_fix hA.hp hPx (r := (W K m, stack + K + 8)) (by simp [fixL]) (by dsimp only; omega)
    (by show stack + K + 8 ≠ 0; omega)
  have aPA := ex_fix hA.hp hPx (r := (rspOf m + 8#64, 16)) (by simp [fixL]) (by dsimp only; omega) (by simp)
  dsimp only at aPW aPA
  unfold Apart at aPW aPA
  have hV := hA.hp.vec (fa m 128) hm128
  have hcap := hV.le
  rw [hA.rl] at hcap
  have hc0 : capAt st.data.dmem (fa m 128) ≠ 0 := by omega
  have eb : blkR st.data.dmem (fa m 128) 16 = (ptrAt st.data.dmem (fa m 128), capAt st.data.dmem (fa m 128) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hc0]
  have aRP := hs_ex hA.hp hm128 hPx
  rw [eb] at aRP
  have aRP' := aRP (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at aRP'
  unfold Apart at aRP'
  have eP : (P + BitVec.ofNat 64 (16 * t)).toNat = P.toNat + 16 * t := toNat_add_ofNat _ _ (by omega)
  have hPM : Mapped st.data.dmem (P + BitVec.ofNat 64 (16 * t)) 16 := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hA.pm _ (by omega)
  have hP0 : (P + BitVec.ofNat 64 (16 * t)).toNat + 16 ≤ (R0 m).toNat ∨
      (R0 m).toNat + 1032 ≤ (P + BitVec.ofNat 64 (16 * t)).toNat := by rw [eP]; omega
  have hQ0 : (ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * (3 * per m + t))).toNat + 16 ≤ (R0 m).toNat ∨
      (R0 m).toNat + 1032 ≤ (ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * (3 * per m + t))).toNat := by
    rw [eE]; omega
  have hPQ : (P + BitVec.ofNat 64 (16 * t)).toNat + 16 ≤
      (ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * (3 * per m + t))).toNat ∨
      (ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * (3 * per m + t))).toNat + 16 ≤
      (P + BitVec.ofNat 64 (16 * t)).toNat := by rw [eP, eE]; omega
  let E := Env.ofMachine st.data [(R0 m, 1032), (P + BitVec.ofNat 64 (16 * t), 16),
    (ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * (3 * per m + t)), 16)] (fun _ => 0)
    (Host.addrOf (k + 444)).toBitVec
  have hwf : E.WF := by
    env_with [hR, ⟨hPM, by unfold NoWrap; omega⟩, ⟨eM, eN'⟩] [hP0, hQ0, hPQ]
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have hal1 : (Sym.reg .rcx).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    refine Eq.trans ?_ (ptr0 (env := E) (r := 1) rfl).symm
    exact hA.rcx
  have hal2 : (Sym.reg .rax).eval E = E.base 2 + BitVec.ofInt 64 0 := by
    refine Eq.trans ?_ (ptr0 (env := E) (r := 2) rfl).symm
    exact hA.rax
  have hm : Match E T435 st.data := by
    match_with using [T435] [hrsp] []
    all_goals first | exact hal1 | exact hal2
  clear hal1 hal2
  ok_split v435_ok with c0 k0 sp0 m0 rg0 c1 k1 ax1 cx1 sp1 l28 l20 ww1 rg1
  have hP0' : 0 < P.toNat := Nat.pos_of_ne_zero fun h => hA.p0 (BitVec.eq_of_toNat_eq h)
  have hrpl := (ptrAt st.data.dmem (fa m 128)).isLt
  have hcond : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16)
      (ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * (3 * per m + t))))
      (ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (256 * per m)) = decide (t + 1 = 13 * per m) := by
    rw [add16, eqN]
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact decide_eq_decide.mpr (by omega)
  refine walk_then hp v435 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h := hc1.1
    change CmpOp.apply .eq .W64 (E.regs .rcx) (E.regs .r13) = true at h
    rw [show E.regs .rcx = _ from hA.rcx, show E.regs .r13 = _ from hA.r13,
      eq_off P hP0' (by omega : 16 * t < 208 * per m) (by omega)] at h
    exact absurd h (by decide)
  all_goals
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (ptrAt st.data.dmem (fa m 128) +
        BitVec.ofNat 64 (16 * (3 * per m + t))) 16) := by
      have := hm1.sameOutside_range hwf ww1 (r := 2) (sz := 16) (lo := 0) (hi := 16) rfl eN' (by decide)
      rw [BitVec.add_zero] at this
      exact this
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp1).trans ((eval_ptr rfl 8).trans (r0_8 m))
    have hw2 : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (ptrAt st.data.dmem (fa m 128) +
        BitVec.ofNat 64 (16 * (3 * per m + t)) + BitVec.ofNat 64 o) = (loadSym v435.S1.mem 2 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 2) (sz' := 16) (by rw [rg1]; rfl) rfl ho
    have hnew : word128 st1.data.dmem (ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * (3 * per m + t))) =
        (rows0 gS (inOf m) n).getD (3 * per m + t) 0 := by
      have a0 := hw2 0 (by decide)
      have a8 := hw2 8 (by decide)
      rw [BitVec.add_zero, l20] at a0
      rw [l28] at a8
      rw [← hA.dots t hl]
      unfold word128
      rw [a8, a0]
      congr 1
      · exact load_eq (r := 1) rfl hPM (by decide)
      · exact (load_eq (r := 1) rfl hPM (by decide)).trans (by rw [BitVec.add_zero])
    have hcx : st1.data.regs.get64 .rcx = P + BitVec.ofNat 64 (16 * (t + 1)) := by
      refine (reg_of hm1 cx1).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rcx) = _
      rw [hA.rcx, add16, show 16 * t + 16 = 16 * (t + 1) by omega]
    have hax : st1.data.regs.get64 .rax =
        ptrAt st.data.dmem (fa m 128) + BitVec.ofNat 64 (16 * (3 * per m + (t + 1))) := by
      refine (reg_of hm1 ax1).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rax) = _
      rw [hA.rax, add16, show 16 * (3 * per m + t) + 16 = 16 * (3 * per m + (t + 1)) by omega]
    obtain ⟨hn1, hn2⟩ := turn_post hpre hA hf1 hk1 hm1.df hsp1 hnew hcx hax (reg_cs hm1 c1 rfl) (reg_cs hm1 c1 rfl)
      (reg_cs hm1 c1 rfl) (reg_all hm1 k1 (by simp))
    have h := hc1.1
    change (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rax)) (E.regs .r12))) = _
      at h
    rw [show E.regs .rax = _ from hA.rax, show E.regs .r12 = _ from hA.r12, hcond] at h
  · exact .done _ (.inl (hn1 (by simp at h; omega) hpc1))
  · exact .done _ (.inr ⟨by simp at h; omega, hn2 (by simp at h; omega) hpc1⟩)

end

end

end X86.Pilot.ADRows
