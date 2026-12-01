module

public import X86.Pilot.NC37T2
public import X86.Pilot.SpecExtendWith2Defs
public import X86.Code.F.Spec_extend_with_e5b0e19e

/-!
# `induce_basis`' tables task: `low.resize(L8, 0)`

`spec_extend_with(&low, L8 - 2^lo)` when `2^lo < L8` (`sew`): `low` grows (maybe moving: the old block freed, a new
one born in the call or reusing the old bytes) to `L8` words, the old ones kept, the new ones zero (`A134`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel X86.Pilot.ExtKit

@[expose] public section

def sewL : Label := X86.Code.F.Spec_extend_with_e5b0e19e.sym

theorem apart_notIn {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h : ∀ i < n, ¬InRange b k (a + BitVec.ofNat 64 i)) : Apart a n b k := by
  unfold NoWrap at ha hb
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  simp only [not_or, Nat.not_le] at hc
  rcases Nat.lt_or_ge a.toNat b.toNat with hab | hab
  · refine h (b.toNat - a.toNat) (by omega) ?_
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  · refine h 0 hn ?_
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
    omega

theorem L8_le (m : MachineData) : 2 ^ lo m ≤ L8 m ∧ L8 m ≤ 2 ^ lo m + 7 := by
  unfold L8
  omega

theorem word_bytes {d d' : DataMem} {a a' : BitVec 64} (hm : Mapped d a 8) (hm' : Mapped d' a' 8)
    (h : ∀ i < 8, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : word d' a' = word d a := by
  rw [word_eq hm', word_eq hm, List.map_congr_left fun t ht => by rw [h t (List.mem_range.mp ht)]]

section
variable [XHostV] [AllocModel]

/-- Back from `spec_extend_with`: `low = Vec { cL, pL, L8 }` holding `lowL`. -/
structure A134 (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (cL : Nat) (pL : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 134)
  q : QS m i [(p, 8 * (mu m + 1)), (pL, cL * 8)]
    ([(24, BitVec.ofNat 64 i), (192, BitVec.ofNat 64 (i + 1))] ++ vecT 216 cL pL (L8 m)) st.data
  rbx : reg st.data .rbx = BitVec.ofNat 64 (mu m + 1)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mu m + 1)
  rbp : reg st.data .rbp = p
  r14 : reg st.data .r14 = B m + BitVec.ofNat 64 216
  c63 : cL * 8 < 2 ^ 63
  le : L8 m ≤ cL
  wh : ∀ j < mu m + 1, word st.data.dmem (p + BitVec.ofNat 64 (8 * j)) = whatV m i j
  lv : vals st.data.dmem pL (L8 m) = lowL m i

/-- **`spec_extend_with`**: `low` padded to `L8` words with zeros. -/
theorem sew {k : Nat} (hse : Spec (Labels.label sewL) SpecExtendWith2.Pre SpecExtendWith2.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {p : BitVec 64} {cL : Nat} {pL : BitVec 64} {env : Env} {st1 : MachineState}
    (hpc1 : Stop.Ok env k st1 (.call sewL 134)) (hsi : sOf m ≤ i) (hie : i < eOf m) (hbs : Bs m i st1.data)
    (hfb : FB m i [(p, 8 * (mu m + 1)), (pL, cL * 8)] st1.data.dmem)
    (htw : WordsAt st1.data.dmem (B m) ([(24, BitVec.ofNat 64 i), (192, BitVec.ofNat 64 (i + 1))] ++
      vecT 216 cL pL (2 ^ lo m))) (hsp : rspOf st1.data = B m + BitVec.ofNat 64 8)
    (hdi : reg st1.data .rdi = B m + BitVec.ofNat 64 216) (hsi1 : reg st1.data .rsi = BitVec.ofNat 64 (L8 m - 2 ^ lo m))
    (hgt : 2 ^ lo m < L8 m) (hbx : reg st1.data .rbx = BitVec.ofNat 64 (mu m + 1))
    (h15 : reg st1.data .r15 = BitVec.ofNat 64 (mu m + 1)) (hbp : reg st1.data .rbp = p)
    (h12 : reg st1.data .r12 = B m + BitVec.ofNat 64 288) (h14 : reg st1.data .r14 = B m + BitVec.ofNat 64 216)
    (hwh : ∀ j < mu m + 1, word st1.data.dmem (p + BitVec.ofNat 64 (8 * j)) = whatV m i j)
    (hc63 : cL * 8 < 2 ^ 63) (hle : 2 ^ lo m ≤ cL)
    (hlv : vals st1.data.dmem pL (2 ^ lo m) = tens (whatL m i (lo m))) :
    Eventually (stepX) (fun s => ∃ cL' pL', A134 k m i p cL' pL' s) st1 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hk := hbs.cf.kept
  have hdf : st1.data.df = false := hbs.cf.df.trans hpre.stk.df
  have hlo := hpre.lo59
  have h58 : 2 ^ lo m ≤ 2 ^ 58 := Nat.pow_le_pow_right (by decide) (by omega)
  have hL8 := L8_le m
  have hpos : 0 < 8 * (mu m + 1) := by omega
  have hcpos : 0 < cL * 8 := by have := Nat.one_le_two_pow (n := lo m); omega
  have pmem : (p, 8 * (mu m + 1)) ∈ [(p, 8 * (mu m + 1)), (pL, cL * 8)] := by simp
  have lmem : (pL, cL * 8) ∈ [(p, 8 * (mu m + 1)), (pL, cL * 8)] := by simp
  have hwb := hfb.blk _ pmem
  have hlb := hfb.blk _ lmem
  have hpl : Apart p (8 * (mu m + 1)) pL (cL * 8) := List.rel_of_pairwise_cons hfb.pw (List.mem_singleton_self _)
  have e216 := fr_nat hpre (o := 216) (by decide)
  have e8 := (callW hpre hsp).2
  have hself : SpecExtendWith2.selfOf st1.data = B m + BitVec.ofNat 64 216 := hdi
  have hw16 : B m + BitVec.ofNat 64 216 + BitVec.ofNat 64 16 = B m + BitVec.ofNat 64 232 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hw8 : B m + BitVec.ofNat 64 216 + BitVec.ofNat 64 8 = B m + BitVec.ofNat 64 224 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have tw : ∀ q ∈ ([(24, BitVec.ofNat 64 i), (192, BitVec.ofNat 64 (i + 1))] ++ vecT 216 cL pL (2 ^ lo m)),
      word st1.data.dmem (B m + BitVec.ofNat 64 q.1) = q.2 := htw
  have hlen0 : SpecExtendWith2.lenOf st1.data = 2 ^ lo m := by
    unfold SpecExtendWith2.lenOf lenW
    rw [hself, hw16, tw (232, BitVec.ofNat 64 (2 ^ lo m)) (by simp [vecT]), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_only [h58])
  have hcap0 : SpecExtendWith2.capOf st1.data = cL := by
    unfold SpecExtendWith2.capOf capW
    rw [hself, show B m + BitVec.ofNat 64 216 = B m + BitVec.ofNat 64 (216, BitVec.ofNat 64 cL).1 from rfl,
      tw (216, BitVec.ofNat 64 cL) (by simp [vecT]), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_only [hc63])
  have hptr0 : SpecExtendWith2.ptrOf st1.data = pL := by
    unfold SpecExtendWith2.ptrOf ptrW
    rw [hself, hw8]
    exact tw (224, pL) (by simp [vecT])
  have hn0 : SpecExtendWith2.nOf st1.data = L8 m - 2 ^ lo m := by
    unfold SpecExtendWith2.nOf SpecExtendWith2.nB
    rw [hsi1, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_only [hL8, h58])
  have hWS : (SpecExtendWith2.WS st1.data).toNat = (Wn m).toNat + 64 := by
    unfold SpecExtendWith2.WS
    rw [toNat_below (by omega_only [e8, g0]), e8, g1]
    omega_only [g0]
  have hold : ∀ q, SpecExtendWith2.Old st1.data q ↔ InRange pL (cL * 8) q := fun q => by
    unfold SpecExtendWith2.Old oszW
    rw [hptr0, show capW st1.data.dmem (SpecExtendWith2.selfOf st1.data) = cL from hcap0,
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have hWn := hpre.stk.wNw
  rw [show W 664 m = Wn m from rfl] at hWn
  unfold NoWrap at hWn
  have wG := hpre.stk.wG
  rw [show W 664 m = Wn m from rfl] at wG
  unfold Apart at wG
  obtain ⟨wsM, wsN⟩ := win_part hpre hk (b := SpecExtendWith2.WS st1.data) (n := stack + 240)
    (by rw [hWS, g1]; omega_only [g0]) (by rw [hWS, g1]; omega_only [g0])
  obtain ⟨om, on, -, og⟩ := out_pre hpre hk hsp (o := 216) (by decide) (by decide)
  have hlW := blk_win hpre hlb hcpos
  have hlF := blk_apart hlb hcpos (frame_ok hpre (Kept.refl _)).1 (frame_ok hpre (Kept.refl _)).2 (by decide)
  have hP : SpecExtendWith2.Pre st1.data := by
    refine ⟨by rw [e8]; omega_only [g0], call_al hpre hsp, wsM, wsN, ?_, ?_, ?_, hdf⟩
    · unfold Apart
      rw [hWS]
      omega_only [wG]
    · rw [hself]
      refine ⟨om, on, og, ?_, ?_, ?_, fun hc => ?_⟩
      · unfold Apart
        rw [hWS, e216, g1, g2]
        omega_only [g0]
      · show lenW st1.data.dmem (B m + BitVec.ofNat 64 216) ≤ capW st1.data.dmem (B m + BitVec.ofNat 64 216)
        have h1 := hlen0
        have h2 := hcap0
        unfold SpecExtendWith2.lenOf at h1
        unfold SpecExtendWith2.capOf at h2
        rw [hself] at h1 h2
        omega
      · show capW st1.data.dmem (B m + BitVec.ofNat 64 216) * 8 < 2 ^ 63
        have h2 := hcap0
        unfold SpecExtendWith2.capOf at h2
        rw [hself] at h2
        rw [h2]
        exact hc63
      · have h2 : capW st1.data.dmem (B m + BitVec.ofNat 64 216) = cL := by
          have := hcap0; unfold SpecExtendWith2.capOf at this; rwa [hself] at this
        have h3 : ptrW st1.data.dmem (B m + BitVec.ofNat 64 216) = pL := by
          have := hptr0; unfold SpecExtendWith2.ptrOf at this; rwa [hself] at this
        rw [h2, h3]
        refine ⟨hlb.ne, hlb.lv, hlb.map, hlb.nw, hlb.rg, ?_, ?_⟩
        · unfold Apart at hlW ⊢
          rw [hWS, g1]
          rw [g1] at hlW
          omega_only [hlW, g0]
        · have := hlF
          unfold Apart at this ⊢
          rw [e216]
          omega_only [this]
    · intro hlt
      rw [hcap0, hlen0, hn0] at hlt
      rw [hcap0, hlen0, hn0]
      omega
  have hp0 : ptrW st1.data.dmem (B m + BitVec.ofNat 64 216) = pL := by
    have := hptr0; unfold SpecExtendWith2.ptrOf at this; rwa [hself] at this
  have hosz : oszW 8 st1.data.dmem (B m + BitVec.ofNat 64 216) = cL * 8 := by
    have h2 : capW st1.data.dmem (B m + BitVec.ofNat 64 216) = cL := by
      have := hcap0; unfold SpecExtendWith2.capOf at this; rwa [hself] at this
    unfold oszW
    rw [h2, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  have hlenW : lenW st1.data.dmem (B m + BitVec.ofNat 64 216) = 2 ^ lo m := by
    have := hlen0; unfold SpecExtendWith2.lenOf at this; rwa [hself] at this
  let X : BitVec 64 → Prop := fun q => InRange (B m + BitVec.ofNat 64 216) 24 q ∨ InRange pL (cL * 8) q ∨
    st1.data.dmem.get? q = none ∨ InRange base size q ∨ InRange (SpecExtendWith2.WS st1.data) (stack + 232) q
  have hXof : ∀ d', SpecExtendWith2.Post st1.data d' → SameOutside st1.data.dmem d'.dmem X := fun d' hq => by
    obtain ⟨hroom, -, -, hfr, -⟩ := hq
    refine hfr.mono fun q h => ?_
    rcases h with h | h | h | h | h
    · rw [hself] at h; exact .inl h
    · exact .inr (.inl ((hold q).mp h))
    · obtain ⟨j, hj, rfl⟩ := in_rep h
      by_cases ho : InRange (ptrW st1.data.dmem (SpecExtendWith2.selfOf st1.data))
        (oszW 8 st1.data.dmem (SpecExtendWith2.selfOf st1.data))
        (ptrW d'.dmem (SpecExtendWith2.selfOf st1.data) + BitVec.ofNat 64 j)
      · exact .inr (.inl ((hold _).mp ho))
      · exact .inr (.inr (.inl (hroom.fresh j hj ho)))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  -- A frame byte from 8 on, away from `low`'s header, is no byte the call writes.
  have hfrX : ∀ o j, 8 ≤ o → o + 8 ≤ 384 → j < 8 → (o + 8 ≤ 216 ∨ 240 ≤ o) →
      ¬X (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o j h1 h2 hj h3 hx => by
    obtain ⟨hm0, hmc, hnr⟩ := frame_byte hpre hk (o := o) (j := j) (by omega_only [h2, hj])
    rcases hx with hx | hx | hx | hx | hx
    · exact fr_disj hpre (o := 216) (n := 24) (by decide) h2 hj (by omega_only [h3]) hx
    · rw [blk_none hlb hx] at hm0; exact absurd hm0 (by decide)
    · rw [hx] at hmc; exact absurd hmc (by decide)
    · exact hnr hx
    · have e2 : (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (B m).toNat + (o + j) := by
        rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, h2, hj])]
      rw [inRange_iff (by rw [hWS]; omega_only [hWn]), hWS, e2, g1, g2] at hx
      omega_only [hx, g0, h1]
  -- The query's blocks are no bytes the call writes but `low`'s.
  have hbX : ∀ {q : BitVec 64} {n : Nat}, Blk m st1.data.dmem q n → Apart q n pL (cL * 8) → ∀ a,
      InRange q n a →
      ¬X a := fun {q n} hq hqa a ha hx => by
    rcases hx with hx | hx | hx | hx | hx
    · exact blk_notCall hpre hq ha (o := 216) (n' := 24) (by decide) (.inr (.inr (.inr hx)))
    · exact not_both hqa hq.nw hlb.nw ha hx
    · exact blk_notCall hpre hq ha (o := 216) (n' := 24) (by decide) (.inl hx)
    · exact blk_notCall hpre hq ha (o := 216) (n' := 24) (by decide) (.inr (.inl hx))
    · refine blk_notCall hpre hq ha (o := 216) (n' := 24) (by decide) (.inr (.inr (.inl ?_)))
      rw [inRange_iff (by rw [hWS]; omega_only [hWn]), hWS] at hx
      rw [inRange_iff (by omega_only [hWn])]
      omega_only [hx]
  have hXw : ∀ a, X a → Wr m st1.data.dmem i a := fun a h => by
    rcases h with h | h | h | h | h
    · exact (wr_range hpre (o := 216) (n := 24) (by decide) h).1
    · exact hfb.wr hbs.done lmem h
    · exact .inl h
    · exact .inr (.inl h)
    · refine wr_callee hpre hk (.inr (.inr ?_))
      rw [inRange_iff (by rw [hWS]; omega_only [hWn]), hWS] at h
      rw [inRange_iff (by omega_only [hWn])]
      omega_only [h, hWn]
  refine X86.Cfg.CallFrame.free hbs.cf hpc1 hse hP (X := X) (Rf := SpecExtendWith2.Old st1.data)
    (fun d' hq => ⟨hXof d' hq, hq.2.2.2.2⟩) (fun q hq j hj => ?_) fun st2 hpc2 hsp2 hq hcfo hcs => .done _ ?_
  · have hql := ws_le q hq
    exact hfrX q.1 j (by omega_only [hql.1]) hql.2 hj (by omega_only [hql.1])
  have hfr := hXof _ hq
  obtain ⟨hroom, hlen, hzero, -, hsv⟩ := hq
  rw [hself, hn0] at hroom
  rw [hself, hlen0, hn0] at hlen
  rw [hself, hlen0, hn0] at hzero
  have hrm := hroom.room
  rw [hlenW] at hrm
  have hcne : capW st2.data.dmem (B m + BitVec.ofNat 64 216) ≠ 0 := by omega
  obtain ⟨hn1, hnn, hnm, hng, hnl⟩ := hroom.buf hcne
  have hnpos : 0 < capW st2.data.dmem (B m + BitVec.ofNat 64 216) * 8 := by omega
  have hnew : Blk m st2.data.dmem (ptrW st2.data.dmem (B m + BitVec.ofNat 64 216))
      (capW st2.data.dmem (B m + BitVec.ofNat 64 216) * 8) := by
    refine ⟨hn1, hnn, hnm, hng, fun j hj => ?_, hnl⟩
    by_cases ho : InRange (ptrW st1.data.dmem (B m + BitVec.ofNat 64 216)) (oszW 8 st1.data.dmem
      (B m + BitVec.ofNat 64 216)) (ptrW st2.data.dmem (B m + BitVec.ofNat 64 216) + BitVec.ofNat 64 j)
    · rw [hp0, hosz] at ho
      exact blk_none hlb ho
    · exact none_back hk (hroom.fresh j hj ho)
  -- A byte of the new block was data at the call only inside the old one.
  have hnin : ∀ {a : BitVec 64}, InRange (ptrW st2.data.dmem (B m + BitVec.ofNat 64 216))
      (capW st2.data.dmem (B m + BitVec.ofNat 64 216) * 8) a → (st1.data.dmem.get? a).isSome →
      InRange pL (cL * 8) a := fun {a} ha hs => by
    obtain ⟨j, hj, rfl⟩ := in_rep ha
    refine Classical.byContradiction fun ho => ?_
    rw [← hp0, ← hosz] at ho
    rw [hroom.fresh j hj ho] at hs
    exact absurd hs (by decide)
  have hnapart : ∀ {q : BitVec 64} {n : Nat}, Mapped st1.data.dmem q n → NoWrap q n → 0 < n →
      Apart q n pL (cL * 8) → Apart q n (ptrW st2.data.dmem (B m + BitVec.ofNat 64 216))
        (capW st2.data.dmem (B m + BitVec.ofNat 64 216) * 8) := fun {q n} hm hnw hn hqa =>
    apart_notIn hn hnpos hnw hnn fun j hj hx => not_both hqa hnw hlb.nw (inRange_add hnw hj)
      (hnin hx (hm j hj))
  have hne : ∀ {q : BitVec 64} {n : Nat}, Mapped st1.data.dmem q n → NoWrap q n → 0 < n →
      Apart q n pL (cL * 8) → q ≠ pL ∧ q ≠ ptrW st2.data.dmem (B m + BitVec.ofNat 64 216) :=
    fun {q n} hm hnw hn hqa =>
    ⟨fun he => by rw [he] at hqa hnw; unfold Apart at hqa; omega,
      fun he => by have := hnapart hm hnw hn hqa; rw [he] at this; unfold Apart at this; omega⟩
  have hlvq : ∀ {q : BitVec 64} {n : Nat}, Mapped st1.data.dmem q n → NoWrap q n → 0 < n →
      Apart q n pL (cL * 8) → live st2.data.dmem q = live st1.data.dmem q := fun hm hnw hn hqa => by
    obtain ⟨h1, h2⟩ := hne hm hnw hn hqa
    exact hroom.liveK _ (by rw [hp0]; exact h1) h2
  have hlvm : ∀ a, (m.dmem.get? a).isSome → live st2.data.dmem a = live st1.data.dmem a := fun a ha => by
    have h1 : a ≠ pL := fun he => by
      have := hlb.fresh 0 hcpos; rw [BitVec.add_zero, ← he] at this; rw [this] at ha; exact absurd ha (by decide)
    have h2 : a ≠ ptrW st2.data.dmem (B m + BitVec.ofNat 64 216) := fun he => by
      have := hnew.fresh 0 hnpos; rw [BitVec.add_zero, ← he] at this; rw [this] at ha; exact absurd ha (by decide)
    exact hroom.liveK _ (by rw [hp0]; exact h1) h2
  have hcf2 : CallFrame m (B m) (ws m) st2.data := X86.Cfg.CallFrame.rebase hcfo rfl fun q hq =>
    hcfo.kept q (fun ho => by
      rw [(hold q).mp ho |> blk_none hlb] at hq; exact absurd hq (by decide)) hq
  have hkx : KeptX m i st1.data.dmem st2.data.dmem := fun q hq => by
    by_cases ho : SpecExtendWith2.Old st1.data q
    · have ho' := (hold q).mp ho
      refine .inr ⟨blk_none hlb ho', fun i' h1 h2 x hx hx' => ?_⟩
      obtain ⟨-, hB, -⟩ := bk_base hbs.done h1 h2 hx
      exact not_both (hfb.sap i' h1 h2 x hx _ lmem) hB.nw hlb.nw hx' ho'
    · exact .inl (hsv.2.1 q ho hq)
  have hbs2 := hbs.gen hpre (Nat.le_of_lt hie) hcf2 hkx hfr hXw hlvm fun i' h1 h2 x hx => by
    obtain ⟨-, hB, hxp⟩ := bk_base hbs.done h1 h2 hx
    exact hlvq hB.map hB.nw hxp (hfb.sap i' h1 h2 x hx _ lmem)
  have hbk : ∀ i', sOf m ≤ i' → i' < i → bk m st2.data.dmem i' = bk m st1.data.dmem i' := fun i' h1 h2 =>
    bk_gen hpre hfr (Nat.le_of_lt hie) (fun a ha hx => out_not hpre (Nat.le_of_lt hie) hk ha (hXw a hx)) h1 h2
  have hpw : ∀ j < 8 * (mu m + 1), (st2.data.dmem.get? (p + BitVec.ofNat 64 j)).isSome := fun j hj =>
    hsv.2.1 _ (fun ho => not_both hpl hwb.nw hlb.nw (inRange_add hwb.nw hj) ((hold _).mp ho)) (hwb.map j hj)
  refine ⟨capW st2.data.dmem (B m + BitVec.ofNat 64 216), ptrW st2.data.dmem (B m + BitVec.ofNat 64 216), hpc2,
    ⟨hsi, hie, hbs2, by rw [hsp2, hsp, BitVec.add_assoc]; rfl, (hcs .r12 rfl).trans h12,
      ⟨fun x hx => ?_, fun x hx => ?_, List.pairwise_pair.mpr (hnapart hwb.map hwb.nw hpos hpl),
        fun i' h1 h2 x hx y hy => ?_⟩, ?_⟩,
    (hcs .rbx rfl).trans hbx, (hcs .r15 rfl).trans h15, (hcs .rbp rfl).trans hbp,
    (hcs .r14 rfl).trans h14, hroom.capOk, by omega,
    fun j hj => (hfr.word fun b hb hx => hbX hwb hpl _ (by
      rw [← add_ofNat_add]; exact inRange_add hwb.nw (by omega)) hx).trans (hwh j hj), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hwb.keep' hpw (hlvq hwb.map hwb.nw hpos hpl)
    · exact hnew
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hpos
    · exact hnpos
  · rw [hbk i' h1 h2] at hx
    obtain ⟨-, hB, hxp⟩ := bk_base hbs.done h1 h2 hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hfb.sap i' h1 h2 x hx _ pmem
    · exact hnapart hB.map hB.nw hxp (hfb.sap i' h1 h2 x hx _ lmem)
  · refine X86.Cfg.WordsAt.append (fun q hq => ?_) fun q hq => ?_
    · have hq' : q ∈ [(24, BitVec.ofNat 64 i), (192, BitVec.ofNat 64 (i + 1))] ++ vecT 216 cL pL (2 ^ lo m) :=
        List.mem_append_left _ hq
      have hql : 24 ≤ q.1 ∧ q.1 + 8 ≤ 200 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      exact (hfr.word fun j hj => hfrX q.1 j (by omega) (by omega) hj (by omega)).trans (htw q hq')
    · simp only [vecT, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show word st2.data.dmem (B m + BitVec.ofNat 64 216) =
          BitVec.ofNat 64 (capW st2.data.dmem (B m + BitVec.ofNat 64 216))
        unfold capW
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show word st2.data.dmem (B m + BitVec.ofNat 64 (216 + 8)) = ptrW st2.data.dmem (B m + BitVec.ofNat 64 216)
        unfold ptrW
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      · show word st2.data.dmem (B m + BitVec.ofNat 64 (216 + 16)) = BitVec.ofNat 64 (L8 m)
        rw [← add_ofNat_add] at hlen
        rw [hlen]
        congr 1
        omega
  · have hlen' : (lowL m i).length = L8 m := by
      simp only [lowL, List.length_append, length_tens, whatL, List.length_map, List.length_range,
        List.length_replicate]
      omega
    refine vals_eq hlen' fun j hj => ?_
    rcases Nat.lt_or_ge j (2 ^ lo m) with hjl | hjl
    · have hw := word_of_vals hlv hjl
      have e1 : (lowL m i)[j]'(by omega) = (tens (whatL m i (lo m)))[j]'(by
          rw [length_tens, whatL, List.length_map, List.length_range]; exact hjl) := by
        simp only [lowL]
        exact List.getElem_append_left _
      rw [e1, ← hw]
      refine word_bytes (hlb.map.shift (by omega)) (hnew.map.shift (by omega)) fun b hb => ?_
      rw [← add_ofNat_add, ← add_ofNat_add]
      have := hroom.keep (8 * j + b) (by rw [hlenW]; omega)
      rw [hp0] at this
      exact this
    · have e1 : (lowL m i)[j]'(by omega) = 0 := by
        simp only [lowL]
        rw [List.getElem_append_right (by rw [length_tens, whatL, List.length_map, List.length_range]; omega)]
        exact List.getElem_replicate _
      rw [e1]
      have := hzero (j - 2 ^ lo m) (by omega)
      rwa [show 8 * (2 ^ lo m + (j - 2 ^ lo m)) = 8 * j by omega] at this

end

end

end X86.Pilot.NC37Model
