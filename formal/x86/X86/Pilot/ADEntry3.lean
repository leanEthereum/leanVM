module

public import X86.Pilot.ADEntry2
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s entry: the transcript seeded, `g_pow`, the count absorbed

The rate zeroed and the state copied to 488 (`memcpy`, `step36`: the transcript is `f0`), `g_pow(npi)` (`step48`), the
count absorbed (`step50`).
-/

namespace X86.Pilot.ADEntry

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims
open X86.Pilot.SampleVecModel

@[expose] public section

/-- A transcript state from its words: the lanes, the held challenge's byte even, the pending count. -/
theorem fsOf_mk {d : DataMem} {p : BitVec 64} {S : KeccakState} {n : BitVec 64}
    (hl : ∀ j < 25, word d (p + BitVec.ofNat 64 (24 + 8 * j)) = (lane S j).toBitVec)
    (hg : ((d.get? p).getD 0).toNat % 2 = 0) (hn : word d (p + BitVec.ofNat 64 224) = n) :
    fsOf d p = ⟨S, none, n⟩ := by
  refine Fs.ext ?_ ?_ hn
  · refine Vector.ext fun j hj => ?_
    show (Vector.ofFn fun j : Fin 25 => UInt64.ofBitVec (word d (p + BitVec.ofNat 64 24 +
      BitVec.ofNat 64 (8 * j.val))))[j] = S[j]
    rw [Vector.getElem_ofFn, ← lane_eq hj, BitVec.add_assoc, ← BitVec.ofNat_add, hl j hj, UInt64.ofBitVec_toBitVec]
  · show (if ((d.get? p).getD 0).toNat % 2 = 1 then _ else none) = none
    exact ite_eq_right (by omega)

theorem lane_zeroRate (s : KeccakState) {j : Nat} (hj : j < 25) :
    lane (zeroRate s) j = if j < 16 then 0 else lane s j := by
  unfold zeroRate
  rw [lane_ofFn hj]

theorem bytesOf_get0 {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : bytesOf d' a' n = bytesOf d a n)
    (hn : 0 < n) : (d'.get? a').getD 0 = (d.get? a).getD 0 := by
  have := congrArg (fun l => l[0]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range hn, Option.map_some, Option.some.injEq,
    BitVec.add_zero] at this
  exact this

/-- **The transcript seeded by the copy** of the state at 256 to 488. -/
theorem fs_seed {m : MachineData} {d1 d2 : DataMem} {S : KeccakState}
    (hb : bytesOf d2 (fa m 488) 232 = bytesOf d1 (fa m 256) 232) (hM1 : Mapped d1 (fa m 256) 232)
    (hM2 : Mapped d2 (fa m 488) 232)
    (hl : ∀ j < 25, word d1 (fa m 280 + BitVec.ofNat 64 (8 * j)) = (lane S j).toBitVec)
    (hg : word d1 (fa m 256) = 0) (hn : word d1 (fa m 480) = 0) : FsAt m d2 ⟨S, none, 0⟩ := by
  have hcp : ∀ o, o + 8 ≤ 232 → word d2 (fa m 488 + BitVec.ofNat 64 o) = word d1 (fa m 256 + BitVec.ofNat 64 o) :=
    fun o ho => word_of_bytesOf hb hM1 hM2 ho
  have hf : ∀ o o', 256 + o = o' → fa m 256 + BitVec.ofNat 64 o = fa m o' := fun o o' h => by
    subst h; unfold fa; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨fsOf_mk (fun j hj => ?_) ?_ ?_, ?_⟩
  · rw [hcp _ (by omega)]
    have e : fa m 256 + BitVec.ofNat 64 (24 + 8 * j) = fa m 280 + BitVec.ofNat 64 (8 * j) := by
      unfold fa
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 256 + (24 + 8 * j) = 280 + 8 * j by omega]
    rw [e]
    exact hl j hj
  · rw [bytesOf_get0 hb (by decide)]
    exact SpongeModel.byte_even_of_word (hM1.mono (by decide)) hg
  · rw [hcp _ (by decide), hf 224 480 rfl]; exact hn
  · have := hcp 0 (by decide)
    rw [BitVec.add_zero, BitVec.add_zero] at this
    rw [this]; exact hg

variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-! ## The transcript seeded -/

omit [AllocModel] in
theorem inOf_h (m : MachineData) : (inOf m).h = labH m := by simp only [inOf]

omit [AllocModel] in
theorem f0_inOf (m : MachineData) : f0 (inOf m) = fsNew (labH m) fun _ => 0 := by
  rw [show f0 (inOf m) = fsNew (inOf m).h (fun _ => 0) from rfl, inOf_h]

/-- After `memcpy` (48): the transcript at 488 is `f0`. -/
structure A48 (k K : Nat) (m : MachineData) (st : MachineState) : Prop extends EB K m st where
  pc : st.pc = Host.addrOf (k + 48)
  r13 : st.data.regs.get64 .r13 = fa m 488
  rbx : st.data.regs.get64 .rbx = fa m 488
  fs : FsAt m st.data.dmem (f0 (inOf m))

/-- **The rate zeroed, the state copied** (36 to 48). -/
theorem step36 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {st : MachineState}
    (hA : A36 k K m st) : Eventually stepX (A48 k K m) st := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, hg, -, hr, -⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 48)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 496 := hA.r13.trans (r0_fa m rfl).symm
  have hrbx : st.data.regs.get64 .rbx = R0 m + BitVec.ofNat 64 288 := hA.rbx.trans (r0_fa m rfl).symm
  have hm : Match E S36 st.data := by match_with using [S36] [hrsp, hr13, hrbx] []
  ok_split w36_ok with k36 hbx hdx hsi hdi hsp h13 r0 w488 hww hrg
  walk_open hp w36 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8), (0, 288, 416), (0, 488, 496)]) :=
    frR hm1 hwf hww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 488 := (reg_of hm1 hdi).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = fa m 256 := (reg_of hm1 hsi).trans ((eval_ptr rfl 264).trans (r0_fa m rfl))
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 232 := reg_of hm1 hdx
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1
    (fun q h => lo_nat hpre (inLim_nat h (by decide)).1 (inLim_nat h (by decide)).2.1) hk1 hm1.df
  have hw1 : ∀ o, o + 8 ≤ 1032 →
      word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym w36.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 1032) (by rw [hrg]; rfl) rfl ho
  -- Words of the frame the walk does not write.
  have hk : ∀ o, (416 ≤ o ∧ o + 8 ≤ 488 ∨ 496 ≤ o ∧ o + 8 ≤ 1032 ∨ 8 ≤ o ∧ o + 8 ≤ 288) →
      word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = word st.data.dmem (R0 m + BitVec.ofNat 64 o) := fun o ho =>
    keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q ⟨p, hp, a, b⟩ => by
      rw [toNat_add_ofNat _ _ (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> (dsimp only at a b; omega)
  have hP := mc_pre hpre hE1 hsp1 (od := 488) (os := 256) (n := 232) (by decide) (by decide) (by decide) hdi1 hsi1
    hdx1
  refine call_leaf hpc1 hc.mc hP fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hb2, -, hf2, hsv2⟩ := hq
  have hD : Memcpy.dst st1.data = fa m 488 := hdi1
  have hS : Memcpy.src st1.data = fa m 256 := hsi1
  have hN : Memcpy.len st1.data = 232 := by
    unfold Memcpy.len; rw [hdx1]; rfl
  have hZ : (Memcpy.zone st1.data).toNat = (R0 m).toNat - 40 := (below_r0 hpre hsp1 (by decide)).1
  obtain ⟨f0', -, -⟩ := fa_win hpre (o := 488) (n := 232) (by decide)
  have hfr2 : ∀ q, (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) q ∨ InRange (Memcpy.zone st1.data) 40 q) →
      ((R0 m).toNat + 496 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 728) ∨
        ((R0 m).toNat - 40 ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := by
    intro q h
    rcases h with h | h
    · rw [hD, hN, inRange_iff (by omega), f0'] at h; exact .inl ⟨by omega, by omega⟩
    · rw [inRange_iff (by omega), hZ] at h; exact .inr ⟨by omega, by omega⟩
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  rw [hD, hS, hN] at hb2
  have hM1 : Mapped st1.data.dmem (fa m 256) 232 := by
    obtain ⟨-, a1, a2⟩ := fa_win hpre (o := 256) (n := 232) (by decide)
    exact (win_part hpre hE1.win a1 a2).1
  have hM2 : Mapped st2.data.dmem (fa m 488) 232 := by
    obtain ⟨-, a1, a2⟩ := fa_win hpre (o := 488) (n := 232) (by decide)
    exact (win_part hpre (hE1.win.of_kept hsv2.2.1) a1 a2).1
  have hg1 : word st1.data.dmem (fa m 256) = 0 := by
    rw [show fa m 256 = R0 m + BitVec.ofNat 64 264 from (r0_fa m rfl).symm, hk 264 (by decide),
      show R0 m + BitVec.ofNat 64 264 = fa m 256 from r0_fa m rfl]
    exact hA.g0
  have hl1 : ∀ j < 25, word st1.data.dmem (fa m 280 + BitVec.ofNat 64 (8 * j)) =
      (lane (zeroRate (keccakF1600 (seedW (labH m) fun _ => 0))) j).toBitVec := fun j hj => by
    rw [lane_zeroRate _ hj, fa_add]
    by_cases h16 : j < 16
    · rw [ite_eq_left h16, show 280 + 8 + 8 * j = 288 + 8 * j by omega, hw1 _ (by omega), w36_lanes j h16]
      rfl
    · rw [ite_eq_right h16, hk _ (by omega), ← fa_add]
      exact hA.ln j hj
  have hn1 : word st1.data.dmem (fa m 480) = 0 := by
    rw [show fa m 480 = R0 m + BitVec.ofNat 64 488 from (r0_fa m rfl).symm, hw1 _ (by decide), w488]
    exact hA.r15
  refine ⟨eb_call hpre hA.toEB hf1 hf2 (fun q h => ?_) hk1 hsv2 hm1.df hsp2' (reg_all hm1 k36 (by simp)), hpc2,
    ?_, ?_, ?_⟩
  · rcases h with h | h
    · exact inLim_nat h (by decide)
    · rcases hfr2 q h with h | h <;> omega
  · rw [hsv2.1 .r13 rfl, reg_of hm1 h13]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)
  · rw [hsv2.1 .rbx rfl, reg_of hm1 hbx]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)
  · rw [f0_inOf]
    exact fs_seed (S := zeroRate (keccakF1600 (seedW (labH m) fun _ => 0))) hb2 hM1 hM2 hl1 hg1 hn1

end

end X86.Pilot.ADEntry
