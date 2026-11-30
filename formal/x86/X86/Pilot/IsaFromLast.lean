module

public import X86.Pilot.IsaFromKH
public import X86.Pilot.IsaFromArmKit

/-!
# `Program::from`: the end

From `AtE`: `w235` (the capacity nonzero), `free(ptr)` of `fiat_shamir_iv`'s vector, `w239`: `compiled` and `stacked`'s
header into `out`, the `OnceLock`'s state, the pops and the return (`ivEnd`, `Ret`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Model.Keccak
open X86.Code.F.From

@[expose] public section

theorem ws2_72 (m : MachineData) (P : BitVec 64) : (72, outOf m) ∈ ws2 m P :=
  List.mem_append_left _ (List.mem_append_right _ (.tail _ (.head _)))
theorem ws2_120 (m : MachineData) (P : BitVec 64) : (120, compOf m) ∈ ws2 m P :=
  List.mem_append_left _ (List.mem_append_right _ (.tail _ (.tail _ (.head _))))
theorem ws2_256 (m : MachineData) (P : BitVec 64) : (256, BitVec.ofNat 64 (16 * nOf m)) ∈ ws2 m P :=
  List.mem_append_right _ (.head _)
theorem ws2_264 (m : MachineData) (P : BitVec 64) : (264, P) ∈ ws2 m P :=
  List.mem_append_right _ (.tail _ (.head _))
theorem ws2_272 (m : MachineData) (P : BitVec 64) : (272, BitVec.ofNat 64 (16 * nOf m)) ∈ ws2 m P :=
  List.mem_append_right _ (.tail _ (.tail _ (.head _)))
theorem ws2_push {m : MachineData} {P : BitVec 64} {w : Nat × BitVec 64} (h : w ∈ pushW m) : w ∈ ws2 m P :=
  List.mem_append_left _ (List.mem_append_left _ h)

section
variable [AllocModel] [XHost]

/-- **Back from `free`** (239): `fiat_shamir_iv`'s vector freed; the IV at `out + 128`, `stacked` complete. -/
structure AtL (k : Nat) (m : MachineData) (P : BitVec 64) (d2 : MachineData) (st : MachineState) : Prop where
  ip : st.pc = Host.addrOf (k + 239)
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 16
  cf : CallFrame m (B G m) (ws2 m P) st.data
  full : M1 m P (curF m (nOf m) 0) d2
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (outOf m + BitVec.ofNat 64 128) 32 q ∨ Xk m q)
  ivw : ∀ j < 4, _root_.X86.word st.data.dmem (outOf m + BitVec.ofNat 64 (128 + 8 * j)) = (lane (iv m) j).toBitVec
  cont : ∀ i < 16 * nOf m, _root_.X86.word st.data.dmem (P + BitVec.ofNat 64 (8 * i)) = (stk m).getD i 0
  pPM : Mapped st.data.dmem P (128 * nOf m)
  lvP : live st.data.dmem P = some (128 * nOf m)
  lv : ∀ q, (m.dmem.get? q).isSome → live st.data.dmem q = live m.dmem q

/-- **`free(ptr)`.** -/
theorem ivFree {k : Nat} (hp : Placed code k) (hlibc : Alloc.Libc) {m : MachineData} (hpre : Pre m) {P : BitVec 64}
    {d2 : MachineData} {p cw : BitVec 64} {st : MachineState} (hA : AtE k m P d2 p cw st) :
    Eventually (stepX) (AtL k m P d2) st := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have hB := g.hB
  have h0 := g.h0
  have k0 := g.k0
  have e0 := g.e0
  have b16 := g.b16
  have hn := hpre.nLe
  have kg := hpre.kG
  have oK := hpre.oK
  have oG := hpre.oG
  have oN := hpre.oNw
  have ck := hpre.comp.k
  have cn := hpre.comp.nw
  have cO := hpre.cO
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at kg oK oG ck cO
  unfold NoWrap at oN cn b0
  have hk := hA.cf.kept
  have hk02 : Kept m.dmem d2.dmem := hA.full.cf.kept
  obtain ⟨fM, fN, fG⟩ := Pre.fr0 hpre hk
  have fN' := fN
  have fG' := fG
  unfold NoWrap at fN'
  unfold Apart at fG'
  have pN' := hA.pN
  unfold NoWrap at pN'
  have hc0 := hA.c0
  have aK := fresh_apart hA.pnone hA.pN (hpre.kMap.of_kept hk02) (by omega) (by omega)
  unfold Apart at aK
  have hpm : ∀ q, InRange p cw.toNat q → m.dmem.get? q = none := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := of_inRange hq
    exact none_of_kept hk02 (hA.pnone j hj)
  -- `P`'s block and `out` are outside `p`'s.
  have pP : ∀ i < 128 * nOf m, ¬InRange p cw.toNat (P + BitVec.ofNat 64 i) := fun i hi hx => by
    have h1 := (pBlk hpre hA.full hi).2.2.2
    obtain ⟨j, hj, he⟩ := of_inRange hx
    rw [he, hA.pnone j hj] at h1
    exact absurd h1 (by decide)
  have oP : ∀ i < 228, ¬InRange p cw.toNat (outOf m + BitVec.ofNat 64 i) := fun i hi hx => by
    have := hpre.oMap i hi
    rw [hpm _ hx] at this
    exact absurd this (by decide)
  -- `w235`
  let E := Env.ofMachine st.data [(B G m, 464)] (fun _ => 0) (Host.addrOf (k + 239)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SF st.data := by match_with using [SF] [hA.rsp] [b16]
  ok_split w235_ok with e1 e2 e3 e4
  refine walk_then hp w235' hwf ⟨trivial, rfl, trivial⟩ hA.ip hm
    ⟨fun st0 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have h : cw = 0 := hA.rbx.symm.trans (Sd.andT hc1.1)
    exact hc0 (by rw [h]; rfl)
  have hsp1 : rspOf st1.data = B G m + BitVec.ofNat 64 8 := (reg_of hm1 e2).trans (eval_ptr rfl 8)
  have hrdi : reg st1.data .rdi = p := (reg_of hm1 e1).trans hA.r12
  have hf1 := frR hm1 hwf e3 (r := 0) rfl rfl
  have hk1' : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have cf1 : CallFrame m (B G m) (ws2 m P) st1.data :=
    hA.cf.walk hm1 hwf e3 (r := 0) rfl (by simp [wordsAvoid, ws2, pushW, hdrW]) (by simp)
  have hk1 : Kept m.dmem st1.data.dmem := cf1.kept
  have iK1 : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat))], (B G m).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (B G m).toNat + p.2.2) → (B G m).toNat + 8 ≤ q.toNat ∧ q.toNat < (B G m).toNat + 16 :=
    fun q hq => inLim (lo := 8) (hi := 16) (by decide) hq
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx => by
    have := iK1 _ hx
    rw [toNat_add_ofNat _ _ (by omega_only [b0, hi])] at this
    omega_only [this, fG', hi]
  have hwin : (win st1.data).toNat = (B G m).toNat + 8 - stack := by
    unfold win
    rw [hsp1, toNat_below (by rw [toNat_add_ofNat _ _ (by omega_only [fN'])]; omega_only [hB, h0]),
      toNat_add_ofNat _ _ (by omega_only [fN'])]
  obtain ⟨wM, wN⟩ := part_ok hpre.kMap hpre.kNw hk1 (b := win st1.data) (n := stack + 8)
    (by rw [hwin]; omega_only [hK, hB, h0]) (by rw [hwin]; omega_only [hK, hB, h0])
  have hlc1 : live st1.data.dmem p = some cw.toNat := by rw [hlv1]; exact hA.lvp
  have hbM1 : Mapped st1.data.dmem p cw.toNat := hA.pM.of_kept hk1'
  have hP : FreePre st1.data := by
    refine ⟨⟨by rw [hsp1, toNat_add_ofNat _ _ (by omega_only [fN'])]; omega_only [hB, h0], wM, wN,
      by unfold Apart; rw [hwin]; omega_only [kg, hK, hB, h0], hm1.df.trans (hA.cf.df.trans hpre.df)⟩,
      .inr ⟨cw.toNat, by rw [hrdi]; exact hlc1, by rw [hrdi]; exact hbM1, by rw [hrdi]; exact hA.pN,
        by rw [hrdi]; exact hA.pG, ?_⟩⟩
    rw [hrdi]
    unfold Apart
    rw [hwin]
    omega_only [aK, hK, hB, h0]
  let X : BitVec 64 → Prop := fun q => InRange p cw.toNat q ∨ InRange base size q ∨ InRange (win st1.data) stack q
  refine CallFrame.free cf1 hpc1 hlibc.free hP (X := X) (Rf := InRange p cw.toNat) (fun d' hq => by
      have := hq.2 cw.toNat (by rw [hrdi]; exact hlc1) (by rw [hrdi]; exact hA.p0)
      rw [hrdi] at this
      exact ⟨this.2.2.2.1, this.2.2.2.2⟩) (fun w hw j hj hx => by
      have ho := ws2_off m P w hw
      rw [← add_ofNat_add] at hx
      have e : (B G m + BitVec.ofNat 64 (w.1 + j)).toNat = (B G m).toNat + (w.1 + j) :=
        toNat_add_ofNat _ _ (by omega_only [fN', ho, hj])
      rcases hx with hx | hx | hx
      · rw [inRange_iff hA.pN, e] at hx
        omega_only [hx, aK, hK, hB, h0, ho, hj]
      · rw [inRange_iff b0, e] at hx
        omega_only [hx, fG', ho, hj]
      · rw [inRange_iff (by rw [hwin]; omega_only [hB, h0, e0]), hwin, e] at hx
        omega_only [hx, ho, hj, hB, h0])
    fun st2 hpc2 hsp2 hq2 hcfo hcs2 => ?_
  have hfree := hq2.2 cw.toNat (by rw [hrdi]; exact hlc1) (by rw [hrdi]; exact hA.p0)
  rw [hrdi] at hfree
  obtain ⟨-, -, hother2, hafr2, hso2⟩ := hfree
  have hk2 : Kept m.dmem st2.data.dmem := fun q hq => by
    refine hcfo.kept q (fun hr => ?_) hq
    rw [hpm q hr] at hq
    exact absurd hq (by decide)
  have cf2 : CallFrame m (B G m) (ws2 m P) st2.data := CallFrame.rebase hcfo rfl hk2
  have hsp2' : rspOf st2.data = B G m + BitVec.ofNat 64 16 := rsp_back (o := 8) hsp1 hsp2
  have hX2 : ∀ q, X q → Xk m q := fun q hq => by
    rcases hq with hq | hq | hq
    · exact .inr (.inr (hpm q hq))
    · exact .inr (.inl hq)
    · rw [inRange_iff (by rw [hwin]; omega_only [hB, h0, e0]), hwin] at hq
      exact .inl (by rw [inK_iff hpre]; omega_only [hq, hK, hB, h0])
  have hPne : ∀ i < 128 * nOf m, ¬(P + BitVec.ofNat 64 i = p) := fun i hi he =>
    pP i hi (by rw [he, inRange_iff hA.pN]; omega)
  have hP0 : P ≠ p := fun he => hPne 0 (by have := n_pos hpre; omega) (by rw [BitVec.add_zero]; exact he)
  have hPd2 : (d2.dmem.get? P).isSome := by
    have := hA.full.fresh.2.2.1 0 (by have := n_pos hpre; omega)
    rwa [BitVec.add_zero] at this
  refine .done _ ⟨hpc2, hsp2', cf2, hA.full, (hA.fr.trans (hf1.trans hafr2)).mono fun q hq => ?_, fun j hj => ?_,
    fun i hi => ?_, fun i hi => hso2.2.1 _ (pP i hi) (hA.pPM.of_kept hk1' i hi),
    by rw [hother2 P hP0, hlv1, hA.lv P hPd2]; exact hA.full.lvP, fun q hq => ?_⟩
  · rcases hq with hq | hq | hq
    · exact hq
    · have := iK1 q hq
      exact .inr (.inl (by rw [inK_iff hpre]; omega_only [this, hK, hB, h0]))
    · exact .inr (hX2 q hq)
  · rw [← hA.ivw j hj]
    refine (hf1.trans hafr2).word fun t ht hx => ?_
    rw [← add_ofNat_add] at hx
    have e : (outOf m + BitVec.ofNat 64 (128 + 8 * j + t)).toNat = (outOf m).toNat + (128 + 8 * j + t) :=
      toNat_add_ofNat _ _ (by omega_only [oN, hj, ht])
    rcases hx with hx | hx | hx | hx
    · have := iK1 _ hx
      rw [e] at this
      omega_only [this, oK, hK, hB, h0, hj, ht]
    · exact oP _ (by omega_only [hj, ht]) hx
    · rw [inRange_iff b0, e] at hx
      omega_only [hx, oG, hj, ht]
    · rw [inRange_iff (by rw [hwin]; omega_only [hB, h0, e0]), hwin, e] at hx
      omega_only [hx, oK, hK, hB, h0, hj, ht]
  · rw [← hA.cont i hi]
    refine (hf1.trans hafr2).word fun j hj hx => ?_
    rw [← add_ofNat_add] at hx
    obtain ⟨n1, -, n3, -⟩ := pBlk hpre hA.full (i := 8 * i + j) (by omega_only [hi, hj])
    rcases hx with hx | hx | hx | hx
    · have := iK1 _ hx
      exact n1 (by rw [inK_iff hpre]; omega_only [this, hK, hB, h0])
    · exact pP _ (by omega_only [hi, hj]) hx
    · exact n3 hx
    · rw [inRange_iff (by rw [hwin]; omega_only [hB, h0, e0]), hwin] at hx
      exact n1 (by rw [inK_iff hpre]; omega_only [hx, hK, hB, h0])
  · have hqp : q ≠ p := fun he => by
      have := hpm q (by rw [he, inRange_iff hA.pN]; omega)
      rw [this] at hq
      exact absurd hq (by decide)
    rw [hother2 q hqp, hlv1, hA.lv q (hk02 q hq), hA.full.lv q hq]

/-- **The pops and the return.** -/
theorem ivRet {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {P : BitVec 64} {d2 : MachineData}
    {st2 : MachineState} (hA : AtL k m P d2 st2) : Eventually (stepX) (Ret m) st2 := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have hB := g.hB
  have h0 := g.h0
  have e0 := g.e0
  have b16 := g.b16
  have oK := hpre.oK
  have oG := hpre.oG
  have oN := hpre.oNw
  have ck := hpre.comp.k
  have cn := hpre.comp.nw
  have cO := hpre.cO
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at oK oG ck cO
  unfold NoWrap at oN cn b0
  have hk2 := hA.cf.kept
  have cf2 := hA.cf
  have hsp2' := hA.rsp
  have hpc2 := hA.ip
  obtain ⟨fM2, fN, -⟩ := Pre.fr0 hpre hk2
  -- `w239`
  have oM2 : Mapped st2.data.dmem (outOf m) 228 := hpre.oMap.of_kept hk2
  have cM2 : Mapped st2.data.dmem (compOf m) 104 := hpre.comp.map.of_kept hk2
  let E2 := Env.ofMachine st2.data [(B G m, 464), (outOf m, 228), (compOf m, 104)] (fun _ => 0) 0
  have hwf2 : E2.WF := by env_with [⟨fM2, fN⟩, ⟨oM2, hpre.oNw⟩, ⟨cM2, hpre.comp.nw⟩] [hK, hB, h0, oK, ck, cO]
  have ld2 : ∀ o, o + 8 ≤ 464 → E2.load 0 o 8 = _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl fM2 ho
  have w2 : ∀ w ∈ ws2 m P, _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 w.1) = w.2 := cf2.words
  have hm2 : Match E2 SE st2.data := by
    match_with using [SE] [hsp2'] [b16]
    · show E2.load 0 72 8 = _
      rw [ld2 72 (by decide), w2 _ (ws2_72 m P), Env.base_eq (b := outOf m) (n := 228) rfl]
      exact (BitVec.add_zero _).symm
    · show E2.load 0 120 8 = _
      rw [ld2 120 (by decide), w2 _ (ws2_120 m P), Env.base_eq (b := compOf m) (n := 104) rfl]
      exact (BitVec.add_zero _).symm
  ok_split w239_ok with f1 f2 f3 f4 f5 f6 f7 f8 f9
  refine walk_then hp w239' hwf2 ⟨trivial, trivial⟩ hpc2 hm2 ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ ?_, trivial⟩
  have hf3 := frR hm3 hwf2 f8 (r := 1) rfl rfl
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf2
  have iO3 : ∀ q : BitVec 64, (∃ p ∈ [((1 : Nat), (0 : Nat), (128 : Nat)), (1, 224, 228)],
      (outOf m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (outOf m).toNat + p.2.2) →
      ((outOf m).toNat ≤ q.toNat ∧ q.toNat < (outOf m).toNat + 128) ∨
        ((outOf m).toNat + 224 ≤ q.toNat ∧ q.toNat < (outOf m).toNat + 228) := fun q ⟨w, hw, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .inl ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩
    · exact .inr ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩
  have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun i hi hx => by
    have := iO3 _ hx
    rw [toNat_add_ofNat _ _ (by omega_only [b0, hi])] at this
    omega_only [this, oG, hi]
  have hw3 : ∀ o, o + 8 ≤ 228 → _root_.X86.word st3.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym w239.S0.mem 1 o 8).eval E2 := fun o ho => hm3.word hwf2 (r := 1) (sz := 228) (by rw [f9]; rfl) rfl ho
  -- every byte outside the writes
  have hfr : SameOutside m.dmem st3.data.dmem (fun q => InRange (outOf m) 160 q ∨
      InRange (outOf m + BitVec.ofNat 64 224) 4 q ∨ InRange (K m) (stack + 1800) q ∨ InRange base size q ∨
        m.dmem.get? q = none) := by
    refine (hA.fr.trans hf3).mono fun q hq => ?_
    rcases hq with (hq | hq | hq | hq) | hq
    · refine .inl ?_
      have hO := toNat_add_ofNat (outOf m) 128 (by omega_only [oN])
      rw [inRange_iff (by omega_only [hO, oN]), hO] at hq
      rw [inRange_iff (by omega_only [oN])]
      omega_only [hq]
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
    · rcases iO3 q hq with hq | hq
      · exact .inl (by rw [inRange_iff (by omega_only [oN])]; omega_only [hq])
      · refine .inr (.inl ?_)
        have hO := toNat_add_ofNat (outOf m) 224 (by omega_only [oN])
        rw [inRange_iff (by omega_only [hO, oN]), hO]
        omega_only [hq]
  have hcomp : ∀ o, o + 8 ≤ 104 → _root_.X86.word st2.data.dmem (compOf m + BitVec.ofNat 64 o) =
      _root_.X86.word m.dmem (compOf m + BitVec.ofNat 64 o) := fun o ho =>
    hA.fr.word fun j hj hx => by
      rw [← add_ofNat_add] at hx
      rcases hx with hx | hx
      · have hO := toNat_add_ofNat (outOf m) 128 (by omega_only [oN])
        have e1 := toNat_add_ofNat (compOf m) (o + j) (by omega_only [cn, ho, hj])
        rw [inRange_iff (by omega_only [hO, oN]), hO, e1] at hx
        omega_only [hx, cO, ho, hj]
      · exact src_notX hpre hpre.comp (i := o + j) (by omega) hx
  -- `P`'s block and the IV through the walk
  have hPw : ∀ i < 16 * nOf m, _root_.X86.word st3.data.dmem (P + BitVec.ofNat 64 (8 * i)) = (stk m).getD i 0 :=
    fun i hi => by
      rw [← hA.cont i hi]
      refine hf3.word fun j hj hx => ?_
      rw [← add_ofNat_add] at hx
      obtain ⟨-, n2, -, -⟩ := pBlk hpre hA.full (i := 8 * i + j) (by omega_only [hi, hj])
      rcases iO3 _ hx with hx | hx <;>
        exact n2 (by rw [inRange_iff hpre.oNw]; omega_only [hx])
  have hIv : ∀ j < 4, _root_.X86.word st3.data.dmem (outOf m + BitVec.ofNat 64 (128 + 8 * j)) =
      (lane (iv m) j).toBitVec := fun j hj => by
    rw [← hA.ivw j hj]
    refine hf3.word fun t ht hx => ?_
    rw [← add_ofNat_add] at hx
    have e : (outOf m + BitVec.ofNat 64 (128 + 8 * j + t)).toNat = (outOf m).toNat + (128 + 8 * j + t) :=
      toNat_add_ofNat _ _ (by omega_only [oN, hj, ht])
    rcases iO3 _ hx with hx | hx <;> rw [e] at hx <;> omega_only [hx, hj, ht]
  have hstP : stP m st3.data = P := by
    unfold stP
    rw [hw3 112 (by decide), f5]
    show E2.load 0 264 8 = P
    rw [ld2 264 (by decide)]
    exact w2 _ (ws2_264 m P)
  refine ⟨exit_ret (r := 0) rfl fM2 (o := 456) (by decide) (w2 (456, _root_.X86.word m.dmem (rspOf m))
    (ws2_push (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))) hpc3,
    exit_rsp hm3 rfl f1 (k := 464) ?_, ?_⟩
  · show rspOf m - BitVec.ofNat 64 456 + BitVec.ofNat 64 464 = rspOf m + 8#64
    apply BitVec.eq_of_toNat_eq
    have := (rspOf m).isLt
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega_only [this]
  unfold Post
  rw [hstP]
  refine ⟨fun j hj => ?_, ?_, ?_, hA.full.p0, ⟨hA.full.fresh.1, hA.full.fresh.2.1,
    hA.pPM.of_kept hk3, hA.full.fresh.2.2.2⟩, ?_, hPw, hIv, ?_,
    fun q hq => ?_, hfr, ?_⟩
  · rw [hw3 (8 * j) (by omega), beq_iff_eq.mp (List.all_eq_true.mp f3 j (List.mem_range.mpr hj))]
    show E2.load 2 (8 * j) 8 = _
    rw [load_eq (r := 2) rfl cM2 (by omega), hcomp (8 * j) (by omega)]
  · rw [hw3 104 (by decide), f4]
    show E2.load 0 256 8 = _
    rw [ld2 256 (by decide)]
    exact w2 (256, BitVec.ofNat 64 (16 * nOf m)) (ws2_256 m P)
  · rw [hw3 120 (by decide), f6]
    show E2.load 0 272 8 = _
    rw [ld2 272 (by decide)]
    exact w2 (272, BitVec.ofNat 64 (16 * nOf m)) (ws2_272 m P)
  · rw [hlv3]
    exact hA.lvP
  · rw [wordN_match hm3 hwf2 (r := 1) (o := 224) (n := 4) (by rw [f9]; rfl) rfl (by decide) (by decide), f7]
    rfl
  · rw [hlv3]
    exact hA.lv q hq
  · refine ⟨exit_saved hm3 rfl fM2 f2 (fun w hw => ?_) (fun q hq hnq => ?_), hk2.trans hk3, hm3.df.trans cf2.df⟩
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, w2 (408, reg m .rbx) (ws2_push (by simp [pushW]))⟩
      · exact ⟨by decide, w2 (416, reg m .r12) (ws2_push (by simp [pushW]))⟩
      · exact ⟨by decide, w2 (424, reg m .r13) (ws2_push (by simp [pushW]))⟩
      · exact ⟨by decide, w2 (432, reg m .r14) (ws2_push (by simp [pushW]))⟩
      · exact ⟨by decide, w2 (440, reg m .r15) (ws2_push (by simp [pushW]))⟩
      · exact ⟨by decide, w2 (448, reg m .rbp) (ws2_push (by simp [pushW]))⟩
    · exfalso
      have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pops] at hnq

/-- **The end**: `free`, the pops and the return. -/
theorem ivEnd {k : Nat} (hp : Placed code k) (hlibc : Alloc.Libc) {m : MachineData} (hpre : Pre m) {P : BitVec 64}
    {d2 : MachineData} {p cw : BitVec 64} {st : MachineState} (hA : AtE k m P d2 p cw st) :
    Eventually (stepX) (Ret m) st :=
  Eventually.bind (ivFree hp hlibc hpre hA) fun _ h => ivRet hp hpre h

end

end

end X86.Pilot.IsaFrom
