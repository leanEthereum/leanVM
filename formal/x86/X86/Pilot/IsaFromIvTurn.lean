module

public import X86.Pilot.IsaFromIvHead
public import X86.Pilot.SdVec

/-!
# `Program::from`: an IV turn's call

From the IV loop's head at word `w` (`AtV`): `stacked[w]` copied into the frame, `spec_extend` (through `PostLv`) of its
eight bytes, back at 226 (`AtR`) with the vector holding the first `w + 1` words' bytes. `Mid.walk0`: `Mid` through a
walk writing region 0 below the vector's header, off the caller's words.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Code.F.From
open X86.Pilot.Sd (vecOk_keep extCallLv)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **`Mid` through a walk** writing region 0 from 8 to the vector's header, off the caller's words. -/
theorem Mid.walk0 {m d2 d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} {bs : List UInt8} (hpre : Pre m)
    (hfull : M1 m P cur d2) (hM : Mid G (ws2 m P) (vm m d2) bs d) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d R vars ret) S st.data) (hwf : (Env.ofMachine d R vars ret).WF)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hr : R[0]? = some (B G m, 464))
    (hl : lim.all (fun p => p.1 == 0 && decide (8 ≤ p.2.1) && decide (p.2.2 ≤ 280)) = true)
    (hav : wordsAvoid (ws2 m P) 0 464 lim = true) : Mid G (ws2 m P) (vm m d2) bs st.data := by
  have hl0 : lim.all (fun p => p.1 == 0) = true := List.all_eq_true.mpr fun p hp => by
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true] at this
    exact this.1.1
  have hf := frR hm hwf hw hr hl0
  have hk := hm.kept hwf
  have g := geo hpre.sp hpre.al hpre.kNw
  have hB := g.hB
  have h0 := g.h0
  have e0 := g.e0
  have hW := wcN (d := d2) hpre
  obtain ⟨fM, fN, fG⟩ := Pre.fr0 hpre hfull.cf.kept
  have fG' := fG
  have fN' := fN
  unfold Apart at fG'
  unfold NoWrap at fN'
  have b0 := base_nw (self := ‹AllocModel›)
  have hX : ∀ q : BitVec 64,
      (∃ p ∈ lim, (B G m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (B G m).toNat + p.2.2) →
      InRange (Wc G (vm m d2)) (stack + G.c + 256) q ∧ ((vm m d2).dmem.get? q).isSome ∧
        ¬InRange (V G (vm m d2)) 24 q ∧ ¬InRange base size q := fun q ⟨p, hp, h1, h2⟩ => by
    have := List.all_eq_true.mp hl p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨-, l1⟩, l2⟩ := this
    have hq : q = B G m + BitVec.ofNat 64 (q.toNat - (B G m).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [bo hpre (by omega_only [h1, h2, l2])]
      omega_only [h1]
    refine ⟨?_, ?_, fun hv => ?_, fun hg => ?_⟩
    · rw [inRange_iff (by omega_only [hW, h0, e0, G_c])]
      omega_only [h1, h2, l1, l2, hW, hB, h0, G_c]
    · rw [hq]
      exact fM _ (by omega_only [h1, h2, l2])
    · rw [show V G (vm m d2) = B G m + BitVec.ofNat 64 280 from rfl,
        inRange_iff (by rw [bo hpre (by decide)]; omega_only [fN']), bo hpre (by decide)] at hv
      omega_only [hv, h2, l2]
    · rw [inRange_iff b0] at hg
      omega_only [hg, h1, h2, l2, fG']
  exact ⟨hM.cf.walk hm hwf hw hr hav fun q hq hne => absurd (beq_iff_eq.mp (List.all_eq_true.mp hl0 q hq)) hne,
    vecOk_keep hM.vec hf hk fun q hq => (hX q hq).2,
    (hM.fr.trans hf).mono fun q hq => hq.elim id fun hq => .inl (hX q hq).1⟩

/-- `ByteVecKit`'s window is inside the stack. -/
theorem wc_inK {m d : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (Wc G (vm m d)) (stack + G.c + 256) q) :
    InRange (K m) (stack + 1800) q := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have h0 := g.h0
  have e0 := g.e0
  have hW := wcN (d := d) hpre
  rw [inRange_iff (by omega_only [hW, h0, e0, G_c])] at h
  rw [inK_iff hpre]
  omega_only [h, hW, hK, h0, G_c]

/-- **Back from an IV turn's `spec_extend`** (226): the vector holding the first `w + 1` words' bytes. -/
structure AtR (k : Nat) (m : MachineData) (P : BitVec 64) (d2 : MachineData) (w : Nat) (st : MachineState) :
    Prop where
  ip : st.pc = Host.addrOf (k + 226)
  lt : w < 16 * nOf m
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 16
  rbx : reg st.data .rbx = BitVec.ofNat 64 (8 * w)
  rbp : reg st.data .rbp = B G m + BitVec.ofNat 64 144
  r12 : reg st.data .r12 = B G m + BitVec.ofNat 64 280
  r13 : reg st.data .r13 = B G m + BitVec.ofNat 64 152
  r14 : reg st.data .r14 = P
  r15 : reg st.data .r15 = BitVec.ofNat 64 (128 * nOf m)
  full : M1 m P (curF m (nOf m) 0) d2
  mid : Mid G (ws2 m P) (vm m d2) (ivB m (w + 1)) st.data
  lv : ∀ q, (d2.dmem.get? q).isSome → live st.data.dmem q = live d2.dmem q

omit [AllocModel] in
/-- The IV's bytes one word on. -/
theorem ivB_succ (m : MachineData) {w : Nat} (hw : w < 16 * nOf m) :
    ivB m (w + 1) = ivB m w ++ le8 (stv m.dmem (gpD m.dmem) (progP m) (nOf m) w) := by
  unfold ivB stk stackedL
  rw [List.take_add_one, List.flatMap_append, List.append_assoc]
  congr 2
  rw [List.getElem?_map, List.getElem?_range hw]
  simp

omit [AllocModel] in
theorem ivB_len (m : MachineData) (w : Nat) : (ivB m w).length ≤ 9 + 8 * w := by
  unfold ivB
  rw [List.length_append, show tagB.length = 9 from rfl, List.length_flatMap]
  have h : ∀ l : List (BitVec 64), (l.map fun x => (le8 x).length).sum = 8 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      simp only [le8, List.length_map, List.length_range]
      omega
  rw [h, List.length_take]
  have := Nat.min_le_left w (stk m).length
  omega

/-- **An IV turn's call.** -/
theorem ivCall {k : Nat} (hp : Placed code k) (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.PostLv)
    {m : MachineData} (hpre : Pre m) {P : BitVec 64} {d2 : MachineData} {w : Nat} {st : MachineState}
    (hA : AtV k m P d2 w st) : Eventually (stepX) (AtR k m P d2 w) st := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hB := g.hB
  have h0 := g.h0
  have b16 := g.b16
  have hlt := hA.lt
  have hfull := hA.full
  obtain ⟨fnw, ffr, fmap, fg⟩ := hfull.fresh
  have pn := fnw
  unfold NoWrap at pn
  have hkd := hA.mid.cf.kept
  obtain ⟨fM, fN, -⟩ := Pre.fr0 hpre (hfull.cf.kept.trans hkd)
  obtain ⟨fM0, -, -⟩ := Pre.fr0 hpre (Kept.refl m.dmem)
  have aM : Mapped st.data.dmem (P + BitVec.ofNat 64 (8 * w)) 8 := (fmap.shift (by omega_only [hlt])).of_kept hkd
  have aN : NoWrap (P + BitVec.ofNat 64 (8 * w)) 8 := by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega_only [pn, hlt])]
    omega_only [pn, hlt]
  have aF : ∀ i < 8, m.dmem.get? (P + BitVec.ofNat 64 (8 * w) + BitVec.ofNat 64 i) = none := fun i hi => by
    rw [← add_ofNat_add]
    exact ffr _ (by omega_only [hi, hlt])
  have hap : Apart (B G m) 464 (P + BitVec.ofNat 64 (8 * w)) 8 :=
    (fresh_apart aF aN fM0 (by decide) (by decide)).symm
  let E := Env.ofMachine st.data [(B G m, 464), (P + BitVec.ofNat 64 (8 * w), 8)] (fun _ => 0)
    (Host.addrOf (k + 226)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨aM, aN⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm : Match E S219 st.data := by
    match_with using [S219] [hA.rsp] [b16]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (st.data.regs.get64 .rbx) =
      (P + BitVec.ofNat 64 (8 * w)) + BitVec.ofInt 64 0
    rw [show st.data.regs.get64 .r14 = P from hA.r14, show st.data.regs.get64 .rbx = _ from hA.rbx]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat, BitVec.add_zero]
  ok_split w219_ok with q1 q2 q3 q4 q5 q6 qw qr
  refine walk_then hp w219' hwf ⟨rfl, trivial⟩ hA.ip hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hM1 : Mid G (ws2 m P) (vm m d2) (ivB m w) st1.data :=
    Mid.walk0 hpre hfull hA.mid hm1 hwf qw rfl (by decide) (by simp [wordsAvoid, ws2, pushW, hdrW])
  -- The word.
  have hwd : _root_.X86.word st1.data.dmem (B G m + BitVec.ofNat 64 144) =
      stv m.dmem (gpD m.dmem) (progP m) (nOf m) w := by
    rw [hm1.word hwf (r := 0) (sz := 464) (by rw [qr]; rfl) rfl (by decide), q6,
      show (Sym.load 1 0 8).eval E = E.load 1 0 8 from rfl, load_eq (r := 1) rfl aM (by decide), BitVec.add_zero]
    rw [hA.mid.fr.word fun j hj hx => ?_, show (vm m d2).dmem = d2.dmem from rfl, hfull.cont w hlt]
    · unfold curF
      simp only [show w % nOf m < nOf m from Nat.mod_lt _ (by omega_only [hlt]), true_or, ↓reduceIte]
    · rcases hx with hx | hx | hx
      · have := inK_data hpre (wc_inK hpre hx)
        rw [← add_ofNat_add, ffr _ (by omega_only [hj, hlt])] at this
        exact absurd this (by decide)
      · have fg' := fg
        have b0 := base_nw (self := ‹AllocModel›)
        unfold Apart at fg'
        rw [inRange_iff b0, ← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [pn, hj, hlt])] at hx
        omega_only [hx, fg', hj, hlt]
      · have := fmap (8 * w + j) (by omega_only [hj, hlt])
        rw [← add_ofNat_add] at hx
        rw [show d2.dmem = (vm m d2).dmem from rfl, hx] at this
        exact absurd this (by decide)
  -- `spec_extend`.
  have hW := wcN (d := d2) hpre
  obtain ⟨gM, gN, gG⟩ := Pre.fr0 hpre hfull.cf.kept
  have gN' := gN
  have gG' := gG
  unfold NoWrap at gN'
  unfold Apart at gG'
  have hn := hpre.nLe
  have hl := ivB_len m w
  have hsp1 : rspOf st1.data = B G (vm m d2) + BitVec.ofNat 64 8 := (reg_of hm1 q4).trans (eval_ptr rfl 8)
  have hdi : reg st1.data .rdi = V G (vm m d2) := (reg_of hm1 q1).trans hA.r12
  have hsi : reg st1.data .rsi = B G m + BitVec.ofNat 64 144 := (reg_of hm1 q2).trans hA.rbp
  have hdx : reg st1.data .rdx = B G m + BitVec.ofNat 64 144 + BitVec.ofNat 64 8 :=
    (reg_of hm1 q3).trans (hA.r13.trans (add_ofNat_add (B G m) 144 8))
  have hkr : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data q = reg st.data q :=
    fun q hq => reg_all hm1 q5 hq
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq (frR hm1 hwf qw (r := 0) rfl
    (by decide)) fun i hi hx => by
      obtain ⟨p, hp, h1, h2⟩ := hx
      have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      have fG' := (Pre.fr0 hpre (Kept.refl m.dmem)).2.2
      unfold Apart at fG'
      rw [toNat_add_ofNat _ _ (by omega_only [b0, hi])] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at h1 h2 <;> omega_only [h1, h2, fG', hi]
  refine extCallLv (G := G) (ws := ws2 m P) (winV hpre hfull) (WsOk.of_check rfl) hse hpc1 hM1 hsp1 hdi hsi hdx
    (by decide) (gM.shift (by decide)) (gN.shift (by decide) (by decide))
    (by unfold Apart; rw [bo hpre (by decide), hW]; omega_only [hB, h0])
    (by unfold Apart; rw [bo hpre (by decide), show V G (vm m d2) = B G m + BitVec.ofNat 64 280 from rfl,
      bo hpre (by decide)]; omega_only [])
    (by unfold Apart; rw [bo hpre (by decide)]; omega_only [gG'])
    (by omega_only [hl, hlt, hn]) fun st2 hpc2 hsp2 hM2 hcs hpost => .done _ ?_
  have hb : bytesOf st1.data.dmem (B G m + BitVec.ofNat 64 144) 8 =
      le8 (stv m.dmem (gpD m.dmem) (progP m) (nOf m) w) := by
    rw [bytes8 ((fM.shift (o := 144) (by decide)).of_kept (hm1.kept hwf)), hwd]
  rw [hb, ← ivB_succ m hlt] at hM2
  refine ⟨hpc2, hlt, hsp2, ?_, ?_, ?_, ?_, ?_, ?_, hfull, hM2, fun q hq => ?_⟩
  · exact (hcs .rbx rfl).trans ((hkr .rbx (by simp)).trans hA.rbx)
  · exact (hcs .rbp rfl).trans ((hkr .rbp (by simp)).trans hA.rbp)
  · exact (hcs .r12 rfl).trans ((hkr .r12 (by simp)).trans hA.r12)
  · exact (hcs .r13 rfl).trans ((hkr .r13 (by simp)).trans hA.r13)
  · exact (hcs .r14 rfl).trans ((hkr .r14 (by simp)).trans hA.r14)
  · exact (hcs .r15 rfl).trans ((hkr .r15 (by simp)).trans hA.r15)
  · have hlk := hpost.2
    have hsel : SpecExtend.selfOf st1.data = V G (vm m d2) := hdi
    unfold SpecExtend.LiveK at hlk
    rw [hlk q (fun hc he => ?_) (fun he => ?_), hlv1, hA.lv q hq]
    · have hc' : capW st1.data.dmem (V G (vm m d2)) ≠ 0 := by
        unfold SpecExtend.capOf at hc
        rwa [hsel] at hc
      have hfr := hM1.vec.fresh 0 (Nat.pos_of_ne_zero hc')
      rw [BitVec.add_zero, show ptrW st1.data.dmem (V G (vm m d2)) = SpecExtend.ptrOf st1.data from by
        unfold SpecExtend.ptrOf; rw [hsel], ← he, show (vm m d2).dmem = d2.dmem from rfl] at hfr
      rw [hfr] at hq
      exact absurd hq (by decide)
    · have hlen2 := hM2.vec.len
      have hle := hM2.vec.hdr.lenle
      have hpos : 0 < (ivB m (w + 1)).length := by
        unfold ivB
        simp [tagB]
      have hfr := hM2.vec.fresh 0 (Nat.lt_of_lt_of_le (hlen2 ▸ hpos) hle)
      rw [BitVec.add_zero, show ptrW st2.data.dmem (V G (vm m d2)) = ptrW st2.data.dmem (SpecExtend.selfOf st1.data)
        from by rw [hsel], ← he, show (vm m d2).dmem = d2.dmem from rfl] at hfr
      rw [hfr] at hq
      exact absurd hq (by decide)
end

end

end X86.Pilot.IsaFrom
