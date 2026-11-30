module

public import X86.Pilot.IsaFromIvEntry

/-!
# `Program::from`: from `malloc(9)` to the IV loop's head

`toIv`: the call `malloc(9)` (libc's, nonnull), the walk writing the tag and the vector, the IV loop's head at word 0.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Code.F.From

@[expose] public section

section
variable [AllocModel] [XHost]

/-- Back from `malloc(9)`: the block `p` and what the call kept. -/
structure AtB (k : Nat) (m : MachineData) (P : BitVec 64) (d : MachineData) (p : BitVec 64) (st : MachineState) :
    Prop where
  ip : st.pc = Host.addrOf (k + 203)
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 16
  rax : reg st.data .rax = p
  rbx : reg st.data .rbx = BitVec.ofNat 64 9
  r14 : reg st.data .r14 = P
  r15 : reg st.data .r15 = BitVec.ofNat 64 (16 * nOf m)
  p0 : p ≠ 0
  fresh : Fresh d.dmem st.data.dmem p 9
  lv : live st.data.dmem p = some 9
  lvk : ∀ q, (d.dmem.get? q).isSome → live st.data.dmem q = live d.dmem q
  kept : Kept d.dmem st.data.dmem
  df : st.data.df = d.df
  fr : SameOutside d.dmem st.data.dmem (fun q => InRange p 9 q ∨ InRange base size q ∨
    ((B G m).toNat + 8 ≤ q.toNat + stack ∧ q.toNat < (B G m).toNat + 8))

/-- **`malloc(9)`**. -/
theorem toB {k : Nat} (hml : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
    {m : MachineData} (hpre : Pre m) {P : BitVec 64} {st : MachineState} (hA : AtM k m P st) :
    Eventually (stepX) (fun st' => ∃ p, AtB k m P st.data p st') st := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have hB := g.hB
  have h0 := g.h0
  have kg := hpre.kG
  unfold Apart at kg
  have hM := hA.mid
  have hk := hM.cf.kept
  have hsp : (rspOf st.data).toNat = (B G m).toNat + 8 := by rw [hA.rsp, bo hpre (by decide)]
  have hwin : (win st.data).toNat = (B G m).toNat + 8 - stack := by
    unfold win
    rw [toNat_below (by omega_only [hsp, hB, h0]), hsp]
  obtain ⟨wm, wn⟩ := part_ok hpre.kMap hpre.kNw hk (b := win st.data) (n := stack + 8)
    (by omega_only [hwin, hK, hB, h0]) (by omega_only [hwin, hK, hB, h0])
  have hBase : MallocPre st.data :=
    ⟨by omega_only [hsp, hB, h0], wm, wn, by unfold Apart; omega_only [hwin, hK, hB, h0, kg],
      hM.cf.df.trans hpre.df⟩
  refine call_leaf (env := Env.ofMachine st.data [] (fun _ => 0) 0) ⟨hA.ip, hA.ret⟩ hml hBase
    fun st1 hpc1 hsp1 hQ => .done _ ⟨reg st1.data .rax, ?_⟩
  obtain ⟨⟨-, hok, hsv⟩, hnz⟩ := hQ
  obtain ⟨hF, -, hadd, hfr⟩ := hok hnz
  have h9 : (reg st.data .rdi).toNat = 9 := by rw [hA.rdi]; rfl
  rw [h9] at hF hadd hfr
  have hwn := wn.mono (Nat.le_add_right stack 8)
  refine ⟨hpc1, by rw [hsp1, hA.rsp, BitVec.add_assoc]; rfl, rfl, (hsv.1 .rbx rfl).trans hA.rbx,
    (hsv.1 .r14 rfl).trans hA.r14, (hsv.1 .r15 rfl).trans hA.r15, hnz, hF, hadd.1, fun q hq => hadd.2 q fun he => ?_,
    hsv.2.1, hsv.2.2, hfr.mono fun q hq => ?_⟩
  · rw [he] at hq
    have := hF.2.1 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this] at hq
    exact absurd hq (by decide)
  · rcases hq with hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · rw [inRange_iff hwn] at hq
      exact .inr (.inr ⟨by omega_only [hq, hwin, hB, h0], by omega_only [hq, hwin, hB, h0]⟩)

/-- **Back from `malloc(9)`, the IV loop's head** at word 0. -/
theorem fromB {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {P : BitVec 64} {d : MachineData}
    (hM : M1 m P (curF m (nOf m) 0) d) {p : BitVec 64} {st : MachineState} (hA : AtB k m P d p st) :
    Eventually (stepX) (AtV k m P d 0) st := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hB := g.hB
  have h0 := g.h0
  have b16 := g.b16
  obtain ⟨pnw, pfr, pmap, pg⟩ := hA.fresh
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := Pre.fr0 hpre (hk.trans hA.kept)
  obtain ⟨fM0, -, -⟩ := Pre.fr0 hpre hk
  have hap : Apart (B G m) 464 p 9 := (fresh_apart pfr pnw fM0 (by decide) (by decide)).symm
  let E := Env.ofMachine st.data [(B G m, 464), (p, 9)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨pmap, pnw⟩, trivial⟩ (List.pairwise_pair.mpr hap)
  have hm : Match E S203 st.data := by
    match_with using [S203] [hA.rsp] [b16]
    show st.data.regs.get64 .rax = p + BitVec.ofInt 64 0
    rw [show st.data.regs.get64 .rax = p from hA.rax, BitVec.ofInt_ofNat, BitVec.add_zero]
  ok_split w203_ok with q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 qw qr
  refine walk_then hp w203' hwf ⟨trivial, trivial, trivial⟩ hA.ip hm
    ⟨fun st0 ⟨_, hc0, _⟩ => ?_, fun st2 ⟨hm2, _, hpc2⟩ => .done _ ?_, trivial⟩
  · exfalso
    have h := hc0.1
    simp only [zC, SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, beq_iff_eq,
      BitVec.and_self] at h
    exact hA.p0 (hA.rax.symm.trans h)
  have fN' := fN
  have ap := hap
  have fG' := fG
  have pn := pnw
  unfold NoWrap at fN' pn
  unfold Apart at ap fG'
  have hfw := hm2.sameOutside_within hwf qw
  have hfw' : SameOutside st.data.dmem st2.data.dmem (fun q => ((B G m).toNat + 64 ≤ q.toNat ∧
      q.toNat < (B G m).toNat + 72) ∨ ((B G m).toNat + 280 ≤ q.toNat ∧ q.toNat < (B G m).toNat + 304) ∨
      (p.toNat ≤ q.toNat ∧ q.toNat < p.toNat + 9)) := hfw.mono fun q ⟨w, hw, b, sz, hb, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · simp at hb
      obtain ⟨rfl, -⟩ := hb
      exact .inl ⟨by omega_only [h1], by omega_only [h2]⟩
    · simp at hb
      obtain ⟨rfl, -⟩ := hb
      exact .inr (.inl ⟨by omega_only [h1], by omega_only [h2]⟩)
    · simp at hb
      obtain ⟨rfl, -⟩ := hb
      exact .inr (.inr ⟨by omega_only [h1], by omega_only [h2]⟩)
  have hk2 : Kept st.data.dmem st2.data.dmem := hm2.kept hwf
  have b0 := base_nw (self := ‹AllocModel›)
  have b0' := b0
  unfold NoWrap at b0'
  have hkw : ∀ o, 72 ≤ o → o + 8 ≤ 464 → (o + 8 ≤ 280 ∨ 304 ≤ o) →
      _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 o) =
        _root_.X86.word d.dmem (B G m + BitVec.ofNat 64 o) := fun o h1 h2 h3 => by
    refine (keepW hfw' (by omega_only [fN', h2]) fun q hq => ?_).trans
      (keepW hA.fr (by omega_only [fN', h2]) fun q hq => ?_)
    · rcases hq with hq | hq | hq <;> omega_only [hq, h1, h2, h3, ap]
    · rcases hq with hq | hq | hq
      · rw [inRange_iff pnw] at hq
        omega_only [hq, ap, h1, h2]
      · rw [inRange_iff b0] at hq
        omega_only [hq, fG', h1, h2]
      · omega_only [hq, h1]
  have hw0 : ∀ o, o + 8 ≤ 464 → _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 o) =
      (loadSym w203.S1.mem 0 o 8).eval E := fun o ho => hm2.word hwf (r := 0) (sz := 464) (by rw [qr]; rfl) rfl ho
  have rbx1 : E.regs .rbx = BitVec.ofNat 64 9 := hA.rbx
  have w280 : _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 280) = BitVec.ofNat 64 9 := by
    rw [hw0 280 (by decide), q8]; exact rbx1
  have w288 : _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 288) = p := by
    rw [hw0 288 (by decide), q9]; exact hA.rax
  have w296 : _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 296) = BitVec.ofNat 64 9 := by
    rw [hw0 296 (by decide), q10]; exact rbx1
  have h72 : _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 72) = outOf m := by
    refine (keepW hA.fr (by omega_only [fN']) fun q hq => ?_).trans (hM.cf.words (72, outOf m)
      (List.mem_append_left _ (List.mem_append_right _ (.head _))))
    rcases hq with hq | hq | hq
    · rw [inRange_iff pnw] at hq
      omega_only [hq, ap]
    · rw [inRange_iff b0] at hq
      omega_only [hq, fG']
    · omega_only [hq]
  have w64 : _root_.X86.word st2.data.dmem (B G m + BitVec.ofNat 64 64) = outOf m + BitVec.ofNat 64 128 := by
    rw [hw0 64 (by decide), q11]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 128) (E.load 0 72 8) = _
    rw [load_eq (r := 0) rfl fM (by decide), h72]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact BitVec.add_comm _ _
  have hlv2 : ∀ q, live st2.data.dmem q = live st.data.dmem q := MallocKit.live_eq hfw' fun i hi hx => by
    have hb : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [b0', hi])
    rw [hb] at hx
    have pg' := pg
    unfold Apart at pg'
    rcases hx with hx | hx | hx <;> omega_only [hx, fG', pg', hi]
  have hn := hpre.nLe
  refine ⟨hpc2, ?_, (reg_of hm2 q6).trans (eval_ptr rfl 16), reg_of hm2 q1, (reg_of hm2 q2).trans (eval_ptr rfl 144),
    (reg_of hm2 q3).trans (eval_ptr rfl 280), (reg_of hm2 q4).trans (eval_ptr rfl 152),
    (reg_all hm2 q7 (q := .r14) (by simp)).trans hA.r14, ?_, hM,
    ⟨⟨ivWords hM hkw w64, hm2.df.trans hA.df, hA.kept.trans hk2⟩,
      ivVec hpre hM (hA.kept.trans hk2) hA.p0 pfr pnw (pmap.of_kept hk2) pg (by rw [hlv2]; exact hA.lv) w280 w288
        w296 (ivBytes hm2 hwf rfl),
      ivFr hpre pfr ((hA.fr.trans hfw').mono fun q hq => ?_)⟩,
    fun q hq => (hlv2 q).trans (hA.lvk q hq)⟩
  · obtain ⟨e, he⟩ := hpre.pow2
    have : 0 < nOf m := by rw [he]; exact Nat.two_pow_pos e
    omega_only [this]
  · refine (reg_of hm2 q5).trans ?_
    show BinOp.apply .shl .W64 (E.regs .r15) (BitVec.ofNat 64 3) = _
    rw [show E.regs .r15 = BitVec.ofNat 64 (16 * nOf m) from hA.r15]
    exact shl3 _
  · rcases hq with (hq | hq | hq) | hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr ⟨hq.1, by omega_only [hq.2]⟩)
    · exact .inr (.inr ⟨by omega_only [hq.1], by omega_only [hq.2]⟩)
    · exact .inr (.inr ⟨by omega_only [hq.1], by omega_only [hq.2]⟩)
    · exact .inl (by rw [inRange_iff pnw]; exact hq)

end

end

end X86.Pilot.IsaFrom
