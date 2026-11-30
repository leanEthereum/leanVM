module

public import X86.Pilot.WhirCommitPDTXH2
public import X86.Pilot.WhirCommitPDTProgram2
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: level 0, to the tree's loop

`hLv`: from `N521`, `x521` writes level 0 (capacity and length `2^log_d`, the leaves' block) into the levels' block
and the levels' `Vec` (capacity 1, the block, length 1) at `G + 16` (the null block refuted), to `M538 1`. `xH`:
`XHOk` from `hMal` and `hLv`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **Level 0**: `x521`. -/
theorem hLv {SX k : Nat} (hp : Placed code k) (htop : Sd.TopOk) (hSX : 296 ≤ SX) {m : MachineData}
    (hpre : Pre SX m) {p r : BitVec 64} {st : MachineState} (hN : N521 SX k m p r st) :
    Eventually stepX (M538 SX k m 1) st := by
  have g := geo hpre (by omega)
  have hx := hN.xr
  have hk := hx.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hN.rsp.trans (G_B0 m)
  have hrb := hN.rb
  have rnw := hrb.nw
  unfold NoWrap at rnw
  have hro := blk_out hpre hrb (by decide)
  have cn := cwN hpre
  have hit := cn.it
  have hc0 := cn.c0
  let E := Env.ofMachine st.data [(B0 m, 1168), (r, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨hrb.map, hrb.nw⟩] [hBn', rnw, hro, hSX, g.hB, g.hW, g.sp, g.w0]
  have hm : Match E V2 st.data := by
    match_with using [V2] [hrsp] [hz0]
    · show st.data.regs.get64 .rax = _
      rw [hN.rax, Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have raxE : E.regs .rax = r := hN.rax
  ok_split WhirCommitPDTWalks.w521_ok with a1 a2 a3 a4 a5 k1 rax1 rbx1 rbp1 sp1 r121 r131 r151 m48 m40 m32 n16 n8 n0
    ww1 rg1
  wc_open hp x521 hwf hN.pc hm [] as st1 hm1 hc1 hpc1
  · -- a null block: refuted
    exfalso
    have h := hc1.1
    simp only [SBool.eval, Sym.eval, raxE] at h
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at h
    exact hrb.ne (by simpa using h)
  · -- level 0
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hsw := hm1.sameOutside_within hwf ww1
    have hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
        ((B0 m).toNat + 32 ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 56) ∨
          (r.toNat ≤ q.toNat ∧ q.toNat < r.toNat + 24) :=
      hsw.mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [show E.regions[0]? = some (B0 m, 1168) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, -⟩ := hb
          exact .inl ⟨h1, h2⟩
        · simp only [show E.regions[1]? = some (r, 24) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, -⟩ := hb
          exact .inr ⟨by omega, h2⟩
    have hlo := blk_out hpre hx.lb (by have := Nat.two_pow_pos (argsOf m).ld; omega)
    have hco := blk_out hpre hx.db (by omega)
    have lnw := hx.lb.nw
    have cnw := hx.db.nw
    have aL := hN.apL
    have aC := hN.apC
    unfold NoWrap at lnw cnw
    unfold Apart at aL aC
    have hX : ∀ x, (((B0 m).toNat + 32 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + 56) ∨
        (r.toNat ≤ x.toNat ∧ x.toNat < r.toNat + 24)) → Xf SX m x ∧ NotXR m p st.data.dmem x := fun x hx' => by
      rcases hx' with hx' | hx'
      · refine ⟨xf_of_fr hpre (by omega) (by omega) (by omega), fun o ho h => ?_, fun hi => ?_, fun hi => ?_⟩
        · simp only [xrW, List.mem_cons, List.not_mem_nil, or_false] at ho
          rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        · rw [inRange_iff hx.lb.nw] at hi
          omega_only [hi, hx', hlo, g.hB, g.hW, g.sp, hSX]
        · rw [inRange_iff hx.db.nw] at hi
          omega_only [hi, hx', hco, g.hB, g.hW, g.sp, hSX]
      · refine ⟨.inr (.inr ?_), fun o ho h => ?_, fun hi => ?_, fun hi => ?_⟩
        · have := hrb.fresh (x.toNat - r.toNat) (by omega)
          rwa [show r + BitVec.ofNat 64 (x.toNat - r.toNat) = x by
            apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
        · have := xrW_le ho
          omega_only [h, hx', hro, this, g.hB, g.hW, g.sp, hSX]
        · rw [inRange_iff hx.lb.nw] at hi
          omega
        · rw [inRange_iff hx.db.nw] at hi
          omega
    have hlvq : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf1 fun i hi hx' => by
      have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
      have hr := hrb.rg
      unfold Apart at hr
      rw [e] at hx'
      rcases hx' with hx' | hx'
      · omega_only [hx', hi, g.hB, g.hW, g.sp, g.w0, g.wG, hSX]
      · omega
    have hcf1 : CallFrame m (G m) (ws m) st1.data := hx.fx.cf.keep hf1 (fun w hw j hj hx' => by
        have ho : 1080 ≤ w.1 ∧ w.1 + 8 ≤ 1152 := by
          simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        have e := frame_word_nat hBn ho.2 hj
        rw [e] at hx'
        rcases hx' with hx' | hx'
        · omega
        · omega_only [hx', hro, ho, hj, g.hB, g.hW, g.sp, hSX]) hm1.df hk1
    have hx1 := hx.keep hpre (by omega) hcf1 hf1 hk1 (fun x _ => hlvq x) hX (rgOf hlvq hk1)
    have fK : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 32 ∨ 56 ≤ o + 16) →
        fw m st1.data.dmem o = fw m st.data.dmem o :=
      fun o h1 h2 => hf1.word fun j hj hx' => by
        have e := frame_word_nat hBn h1 hj
        rw [e] at hx'
        rcases hx' with hx' | hx'
        · omega
        · omega_only [hx', hro, h1, hj, g.hB, g.hW, g.sp, hSX]
    have hW0 : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym x521.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg1]; rfl) rfl ho
    have hW1 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (r + BitVec.ofNat 64 o) =
        (loadSym x521.S1.mem 1 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 1) (sz := 24) (by rw [rg1]; rfl) rfl ho
    have l200 : E.load 0 200 8 = BitVec.ofNat 64 (2 ^ (argsOf m).ld) :=
      (load_eq rfl hBm (by omega)).trans ((fwB m _ 184).symm.trans hx.ln)
    have f176 := fK 176 (by omega) (by omega)
    have f16 : fw m st1.data.dmem 16 = BitVec.ofNat 64 1 := by rw [fwB, hW0 32 (by omega), m32]; rfl
    have f24 : fw m st1.data.dmem 24 = r := by rw [fwB, hW0 40 (by omega), m40]; exact raxE
    have f32 : fw m st1.data.dmem 32 = BitVec.ofNat 64 1 := by rw [fwB, hW0 48 (by omega), m48]; rfl
    have w8 : word st1.data.dmem (r + BitVec.ofNat 64 (24 * 0 + 8)) = fw m st1.data.dmem 176 := by
      rw [hW1 8 (by omega), n8, f176]; exact hN.r13
    have lv0 : LevelAt (argsOf m) m.dmem st1.data.dmem r 0 := by
      refine ⟨?_, ?_, ?_, fun t ht j hj => ?_⟩
      · rw [show 24 * 0 = 0 from rfl, Nat.sub_zero, hW1 0 (by omega), n0]; exact l200
      · rw [show 24 * 0 + 16 = 16 from rfl, Nat.sub_zero, hW1 16 (by omega), n16]; exact l200
      · rw [show 24 * 0 + 8 = 0 + 8 from rfl, w8, Nat.sub_zero]; exact hx1.lb
      · rw [show 24 * 0 + 8 = 0 + 8 from rfl, w8]; rw [Nat.sub_zero] at ht; exact hx1.lv t ht j hj
    have lvA : ∀ t < 1, LevelAt (argsOf m) m.dmem st1.data.dmem (fw m st1.data.dmem 24) t := fun t ht => by
      obtain rfl : t = 0 := by omega
      rw [f24]; exact lv0
    have lp0 : ∀ t < 1, lvP st1.data.dmem (fw m st1.data.dmem 24) t = fw m st1.data.dmem 176 := fun t ht => by
      obtain rfl : t = 0 := by omega
      unfold lvP; rw [f24]; exact w8
    have ecap : 8 * (argsOf m).cwCap = 32768 * (argsOf m).items := by unfold Args.cwCap Args.items; omega
    have h1 : (BitVec.ofNat 64 1).toNat = 1 := rfl
    refine .done _ ⟨hpc1, hx1.fx, ?_, Nat.le_refl _, by omega, by rw [f16]; decide, by rw [f16]; decide, ?_, f32, lvA,
      fun t ht => ?_, fun t u htu hu => absurd hu (by omega), WhirCommit.lt_of_top htop lvA, hx1.w96, ?_, ?_,
      fun i hi => ?_, ?_, fun t ht => ?_, hx1.lw, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (reg_of hm1 sp1).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [f24, f16, h1]; exact hrb.keep hk1 (hlvq r)
    · rw [lp0 t ht, f24, f16, h1, f176]
      obtain rfl : t = 0 := by omega
      exact hN.apL
    · rw [fK 88 (by omega) (by omega)]; exact hN.w88
    · rw [hx1.w40, ecap]; exact hx1.db
    · rw [hx1.w40]; exact hx1.cw i hi
    · rw [hx1.w40, f24, f16, h1, ecap]; exact hN.apC.symm
    · rw [lp0 t ht, hx1.w40, ecap]
      obtain rfl : t = 0 := by omega
      exact hx1.aL
    · rw [reg_of hm1 rax1, f24]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (E.regs .rax) = _
      rw [raxE]; simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm]
    · rw [reg_of hm1 rbx1, f24, show 24 * (1 - 1) = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      exact raxE
    · rw [show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 from reg_all hm1 k1 (by simp), hN.r14]
    · rw [reg_of hm1 rbp1]; rfl
    · rw [reg_of hm1 r121]; exact (eval_ptr (sz := 1168) rfl 128).trans (G_off m 112).symm
    · rw [reg_of hm1 r131]; exact (eval_ptr (sz := 1168) rfl 352).trans (G_off m 336).symm
    · rw [reg_of hm1 r151, f24]; exact raxE

/-- **`XHOk`**: the levels' `malloc`, level 0. -/
theorem xH {SX k : Nat} (hp : Placed code k) (hmal : Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (htop : Sd.TopOk) (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX) : XHOk SX k :=
  fun _ hpre _ _ hF => (hMal hp hmal hSX hS hpre hF).bind fun _ ⟨_, hN⟩ => hLv hp htop hSX hpre hN

end

end

end X86.Pilot.WhirCommit
