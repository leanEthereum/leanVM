module

public import X86.Pilot.PutD

/-!
# `Mem::put`: the chain's emptying

`stepD2`: `w46` from `A46`: the chain index is in range (the model's propagation is defined), its chain is emptied
(`chain_write`), then its first edge is none (to `H85`) or edge `e` (to the inner loop's head, `H56`).
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94 X86.Pilot.PutWalks

@[expose] public section

theorem load4_lt (env : Env) (r off : Nat) : (env.load r off 4).toNat < 2 ^ 32 := by
  unfold Env.load
  have hlt := natOfBytes_lt ((List.range 4).map fun i =>
    (env.mem0.get? (env.base r + BitVec.ofNat 64 (off + i))).getD 0)
  simp only [List.length_map, List.length_range] at hlt
  rw [ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  omega

variable [AllocModel] [XHostV]

theorem stepD2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState} {P : BitVec 64}
    {cap n : Nat} {mw : MemW} {f i : Nat} (hA : A46 k m st P cap n mw f i) :
    Eventually (stepX) (fun s => H85 k m s f ∨ ∃ e, H56 k m s f (mw.ned + 1) e) st := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hM := hA.mm
  have hdec := hM.dec
  have hnch : i < lenAt st.data.dmem (at' (MOf m) 56) := by
    rcases Nat.lt_or_ge i (lenAt st.data.dmem (at' (MOf m) 56)) with h | h
    · exact h
    · have hR := hA.R
      have h' : mw.nch ≤ i := by rw [← hdec]; exact h
      simp only [spreadE, hA.get, h', ↓reduceIte] at hR
      exact absurd hR.symm hpre.fit
  have hko : KeptOut m.dmem st.data.dmem (InMem m.dmem (MOf m)) := fun q hq hs => hA.rg.cf.kept q hq hs
  have hFm := fr_kept hpre hko
  have mFn := (fr_map hpre).2
  have hMm := hdr_kept hpre hko
  have hC := ExecScalarsKeep.vec_part hM.inv.chains
  have hc0 : (vblk st.data.dmem (at' (MOf m) 56) 8).2 ≠ 0 := by omega
  have hCo := hM.inv.own _ mem_chains hc0
  have hCv : (vblk st.data.dmem (at' (MOf m) 56) 8).1 = ptrAt st.data.dmem (at' (MOf m) 56) := rfl
  have hCn : (ptrAt st.data.dmem (at' (MOf m) 56)).toNat + (vblk st.data.dmem (at' (MOf m) 56) 8).2 ≤ 2 ^ 64 :=
    hCo.2
  have eB : (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * i)).toNat =
      (ptrAt st.data.dmem (at' (MOf m) 56)).toNat + 8 * i := toNat_add_ofNat _ _ (by omega)
  have hEm : Mapped st.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * i)) 8 :=
    mapped_sub hCo.1 hCo.2 (by rw [hCv, eB]; omega) (by rw [hCv, eB]; omega)
  have hEn : NoWrap (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * i)) 8 := by
    unfold NoWrap; rw [eB]; omega
  have hcs : cStk = 4096 := rfl
  have aW := blk_win hpre hM.eff hM.inv mem_chains hc0
  have aWF := LogBelow.apart_in aW (b := F m) (k := 120) (by rw [g1, g2]; omega_only [g3])
    (by rw [g1, g2]; omega_only [g3, g4, hcs])
  have aFE : Apart (F m) 120 (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * i)) 8 :=
    LogBelow.apart_in (apart_symm aWF) (by rw [hCv, eB]; omega) (by rw [hCv, eB]; omega)
  have aFM : Apart (F m) 120 (MOf m) 80 := apart_symm ((fr_hdr hpre).mono (by decide) (Nat.le_refl _))
  have aME : Apart (MOf m) 80 (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * i)) 8 :=
    (LogBelow.apart_in (apart_symm (hM.hdr _ mem_chains hc0))
      (b := ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * i)) (k := 8) (by rw [hCv, eB]; omega)
      (by rw [hCv, eB]; omega)).mono (by decide) (Nat.le_refl _)
  unfold Apart at aFE aFM aME
  let E := Env.ofMachine st.data [(F m, 120), (MOf m, 80),
    (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * i), 8)] (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨hFm, mFn⟩, ⟨hMm.mono (by decide), hpre.call.hNw.mono (by decide)⟩, ⟨hEm, hEn⟩]
      [aFE, aFM, aME]
  have hm : Match E S46 st.data := by
    match_with using [S46] [hA.rg.rsp, hA.rg.r15] []
    have hb2 : E.base 2 = ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * i) := Env.base_eq rfl
    have hl64 : E.load 1 64 8 = ptrAt st.data.dmem (at' (MOf m) 56) := by
      rw [load_eq (r := 1) rfl (hMm.mono (by decide)) (by decide)]
      unfold ptrAt at'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hdx : E.regs .rdx = BitVec.ofNat 64 i := hA.dx
    have i0 : BitVec.ofInt 64 0 = BitVec.ofNat 64 0 := by decide
    rw [hb2]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hl64, hdx, i0, Store.trunc32]
    have hi32 := hA.i32
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  ok_split w46_ok with cs0 k0 ax0 sp0 mem0 rg0 k1 ax1 cx1 dx1 sp1 r121 l24 l20 ww1 rg1
  have hl72 : E.load 1 72 8 = BitVec.ofNat 64 (lenAt st.data.dmem (at' (MOf m) 56)) := by
    rw [load_eq (r := 1) rfl (hMm.mono (by decide)) (by decide)]
    unfold lenAt at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hdx : E.regs .rdx = BitVec.ofNat 64 i := hA.dx
  have hi32 := hA.i32
  have hlenB : lenAt st.data.dmem (at' (MOf m) 56) < 2 ^ 64 := (word st.data.dmem _).isLt
  -- the head before the write
  have hhead : (mw.chains i).1 = (E.load 2 0 4).toNat := by
    rw [load_eqN (r := 2) rfl hEm (by decide), BitVec.add_zero, ← hdec]
    show (pairAt _ _ _ i).1 = _
    unfold pairAt u32
    simp only [hnch, ↓reduceIte]
    rfl
  have he32 : (mw.chains i).1 < 2 ^ 32 := by rw [hhead]; exact load4_lt E 2 0
  walk_open hp w46 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hc := hc1.1
    simp only [SBool.eval, Sym.eval, hl72, hdx, Store.trunc32, CmpOp.apply] at hc
    simp only [low_W64, Bool.or_eq_true, beq_iff_eq, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
      Width.bits] at hc
    rcases hc with h | h
    · omega
    · have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
  all_goals
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
        InRange (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * i)) 8 q ∨ False :=
      (frR hm1 hwf ww1 (r := 2) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        left
        unfold NoWrap at hEn
        rw [X86.Sym.inRange_iff hEn]
        dsimp only at h1 h2
        omega
    have hw0 : ExecScalarsDec.u32 st1.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * i)) = noEdge := by
      have h := Store.match_wordN hm1 hwf (r := 2) (o := 0) (w := 4) (sz := 8) (by rw [rg1]; rfl) rfl
        (by decide) (by decide)
      rw [l20, BitVec.add_zero] at h
      show (wordN st1.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * i)) 4).toNat = noEdge
      rw [h]; rfl
    have hw4 : ExecScalarsDec.u32 st1.data.dmem (at' (ptrAt st.data.dmem (at' (MOf m) 56)) (8 * i + 4)) =
        noEdge := by
      have h := Store.match_wordN hm1 hwf (r := 2) (o := 4) (w := 4) (sz := 8) (by rw [rg1]; rfl) rfl
        (by decide) (by decide)
      rw [l24, BitVec.add_assoc, ← BitVec.ofNat_add] at h
      show (wordN st1.data.dmem (ptrAt st.data.dmem (at' (MOf m) 56) + BitVec.ofNat 64 (8 * i + 4)) 4).toNat =
        noEdge
      rw [h]; rfl
    obtain ⟨hi1, hhd1, eB1, hdec1, eff1⟩ := chain_write hM.inv hM.hdr hpre.call.hNw hnch
      (Z := fun _ => False) hf1 (fun _ h => h.elim) hk1 hw0 hw4 (X := X0 m) (fun _ h => h.elim)
    rw [hdec] at hdec1
    have hnE : ∀ q, (st.data.dmem.get? q).isSome → ¬InMem st.data.dmem (MOf m) q →
        st1.data.dmem.get? q = st.data.dmem.get? q := fun q hs hn => hf1 q fun h => h.elim (fun h => hn
      ⟨_, mem_chains, h.widen (by omega) hCo.2 (by decide)⟩) id
    have hIM : ∀ q, InMem st1.data.dmem (MOf m) q ↔ InMem st.data.dmem (MOf m) q := fun q => by
      unfold InMem; rw [eB1]
    have hM1 : Mm m st1.data.dmem P cap n { mw with chains := upd mw.chains i (noEdge, noEdge) } :=
      ⟨hi1, hhd1, hM.eff.trans eff1, hdec1, hM.ned, hM.pnz,
        eff1.live P (cap * 4) (by have := hM.c1; omega) hM.plive hM.pmap hM.paway, hM.pmap.of_kept hk1,
        hM.pnw, hM.pg, hM.pold, fun j hj h => hM.paway j hj ((hIM _).mp h), hM.le, hM.c1, hM.cB, hM.nlc⟩
    have htd : todoL st1.data.dmem P n = todoL st.data.dmem P n := todoL_congr fun j hj => by
      unfold ExecScalarsDec.u32 at'
      have hle := hM.le
      exact congrArg BitVec.toNat (wordN_congr fun t ht => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hnE _ (hM.pmap _ (by omega)) (hM.paway _ (by omega)))
    have hfw : ∀ t, t + 8 ≤ 120 → word st1.data.dmem (F m + BitVec.ofNat 64 t) =
        word st.data.dmem (F m + BitVec.ofNat 64 t) := fun t ht => hf1.word fun j hj h => h.elim (fun h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact not_inRange_of_apart aFE mFn hEn (by omega) h) id
    have hrg : Rg m st1 P cap n := ⟨by rw [show rspOf st1.data = F m + BitVec.ofNat 64 8 by reg_fast [] []],
      (show st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 by reg_fast [] []).trans hA.rg.r15,
      (show st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 by reg_fast [] []).trans hA.rg.r14,
      (show st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx by reg_fast [] []).trans hA.rg.rbx,
      (show st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp by reg_fast [] []).trans hA.rg.rbp,
      by rw [hfw 40 (by decide)]; exact hA.rg.vhi, by rw [hfw 16 (by decide)]; exact hA.rg.capw,
      by rw [hfw 24 (by decide)]; exact hA.rg.ptrw,
      ⟨hA.rg.cf.words.keep hf1 fun p hp j hj h => h.elim (fun h => by
          have hp1 : 64 ≤ p.1 ∧ p.1 ≤ 112 := by
            simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
          exact not_inRange_of_apart aFE mFn hEn (by omega) h) id,
        hm1.df.trans hA.rg.cf.df, fun q hq hs => hk1 q (hA.rg.cf.kept q hq hs)⟩⟩
    have hR := hA.R
    have hnch' : ¬mw.nch ≤ i := by
      rw [← hdec]
      have : (memOf st.data.dmem (MOf m)).nch = lenAt st.data.dmem (at' (MOf m) 56) := rfl
      omega
    simp only [spreadE, hA.get, hnch', ↓reduceIte] at hR
    have hc := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply] at hc
  · have he : (mw.chains i).1 = noEdge := by
      simp only [beq_iff_eq] at hc
      have h2 := congrArg BitVec.toNat hc
      simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h2
      rw [hhead]; have := load4_lt E 2 0; unfold noEdge; omega
    simp only [walkE, he, ↓reduceIte] at hR
    refine .done _ (.inl ⟨hpc1, P, cap, n, _, hrg, hM1, ?_⟩)
    rw [htd]; exact hR
  · have he : (mw.chains i).1 ≠ noEdge := by
      intro he
      simp only [beq_eq_false_iff_ne, ne_eq] at hc
      apply hc
      apply BitVec.eq_of_toNat_eq
      simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      rw [← hhead, he]; rfl
    refine .done _ (.inr ⟨(mw.chains i).1, hpc1, P, cap, n, _, hrg, hM1, ?_, he32, he, ?_⟩)
    · show st1.data.regs.get64 _ = _
      rw [reg_of hm1 r121]
      show E.load 2 0 4 = _
      rw [hhead, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [htd]
      rcases hw : walkE (vOf m) (mw.ned + 1) (mw.chains i).1 (todoL st.data.dmem P n)
        { mw with chains := upd mw.chains i (noEdge, noEdge) } with _ | _ | ⟨t', m'⟩ <;>
        simp only [hw, contW] at hR ⊢ <;> exact hR

end

end X86.Pilot.Put
