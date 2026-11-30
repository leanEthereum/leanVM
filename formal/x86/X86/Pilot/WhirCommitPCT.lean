module

public import X86.Pilot.WhirCommitPCB
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: an inner turn's effect

`turnCore`: a walk from the inner head (`I138 i t`) over the two regions `s[j]` (`sE`, `j = i + 1 + t`) and
`rows[at + t]` (`rE`), writing what `tw` decides, gives `s[j] = sSt (i + 1) j`, `rows[at + t] = rowW i j`, every
other frame word and row word as before, `Fx` and `NFix` kept.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.WhirCommitPCWalks X86.Pilot.XmulXAt

@[expose] public section

/-- `s[j]`'s place and `rows[at + t]`'s. -/
def sE (m : MachineData) (j : Nat) : BitVec 64 := G m + BitVec.ofNat 64 (336 + 8 * j)
def rE (m : MachineData) (d : DataMem) (w : Nat) : BitVec 64 := fw m d 24 + BitVec.ofNat 64 (8 * w)

/-- The inner turn's environment. -/
def envT (m : MachineData) (d : MachineData) (j w : Nat) (inv : BitVec 64) : Env :=
  Env.ofMachine d [(sE m j, 8), (rE m d.dmem w, 8)] (fun _ => inv) 0

section
variable [XHost] [AllocModel]

/-- The inner turn's places as numbers. -/
structure TNums (SX : Nat) (m : MachineData) (d : DataMem) (i t : Nat) : Prop where
  h0 : nRows (argsOf m).ld ≠ 0
  idx : rowAt (argsOf m).ld i + t < nRows (argsOf m).ld
  sn : (sE m (i + 1 + t)).toNat = (B0 m).toNat + 352 + 8 * (i + 1 + t)
  j55 : i + 1 + t ≤ 55
  rn : (rE m d (rowAt (argsOf m).ld i + t)).toNat = (fw m d 24).toNat + 8 * (rowAt (argsOf m).ld i + t)
  pnw : (fw m d 24).toNat + 8 * nRows (argsOf m).ld ≤ 2 ^ 64
  pout : (fw m d 24).toNat + 8 * nRows (argsOf m).ld ≤ (W SX m).toNat ∨
    (W SX m).toNat + (SX + 1152) ≤ (fw m d 24).toNat
  lnw : (fw m d 176).toNat + 32 * 2 ^ (argsOf m).ld ≤ 2 ^ 64
  lout : (fw m d 176).toNat + 32 * 2 ^ (argsOf m).ld ≤ (W SX m).toNat ∨
    (W SX m).toNat + (SX + 1152) ≤ (fw m d 176).toNat
  pl : (fw m d 24).toNat + 8 * nRows (argsOf m).ld ≤ (fw m d 176).toNat ∨
    (fw m d 176).toNat + 32 * 2 ^ (argsOf m).ld ≤ (fw m d 24).toNat

theorem tnums {SX k : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 296 ≤ SX) {i t : Nat} {st : MachineState}
    (hI : I138 SX k m i t st) : TNums SX m st.data.dmem i t := by
  have g := geo hpre (by omega)
  obtain ⟨-, hBn⟩ := frame_ok hpre (by omega) (Kept.refl m.dmem)
  have hld := (ld_le hpre).1
  have hlt := hI.lt
  have hrs := rowAt_succ (dim := (argsOf m).ld) (i := i) (by omega)
  have hra := rowAt_mono (dim := (argsOf m).ld) (i := i + 1) (by omega)
  have h0 : nRows (argsOf m).ld ≠ 0 := by omega
  obtain ⟨hR, hle, ap⟩ := hI.nf.rows h0
  have rnw := hR.nw
  have hL := hI.nf.lb
  have lnw := hL.nw
  unfold NoWrap at rnw lnw
  unfold Apart at ap
  have p2 := Nat.two_pow_pos (argsOf m).ld
  have ro := blk_out hpre hR (by omega)
  refine ⟨h0, by omega, ?_, by omega, ?_, by omega, by omega, lnw, blk_out hpre hL (by omega), by omega⟩
  · unfold sE; rw [G_off, frame_nat hBn (by omega)]; omega
  · unfold rE; rw [toNat_add_ofNat _ _ (by omega)]

omit [XHost] [AllocModel] in
/-- A byte of `rows[at + t]`, as an index of the rows' block. -/
theorem rows_idx {p q : BitVec 64} {a : Nat} (h1 : p.toNat + a ≤ q.toNat) :
    q = p + BitVec.ofNat 64 (q.toNat - p.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat _ _ (by have := q.isLt; omega)]
  omega

/-- **An inner turn's effect.** -/
theorem turnCore {SX k : Nat} {m : MachineData} (hpre : Pre SX m) (hSX : 296 ≤ SX) {i t : Nat}
    {st st1 : MachineState} (hI : I138 SX k m i t st) {S : SState}
    (hm1 : Match (envT m st.data (i + 1 + t) (rowAt (argsOf m).ld i + t) (F64Inv.invM (sSt (argsOf m).ld i i))) S
      st1.data)
    (hwf : (envT m st.data (i + 1 + t) (rowAt (argsOf m).ld i + t) (F64Inv.invM (sSt (argsOf m).ld i i))).WF)
    (htw : tw S = true) :
    Fx SX m st1.data ∧ NFix m st1.data.dmem ∧
      (∀ o, o + 8 ≤ 1152 → (o + 8 ≤ 336 + 8 * (i + 1 + t) ∨ 344 + 8 * (i + 1 + t) ≤ o) →
        fw m st1.data.dmem o = fw m st.data.dmem o) ∧
      fw m st1.data.dmem (336 + 8 * (i + 1 + t)) = sSt (argsOf m).ld (i + 1) (i + 1 + t) ∧
      word st1.data.dmem (rE m st.data.dmem (rowAt (argsOf m).ld i + t)) = rowW (argsOf m).ld i (i + 1 + t) ∧
      (∀ w, w < nRows (argsOf m).ld → w ≠ rowAt (argsOf m).ld i + t →
        word st1.data.dmem (rE m st.data.dmem w) = word st.data.dmem (rE m st.data.dmem w)) := by
  have g := geo hpre (by omega)
  obtain ⟨-, hBn⟩ := frame_ok hpre (by omega) (Kept.refl m.dmem)
  have N := tnums hpre hSX hI
  have sn := N.sn
  have rn := N.rn
  have pnw := N.pnw
  have pout := N.pout
  have lnw := N.lnw
  have lout := N.lout
  have pl := N.pl
  have idx := N.idx
  have j55 := N.j55
  simp only [tw, Bool.and_eq_true, beq_iff_eq] at htw
  obtain ⟨⟨⟨c0, c1⟩, ww⟩, rg⟩ := htw
  have hlt := hI.lt
  generalize hj : i + 1 + t = j at *
  generalize hw0 : rowAt (argsOf m).ld i + t = w0 at *
  let X : BitVec 64 → Prop := fun q => ((sE m j).toNat ≤ q.toNat ∧ q.toNat < (sE m j).toNat + 8) ∨
    ((rE m st.data.dmem w0).toNat ≤ q.toNat ∧ q.toNat < (rE m st.data.dmem w0).toNat + 8)
  have hf : SameOutside st.data.dmem st1.data.dmem X :=
    (hm1.sameOutside_within hwf ww).mono fun q ⟨pp, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [envT, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ⟨by omega, by omega⟩
      · simp only [envT, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr ⟨by omega, by omega⟩
  have hk : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  -- a byte of the window is not a byte of the rows' block or the leaves
  have inWin : ∀ q : BitVec 64, (W SX m).toNat ≤ q.toNat → q.toNat < (W SX m).toNat + (SX + 1152) →
      ¬((rE m st.data.dmem w0).toNat ≤ q.toNat ∧ q.toNat < (rE m st.data.dmem w0).toNat + 8) := fun q h1 h2 h => by
    omega_only [h, h1, h2, rn, pout, idx]
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
    obtain ⟨hR, hle, -⟩ := hI.nf.rows N.h0
    have rg' := hR.rg
    unfold Apart at rg'
    rcases hx with hx | hx
    · rw [e] at hx; omega_only [hx, hi, sn, g.w0, g.wG, g.hB, g.hW, g.sp, hSX, j55]
    · rw [e] at hx; omega_only [hx, hi, rn, rg', idx, g.b0, hle]
  have fwN : ∀ o jj, o + 8 ≤ 1152 → jj < 8 →
      (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 jj).toNat = (B0 m).toNat + 16 + o + jj :=
    fun o jj ho hjj => frame_word_nat hBn ho hjj
  have fwX : ∀ o, o + 8 ≤ 1152 → (o + 8 ≤ 336 + 8 * j ∨ 344 + 8 * j ≤ o) → ∀ jj < 8,
      ¬X (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 jj) := fun o ho hs jj hjj hx => by
    dsimp only [X] at hx
    rw [fwN o jj ho hjj] at hx
    rcases hx with hx | hx
    · omega_only [hx, sn, ho, hs, hjj]
    · exact inWin _ (by rw [fwN o jj ho hjj]; omega_only [g.hB, g.hW, g.sp, hSX, ho, hjj])
        (by rw [fwN o jj ho hjj]; omega_only [g.hB, g.hW, g.sp, hSX, ho, hjj]) (by rw [fwN o jj ho hjj]; exact hx)
  have hcf : CallFrame m (G m) (ws m) st1.data := hI.fx.cf.keep hf (fun pp hp jj hjj => fwX pp.1 (by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)) (by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)) jj hjj) hm1.df hk
  have hfx : Fx SX m st1.data := hI.fx.call hcf hf (fun q hx => by
      dsimp only [X] at hx
      rcases hx with hx | hx
      · exact .inl ((inW hpre (by omega)).mpr (by omega_only [hx, sn, g.hB, g.hW, g.sp, hSX, j55]))
      · refine .inr (.inr ?_)
        rw [rows_idx (p := fw m st.data.dmem 24) (q := q) (a := 0) (by omega_only [hx, rn])]
        obtain ⟨hR, hle, -⟩ := hI.nf.rows N.h0
        exact hR.fresh _ (by omega_only [hx, rn, idx, pnw, hle]))
    (fun pp hp jj hjj => fwX pp.1 (by
      simp only [etbl, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)) (by
      simp only [etbl, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)) jj hjj)
    (fun q _ => hlv q) fun r => Reg0Alloc.regInv_same r hlv hk
  have hn : NFix m st1.data.dmem := hI.nf.keep hf hk hlv
    (fun o ho => fwX o (by unfold nfO at ho; omega) (by unfold nfO at ho; omega))
    fun ii hii hx => by
      dsimp only [X] at hx
      rw [toNat_add_ofNat _ _ (by omega_only [lnw, hii])] at hx
      rcases hx with hx | hx
      · omega_only [hx, hii, lout, sn, g.hB, g.hW, g.sp, hSX, j55]
      · omega_only [hx, hii, pl, rn, idx]
  have e0 : (Sym.load 0 0 8).eval (envT m st.data j w0 (F64Inv.invM (sSt (argsOf m).ld i i))) =
      sSt (argsOf m).ld i j := by
    show (Env.ofMachine st.data [(sE m j, 8), (rE m st.data.dmem w0, 8)] (fun _ => F64Inv.invM
      (sSt (argsOf m).ld i i)) 0).load 0 0 8 = _
    rw [load_eq (r := 0) (off := 0) (b := sE m j) (n := 8) rfl (fun ii hii => hwf.mapped 0 _ _ rfl ii hii)
      (by decide), BitVec.add_zero]
    have := hI.s j (by omega)
    simp only [show ¬(j < i + 1 + t) by omega, ↓reduceIte] at this
    exact this
  have hrbx : (Sym.reg .rbx).eval (envT m st.data j w0 (F64Inv.invM (sSt (argsOf m).ld i i))) =
      sSt (argsOf m).ld i i := hI.rbx
  refine ⟨hfx, hn, fun o ho hs => fw_keep hf (fwX o ho hs), ?_, ?_, fun w hw hne => hf.word fun jj hjj hx => ?_⟩
  · have h := hm1.word hwf (r := 0) (o := 0) (sz := 8) (b := sE m j) (by rw [rg]; rfl) rfl (Nat.le_refl _)
    rw [BitVec.add_zero] at h
    show word st1.data.dmem (sE m j) = _
    rw [h, c0, redT_eval]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (envT m st.data j w0 (F64Inv.invM (sSt (argsOf m).ld i i))).load 0 0 8 = _ from e0,
      show (envT m st.data j w0 (F64Inv.invM (sSt (argsOf m).ld i i))).regs .rbx = _ from hrbx]
    simp only [sSt, show i < j ∧ j < (argsOf m).ld from ⟨by omega, by omega⟩, and_self, ite_true]
  · have h := hm1.word hwf (r := 1) (o := 0) (sz := 8) (b := rE m st.data.dmem w0) (by rw [rg]; rfl) rfl
      (Nat.le_refl _)
    rw [BitVec.add_zero] at h
    rw [h, c1, redY_eval, e0]
    rfl
  · have hb : (rE m st.data.dmem w + BitVec.ofNat 64 jj).toNat = (fw m st.data.dmem 24).toNat + 8 * w + jj := by
      unfold rE
      have e1 : (fw m st.data.dmem 24 + BitVec.ofNat 64 (8 * w)).toNat = (fw m st.data.dmem 24).toNat + 8 * w :=
        toNat_add_ofNat _ _ (by omega_only [pnw, hw])
      rw [toNat_add_ofNat _ _ (by rw [e1]; omega_only [pnw, hw, hjj]), e1]
    dsimp only [X] at hx
    rw [hb] at hx
    rcases hx with hx | hx
    · omega_only [hx, hw, hjj, pout, sn, g.hB, g.hW, g.sp, hSX, j55, pnw]
    · omega_only [hx, hw, hjj, hne, rn]

end

end

end X86.Pilot.WhirCommit
