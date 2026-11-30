module

public import X86.Pilot.NewCall0CRs
public import X86.Pilot.NewCall0CSk
public import X86.Pilot.Tab17ImgProgram
public import X86.Pilot.NewCall0CLoAp

/-!
# `New_call`: the `layout_of` call

`lo_pre`: at a walk's call to `layout_of(&frame 1232, _, _, &frame 480)` (RSP 8 above the frame's base) the walk
writing the frame below 832, `layout_of`'s precondition and the turn's (`LayoutOf.Pre`, `TPre`): the window, the
result and the rows inside the stack window, the read-only objects from `PC.lo` (pairwise apart from the binary:
`NewCall0CLoAp.loAp_of`), the static flushes from `PC.loF`
(the decoding is `flOf` at the call). `lo_call`: back at the return with `CB` and `layout_of`'s postcondition.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CKit

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHost] in
/-- A byte of a range inside the stack window is in it. -/
theorem inZ_of (hpre : Pre m) {b a : BitVec 64} {n : Nat} (h1 : (Z m).toNat ≤ b.toNat)
    (h2 : b.toNat + n ≤ (Z m).toNat + (stack + KS + 8)) (h : InRange b n a) : InRange (Z m) (stack + KS + 8) a := by
  obtain ⟨-, -, -, -, g4, -, -⟩ := geo hpre
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff g4]
  omega

/-- A static `C`'s byte is off `layout_of`'s window, the registry, the result and the jump tables. -/
theorem yi_zr (hpre : Pre m) (hc : PC m) {m1 : MachineData} (hW1 : (Z m).toNat ≤ (LayoutOf.W m1).toNat)
    (hW2 : (LayoutOf.W m1).toNat + (LayoutOf.wN + 8) ≤ (Z m).toNat + (stack + KS + 8))
    (hO1 : (Z m).toNat ≤ (LayoutOf.outOf m1).toNat)
    (hO2 : (LayoutOf.outOf m1).toNat + 208 ≤ (Z m).toNat + (stack + KS + 8)) {a : BitVec 64} (h : YI a) :
    LayoutOf.Zr m1 a := by
  obtain ⟨hb, hj1, hj2⟩ := h
  have hn := hc.imgA a hb
  have nG : ¬InRange base size a := fun h => hn ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
  have nZ : ¬InRange (Z m) (stack + KS + 8) a :=
    fun h => hn ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
  exact ⟨fun h => nZ (inZ_of hpre hW1 hW2 h), nG, fun h => nZ (inZ_of hpre hO1 hO2 h), hj1, hj2⟩

/-- **`layout_of`'s preconditions** at a walk's call. -/
theorem lo_pre (hpre : Pre m) (hc : PC m) (h0 : i < eOf m ∧ SameOutside m.dmem d0 (XT m i)) {st st1 : MachineState}
    (hB : CB m i d0 st) {lim : List (Nat × Nat × Nat)} (hl : LimT lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = vA m 1232)
    (hrcx : reg st1.data .rcx = vA m 480) : LayoutOf.Pre st1.data ∧ LayoutOf.TPre st1.data := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hWn : (LayoutOf.W st1.data).toNat = (R m).toNat + 8 - LayoutOf.wN := by
    unfold LayoutOf.W LayoutOf.wN
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have hwN : LayoutOf.wN = stack + 4096 := rfl
  have hO : (LayoutOf.outOf st1.data).toNat = (R m).toNat + 1232 := by
    unfold LayoutOf.outOf
    rw [hrdi]
    exact r_off hpre (by decide)
  have hRw : (LayoutOf.rowsP st1.data).toNat = (R m).toNat + 480 := by
    unfold LayoutOf.rowsP
    rw [hrcx]
    exact r_off hpre (by decide)
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hY1 : ∀ q, InLim m lim q → (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 832 := fun q h => limT_in hl h
  have hfr1 : NewCall0XKit4.Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq =>
    hq.elim id fun h => .inl (r_in_Z hpre (by have := hY1 q h; omega) (by have := hY1 q h; omega))
  have hL : Loaded X86.Code.image st1.data.dmem := img_st hc hfr1 h0.2 h0.1
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have sub : ∀ {b : BitVec 64} {n : Nat}, (Z m).toNat ≤ b.toNat → b.toNat + n ≤ (Z m).toNat + (stack + KS + 8) →
      Mapped st1.data.dmem b n ∧ NoWrap b n := fun h1 h2 => part_ok hpre.kMap hpre.kNw hkm1 h1 h2
  have ob : ∀ {o : LayoutOf.Ob}, o.ok → ∀ {b : BitVec 64} {n : Nat}, (Z m).toNat ≤ b.toNat →
      b.toNat + n ≤ (Z m).toNat + (stack + KS + 8) → Apart (LayoutOf.oAt o).1 (LayoutOf.oAt o).2 b n :=
    fun ho h1 h2 => by
      have := (hc.lo _ ho).K (NewCall0CLoAp.lo_pos _ ho)
      unfold Apart at this ⊢
      omega
  have zW1 : (Z m).toNat ≤ (LayoutOf.W st1.data).toNat := by rw [hWn, hwN]; omega
  have zW2 : (LayoutOf.W st1.data).toNat + (LayoutOf.wN + 8) ≤ (Z m).toNat + (stack + KS + 8) := by
    rw [hWn, hwN]; omega
  have zO1 : (Z m).toNat ≤ (LayoutOf.outOf st1.data).toNat := by rw [hO]; omega
  have zO2 : (LayoutOf.outOf st1.data).toNat + 208 ≤ (Z m).toNat + (stack + KS + 8) := by rw [hO]; omega
  have zR1 : (Z m).toNat ≤ (LayoutOf.rowsP st1.data).toNat := by rw [hRw]; omega
  have zR2 : (LayoutOf.rowsP st1.data).toNat + 48 ≤ (Z m).toNat + (stack + KS + 8) := by rw [hRw]; omega
  obtain ⟨h5, F, hF⟩ := hc.loF
  have hFt := hF st1.data.dmem hL
  have hpi : LayoutOf.PreImg st1.data :=
    { sp := by rw [hsp1, hR8, hwN]; omega
      al := by rw [hsp1, hR8]; omega
      df := hdf1.trans (hB.cf.df.trans hpre.df)
      wMap := (sub zW1 zW2).1
      wNw := (sub zW1 zW2).2
      wG := by unfold Apart; rw [hWn, hwN]; omega
      oMap := (sub zO1 zO2).1
      oNw := (sub zO1 zO2).2
      oW := by unfold Apart; rw [hWn, hO, hwN]; omega
      oG := by unfold Apart; rw [hO]; omega
      rMap := (sub zR1 zR2).1
      rNw := (sub zR1 zR2).2
      rW := by unfold Apart; rw [hWn, hRw, hwN]; omega
      rG := by unfold Apart; rw [hRw]; omega
      rO := by unfold Apart; rw [hRw, hO]; omega
      obMap := fun o ho => (hc.lo o ho).M.of_kept hkm1
      obNw := fun o ho => (hc.lo o ho).N
      obW := fun o ho => ob ho zW1 zW2
      obG := fun o ho => (hc.lo o ho).G (NewCall0CLoAp.lo_pos o ho)
      obO := fun o ho => ob ho zO1 zO2
      obR := fun o ho => ob ho zR1 zR2
      obAp := NewCall0CLoAp.loAp_of hc.bin
      fl := fun t ht j hj => by
        have hfa := (hFt t ht j hj).1
        rw [flOf_eq hfa]
        exact flushAt_mono (fun a ha => yi_zr hpre hc zW1 zW2 zO1 zO2 ha) hfa
      dep := fun t ht j hj => by
        rw [flOf_eq (hFt t ht j hj).1]
        exact ⟨(hFt t ht j hj).2.1, (hFt t ht j hj).2.2.1⟩
      img := hL }
  refine ⟨hpi.toOld, h5, fun t ht j hj => ?_⟩
  rw [flOf_eq (hFt t ht j hj).1]
  exact (hFt t ht j hj).2.2.2

/-- What `layout_of` may change, seen from the frame: the stack below 16, the result at frame 1232, the registry,
bytes not data memory at the call. -/
def LoY (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 16) ∨
    ((R m).toNat + 1232 ≤ q.toNat ∧ q.toNat < (R m).toNat + 1440) ∨ InRange base size q ∨ d.get? q = none

/-- **A `layout_of(&frame 1232, _, _, &frame 480)` call** from a walk's leaf writing the frame below 832: back with
`CB`, the callee-saved registers, every byte outside `LoY` as at the call, data memory and the live blocks of the
call's data bytes kept, and `layout_of`'s postcondition. -/
theorem lo_call {k ret : Nat} {env : Env}
    (hlo : Spec (Labels.label X86.Code.F.Layout_layout_of.sym) (fun m => LayoutOf.Pre m ∧ LayoutOf.TPre m)
      LayoutOf.Post)
    (hpre : Pre m) (hc : PC m) (h0 : i < eOf m ∧ SameOutside m.dmem d0 (XT m i)) {st st1 : MachineState}
    (hB : CB m i d0 st) {lim : List (Nat × Nat × Nat)} (hl : LimT lim = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) (hrdi : reg st1.data .rdi = vA m 1232)
    (hrcx : reg st1.data .rcx = vA m 480)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Layout_layout_of.sym ret)) {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → CB m i d0 st2 →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) →
      SameOutside st1.data.dmem st2.data.dmem (LoY m st1.data.dmem) → Kept st1.data.dmem st2.data.dmem →
      (∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q) →
      LayoutOf.Post st1.data st2.data → Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hWn : (LayoutOf.W st1.data).toNat = (R m).toNat + 8 - LayoutOf.wN := by
    unfold LayoutOf.W LayoutOf.wN
    rw [hsp1, BitVec.toNat_sub, hR8, BitVec.toNat_ofNat]
    omega
  have hwN : LayoutOf.wN = stack + 4096 := rfl
  have hO : (LayoutOf.outOf st1.data).toNat = (R m).toNat + 1232 := by
    unfold LayoutOf.outOf
    rw [hrdi]
    exact r_off hpre (by decide)
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hY1 : ∀ q, InLim m lim q → (R m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 832 := fun q h => limT_in hl h
  have hmR1 : Mapped st1.data.dmem (R m) 3392 := (mapR hpre (hB.cf.kept.trans hk1)).1
  have hlv01 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hq => by
    have := hY1 _ hq
    exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
  have hxb : ∀ o ∈ xbO, 832 ≤ o ∧ o + 8 ≤ 3392 ∧ (o + 8 ≤ 1232 ∨ 1440 ≤ o) := by decide
  refine call_leaf hpc hlo (lo_pre hpre hc h0 hB hl hf1 hk1 hdf1 hsp1 hrdi hrcx) fun st2 hpc2 hsp2 hQ => ?_
  have hQ' := hQ
  obtain ⟨-, -, -, -, -, -, -, -, -, hfr, hlv, hsv⟩ := hQ'
  have hWr : ∀ q, LayoutOf.Wr st1.data q → LoY m st1.data.dmem q := fun q h => by
    rcases h with h | h | h | h
    · rw [inRange_iff (by rw [hO]; omega), hO] at h
      exact .inr (.inl ⟨by omega, by omega⟩)
    · rw [inRange_iff (by rw [hWn, hwN]; omega), hWn, hwN] at h
      exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hB2 : CB m i d0 st2 := cb_move hpre hB (hf1.trans hfr) (fun q hq => by
      rcases hq with hq | hq
      · exact .inl (r_in_Z hpre (by have := hY1 q hq; omega) (by have := hY1 q hq; omega))
      · rcases hWr q hq with h | h | h | h
        · exact .inl (by rw [inRange_iff g4]; omega)
        · exact .inl (by rw [inRange_iff g4]; omega)
        · exact .inr (.inl h)
        · refine .inr (.inr ?_)
          cases e : d0.get? q with
          | none => rfl
          | some _ =>
            have := hk01 q (by rw [e]; rfl)
            rw [h] at this
            exact absurd this (by decide))
    (fun q hq o ho => by
      have := hxb o ho
      rcases hq with hq | hq
      · have := hY1 q hq
        omega
      · rcases hWr q hq with h | h | h | h
        · omega
        · omega
        · have := nin_fr hpre hmR1 (.inl h)
          omega
        · have := nin_fr hpre hmR1 (.inr h)
          omega)
    (hk01.trans hsv.2.1) (hsv.2.2.trans hdf1) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl)
    (fun q hq => (hlv q (hk01 q hq)).trans (congrFun hlv01 q))
  exact cont st2 hpc2 hB2 hsv.1 (hfr.mono hWr) hsv.2.1 hlv hQ

end

end X86.Pilot.NewCall0CCuts
