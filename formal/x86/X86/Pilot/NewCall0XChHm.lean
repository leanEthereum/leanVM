module

public import X86.Pilot.NewCall0XChSe
public import X86.Pilot.NewCall0XChHmLab
public import X86.Pilot.NewCall0XChComp
public import X86.Pilot.NewCall0XChKit
public import X86.Pilot.NewCall0WBase
public import X86.Code.F.New_call_8b9d0ddb
public import X86.Sym
public import X86.Pilot.NewCall0XSteps1
public import X86.Pilot.NewCall0XChKit4
public import X86.Pilot.NewCall0XChLen
public import X86.Pilot.NewCall0XChTac
public import X86.Pilot.NewCall0XChKit5
public import X86.Pilot.NewCall0XChKit6
public import X86.Pilot.NewCall0XChGa
public import X86.Pilot.NewCall0XKit11
public import X86.Pilot.HashBytesModel
public import X86.Pilot.ImageFacts
public import X86.Pilot.ADEqT
public import X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, `hash_many`

`hm_call`: from a walk's call of `hash_many(dat, dl, 64, zero state, out, ol)`, its stack the 3024 bytes below the
return address (`KW`, inside the stack window), its precondition through `HashManyCall.Desc`: the tables and the
zero state from the image (`tabs_st`, `z_st`, as at the entry since the image is apart from what the task writes),
apart from the window (`tabs_kw`, `z_kw`) and from a range fresh since the head (`tabs_fresh`, `z_fresh`). Back with
`Done`, the bytes outside `out` and the window kept. `chg_hm`, `xb_hm`: that change; `yd_out`: `YD` through a change
outside the frame from 16; `ob_keep`.
-/

namespace X86.Pilot.NewCall0XChHm

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChHmLab
  X86.Pilot.HashManyCall X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts X86.Pilot.NewCall0XChKit3
  X86.Pilot.NewCall0XChAl X86.Pilot.STHPush X86.Pilot.NewCall0XChGa
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- `hash_many`'s stack: the 3024 bytes below the return address at `R + 8`, then it. -/
def KW (m : MachineData) : BitVec 64 := R m + BitVec.ofNat 64 8 - BitVec.ofNat 64 3024

omit [XHostV] in
theorem kw_nat (hpre : Pre m) : (KW m).toNat = (R m).toNat + 8 - 3024 ∧ 3024 ≤ (R m).toNat + 8 := by
  obtain ⟨g0, -, -, g3, -, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  refine ⟨?_, by omega_only [g0, g3, hK]⟩
  unfold KW
  rw [toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]

omit [XHostV] in
/-- The window inside the stack window. -/
theorem kw_in (hpre : Pre m) :
    (Z m).toNat ≤ (KW m).toNat ∧ (KW m).toNat + 3032 ≤ (Z m).toNat + (stack + KS + 8) := by
  obtain ⟨g0, -, g2, g3, -, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have h := (kw_nat hpre).1
  omega_only [h, g0, g2, g3, hK]

omit [XHostV] in
theorem kw_map (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {d : DataMem} (hk : Kept d0 d) :
    Mapped d (KW m) 3032 ∧ NoWrap (KW m) 3032 :=
  part_ok (z_d0 hpre hB) hpre.kNw hk (kw_in hpre).1 (kw_in hpre).2

/-- An item of the image apart from the window. -/
theorem img_kw (hpre : Pre m) (hx : PX m) {l : Label} {n : Nat}
    (hz : ((X86.Code.image.find l).map fun p => usizes p.1) = some n) (hn : 0 < n) (hn' : n < 2 ^ 64) :
    Apart (tbl l) n (KW m) 3032 := by
  show Apart (Labels.label l).toBitVec n (KW m) 3032
  have hA := ADEqT.apart_img hz hn hn' hx.imgA (r := (Z m, stack + KS + 8))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hpre.kNw (by show 0 < stack + KS + 8; omega)
  have h := kw_in hpre
  unfold Apart at hA ⊢
  exact hA.elim (fun e => .inl (by omega_only [e, h.1])) fun e => .inr (by omega_only [e, h.2])

omit [XHostV] in
/-- Bytes of the entry apart from a range fresh since the head. -/
theorem img_fresh {st : MachineState} (hB : XB m i d0 st) {a : BitVec 64} {bs : List UInt8}
    (hb : BytesAt m.dmem a bs) {n' : Nat} (hl : bs.length = n') (h0 : 0 < n') {p : BitVec 64} {n : Nat}
    (hn : 0 < n) (hnw : NoWrap p n) (hf : ∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none) : Apart a n' p n := by
  subst hl
  exact (apart_fresh hn h0 hnw hf ((Mapped.of_bytesAt hb).of_kept hB.k0)).symm

/-- **The tables `hash_many` reads**, as at the entry. -/
theorem tabs_st (hx : PX m) (hL : Lab) {d : DataMem} (hfr : Fr m d0 d) (h0 : NewCall0XComp.M0 m i d0) :
    Tabs d where
  rcAt := name_st hx hfr h0 rcImg (by decide) (ImageFacts.keccakF_tables hx.img).1 rcBytes_length
  rcNw := hx.rcN
  m0At := name_st hx hfr h0 m0Img (by decide) (ImageFacts.permute_masks hx.img).1 m0_len
  m0Nw := hL.m0.nw
  m0Al := hL.m0Al
  m1At := name_st hx hfr h0 m1Img (by decide) (ImageFacts.permute_masks hx.img).2 m1_len
  m1Nw := hL.m1.nw
  m1Al := hL.m1Al
  eAt := name_st hx hfr h0 eImg (by decide) (ImageFacts.hashMany_end hx.img) e_len
  eNw := hL.e.nw
  rcM0 := hL.rcM0
  rcM1 := hL.rcM1
  m0M1 := hL.m0M1

/-- **The zero state**, as at the entry. -/
theorem z_st (hx : PX m) {d : DataMem} (hfr : Fr m d0 d) (h0 : NewCall0XComp.M0 m i d0) :
    BytesAt d (tbl zL) (List.replicate 200 0) :=
  name_st hx hfr h0 zImg (by decide) (zero_at hx.img) List.length_replicate

theorem tabs_kw (hpre : Pre m) (hx : PX m) : TabsAp (KW m) 3032 :=
  ⟨img_kw hpre hx rcImg (by decide) (by decide), img_kw hpre hx m0Img (by decide) (by decide),
    img_kw hpre hx m1Img (by decide) (by decide), img_kw hpre hx eImg (by decide) (by decide)⟩

theorem z_kw (hpre : Pre m) (hx : PX m) : Apart (tbl zL) 200 (KW m) 3032 :=
  img_kw hpre hx zImg (by decide) (by decide)

theorem tabs_fresh (hx : PX m) {st : MachineState} (hB : XB m i d0 st) {p : BitVec 64} {n : Nat} (hn : 0 < n)
    (hnw : NoWrap p n) (hf : ∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none) : TabsAp p n :=
  ⟨img_fresh hB (ImageFacts.keccakF_tables hx.img).1 rcBytes_length (by decide) hn hnw hf,
    img_fresh hB (ImageFacts.permute_masks hx.img).1 m0_len (by decide) hn hnw hf,
    img_fresh hB (ImageFacts.permute_masks hx.img).2 m1_len (by decide) hn hnw hf,
    img_fresh hB (ImageFacts.hashMany_end hx.img) e_len (by decide) hn hnw hf⟩

theorem z_fresh (hx : PX m) {st : MachineState} (hB : XB m i d0 st) {p : BitVec 64} {n : Nat} (hn : 0 < n)
    (hnw : NoWrap p n) (hf : ∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none) : Apart (tbl zL) 200 p n :=
  img_fresh hB (zero_at hx.img) List.length_replicate (by decide) hn hnw hf

/-- **A `hash_many` call** from a walk's leaf: `hash_many(dat, dl, 64, zero state, out, ol)`, its stack the window
`KW`. Back with the digests (`Done`), the bytes outside `out` and the window kept, the callee-saved registers. -/
theorem hm_call {k ret : Nat} {env : Env}
    (hhm : Spec (Labels.label X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a.sym) HashMany.Pre HashMany.Post)
    (hL : Lab) (hpre : Pre m) (hx : PX m) (h0 : NewCall0XComp.M0 m i d0) {st st1 : MachineState}
    (hB : XB m i d0 st) {Y : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem st1.data.dmem Y)
    (hY : ∀ q, Y q → InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df)
    (hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8) {dat out : BitVec 64} {dl ol : Nat}
    (hrdi : reg st1.data .rdi = dat) (hrsi : (reg st1.data .rsi).toNat = dl)
    (hrdx : reg st1.data .rdx = BitVec.ofNat 64 64) (hrcx : reg st1.data .rcx = tbl zL)
    (hr8 : reg st1.data .r8 = out) (hr9 : (reg st1.data .r9).toNat = ol)
    (hoA : ol % 32 = 0) (hoL : ol < 2 ^ 63) (hdE : dl = ol / 32 * 64)
    (hdM : Mapped st1.data.dmem dat dl) (hdN : NoWrap dat dl) (hdL : dat.toNat + dl < 2 ^ 64)
    (hoM : Mapped st1.data.dmem out ol) (hoN : NoWrap out ol)
    (hdK : Apart dat dl (KW m) 3032) (hoK : Apart out ol (KW m) 3032) (hdO : Apart dat dl out ol)
    (hsO : Apart (tbl zL) 200 out ol) (htO : TabsAp out ol)
    (hpc : Stop.Ok env k st1 (.call X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a.sym ret))
    {Rr : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + ret) → rspOf st2.data = SP m →
      BytesAt st1.data.dmem (tbl zL) (List.replicate 200 0) → HashMany.Done st1.data st2.data.dmem (ol / 32) →
      SameOutside st1.data.dmem st2.data.dmem (fun q => InRange out ol q ∨ InRange (KW m) 3024 q) →
      Kept st1.data.dmem st2.data.dmem → st2.data.df = st1.data.df →
      (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) → Eventually (stepX) Rr st2) :
    Eventually (stepX) Rr st1 := by
  have hkw := kw_nat hpre
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hfr1 : Fr m d0 st1.data.dmem := (hB.fr.trans hf1).mono fun q hq => hq.elim id (hY q)
  have hz := z_st hx hfr1 h0
  have hzM : Mapped st1.data.dmem (tbl zL) 200 := by
    have := Mapped.of_bytesAt hz
    rwa [List.length_replicate] at this
  have hT : HashMany.T st1.data = KW m := by unfold HashMany.T KW; rw [hsp1]
  have eO : HashMany.olenOf st1.data = ol := hr9
  have eD : HashMany.dlenOf st1.data = dl := hrsi
  have eL : HashMany.lenOf st1.data = 64 := by
    unfold HashMany.lenOf; rw [show st1.data.regs.get64 .rdx = _ from hrdx]; rfl
  have edat : HashMany.datOf st1.data = dat := hrdi
  have est : HashMany.stOf st1.data = tbl zL := hrcx
  have eout : HashMany.outOf st1.data = out := hr8
  have eN : HashMany.nOf st1.data = ol / 32 := by unfold HashMany.nOf; rw [eO]
  have hkm := kw_map hpre hB hk01
  have hD : Desc st1.data (KW m) 3032 := by
    refine ⟨by rw [eO]; exact hoA, by rw [eO]; exact hoL, by rw [eD, eN, eL]; exact hdE, by rw [edat, eD]; exact hdM,
      by rw [edat, eD]; exact hdN, by rw [edat, eD]; exact hdL, by rw [est]; exact hzM, by rw [est]; exact hL.z.nw,
      by rw [eout, eO]; exact hoM, by rw [eout, eO]; exact hoN, ?_, ?_, hkm.1, hkm.2,
      hdf1.trans (hB.cf.df.trans hpre.df), by rw [edat, eD]; exact hdK, by rw [est]; exact z_kw hpre hx,
      by rw [eout, eO]; exact hoK, by rw [edat, eD, eout, eO]; exact hdO, by rw [est, eout, eO]; exact hsO,
      tabs_st hx hL hfr1 h0, tabs_kw hpre hx, by rw [eout, eO]; exact htO⟩
    · rw [hsp1, hR8, hkw.1]; omega
    · rw [hsp1, hR8, hkw.1]; omega
  refine call_leaf hpc hhm (pre_of hD) fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hdone, hfr2, hsv⟩ := hQ
  rw [eN] at hdone
  refine cont st2 hpc2 (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl) hz hdone (hfr2.mono fun q hq => ?_) hsv.2.1
    hsv.2.2 hsv.1
  unfold HashMany.Wr at hq
  rwa [eN, eout, hT, show 32 * (ol / 32) = ol by omega] at hq

omit [XHostV] in
/-- The registry through `hash_many`'s change. -/
theorem live_hm (hpre : Pre m) {d1 d2 : DataMem} {out : BitVec 64} {ol : Nat} (hoN : NoWrap out ol)
    (hoG : ol = 0 ∨ Apart out ol base size)
    (hf : SameOutside d1 d2 fun q => InRange out ol q ∨ InRange (KW m) 3024 q) : live d2 = live d1 := by
  obtain ⟨g0, -, g2, g3, -, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have kG := hpre.kG
  unfold Apart at kG
  have hkw := kw_nat hpre
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  have hrg := hoG
  unfold Apart at hrg
  have hoN' := hoN
  unfold NoWrap at hoN'
  refine live_congr fun j hj => hf _ fun hy => ?_
  rcases hy with hy | hy
  · rw [inRange_iff hoN', toNat_add_ofNat _ _ (by omega)] at hy
    omega
  · rw [inRange_iff (by omega_only [hkw.1, g0, g3, hK]), hkw.1, toNat_add_ofNat _ _ (by omega)] at hy
    omega_only [hy, kG, g0, g2, g3, hK, hj, hkw.2]

omit [XHostV] in
/-- **`hash_many`'s change**: `out` covered by `L`, the window data memory at the head. -/
theorem chg_hm (hpre : Pre m) {st : MachineState} (hB : XB m i d0 st) {d1 d2 : DataMem} {out : BitVec 64} {ol : Nat}
    {L : List (BitVec 64 × Nat)} (hcov : ∀ q, InRange out ol q → ∃ x ∈ L, InRange x.1 x.2 q)
    (hLnw : ∀ x ∈ L, NoWrap x.1 x.2) (hoN : NoWrap out ol) (hoG : ol = 0 ∨ Apart out ol base size)
    (hf : SameOutside d1 d2 fun q => InRange out ol q ∨ InRange (KW m) 3024 q) (hk : Kept d1 d2) :
    Chg d0 d1 d2 L fun q => InRange out ol q ∨ InRange (KW m) 3024 q := by
  obtain ⟨g0, -, -, g3, -, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkw := kw_nat hpre
  have hlv := live_hm hpre hoN hoG hf
  refine ⟨hf, fun q hq => ?_, fun q hq _ => hk q hq, fun q _ _ => by rw [hlv], hLnw⟩
  rcases hq with hq | hq
  · exact .inr (.inr (.inr (hcov q hq)))
  · rw [inRange_iff (by omega_only [hkw.1, g0, g3, hK]), hkw.1] at hq
    exact .inl (win_d0' hpre hB (s := 3024) (by omega) (by omega_only [hq, hkw.2]))

omit [XHostV] in
/-- **`XB` through a walk and `hash_many`** writing a range fresh since the head. -/
theorem xb_hm (hpre : Pre m) {st st1 st2 : MachineState} (hB : XB m i d0 st) {Y : BitVec 64 → Prop}
    (hf1 : SameOutside st.data.dmem st1.data.dmem Y)
    (hY : ∀ q, Y q → InRange (Z m) (stack + KS + 8) q ∨ InRange base size q ∨ d0.get? q = none)
    (hP : ∀ q, Y q → ∀ o ∈ xbO, q.toNat < (R m).toNat + o ∨ (R m).toNat + o + 8 ≤ q.toNat)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hlv1 : live st1.data.dmem = live st.data.dmem)
    {out : BitVec 64} {ol : Nat} (hfo : ∀ j < ol, d0.get? (out + BitVec.ofNat 64 j) = none)
    (hoG : ol = 0 ∨ Apart out ol base size) (hoN : NoWrap out ol)
    (hf2 : SameOutside st1.data.dmem st2.data.dmem fun q => InRange out ol q ∨ InRange (KW m) 3024 q)
    (hk2 : Kept st1.data.dmem st2.data.dmem) (hdf : st2.data.df = st.data.df) (hsp : rspOf st2.data = SP m) :
    XB m i d0 st2 ∧ live st2.data.dmem = live st.data.dmem := by
  obtain ⟨g0, -, g2, g3, g4, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkw := kw_nat hpre
  have hkwN : (KW m).toNat + 3024 ≤ 2 ^ 64 := by omega_only [hkw.1, g0, g3, hK]
  have hlv2 := live_hm hpre hoN hoG hf2
  refine ⟨xb_move hpre hB (hf1.trans hf2) (fun q hq => ?_) (fun q hq o ho => ?_) (hB.kp.trans (hk1.trans hk2)) hdf
    hsp (fun q _ => by rw [hlv2, hlv1]), by rw [hlv2, hlv1]⟩
  · rcases hq with hq | hq | hq
    · exact hY q hq
    · exact .inr (.inr (fresh_at hfo hq))
    · rw [inRange_iff hkwN, hkw.1] at hq
      exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
  · have h8 : o + 8 ≤ 3392 ∧ 832 ≤ o := by
      simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
    rcases hq with hq | hq | hq
    · exact hP q hq o ho
    · have := fresh_out hpre hB hfo hq; omega
    · rw [inRange_iff hkwN, hkw.1] at hq; omega

/-- **`YD` through a change** outside the frame from 16, its blocks apart from the inputs', the running chains' and
the hints'; the frame's words kept. -/
theorem yd_out (hpre : Pre m) {f : Nat} {st st' : MachineState} (h : YD m i d0 f st) (hB : XB m i d0 st')
    {L : List (BitVec 64 × Nat)} {Y : BitVec 64 → Prop} (c : Chg d0 st.data.dmem st'.data.dmem L Y)
    (hY : ∀ q, Y q → q.toNat < (R m).toNat + 16 ∨ (R m).toNat + 3392 ≤ q.toNat)
    (hL : ∀ x ∈ L, Apart (ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96))
      (capAt st.data.dmem (SP m + BitVec.ofNat 64 96) * 1) x.1 x.2 ∧
      Apart (pR m st.data.dmem) (cR m st.data.dmem * 8) x.1 x.2 ∧
      ∀ y ∈ HB m i st.data.dmem, y.2 ≠ 0 → Apart y.1 y.2 x.1 x.2)
    (hr : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q) :
    YD m i d0 f st' ∧ HB m i st'.data.dmem = HB m i st.data.dmem ∧
      ∀ o, 16 + o + 8 ≤ 3392 →
        word st'.data.dmem (SP m + BitVec.ofNat 64 o) = word st.data.dmem (SP m + BitVec.ofNat 64 o) := by
  have hyk := yk_out hY
  have hw : ∀ o, 16 + o + 8 ≤ 3392 →
      word st'.data.dmem (SP m + BitVec.ofNat 64 o) = word st.data.dmem (SP m + BitVec.ofNat 64 o) := fun o ho =>
    kf_word hpre c.sf (kf_out hY ho)
  obtain ⟨hH, hb⟩ := hat_chg hpre h.yr.yb c hyk fun x hx => (hL x hx).2.2
  have h32 := hw 32 (by decide)
  have h40 := hw 40 (by decide)
  have hh : KB st.data.dmem st'.data.dmem (SP m + BitVec.ofNat 64 96) 24 := kf_get hpre c.sf (kf_out hY (by decide))
  have hp96 : ptrAt st'.data.dmem (SP m + BitVec.ofNat 64 96) = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 96) :=
    (hdr_at hh (Nat.le_refl _)).2.1
  refine ⟨⟨⟨yb_chg hpre h.yr.yb hB hH c.sf hyk h.yr.yb.lt, (hw 48 (by decide)).trans h.yr.f48, ?_, h.yr.ne,
    rb_chg c h.yr.rb h32 h40 hb fun x hx => (hL x hx).2.1⟩, by rw [hr .r14 (by simp)]; exact h.r14,
    kf_ds hpre c.sf (kf_out hY (o := 1216) (n := 16 * 58) (by decide)) h.ends,
    dv_chg c h.dv hh h32 h40 hb fun x hx => (hL x hx).1, by rw [hr .rbx (by simp), hp96]; exact h.rbx,
    by rw [hw 56 (by decide), hw 96 (by decide)]; exact h.w56, by rw [hw 128 (by decide)]; exact h.w128,
    by rw [hr .r12 (by simp)]; exact h.r12⟩, hb, hw⟩
  rw [hr .r13 (by simp), h.yr.r13]
  unfold pR
  rw [h32]

theorem ob_keep {d d' : DataMem} {p : BitVec 64} {n : Nat} (hO : OB m i d0 d p n) (hk : Kept d d')
    (hlv : live d' p = live d p) (hb : HB m i d' = HB m i d) : OB m i d0 d' p n :=
  ⟨fbKeep hO.1 hk hlv, by rw [hb]; exact hO.2⟩

end

end X86.Pilot.NewCall0XChHm
