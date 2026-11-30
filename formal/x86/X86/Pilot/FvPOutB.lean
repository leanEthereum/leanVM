module

public import X86.Pilot.FvPOutOk
public import X86.Pilot.Memcpy

/-!
# `leanvm_fv_prove`: the output's copies

`memcpyCall`: a `memcpy` from a point, after a walk writing within `Scr`, its destination within the output and its
source bytes not data memory at the entry: a point at the return, its writes within `Scr`. `s1631`: the proof's bytes
copied after the claims' (`w1631`), the output whole.
-/

namespace X86.Pilot.FvPOut

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.DropKit
open X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOutWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel]
variable {k K Kn : Nat} {M : Ms} {m : MachineData}

/-- A byte not data memory at the entry is not `Scr`. -/
theorem fresh_notScr (hpre : Pre K Kn M m) {q : BitVec 64} (h : m.dmem.get? q = none) : ¬Scr K m q := by
  intro hc
  rw [scr_iff hpre] at hc
  obtain ⟨n1, n2, n3, n4, n5, -, n7, -⟩ := nums hpre
  have hd : (m.dmem.get? q).isSome := by
    rcases hc with h' | h' | h'
    · exact win_data hpre (by rw [n4]; omega)
    · exact win_data hpre (by rw [n4]; omega)
    · exact in_mapped hpre.oMap ((inRange_iff n7).mpr h')
  rw [h] at hd
  cases hd

/-- **A `memcpy` from a point.** -/
theorem memcpyCall {i j : Nat} (hpre : Pre K Kn M m) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {ps : List Pd} {ws : List (Nat × BitVec 64)} {st st1 : MachineState} (hT : TP k K m j ps ws st) (hws : WsOk ws)
    {env : Sym.Env} (hpc : Stop.Ok env k st1 (.call "memcpy" i)) (hsp : rspOf st1.data = G m - 8#64)
    (hs1 : SameOutside st.data.dmem st1.data.dmem (Scr K m)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hd1 : (oP m).toNat ≤ (Memcpy.dst st1.data).toNat)
    (hd2 : (Memcpy.dst st1.data).toNat + Memcpy.len st1.data ≤ (oP m).toNat + oN m)
    (hsm : Mapped st1.data.dmem (Memcpy.src st1.data) (Memcpy.len st1.data))
    (hsn : NoWrap (Memcpy.src st1.data) (Memcpy.len st1.data))
    (hsf : ∀ i < Memcpy.len st1.data, m.dmem.get? (Memcpy.src st1.data + BitVec.ofNat 64 i) = none)
    (hpos : 0 < Memcpy.len st1.data) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m i ps ws st' → Memcpy.Post st1.data st'.data →
      SameOutside st.data.dmem st'.data.dmem (Scr K m) → Eventually stepX R st') : Eventually stepX R st1 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := nums hpre
  have hk := hT.bd.kept.trans hk1
  have hal := hpre.al
  have h8 : (G m - 8#64).toNat = (rspOf m).toNat - 19664 := by
    rw [BitVec.toNat_sub, n5]; simp only [BitVec.toNat_ofNat]; omega
  have hz : (Memcpy.zone st1.data).toNat = (rspOf m).toNat - 19704 := by
    unfold Memcpy.zone; rw [hsp, toNat_below (by rw [h8]; omega), h8]; omega
  have hdm0 : Mapped m.dmem (Memcpy.dst st1.data) (Memcpy.len st1.data) := mapped_sub hpre.oMap hpre.oNw hd1 hd2
  have hzm0 : Mapped m.dmem (Memcpy.zone st1.data) 48 :=
    mapped_sub hpre.stk.wMap hpre.stk.wNw (by rw [hz, n4]; omega) (by rw [hz, n4]; omega)
  have pre : Memcpy.Pre st1.data :=
    { dMap := hdm0.of_kept hk
      dNw := by unfold NoWrap; omega
      sMap := hsm
      sNw := hsn
      ds := (ByteVecKit.fresh_apart hsf hsn hdm0 hpos hpos).symm
      zMap := hzm0.of_kept hk
      zNw := by unfold NoWrap; rw [hz]; omega
      dz := by unfold Apart; rw [hz]; omega
      sz := ByteVecKit.fresh_apart hsf hsn hzm0 hpos (by decide)
      al := by rw [hsp, h8]; omega
      df := hdf1.trans (hT.bd.df.trans hpre.stk.df) }
  refine call_leaf hpc hmc pre fun st' hpc' hsp' hpost => ?_
  have hpost' := hpost
  obtain ⟨-, -, hso, hsv⟩ := hpost
  have hsc : SameOutside st.data.dmem st'.data.dmem (Scr K m) := (hs1.trans hso).mono fun q hq => by
    rcases hq with hq | hq | hq
    · exact hq
    · rw [inRange_iff pre.dNw] at hq
      rw [scr_iff hpre]
      omega
    · rw [inRange_iff (by rw [hz]; omega), hz] at hq
      rw [scr_iff hpre]
      omega
  have hk' : Kept m.dmem st'.data.dmem := hk.trans hsv.2.1
  have hdf' : st'.data.df = st.data.df := hsv.2.2.trans hdf1
  have hsp'' : rspOf st'.data = G m := by rw [hsp', hsp]; exact BitVec.sub_add_cancel _ _
  refine cont st' ⟨hpc', Body.step hpre hT.bd st'.pc hsp'' (hdf'.trans hT.bd.df) (hsc.mono fun q hq => .inl hq) hk',
    hT.own.walk hpre hsc hk' hdf', hT.ws.keep hsc fun w hw x hx => ?_⟩ hpost' hsc
  have := hws w hw
  rw [← add_ofNat_add]
  exact fun h => frame_notChg hpre (by omega) (by omega) (.inl h)

omit [XHost] [AllocModel] in
theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    bytesOf d a bs.length = bs := by
  refine List.ext_getElem (by simp [bytesOf]) fun i h1 h2 => ?_
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

omit [XHost] [AllocModel] in
theorem bytesAt_of_bytesOf {d : DataMem} {a : BitVec 64} {bs : List UInt8} (hm : Mapped d a bs.length)
    (h : bytesOf d a bs.length = bs) : BytesAt d a bs := fun i hi => by
  have hs := hm i hi
  have e := congrArg (fun l => l[i]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range hi, Option.map_some] at e
  rw [List.getElem?_eq_getElem hi] at e
  cases hg : d.get? (a + BitVec.ofNat 64 i) with
  | none => rw [hg] at hs; cases hs
  | some x => rw [hg] at e; simp only [Option.getD_some, Option.some.injEq] at e; rw [e]

/-- The call slot is `Scr`. -/
theorem slot_scr (hpre : Pre K Kn M m) {q : BitVec 64} (h : InRange (G m - 8#64) 8 q) : Scr K m q := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have h8 : (G m - 8#64).toNat = (rspOf m).toNat - 19664 := by
    rw [BitVec.toNat_sub, n5]; simp only [BitVec.toNat_ofNat]; omega
  rw [inRange_iff (by rw [h8]; omega), h8] at h
  rw [scr_iff hpre]
  omega

/-- **The proof's bytes copied**, at 1631: R12 the output past the claims, R14 and R15 the proof's buffer and length. -/
theorem s1631 (hp : Placed code k) (hpre : Pre K Kn M m) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {ps : List Pd} {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1631 ps ws st) (hws : WsOk ws)
    {pp : BitVec 64} {ob pb : List UInt8} (h12 : reg st.data .r12 = oP m + BitVec.ofNat 64 ob.length)
    (h14 : reg st.data .r14 = pp) (h15 : reg st.data .r15 = BitVec.ofNat 64 pb.length)
    (hob : BytesAt st.data.dmem (oP m) ob) (hlen : ob.length + pb.length ≤ oN m)
    (hpb : BytesAt st.data.dmem pp pb) (hpn : NoWrap pp pb.length)
    (hpf : ∀ i < pb.length, m.dmem.get? (pp + BitVec.ofNat 64 i) = none) (hpos : 0 < pb.length)
    {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1635 ps ws st' → CS st st' → BytesAt st'.data.dmem (oP m) (ob ++ pb) →
      word st'.data.dmem (fa m 32) = word st.data.dmem (fa m 32) → Eventually stepX R st') :
    Eventually stepX R st := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := nums hpre
  have hk := hT.bd.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 1635)).toBitVec
  have hm := E_match hT.bd.rsp (Host.addrOf (k + 1635)).toBitVec
  ok_split f1631 with c0 v0 k0 di si dx
  refine walk_then hp w1631 hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh
  have hsp1 : rspOf st1.data = G m - 8#64 := (hm1.regs .rsp _ c0).trans ((E_base _ _ _ 8).trans (by bv_omega))
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m - 8#64) 8) := by
    have h := hm1.sameOutside_range hwf v0 (r := 0) (sz := 19680) (lo := 8) (hi := 16) rfl
      ((reg0 hpre hk).2.mono (by decide)) (by decide)
    rw [show G m - 16#64 + BitVec.ofNat 64 8 = G m - 8#64 by bv_omega] at h
    exact h
  have hdi : Memcpy.dst st1.data = oP m + BitVec.ofNat 64 ob.length := (hm1.regs .rdi _ di).trans h12
  have hsi : Memcpy.src st1.data = pp := (hm1.regs .rsi _ si).trans h14
  have hpl : pb.length < 2 ^ 64 := by unfold NoWrap at hpn; have := hpos; omega
  have hdx : Memcpy.len st1.data = pb.length := by
    unfold Memcpy.len; rw [show reg st1.data .rdx = _ from (hm1.regs .rdx _ dx).trans h15, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hpl]
  have hoN : (oP m + BitVec.ofNat 64 ob.length).toNat = (oP m).toNat + ob.length :=
    toNat_add_ofNat _ _ (by omega)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  refine memcpyCall hpre hmc hT hws hpc1 hsp1 (hs1.mono fun q h => slot_scr hpre h) hk1 hm1.df
    (by rw [hdi, hoN]; omega) (by rw [hdi, hdx, hoN]; omega)
    (by rw [hsi, hdx]; exact (Mapped.of_bytesAt hpb).of_kept hk1) (by rw [hsi, hdx]; exact hpn)
    (by rw [hsi, hdx]; exact hpf) (by rw [hdx]; exact hpos) fun st' hT' hpost hsc => ?_
  obtain ⟨hcp, -, hso, hsv⟩ := hpost
  rw [hdi, hdx, hsi] at hcp
  rw [hdi, hdx] at hso
  have hpb1 : BytesAt st1.data.dmem pp pb := fun i hi => by
    rw [hs1 _ fun h => fresh_notScr hpre (hpf i hi) (slot_scr hpre h)]; exact hpb i hi
  have hob1 : BytesAt st1.data.dmem (oP m) ob := fun i hi => by
    rw [hs1 _ fun h => keepX hpre (.inl (inRange_add hpre.oNw (by omega))) (.inl h)]; exact hob i hi
  have hz' : (Memcpy.zone st1.data).toNat = (rspOf m).toNat - 19704 := by
    have h8 : (G m - 8#64).toNat = (rspOf m).toNat - 19664 := by
      rw [BitVec.toNat_sub, n5]; simp only [BitVec.toNat_ofNat]; omega
    unfold Memcpy.zone; rw [hsp1, toNat_below (by rw [h8]; omega), h8]; omega
  refine cont st' hT' (CS.trans (cs_of hm1 k0) hsv.1) (BytesAt.append (fun i hi => ?_) ?_) ?_
  rotate_left 2
  · refine word_congr fun i hi => ?_
    have hq : (fa m 32 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 19656 + 32 + i := by
      rw [show fa m 32 = G m + BitVec.ofNat 64 32 from rfl, ← add_ofNat_add, toNat_add_ofNat _ _ (by rw [n5]; omega),
        n5]
      omega
    rw [hso _ ?_, hs1 _ ?_]
    · intro h
      have h8 : (G m - 8#64).toNat = (rspOf m).toNat - 19664 := by
        rw [BitVec.toNat_sub, n5]; simp only [BitVec.toNat_ofNat]; omega
      rw [inRange_iff (by rw [h8]; omega), h8, hq] at h
      omega
    · rintro (h | h)
      · rw [inRange_iff (by rw [hoN]; omega), hoN, hq] at h; rcases n6 with h6 | h6 <;> rw [n4] at h6 <;> omega
      · rw [inRange_iff (by rw [hz']; omega), hz', hq] at h; omega
  · have hz : (Memcpy.zone st1.data).toNat = (rspOf m).toNat - 19704 := by
      have h8 : (G m - 8#64).toNat = (rspOf m).toNat - 19664 := by
        rw [BitVec.toNat_sub, n5]; simp only [BitVec.toNat_ofNat]; omega
      unfold Memcpy.zone; rw [hsp1, toNat_below (by rw [h8]; omega), h8]; omega
    have hq : (oP m + BitVec.ofNat 64 i).toNat = (oP m).toNat + i := toNat_add_ofNat _ _ (by omega)
    rw [hso _ ?_]
    · exact hob1 i hi
    · rintro (h | h)
      · rw [inRange_iff (by rw [hoN]; omega), hoN, hq] at h; omega
      · rw [inRange_iff (by rw [hz]; omega), hz, hq] at h
        rcases n6 with h6 | h6 <;> rw [n4] at h6 <;> omega
  · have hmap : Mapped st'.data.dmem (oP m + BitVec.ofNat 64 ob.length) pb.length :=
      (mapped_sub hpre.oMap hpre.oNw (by rw [hoN]; omega) (by rw [hoN]; omega)).of_kept
        (hk.trans (hk1.trans hsv.2.1))
    exact bytesAt_of_bytesOf hmap (by rw [hcp, bytesOf_of_bytesAt hpb1])

end

end

end X86.Pilot.FvPOut
