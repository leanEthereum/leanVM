module

public import X86.Pilot.FvPOutB

/-!
# `leanvm_fv_prove`: the claims' length and bytes written

`sB`: from 1621 with RAX the claims' length shifted up 32 bits, the walk `wB` writes the length's four bytes at the
output and saves the claims' buffer at 32; then `memcpy` copies the claims after them (`memcpyCall`).
-/

namespace X86.Pilot.FvPOut

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees X86.Pilot.DropKit
open X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPOutWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

/-- The length's word as the walk computes it. -/
theorem u32_val {cl : Nat} (h : cl < 2 ^ 32) :
    UnOp.apply .trunc .W32 (BinOp.apply .shr .W64 (BitVec.ofNat 64 cl <<< 32) (BitVec.ofNat 64 32)) =
      BitVec.ofNat 64 cl := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [UnOp.apply, BinOp.apply, hs, low, ext]
  have e : ∀ (x : BitVec 64) (s : Nat), (x.ushiftRight s).toNat = x.toNat >>> s := fun _ _ => rfl
  apply BitVec.eq_of_toNat_eq
  simp only [Width.bits, BitVec.toNat_setWidth, e, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

/-- Its four bytes. -/
theorem u32_bytes {cl : Nat} (h : cl < 2 ^ 32) :
    (List.range 4).map (byteOf (BitVec.ofNat 64 cl)) = ToBytes.u32le cl := by
  unfold ToBytes.u32le
  refine List.map_congr_left fun t _ => ?_
  unfold byteOf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.pow_mul]

section
variable [XHost] [AllocModel]
variable {k K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHost] [AllocModel] in
theorem wfa {d : DataMem} {ws : List (Nat × BitVec 64)} (h : WordsAt d (G m) ws) {o : Nat} {v : BitVec 64}
    (hv : (o, v) ∈ ws) : word d (fa m o) = v := h _ hv

/-- The walk's environment with the output's first word as region 1. -/
def EB (m d : MachineData) (ret : BitVec 64) : Sym.Env :=
  Sym.Env.ofMachine d [(G m - 16#64, 19680), (oP m, 4)] (fun _ => 0) ret

/-- **The claims' length and bytes written**, from 1621. -/
theorem sB (hp : Placed code k) (hpre : Pre K Kn M m) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {ps : List Pd} {ws : List (Nat × BitVec 64)} {st : MachineState} (hT : TP k K m 1621 ps ws st) (hws : WsOk ws)
    {cp : BitVec 64} {cb : List UInt8} (h256 : (256, oP m) ∈ ws) (h6392 : (6392, cp) ∈ ws)
    (hrax : reg st.data .rax = BitVec.ofNat 64 cb.length <<< 32) (hrdx : reg st.data .rdx = BitVec.ofNat 64 cb.length)
    (h32 : cb.length < 2 ^ 32) (hle : 4 + cb.length ≤ oN m) (hcb : BytesAt st.data.dmem cp cb)
    (hcn : NoWrap cp cb.length) (hcf : ∀ i < cb.length, m.dmem.get? (cp + BitVec.ofNat 64 i) = none)
    (hpos : 0 < cb.length) {R : MachineState → Prop}
    (cont : ∀ st', TP k K m 1631 ps ws st' → (∀ r, calleeSaved r = true → r ≠ .r12 → reg st'.data r = reg st.data r) →
      reg st'.data .r12 = oP m + BitVec.ofNat 64 (4 + cb.length) → word st'.data.dmem (fa m 32) = cp →
      BytesAt st'.data.dmem (oP m) (ToBytes.u32le cb.length ++ cb) →
      SameOutside st.data.dmem st'.data.dmem (Scr K m) → Eventually stepX R st') : Eventually stepX R st := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := nums hpre
  have hk := hT.bd.kept
  have hoN := hpre.oNw
  rw [NoWrap] at hoN
  have r0 := reg0 hpre hk
  have h16 : (G m - 16#64).toNat = (rspOf m).toNat - 19672 := by
    rw [toNat_below (by rw [n5]; omega), n5]; omega
  have hom : Mapped st.data.dmem (oP m) 4 := (hpre.oMap.mono (by omega)).of_kept hk
  have hwf : (EB m st.data (Host.addrOf (k + 1631)).toBitVec).WF :=
    Env.wf_of ⟨r0, ⟨hom, by show NoWrap (oP m) 4; unfold NoWrap; omega⟩, trivial⟩
    (List.pairwise_pair.mpr (by show Apart (G m - 16#64) 19680 (oP m) 4; unfold Apart; rw [h16]; rw [n4] at n6; omega))
  have hl0 : ∀ o, o + 8 ≤ 19680 → (EB m st.data (Host.addrOf (k + 1631)).toBitVec).load 0 o 8 =
      word st.data.dmem (G m - 16#64 + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl r0.1 ho
  have hfa : ∀ o, G m - 16#64 + BitVec.ofNat 64 (o + 16) = fa m o := fun o => by
    unfold fa; rw [Nat.add_comm o 16, add_ofNat_add, BitVec.sub_add_cancel]
  have hw256 : word st.data.dmem (fa m 256) = oP m := wfa hT.ws h256
  have hw6392 : word st.data.dmem (fa m 6392) = cp := wfa hT.ws h6392
  have hm : Match (EB m st.data (Host.addrOf (k + 1631)).toBitVec) SB st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hT.bd.rsp.trans (by
      show G m = (Sym.ptr 0 16).eval (EB m st.data (Host.addrOf (k + 1631)).toBitVec)
      rw [show (Sym.ptr 0 16).eval (EB m st.data (Host.addrOf (k + 1631)).toBitVec) =
        G m - 16#64 + BitVec.ofInt 64 16 from rfl]
      bv_omega),
      trivial⟩ trivial trivial ⟨by
        show (EB m st.data (Host.addrOf (k + 1631)).toBitVec).load 0 272 8 =
          (EB m st.data (Host.addrOf (k + 1631)).toBitVec).base 1 + BitVec.ofInt 64 0
        rw [hl0 272 (by decide), hfa 256, hw256,
          Env.base_eq (show (EB m st.data (Host.addrOf (k + 1631)).toBitVec).regions[1]? = some (oP m, 4) from rfl)]
        simp, trivial⟩
  ok_split fB with rg c0 ww kp di si dx r12f l48 wr
  refine walk_then hp wB hwf (by walk_ret) hT.pc hm ⟨fun st1 hh => ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh
  have hsp1 : rspOf st1.data = G m - 8#64 := (hm1.regs .rsp _ c0).trans (by
    show G m - 16#64 + BitVec.ofInt 64 8 = _; bv_omega)
  have hs1 : SameOutside st.data.dmem st1.data.dmem (Scr K m) := (hm1.sameOutside_within hwf ww).mono
    fun q ⟨p, hp', b, sz, hb, h1, h2⟩ => by
      rw [scr_iff hpre]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      all_goals
        change [(G m - 16#64, 19680), (oP m, 4)][_]? = some (b, sz) at hb
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at h1 h2
      · rw [h16] at h1 h2; omega
      · rw [h16] at h1 h2; omega
      · omega
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  -- The length's bytes and the saved buffer.
  have hwr : ∀ i < 4, findWrite 1 (0 + i) wB.S0.mem =
      some (.un .trunc .W32 (.bin .shr .W64 (.reg .rax) (.lit 32)), i) := fun i hi =>
    beq_iff_eq.mp (List.all_eq_true.mp wr i (List.mem_range.mpr hi))
  have hu := hm1.bytesAt_write (r := 1) (o := 0) (n := 4) (b := oP m) (sz := 4) rfl (Nat.le_refl _) hwr
  rw [show (Sym.un .trunc .W32 (.bin .shr .W64 (.reg .rax) (.lit 32))).eval
      (EB m st.data (Host.addrOf (k + 1631)).toBitVec) =
    UnOp.apply .trunc .W32 (BinOp.apply .shr .W64 (reg st.data .rax) (BitVec.ofNat 64 32)) from rfl, hrax,
    u32_val h32, u32_bytes h32, BitVec.add_zero] at hu
  have hw32 : word st1.data.dmem (fa m 32) = cp := by
    have h := hm1.word hwf (r := 0) (o := 48) (sz := 19680) (by rw [rg]; rfl) rfl (by decide)
    rw [hfa 32, l48] at h
    rw [h]
    exact (hl0 6408 (by decide)).trans ((congrArg _ (hfa 6392)).trans hw6392)
  -- The copy.
  have hdi : Memcpy.dst st1.data = 4#64 + oP m := (hm1.regs .rdi _ di).trans (by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 4) ((EB m st.data (Host.addrOf (k + 1631)).toBitVec).load 0 272 8) = _
    rw [hl0 272 (by decide), hfa 256, hw256]; simp [BinOp.apply])
  have hsi : Memcpy.src st1.data = cp := (hm1.regs .rsi _ si).trans
    ((hl0 6408 (by decide)).trans ((congrArg _ (hfa 6392)).trans hw6392))
  have hcl : cb.length < 2 ^ 64 := by omega
  have hdx : Memcpy.len st1.data = cb.length := by
    unfold Memcpy.len; rw [show reg st1.data .rdx = _ from (hm1.regs .rdx _ dx).trans hrdx, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hcl]
  have h4 : (4#64 + oP m).toNat = (oP m).toNat + 4 := by rw [BitVec.add_comm]; exact toNat_add_ofNat _ _ (by omega)
  refine memcpyCall hpre hmc hT hws hpc1 hsp1 hs1 hk1 hm1.df (by rw [hdi, h4]; omega) (by rw [hdi, hdx, h4]; omega)
    (by rw [hsi, hdx]; exact (Mapped.of_bytesAt hcb).of_kept hk1) (by rw [hsi, hdx]; exact hcn)
    (by rw [hsi, hdx]; exact hcf) (by rw [hdx]; exact hpos) fun st' hT' hpost hsc => ?_
  obtain ⟨hcp, -, hso, hsv⟩ := hpost
  rw [hdi, hdx, hsi] at hcp
  rw [hdi, hdx] at hso
  have hz : (Memcpy.zone st1.data).toNat = (rspOf m).toNat - 19704 := by
    have h8 : (G m - 8#64).toNat = (rspOf m).toNat - 19664 := by
      rw [BitVec.toNat_sub, n5]; simp only [BitVec.toNat_ofNat]; omega
    unfold Memcpy.zone; rw [hsp1, toNat_below (by rw [h8]; omega), h8]; omega
  have hcb1 : BytesAt st1.data.dmem cp cb := fun i hi => by
    rw [hs1 _ (fresh_notScr hpre (hcf i hi))]; exact hcb i hi
  refine cont st' hT' (fun r hr hne => ?_) ?_ ?_ (BytesAt.append (fun i hi => ?_) ?_) hsc
  · refine (hsv.1 r hr).trans (hm1.regs r (.reg r) ?_)
    have hk' := List.all_eq_true.mp kp
    cases r <;> first | exact absurd rfl hne | exact absurd hr (by decide) | exact beq_iff_eq.mp (hk' _ (by simp))
  · refine (hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ r12f).trans ?_)
    show BinOp.apply .add .W64 (BitVec.ofNat 64 4)
      (BinOp.apply .add .W64 ((EB m st.data (Host.addrOf (k + 1631)).toBitVec).load 0 272 8) (reg st.data .rdx)) = _
    rw [hl0 272 (by decide), hfa 256, hw256, hrdx]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [add_ofNat_add]
    ac_rfl
  · rw [← hw32]
    refine word_congr fun i hi => hso _ ?_
    have hq : (fa m 32 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 19656 + 32 + i := by
      rw [show fa m 32 = G m + BitVec.ofNat 64 32 from rfl, ← add_ofNat_add, toNat_add_ofNat _ _ (by rw [n5]; omega),
        n5]
      omega
    rintro (h | h)
    · rw [inRange_iff (by rw [h4]; omega), h4, hq] at h; rcases n6 with h6 | h6 <;> rw [n4] at h6 <;> omega
    · rw [inRange_iff (by rw [hz]; omega), hz, hq] at h; omega
  · have hi4 : i < 4 := by simpa [ToBytes.u32le] using hi
    have hq : (oP m + BitVec.ofNat 64 i).toNat = (oP m).toNat + i := toNat_add_ofNat _ _ (by omega)
    rw [hso _ ?_]
    · exact hu i hi
    · rintro (h | h)
      · rw [inRange_iff (by rw [h4]; omega), h4, hq] at h; omega
      · rw [inRange_iff (by rw [hz]; omega), hz, hq] at h; rcases n6 with h6 | h6 <;> rw [n4] at h6 <;> omega
  · have hmap : Mapped st'.data.dmem (4#64 + oP m) cb.length :=
      (mapped_sub hpre.oMap hpre.oNw (by rw [h4]; omega) (by rw [h4]; omega)).of_kept (hk.trans (hk1.trans hsv.2.1))
    rw [show oP m + BitVec.ofNat 64 (ToBytes.u32le cb.length).length = 4#64 + oP m by
      simp [ToBytes.u32le, BitVec.add_comm]]
    exact bytesAt_of_bytesOf hmap (by rw [hcp, bytesOf_of_bytesAt hcb1])

end

end

end X86.Pilot.FvPOut
