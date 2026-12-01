module

public import X86.Pilot.IsaFromIvBack
public import X86.Pilot.IsaFromEntry
public import X86.Pilot.SdModel
public import X86.Pilot.SdTail

/-!
# `Program::from`: the IV's hash

`kh_final`: `keccak_hash`'s state is `keccak256L` of the data (as `SdModel.final_eq_keccak256L`, from the zero state).
`ivHash`: from the call `keccak_hash(out + 128, ptr, len)` (`AtK`) back at 235 (`AtE`): the IV's four words at
`out + 128`, the vector's block (live, its capacity nonzero) to free, `stacked` as at `d2`. `Sd.TopOk` (no live block
ends at the top of the address space) makes the vector a slice `keccak_hash` takes.
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Model.Keccak
open X86.Pilot.HasherModel (keccak256L zeroState absorbL laneL finM updM xorBlock_congr)
open X86.Pilot.HashFromState (blk dataOf lenOf nbOf)
open X86.Pilot.KeccakF (rcL rhoL piL rcBytes rhoBytes piBytes rcBytes_length rhoBytes_length piBytes_length tbl)
open X86.Code.F.From_3aa22174

@[expose] public section

/-! ## The model -/

theorem kh_absorbN {d : MachineData} (hm : Mapped d.dmem (dataOf d) (lenOf d)) :
    ∀ q, q ≤ nbOf d → KeccakHash.absorbN d q = absorbL zeroState (bytesOf d.dmem (dataOf d) (lenOf d)) q
  | 0, _ => Vector.ext fun j hj => by simp [KeccakHash.absorbN, absorbL, zeroState]
  | q + 1, hq => by
    simp only [KeccakHash.absorbN, absorbL]
    rw [kh_absorbN hm q (by omega)]
    refine congrArg keccakF1600 (xorBlock_congr fun j hj => ?_)
    have hn : 136 * (q + 1) ≤ lenOf d := by
      have := Nat.div_mul_le_self (lenOf d) 136
      unfold nbOf at hq
      omega
    unfold blk laneL
    rw [SdModel.word_bytesOf hm (by omega)]

/-- **`keccak_hash` is Keccak-256** of the data's bytes. -/
theorem kh_final {d : MachineData} (hm : Mapped d.dmem (dataOf d) (lenOf d)) :
    KeccakHash.final d = keccak256L (bytesOf d.dmem (dataOf d) (lenOf d)) := by
  unfold KeccakHash.final keccak256L finM updM
  simp only [List.nil_append, HasherModel.bytesOf_length]
  rw [kh_absorbN hm _ (Nat.le_refl _)]
  exact congrArg keccakF1600 (xorBlock_congr fun j _ => SdModel.tailLane_eq d j)

section
variable [XHostV]

theorem stk_length (m : MachineData) : (stk m).length = 16 * nOf m := by
  simp [stk, stackedL]

/-- `stacked` complete is the model's. -/
theorem curF_full (m : MachineData) {i : Nat} (hi : i < 16 * nOf m) : curF m (nOf m) 0 i = (stk m).getD i 0 := by
  have hn : 0 < nOf m := by omega
  unfold curF stk stackedL
  simp only [show i % nOf m < nOf m from Nat.mod_lt _ hn, true_or, ite_true]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

theorem ivB_full (m : MachineData) : ivB m (16 * nOf m) = tagB ++ (stk m).flatMap le8 := by
  unfold ivB
  rw [List.take_of_length_le (by rw [stk_length]; exact Nat.le_refl _)]

theorem ivB_length (m : MachineData) : (ivB m (16 * nOf m)).length = 9 + 128 * nOf m := by
  rw [ivB_full, List.length_append, show tagB.length = 9 from rfl, List.length_flatMap]
  have h : ∀ l : List (BitVec 64), (l.map fun x => (le8 x).length).sum = 8 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.length_cons]
      simp only [le8, List.length_map, List.length_range]
      omega
  rw [h, stk_length]
  omega

theorem iv_eq (m : MachineData) : iv m = keccak256L (ivB m (16 * nOf m)) := by
  rw [ivB_full]
  rfl

end

/-! ## The call -/

section
variable [AllocModel] [XHostV]

/-- **Back from `keccak_hash`** (235): the IV at `out + 128`, the vector's block `p` (capacity word `cw`) to free. -/
structure AtE (k : Nat) (m : MachineData) (P : BitVec 64) (d2 : MachineData) (p cw : BitVec 64) (st : MachineState) :
    Prop where
  ip : st.pc = Host.addrOf (k + 235)
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 16
  rbx : reg st.data .rbx = cw
  r12 : reg st.data .r12 = p
  cf : CallFrame m (B G m) (ws2 m P) st.data
  full : M1 m P (curF m (nOf m) 0) d2
  fr : SameOutside m.dmem st.data.dmem (fun q => InRange (outOf m + BitVec.ofNat 64 128) 32 q ∨ Xk m q)
  ivw : ∀ j < 4, _root_.X86.word st.data.dmem (outOf m + BitVec.ofNat 64 (128 + 8 * j)) = (lane (iv m) j).toBitVec
  c0 : cw.toNat ≠ 0
  p0 : p ≠ 0
  lvp : live st.data.dmem p = some cw.toNat
  pM : Mapped st.data.dmem p cw.toNat
  pN : NoWrap p cw.toNat
  pG : Apart p cw.toNat base size
  pnone : ∀ i < cw.toNat, d2.dmem.get? (p + BitVec.ofNat 64 i) = none
  lv : ∀ q, (d2.dmem.get? q).isSome → live st.data.dmem q = live d2.dmem q
  cont : ∀ i < 16 * nOf m, _root_.X86.word st.data.dmem (P + BitVec.ofNat 64 (8 * i)) = (stk m).getD i 0
  pPM : Mapped st.data.dmem P (128 * nOf m)

omit [AllocModel] [XHostV] in
theorem ws2_off (m : MachineData) (P : BitVec 64) : ∀ p ∈ ws2 m P, 64 ≤ p.1 ∧ p.1 + 8 ≤ 464 := by
  intro p hp
  simp only [ws2, pushW, hdrW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((hp | hp | hp | hp | hp | hp | hp) | hp | hp | hp) | hp | hp | hp <;> subst hp <;> dsimp only <;>
    constructor <;> omega

/-- `stacked`'s block: not data memory at the entry, so outside the stack and `out`; data memory at `d`. -/
theorem pBlk {m d : MachineData} {P : BitVec 64} {cur : Nat → BitVec 64} (hpre : Pre m) (hM : M1 m P cur d) {i : Nat}
    (hi : i < 128 * nOf m) : ¬InRange (K m) (stack + 1800) (P + BitVec.ofNat 64 i) ∧
      ¬InRange (outOf m) 228 (P + BitVec.ofNat 64 i) ∧ ¬InRange base size (P + BitVec.ofNat 64 i) ∧
      (d.dmem.get? (P + BitVec.ofNat 64 i)).isSome := by
  have h0 := hM.fresh.2.1 i hi
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, hM.fresh.2.2.1 i hi⟩
  · have := inK_data hpre hx
    rw [h0] at this
    exact absurd this (by decide)
  · obtain ⟨j, hj, he⟩ := of_inRange hx
    have := hpre.oMap j hj
    rw [← he, h0] at this
    exact absurd this (by decide)
  · have pn := hM.fresh.1
    have pg := hM.fresh.2.2.2
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at pn b0
    unfold Apart at pg
    rw [inRange_iff b0, toNat_add_ofNat _ _ (by omega)] at hx
    omega

/-- **The IV's hash.** -/
theorem ivHash {k : Nat} (htop : Sd.TopOk) (hkh : Spec (Labels.label khL) KeccakHash.Pre KeccakHash.Post)
    {m : MachineData} (hpre : Pre m) {P : BitVec 64} {d2 : MachineData} {st : MachineState}
    (hA : AtK k m P d2 st) :
    Eventually (stepX) (AtE k m P d2 (_root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 288))
      (_root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 280))) st := by
  have g := geo hpre.sp hpre.al hpre.kNw
  have hK := g.hK
  have hB := g.hB
  have h0 := g.h0
  have k0 := g.k0
  have e0 := g.e0
  have b16 := g.b16
  have hn := hpre.nLe
  have hn0 := n_pos hpre
  have kg := hpre.kG
  have oK := hpre.oK
  have oG := hpre.oG
  have oN := hpre.oNw
  unfold Apart at kg oK oG
  unfold NoWrap at oN
  have hk0 : Kept m.dmem d2.dmem := hA.full.cf.kept
  have hk : Kept m.dmem st.data.dmem := hk0.trans hA.mid.cf.kept
  have frS : SameOutside m.dmem st.data.dmem (Xk m) := (hA.full.fr.trans hA.mid.fr).mono fun q hq =>
    hq.elim id fun hq => by
      rcases hq with hq | hq | hq
      · exact .inl (wc_inK hpre hq)
      · exact .inr (.inl hq)
      · exact .inr (.inr (none_of_kept hk0 hq))
  -- The vector.
  have hv := hA.mid.vec
  have hd := hv.hdr
  have hV : V G (vm m d2) = B G m + BitVec.ofNat 64 280 := rfl
  have hpw : ptrW st.data.dmem (V G (vm m d2)) = _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 288) := by
    unfold ptrW
    rw [hV, ← add_ofNat_add]
  have hcw : capW st.data.dmem (V G (vm m d2)) =
      (_root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 280)).toNat := by
    unfold capW
    rw [hV]
  have hlw : lenW st.data.dmem (V G (vm m d2)) =
      (_root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 296)).toNat := by
    unfold lenW
    rw [hV, ← add_ofNat_add]
  have hlen := hv.len
  rw [ivB_length] at hlen
  have hle := hd.lenle
  have hby := hv.bytes
  have hfr := hv.fresh
  have hsi := hA.rsi
  have hdx := hA.rdx
  have hbx := hA.rbx
  have h12 := hA.r12
  generalize _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 288) = p at hpw hsi h12 ⊢
  generalize _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 280) = cw at hcw hbx ⊢
  rw [hpw] at hby hfr
  rw [hcw] at hfr hle
  have hc0 : cw.toNat ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, -, -⟩ := hd.own (by rw [hcw]; exact hc0)
  rw [hpw] at o1
  rw [hpw, hcw, Nat.mul_one] at o2 o3 o4 o5
  have pN' := o4
  unfold NoWrap at pN'
  have aK := fresh_apart hfr o4 (hpre.kMap.of_kept hk0) (by omega) (by omega)
  unfold Apart at aK
  have hdat : dataOf st.data = p := hsi
  have hlenO : lenOf st.data = 9 + 128 * nOf m := by
    show (st.data.regs.get64 .rdx).toNat = _
    rw [show st.data.regs.get64 .rdx = _ from hdx, ← hlw, hlen]
  have hout : HashFromState.outOf st.data = outOf m + BitVec.ofNat 64 128 := hA.rdi
  have hrN : (rspOf st.data).toNat = (rspOf m).toNat - 448 := by
    rw [hA.rsp, toNat_add_ofNat _ _ (by omega_only [hB, h0, e0])]
    omega_only [hB, h0]
  have hF : (KeccakHash.F st.data).toNat = (rspOf m).toNat - 1800 := by
    unfold KeccakHash.F
    rw [toNat_below (by omega_only [hrN, h0]), hrN]
    omega_only [h0]
  obtain ⟨fM, fN⟩ := part_ok hpre.kMap hpre.kNw hk (b := KeccakHash.F st.data) (n := 1360)
    (by omega_only [hF, hK, h0]) (by omega_only [hF, hK, h0])
  have hO : (outOf m + BitVec.ofNat 64 128).toNat = (outOf m).toNat + 128 := toNat_add_ofNat _ _ (by omega_only [oN])
  have hrc := (ImageFacts.keccakF_tables hpre.img)
  have tab : ∀ {a : BitVec 64} {bs : List UInt8}, Src m a bs.length → BytesAt m.dmem a bs →
      BytesAt st.data.dmem a bs := fun hs hb i hi => by
    rw [frS _ (src_notX hpre hs hi)]
    exact hb i hi
  have rcK := hpre.rc.k
  have rhoK := hpre.rho.k
  have piK := hpre.pi.k
  unfold Apart at rcK rhoK piK
  have hP : KeccakHash.Pre st.data := by
    refine ⟨by rw [hdat, hlenO]; exact o3.mono (by omega), by rw [hdat, hlenO]; exact o4.mono (by omega),
      by rw [hdat, hlenO]; have := htop _ _ _ o2; omega, by rw [hout]; exact (hpre.oMap.of_kept hk).shift (by decide),
      by rw [hout]; exact hpre.oNw.shift (by decide) (by decide), by omega_only [hrN, h0], fM, fN,
      by rw [hrN]; omega_only [hB, b16, h0], hA.mid.cf.df.trans (hA.full.cf.df.trans hpre.df),
      by rw [hdat, hlenO]; unfold Apart; omega_only [aK, hF, hK, h0, hle, hlen, hlw],
      by rw [hout]; unfold Apart; omega_only [hO, oK, hF, hK, h0],
      tab (by rw [rcBytes_length]; exact hpre.rc) hrc.1, hpre.rc.nw, hpre.rcLo,
      by unfold Apart; omega_only [rcK, hF, hK, h0],
      tab (by rw [rhoBytes_length]; exact hpre.rho) hrc.2.1, hpre.rho.nw,
      by unfold Apart; omega_only [rhoK, hF, hK, h0],
      tab (by rw [piBytes_length]; exact hpre.pi) hrc.2.2, hpre.pi.nw,
      by unfold Apart; omega_only [piK, hF, hK, h0], hpre.rhoPi⟩
  refine call_leaf (env := Env.ofMachine st.data [] (fun _ => 0) 0) (k := k) ⟨hA.ip, hA.ret⟩ hkh hP
    fun st' hpc' hsp' hq => .done _ ?_
  obtain ⟨hdig, hfrK, hsv⟩ := hq
  rw [hout] at hdig hfrK
  have hFK : ∀ q, InRange (KeccakHash.F st.data) 1352 q → InRange (K m) (stack + 1800) q := fun q hq => by
    rw [inRange_iff (by omega_only [hF, h0, e0]), hF] at hq
    rw [inK_iff hpre]
    omega_only [hq, hK, h0]
  have hgb : ∀ i < size, ¬(InRange (outOf m + BitVec.ofNat 64 128) 32 (base + BitVec.ofNat 64 i) ∨
      InRange (KeccakHash.F st.data) 1352 (base + BitVec.ofNat 64 i)) := fun i hi hx => by
    have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    rcases hx with hx | hx
    · rw [inRange_iff (by omega_only [hO, oN]), hO, toNat_add_ofNat _ _ (by omega_only [b0, hi])] at hx
      omega_only [hx, oG, hi]
    · have := hFK _ hx
      rw [inK_iff hpre, toNat_add_ofNat _ _ (by omega_only [b0, hi])] at this
      omega_only [this, kg, hK, h0, hi]
  have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hfrK hgb
  have pOutK : ∀ i < 128 * nOf m, ¬(InRange (outOf m + BitVec.ofNat 64 128) 32 (P + BitVec.ofNat 64 i) ∨
      InRange (KeccakHash.F st.data) 1352 (P + BitVec.ofNat 64 i)) := fun i hi hx => by
    obtain ⟨n1, n2, -, -⟩ := pBlk hpre hA.full hi
    rcases hx with hx | hx
    · obtain ⟨j, hj, he⟩ := of_inRange hx
      rw [← add_ofNat_add] at he
      exact n2 (by rw [he, inRange_iff hpre.oNw, toNat_add_ofNat _ _ (by omega_only [oN, hj])]; omega_only [hj])
    · exact n1 (hFK _ hx)
  refine ⟨hpc', by rw [hsp', hA.rsp, BitVec.add_assoc]; rfl, (hsv.1 .rbx rfl).trans hbx, (hsv.1 .r12 rfl).trans h12,
    ⟨fun w hw => ?_, hsv.2.2.trans (hA.mid.cf.df.trans hA.full.cf.df), hk.trans hsv.2.1⟩, hA.full,
    (frS.trans hfrK).mono fun q hq => ?_, fun j hj => ?_, hc0, o1, by rw [hlv]; exact o2, o3.of_kept hsv.2.1, o4, o5,
    hfr, fun q hq => (hlv q).trans (hA.lv q hq), fun i hi => ?_,
    (hA.full.fresh.2.2.1.of_kept hA.mid.cf.kept).of_kept hsv.2.1⟩
  · refine (hfrK.word fun j hj hx => ?_).trans (hA.mid.cf.words w hw)
    have ho := ws2_off m P w hw
    have fN0 := (Pre.fr0 hpre (Kept.refl m.dmem)).2.1
    unfold NoWrap at fN0
    rw [← add_ofNat_add] at hx
    have e : (B G m + BitVec.ofNat 64 (w.1 + j)).toNat = (B G m).toNat + (w.1 + j) :=
      toNat_add_ofNat _ _ (by omega_only [fN0, ho, hj])
    rcases hx with hx | hx
    · rw [inRange_iff (by omega_only [hO, oN]), hO, e] at hx
      omega_only [hx, oK, hK, hB, h0, ho, hj]
    · rw [inRange_iff (by omega_only [hF, h0, e0]), hF, e] at hx
      omega_only [hx, hB, h0, ho]
  · rcases hq with hq | hq | hq
    · exact .inr hq
    · exact .inl hq
    · exact .inr (.inl (hFK q hq))
  · have := hdig j hj
    rw [← add_ofNat_add] at this
    rw [this, kh_final (by rw [hdat, hlenO]; exact o3.mono (by omega)), hdat, hlenO, ← ivB_length m, hby, ← iv_eq]
  · rw [hfrK.word fun j hj hx => by
      rw [← add_ofNat_add] at hx
      exact pOutK _ (by omega_only [hi, hj]) hx]
    rw [hA.mid.fr.word fun j hj hx => by
      rw [← add_ofNat_add] at hx
      obtain ⟨n1, -, n3, n4⟩ := pBlk hpre hA.full (i := 8 * i + j) (by omega_only [hi, hj])
      rcases hx with hx | hx | hx
      · exact n1 (wc_inK hpre hx)
      · exact n3 hx
      · rw [show (vm m d2).dmem = d2.dmem from rfl] at hx
        rw [hx] at n4
        exact absurd n4 (by decide)]
    exact (hA.full.cont i hi).trans (curF_full m hi)

end

end

end X86.Pilot.IsaFrom
