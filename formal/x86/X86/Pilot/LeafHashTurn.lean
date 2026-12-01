module

public import X86.Pilot.LeafHashLoop

/-!
# `LeafHasher::hash`: a turn of the copy loop

From the loop's head with `i` rows copied (`AtL`): `memcpy` of row `i` behind image `i`'s zeros, then the next head,
or `hash_many` once every row is copied.
-/

namespace X86.Pilot.LeafHash

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LeafHashWalks X86.Code.F.Hash_d0f4fd82 X86.Cfg

@[expose] public section

/-- Byte `o` of two equal byte ranges. -/
theorem bytesOf_get {d d' : DataMem} {a a' : BitVec 64} {n : Nat} (h : bytesOf d' a' n = bytesOf d a n) {o : Nat}
    (ho : o < n) : (d'.get? (a' + BitVec.ofNat 64 o)).getD 0 = (d.get? (a + BitVec.ofNat 64 o)).getD 0 := by
  have hb := congrArg (fun l => l[o]?) h
  simp only [bytesOf, List.getElem?_map, List.getElem?_range ho, Option.map_some, Option.some.injEq] at hb
  exact hb

theorem some_getD {d : DataMem} {q : BitVec 64} (h : (d.get? q).isSome) : d.get? q = some ((d.get? q).getD 0) := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
  rw [hy]
  rfl

theorem add_w {x : BitVec 64} {n : Nat} (h : x.toNat = n) (a : BitVec 64) (c : Nat) :
    BinOp.apply .add .W64 x (a + BitVec.ofNat 64 c) = a + BitVec.ofNat 64 (c + n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show x = BitVec.ofNat 64 n by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq], BitVec.add_comm,
    BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Row `i`'s destination: behind image `i`'s zeros. -/
def dstOf (m : MachineData) (p : BitVec 64) (i : Nat) : BitVec 64 :=
  p + BitVec.ofNat 64 (imOf m.dmem (sfOf m) - rbOf m.dmem (sfOf m) + imOf m.dmem (sfOf m) * i)

section
variable [AllocModel] [XHostV]

/-- **A turn**: row `i` copied; the next head, or `hash_many` after the last row. -/
theorem turn {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hhm : Spec (Labels.label hmL) HashMany.Pre HashMany.Post) {m : MachineData} (hpre : Pre m) {p : BitVec 64}
    {i : Nat} (st : MachineState) (hL : AtL k m p i st) :
    Eventually (stepX) (fun st' => AtL k m p (i + 1) st' ∨ AtX k m p st') st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := nums hpre
  have hk := hL.cf.kept
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  have hi := hL.lt
  have hin : imOf m.dmem (sfOf m) * (i + 1) ≤ lenL m := by
    unfold lenL
    rw [Nat.mul_comm (imOf m.dmem (sfOf m)) (nOf m).toNat, Nat.mul_comm _ (i + 1)]
    exact Nat.mul_le_mul_right _ hi
  have hri : rbOf m.dmem (sfOf m) * (i + 1) ≤ 8 * (nwOf m).toNat := by
    rw [n3]
    exact Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at hin hri
  have hL0 : lenL m ≠ 0 := by omega_only [hin, n0, n1]
  obtain ⟨hp0, hF, hadd⟩ := hL.blk.nz hL0
  have pnw := hF.1
  have r1 := hpre.rNw
  have k1 := hpre.kNw
  unfold NoWrap at pnw r1 k1 fn
  let E := Env.ofMachine st.data [(B m, 136)] (fun _ => 0) (Host.addrOf (k + 57)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fm, by unfold NoWrap; omega_only [fn]⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S8 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hL.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  ok_split wL_ok with kl bxl dxl sil dil spl wwl rgl ul
  refine walk_then hp wL hwf (by walk_ret) hL.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hsp1 : rspOf st1.data = B m := (reg_of hm1 spl).trans ((eval_ptr (sz := 136) rfl 0).trans (BitVec.add_zero _))
  have hdst : st1.data.regs.get64 .rdi =
      p + BitVec.ofNat 64 (imOf m.dmem (sfOf m) - rbOf m.dmem (sfOf m) + imOf m.dmem (sfOf m) * i) :=
    (reg_of hm1 dil).trans hL.r14
  have hsrc : st1.data.regs.get64 .rsi = rwOf m + BitVec.ofNat 64 (rbOf m.dmem (sfOf m) * i) :=
    (reg_of hm1 sil).trans hL.r12
  have hlen : (st1.data.regs.get64 .rdx).toNat = rbOf m.dmem (sfOf m) := by
    rw [reg_of hm1 dxl]
    show (E.regs .r13).toNat = _
    rw [show E.regs .r13 = _ from hL.r13]
    rfl
  -- The places as numbers.
  have hdN : (p + BitVec.ofNat 64 (imOf m.dmem (sfOf m) - rbOf m.dmem (sfOf m) + imOf m.dmem (sfOf m) * i)).toNat =
      p.toNat + (imOf m.dmem (sfOf m) - rbOf m.dmem (sfOf m) + imOf m.dmem (sfOf m) * i) :=
    toNat_add_ofNat _ _ (by omega_only [pnw, hin, n1, n0])
  have hsN : (rwOf m + BitVec.ofNat 64 (rbOf m.dmem (sfOf m) * i)).toNat =
      (rwOf m).toNat + rbOf m.dmem (sfOf m) * i :=
    toNat_add_ofNat _ _ (by omega_only [r1, hri, n0])
  have hdN' : (dstOf m p i).toNat =
      p.toNat + (imOf m.dmem (sfOf m) - rbOf m.dmem (sfOf m) + imOf m.dmem (sfOf m) * i) := hdN
  have hzone : Memcpy.zone st1.data = B m - BitVec.ofNat 64 40 := by unfold Memcpy.zone; rw [hsp1]
  have hzN : (B m - BitVec.ofNat 64 40).toNat = (rspOf m).toNat - 168 := by
    rw [toNat_below (by omega_only [g1, g2]), g1]
    omega_only [g2]
  obtain ⟨zM, zN, zG⟩ := kpart hpre hk1 (a := B m - BitVec.ofNat 64 40) (n := 48) (by omega_only [hzN, g2])
    (by omega_only [hzN, g2])
  have zM0 := (kpart hpre (Kept.refl _) (a := B m - BitVec.ofNat 64 40) (n := 48) (by omega_only [hzN, g2])
    (by omega_only [hzN, g2])).1
  have bR : Apart p (lenL m) (rwOf m) (8 * (nwOf m).toNat) :=
    AllocZeroed.fresh_apart hF (by omega_only [hL0]) hpre.rMap (by omega_only [hri, n0]) hpre.rNw
  have bZ : Apart p (lenL m) (B m - BitVec.ofNat 64 40) 48 :=
    AllocZeroed.fresh_apart hF (by omega_only [hL0]) zM0 (by decide) zN
  have rZ : Apart (rwOf m) (8 * (nwOf m).toNat) (B m - BitVec.ofNat 64 40) 48 := by
    have := hpre.rK
    unfold Apart at this ⊢
    rw [hzN]
    omega_only [this, g0, g2]
  unfold Apart at bR bZ rZ
  have hP : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp -failIfUnchanged only [Memcpy.dst, Memcpy.src, Memcpy.len, hzone, reg, hdst, hsrc, hlen]
    · exact (hF.2.2.1.of_kept (hm1.kept hwf)).shift (by omega_only [hin, n1])
    · unfold NoWrap; rw [hdN]; omega_only [pnw, hin, n1]
    · exact (hpre.rMap.of_kept hk1).shift (by omega_only [hri])
    · unfold NoWrap; rw [hsN]; omega_only [r1, hri]
    · unfold Apart; rw [hdN, hsN]; omega_only [bR, hin, hri, n1]
    · exact zM
    · exact zN
    · unfold Apart; rw [hdN]; omega_only [bZ, hin, n1]
    · unfold Apart; rw [hsN]; omega_only [rZ, hri]
    · rw [hsp1, g1]; have := hpre.al; omega_only [this, g2]
    · exact hm1.df.trans (hL.cf.df.trans hpre.df)
  refine call_leaf hpc1 hmc hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hcopy, -, hfr2, hsv⟩ := hq
  simp only [Memcpy.dst, Memcpy.src, Memcpy.len, hzone, reg, hdst, hsrc, hlen] at hcopy hfr2
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m) 8) :=
    (frR hm1 hwf wwl (r := 0) rfl rfl).mono fun q h => by
      obtain ⟨g, hg, h1, h2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg
      dsimp only at h1 h2
      rw [inRange_iff (by omega_only [fn])]
      omega_only [h1, h2]
  have hf12 : SameOutside st.data.dmem st2.data.dmem (fun q => InRange (dstOf m p i) (rbOf m.dmem (sfOf m)) q ∨
      (InRange (B m) 8 q ∨ InRange (B m - BitVec.ofNat 64 40) 40 q)) :=
    (hf1.trans hfr2).mono fun q h => h.elim (fun h => .inr (.inl h)) fun h => h.elim .inl fun h => .inr (.inr h)
  have hk2 : Kept st.data.dmem st2.data.dmem := (hm1.kept hwf).trans hsv.2.1
  have hL64 : lenL m < 2 ^ 64 := by omega_only [n2]
  -- What the copy and the walk wrote: none of the block but the destination, none of the frame from 16 up.
  have hdB : ∀ q, InRange (dstOf m p i) (rbOf m.dmem (sfOf m)) q → InRange p (lenL m) q := fun q h => by
    rw [inRange_iff (by omega_only [pnw, hin, n1, hdN']), hdN'] at h
    rw [inRange_iff pnw]
    omega_only [h, hin, n1]
  have hbX : ∀ q, (m.dmem.get? q).isSome → ¬InRange (dstOf m p i) (rbOf m.dmem (sfOf m)) q := fun q hq h =>
    RustAlloc.not_fresh hF hq (hdB q h)
  have hNX : ∀ a, 8 ≤ a → a < 136 → ¬(InRange (dstOf m p i) (rbOf m.dmem (sfOf m)) (B m + BitVec.ofNat 64 a) ∨
      (InRange (B m) 8 (B m + BitVec.ofNat 64 a) ∨
        InRange (B m - BitVec.ofNat 64 40) 40 (B m + BitVec.ofNat 64 a))) := by
    intro a h1 h2 h
    have ea : (B m + BitVec.ofNat 64 a).toNat = (B m).toNat + a := toNat_add_ofNat _ _ (by omega_only [fn, h2])
    rcases h with h | h | h
    · exact hbX _ ((frame_ok hpre (Kept.refl _)).1 a h2) h
    · rw [inRange_iff (by omega_only [fn]), ea] at h; omega_only [h, h1]
    · rw [inRange_iff (by omega_only [hzN, g2]), ea, hzN] at h; omega_only [h, g1, g2]
  have hcf2 : CallFrame m (B m) (ws m) st2.data :=
    hL.cf.keep hf12 (fun q hq j hj hx => by
      have ho : 80 ≤ q.1 ∧ q.1 ≤ 128 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [← add_ofNat_add] at hx
      exact hNX _ (by omega_only [ho]) (by omega_only [ho, hj]) hx) (hsv.2.2.trans hm1.df) hk2
  have hlw2 : WordsAt st2.data.dmem (B m) (lw m p) :=
    hL.lw.keep hf12 fun q hq j hj hx => by
      have ho : 16 ≤ q.1 ∧ q.1 ≤ 56 := by
        simp only [lw, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      rw [← add_ofNat_add] at hx
      exact hNX _ (by omega_only [ho]) (by omega_only [ho, hj]) hx
  have hb := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hb
  have zG' := zG
  unfold Apart at zG'
  obtain ⟨-, -, fG⟩ := kpart hpre (Kept.refl _) (a := B m) (n := 136) (by omega_only [g0, g1, g2])
    (by omega_only [g1, g2])
  unfold Apart at fG
  have hreg : ∀ i' < size, ¬(InRange (dstOf m p i) (rbOf m.dmem (sfOf m)) (base + BitVec.ofNat 64 i') ∨
      (InRange (B m) 8 (base + BitVec.ofNat 64 i') ∨
        InRange (B m - BitVec.ofNat 64 40) 40 (base + BitVec.ofNat 64 i'))) := by
    intro i' hi' h
    have ei : (base + BitVec.ofNat 64 i').toNat = base.toNat + i' := toNat_add_ofNat _ _ (by omega_only [hb, hi'])
    rcases h with h | h | h
    · have h' := hdB _ h
      have pG := hF.2.2.2
      unfold Apart at pG
      rw [inRange_iff pnw, ei] at h'
      omega_only [h', pG, hi']
    · rw [inRange_iff (by omega_only [fn]), ei] at h; omega_only [h, fG, hi']
    · rw [inRange_iff (by omega_only [hzN, g2]), ei] at h; omega_only [h, zG', hi']
  have hblk2 : Blk m p st2.data.dmem := hL.blk.keep hf12 hreg hk2
  -- The rows as at the entry.
  have hrow : ∀ x < 8 * (nwOf m).toNat, st1.data.dmem.get? (rwOf m + BitVec.ofNat 64 x) =
      m.dmem.get? (rwOf m + BitVec.ofNat 64 x) := fun x hx => by
    have ex : (rwOf m + BitVec.ofNat 64 x).toNat = (rwOf m).toNat + x := toNat_add_ofNat _ _ (by omega_only [r1, hx])
    have rK := hpre.rK
    have rG := hpre.rG
    unfold Apart at rK rG
    rw [(hL.fr.trans hf1) _ fun h => ?_]
    rcases h with (h | h | h) | h
    · rw [inRange_iff (by omega_only [g0, g2, g3]), ex] at h; omega_only [h, rK, hx, g0]
    · rw [inRange_iff hb, ex] at h; omega_only [h, rG, hx]
    · exact RustAlloc.not_fresh hF (hpre.rMap x hx) h
    · rw [inRange_iff (by omega_only [fn]), ex] at h; omega_only [h, rK, hx, g0, g1, g2]
  have himg : ImgAt st2.data.dmem p (imOf m.dmem (sfOf m)) (rbOf m.dmem (sfOf m)) (nOf m).toNat (i + 1) (leafB m) := by
    refine img_step (by unfold lenL at pnw; exact pnw) n1 hi hL.img hf12 (fun x hx h => ?_) fun o ho => ?_
    · have hx' : x < lenL m := hx
      rcases h with h | h
      · exact RustAlloc.not_fresh hF ((frame_ok hpre (Kept.refl _)).1.mono (by decide) |> fun hm' => mapped_in hm' h)
          (inR_self hx' hL64)
      · exact RustAlloc.not_fresh hF (mapped_in zM0 (by
          rw [inRange_iff (by omega_only [hzN, g2])] at h ⊢; omega_only [h])) (inR_self hx' hL64)
    · have hm2 : (st2.data.dmem.get? (p + BitVec.ofNat 64 (imOf m.dmem (sfOf m) - rbOf m.dmem (sfOf m) +
          imOf m.dmem (sfOf m) * i) + BitVec.ofNat 64 o)).isSome := by
        rw [← add_ofNat_add]
        exact (hF.2.2.1.of_kept hk2) _ (by omega_only [hin, ho, n1])
      rw [some_getD hm2, bytesOf_get hcopy ho, ← add_ofNat_add, hrow _ (by omega_only [hri, ho])]
      unfold leafB
      rw [leafL_getD (by omega_only [ho, n1])]
      simp only [show ¬(imOf m.dmem (sfOf m) - rbOf m.dmem (sfOf m) + o < imOf m.dmem (sfOf m) - rbOf m.dmem (sfOf m))
        by omega, ↓reduceIte, show imOf m.dmem (sfOf m) - rbOf m.dmem (sfOf m) + o -
          (imOf m.dmem (sfOf m) - rbOf m.dmem (sfOf m)) = o by omega, add_ofNat_add]
  have hfr2' : SameOutside m.dmem st2.data.dmem (Fr m p) := (hL.fr.trans hf12).mono fun q h => by
    rcases h with h | h | h | h
    · exact h
    · exact .inr (.inr (hdB q h))
    · refine .inl ?_
      rw [inRange_iff (by omega_only [fn])] at h
      rw [inRange_iff (by omega_only [g0, g2, g3])]
      omega_only [h, g0, g1, g2]
    · refine .inl ?_
      rw [inRange_iff (by omega_only [hzN, g2])] at h
      rw [inRange_iff (by omega_only [g0, g2, g3])]
      omega_only [h, hzN, g0, g2]
  -- The registers back from `memcpy`.
  have rbx2 : st2.data.regs.get64 .rbx = BitVec.ofNat 64 (i + 1) := by
    rw [hsv.1 .rbx rfl, reg_of hm1 bxl]
    show BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 1) = _
    rw [show E.regs .rbx = _ from hL.rbx, addN]
  have r122 := (hsv.1 .r12 rfl).trans ((reg_all hm1 kl (q := .r12) (by simp)).trans hL.r12)
  have r132 := (hsv.1 .r13 rfl).trans ((reg_all hm1 kl (q := .r13) (by simp)).trans hL.r13)
  have r142 := (hsv.1 .r14 rfl).trans ((reg_all hm1 kl (q := .r14) (by simp)).trans hL.r14)
  have r152 := (hsv.1 .r15 rfl).trans ((reg_all hm1 kl (q := .r15) (by simp)).trans hL.r15)
  have rbp2 := (hsv.1 .rbp rfl).trans ((reg_all hm1 kl (q := .rbp) (by simp)).trans hL.rbp)
  have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
  obtain ⟨fm2, -⟩ := frame_ok hpre (hk.trans hk2)
  let E2 := Env.ofMachine st2.data [(B m, 136)] (fun _ => 0) (Host.addrOf (k + 71)).toBitVec
  have hwf2 : E2.WF := Env.wf_of ⟨⟨fm2, by unfold NoWrap; omega_only [fn]⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm2 : Match E2 S8 st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hW : ∀ o v, (o, v) ∈ lw m p → E2.load 0 o 8 = v := fun o v h =>
    (load_eq (r := 0) rfl fm2 (by
      simp only [lw, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h; omega)).trans (hlw2 _ h)
  ok_split wM_ok with k0 sp0 r120 r140 m0 rg0 k1 bx1 cx1 dx1 si1 di1 sp1 r81 r91 ww1 rg1 u1
  have hn32 : 32 * (nOf m).toNat < 2 ^ 64 := by omega_only [n4]
  refine walk_then hp wM hwf2 (by walk_ret) hpc2 hm2 ⟨fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ (.inl ?_),
    fun st3 ⟨hm3, hc3, hpc3⟩ => ?_, trivial⟩
  · -- The next row.
    have hlt : i + 1 < (nOf m).toNat := by
      have h : CmpOp.apply .ult .W64 (E2.regs .rbx) (E2.regs .r15) = true := hc3.1
      rw [ultN, show E2.regs .rbx = _ from rbx2, show E2.regs .r15 = _ from r152, lt64 (by omega_only [hi, hn32]),
        lt64 (by omega_only [hn32])] at h
      simpa using h
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 m0
    simp only [Stop.Ok] at hpc3
    refine ⟨hpc3, hlt, (reg_of hm3 sp0).trans (eval_ptr (sz := 136) rfl 8),
      (reg_all hm3 k0 (q := .rbx) (by simp)).trans rbx2,
      ?_, (reg_all hm3 k0 (q := .r13) (by simp)).trans r132, ?_, (reg_all hm3 k0 (q := .r15) (by simp)).trans r152,
      (reg_all hm3 k0 (q := .rbp) (by simp)).trans rbp2, ⟨by rw [hd3]; exact hcf2.words, hm3.df.trans hcf2.df,
        by rw [hd3]; exact hcf2.kept⟩, by rw [hd3]; exact hlw2, by rw [hd3]; exact hblk2, by rw [hd3]; exact himg,
      by rw [hd3]; exact hfr2'⟩
    · rw [reg_of hm3 r120]
      show BinOp.apply .add .W64 (E2.regs .r13) (E2.regs .r12) = _
      rw [show E2.regs .r12 = _ from r122, add_w (show (E2.regs .r13).toNat = rbOf m.dmem (sfOf m) by
        rw [show E2.regs .r13 = _ from r132]; rfl), Nat.mul_succ]
    · rw [reg_of hm3 r140]
      show BinOp.apply .add .W64 (E2.regs .rbp) (E2.regs .r14) = _
      rw [show E2.regs .r14 = _ from r142, add_w (show (E2.regs .rbp).toNat = imOf m.dmem (sfOf m) by
        rw [show E2.regs .rbp = _ from rbp2]; rfl), Nat.mul_succ, Nat.add_assoc]
  · -- The last row: `hash_many`.
    have heq : i + 1 = (nOf m).toNat := by
      have h : CmpOp.apply .ult .W64 (E2.regs .rbx) (E2.regs .r15) = false := hc3.1
      rw [ultN, show E2.regs .rbx = _ from rbx2, show E2.regs .r15 = _ from r152, lt64 (by omega_only [hi, hn32]),
        lt64 (by omega_only [hn32])] at h
      simp only [decide_eq_false_iff_not] at h
      omega_only [h, hi]
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (B m) 8) :=
      (frR hm3 hwf2 ww1 (r := 0) rfl rfl).mono fun q h => by
        obtain ⟨g, hg, h1, h2⟩ := h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        subst hg
        dsimp only at h1 h2
        rw [inRange_iff (by omega_only [fn])]
        omega_only [h1, h2]
    have hreg3 : ∀ i' < size, ¬InRange (B m) 8 (base + BitVec.ofNat 64 i') := fun i' hi' h =>
      hreg i' hi' (.inr (.inl h))
    refine Eventually.mono (hmStep hhm hpre hpc3 ⟨(reg_of hm3 di1).trans (hW 16 p (by simp [lw])), ?_, ?_,
      (reg_of hm3 cx1).trans (hW 48 (sfOf m) (by simp [lw])), (reg_of hm3 r81).trans (hW 32 (otOf m) (by simp [lw])),
      ?_, (reg_of hm3 bx1).trans (hW 16 p (by simp [lw])),
      (reg_of hm3 sp1).trans ((eval_ptr (sz := 136) rfl 0).trans (BitVec.add_zero _)),
      CallFrame.walk1 hcf2 hm3 hwf2 ww1 (r := 0) rfl rfl rfl, ?_, hblk2.keep hf3 hreg3 (hm3.kept hwf2),
      ?_, (hfr2'.trans hf3).mono fun q h => h.elim id fun h => .inl (by
        rw [inRange_iff (by omega_only [fn])] at h
        rw [inRange_iff (by omega_only [g0, g2, g3])]
        omega_only [h, g0, g1, g2])⟩) fun _ h => .inr h
    · rw [reg_of hm3 si1]
      show (E2.load 0 24 8).toNat = _
      rw [hW 24 (BitVec.ofNat 64 (lenL m)) (by simp [lw]), lt64 hL64]
    · rw [reg_of hm3 dx1]
      show (E2.regs .rbp).toNat = _
      rw [show E2.regs .rbp = _ from rbp2]
      rfl
    · rw [reg_of hm3 r91]
      show (BinOp.apply .shl .W64 (E2.load 0 40 8) (BitVec.ofNat 64 5)).toNat = _
      rw [shl_nat _ rfl, hW 40 (nOf m) (by simp [lw])]
      omega_only [n4]
    · intro q hq
      simp only [lw, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (try dsimp only) <;>
        exact (fword (S := wM.S1) hm3 hwf2 rg1 rfl (by decide)).trans
          (by rw [unch_eq u1 (by simp)]; exact hW _ _ (by simp [lw]))
    · intro j hj o ho
      rw [hf3 _ fun h => ?_]
      · rw [← heq]; exact himg j hj o ho
      · have hjn : imOf m.dmem (sfOf m) * (j + 1) ≤ imOf m.dmem (sfOf m) * (nOf m).toNat := Nat.mul_le_mul_left _ hj
        rw [Nat.mul_succ] at hjn
        have hx : imOf m.dmem (sfOf m) * j + o < lenL m := by unfold lenL; omega_only [hjn, ho]
        exact RustAlloc.not_fresh hF (mapped_in ((frame_ok hpre (Kept.refl _)).1.mono (by decide)) h) (inR_self hx hL64)

end

end

end X86.Pilot.LeafHash
