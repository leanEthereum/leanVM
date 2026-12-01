module

public import X86.Pilot.AddTermLoop
public meta import X86.Code.F.Constraints_add_term_8066f1a7
public meta import X86.Sym

/-!
# `constraints::add_term`: the push's capacity test and `grow_one`

The scan done, no index `c`: the store when the vector has room (`noGrow`), else the call to `grow_one` (`callPre`
its precondition) and the walk back (`afterCall`), both reaching `St`.
-/

namespace X86.Pilot.AddTerm

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddTermWalks
  X86.Code.F.Constraints_add_term_8066f1a7

@[expose] public section

def growL : Label :=
  "_RNvMs7_NtCsaWpKMZoDXGk_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecAhj20_EE8grow_oneCs7AEUeLLfiuW_10stable_pcs"

variable [AllocModel]

omit [AllocModel] in
theorem in_below {a b q : BitVec 64} {n N o : Nat} (hb : b.toNat = a.toNat + o) (hN : o + n ≤ N)
    (h : InRange b n q) : InRange a N q := by
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  have := a.isLt
  have := b.isLt
  omega

omit [AllocModel] in
theorem if_neg' {c : Nat} {x : Nat} (h : c ≠ 0) : (if c = 0 then 0 else x) = x := by
  split
  · next h' => exact absurd h' h
  · rfl

/-- What the stack facts give as numbers. -/
structure Geo (m : MachineData) : Prop where
  hB : (B m).toNat = (rspOf m).toNat - 48
  hW : (W 264 m).toNat = (rspOf m).toNat - (stack + 264)
  h0 : stack + 264 ≤ (rspOf m).toNat
  w0 : (W 264 m).toNat + (stack + 272) ≤ 2 ^ 64
  vN : (vOf m).toNat + 24 ≤ 2 ^ 64
  vW : (vOf m).toNat + 24 ≤ (W 264 m).toNat ∨ (W 264 m).toNat + (stack + 272) ≤ (vOf m).toNat
  wG : (W 264 m).toNat + (stack + 272) ≤ base.toNat ∨ base.toNat + size ≤ (W 264 m).toNat
  vG : (vOf m).toNat + 24 ≤ base.toNat ∨ base.toNat + size ≤ (vOf m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  exact ⟨hB, hW, h0, w0, hpre.vN, hpre.vW, hpre.stk.wG, hpre.vG, base_nw⟩

/-- The header's words and the registry, kept by writes to the pushes. -/
theorem hdr_keep {m : MachineData} (hpre : Pre m) {d : DataMem} (hfr : SameOutside m.dmem d (InRange (B m) 48))
    (hk : Kept m.dmem d) :
    VecAt d (vOf m) 24 ∧ word d (vOf m) = word m.dmem (vOf m) ∧ ptrAt d (vOf m) = ptrM m ∧
      lenAt d (vOf m) = lenM m ∧ ∀ q, live d q = live m.dmem q := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  have hv0 : word d (vOf m) = word m.dmem (vOf m) := hfr.word fun i hi => by range_omega
  have hv8 : ptrAt d (vOf m) = ptrM m := hfr.word fun i hi => by range_omega
  have hv16 : lenAt d (vOf m) = lenM m := by
    unfold lenAt lenM lenAt
    rw [hfr.word fun i hi => by range_omega]
  have hl : ∀ q, live d q = live m.dmem q := GrowKit.live_of_same hfr fun i hi => by range_omega
  exact ⟨hpre.vec.keep hv0 hv8 hv16 hl hk, hv0, hv8, hv16, hl⟩

/-- The block misses the pushes. -/
theorem blk_outB {m : MachineData} (hpre : Pre m) (hc : capM m ≠ 0) :
    ∀ i < capM m * 24, ¬InRange (B m) 48 (ptrM m + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
  have bW := hpre.bW hc
  have hBn := (frame_ok hpre.stk).2
  have hA : Apart (ptrM m) (capM m * 24) (B m) 48 := by
    unfold Apart at bW ⊢
    omega
  exact fun i hi => not_inRange_of_apart hA o4 (hBn.mono (by omega)) hi

/-- **Room in the vector**: the store's point, nothing moved. -/
theorem noGrow {m : MachineData} (hpre : Pre m) {st : MachineState} (hH : Hd m (lenM m) st)
    (hne : lenM m ≠ capM m) : St m st := by
  obtain ⟨hV, hv0, hv8, hv16, hl⟩ := hdr_keep hpre hH.fr hH.cf.kept
  have hle := hpre.vec.le
  have hc : capM m ≠ 0 := by unfold lenM capM at *; omega
  have hcap : capAt st.data.dmem (vOf m) = capM m := by unfold capAt capM capAt; rw [hv0]
  obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
  have hblk : blkM m = capM m * 24 := by unfold blkM blkAt; exact if_neg' hc
  have hout := blk_outB hpre hc
  refine ⟨by rw [hv8]; exact hH.rax, hH.rbx, hH.r12, hH.r13, hH.r14, hH.r15, hH.rbp, hH.rsp, hV, hv16,
    by rw [hcap]; unfold lenM capM at *; omega, ?_, hH.miss, ?_, ?_, hH.cf.words, hH.cf.df,
    KeptOut.of_kept hH.cf.kept _, hH.fr.mono fun q h => .inr (.inr (.inr (.inr (B_in' hpre h))))⟩
  · rw [hv8]
    exact elems_keep hH.fr fun i hi => hout i (by unfold lenM capM at *; omega)
  · rw [hv8, hcap, hblk]
    exact Realloc.refl (by unfold capM ptrM at *; exact o4) fun q => hl q
  · rw [hv8, hcap]
    exact hpre.bW hc
where
  B_in' {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 48 q) :
      InRange (W 264 m) (stack + 264) q := by
    obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
    have hb : (B m).toNat = (W 264 m).toNat + (stack + 216) := by
      generalize (B m).toNat = bb at hB ⊢
      generalize (W 264 m).toNat = ww at hW ⊢
      generalize (rspOf m).toNat = rr at hB hW h0
      omega
    exact in_below (n := 48) (N := stack + 264) hb (Nat.le_of_eq (Nat.add_assoc _ _ _)) h

/-- `grow_one`'s window is the stack below the frame. -/
theorem gw {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) : GrowOne.W d = W 264 m := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  unfold GrowOne.W
  rw [hsp, toNat_below (by omega), hB, hW]
  omega

/-- **`grow_one`'s precondition** at the call, the header kept since the entry. -/
theorem callPre {m d : MachineData} (hpre : Pre m) (hrdi : reg d .rdi = vOf m) (hsp : rspOf d = B m)
    (hfr : SameOutside m.dmem d.dmem (InRange (B m) 48)) (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df)
    (hfull : lenM m = capM m) : GrowOne.PreNN 8 24 d := by
  obtain ⟨hV, hv0, hv8, hv16, hl⟩ := hdr_keep hpre hfr hk
  have hcap : capAt d.dmem (vOf m) = capM m := by unfold capAt capM capAt; rw [hv0]
  have hg := gw hpre hsp
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  have al := hpre.al
  refine growPre hrdi hV (by rw [hcap]; exact hpre.fit hfull) (by rw [hsp]; omega) (by rw [hsp]; omega) ?_ ?_ ?_
    (hpre.vM.of_kept hk) hpre.vN hpre.vG ?_ (fun h0 => ?_) (hdf.trans hpre.stk.df)
  · rw [hg]; exact (hpre.stk.wMap.mono (by omega)).of_kept hk
  · rw [hg]; exact hpre.stk.wNw.mono (by omega)
  · rw [hg]; exact hpre.stk.wG.mono (by omega) (Nat.le_refl _)
  · rw [hg]; exact hpre.vW.mono (Nat.le_refl _) (by omega)
  · rw [hg, hv8]
    rw [hcap] at h0 ⊢
    exact (hpre.bW h0).mono (Nat.le_refl _) (by omega)

omit [AllocModel] in
theorem inRange_le {a q : BitVec 64} {n n' : Nat} (h : InRange a n q) (hle : n ≤ n') :
    InRange a n' q := by
  unfold InRange at *
  omega

omit [AllocModel] in
theorem mapped_in {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  have e : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  unfold InRange at h
  rw [← e]
  exact hm _ h

/-- The old block misses a range apart from it. -/
theorem oldOut {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (h : capM m ≠ 0 → Apart (ptrM m) (capM m * 24) a n) :
    ∀ i < n, ¬InRange (ptrM m) (blkM m) (a + BitVec.ofNat 64 i) := by
  intro i hi
  unfold blkM blkAt
  split
  · intro hin
    rw [inRange_iff (by have := (ptrAt m.dmem (vOf m)).isLt; omega)] at hin
    omega
  · next hc =>
    obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
    exact not_inRange_of_apart (h hc).symm hn o4 hi

theorem oldB {m : MachineData} (hpre : Pre m) : ∀ i < 56, ¬InRange (ptrM m) (blkM m) (B m + BitVec.ofNat 64 i) :=
  oldOut hpre (frame_ok hpre.stk).2 fun hc => by
    obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
    have := hpre.bW hc
    unfold Apart at this ⊢
    unfold capM ptrM at *
    omega

theorem oldV {m : MachineData} (hpre : Pre m) : ∀ i < 24, ¬InRange (ptrM m) (blkM m) (vOf m + BitVec.ofNat 64 i) :=
  oldOut hpre hpre.vN fun hc => (hpre.vec.own hc).2.2.2.2.2

theorem oldW {m : MachineData} (hpre : Pre m) :
    ∀ i < stack + 272, ¬InRange (ptrM m) (blkM m) (W 264 m + BitVec.ofNat 64 i) :=
  oldOut hpre hpre.stk.wNw hpre.bW

omit [AllocModel] in
theorem keepM {d1 d2 : DataMem} {R : BitVec 64 → Prop} (h : ∀ q, ¬R q → (d1.get? q).isSome → (d2.get? q).isSome)
    {a : BitVec 64} {n : Nat} (hm : Mapped d1 a n) (ho : ∀ i < n, ¬R (a + BitVec.ofNat 64 i)) : Mapped d2 a n :=
  fun i hi => h _ (ho i hi) (hm i hi)

variable [XHostV] in
/-- **Back from `grow_one`**: the header's new block read, the store's point. -/
theorem afterCall {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hfull : lenM m = capM m)
    (hmiss : ∀ t < lenM m, word m.dmem (slot m t) ≠ cOf m) {d1 : MachineData} (hrdi : reg d1 .rdi = vOf m)
    (hsp1 : rspOf d1 = B m) (hfr1 : SameOutside m.dmem d1.dmem (InRange (B m) 48)) (hk1 : Kept m.dmem d1.dmem)
    (hdf1 : d1.df = m.df) (hws1 : WordsAt d1.dmem (B m) (ws m)) (hbx : reg d1 .rbx = hiOf m)
    (h12 : reg d1 .r12 = cOf m) (h13 : reg d1 .r13 = BitVec.ofNat 64 (lenM m)) (h14 : reg d1 .r14 = vOf m)
    (h15 : reg d1 .r15 = loOf m) (hbp : reg d1 .rbp = reg m .rbp) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 31)) (hsp2 : rspOf st2.data = rspOf d1 + 8#64)
    (hq : GrowOne.Post 8 24 d1 st2.data) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 32) ∧ St m st) st2 := by
  obtain ⟨hV1, hv0, hv8, hv16, hl1⟩ := hdr_keep hpre hfr1 hk1
  have hcap1 : capAt d1.dmem (vOf m) = capM m := by unfold capAt capM capAt; rw [hv0]
  have hblk1 : blkAt d1.dmem (vOf m) 24 = blkM m := by unfold blkM blkAt; rw [hcap1]; rfl
  have hg := gw hpre hsp1
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hV2, hcap2, hlen2, hel2, hM, hF, hS⟩ := growPost (w := 3) hrdi hV1 (by rw [hv16, hcap1]; exact hfull)
    (by rw [hcap1]; exact hpre.fit hfull) (by decide) rfl (by decide) (hpre.vM.of_kept hk1) hpre.vN hpre.vG
    (by rw [hg]; exact hpre.vW.mono (Nat.le_refl _) (by omega)) (by rw [hg]; exact hpre.stk.wNw.mono (by omega)) hq
  rw [hcap1] at hcap2
  rw [hv8, hv16] at hel2
  rw [hv8, hblk1, hcap1] at hM
  rw [hv8, hblk1, hcap1, hg] at hF
  rw [hv8, hblk1] at hS
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  have hBm1 : Mapped d1.dmem (B m) 56 := hBm0.of_kept hk1
  have hBm : Mapped st2.data.dmem (B m) 56 := keepM hS.2.1 hBm1 (oldB hpre)
  have hvM : Mapped st2.data.dmem (vOf m) 24 := keepM hS.2.1 (hpre.vM.of_kept hk1) (oldV hpre)
  have vB' := vB hpre
  unfold Apart at vB'
  have hrsp : rspOf st2.data = B m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
  have hr14 : reg st2.data .r14 = vOf m := (hS.1 _ rfl).trans h14
  let E := Env.ofMachine st2.data [(B m, 56), (vOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SP st2.data := by match_auto using [SP] [hrsp, hr14]
  ok_split wR_ok with hk hax hsp hmem hr
  refine walk_then hp wR hwf (by walk_ret) hpc2 hm ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  have hd : st'.data.dmem = st2.data.dmem := hm'.dmem_eq hwf hmem
  have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st'.data q = reg d1 q := fun q hq =>
    (keep_of hm' hk hq).trans (hS.1 _ (by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl))
  have hlt : lenM m < ncap 24 (capM m) := by unfold ncap; omega
  have hpos : 0 < ncap 24 (capM m) * 24 := by omega
  have hwM1 : Mapped d1.dmem (W 264 m) (stack + 272) := hpre.stk.wMap.of_kept hk1
  have hbW := moved_apart hM hwM1 hpos (by omega) (oldW hpre)
  refine .done _ ⟨hpc', ?_, (hcs _ (by simp)).trans hbx, (hcs _ (by simp)).trans h12, (hcs _ (by simp)).trans h13,
    (hcs _ (by simp)).trans h14, (hcs _ (by simp)).trans h15, (hcs _ (by simp)).trans hbp,
    (reg_of hm' hsp).trans (eval_ptr rfl 8), by rw [hd]; exact hV2, by rw [hd, hlen2, hv16],
    by rw [hd, hcap2]; exact hlt, ?_, hmiss, ?_, ?_, ?_, hm'.df.trans (hS.2.2.trans hdf1), ?_, ?_⟩
  · refine (reg_of hm' hax).trans ?_
    show E.load 1 8 8 = _
    rw [load_eq (r := 1) rfl hvM (by decide), hd]
    rfl
  · rw [hd, hel2]
    refine elems_keep hfr1 fun i hi => ?_
    have hc : capM m ≠ 0 := by intro h; rw [h] at hfull; rw [hfull] at hi; omega
    exact blk_outB hpre hc i (by omega)
  · rw [hd, hcap2]
    have hR := Realloc.of_moved hM
    exact ⟨fun i hi h => GrowKit.none_back (fun q hq => mapped_in hBm0 (inRange_le hq (by decide))) hfr1 hk1
      (hR.1 i hi h), hR.2.1, fun q a b => (hR.2.2 q a b).trans (hl1 q)⟩
  · rw [hd, hcap2]
    exact hbW
  · rw [hd]
    refine hws1.keep hF fun p hp i hi => ?_
    have ho : 8 ≤ p.1 ∧ p.1 ≤ 48 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hn := oldB hpre (p.1 + i) (by omega)
    unfold NoWrap at hBn
    rintro (h | h | h | h | h)
    · revert h; range_omega
    · exact hn h
    · exact hM.not_new (hBm1 _ (by omega)) hn h
    · revert h; range_omega
    · revert h; range_omega
  · intro q hq h
    rw [hd]
    exact hS.2.1 q hq (hk1 q h)
  · rw [hd, hcap2]
    refine (hfr1.trans hF).mono fun q h => ?_
    rcases h with h | h | h | h | h | h
    · exact .inr (.inr (.inr (.inr (noGrow.B_in' hpre h))))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (inRange_le h (Nat.add_le_add_left (by decide) _)))))

end

end X86.Pilot.AddTerm
