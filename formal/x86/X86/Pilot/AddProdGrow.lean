module

public import X86.Pilot.AddProdLoop
public import X86.Pilot.AddTermGrow
public meta import X86.Code.F.Add_product_c8be44e2
public meta import X86.Sym

/-!
# `constraints::Form::add_product`: the push's capacity test and `grow_one`

No group with the key: the store's point when the groups have room (`noGrow`), else the call to `grow_one`
(`callPre` its precondition) and the walk back (`afterCall`), both reaching `St`.
-/

namespace X86.Pilot.AddProd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.AddProdWalks
  X86.Code.F.Add_product_c8be44e2

@[expose] public section

def growL : Label :=
  "_RNvMs7_NtCsaWpKMZoDXGk_5alloc7raw_vecINtB5_6RawVecNtNtCs7AEUeLLfiuW_10stable_pcs10stack_open10StackClaimE8grow_one\
Cs6aX68PUoJQI_19stable_lean_vm_core"

variable [AllocModel]

/-- What the stack facts give as numbers. -/
structure Geo (m : MachineData) : Prop where
  hB : (B m).toNat = (rspOf m).toNat - 80
  hW : (W 296 m).toNat = (rspOf m).toNat - (stack + 296)
  h0 : stack + 296 ≤ (rspOf m).toNat
  w0 : (W 296 m).toNat + (stack + 304) ≤ 2 ^ 64
  vN : (gv m).toNat + 24 ≤ 2 ^ 64
  vW : (gv m).toNat + 24 ≤ (W 296 m).toNat ∨ (W 296 m).toNat + (stack + 304) ≤ (gv m).toNat
  wG : (W 296 m).toNat + (stack + 304) ≤ base.toNat ∨ base.toNat + size ≤ (W 296 m).toNat
  vG : (gv m).toNat + 24 ≤ base.toNat ∨ base.toNat + size ≤ (gv m).toNat
  b0 : base.toNat + size ≤ 2 ^ 64

theorem geo {m : MachineData} (hpre : Pre m) : Geo m := by
  obtain ⟨hB, hW, h0, w0⟩ := nats hpre.stk
  exact ⟨hB, hW, h0, w0, hpre.vN, hpre.vW, hpre.stk.wG, hpre.vG, base_nw⟩

/-- The frame's first 80 bytes are in the window. -/
theorem B_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 80 q) :
    InRange (W 296 m) (stack + 296) q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  unfold InRange at *
  rw [BitVec.toNat_sub] at h ⊢
  have := q.isLt
  omega

theorem B32_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m + BitVec.ofNat 64 32) 48 q) :
    InRange (B m) 80 q := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  exact h.widen0 (by decide) ((frame_ok hpre.stk).2.mono (by decide))

/-- The header's words and the registry, kept by writes to the frame. -/
theorem hdr_keep {m : MachineData} (hpre : Pre m) {d : DataMem} (hfr : SameOutside m.dmem d (InRange (B m) 80))
    (hk : Kept m.dmem d) :
    VecAt d (gv m) 32 ∧ word d (gv m) = word m.dmem (gv m) ∧ ptrAt d (gv m) = ptrM m ∧
      lenAt d (gv m) = lenM m ∧ ∀ q, live d q = live m.dmem q := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  have hv0 : word d (gv m) = word m.dmem (gv m) := hfr.word fun i hi => by range_omega
  have hv8 : ptrAt d (gv m) = ptrM m := hfr.word fun i hi => by range_omega
  have hv16 : lenAt d (gv m) = lenM m := by
    unfold lenAt lenM lenAt
    rw [hfr.word fun i hi => by range_omega]
  have hl : ∀ q, live d q = live m.dmem q := GrowKit.live_of_same hfr fun i hi => by range_omega
  exact ⟨hpre.vec.keep hv0 hv8 hv16 hl hk, hv0, hv8, hv16, hl⟩

/-- The block misses the frame. -/
theorem blk_outB {m : MachineData} (hpre : Pre m) (hc : capM m ≠ 0) :
    ∀ i < capM m * 32, ¬InRange (B m) 80 (ptrM m + BitVec.ofNat 64 i) := by
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
  have bW := hpre.bW hc
  have hBn := (frame_ok hpre.stk).2
  have hA : Apart (ptrM m) (capM m * 32) (B m) 80 := by
    unfold Apart at bW ⊢
    omega
  exact fun i hi => not_inRange_of_apart hA o4 (hBn.mono (by omega)) hi

/-- **Room in the groups**: the store's point, nothing moved. -/
theorem noGrow {m : MachineData} (hpre : Pre m) {st : MachineState} (hH : Pt m (lenM m) st)
    (hne : lenM m ≠ capM m) : St m st := by
  have hfr : SameOutside m.dmem st.data.dmem (InRange (B m) 80) := hH.fr.mono fun q h => B32_in hpre h
  obtain ⟨hV, hv0, hv8, hv16, hl⟩ := hdr_keep hpre hfr hH.cf.kept
  have hle := hpre.vec.le
  have hc : capM m ≠ 0 := by unfold lenM capM at *; omega
  have hcap : capAt st.data.dmem (gv m) = capM m := by unfold capAt capM capAt; rw [hv0]
  obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
  have hblk : blkM m = capM m * 32 := by unfold blkM blkAt; exact AddTerm.if_neg' hc
  have hout := blk_outB hpre hc
  refine ⟨by rw [hv8]; exact hH.rax, hH.rbx, hH.rbp, hH.rcx, hH.r8, hH.r12, hH.r13, hH.r14, hH.r15, hH.rsp, hV,
    hv16, by rw [hcap]; unfold lenM capM at *; omega, ?_, hH.miss, ?_, ?_, hH.cf.words, hH.cf.df,
    KeptOut.of_kept hH.cf.kept _, hfr.mono fun q h => .inr (.inr (.inr (.inr (B_in hpre h))))⟩
  · rw [hv8]
    exact elems_keep hfr fun i hi => hout i (by unfold lenM capM at *; omega)
  · rw [hv8, hcap, hblk]
    exact Realloc.refl (by unfold capM ptrM at *; exact o4) fun q => hl q
  · rw [hv8, hcap]
    exact hpre.bW hc

/-- `grow_one`'s window is the stack below the frame. -/
theorem gw {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m) : GrowOne.W d = W 296 m := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
  apply BitVec.eq_of_toNat_eq
  unfold GrowOne.W
  rw [hsp, toNat_below (by omega), hB, hW]
  omega

/-- **`grow_one`'s precondition** at the call, the header kept since the entry. -/
theorem callPre {m d : MachineData} (hpre : Pre m) (hrdi : reg d .rdi = gv m) (hsp : rspOf d = B m)
    (hfr : SameOutside m.dmem d.dmem (InRange (B m) 80)) (hk : Kept m.dmem d.dmem) (hdf : d.df = m.df)
    (hfull : lenM m = capM m) : GrowOne.PreNN 8 32 d := by
  obtain ⟨hV, hv0, hv8, hv16, hl⟩ := hdr_keep hpre hfr hk
  have hcap : capAt d.dmem (gv m) = capM m := by unfold capAt capM capAt; rw [hv0]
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

/-- The old block misses a range apart from it. -/
theorem oldOut {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hn : NoWrap a n)
    (h : capM m ≠ 0 → Apart (ptrM m) (capM m * 32) a n) :
    ∀ i < n, ¬InRange (ptrM m) (blkM m) (a + BitVec.ofNat 64 i) := by
  intro i hi
  unfold blkM blkAt
  split
  · intro hin
    rw [inRange_iff (by have := (ptrAt m.dmem (gv m)).isLt; omega)] at hin
    omega
  · next hc =>
    obtain ⟨-, -, -, o4, -, -⟩ := hpre.vec.own hc
    exact not_inRange_of_apart (h hc).symm hn o4 hi

theorem oldB {m : MachineData} (hpre : Pre m) : ∀ i < 88, ¬InRange (ptrM m) (blkM m) (B m + BitVec.ofNat 64 i) :=
  oldOut hpre (frame_ok hpre.stk).2 fun hc => by
    obtain ⟨hB, hW, h0, w0, -, -, -, -, -⟩ := geo hpre
    have := hpre.bW hc
    unfold Apart at this ⊢
    unfold capM ptrM at *
    omega

theorem oldV {m : MachineData} (hpre : Pre m) : ∀ i < 24, ¬InRange (ptrM m) (blkM m) (gv m + BitVec.ofNat 64 i) :=
  oldOut hpre hpre.vN fun hc => (hpre.vec.own hc).2.2.2.2.2

theorem oldW {m : MachineData} (hpre : Pre m) :
    ∀ i < stack + 304, ¬InRange (ptrM m) (blkM m) (W 296 m + BitVec.ofNat 64 i) :=
  oldOut hpre hpre.stk.wNw hpre.bW

variable [XHostV] in
/-- **Back from `grow_one`**: the header's new block read, the spills reloaded, the store's point. -/
theorem afterCall {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hfull : lenM m = capM m)
    (hmiss : ∀ t < lenM m, word m.dmem (slot m t) ≠ mnOf m) {d1 : MachineData} (hrdi : reg d1 .rdi = gv m)
    (hsp1 : rspOf d1 = B m) (hfr1 : SameOutside m.dmem d1.dmem (InRange (B m) 80)) (hk1 : Kept m.dmem d1.dmem)
    (hdf1 : d1.df = m.df) (hws1 : WordsAt d1.dmem (B m) ((16, loOf m) :: (24, hiOf m) :: ws m))
    (hbx : reg d1 .rbx = BitVec.ofNat 64 (lenM m)) (hbp : reg d1 .rbp = BitVec.ofNat 64 (32 * lenM m))
    (h12 : reg d1 .r12 = aOf m) (h13 : reg d1 .r13 = selfOf m) (h14 : reg d1 .r14 = bOf m)
    (h15 : reg d1 .r15 = mnOf m) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 36)) (hsp2 : rspOf st2.data = rspOf d1 + 8#64)
    (hq : GrowOne.Post 8 32 d1 st2.data) :
    Eventually (stepX) (fun st => st.pc = Host.addrOf (k + 39) ∧ St m st) st2 := by
  obtain ⟨hV1, hv0, hv8, hv16, hl1⟩ := hdr_keep hpre hfr1 hk1
  have hcap1 : capAt d1.dmem (gv m) = capM m := by unfold capAt capM capAt; rw [hv0]
  have hblk1 : blkAt d1.dmem (gv m) 32 = blkM m := by unfold blkM blkAt; rw [hcap1]; rfl
  have hg := gw hpre hsp1
  obtain ⟨hB, hW, h0, w0, vN, vW, wG, vG, b0⟩ := geo hpre
  obtain ⟨hV2, hcap2, hlen2, hel2, hM, hF, hS⟩ := growPost (w := 4) hrdi hV1 (by rw [hv16, hcap1]; exact hfull)
    (by rw [hcap1]; exact hpre.fit hfull) (by decide) rfl (by decide) (hpre.vM.of_kept hk1) hpre.vN hpre.vG
    (by rw [hg]; exact hpre.vW.mono (Nat.le_refl _) (by omega)) (by rw [hg]; exact hpre.stk.wNw.mono (by omega)) hq
  rw [hcap1] at hcap2
  rw [hv8, hv16] at hel2
  rw [hv8, hblk1, hcap1] at hM
  rw [hv8, hblk1, hcap1, hg] at hF
  rw [hv8, hblk1] at hS
  obtain ⟨hBm0, hBn⟩ := frame_ok hpre.stk
  have hBm1 : Mapped d1.dmem (B m) 88 := hBm0.of_kept hk1
  have hBm : Mapped st2.data.dmem (B m) 88 := AddTerm.keepM hS.2.1 hBm1 (oldB hpre)
  have hvM : Mapped st2.data.dmem (gv m) 24 := AddTerm.keepM hS.2.1 (hpre.vM.of_kept hk1) (oldV hpre)
  have vB' := vB hpre
  unfold Apart at vB'
  have hrsp : rspOf st2.data = B m + BitVec.ofNat 64 8 := by rw [hsp2, hsp1]
  have hr13 : reg st2.data .r13 = gv m + BitVec.ofInt 64 (-24) := ((hS.1 _ rfl).trans h13).trans (gv_back _)
  have hfw : ∀ p ∈ (16, loOf m) :: (24, hiOf m) :: ws m, ∀ i < 8,
      ¬(InRange (gv m) 16 (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
        InRange (ptrM m) (blkM m) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
        InRange (ptrAt st2.data.dmem (gv m)) (ncap 32 (capM m) * 32) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
        InRange base size (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) ∨
        InRange (W 296 m) (stack + 216) (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i)) := by
    intro p hp i hi
    have ho : 16 ≤ p.1 ∧ p.1 ≤ 80 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hn := oldB hpre (p.1 + i) (by omega)
    unfold NoWrap at hBn
    rintro (h | h | h | h | h)
    · revert h; range_omega
    · exact hn h
    · exact hM.not_new (hBm1 _ (by omega)) hn h
    · revert h; range_omega
    · revert h; range_omega
  have hws2 := hws1.keep hF hfw
  let E := Env.ofMachine st2.data [(B m, 88), (gv m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E AddProdWalks.SP st2.data := by match_auto using [AddProdWalks.SP] [hrsp, hr13]
  ok_split wR_ok with hk hax hcx h8 hsp hmem hr
  refine walk_then hp wR hwf (by walk_ret) hpc2 hm ⟨fun st' ⟨hm', _, hpc'⟩ => ?_, trivial⟩
  have hd : st'.data.dmem = st2.data.dmem := hm'.dmem_eq hwf hmem
  have hcs : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st'.data q = reg d1 q := fun q hq =>
    (keepR hm' hk hq).trans (hS.1 _ (by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl))
  have hlt : lenM m < ncap 32 (capM m) := by unfold ncap; omega
  have hpos : 0 < ncap 32 (capM m) * 32 := by omega
  have hwM1 : Mapped d1.dmem (W 296 m) (stack + 304) := hpre.stk.wMap.of_kept hk1
  have hbW := moved_apart hM hwM1 hpos (by omega) (oldW hpre)
  have hwd : ∀ o v, (o, v) ∈ (16, loOf m) :: (24, hiOf m) :: ws m → (Sym.load 0 o 8).eval E = v := fun o v h => by
    show E.load 0 o 8 = v
    have ho : o + 8 ≤ 88 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
    rw [load_eq (r := 0) rfl hBm ho]
    exact hws2 _ h
  refine .done _ ⟨hpc', ?_, (hcs _ (by simp)).trans hbx, (hcs _ (by simp)).trans hbp,
    (reg_of hm' hcx).trans (hwd 16 _ (by simp)), (reg_of hm' h8).trans (hwd 24 _ (by simp)),
    (hcs _ (by simp)).trans h12, (hcs _ (by simp)).trans h13, (hcs _ (by simp)).trans h14,
    (hcs _ (by simp)).trans h15, (reg_of hm' hsp).trans (eval_ptr rfl 8), by rw [hd]; exact hV2,
    by rw [hd, hlen2, hv16], by rw [hd, hcap2]; exact hlt, ?_, hmiss, ?_, ?_, ?_, hm'.df.trans (hS.2.2.trans hdf1),
    ?_, ?_⟩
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
    exact ⟨fun i hi h => GrowKit.none_back (fun q hq => AddTerm.mapped_in hBm0 (AddTerm.inRange_le hq (by decide)))
      hfr1 hk1 (hR.1 i hi h), hR.2.1, fun q a b => (hR.2.2 q a b).trans (hl1 q)⟩
  · rw [hd, hcap2]
    exact hbW
  · rw [hd]
    exact fun p hp => hws2 p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))
  · intro q hq h
    rw [hd]
    exact hS.2.1 q hq (hk1 q h)
  · rw [hd, hcap2]
    refine (hfr1.trans hF).mono fun q h => ?_
    rcases h with h | h | h | h | h | h
    · exact .inr (.inr (.inr (.inr (B_in hpre h))))
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (AddTerm.inRange_le h (Nat.add_le_add_left (by decide) _)))))

end

end X86.Pilot.AddProd
