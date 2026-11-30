module

public import X86.Pilot.LeafBalanceLayerChi
public import X86.Pilot.LeafBalanceW5

/-!
# `prove_balance`: `chi`'s block (852 to 872, `L852`)

For an empty point walk `w852` goes to the round's cut with `chi` empty (capacity 0, pointer 8). Else it calls
`__rust_alloc(16 len, 8)`; the block is fresh (`Own.cons`), and walk `w860` (the null check refuted) writes `chi`'s
vector `{len, block, 0}`, `λ`'s words, the round's length and `r = None` (`toCS`).
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceW5 X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes)
open X86.Pilot.StackOpenHead (MkBytes StBytes)

@[expose] public section

/-- The words a walk to the round's cut writes, read back. -/
theorem wordsCS [Labels] {m : MachineData} {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (hwf : E.WF)
    (hr : S.regions[0]? = some 2400) (hb : E.regions[0]? = some (b0 m, 2400)) {lam : V} {len : Nat}
    {v : BitVec 64} (h40 : (loadSym S.mem 0 40 8).eval E = 0#64)
    (h56 : (loadSym S.mem 0 56 8).eval E = FieldPowers.lo lam) (h144 : (loadSym S.mem 0 144 8).eval E =
      FieldPowers.hi lam) (h64 : (loadSym S.mem 0 64 8).eval E = BitVec.ofNat 64 len)
    (h408 : (loadSym S.mem 0 408 8).eval E = BitVec.ofNat 64 len) (h416 : (loadSym S.mem 0 416 8).eval E = v)
    (h424 : (loadSym S.mem 0 424 8).eval E = 0#64) :
    WordsAt d.dmem (B m) [(8, 0#64), (24, FieldPowers.lo lam), (112, FieldPowers.hi lam), (32, BitVec.ofNat 64 len),
      (376, BitVec.ofNat 64 len), (384, v), (392, 0#64)] := by
  have e : ∀ o, B m + BitVec.ofNat 64 o = b0 m + BitVec.ofNat 64 (o + 32) := fun o => by
    rw [b0_off m (by omega), Nat.add_sub_cancel]; rfl
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [] <;> rw [e] <;>
    rw [hm.word hwf (r := 0) (sz := 2400) hr hb (by decide)]
  · exact h40
  · exact h56
  · exact h144
  · exact h64
  · exact h408
  · exact h416
  · exact h424

theorem zero_of [Labels] {E : Env} {x : Reg64} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg x) (.reg x)) (.lit 0)).eval E = b) : b = true ↔ E.regs x = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [← h, beq_iff_eq]
  rfl

/-- The spare buffers through writes missing frame 544 to 616. -/
theorem SpareAt.keep {d d' : DataMem} {m : MachineData} (h : SpareAt d m) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ o, 544 ≤ o → o < 616 → ¬X (fa m o)) : SpareAt d' m := by
  have kw : ∀ o, 544 ≤ o → o + 8 ≤ 616 → word d' (fa m o) = word d (fa m o) := fun o h1 h2 =>
    hf.word fun j hj hx => hX (o + j) (by omega) (by omega) (by rw [← fa_add]; exact hx)
  intro t ht
  obtain ⟨s0, s8, s16⟩ := h t ht
  exact ⟨(kw _ (by omega) (by omega)).trans s0, (kw _ (by omega) (by omega)).trans s8,
    (kw _ (by omega) (by omega)).trans s16⟩

/-- The round's cut's walk ranges. -/
def limB : List (Nat × Nat × Nat) := [(0, 40, 48), (0, 56, 72), (0, 144, 152), (0, 408, 432)]

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat}

theorem fwB_spare {m : MachineData} (hpre : Pre C I K m) (hK : 32 ≤ K) {o : Nat} (h1 : 544 ≤ o) (h2 : o < 616) :
    ¬FW m limB (fa m o) := by
  rintro ⟨w, hw, a1, a2⟩
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  rw [fa_toNat hpre (by omega)] at a1 a2
  simp only [limB, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> simp only [] at a1 a2 <;> omega


/-- **After `__rust_alloc`**: the block fresh, walk `w860` to the round's cut. -/
theorem afterAlloc {m : MachineData} (hpre : Pre C I K m) (hK : 656 ≤ K) (hp : Placed code k) {al : List V}
    {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {st st1 st2 : MachineState}
    (a : A852 C I k K m al be point ls lam st) (hlen : point.length ≠ 0)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)])) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24)
    (hrbx1 : reg st1.data .rbx = FieldPowers.lo lam) (hr131 : reg st1.data .r13 = FieldPowers.hi lam)
    (hr121 : reg st1.data .r12 = reg st.data .r12) (hr141 : reg st1.data .r14 = reg st.data .r14)
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp)
    (hdf1 : st1.data.df = st.data.df) (hsize : RustAlloc.sizeOf st1.data = 16 * point.length)
    (hpc2 : st2.pc = Host.addrOf (k + 860)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : NonNull RustAlloc.Post st1.data st2.data) :
    Eventually stepX (CS C I k K m al be point ls lam 0 none (popL ls) []) st2 := by
  have hbd := a.lc.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hB32 : (B m).toNat % 32 = 0 := by rw [g1]; omega
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  obtain ⟨-, hnn, hsv2⟩ := hq.1
  obtain ⟨hfr, -, hadd, hf2⟩ := hnn hq.2
  rw [hsize] at hfr hadd hf2
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv2.2.1
  have hcs2 : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hsv2.1
  have hn0 : 0 < 16 * point.length := by omega
  -- the second walk
  have hrsp2 : rspOf st2.data = B m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
  let E := Env.ofMachine st2.data [(b0 m, 2400)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM.of_kept (hk1.trans hk2), fN⟩] []
  have hrsp : st2.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hrsp2.trans (b0_add m).symm
  have hm : Match E S860 st2.data := by match_with using [S860] [hrsp] [hal]
  have hax : st2.data.regs.get64 .rax ≠ 0 := hq.2
  ok_split w860_ok with k0 sp0 r150 mm0 rg0 k1 cx1 sp1 r151 m144 m56 m64 m40 m424 m416 m408 ww1 rg1
  walk_open hp w860 hwf hpc2 hm [] [] as st3 hm3 hc3 hpc3
  · exact absurd ((zero_of hc3.1).mp rfl) hax
  have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept hwf
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (FW m limB) := frR hm3 hwf ww1 (r := 0) rfl rfl
  have hlimA : limOk [(0, 24, 32)] = true := by decide
  have hlimB : limOk limB = true := by decide
  have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
    rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
  have hWn : (RustAlloc.W st1.data).toNat = (B m).toNat - 40 - stack := by
    unfold RustAlloc.W; rw [toNat_below (by omega), hs1]; omega
  have hWb : ∀ q, InRange (RustAlloc.W st1.data) (stack + 32) q → BW K m q := fun q hq => by
    rw [X86.Sym.inRange_iff (by rw [hWn]; omega), hWn] at hq
    refine ⟨?_, by omega⟩
    rw [inStack_iff hpre, g4, g5]
    omega
  have hsM := stack_mapped hpre hbd
  have hSn := (LeafBalanceStepKit.stack_ok hpre).1
  -- the block: fresh, not data memory before
  have hnone1 : ∀ q, InRange (reg st2.data .rax) (16 * point.length) q → st1.data.dmem.get? q = none :=
    fun q hq => by
      have e : reg st2.data .rax + BitVec.ofNat 64 (q - reg st2.data .rax).toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [← e]
      exact hfr.2.1 _ hq
  have hnone : ∀ q, InRange (reg st2.data .rax) (16 * point.length) q → st.data.dmem.get? q = none :=
    fun q hq => by
      have h := hnone1 q hq
      cases hs : st.data.dmem.get? q with
      | none => rfl
      | some v =>
        have := hk1 q (by rw [hs]; rfl)
        rw [h] at this
        exact absurd this (by decide)
  let Y : BitVec 64 → Prop := fun q => (FW m [(0, 24, 32)] q ∨ InRange (reg st2.data .rax) (16 * point.length) q ∨
    InRange base size q ∨ InRange (RustAlloc.W st1.data) (stack + 32) q) ∨ FW m limB q
  have hf : SameOutside st.data.dmem st3.data.dmem Y := (hf1.trans hf2).trans hf3
  have hk : Kept st.data.dmem st3.data.dmem := hk1.trans (hk2.trans hk3)
  have hYc : ∀ q, Y q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange base size q ∨
      st.data.dmem.get? q = none := fun q hq => by
    rcases hq with (h | h | h | h) | h
    · exact .inl (fw_stack hpre (by omega) hlimA h)
    · exact .inr (.inr (hnone q h))
    · exact .inr (.inl h)
    · exact .inl (hWb q h).1
    · exact .inl (fw_stack hpre (by omega) hlimB h)
  -- the registry
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (fw_stack hpre (by omega) hlimA hx) (inRange_add base_nw hi)
  have hl3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_eq hf3 fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre (fw_stack hpre (by omega) hlimB hx) (inRange_add base_nw hi)
  have hin0 : InRange (reg st2.data .rax) (16 * point.length) (reg st2.data .rax) := by
    unfold InRange; rw [BitVec.sub_self]; exact hn0
  have hl' : ∀ q, (st.data.dmem.get? q).isSome → live st3.data.dmem q = live st.data.dmem q := fun q hs => by
    rw [hl3, hadd.2 q fun he => ?_, hl1]
    have h1 := hk1 q hs
    rw [he, hnone1 _ hin0] at h1
    exact absurd h1 (by decide)
  have hl : LiveK st.data.dmem st3.data.dmem := fun q hs _ _ => hl' q hs
  -- the transcript's bytes
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → st3.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hy => by
      obtain ⟨h1, h2, h3⟩ := hbd.psS q hq
      rcases hYc q hy with h | h | h
      · exact h2 h
      · exact h3 h
      · rw [h] at h1; exact absurd h1 (by decide)
  have hpsI := ConstraintsProvePs.psBytes_congr hpsA
  have hmk := LeafBalancePsKit.mk_congr (d := st.data.dmem) (d' := st3.data.dmem) (p := psR m) fun q hq =>
    hpsA q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inr hq)))
  have hst := LeafBalancePsKit.st_congr (d := st.data.dmem) (d' := st3.data.dmem) (p := psR m) fun q hq =>
    hpsA q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inr (.inl (.inl hq))))
  -- a stack byte is no byte of the block
  have hSnB : ∀ q, InRange (Stack K m).1 (Stack K m).2 q →
      ¬InRange (reg st2.data .rax) (16 * point.length) q := fun q hq hb => by
    have e : (Stack K m).1 + BitVec.ofNat 64 (q - (Stack K m).1).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have := hsM _ hq
    rw [e, hnone q hb] at this
    exact absurd this (by decide)
  have hsvY : ∀ p ∈ svWs m, ∀ i < 8, ¬Y (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi hy
    have hS := sv_stack hpre p hp i hi
    rcases hy with (h | h | h | h) | h
    · exact fw_sv hpre (by omega) hlimA p hp i hi h
    · exact hSnB _ hS h
    · exact LeafBalanceStepKit.stack_notBase hpre hS h
    · exact bw_sv hpre (X := fun q => InRange (RustAlloc.W st1.data) (stack + 32) q) (fun q hq => (hWb q hq).2)
        p hp i hi h
    · exact fw_sv hpre (by omega) hlimB p hp i hi h
  have hwsY : ∀ p ∈ fixW m, ∀ i < 8, ¬Y (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi hy
    have hS := fix_stack hpre (by omega) p hp i hi
    rcases hy with (h | h | h | h) | h
    · exact fw_fix hpre (by omega) hlimA p hp i hi h
    · exact hSnB _ hS h
    · exact LeafBalanceStepKit.stack_notBase hpre hS h
    · exact bw_fix hpre (X := fun q => InRange (RustAlloc.W st1.data) (stack + 32) q) (fun q hq => (hWb q hq).2)
        p hp i hi h
    · exact fw_fix hpre (by omega) hlimB p hp i hi h
  have hsp3 : rspOf st3.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
  have hrsp3 : rspOf st3.data = B m := hsp3.trans (b0_add m)
  have hrbp3 : reg st3.data .rbp = reg st.data .rbp :=
    (reg_all hm3 k1 (q := .rbp) (by simp)).trans ((hcs2 .rbp rfl).trans hrbp1)
  have hr123 : reg st3.data .r12 = reg st.data .r12 :=
    (reg_all hm3 k1 (q := .r12) (by simp)).trans ((hcs2 .r12 rfl).trans hr121)
  have hr143 : reg st3.data .r14 = reg st.data .r14 :=
    (reg_all hm3 k1 (q := .r14) (by simp)).trans ((hcs2 .r14 rfl).trans hr141)
  have hdf3 : st3.data.df = st.data.df := hm3.df.trans (hsv2.2.2.trans hdf1)
  have hWr : ∀ q, Y q → Wr K m q := fun q hq => by
    rcases hYc q hq with h | h | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · by_cases hb : PsBlk m q
      · exact .inr (.inr (.inr (.inr (.inr hb))))
      · refine .inr (.inr (.inr (.inl ?_)))
        cases hm0 : m.dmem.get? q with
        | none => rfl
        | some v =>
          have := hbd.ko q hb (by rw [hm0]; rfl)
          rw [h] at this
          exact absurd this (by decide)
  have h280 : ∀ q, InRange (psR m) 280 q → st3.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hpsA q ((LeafBalancePsKit.psBytes_split _ _ _).mpr (.inl hq))
  have hpcE := LeafBalanceStepKit.psCap_congr (LeafBalanceStepKit.hdr_of_280 h280)
  have hb3 : Body K m st3 := by
    refine LeafBalanceStepKit.Body.keep hbd (X := Y) hWr hf (fun q _ _ hs => hk q hs) hsvY hwsY
      (StackOpenHead.psOk_keep2 hbd.psOk (fun q hq => hpsA q ((LeafBalancePsKit.psBytes_split _ _ _).mpr
        (.inl (StackOpenPs.inR_shift hq (by decide))))) hk hl') ?_ hrsp3 (hrbp3.trans hbd.rbp)
      (hdf3.trans hbd.df) (fun q hq => ?_) (fun q hq => ?_) (LeafBalanceStepKit.Body.pc_n4 hbd h280).1
      (LeafBalanceStepKit.Body.pc_n4 hbd h280).2
      (LeafBalanceStepKit.Body.soMks hbd (LeafBalanceStepKit.hdr_of_280 h280) hmk).1
      (LeafBalanceStepKit.Body.soMks hbd (LeafBalanceStepKit.hdr_of_280 h280) hmk).2
    · rw [← hbd.ground]
      exact word_congr fun i hi => hpsA _ ((LeafBalancePsKit.psBytes_split _ _ _).mpr
        (.inl (inRange_add hpre.psN (by omega))))
    · obtain ⟨h1, h2, h3⟩ := hbd.psS q ((hpsI q).mp hq)
      exact ⟨hk q h1, h2, h3⟩
    · exact hbd.psV q (hq.elim (fun h => .inl ((hmk q).mp h)) fun h => .inr ((hst q).mp h))
  -- `LC`
  have hlcS : ∀ q, (InRange (fa m 80) 24 q ∨ InRange (fa m 128) 16 q ∨ InRange (fa m 400) 144 q ∨
      InRange (fa m 1728) 72 q ∨ InRange (fa m 2080) 264 q) → InRange (Stack K m).1 (Stack K m).2 q := by
    intro q hq
    rw [inStack_iff hpre, g4, g5]
    rw [inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide), inF_iff hpre (by decide),
      inF_iff hpre (by decide)] at hq
    omega
  obtain ⟨hlc3, hlcE⟩ := LC.keep hpre a.lc hb3 hf (fun q hq => by
      rcases hYc q hq with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h)))
    (fun q hq => by
      rcases hq with (h | h | h | h) | h
      · exact fw_lc hpre (by omega) hlimA h
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro hr <;> exact hSnB q (hlcS q (by simp only [hr, true_or, or_true])) h
      · exact out_lc hpre (by omega) fun hs => LeafBalanceStepKit.stack_notBase hpre hs h
      · exact bw_lc hpre (hWb q h).2
      · exact fw_lc hpre (by omega) hlimB h)
    hl (fun q h => (hpsI q).mp h) (fun q h => (hpcE q).mp h) hr123 hr143
  -- the round's cut
  have hw3 := wordsCS (m := m) (lam := lam) (len := point.length) (v := reg st3.data .r15) hm3 hwf
    (by rw [rg1]; rfl) rfl (by rw [m40]; rfl) (by rw [m56]; exact (hcs2 .rbx rfl).trans hrbx1)
    (by rw [m144]; exact (hcs2 .r13 rfl).trans hr131)
    (by rw [m64]; exact (hcs2 .r12 rfl).trans (hr121.trans a.lc.r12))
    (by rw [m408]; exact (hcs2 .r12 rfl).trans (hr121.trans a.lc.r12)) (by rw [m416]; exact (reg_of hm3 r151).symm)
    (by rw [m424]; rfl)
  have hr15 : reg st3.data .r15 = reg st2.data .rax := reg_of hm3 r151
  have h376 : word st3.data.dmem (fa m 376) = BitVec.ofNat 64 point.length :=
    hw3 (376, BitVec.ofNat 64 point.length) (by simp)
  have h384 : word st3.data.dmem (fa m 384) = reg st3.data .r15 := hw3 (384, reg st3.data .r15) (by simp)
  have hcap : capAt st3.data.dmem (fa m 376) = point.length := by
    unfold capAt; rw [h376, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := a.lc.pt.2.2; have := a.lc.pt.2.1; omega)
  have hblk : blkR st3.data.dmem (fa m 376) 16 = (reg st2.data .rax, 16 * point.length) := by
    simp only [blkR, blkAt_eq, hcap, ptrAt]
    rw [fa_add, show 376 + 8 = 384 from rfl, h384, hr15, Nat.mul_comm]
  have hSp : SpareAt st3.data.dmem m := SpareAt.keep a.sp hf fun o h1 h2 hy => by
    have hS : InRange (Stack K m).1 (Stack K m).2 (fa m o) := fa_stack hpre (by omega) (by omega)
    have e := fa_toNat hpre (m := m) (o := o) (by omega)
    rcases hy with (h | h | h | h) | h
    · obtain ⟨w, hw, a1, a2⟩ := h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      simp only [] at a1 a2
      omega
    · exact hSnB _ hS h
    · exact LeafBalanceStepKit.stack_notBase hpre hS h
    · have := (hWb _ h).2; omega
    · exact fwB_spare hpre (by omega) h1 h2 h
  have hmapS : ∀ {a : BitVec 64} {n : Nat}, Mapped st.data.dmem a n → 0 < n → NoWrap a n →
      Apart (reg st2.data .rax) (16 * point.length) a n := fun hm hn hnw =>
    AllocZeroed.fresh_apart hfr hn0 (hm.of_kept hk1) hn hnw
  have hown : Own K m st3.data.dmem (blkR st3.data.dmem (fa m 376) 16 :: lcBlks st3.data.dmem m) := by
    rw [hblk]
    refine Own.cons hlc3.own (fun _ => ⟨by rw [hl3]; exact hadd.1, hfr.2.2.1.of_kept hk3, hfr.1⟩)
      (fun i hi => ?_) (fun r hr _ h0 => ?_) (fun i hi hp => ?_) (fun i hi hp => ?_)
    · by_cases hb : PsBlk m (at' (reg st2.data .rax) i)
      · exact .inr hb
      · refine .inl ?_
        cases hm0 : m.dmem.get? (at' (reg st2.data .rax) i) with
        | none => rfl
        | some v =>
          have := hk1 _ (hbd.ko _ hb (by rw [hm0]; rfl))
          rw [hfr.2.1 i hi] at this
          exact absurd this (by decide)
    · rcases List.mem_append.mp hr with hr | hr
      · rw [hlcE] at hr
        obtain ⟨o1, o2, o3⟩ := a.lc.own.live r hr h0
        exact hmapS o2 (Nat.pos_of_ne_zero h0) o3
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact hmapS (fun i hi => hbd.ko _ (fun hb => (hpre.pbX _ hb).1 (inRange_add hpre.oNw hi))
            (hpre.oMap i hi)) (by simp) hpre.oNw
        · exact hmapS hsM (Nat.pos_of_ne_zero h0) hSn
        · exact hfr.2.2.2
        · exact hmapS (fun i hi => (hbd.psS _ ((LeafBalancePsKit.psBytes_split _ _ _).mpr
            (.inl (inRange_add hpre.psN hi)))).1) (by simp) hpre.psN
    · have h1 := (hbd.psS _ ((hpsI _).mp hp)).1
      have := hk1 _ h1
      rw [hfr.2.1 i hi] at this
      exact absurd this (by decide)
    · have h1 := LeafBalanceStepKit.psCap_mapped hbd.psOk ((hpcE _).mp hp)
      have := hk1 _ h1
      rw [hfr.2.1 i hi] at this
      exact absurd this (by decide)
  refine .done _ (toCS hpre (by omega) hlc3 hpc3 (by show st3.data.regs.get64 .rcx = _; rw [reg_of hm3 cx1]; rfl)
    hw3 hSp hown (fun _ => ⟨by rw [hr15]; exact hax, by rw [hr15, Nat.mul_comm]; exact hfr.2.2.2⟩) ?_)
  obtain ⟨n, hn⟩ := a.cont
  refine ⟨n, ?_⟩
  unfold CT0 at hn ⊢
  rw [StackOpenPs.psOf_congr hpsA]
  exact hn


/-- **`chi`'s block.** -/
theorem l852 (hK : 656 ≤ K) : L852 C I k K Kc Kg D := by
  intro hp hc m hpre al be point ls lam st a
  have hbd := a.lc.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hB32 : (B m).toNat % 32 = 0 := by rw [g1]; omega
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  have hlt : point.length < 2 ^ 64 := by have := a.lc.pt.2.2; have := a.lc.pt.2.1; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 860)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hm : Match E S852 st.data := by match_with using [S852] [hrsp] [hal]
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 point.length := a.lc.r12
  ok_split w852_ok with k0 bx0 cx0 sp0 r130 m144 m56 m64 m40 m424 m416 m408 ww0 rg0 k1 bx1 si1 di1 sp1 r131 l24
    ww1 rg1
  walk_open hp w852 hwf a.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- the empty point
    have h0 : point.length = 0 := by
      have h := (zero_of hc1.1).mp rfl
      change st.data.regs.get64 .r12 = 0 at h
      rw [h12] at h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      exact this
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m limB) := frR hm1 hwf ww0 (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
    obtain ⟨hlc1, hps1⟩ := stackStep hpre (by omega) a.lc (by decide) (Y := fun _ => False) (fun q h => h.elim)
      (hf1.mono fun q h => .inl h) hk1 (hsp1.trans (b0_add m)) (reg_all hm1 k0 (q := .rbp) (by simp)) hm1.df
      (reg_all hm1 k0 (q := .r12) (by simp)) (reg_all hm1 k0 (q := .r14) (by simp))
    have hw1 := wordsCS (m := m) (lam := lam) (len := point.length) (v := reg st1.data .r15) hm1 hwf
      (by rw [rg0]; rfl) rfl (by rw [m40]; rfl) (by rw [m56]; exact a.rax) (by rw [m144]; exact a.rdx)
      (by rw [m64]; exact h12) (by rw [m408]; exact h12)
      (by rw [m416]; exact (reg_all hm1 k0 (q := .r15) (by simp)).symm)
      (by rw [m424]; rfl)
    have h376 : word st1.data.dmem (fa m 376) = BitVec.ofNat 64 point.length :=
      hw1 (376, BitVec.ofNat 64 point.length) (by simp)
    have hblk0 : (blkR st1.data.dmem (fa m 376) 16).2 = 0 := by
      simp only [blkR, blkAt_eq, capAt, h376, h0]; rfl
    refine .done _ (toCS hpre (by omega) hlc1 hpc1 (by show st1.data.regs.get64 .rcx = _; rw [reg_of hm1 cx0]; rfl)
      hw1 (SpareAt.keep a.sp hf1 fun o h1 h2 => fwB_spare hpre (by omega) h1 h2)
      (Own.perm hlc1.own (by rw [nz_cons, nz_zero hblk0, List.nil_append])) (fun h => absurd h0 h) ?_)
    obtain ⟨n, hn⟩ := a.cont
    refine ⟨n, ?_⟩
    unfold CT0 at hn ⊢
    rw [hps1]
    exact hn
  · -- `__rust_alloc(16 len, 8)`
    have hne : point.length ≠ 0 := fun h0 => by
      have h := (zero_of hc1.1).mpr (by
        change st.data.regs.get64 .r12 = 0
        rw [h12, h0]; rfl)
      exact absurd h (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww1 (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
    have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
      rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
    have hsi : st1.data.regs.get64 .rsi = 8#64 := by rw [reg_of hm1 si1]; rfl
    have hdi : st1.data.regs.get64 .rdi = st.data.regs.get64 .r12 <<< 4 := by
      rw [reg_of hm1 di1]
      show BinOp.apply .shl .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 4) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
    have hsize : RustAlloc.sizeOf st1.data = 16 * point.length := by
      show (st1.data.regs.get64 .rdi).toNat = _
      rw [hdi, h12, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.shiftLeft_eq]
      have := a.lc.pt.2.2; have := a.lc.pt.2.1
      simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hWn : (RustAlloc.W st1.data).toNat = (B m).toNat - 40 - stack := by
      unfold RustAlloc.W; rw [toNat_below (by omega), hs1]; omega
    obtain ⟨wM, wN⟩ := part_ok (stack_mapped hpre hbd) (LeafBalanceStepKit.stack_ok hpre).1 hk1
      (b := RustAlloc.W st1.data) (n := stack + 40) (by rw [hWn, g4]; omega) (by rw [hWn, g4, g5]; omega)
    have hP : RustAlloc.Pre st1.data := by
      refine ⟨by show (st1.data.regs.get64 .rsi).toNat = 2 ^ (st1.data.regs.get64 .rsi).toNat.log2; rw [hsi]; rfl,
        by omega, wM, wN, ?_, hm1.df.trans (hbd.df.trans hpre.stk.df)⟩
      exact apart_in (LeafBalanceStepKit.stack_ok hpre).2.symm (by rw [hWn, g4]; omega)
        (by rw [hWn, g4, g5]; omega) |>.symm
    refine call_leaf hpc1 hc.ra hP fun st2 hpc2 hsp2 hq => ?_
    exact afterAlloc hpre hK hp a hne hf1 hk1 hsp1 ((reg_of hm1 bx1).trans a.rax) ((reg_of hm1 r131).trans a.rdx)
      (reg_all hm1 k1 (q := .r12) (by simp)) (reg_all hm1 k1 (q := .r14) (by simp))
      (reg_all hm1 k1 (q := .rbp) (by simp)) hm1.df hsize hpc2 hsp2 hq
end

end

end X86.Pilot.LeafBalanceLayer
