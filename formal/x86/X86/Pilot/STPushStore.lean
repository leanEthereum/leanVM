module

public import X86.Pilot.STPushGrow
public meta import X86.Code.F.Push_e369d0fd
public meta import X86.Sym

/-!
# `Hints::push`: the capacity test, the store

`fromP`: from directive 10 (`P`), the capacity test, to the store (`T`) directly or through `grow_one`. `storeT`: the
entry's words at the slot, the length, the pops, the return (`TPost`). `tail`: both.
-/

namespace X86.Pilot.STPush

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STPushWalks
  X86.Code.F.Push_e369d0fd

@[expose] public section

theorem m24_eval (x : BitVec 64) :
    BinOp.apply .mul .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (24 * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
  rw [show (2 : Nat) % 2 ^ 64 = 2 from rfl, show (8 : Nat) % 2 ^ 64 = 8 from rfl]
  omega

variable [AllocModel]

/-- The slot after the stream's entries. -/
def slt (d : DataMem) (r : BitVec 64) (n : Nat) : BitVec 64 := ptrAt d r + BitVec.ofNat 64 (24 * n)

/-- The store's geometry as numbers. -/
theorem stNumsT {m : MachineData} {r : BitVec 64} {d d2 : MachineData} (hT : T m r d d2) :
    capAt d2.dmem r ≠ 0 ∧ (ptrAt d2.dmem r).toNat + capAt d2.dmem r * 24 ≤ 2 ^ 64 ∧
      24 * lenAt d.dmem r + 24 ≤ capAt d2.dmem r * 24 ∧
      (slt d2.dmem r (lenAt d.dmem r)).toNat = (ptrAt d2.dmem r).toNat + 24 * lenAt d.dmem r ∧
      ((ptrAt d2.dmem r).toNat + capAt d2.dmem r * 24 ≤ (W m).toNat ∨
        (W m).toNat + (stack + 336) ≤ (ptrAt d2.dmem r).toNat) ∧
      ((ptrAt d2.dmem r).toNat + capAt d2.dmem r * 24 ≤ r.toNat ∨ r.toNat + 24 ≤ (ptrAt d2.dmem r).toNat) := by
  have hlt := hT.lt
  have hc : capAt d2.dmem r ≠ 0 := by omega
  obtain ⟨-, -, -, o4, -, o6⟩ := hT.vec.own hc
  have bW := hT.bW
  unfold NoWrap at o4
  unfold Apart at bW o6
  refine ⟨hc, o4, by omega, ?_, bW, o6⟩
  unfold slt
  rw [toNat_add_ofNat _ _ (by omega)]

variable [XHostV]

/-- **The capacity test**: the store's point, through `grow_one` when full. -/
theorem fromP {k : Nat} (hp : Placed code k)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24)) {m : MachineData} {r : BitVec 64}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 10)) (hP : P m r st.data) :
    Eventually (stepX) (fun st' => st'.pc = Host.addrOf (k + 16) ∧ T m r st.data st'.data) st := by
  obtain ⟨hB, hW, h0, w0, -, -⟩ := geoP hP
  obtain ⟨hBm, hBn⟩ := frameP hP
  have hBn' := hBn
  unfold NoWrap at hBn'
  have rN := hP.rN
  have rW := hP.rW
  unfold NoWrap at rN
  unfold Apart at rW
  have br : (B m).toNat + 56 ≤ r.toNat ∨ r.toNat + 24 ≤ (B m).toNat := by omega_only [rW, hB, hW, h0]
  have hrsp := hP.rsp
  have hax := hP.rax
  let E := Env.ofMachine st.data [(B m, 56), (r, 24)] (fun _ => 0) (Host.addrOf (k + 16)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨hP.rM, hP.rN⟩] [br, hBn', rN]
  have hm : Match E SG st.data := by match_with using [SG] [hrsp, hax] []
  ok_split wG_ok with g0bx g013 g0sp g0k g0mem g1bx g113 g1di g1sp g1k g1ra g1ww g1rg
  have l0 : E.load 1 0 8 = BitVec.ofNat 64 (capAt st.data.dmem r) := by
    rw [load_eq (r := 1) rfl hP.rM (by decide), BitVec.add_zero]
    unfold capAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have l16 : E.load 1 16 8 = BitVec.ofNat 64 (lenAt st.data.dmem r) := by
    rw [load_eq (r := 1) rfl hP.rM (by decide)]
    unfold lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hl8 := hP.vec.capOk
  have hle := hP.vec.le
  have ht : (SBool.not (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8))).eval E =
      !decide (lenAt st.data.dmem r = capAt st.data.dmem r) := by
    show (!(CmpOp.apply .eq .W64 (E.load 1 16 8) (E.load 1 0 8))) = _
    rw [l16, l0, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine walk_then hp wG hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, trivial⟩
  · have hne : lenAt st.data.dmem r ≠ capAt st.data.dmem r := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    exact .done _ ⟨hpc', noGrowT hP (hm'.dmem_eq hwf g0mem) hm'.df ((reg_of hm' g0bx).trans (ptr0 rfl))
      ((reg_of hm' g013).trans l16) (reg_all hm' g0k (by simp)) (reg_all hm' g0k (by simp))
      (reg_all hm' g0k (by simp)) (reg_all hm' g0k (by simp)) ((reg_of hm' g0sp).trans (eval_ptr rfl 8)) hne⟩
  · have hfull : lenAt st.data.dmem r = capAt st.data.dmem r := by
      have h := hc.1
      dsimp only at h
      rw [ht] at h
      simpa using h
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (B m) 8) := by
      have h := hm'.sameOutside_range hwf g1ww (r := 0) (sz := 56) (lo := 0) (hi := 8) rfl (hBn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hsp1 : rspOf st'.data = B m := (reg_of hm' g1sp).trans (ptr0 rfl)
    have hdi : reg st'.data .rdi = r := (reg_of hm' g1di).trans (ptr0 rfl)
    exact call_leaf hpc' hg (growPreP hP hf hk1 hm'.df hsp1 hdi hfull) fun st2 hpc2 hsp2 hq =>
      .done _ ⟨hpc2, growT hP hf hk1 hm'.df hsp1 hdi ((reg_of hm' g1bx).trans (ptr0 rfl))
        ((reg_of hm' g113).trans l16) (reg_all hm' g1k (by simp)) (reg_all hm' g1k (by simp))
        (reg_all hm' g1k (by simp)) (reg_all hm' g1k (by simp)) hfull hsp2 hq⟩

/-- The store's environment: the frame, the header, the slot. -/
abbrev Et (d2 m : MachineData) (r : BitVec 64) (n : Nat) : Env :=
  Env.ofMachine d2 [(B m, 56), (r, 24), (slt d2.dmem r n, 24)] (fun _ => 0) 0

/-- **The store and the return**. -/
theorem storeT {k : Nat} (hp : Placed code k) {m : MachineData} {r : BitVec 64} {d : MachineData}
    (hP : P m r d) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 16)) (hT : T m r d st.data) :
    Eventually (stepX) (TPost m r d) st := by
  obtain ⟨hB, hW, h0, w0, wGa, b0⟩ := geoP hP
  obtain ⟨hc, n1, n2, n3, n4, n5⟩ := stNumsT hT
  unfold TPost VPush
  have h13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (lenAt d.dmem r) := hT.r13
  have hlt := hT.lt
  have hxs := hT.xs
  have hnb := hT.nb
  generalize hn : lenAt d.dmem r = n at h13 hlt hxs hnb n2 n3 ⊢
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hT.vec.own hc
  have hBn := (frameP hP).2
  have hBn' := hBn
  unfold NoWrap at hBn'
  have rN := hP.rN
  have rW := hP.rW
  have rG := hP.rG
  unfold NoWrap at rN
  unfold Apart at rW rG
  have hsM : Mapped st.data.dmem (slt st.data.dmem r n) 24 := fun i hi => by
    have := o3 (24 * n + i) (by omega_only [n2, hi])
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact this
  have hsN : NoWrap (slt st.data.dmem r n) 24 := by unfold NoWrap; omega_only [n3, n1, n2]
  have hsN' := hsN
  unfold NoWrap at hsN'
  have br : (B m).toNat + 56 ≤ r.toNat ∨ r.toNat + 24 ≤ (B m).toNat := by omega_only [rW, hB, hW, h0]
  have bs : (B m).toNat + 56 ≤ (slt st.data.dmem r n).toNat ∨ (slt st.data.dmem r n).toNat + 24 ≤ (B m).toNat := by
    omega_only [n3, n4, n2, hB, hW, h0]
  have rs : r.toNat + 24 ≤ (slt st.data.dmem r n).toNat ∨ (slt st.data.dmem r n).toNat + 24 ≤ r.toNat := by
    omega_only [n3, n5, n2]
  have hwf : (Et st.data m r n).WF := by
    env_with [⟨hT.fM, hBn⟩, ⟨hT.rM, hP.rN⟩, ⟨hsM, hsN⟩] [br, bs, rs, hBn', rN, hsN']
  have hrsp := hT.rsp
  have hbx := hT.rbx
  have hl8 : (Et st.data m r n).load 1 8 8 = ptrAt st.data.dmem r := load_eq (r := 1) rfl hT.rM (by decide)
  have hn64 : n < 2 ^ 64 := by have := hT.vec.capOk; omega
  have hm : Match (Et st.data m r n) SS st.data := by
    match_with using [SS, slotS, Et] [hrsp, hbx] []
    show BinOp.apply .add .W64 ((Et st.data m r n).load 1 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (st.data.regs.get64 .r13) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8)) = _
    rw [hl8, h13, m24_eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
      Env.base_eq (show (Et st.data m r n).regions[2]? = some (slt st.data.dmem r n, 24) from rfl),
      BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  refine walk_then hp wS hwf (by walk_ret) hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  ok_split wS_ok with spop ssp sl16 s0 s8 s16 sww srg
  have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
  have hf : SameOutside st.data.dmem st'.data.dmem (fun a =>
      (r.toNat + 16 ≤ a.toNat ∧ a.toNat < r.toNat + 24) ∨
        ((slt st.data.dmem r n).toNat ≤ a.toNat ∧ a.toNat < (slt st.data.dmem r n).toNat + 24)) := by
    refine (hm'.sameOutside_within hwf sww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [Et, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨h1, h2⟩
    · simp only [Et, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr ⟨by omega_only [h1], by omega_only [h2]⟩
  have hww : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (r + BitVec.ofNat 64 o) = word st.data.dmem (r + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [rN, ho, hi])]
      omega_only [rs, ho, hi]
  have hcap' : capAt st'.data.dmem r = capAt st.data.dmem r := by
    unfold capAt
    have := hww 0 (by decide)
    simp only [BitVec.add_zero] at this
    rw [this]
  have hptr' : ptrAt st'.data.dmem r = ptrAt st.data.dmem r := hww 8 (by decide)
  have hlen' : lenAt st'.data.dmem r = n + 1 := by
    unfold lenAt
    rw [hm'.word hwf (r := 1) (sz := 24) (by rw [srg]; rfl) rfl (by decide), sl16]
    show (BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1)).toNat = _
    rw [h13, addN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hT.vec.capOk; omega)]
  have hb0 : ∀ i < size, ¬((r.toNat + 16 ≤ (base + BitVec.ofNat 64 i).toNat ∧
      (base + BitVec.ofNat 64 i).toNat < r.toNat + 24) ∨ ((slt st.data.dmem r n).toNat ≤
      (base + BitVec.ofNat 64 i).toNat ∧ (base + BitVec.ofNat 64 i).toNat < (slt st.data.dmem r n).toNat + 24)) :=
    fun i hi => by
      have oG := o5
      unfold Apart at oG
      rw [toNat_add_ofNat _ _ (by omega_only [b0, hi])]
      omega_only [rG, oG, n3, n2, hi]
  have hl' : ∀ a, live st'.data.dmem a = live st.data.dmem a := MallocKit.live_eq hf hb0
  have hsw : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (slt st.data.dmem r n + BitVec.ofNat 64 o) =
      (loadSym wS.S0.mem 2 o 8).eval (Et st.data m r n) := fun o ho =>
    hm'.word hwf (r := 2) (sz := 24) (by rw [srg]; rfl) rfl ho
  have hBm := hT.fM
  refine ⟨exit_ret (r := 0) rfl hBm (o := 48) (by decide) (hT.words (48, word m.dmem (rspOf m)) (by simp [ws])) hpc',
    exit_rsp hm' rfl ssp (k := 56) (B_ret8 m), ⟨⟨by rw [hlen', hcap']; omega_only [hlt],
      by rw [hcap']; exact hT.vec.capOk, fun _ => ?_⟩, by rw [hlen'], ?_, fun i hi h => ?_,
      by rw [hptr', hl']; exact hT.ol, fun a h1 h2 => ?_, ?_⟩,
    exit_saved hm' (r := 0) rfl hBm spop (fun p hp => ?_) fun q hq hn' => ?_,
    fun a ha hs => hk' a (hT.ko a ha hs), hm'.df.trans hT.df⟩
  · rw [hcap', hptr']
    exact ⟨o1, by rw [hl']; exact o2, o3.of_kept hk', o4, o5, o6⟩
  · rw [hptr', elems_push' hf fun i hi => ?_, hxs, elem3]
    · rw [show ptrAt st.data.dmem r + BitVec.ofNat 64 (24 * n) = slt st.data.dmem r n from rfl]
      have w0' := hsw 0 (by decide)
      simp only [BitVec.add_zero] at w0'
      rw [w0', hsw 8 (by decide), hsw 16 (by decide), s0, s8, s16]
      show _ ++ [[st.data.regs.get64 .r14, st.data.regs.get64 .r15, st.data.regs.get64 .r12]] = _
      have a14 : st.data.regs.get64 .r14 = word m.dmem (eOf m) := hT.r14
      have a15 : st.data.regs.get64 .r15 = word m.dmem (eOf m + BitVec.ofNat 64 8) := hT.r15
      have a12 : st.data.regs.get64 .r12 = word m.dmem (eOf m + BitVec.ofNat 64 16) := hT.r12
      rw [a14, a15, a12]
      rfl
    · rw [toNat_add_ofNat _ _ (by omega_only [n1, n2, hi])]
      omega_only [n3, n5, n2, hi]
  · rw [hcap'] at hi
    rw [hptr'] at h ⊢
    exact hnb i hi h
  · rw [hl']
    exact hT.lv a h1 (by rw [← hptr']; exact h2)
  · rw [hcap', hptr']
    refine (hT.fr.trans hf).mono fun a h => ?_
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact .inl (by rw [inRange_iff rN]; omega_only [h1, h2])
    · exact .inr (.inr (.inl (by rw [inRange_iff n1]; omega_only [h1, h2, n3, n2])))
  · have hm6 : p ∈ pushes := hp
    simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hm6
    rcases hm6 with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hT.words (8, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hT.words (16, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hT.words (24, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hT.words (32, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hT.words (40, reg m .r15) (by simp [ws])⟩
  · have hm6 := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
    rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp [pushes]) hn'
    · exact hT.rbp
    · exact absurd (by simp [pushes]) hn'
    · exact absurd (by simp [pushes]) hn'
    · exact absurd (by simp [pushes]) hn'
    · exact absurd (by simp [pushes]) hn'

/-- **From directive 10**: the push onto the stream's vector, the return. -/
theorem tail {k : Nat} (hp : Placed code k)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 24) (GrowOne.Post 8 24)) {m : MachineData} {r : BitVec 64}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 10)) (hP : P m r st.data) :
    Eventually (stepX) (TPost m r st.data) st :=
  Eventually.bind (fromP hp hg hpc hP) fun _ ⟨hpc2, hT⟩ => storeT hp hP hpc2 hT

end

end X86.Pilot.STPush
