module

public import X86.Pilot.STStreamCap
public meta import X86.Code.F.Stream_8ace1ff9
public meta import X86.Sym

/-!
# `Hints::stream`: the store

The element `[capW, q, n, 0, 8, 0]` stored at the slot after the vector's elements, the length, the pops, the return
with the new element's entries (`store`, `storeRet`); the length's overflow trap refuted.
-/

namespace X86.Pilot.STStream

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.STStreamWalks
  X86.Code.F.Stream_8ace1ff9

@[expose] public section

/-- A six-word element. -/
theorem elem6 (d : DataMem) (p : BitVec 64) (j : Nat) :
    elem d p 6 j = [word d (p + BitVec.ofNat 64 (48 * j)), word d (p + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 8),
      word d (p + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 16),
      word d (p + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 24),
      word d (p + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 32),
      word d (p + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 40)] := by
  show [word d (p + BitVec.ofNat 64 (8 * (6 * j + 0))), word d (p + BitVec.ofNat 64 (8 * (6 * j + 1))),
    word d (p + BitVec.ofNat 64 (8 * (6 * j + 2))), word d (p + BitVec.ofNat 64 (8 * (6 * j + 3))),
    word d (p + BitVec.ofNat 64 (8 * (6 * j + 4))), word d (p + BitVec.ofNat 64 (8 * (6 * j + 5)))] = _
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show 8 * (6 * j + 0) = 48 * j by omega, show 8 * (6 * j + 1) = 48 * j + 8 by omega,
    show 8 * (6 * j + 2) = 48 * j + 16 by omega, show 8 * (6 * j + 3) = 48 * j + 24 by omega,
    show 8 * (6 * j + 4) = 48 * j + 32 by omega, show 8 * (6 * j + 5) = 48 * j + 40 by omega]

variable [AllocModel]

/-- The slot after the elements. -/
def sl (d : DataMem) (m : MachineData) : BitVec 64 := ptrAt d (vOf m) + BitVec.ofNat 64 (48 * lenM m)

/-- The store's geometry as numbers. -/
theorem stNums {m : MachineData} {q : BitVec 64} {d : MachineData} (hS : St0 m q d) :
    capAt d.dmem (vOf m) ≠ 0 ∧ (ptrAt d.dmem (vOf m)).toNat + capAt d.dmem (vOf m) * 48 ≤ 2 ^ 64 ∧
      48 * lenM m + 48 ≤ capAt d.dmem (vOf m) * 48 ∧
      (sl d.dmem m).toNat = (ptrAt d.dmem (vOf m)).toNat + 48 * lenM m ∧
      ((ptrAt d.dmem (vOf m)).toNat + capAt d.dmem (vOf m) * 48 ≤ (W m).toNat ∨
        (W m).toNat + (stack + 288) ≤ (ptrAt d.dmem (vOf m)).toNat) ∧
      ((ptrAt d.dmem (vOf m)).toNat + capAt d.dmem (vOf m) * 48 ≤ (vOf m).toNat ∨
        (vOf m).toNat + 24 ≤ (ptrAt d.dmem (vOf m)).toNat) := by
  have hlt := hS.lt
  have hc : capAt d.dmem (vOf m) ≠ 0 := by omega
  obtain ⟨-, -, -, o4, -, o6⟩ := hS.vec.own hc
  have bW := hS.bW
  unfold NoWrap at o4
  unfold Apart at bW o6
  have hc48 : 48 * lenM m + 48 ≤ capAt d.dmem (vOf m) * 48 := by omega
  refine ⟨hc, o4, hc48, ?_, bW, o6⟩
  unfold sl
  rw [toNat_add_ofNat _ _ (by omega)]

/-- The store's environment: the frame, the header, the slot. -/
abbrev Es (d m : MachineData) : Env :=
  Env.ofMachine d [(B m, 72), (vOf m, 24), (sl d.dmem m, 48)] (fun _ => 0) 0

variable [XHostV]

/-- **The return after the store**: the postcondition. -/
theorem storeRet {m : MachineData} (hpre : Pre m) {q : BitVec 64} {d : MachineData} (hS : St m q d)
    (hwf : (Es d m).WF) {st' : MachineState} (hm' : Match (Es d m) wS.S1 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval (Es d m))) : Ret m st' := by
  obtain ⟨hB, hW, h0, w0, wGa, b0, vN, vW, vG⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5⟩ := stNums hS.toSt0
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hS.vec.own hc
  have hBm : Mapped d.dmem (B m) 72 := frame_m hpre hS.toSt0
  have hlt := hS.lt
  have vs : (vOf m).toNat + 24 ≤ (sl d.dmem m).toNat ∨ (sl d.dmem m).toNat + 48 ≤ (vOf m).toNat := by
    omega_only [n3, n5, n2]
  ok_split wS_ok with spop ssp sax sl16 s0 s8 s16 s24 s32 s40 sww srg
  have hk' : Kept d.dmem st'.data.dmem := hm'.kept hwf
  have hf : SameOutside d.dmem st'.data.dmem (fun a =>
      ((vOf m).toNat + 16 ≤ a.toNat ∧ a.toNat < (vOf m).toNat + 24) ∨
        ((sl d.dmem m).toNat ≤ a.toNat ∧ a.toNat < (sl d.dmem m).toNat + 48)) := by
    refine (hm'.sameOutside_within hwf sww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [Es, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨h1, h2⟩
    · simp only [Es, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr ⟨by omega_only [h1], by omega_only [h2]⟩
  have hww : ∀ o, o + 8 ≤ 16 → word st'.data.dmem (vOf m + BitVec.ofNat 64 o) =
      word d.dmem (vOf m + BitVec.ofNat 64 o) := fun o ho => hf.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [vN, ho, hi])]
    omega_only [vs, ho, hi]
  have hcap' : capAt st'.data.dmem (vOf m) = capAt d.dmem (vOf m) := by
    unfold capAt
    have := hww 0 (by decide)
    simp only [BitVec.add_zero] at this
    rw [this]
  have hptr' : ptrAt st'.data.dmem (vOf m) = ptrAt d.dmem (vOf m) := hww 8 (by decide)
  have hl64 : lenM m + 1 < 2 ^ 64 := by have := hS.vec.capOk; omega
  have hlen' : lenAt st'.data.dmem (vOf m) = lenM m + 1 := by
    unfold lenAt
    rw [hm'.word hwf (r := 1) (sz := 24) (by rw [srg]; rfl) rfl (by decide), sl16]
    show (BinOp.apply .add .W64 (reg d .rbp) (BitVec.ofNat 64 1)).toNat = _
    rw [hS.rbp, addN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
  have hb0 : ∀ i < size, ¬(((vOf m).toNat + 16 ≤ (base + BitVec.ofNat 64 i).toNat ∧
      (base + BitVec.ofNat 64 i).toNat < (vOf m).toNat + 24) ∨ ((sl d.dmem m).toNat ≤
      (base + BitVec.ofNat 64 i).toNat ∧ (base + BitVec.ofNat 64 i).toNat < (sl d.dmem m).toNat + 48)) :=
    fun i hi => by
      have oG := o5
      unfold Apart at oG
      rw [toNat_add_ofNat _ _ (by omega_only [b0, hi])]
      omega_only [vG, oG, n3, n2, hi]
  have hl' : ∀ a, live st'.data.dmem a = live d.dmem a := MallocKit.live_eq hf hb0
  have hsw : ∀ o, o + 8 ≤ 48 → word st'.data.dmem (sl d.dmem m + BitVec.ofNat 64 o) =
      (loadSym wS.S1.mem 2 o 8).eval (Es d m) := fun o ho =>
    hm'.word hwf (r := 2) (sz := 48) (by rw [srg]; rfl) rfl ho
  refine ⟨exit_ret (r := 0) rfl hBm (o := 64) (by decide)
    (hS.words (64, word m.dmem (rspOf m)) (by simp [ws])) hpc',
    exit_rsp hm' rfl ssp (k := 72) (B_ret8 m), ?_⟩
  unfold Post
  refine ⟨⟨exit_saved hm' (r := 0) rfl hBm spop (fun p hp => ?_) fun r hr hn => ?_,
    fun a ha hd => hk' a (hS.ko a ha hd), hm'.df.trans hS.df⟩, ?_⟩
  · have hm6 : p ∈ pushes := hp
    simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hm6
    rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, hS.words (16, reg m .rbx) (by simp [ws])⟩
    · exact ⟨by decide, hS.words (24, reg m .r12) (by simp [ws])⟩
    · exact ⟨by decide, hS.words (32, reg m .r13) (by simp [ws])⟩
    · exact ⟨by decide, hS.words (40, reg m .r14) (by simp [ws])⟩
    · exact ⟨by decide, hS.words (48, reg m .r15) (by simp [ws])⟩
    · exact ⟨by decide, hS.words (56, reg m .rbp) (by simp [ws])⟩
  · have hm6 := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm6
    exact absurd (by rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushes]) hn
  rw [hS.none]
  refine ⟨q, hS.qq, fun hn => ?_, ⟨by rw [hlen', hcap']; omega_only [hlt], by rw [hcap']; exact hS.vec.capOk,
    fun _ => ?_⟩, ?_, fun i hi h => ?_, by rw [hptr', hl']; exact hS.ol, fun a h1 h2 h3 => ?_, ?_, ?_⟩
  · obtain ⟨f1, f3, f4⟩ := hS.q1 hn
    have qv := fresh_apart f1 (by omega_only [hn]) hpre.vM (by decide)
    have qb := hS.bq hn
    have qb' := qb
    have qN := f1.1
    unfold Apart at qv qb
    unfold NoWrap at qN
    refine ⟨⟨f1.1, f1.2.1, f1.2.2.1.of_kept hk', f1.2.2.2⟩, by rw [hl']; exact f3, ?_,
      by rw [hcap', hptr']; exact qb', hS.qnz hn⟩
    rw [hf.bytesOf fun i hi => ?_, f4]
    rw [toNat_add_ofNat _ _ (by omega_only [qN, hi])]
    omega_only [qv, qb, n3, n2, hi]
  · rw [hcap', hptr']
    exact ⟨o1, by rw [hl']; exact o2, o3.of_kept hk', o4, o5, o6⟩
  · rw [hptr', hlen', elems_push' hf fun i hi => ?_, hS.xs, elem6]
    · rw [show ptrAt d.dmem (vOf m) + BitVec.ofNat 64 (48 * lenM m) = sl d.dmem m from rfl]
      have w0 := hsw 0 (by decide)
      simp only [BitVec.add_zero] at w0
      rw [w0, hsw 8 (by decide), hsw 16 (by decide), hsw 24 (by decide), hsw 32 (by decide), hsw 40 (by decide), s0,
        s8, s16, s24, s32, s40]
      show xsOf m ++ [[reg d .r15, (Es d m).load 0 8 8, reg d .r14, BitVec.ofNat 64 0, BitVec.ofNat 64 8,
        BitVec.ofNat 64 0]] = _
      rw [hS.r15, hS.r14, load_eq (r := 0) rfl hBm (by decide), hS.slot]
      rfl
    · rw [toNat_add_ofNat _ _ (by omega_only [n1, n2, hi])]
      omega_only [n3, n5, n2, hi]
  · rw [hcap'] at hi
    rw [hptr'] at h ⊢
    exact hS.nb i hi h
  · rw [hl']
    exact hS.lv a h1 (by rw [← hptr']; exact h2) h3
  · have h1 := hS.fr
    unfold Fr at h1 ⊢
    rw [hcap', hptr']
    refine (h1.trans hf).mono fun a h => ?_
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h
    · exact .inl (by rw [inRange_iff vN]; omega_only [h1, h2])
    · exact .inr (.inr (.inl (by rw [inRange_iff n1]; omega_only [h1, h2, n3, n2])))
  · refine (reg_of hm' sax).trans ?_
    have h13 : d.regs.get64 .r13 = ptrAt d.dmem (vOf m) := hS.r13
    have hbp : d.regs.get64 .rbp = BitVec.ofNat 64 (lenM m) := hS.rbp
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BinOp.apply .add .W64 (d.regs.get64 .r13)
      (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (d.regs.get64 .rbp) (BinOp.apply .mul .W64 (d.regs.get64 .rbp)
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4))) = _
    rw [m48_eval, h13, hbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hptr']
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The store and the return**. -/
theorem store {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 70)) (hS : St m q st.data) : Eventually (stepX) (Ret m) st := by
  obtain ⟨hB, hW, h0, w0, wGa, b0, vN, vW, vG⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5⟩ := stNums hS.toSt0
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hS.vec.own hc
  have hBm : Mapped st.data.dmem (B m) 72 := frame_m hpre hS.toSt0
  have hvM : Mapped st.data.dmem (vOf m) 24 := hdr_m hpre hS.toSt0
  have hBn := (frame_ok hpre).2
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hsM : Mapped st.data.dmem (sl st.data.dmem m) 48 := fun i hi => by
    have := o3 (48 * lenM m + i) (by omega_only [n2, hi])
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact this
  have hsN : NoWrap (sl st.data.dmem m) 48 := by unfold NoWrap; omega_only [n3, n1, n2]
  have hsN' := hsN
  unfold NoWrap at hsN'
  have bv : (B m).toNat + 72 ≤ (vOf m).toNat ∨ (vOf m).toNat + 24 ≤ (B m).toNat := by omega_only [vW, hB, hW, h0]
  have bs : (B m).toNat + 72 ≤ (sl st.data.dmem m).toNat ∨ (sl st.data.dmem m).toNat + 48 ≤ (B m).toNat := by
    omega_only [n3, n4, n2, hB, hW, h0]
  have vs : (vOf m).toNat + 24 ≤ (sl st.data.dmem m).toNat ∨ (sl st.data.dmem m).toNat + 48 ≤ (vOf m).toNat := by
    omega_only [n3, n5, n2]
  have hwf : (Es st.data m).WF := by
    env_with [⟨hBm, hBn⟩, ⟨hvM, hpre.vN⟩, ⟨hsM, hsN⟩] [bv, bs, vs, hBn', vN, hsN']
  have hrsp := hS.rsp
  have hbx := hS.rbx
  have h13 : st.data.regs.get64 .r13 = ptrAt st.data.dmem (vOf m) := hS.r13
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 (48 * lenM m) := hS.r12
  have hm : Match (Es st.data m) SS st.data := by
    match_with using [SS, slotS, Es] [hrsp, hbx] []
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .r12) = _
    rw [h13, h12, Env.base_eq (show (Es st.data m).regions[2]? = some (sl st.data.dmem m, 48) from rfl),
      BitVec.ofInt_ofNat, BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hl64 : lenM m + 1 < 2 ^ 64 := by have := hS.vec.capOk; have := hS.lt; omega
  have hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (lenM m) := hS.rbp
  refine walk_then hp wS hwf (by walk_ret) hpc hm
    ⟨fun st' ⟨_, hc', _⟩ => ?_, fun st' ⟨hm', _, hpc'⟩ => .done _ (storeRet hpre hS hwf hm' hpc'), trivial⟩
  exfalso
  have h := hc'.1
  dsimp only at h
  have e : (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .rbp) (.lit 1)) (.lit 0)).eval (Es st.data m) = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = _
    rw [hbp, addN, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]
    simp
  rw [e] at h
  exact absurd h (by decide)

end

end X86.Pilot.STStream
