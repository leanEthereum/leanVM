module

public import X86.Pilot.PushClaimEnd
public meta import X86.Code.F.Cpu_push_claim_48e1f77e
public meta import X86.Sym

/-!
# `cpu::push_claim`: the point's copy apart from the vector's block

`PushClaim.Post` does not say the copy `q` misses the vector's (possibly new) block, which a caller keeping earlier
copies across later pushes needs. The store's point (`PushClaim.St.bq`) has it; `storeRetQ` and `storeQ` are
`PushClaim.storeRet` and `PushClaim.store` with it added (`PostQ`), `specQ` the contract.
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.PushClaimWalks
  X86.Code.F.Cpu_push_claim_48e1f77e X86.Pilot.PushClaim

@[expose] public section

section
variable [AllocModel]

/-- `push_claim`'s postcondition for the point's copy `q`. -/
def PostB (m m' : MachineData) (q : BitVec 64) : Prop :=
    (nOf m = 0 → q = 8) ∧
    (nOf m ≠ 0 → Fresh m.dmem m'.dmem q (16 * nOf m) ∧ q.toNat % 8 = 0 ∧ live m'.dmem q = some (16 * nOf m) ∧
      bytesOf m'.dmem q (16 * nOf m) = bytesOf m.dmem (ptOf m) (16 * nOf m)) ∧
    VecAt m'.dmem (vOf m) 32 ∧
    elems m'.dmem (ptrAt m'.dmem (vOf m)) 4 (lenAt m'.dmem (vOf m)) =
      xsOf m ++ [[capW m, q, reg m .r9, offOf m]] ∧
    (∀ i < capAt m'.dmem (vOf m) * 32, ¬InRange (ptrM m) (blkM m) (ptrAt m'.dmem (vOf m) + BitVec.ofNat 64 i) →
      m.dmem.get? (ptrAt m'.dmem (vOf m) + BitVec.ofNat 64 i) = none) ∧
    (blkM m ≠ 0 → ptrM m ≠ ptrAt m'.dmem (vOf m) → live m'.dmem (ptrM m) = none) ∧
    (∀ a, (blkM m ≠ 0 → a ≠ ptrM m) → a ≠ ptrAt m'.dmem (vOf m) → (nOf m ≠ 0 → a ≠ q) →
      live m'.dmem a = live m.dmem a) ∧
    SameOutside m.dmem m'.dmem (Fr m m'.dmem q) ∧ SavedOut m m' (InRange (ptrM m) (blkM m))

/-- `push_claim`'s postcondition, the point's copy also apart from the vector's block. -/
def PostQ (m m' : MachineData) : Prop :=
  ∃ q : BitVec 64, PostB m m' q ∧
    (nOf m ≠ 0 → Apart (ptrAt m'.dmem (vOf m)) (capAt m'.dmem (vOf m) * 32) q (16 * nOf m))

theorem PostQ.post {m m' : MachineData} (h : PostQ m m') : Post m m' := by
  obtain ⟨q, h, -⟩ := h
  exact ⟨q, h⟩

def RetQ [XHostV] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostQ m st.data

end

variable [AllocModel] [XHostV]

/-- **The return after the store**: `PostQ`. -/
theorem storeRetQ {m : MachineData} (hpre : Pre m) {q : BitVec 64} {d : MachineData} (hS : St m q d)
    (hwf : (Es d m).WF) {st' : MachineState} (hm' : Match (Es d m) wS.S0 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval (Es d m))) : RetQ m st' := by
  obtain ⟨hB, hW, h0, w0, wGa, b0, vN, vW, vG⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5⟩ := stNums hS
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hS.vec.own hc
  have hBm : Mapped d.dmem (B m) 72 := (frame_m hpre hS)
  have hlt := hS.lt
  have vs : (vOf m).toNat + 24 ≤ (sl d.dmem m).toNat ∨ (sl d.dmem m).toNat + 32 ≤ (vOf m).toNat := by
    omega_only [n3, n5, n2]
  ok_split wS_ok with spop ssp sl16 s0 s8 s16 s24 sww srg
  have hk' : Kept d.dmem st'.data.dmem := hm'.kept hwf
  -- the walk's frame, as numbers
  have hf : SameOutside d.dmem st'.data.dmem (fun a =>
      ((vOf m).toNat + 16 ≤ a.toNat ∧ a.toNat < (vOf m).toNat + 24) ∨
        ((sl d.dmem m).toNat ≤ a.toNat ∧ a.toNat < (sl d.dmem m).toNat + 32)) := by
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
  have hlen' : lenAt st'.data.dmem (vOf m) = lenM m + 1 := by
    unfold lenAt
    rw [hm'.word hwf (r := 1) (sz := 24) (by rw [srg]; rfl) rfl (by decide), sl16]
    show (BinOp.apply .add .W64 (reg d .r13) (BitVec.ofNat 64 1)).toNat = _
    rw [hS.r13, addN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hS.vec.capOk; omega)]
  have hb0 : ∀ i < size, ¬(((vOf m).toNat + 16 ≤ (base + BitVec.ofNat 64 i).toNat ∧
      (base + BitVec.ofNat 64 i).toNat < (vOf m).toNat + 24) ∨ ((sl d.dmem m).toNat ≤
      (base + BitVec.ofNat 64 i).toNat ∧ (base + BitVec.ofNat 64 i).toNat < (sl d.dmem m).toNat + 32)) :=
    fun i hi => by
      have oG := o5
      unfold Apart at oG
      rw [toNat_add_ofNat _ _ (by omega_only [b0, hi])]
      omega_only [vG, oG, n3, n2, hi]
  have hl' : ∀ a, live st'.data.dmem a = live d.dmem a := MallocKit.live_eq hf hb0
  have hsw : ∀ o, o + 8 ≤ 32 → word st'.data.dmem (sl d.dmem m + BitVec.ofNat 64 o) =
      (loadSym wS.S0.mem 2 o 8).eval (Es d m) := fun o ho =>
    hm'.word hwf (r := 2) (sz := 32) (by rw [srg]; rfl) rfl ho
  refine ⟨exit_ret (r := 0) rfl hBm (o := 64) (by decide)
    (hS.words (64, word m.dmem (rspOf m)) (by simp [ws])) hpc',
    exit_rsp hm' rfl ssp (k := 72) (B_ret8 m), ?_⟩
  refine ⟨q, ⟨hS.qq, fun hn => ?_, ⟨by rw [hlen', hcap']; omega_only [hlt], by rw [hcap']; exact hS.vec.capOk,
    fun _ => ?_⟩, ?_, fun i hi h => ?_, by rw [hptr', hl']; exact hS.ol, fun a h1 h2 h3 => ?_, ?_,
    ⟨exit_saved hm' (r := 0) rfl hBm spop (fun p hp => ?_) fun r hr hn => ?_,
      fun a ha hd => hk' a (hS.ko a ha hd), hm'.df.trans hS.df⟩⟩, fun hn => ?_⟩
  · obtain ⟨f1, f2, f3, f4⟩ := hS.q1 hn
    have qv := fresh_apart f1 (by omega_only [hn]) hpre.vM (by decide)
    have qb := hS.bq hn
    have qN := f1.1
    unfold Apart at qv qb
    unfold NoWrap at qN
    refine ⟨⟨f1.1, f1.2.1, f1.2.2.1.of_kept hk', f1.2.2.2⟩, f2, by rw [hl']; exact f3, ?_⟩
    rw [hf.bytesOf fun i hi => ?_, f4]
    rw [toNat_add_ofNat _ _ (by omega_only [qN, hi])]
    omega_only [qv, qb, n3, n2, hi]
  · rw [hcap', hptr']
    exact ⟨o1, by rw [hl']; exact o2, o3.of_kept hk', o4, o5, o6⟩
  · rw [hptr', hlen', elems_push' hf fun i hi => ?_, hS.xs, elem4]
    · rw [show ptrAt d.dmem (vOf m) + BitVec.ofNat 64 (32 * lenM m) = sl d.dmem m from rfl]
      have w0 := hsw 0 (by decide)
      simp only [BitVec.add_zero] at w0
      rw [w0, hsw 8 (by decide), hsw 16 (by decide), hsw 24 (by decide), s0, s8, s16, s24]
      show xsOf m ++ [[reg d .r15, reg d .r12, reg d .rbx, reg d .rbp]] = _
      rw [hS.r15, hS.r12, hS.rbx, hS.rbp]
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
  · rw [hcap', hptr']
    exact hS.bq hn

/-- **The store and the return**. -/
theorem storeQ {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {q : BitVec 64} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 60)) (hS : St m q st.data) : Eventually (stepX) (RetQ m) st := by
  obtain ⟨hB, hW, h0, w0, wGa, b0, vN, vW, vG⟩ := geo hpre
  obtain ⟨hc, n1, n2, n3, n4, n5⟩ := stNums hS
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hS.vec.own hc
  have hBm : Mapped st.data.dmem (B m) 72 := frame_m hpre hS
  have hvM : Mapped st.data.dmem (vOf m) 24 := fun i hi => hS.ko _ (oldOut hpre hpre.vN (fun hc' =>
    (hpre.vec.own hc').2.2.2.2.2) i hi) (hpre.vM i hi)
  have hBn := (frame_ok hpre).2
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hsM : Mapped st.data.dmem (sl st.data.dmem m) 32 := fun i hi => by
    have := o3 (32 * lenM m + i) (by omega_only [n2, hi])
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
    exact this
  have hsN : NoWrap (sl st.data.dmem m) 32 := by unfold NoWrap; omega_only [n3, n1, n2]
  have hsN' := hsN
  unfold NoWrap at hsN'
  have bv : (B m).toNat + 72 ≤ (vOf m).toNat ∨ (vOf m).toNat + 24 ≤ (B m).toNat := by omega_only [vW, hB, hW, h0]
  have bs : (B m).toNat + 72 ≤ (sl st.data.dmem m).toNat ∨ (sl st.data.dmem m).toNat + 32 ≤ (B m).toNat := by
    omega_only [n3, n4, n2, hB, hW, h0]
  have vs : (vOf m).toNat + 24 ≤ (sl st.data.dmem m).toNat ∨ (sl st.data.dmem m).toNat + 32 ≤ (vOf m).toNat := by
    omega_only [n3, n5, n2]
  have hwf : (Es st.data m).WF := by
    env_with [⟨hBm, hBn⟩, ⟨hvM, hpre.vN⟩, ⟨hsM, hsN⟩] [bv, bs, vs, hBn', vN, hsN']
  have hrsp := hS.rsp
  have hr14 := hS.r14
  have hlen8 : (Es st.data m).load 1 8 8 = ptrAt st.data.dmem (vOf m) := load_eq (r := 1) rfl hvM (by decide)
  have hlt := hS.lt
  have hl64 : lenM m < 2 ^ 64 := by have := hS.vec.capOk; omega
  have hm : Match (Es st.data m) SS st.data := by
    match_with using [SS, slotS, Es] [hrsp, hr14] []
    show BinOp.apply .add .W64 ((Es st.data m).load 1 8 8) (BinOp.apply .shl .W64 (reg st.data .r13)
      (BitVec.ofNat 64 5)) = _
    rw [hlen8, hS.r13, shl5 hl64,
      Env.base_eq (show (Es st.data m).regions[2]? = some (sl st.data.dmem m, 32) from rfl), BitVec.ofInt_ofNat,
      BitVec.add_zero]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  exact walk_then hp wS hwf (by walk_ret) hpc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (storeRetQ hpre hS hwf hm' hpc'), trivial⟩

/-- **`push_claim`'s contract with `PostQ`**: as `PushClaim.spec`, the copy also apart from the vector's block. -/
theorem specQ {k : Nat} (hp : Placed code k) (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    (hg : Spec (Labels.label growL) (GrowOne.PreNN 8 32) (GrowOne.Post 8 32)) : Spec (Host.addrOf k) Pre PostQ := by
  intro m hpre
  exact Eventually.bind (head hp hra hmc hpre) fun _ ⟨hpc, _, hZ⟩ =>
    Eventually.bind (from54 hp hg hpre hpc hZ) fun _ ⟨hpc2, hS⟩ => storeQ hp hpre hpc2 hS

end

end X86.Pilot.SweepFC
