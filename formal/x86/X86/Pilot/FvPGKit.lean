module

public import X86.Pilot.FvPG0Kit

/-!
# `leanvm_fv_prove`'s guest: the loops' kit

`frStep`: `Body` and the pending drops (none owning frame bytes) through writes of the frame. `within2`: a walk's
writes in two frame ranges. `OpsAt.keep`: the instructions' vector through writes off its header and block;
`ops_fresh`: its block, pending `free`, is not data memory at the entry. `d4_empty`: `Drop4` of no element at the
dangling 8, pending.
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropKit X86.Pilot.DropCall X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.DropCoord (szOf)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- **`Body` and the pending drops through writes of the frame** `[0, 19608)`. -/
theorem frStep (hpre : Pre K Kn M m) {st : MachineState} (hB : Body K m st) {ps : List Pd}
    (hO : Own K m st.data ps) (hps : ∀ p ∈ ps, p.n = 0) {d' : MachineData} (pc : Int64)
    (hsp : rspOf d' = G m) (hdf : d'.df = st.data.df) (hk : Kept st.data.dmem d'.dmem)
    (hs : SameOutside st.data.dmem d'.dmem (InRange (fa m 0) 19608)) :
    Body K m ⟨d', pc⟩ ∧ Own K m d' ps := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hfo := FvPNode.fa_nat hpre (o := 0) (by omega)
  have hin : ∀ q, InRange (fa m 0) 19608 q → (rspOf m).toNat - 19656 ≤ q.toNat ∧
      q.toNat < (rspOf m).toNat - 48 := fun q hq => by
    rw [inRange_iff (by omega), hfo] at hq; omega
  have hk1 : Kept m.dmem d'.dmem := hB.kept.trans hk
  refine ⟨⟨hsp, hB.saves.keep hs fun x hx i hi hq => ?_, hdf.trans hB.df,
    fun q hq => (hs q fun h => hq (.inl ⟨(W K m, stack + K), by simp [wrL], ?_⟩)).trans (hB.fr q hq), hk1⟩, ?_⟩
  · have hx' : x.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    have hq' := hin _ hq
    have hsa : (SA m).toNat = (rspOf m).toNat - 48 := toNat_below (c := 48) (by omega)
    have h1 : (SA m + BitVec.ofNat 64 x.1).toNat = (rspOf m).toNat - 48 + x.1 :=
      (toNat_add_ofNat _ _ (by rw [hsa]; omega)).trans (by rw [hsa])
    have e : (SA m + BitVec.ofNat 64 x.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 48 + x.1 + i :=
      (toNat_add_ofNat _ _ (by rw [h1]; omega)).trans (by rw [h1])
    rw [e] at hq'
    omega
  · have hq' := hin _ h
    rw [inRange_iff (by rw [n4]; omega), n4]
    omega
  · refine hO.stable hpre (fun p hp x hx i hi => hs _ fun hq => ?_)
      (fun p _ b _ => congrFun (live_congr fun i hi => hs _ fun hq => ?_) b.1) hk1 hdf
    · have hsf := (hO.ok p hp).foot x hx i hi
      have hq' := hin _ hq
      have hdat : (m.dmem.get? (x.1 + BitVec.ofNat 64 i)).isSome := win_data hpre (by rw [n4]; omega)
      rcases hsf.1 with h | h | ⟨h, -⟩
      · rw [hps p hp] at h; exact absurd h (by simp [InRange])
      · rw [h] at hdat; cases hdat
      · exact h (by rw [inRange_iff (by rw [n4]; omega), n4]; omega)
    · have hq' := hin _ hq
      have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
      rw [e] at hq'
      omega

/-- **A walk's writes in two frame ranges** `[o1, o1 + w1)` and `[o2, o2 + w2)`. -/
theorem within2 (hpre : Pre K Kn M m) {d d' : MachineData} (hk : Kept m.dmem d.dmem) {ret : BitVec 64}
    {S : SState} (hm : Match (E m d ret) S d') {o1 w1 o2 w2 : Nat}
    (hww : writesWithin S [(0, o1 + 16, o1 + 16 + w1), (0, o2 + 16, o2 + 16 + w2)] = true)
    (h1 : o1 + w1 ≤ 19608) (h2 : o2 + w2 ≤ 19608) :
    SameOutside d.dmem d'.dmem (fun q => InRange (fa m o1) w1 q ∨ InRange (fa m o2) w2 q) := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hwf := E_wf hpre hk ret
  have hg : (G m - 16#64).toNat = (rspOf m).toNat - 19672 := by
    rw [toNat_below (by rw [n5]; omega), n5]; omega
  refine (hm.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hb, hlo, hhi⟩ => ?_
  have f1 := FvPNode.fa_nat hpre (o := o1) (by omega)
  have f2 := FvPNode.fa_nat hpre (o := o2) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · have e : (E m d ret).regions[0]? = some (G m - 16#64, 19680) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    dsimp only at hlo hhi
    exact .inl (by rw [inRange_iff (by rw [f1]; omega), f1]; omega)
  · have e : (E m d ret).regions[0]? = some (G m - 16#64, 19680) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    dsimp only at hlo hhi
    exact .inr (by rw [inRange_iff (by rw [f2]; omega), f2]; omega)

omit [XHostV] in
/-- **The instructions' vector through writes** off its header and its block. -/
theorem OpsAt.keep {d d' : DataMem} {v : BitVec 64} {ops : List (List Nat)} (h : OpsAt d v ops)
    {X : BitVec 64 → Prop} (hs : SameOutside d d' X) (hv : ∀ i < 24, ¬X (v + BitVec.ofNat 64 i))
    (hb : capAt d v ≠ 0 → ∀ i < capAt d v * 40, ¬X (ptrAt d v + BitVec.ofNat 64 i))
    (hl : ∀ q, live d' q = live d q) (hk : Kept d d') : OpsAt d' v ops := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) := fun o ho =>
    hs.word fun j hj => by rw [← add_ofNat_add]; exact hv _ (by omega)
  have hc : word d' v = word d v := by simpa using hw 0 (by omega)
  have hp : ptrAt d' v = ptrAt d v := hw 8 (by omega)
  have hlen : lenAt d' v = lenAt d v := by unfold lenAt; rw [hw 16 (by omega)]
  have hcap : capAt d' v = capAt d v := by unfold capAt; rw [hc]
  refine ⟨h.vec.keep hc hp hlen hl hk, by rw [hlen]; exact h.len, fun j hj => ?_, by rw [hcap, hp]; exact h.al⟩
  obtain ⟨o1, o2, o3⟩ := h.op j hj
  have hle := h.vec.le
  have hl' := h.len
  have hc0 : capAt d v ≠ 0 := by omega
  have hs40 : ∀ i < 40, d'.get? (ptrAt d v + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 i) =
      d.get? (ptrAt d v + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 i) := fun i hi =>
    hs _ (by rw [← add_ofNat_add]; exact hb hc0 _ (by omega))
  rw [hp]
  exact ⟨(FvPHd.opAt_keep hs40).trans o1, FvPHd.opOk_keep o2 fun i hi => hs40 i (by omega), o3⟩

omit [XHostV] in
/-- **The instructions' block**, its `free` pending, is not data memory at the entry. -/
theorem ops_fresh {d : MachineData} {ops : List (List Nat)} (h : OpsAt d.dmem (fa m 480) ops)
    (hO : ∀ p ∈ opsDrop m d.dmem, PdOk K m d p) :
    capAt d.dmem (fa m 480) ≠ 0 → ∀ i < capAt d.dmem (fa m 480) * 40,
      m.dmem.get? (ptrAt d.dmem (fa m 480) + BitVec.ofNat 64 i) = none := by
  intro hc i hi
  have hw : word d.dmem (fa m 480) ≠ 0 := fun e => hc (by unfold capAt; rw [e]; rfl)
  have hmem := FvPNode.optF_mem (a := word d.dmem (fa m 488)) hw
  have ho := hO _ hmem
  have hsz : szOf d.dmem (ptrAt d.dmem (fa m 480)) = capAt d.dmem (fa m 480) * 40 := by
    unfold szOf; rw [(h.vec.own hc).2.1]; rfl
  have hp : ptrAt d.dmem (fa m 480) = word d.dmem (fa m 488) := by
    unfold ptrAt; rw [FvPNode.fa_add]
  rw [hp] at hsz ⊢
  have hb := ho.blk (word d.dmem (fa m 488), szOf d.dmem (word d.dmem (fa m 488)))
    (by rw [FvPNode.free_blk]; exact List.mem_singleton_self _)
  exact hb i (by show i < szOf d.dmem (word d.dmem (fa m 488)); rw [hsz]; exact hi)

/-! ## The frame's ranges -/

/-- A frame byte off a range of the frame. -/
theorem fr_off (hpre : Pre K Kn M m) {o1 w1 o i : Nat} (hb : o + i < 19664) (ho : o1 < 19664)
    (hw : o1 + w1 ≤ 19664) (h : o + i < o1 ∨ o1 + w1 ≤ o + i) :
    ¬InRange (fa m o1) w1 (fa m o + BitVec.ofNat 64 i) := by
  obtain ⟨n1, n2, n3, -⟩ := nums hpre
  have f1 := FvPNode.fa_nat hpre ho
  have f2 := FvPNode.fa_nat hpre hb
  rw [FvPNode.fa_add, inRange_iff (by rw [f1]; omega), f1, f2]
  omega

/-- A byte of a frame range: in the frame. -/
theorem fr_in (hpre : Pre K Kn M m) {o w : Nat} (h : o + w ≤ 19608) {q : BitVec 64} (hq : InRange (fa m o) w q) :
    InRange (fa m 0) 19608 q := by
  obtain ⟨n1, n2, n3, -⟩ := nums hpre
  have f0 := FvPNode.fa_nat hpre (o := 0) (by omega)
  have f1 := FvPNode.fa_nat hpre (o := o) (by omega)
  rw [inRange_iff (by rw [f1]; omega), f1] at hq
  rw [inRange_iff (by rw [f0]; omega), f0]
  omega

/-- A frame byte: data memory at the entry, off the registry. -/
theorem fr_data (hpre : Pre K Kn M m) {q : BitVec 64} (hq : InRange (fa m 0) 19608 q) :
    (m.dmem.get? q).isSome ∧ ∀ i < size, q ≠ base + BitVec.ofNat 64 i := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have f0 := FvPNode.fa_nat hpre (o := 0) (by omega)
  rw [inRange_iff (by rw [f0]; omega), f0] at hq
  refine ⟨win_data hpre (by rw [n4]; omega), fun i hi e => ?_⟩
  have e' : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
  rw [e, e'] at hq
  omega

/-- The registry through writes of the frame. -/
theorem live_fr (hpre : Pre K Kn M m) {d d' : DataMem} {X : BitVec 64 → Prop} (hs : SameOutside d d' X)
    (hX : ∀ q, X q → InRange (fa m 0) 19608 q) : ∀ q, live d' q = live d q :=
  congrFun (live_congr fun i hi => hs _ fun h => (fr_data hpre (hX _ h)).2 i hi rfl)

/-! ## The model -/

omit [XHostV] [AllocModel] in
theorem h0_run {g : List UInt8} {r : List Nat × List (List Nat)} {rest : List UInt8}
    (h : opsAll.run g = some (r, rest)) : (hintsPre 0).run g = some ((r.1, r.2, 0, []), rest) := by
  unfold opsAll at h
  obtain ⟨hd, g1, h1, h2⟩ := FvPHd.run_bind.mp h
  obtain ⟨ops, g2, h3, h4⟩ := FvPHd.run_bind.mp h2
  obtain ⟨e, he⟩ := FvPHd.run_pure.mp h4
  subst e
  subst he
  unfold hintsPre
  refine FvPHd.run_bind.mpr ⟨hd, g1, h1, FvPHd.run_bind.mpr ⟨ops, g2, h3, FvPHd.run_bind.mpr ⟨(0, []), g2, ?_,
    FvPHd.run_pure.mpr ⟨rfl, rfl⟩⟩⟩⟩
  show (pure ((0 : Nat), ([] : List (Nat × List HintV))) : Rd _).run g2 = _
  exact FvPHd.run_pure.mpr ⟨rfl, rfl⟩

omit [XHostV] [AllocModel] in
theorem nH_of {r : List Nat × List (List Nat)} {rest : List UInt8} (h : opsAll.run (guestOf m) = some (r, rest)) :
    nH m = r.1.getD 2 0 := by
  unfold opsAll at h
  obtain ⟨hd, g1, h1, h2⟩ := FvPHd.run_bind.mp h
  obtain ⟨ops, g2, h3, h4⟩ := FvPHd.run_bind.mp h2
  obtain ⟨e, he⟩ := FvPHd.run_pure.mp h4
  subst e
  unfold nH
  rw [h1]

omit [XHostV] [AllocModel] in
theorem hd_lt3 {r : List Nat × List (List Nat)} {rest : List UInt8} (h : opsAll.run (guestOf m) = some (r, rest))
    (j : Nat) : r.1.getD j 0 < 2 ^ 32 := by
  unfold opsAll at h
  obtain ⟨hd, g1, h1, h2⟩ := FvPHd.run_bind.mp h
  obtain ⟨ops, g2, h3, h4⟩ := FvPHd.run_bind.mp h2
  obtain ⟨e, he⟩ := FvPHd.run_pure.mp h4
  subst e
  exact FvPHd.getD_lt (FvPHd.wordsR_lt h1) j

/-! ## `Drop4` of no element -/

omit [AllocModel] in
theorem jt4_words {d : MachineData} (h : ImageLoaded d) :
    ∀ t < 16, word d.dmem (Drop4.jtT + BitVec.ofNat 64 (8 * t)) = (Labels.label (Drop4.jtLab t)).toBitVec := by
  intro t ht
  have hd := Loaded.dirsAt h (l := Drop4.jtL)
    (ds := .label Drop4.jtL :: (List.range 16).map fun t => .word 8 (.label (Drop4.jtLab t))) (by decide +kernel)
  have := ImageFacts.DirsAt.words (ls := (List.range 16).map Drop4.jtLab) (by rw [List.map_map]; exact hd) t
    (by simpa using ht)
  simpa [Drop4.jtT] using this

omit [XHostV] [AllocModel] in
theorem jt4_item : FvPHd.itemLe Drop4.jtL 128 = true := by decide +kernel

/-- `Drop4`'s precondition with no element at the dangling 8, RSP 8 below the frame. -/
theorem d4_pre (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hdf : d.df = false)
    (himg : ImageLoaded d) {v : MachineData} (vr : rspOf v = G m - 8#64) (vdi : reg v .rdi = 8#64)
    (vsi : reg v .rsi = 0#64) (vd : v.dmem = d.dmem) (vdf : v.df = d.df) :
    Drop4.Pre v ∧ Drop4.blkM v = [] ∧ Drop4.foot v = [(8#64, 0), (Drop4.jtT, 128)] := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  have hwl := hpre.wLo
  unfold frame at hkl
  have g8 := FvPNode.g8_nat hpre
  obtain ⟨ds, a, hf, hlt, hle⟩ := FvPHd.item_le jt4_item
  have hlab := FvPHd.lab_nat hpre.atBinary hf (by omega)
  have hjt : Drop4.jtT.toNat = a := hlab
  have iw := hpre.imgW.find hf
  have ir := hpre.imgR.find hf
  have io := hpre.imgO.find hf
  rw [Apart, hlab] at iw ir io
  have hb := base_nw
  rw [NoWrap] at hb
  have hN : Drop4.N v = 0 := by unfold Drop4.N DropSeq.nM; rw [vsi]; rfl
  have hP : DropSeq.pM v = 8#64 := vdi
  have hn0 : DropSeq.nM v = 0 := by unfold DropSeq.nM; rw [vsi]; rfl
  have hB : Drop4.blkM v = [] := by unfold Drop4.blkM; rw [hn0]; rfl
  have hK : DropSeq.K = stack + 64 := rfl
  have hW : (DropSeq.W v).toNat = (rspOf m).toNat - 19664 - (stack + 64) := by
    unfold DropSeq.W; rw [vr, hK, toNat_below (by rw [g8]; omega), g8]
  have s := FvPPg.sub_win hpre hk (w := DropSeq.W v) (k := DropSeq.K + 8) (by rw [hW, n4]; omega)
    (by rw [hW, hK]; omega)
  have hq : Drop4.Pre v := by
    refine ⟨⟨?_, ?_, s.2.1, s.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [vr, g8, hK]; omega
    · rw [vd]; exact s.1
    · intro i hi; rw [hN] at hi; exact absurd hi (Nat.not_lt_zero _)
    · rw [hP, hN]; unfold NoWrap; decide
    · rw [hP, hN]; unfold Apart; rw [hW, hK]; simp only [BitVec.toNat_ofNat]; omega
    · rw [hP, hN]; exact hpre.e8
    · rw [vdf]; exact hdf
    · intro b hb; rw [hB] at hb; cases hb
    · rw [hB]; exact List.Pairwise.nil
    · intro i hi; rw [hn0] at hi; exact absurd hi (Nat.not_lt_zero _)
    · rw [vd]; exact FvPHd.jt4_data himg
    · unfold NoWrap; omega
    · intro t ht; rw [vd]; exact jt4_words himg t ht
    · unfold Apart; rw [hW, hjt, hK]; omega
    · unfold Apart; rw [hjt]; omega
    · intro b hb; rw [hB] at hb; cases hb
  refine ⟨hq, hB, ?_⟩
  unfold Drop4.foot
  rw [hP, hN, hB]

/-- **`Drop4` of no element at the dangling 8**, pending at a cut's memory. -/
theorem d4_empty (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hdf : d.df = false)
    (himg : ImageLoaded d) : PdOk K m d (d4P 8#64 0#64) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  unfold frame at hkl
  obtain ⟨ds, a, hf, hlt, hle⟩ := FvPHd.item_le jt4_item
  have hlab := FvPHd.lab_nat hpre.atBinary hf (by omega)
  have hjt : Drop4.jtT.toNat = a := hlab
  have iw := hpre.imgW.find hf
  have ir := hpre.imgR.find hf
  have io := hpre.imgO.find hf
  rw [Apart, hlab] at iw ir io
  have hb := base_nw
  rw [NoWrap] at hb
  obtain ⟨hq, hB, hF⟩ := d4_pre hpre hk hdf himg (v := vm m d (d4P 8#64 0#64)) (vm_rsp _ _ _) (vm_rdi _ _ _)
    (vm_rsi _ _ _) (vm_dmem _ _ _) (vm_df _ _ _)
  refine ⟨hq, fun r hr => ?_, ?_, .inl rfl, Nat.zero_le _, fun x hx i hi => ?_, fun b hb => ?_⟩
  · have : r ∈ [Reg64.rdi, .rsi] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    exact this
  · show DropSeq.K + 19656 + 16 ≤ stack + K
    unfold DropSeq.K; omega
  · have hx' : x ∈ Drop4.foot (vm m d (d4P 8#64 0#64)) := hx
    rw [hF] at hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl
    · exact absurd hi (Nat.not_lt_zero _)
    · dsimp only at hi
      have e : (Drop4.jtT + BitVec.ofNat 64 i).toNat = a + i := by
        rw [toNat_add_ofNat _ _ (by omega), hjt]
      refine ⟨.inr (.inr ⟨fun h => ?_, fun h => ?_⟩), fun h => ?_⟩
      · rw [inRange_iff (by rw [n4]; omega), e, n4] at h; omega
      · rw [inRange_iff n7, e] at h; omega
      · rw [inRange_iff hb, e] at h; omega
  · have hb' : b ∈ Drop4.blkM (vm m d (d4P 8#64 0#64)) := hb
    rw [hB] at hb'
    cases hb'

end

end

end X86.Pilot.FvPG
