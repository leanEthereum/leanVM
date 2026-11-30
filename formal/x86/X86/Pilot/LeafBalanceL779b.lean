module

public import X86.Pilot.LeafBalanceL779Kit

/-!
# `prove_balance`: the tops popped, after `memcpy` (`popped`)

From what the walk and `memcpy` leave (the point's pointer and capacity at 88 and 128, the step at 136, each level's
length less one, each top's six words at `400 + 48 t`), writes to the stack only: `A835`. Each top moves from its
levels' block to the frame (`LvAt.move`), each levels' vector is cut to its first `n` (`LevelsAt.take`), and the owned
blocks are those of the entry rearranged (`levBlks_pop`).
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

theorem flat3 {β : Type} (f : Nat → List β) : (List.range 3).flatMap f = f 0 ++ (f 1 ++ f 2) := by
  simp [List.range_succ]

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat}

/-- Tree `t`'s top. -/
def topA (d : DataMem) (m : MachineData) (t : Nat) : BitVec 64 :=
  at' (ptrAt d (fa m (1728 + 24 * t))) (48 * (lenAt d (fa m (1728 + 24 * t)) - 1))

/-- The blocks a layer's cut owns. -/
def cgBlks (d : DataMem) (m : MachineData) (c : BitVec 64) : List (BitVec 64 × Nat) :=
  treeBlks d (fa m 2080) ++ (word d (fa m 16), 16 * c.toNat) ::
    (List.range 3).flatMap fun t => levBlks d (fa m (1728 + 24 * t))

omit [XHost] [AllocModel] in
theorem mem_cg_lev {d : DataMem} {m : MachineData} {c : BitVec 64} {t : Nat} (ht : t < 3) {r : BitVec 64 × Nat}
    (h : r ∈ levBlks d (fa m (1728 + 24 * t))) : r ∈ cgBlks d m c :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, h⟩))

/-- **A tree's top popped**: moved to `400 + 48 t`, its levels cut, the levels' blocks rearranged. -/
theorem popTree {m : MachineData} (hpre : Pre C I K m) {ls : List (List (List V × Ones))} {d d' : DataMem}
    {t : Nat} (ht : t < 3) {n : Nat} (hn : (ls.getD t []).length = n + 1)
    (hL : LevelsAt d (fa m (1728 + 24 * t)) (ls.getD t [])) {c : BitVec 64}
    (hown : Own K m d (cgBlks d m c)) (hag : ∀ r ∈ cgBlks d m c, Ag d d' r.1 r.2) (hlk : LiveK d d')
    (aH : Ag d d' (fa m (1728 + 24 * t)) 16)
    (wlen : word d' (fa m (1744 + 24 * t)) = word d (fa m (1744 + 24 * t)) - 1#64)
    (wrow : ∀ o < 6, word d' (fa m (400 + 48 * t + 8 * o)) = word d (at' (topA d m t) (8 * o))) :
    LvAt d' (fa m (400 + 48 * t)) ((popL ls).rows.getD t [], (popL ls).ones.getD t []) ∧
      lvBlks d' (fa m (400 + 48 * t)) = lvBlks d (topA d m t) ∧
      LevelsAt d' (fa m (1728 + 24 * t)) ((ls.getD t []).dropLast) ∧
      levBlks d (fa m (1728 + 24 * t)) = levBlks d' (fa m (1728 + 24 * t)) ++ lvBlks d (topA d m t) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hln : lenAt d (fa m (1728 + 24 * t)) = n + 1 := hL.2.1.trans hn
  have hv := hL.1
  have hcap : n + 1 ≤ capAt d (fa m (1728 + 24 * t)) := hln ▸ hv.le
  have htop : topA d m t = at' (ptrAt d (fa m (1728 + 24 * t))) (48 * n) := by
    unfold topA; rw [hln, Nat.add_sub_cancel]
  have hel := hL.2.2 n (by omega)
  rw [← htop] at hel
  have h0 : word d' (fa m (1728 + 24 * t)) = word d (fa m (1728 + 24 * t)) := by
    have := aH.word (o := 0) (by decide); rwa [at_zero] at this
  have h8 : ptrAt d' (fa m (1728 + 24 * t)) = ptrAt d (fa m (1728 + 24 * t)) := aH.word (o := 8) (by decide)
  have h16 : lenAt d' (fa m (1728 + 24 * t)) = n := by
    have e : fa m (1728 + 24 * t) + BitVec.ofNat 64 16 = fa m (1744 + 24 * t) := by
      rw [fa_add]; congr 1; omega
    have hw : (word d (fa m (1744 + 24 * t))).toNat = n + 1 := by rw [← e]; exact hln
    unfold lenAt
    rw [e, wlen, BitVec.toNat_sub, hw]
    simp only [BitVec.toNat_ofNat]
    omega
  have mL : ∀ r ∈ levBlks d (fa m (1728 + 24 * t)), r ∈ cgBlks d m c := fun r h => mem_cg_lev ht h
  have hbB : Ag d d' (ptrAt d (fa m (1728 + 24 * t))) (48 * capAt d (fa m (1728 + 24 * t))) := by
    have := hag _ (mL _ (mem_lev_blk _ _))
    simp only [blkR, blkAt_eq] at this
    rw [Nat.mul_comm 48 (capAt _ _)]
    exact this
  have hE : ∀ i < n, ∀ r ∈ lvBlks d (at' (ptrAt d (fa m (1728 + 24 * t))) (48 * i)), Ag d d' r.1 r.2 :=
    fun i hi r hr => hag r (mL r (mem_lev_el (by omega) hr))
  have hlB := liveB hlk hown hag
  have hTk := LevelsAt.take hL (n := n) (by omega) h0 h8 h16 hbB hE (liveV hlB (mL _ (mem_lev_blk _ _)) (by decide))
    (fun i hi r hr => hlB r (mL r (mem_lev_el (by omega) hr)))
  have ed : (ls.getD t []).take n = (ls.getD t []).dropLast := by
    rw [List.dropLast_eq_take, hn, Nat.add_sub_cancel]
  rw [ed] at hTk
  have hnw : NoWrap (fa m (400 + 48 * t)) 48 := by
    unfold NoWrap; rw [fa_toNat hpre (by omega)]; omega
  have hmv : Moved6 d d' (topA d m t) (fa m (400 + 48 * t)) := fun o ho => by
    rw [at_fa]; exact wrow o ho
  have hin : ∀ r ∈ lvBlks d (topA d m t), r ∈ levBlks d (fa m (1728 + 24 * t)) := fun r hr => by
    rw [levBlks_pop _ _ hln, ← htop]; exact List.mem_append_right _ hr
  have hS400 : ∀ r ∈ lvBlks d (topA d m t), r.2 ≠ 0 → Apart r.1 r.2 (fa m (400 + 48 * t)) 48 :=
      fun r hr h0' => by
    have hA := Own.apart hown (mL r (hin r hr)) h0' (b := Stack K m) (by simp) (by simp only [Stack]; omega)
    exact apart_in hA (by rw [fa_toNat hpre (by omega), g4]; omega)
      (by rw [fa_toNat hpre (by omega), g4, g5]; omega)
  have hmove := LvAt.move hel hmv hnw (fun r hr => hag r (mL r (hin r hr))) (fun r hr => hlB r (mL r (hin r hr)))
    hS400
  refine ⟨?_, hmove.2, hTk.1, ?_⟩
  · rw [popL_getD, getLast_pair hn]
    exact hmove.1
  · rw [levBlks_pop _ _ hln, hTk.2, ← htop]

/-- **The tops popped**, from what the walk and `memcpy` leave. -/
theorem popped {m : MachineData} (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {st st2 : MachineState} (a : CG C I k K m al be point ls st)
    (hpc : st2.pc = Host.addrOf (k + 835)) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st2.data.dmem X)
    (hk : Kept st.data.dmem st2.data.dmem) (hXS : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q)
    (hXP : ∀ q, X q → ¬InRange (fa m 2080) 264 q ∧ (¬InRange (fa m 80) 8 q ∧ ¬InRange (fa m 96) 8 q) ∧
      ∀ t < 3, ¬InRange (fa m (1728 + 24 * t)) 16 q)
    (hsv : ∀ p ∈ svWs m, ∀ i < 8, ¬X (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hws : ∀ p ∈ fixW m, ∀ i < 8, ¬X (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i))
    (hrsp : rspOf st2.data = B m) (hrbp : reg st2.data .rbp = reg st.data .rbp) (hdf : st2.data.df = st.data.df)
    (hr12 : reg st2.data .r12 = reg st.data .r12) (hr14 : reg st2.data .r14 = reg st.data .r14)
    (w88 : word st2.data.dmem (fa m 88) = word st.data.dmem (fa m 16))
    (w128 : word st2.data.dmem (fa m 128) = reg st.data .r13)
    (w136 : word st2.data.dmem (fa m 136) = BitVec.ofNat 64 (stepOf (muP I al be) point))
    (wlen : ∀ t < 3, word st2.data.dmem (fa m (1744 + 24 * t)) = word st.data.dmem (fa m (1744 + 24 * t)) - 1#64)
    (wrow : ∀ t < 3, ∀ o < 6, word st2.data.dmem (fa m (400 + 48 * t + 8 * o)) =
      word st.data.dmem (at' (topA st.data.dmem m t) (8 * o))) :
    A835 C I k K m al be point ls st2 := by
  have hbd := a.bd
  have hSn := (LeafBalanceStepKit.stack_ok hpre).1
  have hbd2 : Body K m st2 := LeafBalanceStepKit.Body.stackOnly hpre hbd hXS hf hk hsv hws hrsp
    (hrbp.trans hbd.rbp) (hdf.trans hbd.df)
  have hown : Own K m st.data.dmem (cgBlks st.data.dmem m (reg st.data .r13)) := a.own
  have hag := Own.ag hown hf (fun q hq => .inl (hXS q hq)) hSn hpre.psN
  have hl : ∀ q, live st2.data.dmem q = live st.data.dmem q :=
    live_eq hf fun i hi hx => LeafBalanceStepKit.stack_notBase hpre (hXS _ hx) (inRange_add base_nw hi)
  have hlk : LiveK st.data.dmem st2.data.dmem := LiveK.of_eq hl
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → st2.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf q fun hx => (hbd.psS q hq).2.1 (hXS q hx)
  have hh : ∀ q, InRange (at' (psR m) 232) 48 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf q fun hx => LeafBalanceStepKit.stack_notPs hpre (hXS q hx) (StackOpenPs.inR_shift hq (by decide))
  have hT : ∀ t < 3,
      LvAt st2.data.dmem (fa m (400 + 48 * t)) ((popL ls).rows.getD t [], (popL ls).ones.getD t []) ∧
      lvBlks st2.data.dmem (fa m (400 + 48 * t)) = lvBlks st.data.dmem (topA st.data.dmem m t) ∧
      LevelsAt st2.data.dmem (fa m (1728 + 24 * t)) ((ls.getD t []).dropLast) ∧
      levBlks st.data.dmem (fa m (1728 + 24 * t)) = levBlks st2.data.dmem (fa m (1728 + 24 * t)) ++
        lvBlks st.data.dmem (topA st.data.dmem m t) := fun t ht => by
    have h1 := a.eqn t ht
    have h2 : (ls.getD 0 []).length ≠ 0 := fun h0 => a.ne (List.eq_nil_of_length_eq_zero h0)
    exact popTree hpre ht (n := (ls.getD t []).length - 1) (by omega) (a.lvs t ht) hown hag hlk
      (Ag.of_same hf fun q hq hx => (hXP q hx).2.2 t ht hq) (wlen t ht) (wrow t ht)
  have a80 : Ag st.data.dmem st2.data.dmem (fa m 80) 8 := Ag.of_same hf fun q hq hx => (hXP q hx).2.1.1 hq
  have a96 : Ag st.data.dmem st2.data.dmem (fa m 96) 8 := Ag.of_same hf fun q hq hx => (hXP q hx).2.1.2 hq
  have a2080 : Ag st.data.dmem st2.data.dmem (fa m 2080) 264 := Ag.of_same hf fun q hq hx => (hXP q hx).1 hq
  have hlB := liveB hlk hown hag
  have hTr := TreesAt.congr a.tr a2080 (fun r hr => hag r (List.mem_append_left _ hr))
    (fun r hr => hlB r (List.mem_append_left _ hr))
  obtain ⟨p1, p2, p3, p4⟩ := a.pt
  have hr12' : reg st2.data .r12 = BitVec.ofNat 64 point.length := by
    rw [hr12]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← p1]
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  have hperm : (cgBlks st.data.dmem m (reg st.data .r13)).Perm (lcBlks st2.data.dmem m) := by
    unfold cgBlks lcBlks
    rw [hTr.2, w88, w128, flat3, flat3, (hT 0 (by decide)).2.2.2, (hT 1 (by decide)).2.2.2,
      (hT 2 (by decide)).2.2.2, (hT 0 (by decide)).2.1, (hT 1 (by decide)).2.1, (hT 2 (by decide)).2.1]
    refine List.Perm.append_left _ (List.Perm.cons _ ?_)
    exact List.perm_iff_count.mpr fun x => by simp only [List.count_append]; omega
  have hws' : WordsAt st2.data.dmem (B m) [(80, BitVec.ofNat 64 (muP I al be)),
      (96, BitVec.ofNat 64 (2 ^ 59 - 128)), (136, BitVec.ofNat 64 (stepOf (muP I al be) point))] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · have h1 : word st2.data.dmem (fa m 80) = word st.data.dmem (fa m 80) := by
        have := a80.word (o := 0) (by decide); rwa [at_zero] at this
      exact h1.trans (a.ws (80, BitVec.ofNat 64 (muP I al be)) (by simp))
    · have h1 : word st2.data.dmem (fa m 96) = word st.data.dmem (fa m 96) := by
        have := a96.word (o := 0) (by decide); rwa [at_zero] at this
      exact h1.trans (a.ws (96, BitVec.ofNat 64 (2 ^ 59 - 128)) (by simp))
    · exact w136
  have hlc : LC I K m al be point ls st2 :=
    ⟨hbd2, a.ne, a.n3, a.eqn, hr12', hws',
      ⟨by rw [w88, esAt_ag (c := (reg st.data .r13).toNat) (by omega) (hag _ (List.mem_append_right _
        (List.mem_cons_self ..)))]; rw [← p1]; exact p2, by rw [w128]; omega, by rw [w128]; exact p4⟩,
      fun t ht => (hT t ht).1, hTr.1, fun t ht => (hT t ht).2.2.1,
      Own.perm (Own.keep hown hlB hag (fun q h => (ConstraintsProvePs.psBytes_congr hpsA q).mp h)
        fun q h => (LeafBalanceStepKit.psCap_congr hh q).mp h) (List.Perm.filter _ hperm), hr14.trans a.r14,
      a.pb, by rw [w88, w128]; exact a.pg⟩
  refine ⟨hpc, hlc, ?_⟩
  obtain ⟨n, hn⟩ := a.cont
  refine ⟨n, ?_⟩
  unfold CT0 at hn ⊢
  rw [StackOpenPs.psOf_congr hpsA]
  exact hn

end

end

end X86.Pilot.LeafBalanceLayer
