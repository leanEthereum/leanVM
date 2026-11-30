module

public import X86.Pilot.LeafBalanceLayerDefs

/-!
# `prove_balance`: a layer's start, what its points share through writes

`geo`: the frame's base `B m` and the stack as numbers. `LC.keep`: `LC` through writes to the stack, the prover state,
the registry and fresh bytes that miss the frame's words `LC` reads (80 to 104, 128 to 144, the rows at 400, the
levels' headers at 1728, the trees' fields at 2080).
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceCallees X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr
open X86.Pilot.StackOpenDefs (esAt vecE at' psOf PsBytes)
open X86.Pilot.StackOpenPs (inR)

@[expose] public section

theorem fa_add (m : MachineData) (o j : Nat) : fa m o + BitVec.ofNat 64 j = fa m (o + j) := by
  simp only [fa, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem at_fa (m : MachineData) (o j : Nat) : at' (fa m o) j = fa m (o + j) := fa_add m o j

theorem b_add (m : MachineData) (o j : Nat) : B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j = fa m (o + j) := by
  simp only [fa, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A frame byte inside a frame range. -/
theorem inF (m : MachineData) {o n o' : Nat} (h1 : o ≤ o') (h2 : o' < o + n) : InRange (fa m o) n (fa m o') := by
  rw [show fa m o' = fa m o + BitVec.ofNat 64 (o' - o) by rw [fa_add]; congr 1; omega]
  exact inR (by omega)

/-! ## The blocks of `lcBlks` -/

theorem mem_lc_tree {d : DataMem} {m : MachineData} {r : BitVec 64 × Nat} (h : r ∈ treeBlks d (fa m 2080)) :
    r ∈ lcBlks d m := List.mem_append_left _ h

theorem mem_lc_pt (d : DataMem) (m : MachineData) :
    (word d (fa m 88), 16 * (word d (fa m 128)).toNat) ∈ lcBlks d m :=
  List.mem_append_right _ (List.mem_cons_self ..)

theorem mem_lc_lv {d : DataMem} {m : MachineData} {t : Nat} (ht : t < 3) {r : BitVec 64 × Nat}
    (h : r ∈ lvBlks d (fa m (400 + 48 * t))) : r ∈ lcBlks d m :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
    List.mem_append_left _ h⟩))

theorem mem_lc_lev {d : DataMem} {m : MachineData} {t : Nat} (ht : t < 3) {r : BitVec 64 × Nat}
    (h : r ∈ levBlks d (fa m (1728 + 24 * t))) : r ∈ lcBlks d m :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht,
    List.mem_append_right _ h⟩))

theorem mem_lev_blk (d : DataMem) (v : BitVec 64) : blkR d v 48 ∈ levBlks d v := List.mem_cons_self ..

theorem mem_lev_el {d : DataMem} {v : BitVec 64} {i : Nat} (hi : i < lenAt d v) {r : BitVec 64 × Nat}
    (h : r ∈ lvBlks d (at' (ptrAt d v) (48 * i))) : r ∈ levBlks d v :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, h⟩)

section
variable [XHost] [AllocModel]

/-- **The frame's geometry**: `B m`, the stack's place and size, as numbers. -/
theorem geo {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m) :
    (B m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 2368 ∧ stack + 2448 + K ≤ (rspOf m).toNat ∧
    (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ (Stack K m).1.toNat = (rspOf m).toNat - (stack + 2448 + K) ∧
    (Stack K m).2 = stack + 2448 + K + 8 := by
  have h1 := hpre.stk.sp
  have h2 := hpre.stk.wNw
  unfold FR at h1 h2
  unfold NoWrap W at h2
  rw [toNat_below (by omega)] at h2
  have e1 : (rspOf m - 48#64).toNat = (rspOf m).toNat - 48 := toNat_below (by omega)
  have e2 : BitVec.ofInt 64 (-32) = BitVec.ofNat 64 18446744073709551584 := by decide
  have e3 := and_m32 (rspOf m - 48#64)
  rw [e1] at e3
  refine ⟨?_, by omega, by omega, ?_, by simp only [Stack, FR]⟩
  · unfold B
    rw [e2, toNat_below (by rw [e3]; omega), e3]
  · simp only [Stack, W, FR]
    rw [toNat_below (by omega)]
    omega

/-- The frame's bytes as numbers. -/
theorem fa_toNat {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m) {o : Nat}
    (ho : o ≤ 2400) : (fa m o).toNat = (B m).toNat + o := by
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  exact X86.Sym.toNat_add_ofNat _ _ (by omega)

/-- A frame range as numbers. -/
theorem inF_iff {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m)
    {o n : Nat} (ho : o + n ≤ 2400) (q : BitVec 64) :
    InRange (fa m o) n q ↔ (B m).toNat + o ≤ q.toNat ∧ q.toNat < (B m).toNat + o + n := by
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  exact inRange_add_iff (by omega)

omit [XHost] in
/-- A levels vector's own block and its elements' blocks agree, its header too: kept whole. -/
theorem LevelsAt.keep {d d' : DataMem} {v : BitVec 64} {ls : List (List V × Ones)} (h : LevelsAt d v ls)
    (hh : Ag d d' v 24) (hb : ∀ r ∈ levBlks d v, Ag d d' r.1 r.2)
    (hl : ∀ r ∈ levBlks d v, r.2 ≠ 0 → live d' r.1 = live d r.1) :
    LevelsAt d' v ls ∧ levBlks d' v = levBlks d v := by
  have w0 : word d' v = word d v := by have := hh.word (o := 0) (by decide); rwa [at_zero] at this
  have w8 : ptrAt d' v = ptrAt d v := hh.word (o := 8) (by decide)
  have w16 : lenAt d' v = lenAt d v := by unfold lenAt; exact congrArg _ (hh.word (o := 16) (by decide))
  have hlen := h.2.1
  have hb1 := hb _ (mem_lev_blk d v)
  simp only [blkR, blkAt_eq] at hb1
  have h' := LevelsAt.take h (n := ls.length) (Nat.le_refl _) w0 w8 (by rw [w16, hlen]) (by rwa [Nat.mul_comm])
    (fun i hi r hr => hb r (mem_lev_el (by omega) hr)) (liveV hl (mem_lev_blk d v) (by decide))
    (fun i hi r hr => hl r (mem_lev_el (by omega) hr))
  rw [List.take_length] at h'
  refine ⟨h'.1, ?_⟩
  rw [h'.2, ← hlen]
  rfl

/-- **`LC` through writes** to the stack, the prover state, the registry and fresh bytes, missing the frame's words
`LC` reads; the registry's live entries, data memory, R12 and R14 kept, the prover state's bytes not grown. -/
theorem LC.keep {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} (hpre : Pre C I K m)
    {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {st st' : MachineState}
    (h : LC I K m al be point ls st) (hb : Body K m st') {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ q, X q → InRange (Stack K m).1 (Stack K m).2 q ∨ InRange (psR m) 280 q ∨ InRange base size q ∨
      st.data.dmem.get? q = none)
    (hF : ∀ q, X q → ¬InRange (fa m 80) 24 q ∧ ¬InRange (fa m 128) 16 q ∧ ¬InRange (fa m 400) 144 q ∧
      ¬InRange (fa m 1728) 72 q ∧ ¬InRange (fa m 2080) 264 q)
    (hl : LiveK st.data.dmem st'.data.dmem)
    (hps : ∀ q, PsBytes st'.data.dmem (psR m) q → PsBytes st.data.dmem (psR m) q)
    (hpc : ∀ q, PsCap st'.data.dmem (psR m) q → PsCap st.data.dmem (psR m) q)
    (hr12 : reg st'.data .r12 = reg st.data .r12) (hr14 : reg st'.data .r14 = reg st.data .r14) :
    LC I K m al be point ls st' ∧ lcBlks st'.data.dmem m = lcBlks st.data.dmem m := by
  have hag := Own.ag h.own hf hX (LeafBalanceStepKit.stack_ok hpre).1 hpre.psN
  have hlB := liveB hl h.own hag
  have a80 : Ag st.data.dmem st'.data.dmem (fa m 80) 24 := Ag.of_same hf fun q hq hx => (hF q hx).1 hq
  have a128 : Ag st.data.dmem st'.data.dmem (fa m 128) 16 := Ag.of_same hf fun q hq hx => (hF q hx).2.1 hq
  have a400 : Ag st.data.dmem st'.data.dmem (fa m 400) 144 := Ag.of_same hf fun q hq hx => (hF q hx).2.2.1 hq
  have a1728 : Ag st.data.dmem st'.data.dmem (fa m 1728) 72 := Ag.of_same hf fun q hq hx => (hF q hx).2.2.2.1 hq
  have a2080 : Ag st.data.dmem st'.data.dmem (fa m 2080) 264 := Ag.of_same hf fun q hq hx => (hF q hx).2.2.2.2 hq
  have w88 : word st'.data.dmem (fa m 88) = word st.data.dmem (fa m 88) := by
    have := a80.word (o := 8) (by decide); rwa [at_fa] at this
  have w128 : word st'.data.dmem (fa m 128) = word st.data.dmem (fa m 128) := by
    have := a128.word (o := 0) (by decide); rwa [at_fa] at this
  have hR : ∀ t < 3, LvAt st'.data.dmem (fa m (400 + 48 * t)) ((popL ls).rows.getD t [], (popL ls).ones.getD t []) ∧
      lvBlks st'.data.dmem (fa m (400 + 48 * t)) = lvBlks st.data.dmem (fa m (400 + 48 * t)) := fun t ht => by
    refine LvAt.congr (h.rows t ht) ?_ (fun r hr => hag r (mem_lc_lv ht hr)) (fun r hr => hlB r (mem_lc_lv ht hr))
    have := a400.sub (o := 48 * t) (w := 48) (by omega)
    rwa [at_fa] at this
  have hL : ∀ t < 3, LevelsAt st'.data.dmem (fa m (1728 + 24 * t)) ((ls.getD t []).dropLast) ∧
      levBlks st'.data.dmem (fa m (1728 + 24 * t)) = levBlks st.data.dmem (fa m (1728 + 24 * t)) := fun t ht => by
    refine LevelsAt.keep (h.lvs t ht) ?_ (fun r hr => hag r (mem_lc_lev ht hr))
      (fun r hr => hlB r (mem_lc_lev ht hr))
    have := a1728.sub (o := 24 * t) (w := 24) (by omega)
    rwa [at_fa] at this
  have hT := TreesAt.congr h.tr a2080 (fun r hr => hag r (mem_lc_tree hr)) (fun r hr => hlB r (mem_lc_tree hr))
  have hlc : lcBlks st'.data.dmem m = lcBlks st.data.dmem m := by
    unfold lcBlks
    rw [hT.2, w88, w128]
    congr 2
    exact flatMap_congr' fun t ht => by
      have ht := List.mem_range.mp ht
      rw [(hR t ht).2, (hL t ht).2]
  refine ⟨⟨hb, h.ne, h.n3, h.eqn, hr12.trans h.r12, h.ws.keep hf fun p hp i hi hx => ?_, ?_,
    fun t ht => (hR t ht).1, hT.1, fun t ht => (hL t ht).1, by rw [hlc]; exact Own.keep h.own hlB hag hps hpc,
    hr14.trans h.r14, h.pb, by rw [w88, w128]; exact h.pg⟩, hlc⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [b_add] at hx
    rcases hp with rfl | rfl | rfl
    · exact (hF _ hx).1 (inF m (by omega) (by omega))
    · exact (hF _ hx).1 (inF m (by omega) (by omega))
    · exact (hF _ hx).2.1 (inF m (by omega) (by omega))
  · obtain ⟨p1, p2, p3⟩ := h.pt
    rw [w88, w128]
    exact ⟨by rw [esAt_ag p2 (hag _ (mem_lc_pt _ m))]; exact p1, p2, p3⟩

end

end

end X86.Pilot.LeafBalanceLayer
