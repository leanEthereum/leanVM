module

public import X86.Pilot.GetOrInsertRS

/-!
# `cpu::hints::WordMap::get_or_insert`'s rehash loop, the store

`wS`'s back edge: old slot `i`'s entry in the new slot `jr`, `RC (i + 1)`.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The store**: from `slot`'s return (`d3`, memory as at 68 but `slot`'s return slot), `wS` to `RC (i + 1)`. -/
theorem rStore {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {i : Nat} {d0 d3 : MachineData}
    (hR : RC m Q i d0) (hi : i < nOf m) (ht : tagAt m.dmem (ptrW m) i = 1)
    (hd3 : SameOutside d0.dmem d3.dmem (fun q => (G m).toNat + 8 ≤ q.toNat ∧ q.toNat < (G m).toNat + 16))
    (hk3 : Kept d0.dmem d3.dmem) (hdf3 : d3.df = d0.df) (hbx : reg d3 .rbx = BitVec.ofNat 64 (szOf m))
    (hbp : reg d3 .rbp = valI m i) (h12 : reg d3 .r12 = ptrW m) (h13 : reg d3 .r13 = keyI m i)
    (h14 : reg d3 .r14 = BitVec.ofNat 64 (24 * i)) (h15 : reg d3 .r15 = Q) {st' : MachineState}
    (hm' : Match (ES m Q (jr m i) d3) wS.S1 st'.data) : RC m Q (i + 1) st'.data := by
  have N := nq_of hpre hR.fresh
  have O := no_of hpre hR.fresh (by omega)
  have T := hpre.tbl O.n0
  have hj := jr_lt hpre i
  have qnw := N.qnw
  have pnw := O.pnw
  have hk0 := hR.cf.kept
  have hwf := ES_wf hpre hR.fresh (hk0.trans hk3) hk3 hj
  ok_split wS_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  have hqj : (Q + BitVec.ofNat 64 (24 * jr m i)).toNat = Q.toNat + 24 * jr m i := toNat_add_ofNat _ _ (by omega)
  have hf0 := frR hm' hwf a10 (r := 1) rfl rfl
  have hf : SameOutside d0.dmem st'.data.dmem (XS m Q (jr m i)) := (hd3.trans hf0).mono fun q hq => by
    rcases hq with hq | ⟨pr, hpr, h1, h2⟩
    · exact .inl hq
    · simp only [List.mem_singleton] at hpr
      subst hpr
      exact .inr ⟨by dsimp only at h1; omega, by dsimp only at h2; omega⟩
  have hk' : Kept d0.dmem st'.data.dmem := hk3.trans (hm'.kept hwf)
  have hW1 : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (Q + BitVec.ofNat 64 (24 * jr m i) + BitVec.ofNat 64 o) =
      (loadSym wS.S1.mem 1 o 8).eval (ES m Q (jr m i) d3) := fun o ho =>
    hm'.word hwf (r := 1) (sz := 24) (by rw [a11]; rfl) rfl ho
  have hsome : tOf m i = some (keyI m i, wordN m.dmem (ptrW m + BitVec.ofNat 64 (24 * i + 16)) 4) := by
    have h1 : ((1 : BitVec 64) = 0) = False := by simp
    simp only [tOf, view, ht, h1, ↓reduceIte]
    rfl
  have hGw : ∀ o, o + 8 ≤ 176 → 16 ≤ o → word st'.data.dmem (G m + BitVec.ofNat 64 o) =
      word d0.dmem (G m + BitVec.ofNat 64 o) := fun o ho h16 => hf.word fun b hb => XS_G N hj (w := 8) ho h16 hb
  have hHw : ∀ o, o + 8 ≤ 32 → word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      word d0.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho => hf.word fun b hb => XS_H N hj ho hb
  have hlv : ∀ q, live st'.data.dmem q = live d0.dmem q := live_eq hf fun b hb => XS_base N hj hb
  have tag1 : tagAt st'.data.dmem Q (jr m i) = 1 := by
    unfold tagAt
    rw [← add_ofNat_zero (Q + BitVec.ofNat 64 (24 * jr m i)), hW1 0 (by decide), a7]
    rfl
  refine ⟨hR.gr, hi, ?_, ?_, (reg_of hm' a3).trans h12, (reg_of hm' a2).trans ?_,
    (reg_all hm' a6 (by simp)).trans hbx, (reg_of hm' a4).trans (eval_ptr rfl 16), ?_,
    (hf.wordN fun b hb => XS_G N hj (o := 20) (w := 4) (by decide) (by decide) hb).trans hR.w20,
    (hGw 24 (by decide) (by decide)).trans hR.w24, (hGw 32 (by decide) (by decide)).trans hR.w32,
    (hGw 40 (by decide) (by decide)).trans hR.w40, (hGw 48 (by decide) (by decide)).trans hR.w48,
    (hGw 56 (by decide) (by decide)).trans hR.w56, (hGw 64 (by decide) (by decide)).trans hR.w64,
    by have e := hHw 0 (by decide); rw [add_ofNat_zero] at e; exact e.trans hR.h0,
    (hHw 8 (by decide)).trans hR.h8, (hHw 16 (by decide)).trans hR.h16, (hHw 24 (by decide)).trans hR.h24, hR.p0,
    ⟨hR.fresh.1, hR.fresh.2.1, hR.fresh.2.2.1.of_kept hk', hR.fresh.2.2.2⟩,
    ⟨by rw [hlv]; exact hR.adds.1, fun q hq => (hlv q).trans (hR.adds.2 q hq),
        hR.adds.3⟩, fun j hj' => ?_, fun j hj' => ?_,
    (hR.frame.trans hf).mono fun q hq => ?_⟩
  · rw [show reg st'.data .r14 = _ from reg_of hm' a5]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (reg d3 .r14) = _
    rw [h14]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [← BitVec.ofNat_add]
    congr 1
    omega
  · rw [show reg st'.data .rcx = _ from reg_of hm' a1]
    show (ES m Q (jr m i) d3).load 0 64 8 = _
    have g := N.geo
    have gg := g.g
    have gw := g.w
    have glo := g.lo
    have gtop := g.top
    have hm0 := (stk hpre (hk0.trans hk3) (b := G m) (n := 176) (by omega) (by omega)).1
    rw [load_eq (r := 0) rfl hm0 (by decide), hd3.word fun b hb hx => ?_]
    · exact hR.w64
    · rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hx
      omega
  · exact h15
  · refine (hR.cf.keep hd3 (fun pr hpr b hb hx => ?_) hdf3 hk3).walk hm' hwf a10 (r := 0) (sz := 176) rfl rfl
      fun q hq hne b sz' hb' => ?_
    · have ho : 120 ≤ pr.1 ∧ pr.1 ≤ 168 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      have g := N.geo
      have gg := g.g
      have glo := g.lo
      have gtop := g.top
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · simp only [List.mem_singleton] at hq
      subst hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      have g := N.geo
      have gg := g.g
      have gw := g.w
      have glo := g.lo
      have qW := N.qW
      unfold Apart
      dsimp only
      omega
  · by_cases hjj : j = jr m i
    · subst hjj
      exact .inr tag1
    · rw [tag_congr hf fun b hb => XS_slot N hj hj' hjj hb]
      exact hR.tags j hj'
  · have e : rehashT (tOf m) (szOf m) (i + 1) j =
        setT (rehashT (tOf m) (szOf m) i) (jr m i) (some (keyI m i,
          wordN m.dmem (ptrW m + BitVec.ofNat 64 (24 * i + 16)) 4)) j := by
      simp only [rehashT, hsome]
      rfl
    rw [e]
    by_cases hjj : j = jr m i
    · subst hjj
      have h1 : ((1 : BitVec 64) = 0) = False := by simp
      have hkey : word st'.data.dmem (Q + BitVec.ofNat 64 (24 * jr m i + 8)) = keyI m i := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, hW1 8 (by decide), a8]
        exact h13
      have hval : wordN st'.data.dmem (Q + BitVec.ofNat 64 (24 * jr m i + 16)) 4 =
          wordN m.dmem (ptrW m + BitVec.ofNat 64 (24 * i + 16)) 4 := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc,
          match_wordN hm' hwf (r := 1) (sz := 24) (by rw [a11]; rfl) rfl (by decide) (by decide), a9,
          wordN4_word (T.map.shift (by omega))]
        show X86.Sym.bytesOf (reg d3 .rbp) 0 4 = _
        rw [hbp]
        rfl
      simp only [setT, ↓reduceIte, view, tag1, h1, hkey, hval]
    · simp only [setT, hjj, ↓reduceIte]
      rw [view_congr hf fun b hb => XS_slot N hj hj' hjj hb]
      exact hR.tbl j hj'
  · rcases hq with hq | hq | hq
    · exact hq
    · exact .inr (.inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr (by
        have g := N.geo; have gg := g.g; have gw := g.w; have glo := g.lo; omega))))
    · exact .inr (.inl ((inRange_iff hR.fresh.1).mpr ⟨by omega, by omega⟩))

end

end

end X86.Pilot.GetOrInsert
