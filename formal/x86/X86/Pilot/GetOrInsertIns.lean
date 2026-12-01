module

public import X86.Pilot.GetOrInsertLeaf

/-!
# `cpu::hints::WordMap::get_or_insert`: the insertion

`wE`'s return from an empty key's slot `jj`: tag 1, the key, the value; `len + 1`; EAX the value.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The insertion**: from `slot`'s return at an empty `jj`, the return with `Post`. -/
theorem finIns {m : MachineData} (hpre : Pre m) {Q : BitVec 64} {d0 d : MachineData} (hA : AtFin m Q d0)
    (hd : d.dmem = d0.dmem) (hcs : ∀ r, calleeSaved r = true → reg d r = reg d0 r) (hdf : d.df = d0.df)
    (hz : tagAt d0.dmem Q (jj m) = 0) {st' : MachineState} (hm' : Match (EE m Q (jj m) d) wE.S1 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 168 8).eval (EE m Q (jj m) d))) : Ret m st' := by
  have N := hA.ne hpre
  have hj := N.j
  have qnw := N.qnw
  have qh := N.qh
  have qj := N.qj
  have hnw := N.hnw
  have n63 := N.n63
  have hwf := EE_wf hpre hA hd hj
  ok_split wE_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5
  obtain ⟨hpc, hrsp, hsv⟩ := finExit hpre hA hd hm' a2 a3 hpc'
  have hf : SameOutside d0.dmem st'.data.dmem (fun q => ((Q + BitVec.ofNat 64 (24 * jj m)).toNat ≤ q.toNat ∧
      q.toNat < (Q + BitVec.ofNat 64 (24 * jj m)).toNat + 20) ∨
      ((selfOf m).toNat + 24 ≤ q.toNat ∧ q.toNat < (selfOf m).toNat + 32)) := by
    rw [← hd]
    refine (hm'.sameOutside_within hwf a8).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    · left; dsimp only at h1 h2; omega
    · right; dsimp only at h1 h2; omega
  have hk' : Kept d0.dmem st'.data.dmem := hd ▸ hm'.kept hwf
  have hW1 : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (Q + BitVec.ofNat 64 (24 * jj m) + BitVec.ofNat 64 o) =
      (loadSym wE.S1.mem 1 o 8).eval (EE m Q (jj m) d) := fun o ho =>
    hm'.word hwf (r := 1) (sz := 24) (by rw [a9]; rfl) rfl ho
  have hW2 : word st'.data.dmem (selfOf m + BitVec.ofNat 64 24) =
      (loadSym wE.S1.mem 2 24 8).eval (EE m Q (jj m) d) := hm'.word hwf (r := 2) (sz := 32) (by rw [a9]; rfl) rfl
    (by decide)
  have htag : tagAt st'.data.dmem Q (jj m) = 1 := by
    unfold tagAt
    have e := hW1 0 (by decide)
    rw [add_ofNat_zero] at e
    rw [e, a7]
    rfl
  have hkey : word st'.data.dmem (Q + BitVec.ofNat 64 (24 * jj m + 8)) = keyOf m := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, hW1 8 (by decide), a6]
    show reg d .rbp = _
    rw [hcs .rbp rfl, hA.rbp]
  have hval : wordN st'.data.dmem (Q + BitVec.ofNat 64 (24 * jj m + 16)) 4 = valOf m := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc,
      match_wordN hm' hwf (r := 1) (sz := 24) (by rw [a9]; rfl) rfl (by decide) (by decide), a5]
    show UnOp.apply .trunc .W32 (reg d .rbx) = _
    rw [hcs .rbx rfl, hA.rbx]
    exact trunc_trunc _
  have hH : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) =
      word d0.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho => hf.word fun b hb hx => by
    have ha : (selfOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 b).toNat = (selfOf m).toNat + o + b := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rw [ha, qj] at hx
    omega
  have hq : qOut m st'.data = Q := (hH 8 (by decide)).trans hA.h8
  have hz' : tbl1 (tOf m) (nOf m) (lenOf m) (jj m) = none := by
    rw [← hA.tbl _ hj]
    simp only [view, hz, ↓reduceIte]
  have hlo : lenOut (tOf m) (nOf m) (lenOf m) (keyOf m) = lenOf m + 1 := by
    unfold lenOut
    rw [show j1 (tOf m) (nOf m) (lenOf m) (keyOf m) = jj m from rfl, hz']
  have hvo : valOut (tOf m) (nOf m) (lenOf m) (keyOf m) (valOf m) = valOf m := by
    unfold valOut
    rw [show j1 (tOf m) (nOf m) (lenOf m) (keyOf m) = jj m from rfl, hz']
  have hto : ∀ i, tblOut (tOf m) (nOf m) (lenOf m) (keyOf m) (valOf m) i =
      setT (tbl1 (tOf m) (nOf m) (lenOf m)) (jj m) (some (keyOf m, valOf m)) i := fun i => by
    unfold tblOut
    rw [show j1 (tOf m) (nOf m) (lenOf m) (keyOf m) = jj m from rfl, hz']
  refine ⟨hpc, hrsp, ?_⟩
  unfold Post
  rw [hq]
  refine ⟨?_, (hH 16 (by decide)).trans hA.h16, ?_, ?_, fun i hi => ?_, fun i hi => ?_, hA.map.of_kept hk', hA.nw,
    hA.blk.keep hf (fun i hi hx => ?_) (fun hg i hi hx => ?_) hk', (hA.frame.trans hf).mono fun q hq => ?_,
    ⟨hsv, fun q hq hs => hk' _ (hA.kept q hq hs), hm'.df.trans (hdf.trans hA.df)⟩⟩
  · have e := hH 0 (by decide)
    rw [add_ofNat_zero] at e
    exact e.trans hA.h0
  · rw [hW2, a4, eval_add_lit, hlo]
    show reg d .r15 + _ = _
    rw [hcs .r15 rfl, hA.r15]
    have hb := hpre.lenB
    apply BitVec.eq_of_toNat_eq
    unfold lenOf at hb ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  · rw [show reg st'.data .rax = _ from reg_of hm' a1, hvo]
    show UnOp.apply .trunc .W32 (reg d .rbx) = _
    rw [hcs .rbx rfl, hA.rbx]
    exact trunc_trunc _
  · by_cases hij : i = jj m
    · subst hij
      exact .inr htag
    · rw [tag_congr hf fun b hb => slotMiss N hi hij hb _ rfl]
      exact hA.tags i hi
  · rw [hto]
    by_cases hij : i = jj m
    · subst hij
      have h1 : ((1 : BitVec 64) = 0) = False := by simp
      simp only [setT, ↓reduceIte, view, htag, h1, hkey, hval]
    · simp only [setT, hij, ↓reduceIte]
      rw [view_congr hf fun b hb => slotMiss N hi hij hb _ rfl]
      exact hA.tbl i hi
  · have qG := hA.qG
    have hG := hpre.hG
    have b0 := base_nw (self := ‹AllocModel›)
    unfold Apart at qG hG
    unfold NoWrap at b0
    rw [qj, toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · obtain ⟨h1, h2, h3⟩ := oldMiss hpre hA.blk hg hi
    rcases hx with hx | hx
    · refine h3 ((inRange_iff hA.nw).mpr ⟨by omega, by omega⟩)
    · exact h2 ((inRange_iff hpre.hNw).mpr ⟨by omega, by omega⟩)
  · rcases hq with hq | hq | hq
    · exact hq
    · exact .inr (.inr (.inl ((inRange_iff hA.nw).mpr ⟨by omega, by omega⟩)))
    · exact .inl ((inRange_iff hpre.hNw).mpr ⟨by omega, by omega⟩)

end

end

end X86.Pilot.GetOrInsert
