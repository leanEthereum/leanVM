module

public import X86.Pilot.NC37Rest

/-!
# `induce_basis`' tables task: the second `tensor`

`tensor(&what[lo..mu])` into the frame's 48 (`tensor2`): from a call state with `low` done (padded to `L8`), back at
`A152` with the second tensor's block appended to the query's blocks (`FB.snoc`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel

@[expose] public section

theorem vals_drop {d : DataMem} {p : BitVec 64} {a n : Nat} {f : Nat → BitVec 64}
    (h : ∀ j < a + n, word d (p + BitVec.ofNat 64 (8 * j)) = f j) :
    vals d (p + BitVec.ofNat 64 (8 * a)) n = ((List.range (a + n)).map f).drop a := by
  apply List.ext_getElem (by simp [vals])
  intro j h1 h2
  have hj : j < n := by simpa [vals] using h1
  simp only [vals, List.getElem_map, List.getElem_range, List.getElem_drop]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * a + 8 * j = 8 * (a + j) by omega]
  exact h _ (by omega)

section
variable [XHostV] [AllocModel]

omit [XHostV] in
/-- A block apart from the query's blocks and the slots', appended. -/
theorem FB.snoc {m : MachineData} {i : Nat} {bl : List (BitVec 64 × Nat)} {d : DataMem} (h : FB m i bl d)
    {q : BitVec 64} {n : Nat} (hb : Blk m d q n) (hn : 0 < n) (ha : ∀ x ∈ bl, Apart x.1 x.2 q n)
    (hs : ∀ i', sOf m ≤ i' → i' < i → ∀ x ∈ bk m d i', Apart x.1 x.2 q n) : FB m i (bl ++ [(q, n)]) d := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, List.pairwise_append.mpr ⟨h.pw, List.pairwise_singleton _ _,
    fun x hx y hy => ?_⟩, fun i' h1 h2 x hx y hy => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.blk x hx
    · rw [List.mem_singleton.mp hx]; exact hb
  · rcases List.mem_append.mp hx with hx | hx
    · exact h.pos x hx
    · rw [List.mem_singleton.mp hx]; exact hn
  · rw [List.mem_singleton.mp hy]; exact ha x hx
  · rcases List.mem_append.mp hy with hy | hy
    · exact h.sap i' h1 h2 x hx y hy
    · rw [List.mem_singleton.mp hy]; exact hs i' h1 h2 x hx

omit [XHostV] [AllocModel] in
/-- A block born in a callee is apart from what was data memory at the call. -/
theorem born_apart {c : DataMem} {q : BitVec 64} {n : Nat} (hn : 0 < n)
    (hborn : ∀ j < n, c.get? (q + BitVec.ofNat 64 j) = none) {a : BitVec 64} {k : Nat} (hm : Mapped c a k)
    (hnw : NoWrap a k) (hk : 0 < k) : Apart a k q n :=
  apart_none hm hnw hk hn hborn

/-- **The second `tensor`**: from its call, `low` done, back at `A152`. -/
theorem tensor2 {k : Nat} (htn : Spec (Labels.label tensorL) Tensor.Pre Tensor.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {p : BitVec 64} {cL : Nat} {pL : BitVec 64} {env : Env} {st1 : MachineState}
    (hpc1 : Stop.Ok env k st1 (.call tensorL 152)) (hsi : sOf m ≤ i) (hie : i < eOf m) (hbs : Bs m i st1.data)
    (hfb : FB m i [(p, 8 * (mu m + 1)), (pL, cL * 8)] st1.data.dmem)
    (htw : WordsAt st1.data.dmem (B m) ([(24, BitVec.ofNat 64 i), (192, BitVec.ofNat 64 (i + 1))] ++
      vecT 216 cL pL (L8 m))) (hsp : rspOf st1.data = B m + BitVec.ofNat 64 8)
    (hdi : reg st1.data .rdi = B m + BitVec.ofNat 64 48) (hsi1 : reg st1.data .rsi = p + BitVec.ofNat 64 (8 * lo m))
    (hdx : reg st1.data .rdx = BitVec.ofNat 64 (mu m - lo m)) (h15 : reg st1.data .r15 = BitVec.ofNat 64 (mu m + 1))
    (hbp : reg st1.data .rbp = p) (h12 : reg st1.data .r12 = B m + BitVec.ofNat 64 288)
    (hwh : ∀ j < mu m + 1, word st1.data.dmem (p + BitVec.ofNat 64 (8 * j)) = whatV m i j)
    (hc63 : cL * 8 < 2 ^ 63) (hle : L8 m ≤ cL) (hlv : vals st1.data.dmem pL (L8 m) = lowL m i) :
    Eventually (stepX) (fun s => ∃ c2 p2, A152 k m i p cL pL c2 p2 s) st1 := by
  have hk := hbs.cf.kept
  have hdf : st1.data.df = false := hbs.cf.df.trans hpre.stk.df
  have hh59 := hpre.h59
  have hlm := hpre.lm
  have hm64 := hpre.mu64
  have hpos : 0 < 8 * (mu m + 1) := by omega
  have pmem : (p, 8 * (mu m + 1)) ∈ [(p, 8 * (mu m + 1)), (pL, cL * 8)] := by simp
  have lmem : (pL, cL * 8) ∈ [(p, 8 * (mu m + 1)), (pL, cL * 8)] := by simp
  have hwb := hfb.blk _ pmem
  have hlb := hfb.blk _ lmem
  have hwW := blk_win hpre hwb hpos
  have pn := hwb.nw
  unfold NoWrap at pn
  have hw := (callW hpre hsp).1
  have hnO : Tensor.nOf st1.data = mu m - lo m := by
    unfold Tensor.nOf
    rw [hdx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_only [hm64])
  have hO : Tensor.outOf st1.data = B m + BitVec.ofNat 64 48 := hdi
  have hS : Tensor.sOf st1.data = p + BitVec.ofNat 64 (8 * lo m) := hsi1
  have eS : (p + BitVec.ofNat 64 (8 * lo m)).toNat = p.toNat + 8 * lo m :=
    toNat_add_ofNat _ _ (by omega_only [pn, hlm])
  obtain ⟨om, on, ow, og⟩ := out_pre hpre hk hsp (o := 48) (by decide) (by decide)
  have hP : Tensor.Pre st1.data := by
    refine ⟨callStk hpre hk hsp hdf, call_al hpre hsp, by rw [hnO]; exact hh59, ?_, ?_, ?_, ?_,
      by rw [hO]; exact om, by rw [hO]; exact on, by rw [hO]; exact ow, by rw [hO]; exact og⟩
    · rw [hS, hnO]
      exact hwb.map.shift (by omega)
    · rw [hS, hnO]
      unfold NoWrap
      rw [eS]
      omega_only [pn, hlm]
    · rw [hS, hnO, hw]
      have h := hwW
      unfold Apart at h ⊢
      rw [eS]
      omega_only [h, hlm]
    · rw [hS, hnO]
      have h := hwb.rg
      unfold Apart at h ⊢
      rw [eS]
      omega_only [h, hlm]
  refine CallFrame.step hbs.cf hpc1 htn hP
    (X := fun q => InRange (Tensor.outOf st1.data) 24 q ∨ Tensor.Fr st1.data q)
    (fun d' hq => ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩) (fun q hq j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have hql := ws_le q hq
    rcases hx with hx | hx
    · rw [hO] at hx
      exact fr_disj hpre (o := 48) (n := 24) (by decide) hql.2 hj (by omega) hx
    · refine fr_notCall hpre hk (o := q.1) (by omega) hql.2 hj ?_
      rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · rw [hw] at hx
        exact .inr (.inr (win_wide (by omega) hx))
  obtain ⟨hlen, hblk, hle2, hval, hfr, hsv⟩ := hq
  rw [hnO] at hlen hle2 hval
  have hC1 : 0 < Tensor.capO st1.data st2.data := by have := Nat.one_le_two_pow (n := mu m - lo m); omega
  have hCpos : 0 < Tensor.capO st1.data st2.data * 8 := by omega
  have hlvT := tensor_live hblk hC1
  have hX : ∀ a, (InRange (Tensor.outOf st1.data) 24 a ∨ Tensor.Fr st1.data a) → Wr m st1.data.dmem i a :=
    fun a h => tensor_wr hpre hk hsp (by decide) hO h
  have hkd : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hbX : ∀ y ∈ [(p, 8 * (mu m + 1)), (pL, cL * 8)], ∀ a, InRange y.1 y.2 a →
      ¬(InRange (Tensor.outOf st1.data) 24 a ∨ Tensor.Fr st1.data a) := fun y hy a ha hx => by
    refine blk_notCall hpre (hfb.blk y hy) ha (o := 48) (n' := 24) (by decide) ?_
    rcases hx with hx | hx | hx | hx
    · rw [hO] at hx
      exact .inr (.inr (.inr hx))
    · exact .inl hx
    · exact .inr (.inl hx)
    · rw [hw] at hx
      exact .inr (.inr (.inl (win_wide (by omega) hx)))
  have hfb2 := hfb.gen hpre (Nat.le_of_lt hie) hk hfr hX (fun x hx => (hfb.blk x hx).map.of_kept hkd)
    fun x hx => hlvT x.1 (by have := (hfb.blk x hx).map 0 (hfb.pos x hx); rwa [BitVec.add_zero] at this)
  have hbk : ∀ i', sOf m ≤ i' → i' < i → bk m st2.data.dmem i' = bk m st1.data.dmem i' := fun i' h1 h2 =>
    bk_gen hpre hfr (Nat.le_of_lt hie) (fun a ha hx => out_not hpre (Nat.le_of_lt hie) hk ha (hX a hx)) h1 h2
  have hnb : Blk m st2.data.dmem (Tensor.ptrO st1.data st2.data) (Tensor.capO st1.data st2.data * 8) :=
    ⟨hblk.p0, hblk.nw, hblk.map, hblk.g, fun j hj => none_back hk (hblk.born j hj), hblk.lv⟩
  refine ⟨Tensor.capO st1.data st2.data, Tensor.ptrO st1.data st2.data, hpc2,
    ⟨hsi, hie, hbs.gen hpre (Nat.le_of_lt hie) hcf2 (keptX_of hkd) hfr hX (fun a ha => hlvT a (hk a ha))
      (fun i' h1 h2 x hx => hlvT x.1 (bk_base hbs.done h1 h2 hx).1),
      by rw [hsp2, hsp, BitVec.add_assoc]; rfl, (hcs2 .r12 rfl).trans h12,
      hfb2.snoc hnb hCpos (fun x hx => ?_) (fun i' h1 h2 x hx => ?_), ?_⟩,
    (hcs2 .r15 rfl).trans h15, (hcs2 .rbp rfl).trans hbp, hc63, hle, ?_, hblk.c63, hle2, ?_⟩
  · have hB := hfb.blk x hx
    exact born_apart hCpos hblk.born (hB.map.of_kept (Kept.refl _)) hB.nw (hfb.pos x hx)
  · rw [hbk i' h1 h2] at hx
    obtain ⟨-, hB, hp⟩ := bk_base hbs.done h1 h2 hx
    exact born_apart hCpos hblk.born hB.map hB.nw hp
  · refine X86.Cfg.WordsAt.append (tw_call hpre hk htw ?_ hfr (Y := InRange (Tensor.outOf st1.data) 24)
      (X := fun q => InRange (Tensor.outOf st1.data) 24 q ∨ Tensor.Fr st1.data q) (fun a h => ?_)
      fun q hq j hj hx => ?_) fun q hq => ?_
    · intro q hq
      simp only [vecT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with (rfl | rfl) | rfl | rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · rcases h with h | h | h | h
      · exact .inr (.inr (.inr h))
      · exact .inl h
      · exact .inr (.inl h)
      · rw [hw] at h
        exact .inr (.inr (.inl h))
    · rw [hO] at hx
      simp only [vecT, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with (rfl | rfl) | rfl | rfl | rfl <;>
        exact fr_disj hpre (o := 48) (n := 24) (by decide) (by dsimp only; omega) hj (by dsimp only; omega) hx
    · simp only [vecT, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show word st2.data.dmem (B m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (Tensor.capO st1.data st2.data)
        unfold Tensor.capO
        rw [hO, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show word st2.data.dmem (B m + BitVec.ofNat 64 (48 + 8)) = Tensor.ptrO st1.data st2.data
        unfold Tensor.ptrO
        rw [hO, BitVec.add_assoc, ← BitVec.ofNat_add]
      · show word st2.data.dmem (B m + BitVec.ofNat 64 (48 + 16)) = BitVec.ofNat 64 (nH m)
        rw [show nH m = 2 ^ (mu m - lo m) from rfl, ← hlen, hO, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [vals_keep fun j hj => blk_word hfr hlb.nw (hbX _ lmem) (by
      have : 8 * (j + 1) ≤ 8 * L8 m := Nat.mul_le_mul_left _ hj
      omega)]
    exact hlv
  · rw [show nH m = 2 ^ (mu m - lo m) from rfl, hval]
    unfold Tensor.xs highT whatL
    rw [hS, hnO, show mu m = lo m + (mu m - lo m) by omega, Nat.add_sub_cancel_left,
      vals_drop fun j hj => hwh j (by omega)]

end

end

end X86.Pilot.NC37Model
