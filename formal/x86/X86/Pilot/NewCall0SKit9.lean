module

public import X86.Pilot.NewCall0SKit8
public import X86.Pilot.NewCall0SKit7
public import X86.Pilot.NewCall0SSteps7
public import X86.Pilot.NewCall0XKit9

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanSPHINCS slot's pushes of a fresh block

The node lengths (`fcur_length`, `fkids_len`), `v16` of two words' bytes (`v16_lo8`), the node pushes' recurrence
(`hsNode_succ`) and the streams' counts (`fit_node`). `fr2`: a walk's frame over the frame and a block. `sh_blk`: `SH`
through writes in the stack or in a fresh block apart from the hints' blocks. `vat2`: a two-element vector at `v` over a
fresh block. `fks_wz`: `NewCall0SKit8.FKs` as a `WZ` frame. The stream names' labels and sizes.
-/

namespace X86.Pilot.NewCall0SKit9

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XPacked X86.Pilot.NewCall0XKit9
  X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2
  X86.Pilot.NewCall0SKit6 X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SKit8 X86.Pilot.NewCall0SSteps9

@[expose] public section

/-! ## Lengths, the node pushes, the streams' counts -/

theorem thB_len (x : List UInt8) : (thB x).length = 16 := by simp [thB, lo8]

theorem fcur_length (d : DataMem) (T : BitVec 64) (c n : Nat) : (fcur d T c n).length = 16 := by
  cases n with
  | zero =>
    simp only [fcur, List.range_zero, List.foldl_nil]
    exact thB_len _
  | succ n =>
    rw [fcur, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact thB_len _

theorem fkids_len {d : DataMem} {T : BitVec 64} {c z : Nat} {cur : List UInt8} (h : cur.length = 16) :
    (fkids d T c cur z).1.length = 16 ∧ (fkids d T c cur z).2.length = 16 := by
  unfold fkids
  split <;> exact ⟨by simp [h, bytesOf], by simp [h, bytesOf]⟩

theorem v16_lo8 (x y : BitVec 64) : v16 (lo8 x ++ lo8 y) = y ++ x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append_eq_mul_add]
  have hx := x.isLt
  have hy := y.isLt
  simp only [v16, lo8, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil, byteOf, UInt8.toNat_ofNat',
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMul, Nat.mul_zero, Nat.add_zero, Nat.div_one] at hx hy ⊢
  omega

theorem hsNode_succ (d : DataMem) (T : BitVec 64) (c n : Nat) (hs : List Strm) :
    hsNode d T c (n + 1) hs = hPush (hsNode d T c n hs) (nm "sp_fors_nodes")
      [v16 (fkids d T c (fcur d T c n) n).1, v16 (fkids d T c (fcur d T c n) n).2] := by
  simp only [hsNode, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

section
variable [XHostV]

theorem fit_hsSec (d : DataMem) (T : BitVec 64) {n c : Nat} (h : n + c + 2 < 2 ^ 32) : Fit n (hsSec d T c) :=
  fit_fold (fun _ => nm "sp_fors_secrets") (fun c => [word128 d (secA T c)]) c
    (fit_push (fit_push (fit_nil (n := n + c + 1 + 1) (by omega)) _ _) _ _)

omit [XHostV] in
theorem fit_hsNode (d : DataMem) (T : BitVec 64) (c : Nat) {n k : Nat} {hs : List Strm} (h : Fit (n + k) hs) :
    Fit n (hsNode d T c k hs) :=
  fit_fold (fun _ => nm "sp_fors_nodes")
    (fun z => [v16 (fkids d T c (fcur d T c z) z).1, v16 (fkids d T c (fcur d T c z) z).2]) k h

theorem fit_hsF (d : DataMem) (T : BitVec 64) : ∀ (c : Nat) {n : Nat}, Fit (n + 10 * c) (hsSec d T 24) →
    Fit n (hsF d T c)
  | 0, n, h => by simpa [hsF] using h
  | c + 1, n, h => by
    rw [hsF, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact fit_hsNode d T c (fit_hsF d T c (n := n + 10)
      (by rw [show n + 10 + 10 * c = n + 10 * (c + 1) by omega]; exact h))

/-- The streams before a FORS node push leave room for it. -/
theorem fit_node (d : DataMem) (T : BitVec 64) {c z : Nat} (hc : c < 24) (hz : z ≤ 10) :
    Fit 1 (hsNode d T c (z - 1) (hsF d T c)) :=
  fit_hsNode d T c (n := 1) (k := z - 1) (fit_hsF d T c (n := 1 + (z - 1))
    (fit_mono (fit_hsSec d T (n := 300) (c := 24) (by decide)) (by omega)))

end

/-! ## A walk over the frame and a block -/

variable {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A walk's frame** over the frame (region 0) and a block of `n` bytes at `b` (region 1). -/
theorem fr2 [Labels] {d d' : MachineData} {b : BitVec 64} {n : Nat} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} (hm : Match (Env.ofMachine d [(R m, 3392), (b, n)] vars ret) S d')
    (hwf : (Env.ofMachine d [(R m, 3392), (b, n)] vars ret).WF) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true)
    (hl : lim.all (fun p => p.1 == 0 || (p.1 == 1 && decide (p.2.2 ≤ n))) = true) (hbn : NoWrap b n) :
    SameOutside d.dmem d'.dmem fun q => WY m (lim.filter fun p => p.1 == 0) q ∨ InRange b n q :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hr, h1, h2⟩ => by
    have hp' := List.all_eq_true.mp hl p hp
    obtain ⟨r, lo, hi⟩ := p
    simp only [Env.ofMachine_regions] at hr
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hp'
    dsimp only at h1 h2 hp'
    rcases hp' with h0 | ⟨h1', hn⟩
    · subst h0
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact .inl ⟨(0, lo, hi), List.mem_filter.mpr ⟨hp, rfl⟩, h1, h2⟩
    · subst h1'
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      unfold NoWrap at hbn
      exact .inr ((inRange_iff hbn).mpr ⟨by omega, by omega⟩)

/-! ## The stream names -/

theorem nameS [XHostV] (j : Nat) (s : String) (hj : (j, s) ∈ [(3, "siblings"), (4, "sp_fors_nodes"),
    (19, "chain_starts"), (21, "sp_rand"), (22, "sp_unused"), (23, "sp_counter"), (24, "digits"),
    (25, "sp_fors_secrets")]) (h : X86.Code.ImageLoaded m) :
    BytesAt m.dmem (Labels.label (anonS j)).toBitVec (nm s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hj
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals exact Loaded.bytesAt h (by decide +kernel)

theorem sizeS3 : ((X86.Code.image.find (anonS 3)).map fun p => usizes p.1) = some 8 := by decide +kernel
theorem sizeS4 : ((X86.Code.image.find (anonS 4)).map fun p => usizes p.1) = some 13 := by decide +kernel
theorem sizeS19 : ((X86.Code.image.find (anonS 19)).map fun p => usizes p.1) = some 12 := by decide +kernel
theorem sizeS21 : ((X86.Code.image.find (anonS 21)).map fun p => usizes p.1) = some 7 := by decide +kernel
theorem sizeS22 : ((X86.Code.image.find (anonS 22)).map fun p => usizes p.1) = some 9 := by decide +kernel
theorem sizeS23 : ((X86.Code.image.find (anonS 23)).map fun p => usizes p.1) = some 10 := by decide +kernel
theorem sizeS24 : ((X86.Code.image.find (anonS 24)).map fun p => usizes p.1) = some 6 := by decide +kernel
theorem sizeS25 : ((X86.Code.image.find (anonS 25)).map fun p => usizes p.1) = some 15 := by decide +kernel

variable [AllocModel] [XHostV]

/-- **`SH` through writes in the stack** (`StkY`) **or in a fresh block** apart from the hints' blocks: the block
still fresh and apart, the hints' blocks the same. -/
theorem sh_blk (hpre : Pre m) {st st' : MachineState} {hs : List Strm} (h : SH m i d0 hs st) {p : BitVec 64}
    {n : Nat} (hb : Fresh0 d0 st.data.dmem p n) (hsep : BSep m st.data.dmem hs p n) {Y : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem Y) (hY : ∀ q, Y q → StkY m q ∨ InRange p n q)
    (hk : Kept st.data.dmem st'.data.dmem) (hdf : st'.data.df = st.data.df) (hrsp : rspOf st'.data = SP m) :
    SH m i d0 hs st' ∧ Fresh0 d0 st'.data.dmem p n ∧ BSep m st'.data.dmem hs p n ∧
      hBlksOf st'.data.dmem (SP m + BitVec.ofNat 64 96) hs = hBlksOf st.data.dmem (SP m + BitVec.ofNat 64 96) hs := by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have bnw := base_nw (self := ‹AllocModel›)
  obtain ⟨hp0, fb⟩ := hb
  have hlv : live st'.data.dmem = live st.data.dmem := live_congr fun j hj => hf _ fun hy => by
    rcases hY _ hy with hy | hy
    · exact z_not_reg hpre hy.1 hy.2.1 j hj rfl
    · exact not_in_of_apart bnw fb.nw (by have := fb.rg; unfold Apart at this ⊢; omega) hj hy
  have hfr0 : ∀ q, (Z m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → (d0.get? q).isSome := fun q h1 h2 =>
    z_get hpre h.sb (by rw [inRange_iff g4]; omega)
  have hbn : ∀ q, InRange p n q → d0.get? q = none := fun q hq => fresh_at fb.fresh hq
  have hv : ∀ k < 24, ¬Y (SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 k) := fun k hk hy => by
    have e : SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 k = R m + BitVec.ofNat 64 (112 + k) := by
      rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
    have ht : (R m + BitVec.ofNat 64 (112 + k)).toNat = (R m).toNat + 112 + k := by
      rw [r_off hpre (by omega)]
      omega
    rw [e] at hy
    rcases hY (R m + BitVec.ofNat 64 (112 + k)) hy with hy | hy
    · have := hy.2.2.1
      omega
    · have := hfr0 (R m + BitVec.ofNat 64 (112 + k)) (by omega) (by omega)
      rw [hbn _ hy] at this
      exact absurd this (by decide)
  have hB : ∀ r ∈ hBlksOf st.data.dmem (SP m + BitVec.ofNat 64 96) hs, r.2 ≠ 0 → ∀ k < r.2,
      ¬Y (r.1 + BitVec.ofNat 64 k) := fun r hr hr0 k hk hy => by
    have fr := h.h.2.2 r hr hr0
    rcases hY _ hy with hy | hy
    · have := hfr0 _ hy.1 hy.2.1
      rw [fr.fresh k hk] at this
      exact absurd this (by decide)
    · exact not_in_of_apart fr.nw fb.nw (by have := hsep r hr hr0; unfold Apart at this ⊢; omega) hk hy
  obtain ⟨hH, he⟩ := hat_move2 h.h hf hv hB fun r _ _ => by rw [hlv]
  refine ⟨⟨sb_move hpre h.sb hf (fun q hq => ?_) (fun q hq => ?_) (h.sb.kp.trans hk) hdf hrsp
    (fun q _ => congrFun hlv q), hH⟩,
    ⟨hp0, fb.pos, fb.nw, fb.map.of_kept hk, fb.rg, fb.fresh, by rw [hlv]; exact fb.lv⟩,
    fun x hx => hsep x (by rw [he] at hx; exact hx), he⟩
  · rcases hY q hq with hq | hq
    · obtain ⟨y1, y2, -, -⟩ := hq
      exact .inl (by rw [inRange_iff g4]; omega)
    · exact .inr (.inr (hbn q hq))
  · rcases hY q hq with hq | hq
    · exact hq.2.2.2
    · exact fresh_sbO hpre h.sb fb.pos fb.nw fb.fresh hq

omit [XHostV] in
/-- **A two-element vector** at `v` over a fresh block of 32 bytes. -/
theorem vat2 {d : DataMem} {v p : BitVec 64} (hb : Fresh0 d0 d p 32) (hv : Mapped d0 v 24)
    (hc : word d v = BitVec.ofNat 64 2) (hp : word d (v + BitVec.ofNat 64 8) = p)
    (hl : word d (v + BitVec.ofNat 64 16) = BitVec.ofNat 64 2) :
    VAt d0 d v [word128 d (p + BitVec.ofNat 64 0), word128 d (p + BitVec.ofNat 64 16)] := by
  obtain ⟨hp0, fb⟩ := hb
  have hcap : capAt d v = 2 := by unfold capAt; rw [hc]; rfl
  have hptr : ptrAt d v = p := hp
  have hlen : lenAt d v = 2 := by unfold lenAt; rw [hl]; rfl
  refine ⟨⟨by rw [hlen, hcap]; exact Nat.le_refl _, by rw [hcap]; decide, fun _ => ?_⟩, ?_, fun _ => ?_⟩
  · rw [hptr, hcap]
    exact ⟨hp0, fb.lv, fb.map, fb.nw, fb.rg, apart_fresh fb.pos (by decide) fb.nw fb.fresh hv⟩
  · rw [vecV, hptr, hlen]
    rfl
  · rw [hptr, hcap]
    exact fb

omit [XHostV] in
/-- `FKs` as a frame: the return address, the hints' header, outside the frame from 8. -/
theorem fks_wz (hpre : Pre m) {d d' : DataMem} (h : FKs m d d') :
    SameOutside d d' (WZ m [(0, 8, 16), (0, 112, 136)]) := fun q hq => by
  obtain ⟨g0, -, g2, g3, g4, -, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  simp only [WZ, WY, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, not_or,
    not_and, Nat.not_lt, Nat.not_le] at hq
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hq
  have e := inRange_at (R m) q
  have hq' : (q - R m).toNat = q.toNat - (R m).toNat := BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))
  rw [← e]
  refine h _ ?_ ?_ ?_ <;> rw [hq'] <;> omega

end

end X86.Pilot.NewCall0SKit9
