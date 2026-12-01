module

public import X86.Pilot.FmAddSteps
public import X86.Cfg.Tac

/-!
# `leaf::Formula::add`, the shared lemmas

The places as numbers (`geo`), bytes the call only reads lie off the frame (`ro_frame`), the entry's environment over
the frame (region 0, 224 bytes from `B`), the `Coord`'s 32 bytes and the jump table (`EE`, `ee_wf`, `ee_match`), the
caller's words after an entry walk's pushes (`cf_entry`), and the vector unchanged by a run that wrote only the stack
and the constant (`mid_keep`).
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

variable [XHostV] [AllocModel]

/-- **The places**, as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (W (nK m) m).toNat + (stack + nK m) = (rspOf m).toNat ∧ (B m).toNat + 216 = (rspOf m).toNat ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ 424 ≤ nK m := by
  have h := hpre.stk.sp
  have w := hpre.stk.wNw
  unfold NoWrap at w
  have e : (W (nK m) m).toNat = (rspOf m).toNat - (stack + nK m) := toNat_below h
  have hn : nK m = 208 * dOf m + 424 := rfl
  refine ⟨by omega, ?_, by omega, by omega⟩
  unfold B
  rw [toNat_below (by omega)]
  omega

theorem bNw {m : MachineData} (hpre : Pre m) : NoWrap (B m) 224 := by
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  unfold NoWrap; omega

/-- The frame data memory. -/
theorem bMap {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) : Mapped d (B m) 224 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  exact (part_ok hpre.stk.wMap hpre.stk.wNw hk (by omega) (by omega)).1

/-- **A byte the call only reads** lies off the frame. -/
theorem ro_frame {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : Ro m q) : ¬InRange (B m) 224 q := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  obtain ⟨-, hw, hr⟩ := h
  have hW : ¬InRange (W (nK m) m) (stack + nK m) q := fun h => hw (.inr (.inr (.inr (.inr h))))
  intro hb
  rw [inRange_iff (by omega)] at hb
  rw [inRange_iff (by omega)] at hW hr
  omega

/-- **Bytes the call only reads**: data memory, apart from the frame. -/
theorem ro_apart {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, Ro m (a + BitVec.ofNat 64 i)) : Mapped m.dmem a n ∧ Apart (B m) 224 a n :=
  ⟨fun i hi => (h i hi).1, apart_of_out (bNw hpre) (by decide) hn fun i hi => ro_frame hpre (h i hi)⟩

/-- The entry's environment: the frame, the `Coord`, the jump table. -/
noncomputable abbrev EE (m : MachineData) (r : BitVec 64 := 0) : Env :=
  Env.ofMachine m [(B m, 224), (cP m, 32), (jtT, 56)] (fun _ => 0) r

theorem ee_wf {m : MachineData} (hpre : Pre m) {r : BitVec 64} : (EE m r).WF := by
  have hbm := bMap hpre (Kept.refl _)
  have hbn := bNw hpre
  obtain ⟨hpm, hpa⟩ := ro_apart hpre (by decide) fun i hi => (hpre.top i hi).1
  obtain ⟨hjm, hja⟩ := ro_apart hpre (by decide) hpre.jR
  have hpn := hpre.pNw
  have hjn := hpre.jNw
  have hpj : Apart jtT 56 (cP m) 32 := apart_of_out hjn (by decide) (by decide) fun i hi => (hpre.top i hi).2
  unfold Apart at hpa hja hpj
  unfold NoWrap at hbn hpn hjn
  env_auto

omit [XHostV] [AllocModel] in
theorem bk (m : MachineData) : B m + BitVec.ofNat 64 216 = rspOf m := below_add _ _

theorem ee_match {m : MachineData} (hpre : Pre m) {r : BitVec 64} {t : Nat} (ht : t < 7)
    (htag : TagAt m.dmem (cP m) t) : Match (EE m r) (SE t) m := by
  have h0 : Match (EE m r) (init [224, 32, 56] [(.rsp, .ptr 0 216), (.rdi, .ptr 1 0)] [(jtL, 2)]) m := by
    exact match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨((eval_ptr rfl 216).trans (bk m)).symm,
      ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  obtain ⟨hjm, -⟩ := ro_apart hpre (by decide) hpre.jR
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  have hal := hpre.al
  refine ((h0.withKnownBytes fun i hi => ?_).withKnownBytes fun i hi => ?_).withAlign ?_
  · rw [Env.base_eq (b := cP m) (n := 32) rfl, Nat.zero_add]; exact htag i hi
  · have hj8 : Mapped m.dmem (jtT + BitVec.ofNat 64 (8 * t)) 8 := hjm.shift (by omega)
    show m.dmem.get? _ = _
    rw [Env.base_eq (b := jtT) (n := 56) rfl, add_ofNat_add, get?_of_word hj8 hi, hpre.jw t ht]
    rfl
  · rw [Env.base_eq (b := B m) (n := 224) rfl]
    show (B m).toNat % 16 = 0
    omega

/-- **The caller's words** after an entry walk that pushed. -/
theorem cf_entry {m : MachineData} (hpre : Pre m) {r : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (EE m r) S st.data) (hp : pushOk S = true) (hr : S.regions = [224, 32, 56]) :
    CallFrame m (B m) (ws m) st.data := by
  have hwf := ee_wf hpre (r := r)
  have hkm := bMap hpre (Kept.refl _)
  have hW : ∀ o, o + 8 ≤ 224 →
      word st.data.dmem (B m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval (EE m r) :=
    fun o ho => hm.word hwf (r := 0) (sz := 224) (by rw [hr]; rfl) rfl ho
  simp only [pushOk, pushes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := hp
  refine ⟨fun p hp => ?_, hm.df, hm.kept hwf⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hW 168 (by decide), h1]; rfl
  · rw [hW 176 (by decide), h2]; rfl
  · rw [hW 184 (by decide), h3]; rfl
  · rw [hW 192 (by decide), h4]; rfl
  · rw [hW 200 (by decide), h5]; rfl
  · rw [hW 208 (by decide), h6]; rfl
  · rw [hW 216 (by decide), h7]
    show (EE m r).load 0 216 8 = _
    rw [load_eq (r := 0) rfl hkm (by decide), bk]

/-- An entry walk's writes: the frame below the return address. -/
theorem fr_entry {m : MachineData} (hpre : Pre m) {R' : List (BitVec 64 × Nat)} {ret : BitVec 64}
    (hwf : (Env.ofMachine m ((B m, 224) :: R') (fun _ => 0) ret).WF) {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine m ((B m, 224) :: R') (fun _ => 0) ret) S st.data) {lo : Nat}
    (hww : writesWithin S [(0, lo, 216)] = true) : SameOutside m.dmem st.data.dmem (InRange (B m) 216) := by
  obtain ⟨g1, g2, g3, -⟩ := geo hpre
  refine (frR hm hwf hww (r := 0) rfl rfl).mono fun p ⟨q, hq, h1, h2⟩ => ?_
  simp only [List.mem_singleton] at hq
  subst hq
  simp only at h1 h2
  rw [inRange_iff (by omega)]
  omega

/-- The frame's 216 bytes lie in the stack the call may write. -/
theorem frame_in {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m) 216 q) :
    InRange (W (nK m) m) (stack + nK m) q := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  rw [inRange_iff (by omega)] at h ⊢
  omega

/-- **The vector unchanged** by a run that wrote only the stack and the constant: the entry's terms, `n` pushes
fitting. -/
theorem mid_keep {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (fun q => InRange (W (nK m) m) (stack + nK m) q ∨ InRange (kP m) 16 q))
    (hk : Kept m.dmem d) {n : Nat} (hn : lenM m + n ≤ 2 ^ 56) : Mid m d n (ts0 m) (kAt d (kP m)) := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hwN := hpre.stk.wNw
  have hwG := hpre.stk.wG
  have hvN := hpre.vN
  have hkN := hpre.kN
  have hbN := base_nw (self := ‹AllocModel›)
  have hvW := hpre.vW
  have hvk := hpre.vk
  have hkW := hpre.kW
  have hkG := hpre.kG
  unfold NoWrap at hwN hvN hkN hbN
  unfold Apart at hwG hvW hvk hkW hkG
  have hv : ∀ o, o + 8 ≤ 24 → word d (vOf m + BitVec.ofNat 64 o) = word m.dmem (vOf m + BitVec.ofNat 64 o) := by
    intro o ho
    refine hf.word fun i hi h => ?_
    rw [← add_ofNat_add] at h
    rcases h with h | h <;> rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h <;> omega
  have hlive : ∀ q, live d q = live m.dmem q := fun q => by
    rw [live_congr fun i hi => hf _ fun h => ?_]
    rcases h with h | h <;> rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h <;> omega
  have hc : word d (vOf m) = word m.dmem (vOf m) := by have := hv 0 (by decide); rwa [add_ofNat_zero] at this
  have hp : ptrAt d (vOf m) = ptrM m := hv 8 (by decide)
  have hl : lenAt d (vOf m) = lenM m := by unfold lenAt lenM lenAt; rw [hv 16 (by decide)]
  have hcp : capAt d (vOf m) = capM m := by unfold capAt capM capAt; rw [hc]
  have hV := hpre.vec
  have hblk : ∀ q, InRange (ptrM m) (blkM m) q →
      ¬(InRange (W (nK m) m) (stack + nK m) q ∨ InRange (kP m) 16 q) := by
    intro q hq h
    unfold blkM blkAt at hq
    split at hq
    · exact absurd hq (by unfold InRange; omega)
    · next h0 =>
      obtain ⟨-, -, -, o4, -, -⟩ := hV.own h0
      have b1 := hpre.bW h0
      have b2 := hpre.bk h0
      unfold NoWrap at o4
      unfold Apart at b1 b2
      unfold capM ptrM at *
      rw [inRange_iff (by omega)] at hq
      rcases h with h | h <;> rw [inRange_iff (by omega)] at h <;> omega
  have hbn : NoWrap (ptrM m) (blkM m) := by
    unfold blkM blkAt
    split
    · unfold NoWrap; have := (ptrM m).isLt; omega
    · next h0 => exact (hV.own h0).2.2.2.1
  have hent : ∀ t < lenM m, ∀ o, o + 8 ≤ 40 →
      word d (eA (ptrM m) t + BitVec.ofNat 64 o) = word m.dmem (eA (ptrM m) t + BitVec.ofNat 64 o) := by
    intro t ht o ho
    have hle := hV.le
    have h0 : capM m ≠ 0 := by unfold capM lenM at *; omega
    have hb : blkM m = capM m * 40 := by
      simp only [blkM, blkAt, show capAt m.dmem (vOf m) ≠ 0 from h0, ↓reduceIte]; rfl
    have hbn' := hbn
    rw [hb] at hbn'
    unfold NoWrap at hbn'
    refine hf.word fun i hi => hblk _ ?_
    rw [inRange_iff (by omega), eA, ← add_ofNat_add, ← add_ofNat_add,
      toNat_add_ofNat _ _ (by unfold capM lenM at *; omega), hb]
    unfold capM lenM at *
    omega
  have hblk' : blkAt d (vOf m) 40 = blkM m := by unfold blkAt blkM blkAt; rw [hcp]; rfl
  refine ⟨hV.keep hc hp hl hlive hk, ?_, ?_, rfl, ?_, hf.mono fun q h => .inl ?_, KeptOut.of_kept hk _,
    by rw [hcp, hp]; exact hpre.bW, by rw [hcp, hp]; exact hpre.bk, by rw [hl]; exact hn, by rw [hcp]; exact id⟩
  · rw [hp, hl]
    intro t ht
    have := hent t ht 0 (by decide)
    rw [add_ofNat_zero] at this
    rw [this]
    exact hpre.kinds t ht
  · rw [hp, hl]; exact ents_congr hent
  · rw [hp, hblk']; exact Grown.refl hbn hlive
  · rcases h with h | h
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inr (.inl h)

omit [XHostV] [AllocModel] in
theorem wat {d : DataMem} {b : BitVec 64} {ws : List (Nat × BitVec 64)} (h : WordsAt d b ws) {o : Nat}
    {v : BitVec 64} (hp : (o, v) ∈ ws) : word d (b + BitVec.ofNat 64 o) = v := h _ hp

omit [AllocModel] in
/-- **The return**: a walk over the frame that pops the pushes and returns through the caller's word. -/
theorem exitR {m : MachineData} {d : MachineData} {R' : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} (hw : WordsAt d.dmem (B m) (ws m)) (hk : Mapped d.dmem (B m) 224)
    {S : SState} {st : MachineState} (hm : Match (Env.ofMachine d ((B m, 224) :: R') vars ret) S st.data)
    (hsp : S.reg .rsp = some (.ptr 0 224)) (hpo : popsOk S 0 pushes = true)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 216 8).eval (Env.ofMachine d ((B m, 224) :: R') vars ret))) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∀ q, calleeSaved q = true → st.data.regs.get64 q = m.regs.get64 q := by
  refine ⟨exit_ret (r := 0) rfl hk (o := 216) (by decide) (wat hw (by simp [ws])) hpc,
    exit_rsp hm rfl hsp (k := 224) (by rw [← bk m, BitVec.add_assoc]; congr 1),
    exit_saved hm rfl hk hpo (fun p hp => ?_) (fun q hq hn => absurd ?_ hn)⟩
  · simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, wat hw (by simp [ws])⟩
  · have h := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushes]

/-- A range within the stack below the return address lies in what the call may write. -/
theorem win_of {m : MachineData} (hpre : Pre m) {a q : BitVec 64} {n : Nat}
    (ha : (W (nK m) m).toNat ≤ a.toNat) (hb : a.toNat + n ≤ (rspOf m).toNat) (hq : InRange a n q) :
    InRange (W (nK m) m) (stack + nK m) q := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  rw [inRange_iff (by omega)] at hq ⊢
  omega

end

end X86.Pilot.FmAdd
