module

public import X86.Pilot.ADEntry6
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s children: the kit

The child's cells as the loop observes them (`childX`, `clTo`, `cellsTo_succ`), what the child loop's points keep
(`CB`, carried by `cb_keep`), an `absorb` at the end of a walk from such a point (`cb_ab`), and the read-only parts
the walks alias (`RoPart`: data memory, apart from region 0, the entry's bytes), from a read-only range (`ro_part`) or a
claim's point (`pt_part`).
-/

namespace X86.Pilot.ADChild

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.SampleVecModel

@[expose] public section

/-! ## The child's cells -/

/-- Child `i`'s cells before the padding. -/
def childX (I : In) (i : Nat) : List V :=
  [I.pi i 0, I.pi i 1] ++ I.pt (2 * i) ++ [I.val (2 * i)] ++ I.pt (2 * i + 1) ++ [I.val (2 * i + 1)]

/-- The child's claims `< j`, each a point and a value. -/
def clTo (I : In) (i j : Nat) : List V := (List.range j).flatMap fun t => I.pt (2 * i + t) ++ [I.val (2 * i + t)]

theorem clTo_succ (I : In) (i j : Nat) :
    clTo I i (j + 1) = clTo I i j ++ (I.pt (2 * i + j) ++ [I.val (2 * i + j)]) := by
  simp only [clTo, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem childX_eq (I : In) (i : Nat) : childX I i = [I.pi i 0, I.pi i 1] ++ clTo I i 2 := by
  rw [show clTo I i 2 = clTo I i (0 + 1 + 1) from rfl, clTo_succ, clTo_succ]
  simp only [childX, clTo, List.range_zero, List.flatMap_nil, List.nil_append, List.append_assoc,
    Nat.add_zero]

theorem childC_eq (I : In) (i : Nat) : childC I i = pad (childX I i) := rfl

theorem cellsTo_succ (I : In) (i : Nat) : cellsTo I (i + 1) = cellsTo I i ++ childC I i := by
  simp only [cellsTo, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc]

theorem obsAll_append (f : Fs) (xs ys : List V) : obsAll f (xs ++ ys) = obsAll (obsAll f xs) ys :=
  List.foldl_append ..

theorem obs_w128 (f : Fs) (d : DataMem) (a : BitVec 64) :
    fsAbsorb f (word d a) (word d (a + BitVec.ofNat 64 8)) (BitVec.ofNat 64 1) = obs f (word128 d a) := by
  unfold obs word128
  rw [lo_pair, hi_pair]
  rfl

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [AllocModel] in
theorem pend_ok (m : MachineData) (xs : List V) : (obsAll (f0 (inOf m)) xs).pend.toNat ≤ 4 :=
  obsAll_pend (by rw [f0_inOf]; exact (by decide : (0 : BitVec 64).toNat ≤ 4)) xs

/-! ## What the child loop's points keep -/

/-- **The child loop's points**: what every cut keeps, `i < npi`, R14 the transcript, `C1`'s frame words, `sums`'
vector. -/
structure CB (K : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  bd : Body K m st
  lt : i < npi m
  r14 : st.data.regs.get64 .r14 = fa m 488
  ws : WordsAt st.data.dmem (G m) ((16, piP m) :: (24, BitVec.ofNat 64 (npi m)) :: wsT m)
  hp : Heap K m st.data.dmem [sv m] []
  sm : SumsAt m st.data.dmem

theorem cb_of {k i : Nat} {st : MachineState} (h : C1 k K m i st) : CB K m i st :=
  ⟨h.bd, h.lt, h.r14, h.ws, h.hp, h.sm⟩

/-- **The child loop's points, through writes below the saves** that miss the frame words. -/
theorem cb_keep (hpre : Pre K Kc m) {i : Nat} {st : MachineState} (hC : CB K m i st) {d' : MachineData} {pc : Int64}
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem X)
    (hX : ∀ q, X q → (R0 m).toNat ≤ q.toNat + 4000 ∧ q.toNat < (R0 m).toNat + 960 ∧
      (q.toNat < (R0 m).toNat + 24 ∨ (R0 m).toNat + 184 ≤ q.toNat))
    (hk : Kept st.data.dmem d'.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m)
    (h14 : d'.regs.get64 .r14 = st.data.regs.get64 .r14) : CB K m i ⟨d', pc⟩ := by
  obtain ⟨-, -, -, -, hg, hs, hr, -⟩ := geo hpre
  have := w_le hpre
  have hX3 : ∀ q, X q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := lo_nat hpre (hX q h).1 (hX q h).2.1; exact ⟨this.1, by have := this.2; omega⟩
  exact ⟨body_lo hpre hC.bd hf (fun q h => lo_nat hpre (hX q h).1 (hX q h).2.1) hk hdf hsp, hC.lt,
    h14.trans hC.r14, ws_keep hpre hC.ws hf (a := 16) (b := 176) (fun q h => by have := (hX q h).2.2; omega)
      (by simp [wsT]),
    heap_lo hpre hC.hp hf hX3 (fun v hv i hi hx => by
      rw [List.mem_singleton] at hv; subst hv; exact sv_win hpre (hX3 _ hx) i hi rfl) hk,
    sums_lo hpre hC.sm hf fun q h => lo_nat hpre (hX q h).1 (hX q h).2.1⟩

omit [XHostV] [AllocModel] in
/-- A walk's frame in region 0 below the transcript, off the frame words, as numbers. -/
theorem lim_cb {lim : List (Nat × Nat × Nat)} {q : BitVec 64} (h : InLim m lim q)
    (hl : lim.all (fun p => decide (p.2.2 ≤ 496 ∧ (p.2.2 ≤ 24 ∨ 184 ≤ p.2.1))) = true) :
    (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 496 ∧
      (q.toNat < (R0 m).toNat + 24 ∨ (R0 m).toNat + 184 ≤ q.toNat) := by
  obtain ⟨p, hp, a, b⟩ := h
  have := of_decide_eq_true (List.all_eq_true.mp hl p hp)
  omega

/-- **An `absorb` at the end of a walk from a point of the child loop**: the walk writes region 0 below the
transcript, off the frame words; after the call, the point's facts, the transcript with the entry absorbed, the
caller's registers, and region 0 between `8` and `496` as the walk left it. -/
theorem cb_ab {k : Nat} (hc : Calls Kc D) (hpre : Pre K Kc m) {i : Nat} {st st1 : MachineState} (hC : CB K m i st)
    {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun p => decide (p.2.2 ≤ 496 ∧ (p.2.2 ≤ 24 ∨ 184 ≤ p.2.1))) = true)
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m lim)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m) (hdi1 : reg st1.data .rdi = fa m 488)
    (h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14) {f : Fs} (hfs : FsAt m st.data.dmem f)
    (hpd : f.pend.toNat ≤ 4) {E : Env} {j : Nat} {R : MachineState → Prop} (hpc1 : Stop.Ok E k st1 (.call abL j))
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + j) → CB K m i st2 →
      FsAt m st2.data.dmem (fsAbsorb f (reg st1.data .rsi) (reg st1.data .rdx) (reg st1.data .rcx)) →
      Saved st1.data st2.data →
      (∀ o, 8 ≤ o → o + 8 ≤ 496 →
        word st2.data.dmem (R0 m + BitVec.ofNat 64 o) = word st1.data.dmem (R0 m + BitVec.ofNat 64 o)) →
      Eventually stepX R st2) : Eventually stepX R st1 := by
  obtain ⟨-, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨-, -, h3, -, -, -, hr, -⟩ := geo hpre
  have hE1 : Env0 K m st1.data := (env0_body hpre hC.bd).lo hpre hf1
    (fun q h => lo_nat hpre (by have := lim_cb h hl; omega) (by have := lim_cb h hl; omega)) hk1 hdf1
  have hfs1 := fs_low hpre hfs hf1 fun q h => (lim_cb h hl).2.1
  have hP := ab_pre hpre hE1 hsp1 hdi1 hfs1 hpd
  refine call_leaf hpc1 hc.ab hP fun st2 hpc2 hsp2 hq => ?_
  have hfs2 := ab_fs hpre hsp1 hdi1 hP hq hfs1
  obtain ⟨-, -, hf2, hsv2⟩ := hq
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, ← r0_8]
  have hY : ∀ q, (InRange (FsAbsorb.selfOf st1.data + BitVec.ofNat 64 24) 208 q ∨
      InRange (FsAbsorb.F st1.data) 336 q) → q.toNat < (R0 m).toNat ∨ (R0 m).toNat + 520 ≤ q.toNat :=
    fun q h => by
    rcases ab_fr hpre hsp1 hdi1 h with h | h <;> omega
  refine cont st2 hpc2 (cb_keep hpre hC (hf1.trans hf2) (fun q h => ?_) (hk1.trans hsv2.2.1)
    (hsv2.2.2.trans hdf1) hsp2' ((hsv2.1 .r14 rfl).trans h14)) hfs2 hsv2 fun o ho ho' => keepW hf2 ?_ fun q h => ?_
  · rcases h with h | h
    · have := lim_cb h hl; exact ⟨by omega, by omega, this.2.2⟩
    · rcases ab_fr hpre hsp1 hdi1 h with h | h
      · exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, by omega, by omega⟩
  · rw [toNat_add_ofNat _ _ (by omega)]; omega
  · rw [toNat_add_ofNat _ _ (by omega)]; rcases hY q h with h | h <;> omega

/-! ## The read-only parts the walks alias -/

/-- **A read-only part at a point**: data memory, not wrapping, apart from region 0, its bytes the entry's. -/
structure RoPart (m : MachineData) (d : DataMem) (b : BitVec 64) (n : Nat) : Prop where
  map : Mapped d b n
  nw : NoWrap b n
  r0 : b.toNat + n ≤ (R0 m).toNat ∨ (R0 m).toNat + 1032 ≤ b.toNat
  same : ∀ i < n, d.get? (b + BitVec.ofNat 64 i) = m.dmem.get? (b + BitVec.ofNat 64 i)

/-- A part of a range apart from the writable ones, at a point. -/
theorem part_of (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {B : BitVec 64} {N : Nat}
    (hM : Mapped m.dmem B N) (hN : NoWrap B N) (hap : ∀ w ∈ wrL K m, w.2 ≠ 0 → Apart B N w.1 w.2)
    {b : BitVec 64} {n : Nat} (h1 : B.toNat ≤ b.toNat) (h2 : b.toNat + n ≤ B.toNat + N) (hn : n ≠ 0) :
    RoPart m st.data.dmem b n := by
  obtain ⟨hs, hk, h3, hw, -, -, hr, h8⟩ := geo hpre
  have hW := hap (W K m, stack + K + 8) (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega)
  have hA := hap (rspOf m + 8#64, 16) (by simp [wrL]) (by simp)
  dsimp only at hW hA
  unfold Apart at hW hA
  unfold NoWrap at hN
  have hsame : ∀ i < n, st.data.dmem.get? (b + BitVec.ofNat 64 i) = m.dmem.get? (b + BitVec.ofNat 64 i) :=
    fun i hi => by
      have e : b + BitVec.ofNat 64 i = B + BitVec.ofNat 64 (b.toNat - B.toNat + i) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
        omega
      rw [e]
      exact hB.fr _ fun h => h.elim (not_wr hpre hN hap (by omega)) fun hn' => by
        have := hM _ (show b.toNat - B.toNat + i < N by omega); rw [hn'] at this; simp at this
  have hmap := part_ok hM hN (Kept.refl _) h1 h2
  refine ⟨fun i hi => by rw [hsame i hi]; exact hmap.1 i hi, hmap.2, ?_, hsame⟩
  rw [h8] at hA
  omega

/-- A part of a read-only range. -/
theorem ro_part (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {r : BitVec 64 × Nat} (hr : r ∈ roL m)
    {b : BitVec 64} {n : Nat} (h1 : r.1.toNat ≤ b.toNat) (h2 : b.toNat + n ≤ r.1.toNat + r.2) (hn : n ≠ 0) :
    RoPart m st.data.dmem b n :=
  part_of hpre hB (hpre.roMap r hr).1 (hpre.roMap r hr).2 (fun w hw h0 => hpre.roSep r hr w hw (by omega) h0) h1 h2 hn

/-- A part of claim `c`'s point. -/
theorem pt_part (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {c : Nat} (hc : c < nc m)
    {b : BitVec 64} {n : Nat} (h1 : (ptP m c).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (ptP m c).toNat + 16 * ptN m c)
    (hn : n ≠ 0) : RoPart m st.data.dmem b n :=
  part_of hpre hB (hpre.ptMap c hc).1 (hpre.ptMap c hc).2 (hpre.ptSep c hc) h1 h2 hn

omit [XHostV] [AllocModel] in
/-- A word of a read-only part is the entry's. -/
theorem RoPart.word {d : DataMem} {b : BitVec 64} {n : Nat} (h : RoPart m d b n) {o : Nat} (ho : o + 8 ≤ n) :
    word d (b + BitVec.ofNat 64 o) = word m.dmem (b + BitVec.ofNat 64 o) := word_congr fun i hi => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.same _ (by omega)

end

end

end X86.Pilot.ADChild
