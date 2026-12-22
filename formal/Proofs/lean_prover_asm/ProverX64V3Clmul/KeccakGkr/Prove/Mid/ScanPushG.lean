module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanStepsG
public import NativeRustcX64.Hasher.Bytes

/-!
# `Witness::prove`'s groups: a group pushed (x86-64)

At a push's cut (`c605`, `c673`, `PGp`) the walk writes the group's entry (region `8`, in the
groups' buffer): the table, the slice's pointer (ghost `72`) and length (`73`), then the groups'
length `102 + 1`.

- `usizesAt_slice`: a slice of `usize`s;
- `GrpDone.push`: the group pushed, in the model and in memory; `GrpDone.switch`: table `0`'s
  groups done, table `1`'s next;
- `grp_apart`: the groups' buffer apart from the other blocks of the scans;
- `push_mem`: the facts after a push's leaf.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Model.KeccakGkr (grpSize grpSize_le grpSize_pos)

public section

/-- **A slice of `usize`s**: `n` of them from entry `o`. -/
theorem usizesAt_slice {d : DataMem} {a : BitVec 64} {xs : List Nat} (h : UsizesAt d a xs)
    {o n : Nat} (hon : o + n ≤ xs.length) :
    UsizesAt d (a + BitVec.ofNat 64 (8 * o)) ((xs.drop o).take n) := by
  by_cases hn : n = 0
  · subst hn
    exact usizesAt_nil
  have h1 := h.1
  have ha : (a + BitVec.ofNat 64 (8 * o)).toNat = a.toNat + 8 * o :=
    toNat_add_ofNat _ _ (by omega)
  have hl : ((xs.drop o).take n).length = n := by simp; omega
  refine ⟨by rw [ha, hl]; omega, fun i hi ↦ ?_⟩
  rw [hl] at hi
  have hx := h.2 (o + i) (by omega)
  simp only [List.getElem_take, List.getElem_drop]
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * o + 8 * i = 8 * (o + i) by ring]

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData}

/-- **A group pushed**: table `t`'s next `grpSize` slots from `j`, its entry's three words at
`101 + 24 · |gs|`, the groups and the tables' slots kept; the length `102` one more, the slots left
from `72` after the group. -/
theorem GrpDone.push {t j : Nat} {gs : List (Nat × List Nat)} (h : GrpDone c t j gs g d)
    (hp : Prior c 2 g d) (ht : t < 2) (hj : j < (slotsM c t).length)
    (hroom : gs.length < (g 100).toNat) (hnw : (g 101).toNat + 24 * (g 100).toNat ≤ 2 ^ 64)
    (hagS : ∀ t', AgreeOn d.dmem d'.dmem (slotsBuf g t') (8 * (slotsM c t').length))
    (hagG : AgreeOn d.dmem d'.dmem (g 101) (24 * gs.length))
    (h0 : UsizeAt d'.dmem (g 101 + BitVec.ofNat 64 (24 * gs.length)) t)
    (h1 : UsizeAt d'.dmem (g 101 + BitVec.ofNat 64 (24 * gs.length + 8)) (g 72).toNat)
    (h2 : UsizeAt d'.dmem (g 101 + BitVec.ofNat 64 (24 * gs.length + 16))
      (grpSize ((slotsM c t).length - j)))
    (e : ∀ i ∈ [100, 101, 103, 105], g' i = g i) (h102 : g' 102 = BitVec.ofNat 64 (gs.length + 1))
    (h72 : g' 72 = slotsBuf g t + BitVec.ofNat 64 (8 * (j + grpSize ((slotsM c t).length - j)))) :
    GrpDone c t (j + grpSize ((slotsM c t).length - j))
      (gs ++ [(t, ((slotsM c t).drop j).take (grpSize ((slotsM c t).length - j)))]) g' d' := by
  set s := grpSize ((slotsM c t).length - j) with hs
  have hsle : s ≤ (slotsM c t).length - j := grpSize_le (by omega)
  have hsb : slotsBuf g' = slotsBuf g := by
    funext k; simp only [slotsBuf, e 103 (by simp), e 105 (by simp)]
  have hsl : (((slotsM c t).drop j).take s).length = s := by simp; omega
  have hslots : UsizesAt d'.dmem (slotsBuf g t) (slotsM c t) :=
    usizesAt_keep (hp t ht).slots (hagS t)
  refine ⟨by omega, h.split_next hj, ?_, by rw [h102, List.length_append, List.length_singleton],
    by rw [e 100 (by simp), List.length_append, List.length_singleton]; omega,
    by rw [h72, hsb]⟩
  rw [e 101 (by simp), hsb]
  refine groupsAt_snoc h.grp hagG (fun _ _ ↦ hagS _) (o := j) (by rw [hsl]; omega) h0
    (by rw [← h.start]; exact h1) (by rw [hsl]; exact h2) (usizesAt_slice hslots (by omega))
    (by omega)

/-- **Table `0`'s groups done, table `1`'s next**, from its first slot (`72` its slots' buffer). -/
theorem GrpDone.switch {gs : List (Nat × List Nat)}
    (h : GrpDone c 0 (slotsM c 0).length gs g d) (e : ∀ i ∈ [100, 101, 102, 103, 105], g' i = g i)
    (h72 : g' 72 = g' 105) : GrpDone c 1 0 gs g' d := by
  have hsb : slotsBuf g' = slotsBuf g := by
    funext k; simp only [slotsBuf, e 103 (by simp), e 105 (by simp)]
  refine ⟨Nat.zero_le _, ?_, by rw [e 101 (by simp), hsb]; exact h.grp,
    (e 102 (by simp)).trans h.len, by rw [e 100 (by simp)]; exact h.cap, ?_⟩
  · rw [h.split]
    simp [grps_nil, tblGroups]
  · rw [h72]
    simp [slotsBuf]

/-- **Every group done**: table `t`'s slots all grouped, and table `1`'s none for `t = 0`. -/
theorem GrpDone.all {t : Nat} {gs : List (Nat × List Nat)}
    (h : GrpDone c t (slotsM c t).length gs g d) (h1 : t = 0 → slotsM c 1 = []) :
    gs = groupsM c := by
  rw [h.split]
  by_cases ht : t = 0
  · simp [ht, h1 ht, grps_nil, tblGroups]
  · simp [ht, grps_nil]

/-- **`P702` from the groups' facts**: the scans' run, the tables scanned, every group at `101`. -/
theorem P702.of_grps (hk : ScanK c (grpsBl g) g d) (hp : Prior c 2 g d)
    (hg : GroupsAt d.dmem (g 101) (groupsM c) (slotsBuf g) fun k ↦ (slotsM c k).length)
    (hl : g 102 = BitVec.ofNat 64 (groupsM c).length) (hc : (groupsM c).length ≤ (g 100).toNat) :
    P702 c g d := by
  have h0 := hp 0 (by decide)
  have h1 := hp 1 (by decide)
  exact ⟨hk.k, by rw [blk702_eq]; exact hk.run, hk.cw, hk.cwLen, hk.bw, hk.bwLen,
    ⟨h0.slots, h0.le⟩, ⟨h1.slots, h1.le⟩, hg, ⟨hl, hc⟩⟩

/-- The scans' blocks: the groups' buffer last. -/
theorem scanBl_grps : scanBl c g (grpsBl g) =
    (keptBl c g ++ (g 61, 24 * (g 60).toNat) :: (tblBl g 0 ++ tblBl g 1)) ++ grpBl g := by
  simp [scanBl, grpsBl, List.append_assoc]

/-- **The groups' buffer is apart from the scans' other blocks.** -/
theorem grp_apart (hdj : (scanBl c g (grpsBl g)).Pairwise fun x y ↦ Apart x.1 x.2 y.1 y.2) :
    ∀ b ∈ keptBl c g ++ (g 61, 24 * (g 60).toNat) :: (tblBl g 0 ++ tblBl g 1), ∀ x ∈ grpBl g,
      Apart b.1 b.2 x.1 x.2 := by
  rw [scanBl_grps] at hdj
  exact (List.pairwise_append.mp hdj).2.2

end

/-! ## A push's leaf -/

public section

/-- A `usize` from its bytes. -/
theorem usizeAt_bytes {d : DataMem} {a x : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (NativeRustcX64.Sym.byteOf x i)) :
    UsizeAt d a x.toNat := by
  refine ⟨x.isLt, fun i hi => ?_⟩
  simp only [show x.toNat.toUInt64 = UInt64.ofBitVec (BitVec.ofNat 64 x.toNat) from rfl,
    BitVec.ofNat_toNat, BitVec.setWidth_eq, NativeRustcX64.Hasher.wordBytes_ofBitVec,
    List.length_map, List.length_range] at hi ⊢
  rw [List.getElem_map, List.getElem_range]
  exact h i hi

theorem pushW_spec {S : SState} {t : Nat} (h : PushW S t = true) {i : Nat} (hi : i < 8) :
    findWrite 8 i S.mem = some (.lit t, i) ∧ findWrite 8 (8 + i) S.mem = some (.var 72, i) ∧
      findWrite 8 (16 + i) S.mem = some (.var 73, i) := by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

variable [Host] {k : Nat} {c : Call}

/-- **After a push's leaf** (from `c605` or `c673`, `PGp`): the walk wrote the frame below `mu` and
the entry; the scans' facts kept, and for each choice of the next ghosts (the length one more, the
slots left from after the group) the groups with the new one. -/
theorem push_mem (he : Entry c) {t : Nat} (ht : t < 2) {A : Cut2} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH A (PGp c t) g st)
    (hArs : A.rs = rs0 ++ [(74, 24)]) (hAal : A.aliases = [(grpAt, 8, 0)])
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hWg : writesWithin S limG = true)
    (hpw : PushW S t = true) :
    ∃ j gs, j < (slotsM c t).length ∧
      g 71 = BitVec.ofNat 64 ((slotsM c t).length - j - grpSize ((slotsM c t).length - j)) ∧
      g 102 = BitVec.ofNat 64 gs.length ∧ gs.length + 1 ≤ (g 100).toNat ∧
      g 72 = slotsBuf g t + BitVec.ofNat 64 (8 * j) ∧
      (g 73).toNat = grpSize ((slotsM c t).length - j) ∧
      ScanK c (grpsBl g) g st'.data ∧ Prior c 2 g st'.data ∧ st'.data.df = false ∧
      (∀ i < 24, Out c (g 74 + BitVec.ofNat 64 i) ∨ Unm c.m0 (g 74 + BitVec.ofNat 64 i)) ∧
      ∀ g' : Nat → BitVec 64, (∀ i ∈ [100, 101, 103, 105], g' i = g i) →
        g' 102 = BitVec.ofNat 64 (gs.length + 1) →
        g' 72 = slotsBuf g t +
          BitVec.ofNat 64 (8 * (j + grpSize ((slotsM c t).length - j))) →
        GrpDone c t (j + grpSize ((slotsM c t).length - j))
          (gs ++ [(t, ((slotsM c t).drop j).take (grpSize ((slotsM c t).length - j)))]) g'
          st'.data := by
  obtain ⟨hk, hp, j, gs, hgd, hj, h73, h71, hroom⟩ := hA.p
  let env := A.envAt k g st.data
  have hb0 := region0 hA (A := A) (by rw [hArs]; rfl)
  have hb8 : env.regions[8]? = some (g 74, 24) := by
    show (A.regions g)[8]? = _
    rw [Cut.regions_get, hArs]
    simp [rs0_eq]
  have hgs64 : gs.length < 2 ^ 64 := Nat.lt_of_le_of_lt hgd.cap (g 100).isLt
  have h102 : (g 102).toNat = gs.length := by
    rw [hgd.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hgs64]
  have hne : g 100 ≠ 0 := fun h0 ↦ by rw [h0] at hroom; simp at hroom
  have hgmem : (g 101, 24 * (g 100).toNat) ∈ grpBl g := by
    rw [grpBl, capBl_of_ne hne]; exact List.mem_singleton_self _
  have hblk : (g 101, 24 * (g 100).toNat) ∈ scanBl c g (grpsBl g) :=
    ex_scanBl _ (grpBl_sub_grps _ hgmem)
  obtain ⟨⟨lines, σc, hr⟩, hpos, hdj⟩ := hk.run
  have hnw : (g 101).toNat + 24 * (g 100).toNat ≤ 2 ^ 64 := hr.blockNw hblk
  -- The entry: `101 + 24 · 102`, region `8`'s base.
  have hal : grpAt.eval env = g 74 := by
    have := hA.m.aliases grpAt 8 0 (by simp [Cut2.S, init, hAal])
    rw [this, Env.base_eq hb8, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have h74n : (g 74).toNat = (g 101).toNat + 24 * gs.length := by
    rw [← hal, grpAt_toNat (env := env) (by show (g 102).toNat < _; rw [h102]; exact hroom) hnw]
    show (g 101).toNat + 24 * (g 102).toNat = _
    rw [h102]
  have hent : g 74 = g 101 + BitVec.ofNat 64 (24 * gs.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [h74n, toNat_add_ofNat _ _ (by omega)]
  -- The leaf's writes: the frame below `mu`, or the entry, in the groups' buffer.
  have hW8 : ∀ p, InLim env [(8, 0, 24)] p →
      (g 74).toNat ≤ p.toNat ∧ p.toNat < (g 74).toNat + 24 := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [List.mem_singleton] at hq
    subst hq
    rw [hb8] at hb
    cases hb
    exact ⟨by simpa using h1, h2⟩
  have hW8b : ∀ p, InLim env [(8, 0, 24)] p → InRange (g 101) (24 * (g 100).toNat) p :=
    fun p hp ↦ by
      obtain ⟨h1, h2⟩ := hW8 p hp
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
      omega
  have hW : ∀ p, InLim env limG p →
      scratchRet c.m0 c.n p ∨ InRange (g 101) (24 * (g 100).toNat) p := fun p hp ↦ by
    rcases inLim_append.mp hp with h | h
    · exact .inl (limMu_stack he hb0 h)
    · exact .inr (hW8b p h)
  have hs := hm.sameOutside_within hA.wf hWg
  have hK : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hdf : st'.data.df = false := hm.df.trans hk.k.df
  have hrun' : MidRun c (scanBl c g (grpsBl g)) st'.data :=
    ⟨⟨lines, σc, hr.write he hK hs fun p hp ↦ (hW p hp).imp id fun h ↦ ⟨_, hblk, h⟩⟩, hpos, hdj⟩
  -- The other blocks of the scans keep their bytes.
  have hother : ∀ b ∈ keptBl c g ++ (g 61, 24 * (g 60).toNat) :: (tblBl g 0 ++ tblBl g 1),
      b ∈ scanBl c g (grpsBl g) := fun b hb ↦ by
    rw [scanBl_grps]; exact List.mem_append_left _ hb
  have hagL : AgreeBl (keptBl c g ++ (g 61, 24 * (g 60).toNat) :: (tblBl g 0 ++ tblBl g 1))
      st.data.dmem st'.data.dmem := fun b hb i hi ↦ by
    have hin := inRange_of_lt b.1 hi
    refine hs _ fun hx ↦ ?_
    rcases hW _ hx with h | h
    · exact he.block_not_stack hr (hother b hb) hin h
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (apart_symm (grp_apart hdj b hb _ hgmem))
        (hr.blockNw hblk) (hr.blockNw (hother b hb)) hin h
  have hmu : AgreeOn st.data.dmem st'.data.dmem (BitVec.ofNat 64 (fr c 1560))
      (24 * (firstM c).mu.length) := fun i hi ↦ by
    refine hs _ fun hx ↦ ?_
    rcases inLim_append.mp hx with h | h
    · exact mu_off he hb0 i hi h
    · obtain ⟨e, hlt⟩ := mu_addr he hi
      rw [e] at h
      exact he.block_not_stack hr hblk (hW8b _ h) (he.frame_stack (by omega))
  have hk0 : ScanK c [] g st'.data :=
    (hk.sub (List.nil_sublist _)).keep
      (hagL.of_sub fun b hb ↦ by simp only [scanBl, List.mem_append, List.mem_cons] at hb ⊢; tauto)
      hmu hdf (hrun'.sublist (scanBl_sublist (List.nil_sublist _)))
  have hp' : Prior c 2 g st'.data := hp.keep fun j hj ↦ hagL.of_sub fun b hb ↦ by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> simp [hb]
  have hagS : ∀ t', AgreeOn st.data.dmem st'.data.dmem (slotsBuf g t')
      (8 * (slotsM c t').length) :=
    slotsAgree (by rw [← tblBl_zero]; exact hagL.of_sub fun b hb ↦ by simp [hb])
      (by rw [← tblBl_one]; exact hagL.of_sub fun b hb ↦ by simp [hb])
      (hp 0 (by decide)).le (hp 1 (by decide)).le
  have hagG : AgreeOn st.data.dmem st'.data.dmem (g 101) (24 * gs.length) := fun i hi ↦ by
    refine hs _ fun hx ↦ ?_
    have hin : InRange (g 101) (24 * (g 100).toNat) (g 101 + BitVec.ofNat 64 i) :=
      inRange_of_lt _ (by omega)
    rcases inLim_append.mp hx with h | h
    · exact he.block_not_stack hr hblk hin (limMu_stack he hb0 h)
    · have := (hW8 _ h).1
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega
  -- The entry's three words.
  have hbyte : ∀ o v, (∀ i < 8, findWrite 8 (o + i) S.mem = some (v, i)) → o + 8 ≤ 24 →
      UsizeAt st'.data.dmem (g 101 + BitVec.ofNat 64 (24 * gs.length + o)) (v.eval env).toNat :=
    fun o v hv ho ↦ usizeAt_bytes fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 24 * gs.length + o + i = 24 * gs.length + (o + i) by omega, BitVec.ofNat_add,
        ← BitVec.add_assoc, ← hent, hm.mem 8 (g 74) 24 hb8 (o + i) (by omega)]
      unfold memByte
      rw [hv i hi]
  have hE0 := hbyte 0 (.lit t) (fun i hi ↦ by simpa using (pushW_spec hpw hi).1) (by decide)
  have hE1 := hbyte 8 (.var 72) (fun i hi ↦ (pushW_spec hpw hi).2.1) (by decide)
  have hE2 := hbyte 16 (.var 73) (fun i hi ↦ (pushW_spec hpw hi).2.2) (by decide)
  rw [Nat.add_zero] at hE0
  have ht64 : (Sym.lit t).eval env = BitVec.ofNat 64 t := rfl
  rw [ht64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hE0
  refine ⟨j, gs, hj, h71, hgd.len, hroom, hgd.start, h73, ⟨hk0.k, hrun', hk0.cw, hk0.cwLen, hk0.bw, hk0.bwLen⟩,
    hp', hdf, fun i hi ↦ hr.block_out hblk (by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, toNat_add_ofNat _ _ (by omega), h74n]
      omega), fun g' e h102' h72' ↦ hgd.push hp ht hj (by omega) hnw hagS hagG hE0 hE1
      (by rw [← h73]; exact hE2) e h102' h72'⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
