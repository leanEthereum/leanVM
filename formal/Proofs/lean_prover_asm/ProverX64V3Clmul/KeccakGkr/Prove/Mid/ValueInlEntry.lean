module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueInl

/-!
# `AtInstance::value`'s dispatch: the inline path's entry (x86-64)

- `at1558`: **the inline path's head on the cuts**: from `InlFrom`'s data (`VI.Ok`), `c1558`
  with `c1394`'s regions, ghosts `VI.gI` (`At2.enter`: the head's frame words, the site's slot, the
  GOT slots at the head `s1`);
- `fresh1559`: the accumulator (`10`), `IN_TASK` (`11`) and `WORKER_ID`'s cell (`12`), the regions
  `c1559` adds;
- `to1559`: on to `c1559w` (`c1559` with the cell's word `w0` and the accumulator's tag `0`);
- `to1830`: on to the accumulator ready (`.LBB220_313`), tag `1` and value zero, or a panic.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- At the accumulator ready: tag `1`, value zero. -/
def L1830 (g : Nat → BitVec 64) : Prop :=
  g 160 = 1#64 ∧ VTramp.accOfIx accI g = uzero

end

public section

variable [Host] {k : Nat} {x : VI}

/-! ## The head on the cuts -/

/-- A GOT slot's byte at the inline path's head is the head's. -/
theorem got_s1 (hx : x.Ok k) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    x.s1.data.dmem.get? (gotAddr l + BitVec.ofNat 64 i) =
      x.d0.dmem.get? (gotAddr l + BitVec.ofNat 64 i) := by
  have hst : ¬scratchRet x.c.m0 x.c.n (gotAddr l + BitVec.ofNat 64 i) := hx.he.rt.2.2.2.2.2 l hl i hi
  have hself : ∀ {q : BitVec 64}, InRange q 1 q := by intro q; unfold InRange; simp
  refine hx.inl.keep.same _ fun h ↦ ?_
  rcases h with h | h | ⟨hT, h⟩ | h
  · exact hx.hdisp.pub.itGot l hl i hi (by rw [h]; exact hself)
  · exact hst (frame_scratch hx.he h)
  · exact (hx.hdisp.own _ (.inl (.inl ⟨hT, h⟩))).2 l hl i hi hself
  · exact hst (hx.he.out_stack h).1

/-- **The inline path's head on the cuts** (`c1558`, `c1394`'s regions, ghosts `VI.gI`). -/
theorem at1558 (hx : x.Ok k) :
    At2 k x.c.m0 2008 (Out x.c) NoH c1558 (PI x fun _ ↦ True) x.gI x.s1 := by
  have he := hx.he
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hg : ∀ p ∈ c1394.rs, x.gI p.1 = x.g p.1 := fun p hp ↦ VI.gI_lt x (c1394_rs p hp)
  have hlow : ∀ j < 18, x.gI j = x.g j := fun j hj ↦ VI.gI_lt x (by omega)
  have hreq : (c1558.envAt k x.gI x.s1.data).regions = (c1394.envAt k x.g x.st.data).regions :=
    regions_congr rfl hg
  have hb0 := region0 hx.hA rfl
  have hb0' : (c1558.envAt k x.gI x.s1.data).regions[0]? = some (x.c.base, 2016) := hreq ▸ hb0
  have hbase : ∀ r, (c1558.envAt k x.gI x.s1.data).base r = (c1394.envAt k x.g x.st.data).base r :=
    fun r ↦ by unfold Env.base; rw [hreq]
  have hvars : ∀ j < 150,
      (c1558.envAt k x.gI x.s1.data).vars j = (c1394.envAt k x.g x.st.data).vars j :=
    fun j hj ↦ VI.gI_lt x hj
  refine At2.enter hx.hA (B := c1558) (g' := x.gI)
    (W := fun q ↦ (InLim (c1394.envAt k x.g x.st.data) lim0 q ∨ Out x.c q ∨ Unm x.c.m0 q) ∨
      DispW valueSite x.c x.d0 q) hx.inl.pc rfl rfl rfl rfl (by decide) hg hlow
    (fun q hq ↦ hx.hk1 q (hx.away.kept q hq))
    (fun q hq ↦ (hx.pub_same q fun h ↦ hq (.inr h)).trans (hx.away.same q fun h ↦ hq (.inl h)))
    ?_ ?_ ?_ (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ?_
    ⟨fun j hj ↦ VI.gI_lt x hj, by simp [VI.gI], by simp [VI.gI], fun _ h ↦ h, fun _ _ ↦ rfl,
      hx.inl.df, trivial⟩
  · -- the frame
    intro a h
    rcases h with h | h | (h | h | h) | h
    · obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := h
      exact .inl ⟨q, hq, b, sz, by rw [hreq]; exact hb, hlo, hhi⟩
    · exact h.elim
    · obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := h
      simp only [lim0, List.mem_singleton] at hq
      subst hq
      exact .inl ⟨(0, 0, 2008), by decide, b, sz, by rw [hreq]; exact hb,
        by simp only at hlo ⊢; omega, hhi⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
    · rcases hx.dispW_out h with h | h | h
      · refine .inl ⟨(0, 0, 2008), by decide, x.c.base, 2016, hb0', ?_, ?_⟩ <;>
        · rw [inRange_iff (by omega)] at h; simp only; omega
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
  · -- RSP
    intro p hp
    simp only [c1558, topoCut, topoCut0, base, List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    show reg x.s1.data .rsp = (c1558.envAt k x.gI x.s1.data).base 0 + BitVec.ofInt 64 16
    rw [Env.base_eq hb0']
    exact hx.inl.rsp.trans rfl
  · -- the words
    intro w hw i hi
    have hk := List.all_eq_true.mp c1558_words w hw
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hk
    obtain ⟨hlt, (hh | rfl) | hgw⟩ := hk
    · -- a head word
      have hh' := hh
      simp only [headWord, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hh'
      obtain ⟨⟨⟨⟨⟨⟨⟨hr0, hn8⟩, h16⟩, ho⟩, hs1⟩, hs2⟩, -⟩, -⟩ := hh'
      rw [hn8] at hi
      have hv : w.v.eval (c1558.envAt k x.gI x.s1.data) = w.v.eval (c1394.envAt k x.g x.st.data) :=
        Sym.eval_ghostsBelow hvars hreq w.v hlt
      have hwd := ProverX64V3Clmul.BitFold.bytes_of_wordAt (hx.hV.words w hh) i hi
      rw [hr0, Env.base_eq hb0', ← add_add_ofNat, hv, ← hwd, add_add_ofNat]
      exact frame_same he hx.hr hx.inl.keep (by omega) (by omega)
        (offValue' he (by omega) (by omega) (by omega))
    · -- the site's slot at code `56`
      have hsl := hx.inl.keep.slots (72, 8, .kept .rbx) (by simp [valueSite])
      simp only [DVal.eval, hx.hV.rbx] at hsl
      have := ProverX64V3Clmul.BitFold.bytes_of_wordAt (x := x.g 128) hsl i hi
      show x.s1.data.dmem.get? ((c1558.envAt k x.gI x.s1.data).base 0 + BitVec.ofNat 64 (72 + i)) =
        some (Sym.byteOf (x.gI 128) i)
      rw [Env.base_eq hb0', ← add_add_ofNat, VI.gI_lt x (j := 128) (by decide)]
      exact this
    · -- a GOT slot
      simp only [headGotWord, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hgw
      obtain ⟨l, hl, ⟨⟨hlu, ho⟩, hn8⟩, hv⟩ := hgw
      have hbl : (c1394.envAt k x.g x.st.data).base w.r = gotAddr l := hx.hA.m.labels _ _ hlu
      rw [hn8] at hi
      rw [hbase, hbl, ho, hv, Nat.zero_add]
      exact (got_s1 hx hl hi).trans (got_bytes hl hx.hr hi)
  · -- the bounds
    intro q hq
    rw [show c1558.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
    subst hq
    exact align0 he hb0'

/-! ## The regions `c1559` adds -/

omit [Host] in
/-- A region of `topoCut`'s, or one past them. -/
theorem topoR_get [Kraken.Labels] {c : Call} {new : List (BitVec 64 × Nat)} {r : Nat}
    {v : BitVec 64 × Nat} (h : (topoR c ++ new)[r]? = some v) :
    (r < 10 ∧ (topoR c)[r]? = some v) ∨ (10 ≤ r ∧ new[r - 10]? = some v) := by
  by_cases hr : r < 10
  · exact .inl ⟨hr, by rwa [List.getElem?_append_left (by simp only [topoR_length]; omega)] at h⟩
  · exact .inr ⟨by omega, by
      rwa [List.getElem?_append_right (by simp only [topoR_length]; omega), topoR_length] at h⟩

/-- **Apart from `topoCut`'s regions**: bytes each outer memory or unmapped at the entry. -/
theorem apart_topo {c : Call} (he : Entry c) {r2 : Nat} {b2 : BitVec 64} {n2 : Nat}
    (hb2 : (topoR c)[r2]? = some (b2, n2)) {b : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, Out c (b + BitVec.ofNat 64 i) ∨ Unm c.m0 (b + BitVec.ofNat 64 i)) :
    Apart b n b2 n2 := by
  obtain ⟨hpos, hcl⟩ := topoRegs_clean he hb2
  refine apart_of_bytes hn hpos fun i hi hin ↦ ?_
  obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
  rcases h j hj with h1 | h1
  · exact (hcl i hi).1 (e ▸ h1)
  · exact not_unm_of_isSome (hcl i hi).2 (e ▸ h1)

omit [Host] in
/-- **Apart**: bytes none shared from bytes all shared. -/
theorem apart_shared [Kraken.Labels] {X : ProverX64V3Clmul.Mle.FillTab.Disp}
    {lines : Nat → BitVec 64 × Nat} {d : DataMem} {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n)
    (hn2 : 0 < n2) (h1 : ∀ i < n, ¬X.Shared lines d (b + BitVec.ofNat 64 i))
    (h2 : ∀ i < n2, X.Shared lines d (b2 + BitVec.ofNat 64 i)) : Apart b n b2 n2 :=
  apart_of_bytes hn hn2 fun i hi hin ↦ by
    obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
    exact h1 j hj (e ▸ h2 i hi)

omit [Host] in
/-- The read-only regions of `c1559` below `10` are the entry's writable ones. -/
theorem ro1559 : ∀ r < 10, r ∉ c1559.ro → r < 8 ∧ r ∉ entryC.ro := by decide +kernel

/-- **The regions `c1559` adds** (from `10`): the accumulator (born), `IN_TASK` (born), `WORKER_ID`'s
cell (read-only). -/
theorem fresh1559 (hx : x.Ok k) {d : MachineData} (hk : Kept x.d0.dmem d.dmem) :
    Fresh2 x.c.m0 d (Out x.c) c1559 x.gI 10 := by
  have he := hx.he
  have hgI : ∀ j < 150, x.gI j = x.g j := fun j hj ↦ VI.gI_lt x hj
  have hreg : c1559.regions x.gI =
      topoR x.c ++ [(x.slot, 56), (x.c.X.it, 1), (x.c.X.cell, 8)] := by
    rw [regsI hx (ex := [(151, 8)]) rfl hgI]
    simp [VI.gI]
  have hk0 : Kept x.c.m0.dmem d.dmem := fun q hq ↦ hk q (hx.hk0 q hq)
  have hself : ∀ {q : BitVec 64}, InRange q 1 q := by intro q; unfold InRange; simp
  have it0 : ∀ i < 1, x.c.X.it + BitVec.ofNat 64 i = x.c.X.it := fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    exact ProverX64V3Clmul.Trace.add_ofNat_zero _
  -- the accumulator's bytes, `IN_TASK`, the cell's: shared or not
  have sNS : ∀ i < 56, ¬x.c.X.Shared x.lines x.d0.dmem (x.slot + BitVec.ofNat 64 i) := fun i hi ↦
    (hx.slot_facts (inRange_of_lt _ hi)).1
  have iS : ∀ i < 1, x.c.X.Shared x.lines x.d0.dmem (x.c.X.it + BitVec.ofNat 64 i) := fun i hi ↦
    shared_it (it0 i hi)
  have cS : ∀ i < 8, x.c.X.Shared x.lines x.d0.dmem (x.c.X.cell + BitVec.ofNat 64 i) := fun i hi ↦
    VI.Ok.cell_shared hi
  have apIC : Apart x.c.X.it 1 x.c.X.cell 8 := apart_of_bytes (by decide) (by decide)
    fun i hi hin ↦ hx.hdisp.pub.itCell (by
      rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hin]; exact inRange_of_lt _ hi)
  have apSI : Apart x.slot 56 x.c.X.it 1 := apart_shared (by decide) (by decide) sNS iS
  have apSC : Apart x.slot 56 x.c.X.cell 8 := apart_shared (by decide) (by decide) sNS cS
  intro r hr b n hb
  rw [hreg] at hb
  rcases topoR_get hb with ⟨hr', -⟩ | ⟨-, hb⟩
  · omega
  obtain ⟨j, rfl⟩ : ∃ j, r = 10 + j := ⟨r - 10, by omega⟩
  rw [Nat.add_sub_cancel_left] at hb
  -- the other regions
  have other : ∀ r2 b2 n2, (c1559.regions x.gI)[r2]? = some (b2, n2) →
      (r2 < 10 ∧ (topoR x.c)[r2]? = some (b2, n2)) ∨ (r2 = 10 ∧ b2 = x.slot ∧ n2 = 56) ∨
        (r2 = 11 ∧ b2 = x.c.X.it ∧ n2 = 1) ∨ (r2 = 12 ∧ b2 = x.c.X.cell ∧ n2 = 8) := by
    intro r2 b2 n2 hb2
    rw [hreg] at hb2
    rcases topoR_get hb2 with h | ⟨h10, hb2⟩
    · exact .inl h
    obtain ⟨j2, rfl⟩ : ∃ j, r2 = 10 + j := ⟨r2 - 10, by omega⟩
    rw [Nat.add_sub_cancel_left] at hb2
    match j2, hb2 with
    | 0, hb2 => simp at hb2; exact .inr (.inl ⟨rfl, hb2.1.symm, hb2.2.symm⟩)
    | 1, hb2 => simp at hb2; exact .inr (.inr (.inl ⟨rfl, hb2.1.symm, hb2.2.symm⟩))
    | 2, hb2 => simp at hb2; exact .inr (.inr (.inr ⟨rfl, hb2.1.symm, hb2.2.symm⟩))
    | _ + 3, hb2 => simp at hb2
  match j, hb with
  | 0, hb =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨fun i hi ↦ hk _ (hx.slot_facts (inRange_of_lt _ hi)).2.2.2, hx.slotNw,
      fun r2 b2 n2 hne hb2 _ ↦ ?_, fun h ↦ absurd (by decide) h,
      fun _ i hi ↦ (hx.slot_facts (inRange_of_lt _ hi)).2.2.1.imp_right
        Option.isNone_iff_eq_none.mp⟩
    rcases other r2 b2 n2 hb2 with ⟨-, hb2⟩ | ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact apart_topo he hb2 (by decide) fun i hi ↦ (hx.slot_facts (inRange_of_lt _ hi)).2.2.1
    · exact absurd rfl hne
    · exact apSI
    · exact apSC
  | 1, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨fun i hi ↦ by rw [it0 i hi]; exact hk _ (hx.hdisp.mapped _ (shared_it rfl)),
      by unfold NoWrap; have := x.c.X.it.isLt; omega, fun r2 b2 n2 hne hb2 _ ↦ ?_,
      fun h ↦ absurd (by decide) h, fun _ i hi ↦ .inl (by rw [it0 i hi]; exact VI.Ok.it_out)⟩
    rcases other r2 b2 n2 hb2 with ⟨-, hb2⟩ | ⟨-, rfl, rfl⟩ | ⟨rfl, -⟩ | ⟨-, rfl, rfl⟩
    · exact apart_topo he hb2 (by decide) fun i hi ↦ .inl (by rw [it0 i hi]; exact VI.Ok.it_out)
    · exact Apart.symm' apSI
    · exact absurd rfl hne
    · exact apIC
  | 2, hb =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨fun i hi ↦ hk0 _ (he.disp.mapped _ (VI.Ok.cell_shared hi)), hx.cnw,
      fun r2 b2 n2 hne hb2 hro ↦ ?_, fun _ i hi ↦ hx.cell_notOut hi, fun h ↦ absurd h (by decide)⟩
    have hro' : r2 ∉ c1559.ro := hro.resolve_left (by decide)
    rcases other r2 b2 n2 hb2 with ⟨h10, hb2⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨rfl, -⟩
    · obtain ⟨h8, hroE⟩ := ro1559 r2 h10 hro'
      have hl8 : r2 < (entryC.regions (gE x.c)).length := h8
      have hbE : (entryC.regions (gE x.c))[r2]? = some (b2, n2) := by
        rwa [List.getElem?_append_left hl8] at hb2
      exact Apart.symm' (apart_shared (topoRegs_clean he hb2).1 (by decide)
        (fun i hi ↦ entry_notShared he hroE hbE hi) fun i hi ↦ VI.Ok.cell_shared hi)
    · exact Apart.symm' apSC
    · exact Apart.symm' apIC
    · exact absurd rfl hne
  | _ + 3, hb => simp at hb

/-! ## On to the accumulator ready -/

/-- **From the inline path's head to the accumulator ready** (`.LBB220_313`): tag `1`, value zero,
or a panic (`w0` not below `T`). -/
theorem to1830 (hp : Placed WitnessProve.code k) (hx : x.Ok k) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ ∃ g',
      At2 k x.c.m0 2008 (Out x.c) NoH c1830 (PI x L1830) g' st') x.s1 := by
  have hA := at1558 hx
  have hgI : ∀ j < 150, x.gI j = x.g j := fun j hj ↦ VI.gI_lt x hj
  have h150 : x.gI 150 = BitVec.ofNat 64 x.c.X.w0 := by simp [VI.gI]
  have h151 : x.gI 151 = x.c.X.cell := by simp [VI.gI]
  have h152 : x.gI 152 = x.slot := by simp [VI.gI]
  refine At2.walk hp hA w1558 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hk : Kept x.s1.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs : SameOutside x.s1.data.dmem st1.data.dmem (fun _ ↦ False) := fun q _ ↦
    hm.sameOutside_within hA.wf (VTramp.writes_of_edgeOkF ok_w1558.1) q fun ⟨p, hp', _⟩ ↦
      absurd hp' List.not_mem_nil
  have e : gOf [] (c1558.envAt k x.gI x.s1.data) = x.gI := funext fun _ ↦ rfl
  obtain ⟨h0, h10, h11⟩ := regs0_10_11 hx (B := c1559) (ex := [(151, 8)]) rfl hgI h152 (k := k)
    (d := st1.data)
  have hreg : (c1559.envAt k x.gI st1.data).regions =
      topoR x.c ++ [(x.slot, 56), (x.c.X.it, 1)] ++ [(x.c.X.cell, 8)] := by
    rw [show (c1559.envAt k x.gI st1.data).regions = c1559.regions x.gI from rfl,
      regsI hx (ex := [(151, 8)]) rfl hgI, h152]
    simp only [List.map_cons, List.map_nil, h151]
  have h12 : (c1559.envAt k x.gI st1.data).base 12 = x.c.X.cell :=
    Env.base_eq (show (c1559.envAt k x.gI st1.data).regions[12]? = some (x.c.X.cell, 8) by
      rw [hreg]; rfl)
  have hB : At2 k x.c.m0 2008 (Out x.c) NoH c1559 (PI x fun _ ↦ True) x.gI st1 := by
    rw [← e]
    refine hA.nextF (H' := NoH) (P' := PI x fun _ ↦ True) (B := c1559) (k0 := 18) (σ := [])
      (p := 10) hm hpc ok_w1558.1 (by rw [e]; exact fresh1559 hx fun q hq ↦ hk q (hx.hk1 q hq))
      (fun q hq ↦ ?_)
      (fun q hq ↦ by
        rw [show c1559.bounds = [alignFact 0 16] from rfl, List.mem_singleton] at hq
        subst hq; rw [e]; exact align0 hx.he h0)
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (l := c1558.dirty ++ [])
        (by rw [List.append_nil]; exact ok_w1558.2) (h.elim id False.elim)))
      (by rw [e]; exact ⟨hgI, h150, h152, hk, fun q _ ↦ hs q id, hm.df.trans hA.p.2.2.2.2.2.1,
        trivial⟩)
    rw [e]
    simp only [c1559, inlCut, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact slotI_eval (hgI 131 (by decide)) h150 h10
    · exact it_eval h11 ((hgI 112 (by decide)).trans hx.g112)
    · show (Sym.bin .add .W64 (.var 113) (.label VTramp.dtpLabel)).eval _ = _
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show (c1559.envAt k x.gI st1.data).vars 113 = x.gI 113 from rfl, hgI 113 (by decide),
        hx.hB.tls.2, h12, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hx.cid]
      rfl
  -- the cell's word and the accumulator's tag
  have hC : At2 k x.c.m0 2008 (Out x.c) NoH c1559w (PI x fun _ ↦ True) x.gI st1 := by
    refine At2.addWords hB fun w hw i hi ↦ ?_
    simp only [newWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · show st1.data.dmem.get? (_ + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf (x.gI 150) i)
      rw [h12, h150, Nat.zero_add, hs _ id]
      exact ProverX64V3Clmul.BitFold.bytes_of_wordAt (VTramp.wordAt_ofNat hx.cellW) i hi
    · show st1.data.dmem.get? (_ + BitVec.ofNat 64 (0 + i)) = some (Sym.byteOf (BitVec.ofNat 64 0) i)
      rw [Env.base_eq h10, Nat.zero_add, hs _ id]
      exact ProverX64V3Clmul.BitFold.bytes_of_wordAt (x := BitVec.ofNat 64 0) hx.tag0 i hi
  refine At2.walk hp hC w1559 ⟨trivial, trivial, trivial⟩
    ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ (stop_leaf hp hC rfl hm2 ok_w1559.2.2 (by decide) hpc2).mono
      fun _ h ↦ .inl h, fun st2 ⟨hm2, _, hpc2⟩ ↦ .done _ (.inr ⟨_, nextI hx (exA := [(151, 8)]) rfl
        rfl rfl rfl hC hm2 hpc2 ok_w1559.1 ok_w1559.2.1 (by decide) ⟨?_, ?_⟩⟩), trivial⟩
  · rw [VTramp.gOf_given' (rfl : σClearI.lookup 160 = _)]; rfl
  · unfold VTramp.accOfIx
    rw [← VTramp.ofQ_zero]
    refine ofQ_congr fun j hj ↦ ?_
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (VTramp.gOf_given' rfl).trans (VTramp.eval_lit _ 0)

end

end ProverX64V3Clmul.KeccakGkr.Prove
