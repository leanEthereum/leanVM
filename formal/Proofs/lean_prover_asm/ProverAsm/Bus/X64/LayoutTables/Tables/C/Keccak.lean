module

public import ProverAsm.Bus.X64.LayoutTables.Tables.C.Steps
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Pre
public import ProverAsm.Bus.X64.LayoutTables.ContractCallees

/-!
# `tables`' phase C: `keccak_f` of the zero state

From `cL` (the padding's block region 50, all but its last element zero) the leaf zeroes the last element, copies
the columns' capacity and pointer and the `Flushes` to KECCAK's `Table` at the frame's 1832, writes its length,
padding header and opcode, zeroes a Keccak state at the frame's 1416 and calls `verifier::hash::keccak_f` on it
(`VerifierKeccakFSpec`), which writes the state and its own stack only. At `cK` (`KFacts`): B's records with the
block being filled, its first `lenB - 1` elements zero, the copies at 1832, and the permuted state's lanes
(ghosts 101 to 125) those of `zeroState`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- **C's facts after `keccak_f`**: B's records with the padding's block being filled, its first `lenB - 1` elements
zero; the columns' capacity, pointer and length and the `Flushes` copied to KECCAK's `Table` at the frame's 1832
(`ColsMoved`); the lanes (ghosts 101 to 125) those of the permuted zero state. -/
def KFacts [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  GFacts rt σ0 m0 0 rBEnd [(g 48, 24 * lenC)] g d ∧ BytesAt d.dmem (g 48) (List.replicate (24 * lenC - 24) 0) ∧
    rBEnd.ColsMoved d.dmem d.dmem (fr0 m0) 1832 ∧ Same d.dmem d.dmem (off (fr0 m0) 88) (off (fr0 m0) 1880) 48 ∧
    ∀ i (h : i < zeroLanes.length), g (101 + i) = zeroLanes[i]

theorem same_self {d0 d1 : DataMem} {a a' : BitVec 64} {n : Nat} (h : Same d0 d1 a a' n) (ha : Same d0 d1 a a n) :
    Same d1 d1 a a' n := fun i hi => (h i hi).trans (ha i hi).symm

theorem same_keep {d1 d2 : DataMem} {a a' : BitVec 64} {n : Nat} (h : Same d1 d1 a a' n) (ha : Same d1 d2 a a n)
    (ha' : Same d1 d2 a' a' n) : Same d2 d2 a a' n := fun i hi => (ha' i hi).trans ((h i hi).trans (ha i hi).symm)

/-- `kRes`' memory result for lane `i`. -/
theorem kRes_find : (List.range 25).all
    (fun i => kRes.find? (fun q => q.2.2 == 101 + i) == some (0, 1416 + 8 * i, 101 + i)) = true ∧
    (List.range 101).all (fun j => kRes.find? (fun q => q.2.2 == j) == none) = true := by
  decide +kernel

/-- The zero state's 200 bytes are 25 zero lanes. -/
theorem lanesOf_zero : Statement.Keccak.lanesOf (List.replicate 200 0) = Vector.replicate 25 0 := by decide +kernel

/-- The permuted zero state's bytes, lane by lane. -/
theorem zeroLanes_bytes : zeroLanes.length = 25 ∧ (Statement.Transcript.lanesBytes zeroState).length = 200 ∧
    (List.range 25).all (fun i => (List.range 8).all fun t =>
      (Statement.Transcript.lanesBytes zeroState)[8 * i + t]? == some (byteOf (zeroLanes.getD i 0) t)) = true := by
  decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- A byte `o + i` of the frame, as an address. -/
theorem frame_toNat' (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {o i : Nat} (h : o + i < 2072) :
    (off (fr0 m0) o + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 2064 + (o + i) := by
  rw [addr_add]
  exact frame_toNat hpre hS h

/-- **`keccak_f` of the zero state**, from `cL` to `cK`. -/
theorem cL_step (hp : Placed code k) (hkf : VerifierKeccakFSpec) (hSk : verifierKeccakFStack + 2064 ≤ S)
    (hpre : TablesPreI rt S σ0 m0) (hkT : Statement.TablesAt m0 S Statement.Keccak.keccakFTables)
    (hkO : ∀ t ∈ Statement.Keccak.keccakFTables, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i))
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 cL (TabL rt σ0 m0 0 rBEnd lenC 48 0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 cK (KFacts rt σ0 m0) g' st') st := by
  have hS : 2064 ≤ S := by unfold verifierKeccakFStack at hSk; omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hfr : (rspOf m0 - BitVec.ofNat 64 2064).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
  have hfr' : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := hfr
  have hoff : ∀ {o}, o < 2072 → (off (fr0 m0) o).toNat = (rspOf m0).toNat - 2064 + o := fun h =>
    frame_toNat hpre hS h
  have hA0 : Std0 cL = true := std0_cutG
  have h17 := (base0 hA hA0).1
  have hb0 := frame_region (d := st.data) hA hA0
  set E0 := cL.envAt k g st.data with hE0
  obtain ⟨⟨⟨hF, -, -⟩, hby⟩, -⟩ := hA.p
  have hb50 : E0.regions[50]? = some (g 48, 24 * lenC) := by
    show (cL.regions g)[50]? = _
    rw [Cut.regions_get, cL_labs.2.2.2.2.2]
    rfl
  refine At2.walk hp hA (cuts := cutsC) (jt := jt) wCL ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hw1 := callOk2_within cL_call
  have hs1 := hm.sameOutside_within hA.wf hw1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = fr0 m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ cL_regs.1]
    show E0.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = off (fr0 m0) 1416 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ cL_regs.2]
    show E0.base 0 + BitVec.ofInt 64 1416 = _
    rw [Env.base_eq hb0]
    rfl
  -- the leaf: B's records kept
  have hF1 := GFacts.leaf hpre hS (hA.reP (P' := GFacts rt σ0 m0 0 rBEnd [(g 48, 24 * lenC)]) hF) hA0 hm hw1
    (fun h => cutG_lim hA cL_labs.2.2.2.2.1 h) cL_writes.1 (by decide)
  obtain ⟨⟨hdf1, hP1, σ, s, hrt1, hperm1, hnb1, hat1⟩, hpad1⟩ := hF1
  beta_reduce at hperm1 hnb1
  have hB := hnb1 (g 48, 24 * lenC) (by simp)
  have hBnw : (g 48).toNat + 24 * lenC ≤ 2 ^ 64 := hB.2.1
  -- the block's first `24 · lenC - 24` bytes: the leaf writes the frame and the last element only
  have hzero1 : BytesAt st1.data.dmem (g 48) (List.replicate (24 * lenC - 24) 0) := fun j hj => by
    rw [List.length_replicate] at hj
    rw [hs1 _ fun hl => ?_]
    · exact hby j (by rw [List.length_replicate]; exact hj)
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hl
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact NewBlk.not_mine (S := S) hB (show j < 24 * lenC by omega)
          (frame_write hpre hS hA hA0 ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩).1
      · have hb' : E0.regions[50]? = some (b, sz) := hb
        rw [hb50] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        dsimp only at h1
        rw [toNat_add_ofNat _ _ (by omega)] at h1
        omega
  -- the copies at 1832, from the frame bytes the leaf leaves alone
  have hcopy : ∀ {od os w}, copied wCL.S0 0 od 0 os w = true → od + 8 * w ≤ 2072 → os + 8 * w ≤ 2072 →
      Same st.data.dmem st1.data.dmem (off (fr0 m0) os) (off (fr0 m0) od) (8 * w) := fun {od os w} h h1 h2 => by
    have hmap : Mapped E0.mem0 (E0.base 0 + BitVec.ofNat 64 os) (8 * w) := fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have := copy_same hm hb0 h1 h hmap
    rwa [Env.base_eq hb0] at this
  have hrec2 : ∀ q ∈ rBEnd.recs, q.1 + q.2 ≤ 2072 := by decide
  have hunt : ∀ {o n}, (o, n) ∈ rBEnd.recs → Same st.data.dmem st1.data.dmem (off (fr0 m0) o) (off (fr0 m0) o) n :=
    fun {o n} h => untouched_same hm hb0 (hrec2 _ h) (List.all_eq_true.mp cL_writes.1 (o, n) h)
  have hcap1 := same_self (hcopy cL_words.1 (by omega) (by omega)) (hunt (o := 384) (n := 8) (by decide))
  have hptr1 := same_self (hcopy cL_words.2.1 (by omega) (by omega)) (hunt (o := 376) (n := 8) (by decide))
  have hfl1 := same_self (hcopy cL_words.2.2.2.1 (by omega) (by omega)) (hunt (o := 88) (n := 48) (by decide))
  have hlen1 : UsizeAt st1.data.dmem (off (fr0 m0) 1848) lenC :=
    usize_leaf (n := 2072) hm hb0 (by omega) (wrote_spec cL_words.2.2.1)
  -- the state the leaf zeroed
  have hst0 : NativeRustcX64.bytesOf st1.data.dmem (reg st1.data .rdi) 200 = List.replicate 200 0 := by
    apply List.ext_getElem (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range,
      List.length_replicate])
    intro t h1 h2
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, List.getElem_replicate]
    have h1' : t < 200 := by simpa only [NativeRustcX64.bytesOf, List.length_map, List.length_range] using h1
    obtain ⟨j, u, hu, rfl⟩ : ∃ j u, u < 8 ∧ t = 8 * j + u := ⟨t / 8, t % 8, by omega, by omega⟩
    have hj : j < 25 := by omega
    have := bytes_at hm hb0 (off := 1416 + 8 * j) (w := 8) (v := .lit 0) (by omega)
      (wrote_spec (List.all_eq_true.mp cL_words.2.2.2.2 j (List.mem_range.mpr hj))) u hu
    rw [addr_add, show 1416 + 8 * j + u = 1416 + (8 * j + u) by omega, ← addr_add] at this
    rw [hrdi]
    show (st1.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 2064 + BitVec.ofNat 64 1416 +
      BitVec.ofNat 64 (8 * j + u))).getD 0 = 0
    rw [this]
    show byteOf (BitVec.ofNat 64 0) u = 0
    simp [byteOf]
  -- `keccak_f`'s precondition
  have hrod := rod_leaf hpre hS hA hA0 cL_labs.2.2.1 hm hw1 cL_labs.2.2.2.1
  have hT := tables_callee hpre hSk hrt1 hrsp hrod hkT hkO
  have hPc : VerifierKeccakFPre st1.data := by
    refine ⟨hdf1, rtPre_callee_stackOk_rt (pre_rt hpre) hSk hrsp hk0, hT.1, ⟨fun i hi => ?_, ?_, ?_⟩, fun t ht => ?_⟩
    · rw [hrdi, addr_add]
      exact hk0.getRt (frame_mine hpre hS (by omega)).not_own0 (frame_mine hpre hS (by omega)).1
    · rw [hrdi]
      unfold NoWrap
      rw [hoff (by omega)]
      omega
    · rw [hrdi]
      unfold Apart Statement.stackOf
      have hSk' : 480 + 2064 ≤ S := hSk
      rw [hrsp, show verifierKeccakFStack = 480 from rfl, rsp_sub (x := fr0 m0) (n := 480) (by omega),
        hoff (by omega), hfr']
      omega
    · have hap := (hkT t ht).2.2.2
      rw [hrdi]
      exact apart_symm (apart_frame hpre hS hap (o := 1416) (l := 200) (by omega) (by omega))
  refine Eventually.mono (At2.call hA hm hpc hkf hPc rfl (σ := []) (res := []) (resM := kRes)
    (p := cL.rs.length) (lim := [(0, 0, 2064), (50, 24 * lenC - 24, 24 * lenC)]) (clim := [(0, 1416, 1616)])
    (cp := []) (Rc := scratch st1.data verifierKeccakFStack) (H' := Hp σ0 m0) (P' := KFacts rt σ0 m0) cL_call ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨hby2, ⟨hso, hsav⟩, hdf2⟩
  set g' := gC [] [] kRes E0 st2.data with hg'
  -- what the call writes: the state and its stack
  have hW : ∀ {a}, InRange (reg st1.data .rdi) 200 a ∨ InRange (Statement.stackOf st1.data verifierKeccakFStack)
      verifierKeccakFStack a → (Mine σ0 S m0 a ∧ (rspOf m0).toNat - 2064 + 1416 ≤ a.toNat ∧
        a.toNat < (rspOf m0).toNat - 2064 + 1616) ∨ scratch st1.data verifierKeccakFStack a := fun {a} h => by
    rcases h with h | h
    · rw [hrdi, off, inRange_iff (by rw [frame_toNat hpre hS (by omega)]; omega), frame_toNat hpre hS (by omega)] at h
      exact .inl ⟨(frame_byte hpre hS (by omega) (by omega)).1, by omega, by omega⟩
    · exact .inr h
  -- the frame bytes outside the state, kept
  have hkeep : ∀ {o n}, o + n ≤ 2072 → (o + n ≤ 1416 ∨ 1616 ≤ o) →
      Same st1.data.dmem st2.data.dmem (off (fr0 m0) o) (off (fr0 m0) o) n := fun {o n} h1 h2 i hi =>
    hso _ fun h => by
      rcases hW h with ⟨-, h3, h4⟩ | h
      · rw [frame_toNat' hpre hS (by omega)] at h3 h4
        omega
      · exact (callee_out hpre hSk hrsp h).2 (by rw [addr_add]; exact frame_mine hpre hS (by omega)) rfl
  -- the blocks, untouched
  have hblk : ∀ x ∈ [(g 48, 24 * lenC)] ++ (rBEnd.rb g ++ s.blocks rBEnd), ∀ {a}, InRange x.1 x.2 a →
      st2.data.dmem.get? a = st1.data.dmem.get? a := fun x hx {a} ha => hso _ fun h => by
    have hxa := (inRange_iff (hnb1 x hx).2.1).mp ha
    obtain ⟨i, hi, rfl⟩ := addr_of_range hxa.1 hxa.2
    rcases hW h with ⟨hmn, -, -⟩ | h
    · exact NewBlk.not_mine (S := S) (hnb1 x hx) hi hmn
    · exact NewBlk.not_stack hpre (hnb1 x hx) hi (rtPre_callee_scratch (pre_rt hpre) hSk hrsp h).2.1
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsav.2
  have hsafe : ∀ a, (InRange (reg st1.data .rdi) 200 a ∨
      InRange (Statement.stackOf st1.data verifierKeccakFStack) verifierKeccakFStack a) → Safe σ a := fun a h => by
    rcases hW h with ⟨hmn, h3, h4⟩ | h
    · exact ⟨hmn.not_own hrt1, (frame_byte hpre hS (a := a) (by omega) (by omega)).2.2⟩
    · exact safe_stack hpre hrt1 (rtPre_callee_scratch (pre_rt hpre) hSk hrsp h).2.1
  have hF2 : GFacts rt σ0 m0 0 rBEnd [(g 48, 24 * lenC)] g st2.data :=
    ⟨⟨hdf2, hP1, σ, s, RtOk.write hrt1 hso hk2
        (holeKept_of_entry_rt hso hk0 fun a h => (hW h).elim (fun h => ⟨h.1.1, h.1.not_own0⟩)
        fun h => rtPre_stack_ok (pre_rt hpre) (rtPre_callee_scratch (pre_rt hpre) hSk hrsp h).2.1) hsafe,
      hperm1, fun x hx => (hnb1 x hx).kept hk2,
      hat1.move (fun p ⟨x, hx, hxp⟩ => hblk x (List.mem_append_right _ (List.mem_append_right _ hx)) hxp)
        fun q hq => hkeep (hrec2 q hq) (by revert hq; decide +revert)⟩, hpad1⟩
  have hg'lo : ∀ j < 101, g' j = g j := fun j hj => by
    have h := List.all_eq_true.mp kRes_find.2 j (List.mem_range.mpr hj)
    simp only [beq_iff_eq] at h
    simp only [hg', gC, List.find?_nil, h]
    rfl
  have hg48 : g' 48 = g 48 := hg'lo 48 (by omega)
  have hlanes : ∀ i (h : i < zeroLanes.length), g' (101 + i) = zeroLanes[i] := fun i hi => by
    have hi' : i < 25 := by rw [zeroLanes_bytes.1] at hi; exact hi
    have hf := List.all_eq_true.mp kRes_find.1 i (List.mem_range.mpr hi')
    simp only [beq_iff_eq] at hf
    simp only [hg', gC, List.find?_nil, hf]
    apply word_of_bytes
    intro t ht
    rw [Env.base_eq hb0, addr_add]
    rw [hst0, lanesOf_zero, keccakF_zero, hrdi] at hby2
    have hb := List.all_eq_true.mp (List.all_eq_true.mp zeroLanes_bytes.2.2 i (List.mem_range.mpr hi')) t
      (List.mem_range.mpr ht)
    simp only [beq_iff_eq] at hb
    have := hby2 (8 * i + t) (by rw [zeroLanes_bytes.2.1]; omega)
    rw [off, addr_add, show 1416 + (8 * i + t) = 1416 + 8 * i + t by omega] at this
    rw [this, ← List.getElem?_eq_getElem, hb, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  refine ⟨⟨hso.mono fun a h => ?_, fun a h => .inl (callee_out hpre hSk hrsp h).1,
      fun r b n hb i hi h => rc_miss hpre hSk hA hA0 cL_labs.1 cutG_take10 cL_labs.2.1 hrt1 hrsp hk1
        (fun x hx => hperm1.mem_iff.mpr (List.mem_append_left _ hx)) hnb1
        (cutG_born (fun h => absurd h (by decide)) fun x hx => by
          simp only [blksAt, List.map_cons, List.map_nil, List.mem_singleton] at hx
          subst hx
          simp) r b n hb i hi (.inr (.inl h)), Kept.toRel hk2, hsav.1⟩,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    alignedG_ok hpre hS std0_cutG cutG_take10 (show g' 17 = _ from (hg'lo 17 (by omega)).trans h17)
      (show g' 46 = _ from (hg'lo 46 (by omega)).trans (g46_label hA cL_labs.1 cutG_take10)),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) cL_cov h)) (fun h => .inr (.inl h)),
    ⟨?_, ?_, ?_, ?_, hlanes⟩⟩
  · -- the call's ranges: the state, its stack
    rcases h with h | h
    · rw [hrdi, inRange_iff (by rw [hoff (by omega)]; omega), hoff (by omega)] at h
      exact .inl ⟨(0, 1416, 1616), List.mem_singleton_self _, _, _, hb0, by dsimp only; omega,
        by dsimp only; omega⟩
    · exact .inr (.inl h)
  · rw [hg48]
    exact hF2.regh fun j hj => hg'lo j (by omega)
  · rw [hg48]
    exact fun j hj => (hblk (g 48, 24 * lenC) (by simp)
      (inRange_add (by rw [List.length_replicate] at hj; omega))).trans (hzero1 j hj)
  · show Same _ _ _ _ 8 ∧ Same _ _ _ _ 8 ∧ UsizeAt _ _ keccakColumnsRs.length
    refine ⟨same_keep hcap1 (hkeep (o := 384) (n := 8) (by omega) (by omega))
        (hkeep (o := 1832) (n := 8) (by omega) (by omega)),
      same_keep hptr1 (hkeep (o := 376) (n := 8) (by omega) (by omega))
        (hkeep (o := 1840) (n := 8) (by omega) (by omega)), ?_⟩
    rw [show keccakColumnsRs.length = lenC from lenB_eq]
    exact UsizeAt.move hlen1 (hkeep (o := 1848) (n := 8) (by omega) (by omega))
  · exact same_keep hfl1 (hkeep (o := 88) (n := 48) (by omega) (by omega))
      (hkeep (o := 1880) (n := 48) (by omega) (by omega))

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
