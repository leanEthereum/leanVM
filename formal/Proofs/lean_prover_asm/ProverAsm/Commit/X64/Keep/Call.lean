module

public import ProverAsm.Runtime.Hole
public import ProverAsm.Commit.X64.Keep.Inv
public import Elf.X64.Sym.Cfg.Rt

/-!
# `commit_keeping`'s calls into the runtime, once for all its cuts

The steps from a cut of the fragment (entered from `m0` with `fsz = 8`, region 0 the frame) through a walk to a
call share their arguments:

- `rsp_frag`, `reg_frame`: RSP and a frame address a walk's register holds, from its symbolic value;
- `keepF_region`: a byte of a cut's regions up to `cM` (`rsF`, `labsF`) is one of the start's (`keepRegions`);
- `RtK.walk`: a walk that writes only frame bytes keeps the runtime along the fragment;
- `FragSame`, `fragSame_cut`, `fragSame_leaf`: the fragment's memory differs from the start's only in the
  frame's slots it writes, what code that dispatches may write and what was not data memory;
- `rodata_same`, `tablesAt_leaf`: the message, the tables, the vtables and the round constants keep their bytes,
  so a callee finds its tables (`TablesAt`) at a call;
- `regions_slot`: a frame slot and some of the start's read-only regions are a callee's `Regions`;
- `call_eff`: a call into the runtime entered at the frame's base, whose gift lies in the callee's ranges of the
  frame, is a `CallEff` (`CallEff.of_rtpost_in`) with the fragment's outer memory `OutK`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 LeanVM.Parameters

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- Region 0's base: the frame's. -/
theorem base0 (hA : At2 k m0 8 Out H A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8)) (d : MachineData) :
    (A.envAt k g d).base 0 = Fragment.fragBase m0 := by
  show (((A.envAt k g d).regions[0]?).map (·.1)).getD 0 = _
  rw [Fragment.region0 hA hrs d]
  rfl

/-- **RSP at a walk's leaf** whose symbolic RSP is region 0's base: the frame's base. -/
theorem rsp_frag (hA : At2 k m0 8 Out H A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8))
    (hm : Match (A.envAt k g st.data) S' st1.data) (hr : S'.reg .rsp = some (.ptr 0 0)) :
    rspOf st1.data = Fragment.fragBase m0 := by
  have := hm.regs _ _ hr
  simp only [Sym.eval] at this
  rw [base0 hA hrs] at this
  exact this.trans (BitVec.add_zero _)

/-- **A frame address at a walk's leaf**: a register at offset `o + 8` of region 0 is `o` above the start's
RSP. -/
theorem reg_frame (hA : At2 k m0 8 Out H A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8))
    (hm : Match (A.envAt k g st.data) S' st1.data) {r : Reg64} {j : Int} (hr : S'.reg r = some (.ptr 0 j))
    {o : Nat} (hj : j = ((o + 8 : Nat) : Int)) : reg st1.data r = frameAt m0 o := by
  have := hm.regs _ _ hr
  simp only [Sym.eval] at this
  rw [base0 hA hrs, hj, BitVec.ofInt_natCast] at this
  exact this.trans ((Fragment.fragBase_add m0 (Nat.le_add_left 8 o)).trans (by rw [Nat.add_sub_cancel]; rfl))

/-- **The fragment's memory** `d`: as at the start but in the frame's slots it writes (`SlotW`), what code that
dispatches may write, and what was not data memory. -/
def FragSame (S : Nat) (σ0 : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (m0 d : MachineData) :
    Prop :=
  SameOutside m0.dmem d.dmem fun a => SlotW m0 a ∨ DispatchMem S σ0 pool wp T sc m0 a ∨ Unm m0 a

/-- **At a cut** whose dirty ranges are frame slots, no heap part. -/
theorem fragSame_cut (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) A P g st)
    (hrs : A.rs[0]? = some (17, 2888 + 8)) (hd : InSlots A.dirty = true) :
    FragSame S σ0 pool wp T sc m0 st.data :=
  hA.frame.mono fun a ha => by
    rcases ha with ha | ha | ha | ha
    · exact .inl (slotW_of_inLim h.2.2.1.1 h.2.2.1.2.1 (Fragment.region0 hA hrs st.data) hd ha)
    · exact ha.elim
    · exact .inr (.inl ha.1)
    · exact .inr (.inr ha)

/-- **At a walk's leaf** from such a cut, the walk writing only frame slots. -/
theorem fragSame_leaf (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) A P g st)
    (hrs : A.rs[0]? = some (17, 2888 + 8)) (hd : InSlots A.dirty = true)
    (hm : Match (A.envAt k g st.data) S' st1.data) {lim : List (Nat × Nat × Nat)} (hl : InSlots lim = true)
    (hw : writesWithin S' lim = true) : FragSame S σ0 pool wp T sc m0 st1.data :=
  ((fragSame_cut h hA hrs hd).trans (hm.sameOutside_within hA.wf hw)).mono fun _ ha =>
    ha.elim id fun ha => .inl (slotW_of_inLim h.2.2.1.1 h.2.2.1.2.1 (Fragment.region0 hA hrs st.data) hl ha)

/-- **The message, the tables, the vtables and the round constants keep their bytes** along the fragment. -/
theorem rodata_same (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {d : MachineData} (hf : FragSame S σ0 pool wp T sc m0 d) {r : BitVec 64 × Nat}
    (hr : r = (proveCommitLoc.msg m0, 8 * msg.length) ∨ r ∈ roK ∨ r ∈ inK sc) {i : Nat} (hi : i < r.2)
    (hm : (m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome) :
    d.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i) := by
  have hstk : StackOk m0 S := h.2.2.2.1.1
  obtain ⟨-, -, hF, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, -⟩, -, -, -, hsp, -⟩ := id h
  have hrs : r ∈ rsK sc m0 msg := by
    rcases hr with rfl | hr | hr
    · exact rsK0_mem (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
    · exact rsK0_mem (roK_rs hr)
    · exact inK_mem hr
  obtain ⟨⟨hnw, hap⟩, hno, -⟩ := hreg r hrs
  have hin : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add (a := r.1) hi
  have hrsI : InRegions (rsK sc m0 msg ++ proveCommitLoc.frame m0) (r.1 + BitVec.ofNat 64 i) :=
    ⟨r, List.mem_append_left _ hrs, hin⟩
  have unm : ¬ (m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isNone := fun hw => by
    rw [Option.isNone_iff_eq_none.mp hw] at hm
    cases hm
  refine hf _ fun hw => ?_
  rcases hw with hw | hw | hw
  · exact slotW_not h hS hr hin hw
  · rcases hw with hw | hw | hw | hw | hw
    · -- the stack below RSP is apart from the region
      have hsub := Fragment.sub_toNat hstk.1
      have hl := (rspOf m0).isLt
      have hS0 := hstk.1
      unfold scratch at hw
      rw [inRange_iff (by rw [hsub]; omega), hsub] at hw
      rw [inRange_iff hnw] at hin
      unfold Apart at hap
      rw [hsub] at hap
      omega
    · exact hno i hi hw
    · exact unm hw
    · exact (hF.reads (.inl hw)).2.2.2
        ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hrs)), hin⟩
    · rcases hw with ⟨j, hj, hw⟩ | hw | hw
      · refine hsp _ ?_ hrsI
        rcases hw with hw | hw
        · exact ⟨(scratchCell (sc.tbs j) sc.off, scratchCellBytes),
            List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, List.mem_cons_self⟩, hw⟩
        · exact ⟨lineBlock (sc.lines j), List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj,
            List.mem_cons_of_mem _ List.mem_cons_self⟩, hw⟩
      · exact hno i hi hw
      · exact unm hw
  · exact unm hw

omit [Host] in
/-- **The read-only data `CommitPre` names keeps its bytes** from the start `m0` to `d` (`roK`). -/
def RoKept [Kraken.Labels] (m0 d : MachineData) : Prop :=
  ∀ r ∈ roK, ∀ i < r.2, d.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i)

/-- The fragment's memory keeps the read-only data's bytes (`rodata_same`; data memory by `RodataSafe`). -/
theorem roKept_of (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {d : MachineData} (hf : FragSame S σ0 pool wp T sc m0 d) : RoKept m0 d := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hro, -, -⟩ := id h
  exact fun r hr i hi => rodata_same h hS hf (.inr (.inl hr)) hi ((hro r (roK_ro hr)).1 i hi)

omit [Host] in
/-- **The sink's environment**: the word at `296(%rsp)`, which holds the builder's address `1344(%rsp)` from
`standard` on (`builderW`). -/
def envTab (m0 : MachineData) : BitVec 64 × List UInt8 :=
  (frameAt m0 296, (List.range 8).map (byteOf (frameAt m0 1344)))

omit [Host] in
theorem envTab_length (m0 : MachineData) : (envTab m0).2.length = 8 := by simp [envTab]

/-- **The sink's environment at a cut** whose words hold the builder's address at `296` (`builderW`). -/
theorem envTab_cut (hA : At2 k m0 8 Out H A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8))
    (hw : builderW ∈ A.words) : BytesAt st.data.dmem (envTab m0).1 (envTab m0).2 := by
  intro i hi
  have hi8 : i < 8 := by rwa [envTab_length] at hi
  have hk := hA.m.known builderW hw i hi8
  have hb := base0 hA hrs st.data
  simp only [builderW, Sym.eval] at hk
  rw [hb] at hk
  have e1 : Fragment.fragBase m0 + BitVec.ofNat 64 (304 + i) = frameAt m0 296 + BitVec.ofNat 64 i := by
    rw [Fragment.fragBase_add m0 (by omega), show 304 + i - 8 = 296 + i by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    rfl
  have e2 : Fragment.fragBase m0 + BitVec.ofInt 64 (1352 : Int) = frameAt m0 1344 := by
    rw [show BitVec.ofInt 64 (1352 : Int) = BitVec.ofNat 64 1352 from rfl, Fragment.fragBase_add m0 (by omega)]
    rfl
  rw [e1, e2] at hk
  simp only [envTab, List.getElem_map, List.getElem_range]
  exact hk

/-- **A callee finds its tables** at a call from the fragment entered at the frame's base with `Sr + 8 ≤ S`
bytes: tables of `commitTables`, with the bytes they had at the start. -/
theorem tablesAt_leaf (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hf : FragSame S σ0 pool wp T sc m0 d) (hk : Kept m0.dmem d.dmem)
    (hd : rspOf d = Fragment.fragBase m0) {ts : List (Label × List UInt8)} (hts : ∀ t ∈ ts, t ∈ commitTables) :
    ProverAsm.Statement.TablesAt d Sr ts := by
  have hS8 : 8 ≤ S := by omega
  intro t ht
  obtain ⟨⟨hb, hal⟩, hmap, hnw, hap⟩ := h.2.2.2.2.2.2.1 t (hts t ht)
  have hr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ roK :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (hts t ht)))
  refine ⟨⟨fun i hi => ?_, hal⟩, fun i hi => hk _ (hmap i hi), hnw, ?_⟩
  · rw [rodata_same h hS8 hf (.inr (.inl hr)) hi (hmap i hi)]
    exact hb i hi
  · exact (OffStack.callee h.2.2.2.1.1 hSr hd ⟨hnw, hap⟩).2

/-- **A frame slot and read-only regions are a callee's `Regions`**: the slot `o` of `n` bytes of the frame and
regions of the start's tables and round constants, mapped at the start, for a callee entered at the frame's base
with `Sr + 8 ≤ S` bytes, at a runtime state `σ` that owns only what the start's owned or what was not data memory
then. -/
theorem regions_slot (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a) {d : MachineData}
    (hd : rspOf d = Fragment.fragBase m0) {o n : Nat} (hfr : (frameAt m0 o, n) ∈ proveCommitLoc.frame m0)
    (hn : 0 < n) (hon : o + n ≤ 2888) {rs : List (BitVec 64 × Nat)}
    (hrs : rs.Sublist roK)
    (hmap : ∀ r ∈ rs, Mapped m0.dmem r.1 r.2) (hpos : ∀ r ∈ rs, 0 < r.2) :
    Regions σ d Sr ((frameAt m0 o, n) :: rs) := by
  have hF := h.2.2.1
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hS8 : 8 ≤ S := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, hpw⟩, -, -, hap, -⟩ := id h
  have hsub : rs.Sublist (rsK sc m0 msg) := by
    refine List.Sublist.trans ?_ (rsK0_sub sc m0 msg)
    simp only [rsK0, roK, List.append_assoc] at hrs ⊢
    exact hrs.trans (List.sublist_append_right _ _)
  have hslot : ∀ x, InRange (frameAt m0 o) n x → Fragment.InFrag m0 2888 x := fun x hx => hF.inFrag_slot hon hx
  have hoff := hF.offStack hstk hSr hd hn hon
  refine ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun r hr => ?_, hpw.sublist hsub⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨hoff, fun i hi => hF.not_own hstk hS8 (X := fun _ => False) (fun _ h => h.elim)
        (fun a h => (hσ a h).elim .inl fun u => .inr (.inl u)) (hslot _ (Runtime.inRange_add hi)),
        GotApart.sub hF.gotApart hslot⟩
    · obtain ⟨hos, hno, hgot⟩ := hreg r (hsub.subset hr)
      refine ⟨hos.callee hstk hSr hd, fun i hi ho => (hσ _ ho).elim (hno i hi) fun u => ?_, hgot⟩
      have := hmap r hr i hi
      unfold Unm at u
      rw [Option.isNone_iff_eq_none.mp u] at this
      cases this
  · obtain ⟨hos, -, -⟩ := hreg r (hsub.subset hr)
    exact Fragment.apart_of_disjoint hn (hpos r hr) hoff.1 hos.1 fun p h1 h2 =>
      hap p ⟨_, hfr, h1⟩ ⟨_, hsub.subset hr, h2⟩

omit [Host] in
/-- A region's base is the environment's `base`. -/
theorem base_of_get {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hr : env.regions[r]? = some (b, n)) :
    env.base r = b := by
  show ((env.regions[r]?).map (·.1)).getD 0 = b
  rw [hr]
  rfl

/-- **A byte of the regions up to `cM`** (the frame, `TOPOLOGY`, the GOT slots of `malloc`, `free`, `memcpy`) is
one of the start's (`keepRegions`). -/
theorem keepF_region (hA : At2 k m0 8 Out H A P g st) (hrs : A.rs = rsF) (hl : A.labels = labsF) {r : Nat}
    {b : BitVec 64} {n : Nat} (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    InRegions (keepRegions m0) (b + BitVec.ofNat 64 i) := by
  have hnw := hA.wf.noWrap r b n hr
  have hlab : ∀ l j, labsF.lookup l = some j → (A.envAt k g st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j h => hA.m.labels l j (by show A.labels.lookup l = some j; rw [hl]; exact h)
  have hb := base_of_get hr
  have hr' := hr
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hrs] at hr'
  have key : (b, n) ∈ keepRegions m0 := by
    match r, hr' with
    | 0, hr' =>
      cases hr'
      rw [← hb, base0 hA (by rw [hrs]; rfl)]
      exact List.mem_cons_self
    | 1, hr' =>
      cases hr'
      rw [← hb, hlab ProverAsm.Runtime.topologyLabel 1 rfl]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    | 2, hr' =>
      cases hr'
      rw [← hb, hlab (gotLabel "malloc") 2 rfl]
      simp [keepRegions, gotAddr]
    | 3, hr' =>
      cases hr'
      rw [← hb, hlab (gotLabel "free") 3 rfl]
      simp [keepRegions, gotAddr]
    | 4, hr' =>
      cases hr'
      rw [← hb, hlab (gotLabel "memcpy") 4 rfl]
      simp [keepRegions, gotAddr]
    | _ + 5, hr' => cases hr'
  exact ⟨(b, n), key, Runtime.inRange_add hi⟩

/-- **A walk that writes only frame bytes keeps the runtime along the fragment.** -/
theorem RtK.walk (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hrs : A.rs[0]? = some (17, 2888 + 8)) {σ : RtState}
    (hrt : RtK rt σ0 T pool wp cell sc m0 σ st.data) (hm : Match (A.envAt k g st.data) S' st1.data)
    {lim : List (Nat × Nat × Nat)} (hlim : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 2888 + 8)) = true)
    (hsl : InSlots lim = true) (hw : writesWithin S' lim = true) : RtK rt σ0 T pool wp cell sc m0 σ st1.data := by
  have hF := h.2.2.1
  refine hrt.frame (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw)
    (HoleKept.of_sameOutside (hm.sameOutside_within hA.wf hw) fun a ha => hA.kept _ (inFrag_isSome h hS
      (Fragment.inFrag_of_inLim (Fragment.region0 hA hrs st.data) hF.noWrap hlim ha))) (fun a ha => ?_) fun a ha _ =>
    not_poolReads h (by omega) hrt (.inr (.inr (slotW_of_inLim hF.1 hF.2.1 (Fragment.region0 hA hrs st.data) hsl ha)))
  have hf := Fragment.inFrag_of_inLim (Fragment.region0 hA hrs st.data) hF.noWrap hlim ha
  exact ⟨hF.not_own h.2.2.2.1.1 hS (X := fun _ => False) (fun _ h => h.elim)
      (fun a h => (hrt.2.2.2.1 a h).elim .inl fun u => .inr (.inl u)) hf,
    fun l hl i hi he => hF.gotApart l hl i hi (he ▸ hf)⟩

omit [Host] in
/-- A byte of a frame slot `(o, n)` of `slotsW` is one the fragment may write. -/
theorem slotW_frame {o n : Nat} (hs : (o, n) ∈ slotsW) {a : BitVec 64} (ha : InRange (frameAt m0 o) n a) :
    SlotW m0 a :=
  .inr ⟨(frameAt m0 o, n), by rw [slots_eq]; exact List.mem_map.mpr ⟨(o, n), hs, rfl⟩, ha⟩

/-- **A runtime call's writes miss the bytes the pool reads**: its `RtPost` footprint, entered at the frame's
base with `Sr + 8 ≤ S` bytes, its gift `G` in frame slots the fragment writes. -/
theorem call_notPool (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {d1 : MachineData} (hrt : RtK rt σ0 T pool wp cell sc m0 σ d1)
    (hrsp : rspOf d1 = Fragment.fragBase m0) {G : BitVec 64 → Prop} (hG : ∀ a, G a → SlotW m0 a) :
    ∀ a, (σ.own a ∨ scratch d1 Sr a ∨ G a ∨ (d1.dmem.get? a).isNone) → (d1.dmem.get? a).isSome →
      ¬ PoolReads pool wp T cell sc.tbs sc.off d1.dmem a := by
  intro a ha hm
  rcases ha with ho | hs | hg | hu
  · exact not_poolReads h (by omega) hrt (.inl ho)
  · exact not_poolReads h (by omega) hrt (.inr (.inl (Fragment.callee_scratch h.2.2.2.1.1 hSr hrsp hs).1))
  · exact not_poolReads h (by omega) hrt (.inr (.inr (hG a hg)))
  · rw [Option.isNone_iff_eq_none.mp hu] at hm
    cases hm

/-- **A call into the runtime from the fragment** entered at the frame's base with `Sr + 8 ≤ S` bytes, the
runtime at `σ` owning only what the start's owned or what was not data memory then, its gift `G` in the callee's
ranges `clim`: its `RtPost` is a `CallEff` with the fragment's outer memory. -/
theorem call_eff (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (hA : At2 k m0 8 (OutK S σ0 pool wp T sc m0) H A P g st)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      InRegions (keepRegions m0) (b + BitVec.ofNat 64 i))
    (hm : Match (A.envAt k g st.data) S' st1.data) (hrsp : rspOf st1.data = Fragment.fragBase m0)
    {σ σ' : RtState} (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a) {G : BitVec 64 → Prop}
    {clim : List (Nat × Nat × Nat)} (hG : ∀ a, G a → InLim (A.envAt k g st.data) clim a) {d2 : MachineData}
    (hpost : RtPost rt Sr σ σ' G st1.data d2) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (OutK S σ0 pool wp T sc m0) m0 B g' p clim
      (fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) st1.data d2 := by
  have hS8 : 8 ≤ S := by omega
  exact CallEff.of_rtpost_in hpost (hA.kept.trans (hm.kept_ro hA.wf))
    (fun a ha => (hσ a ha).imp_left (outK_own h hS8))
    (fun a ha => .inl (outK_below h hS8 (Fragment.callee_scratch h.2.2.2.1.1 hSr hrsp ha).1)) hG
    (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
    fun r b n hr i hi => by
      have hk := keep_callee h hSr hσ hrsp (hreg r b n hr i hi)
      exact fun hh => hh.elim hk.1 hk.2

end

end

end ProverAsm.Commit.X64.Keep
