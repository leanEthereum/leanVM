module

public import ProverAsm.Bus.X64.LayoutTables.Memory.TailDrop
public import ProverAsm.Bus.X64.LayoutTables.Memory.Counted
public import ProverAsm.Bus.X64.LayoutTables.Memory.Args

/-!
# Drops before the rows

A method that frees blocks before it appends its rows owns blocks outside its records (`Own`): `own_call` a call that
frees some of them, `own_drop` for `drop_glue::<[Form]>`, `own_free` for `free`. `at_give`: the method's state once the
blocks `bs` that it was passed are its own to free, the entry's state then `give σ0 bs`; `consts_give`: the read-only
data at that state.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Arith (LabOk)
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)

set_option Elab.async false

@[expose] public section

/-- **Blocks that the method owns**: `Bl` new and live besides the entry's, the ghosts' facts `P`, the memory's `X`. -/
def Own [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (P : (Nat → BitVec 64) → Prop)
    (Bl : List (BitVec 64 × Nat)) (X : MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ P g ∧ ∃ σ, RtOk rt σ0 m0 σ d ∧ σ.live.Perm (Bl ++ σ0.live) ∧
    (∀ x ∈ Bl, NewBlk σ0 m0 σ d x.1 x.2) ∧ X d

/-- `Disjoint` with its first region cut short. -/
theorem disj_shrink {p : BitVec 64} {n n' : Nat} {L : List (BitVec 64 × Nat)}
    (h : Statement.TranscriptTier.Disjoint ((p, n) :: L)) (hn : n' ≤ n) :
    Statement.TranscriptTier.Disjoint ((p, n') :: L) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := List.pairwise_cons.mp h2
  refine ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_, h4⟩⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · have := h1 _ (List.mem_cons_self ..)
    unfold NoWrap at this ⊢
    simp only at this ⊢
    omega
  · exact h1 r (List.mem_cons_of_mem _ hr)
  · exact Tables.apart_sub (h3 y hy) hn

/-- A slice of forms at the start of a block that a change of memory keeps, with the forms' trees. -/
theorem slice_move {d d' : DataMem} {p : BitVec 64} {fs : List FormRs} {ns : List (Option Node)}
    (h : FormSliceAt d p fs ns) {L : List (BitVec 64 × Nat)} (hag : Agree d d' L) {n : Nat} (hx : (p, n) ∈ L)
    (hn : 24 * fs.length ≤ n) (hns : ∀ x ∈ ns.flatMap formBlocks, x ∈ L) : FormSliceAt d' p fs ns :=
  ⟨h.1, fun i hi hi' => (h.2 i hi hi').move (fun j hj => hag _ ⟨_, hx, by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_add (by show 24 * i + j < n; omega)⟩)
    (hag.mono fun x hx => hns x (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hx⟩))⟩

/-- The heights of a slice of forms at the start of a block that a change of memory keeps. -/
theorem heights_move {d d' : DataMem} {p : BitVec 64} {l H : Nat} (h : HeightsAt d p l H)
    {L : List (BitVec 64 × Nat)} (hag : Agree d d' L) {n : Nat} (hx : (p, n) ∈ L) (hn : 24 * l ≤ n) :
    HeightsAt d' p l H := fun i hi => by
  obtain ⟨v, hv, hle⟩ := h i hi
  exact ⟨v, UsizeAt.move hv fun j hj => hag _ ⟨_, hx, by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_add (by show 24 * i + 8 + j < n; omega)⟩, hle⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N : Nat} {σ0 : RtState} {m0 : MachineData}
  {Bl Bl' : List (BitVec 64 × Nat)} {X X' : MachineData → Prop} {P : (Nat → BitVec 64) → Prop}

/-- **A call that frees the blocks `gn`**, from a cut `A` whose regions are the function's to read to `B`: the leaf
before it writes the frame alone; the method then owns `Bl'`. -/
theorem own_call {l : Label} (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {A B : Cut2} (hAl : A.rs.length ≤ N)
    (hAb : A.born = []) {p : Nat} (hBp : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {gn : List (BitVec 64 × Nat)} {X1 : MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k F S σ0 m0 A (Own rt σ0 m0 P Bl X) g st) (hstd : RegsOk F N σ0 S m0 A g)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hok : callOk2 [] [] [] A B p Sy [(0, 0, F)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hBl : Bl.Perm (gn ++ Bl'))
    (hX1 : X st.data → Agree st.data.dmem st1.data.dmem Bl → X1 st1.data)
    (hspec : ∀ σ, (∀ x ∈ Bl, x ∈ σ.live ∧ NewBlk σ0 m0 σ st1.data x.1 x.2) →
      (Bl.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) → RtOk rt σ0 m0 σ st1.data → RtPre rt Sr σ st1.data →
      KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem → rspOf st1.data = frB F m0 → st1.data.df = false →
      X1 st1.data → Spec (Kraken.label! l) (fun m => m = st1.data) (FreeQ rt Sr σ gn))
    (hX' : ∀ d2 : MachineData, X1 st1.data → Agree st1.data.dmem d2.dmem Bl' →
      Same st1.data.dmem d2.dmem (frB F m0) (frB F m0) (F + 8) → X' d2)
    (hg : ∀ d2, gC [] [] [] (A.envAt k g st.data) d2 = g := by exact fun _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtF k F S σ0 m0 B (Own rt σ0 m0 P Bl' X') g' st2) st1 := by
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hs1 : SameOutside st.data.dmem st1.data.dmem (InFr F m0) :=
    (hm.sameOutside_within hA.wf (callOk2_within hok)).mono fun a ha => inLim_fr hC hb0 ha
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = frB F m0 := (hm.regs .rsp _ hrsp).trans ((hstd.ptr 0).trans (BitVec.add_zero _))
  obtain ⟨hdf0, hP, σ, hrt0, hlv0, hnb0, hX⟩ := hA.p
  have hagB : Agree st.data.dmem st1.data.dmem Bl := fun p hp => hs1 p fun hf => by
    obtain ⟨j, hj, rfl⟩ := fr_cases hC hf
    exact frame_not_new hC hnb0 hj hp
  have hrt : RtOk rt σ0 m0 σ st1.data := by
    refine hrt0.frame hs1 hk1 (holeKept_of_match hm hA.wf rfl) (fun a ha => ?_) fun l hl i hi hf => ?_
    · obtain ⟨j, hj, rfl⟩ := fr_cases hC ha
      exact frame_not_own hC hrt0 (frame_in hC hj).1 (frame_in hC hj).2
    · obtain ⟨j, hj, he⟩ := fr_cases hC hf
      exact frame_not_got hC hj hl hi he.symm
  have hdf : st1.data.df = false := hm.df.trans hdf0
  have hX1 := hX1 hX hagB
  have hlv : ∀ x ∈ Bl, x ∈ σ.live := fun x hx => hlv0.mem_iff.mpr (List.mem_append_left _ hx)
  have hnb : ∀ x ∈ Bl, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx =>
    ⟨(hrt.rtAt.2.1.2.2 x (hlv x hx)).1, (hnb0 x hx).2.1, (hnb0 x hx).2.2⟩
  have hpw := Tables.live_pairwise hrt hlv0
  have hgB : ∀ x ∈ gn, x ∈ Bl := fun x hx => hBl.mem_iff.mpr (List.mem_append_left _ hx)
  have hKB : ∀ x ∈ Bl', x ∈ Bl := fun x hx => hBl.mem_iff.mpr (List.mem_append_right _ hx)
  have hnbg : ∀ x ∈ gn, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => hnb x (hgB x hx)
  have hnbK : ∀ x ∈ Bl', NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => hnb x (hKB x hx)
  have hpw' : (gn ++ Bl').Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
    (hBl.pairwise_iff fun {_ _} h => Tables.apart_symm h).mp hpw
  have hgK : ∀ {p}, InRegions gn p → ¬InRegions Bl' p := fun ⟨x, hx, hxa⟩ ⟨y, hy, hya⟩ =>
    Tables.apart_ne ((List.pairwise_append.mp hpw').2.2 x hx y hy) (hnbg x hx).2.1 (hnbK y hy).2.1 hxa hya
  refine Eventually.mono (At2.call hA hm hpc (hspec σ (fun x hx => ⟨hlv x hx, hnb x hx⟩) hpw hrt
    (callee_rtPre_rt hC hSr hrsp1 hk0 hrt) hk0 hrsp1 hdf hX1) rfl rfl
    (σ := []) (res := []) (resM := []) (p := p) (lim := [(0, 0, F)]) (clim := []) (cp := []) (H' := Hp σ0 m0)
    (P' := Own rt σ0 m0 P Bl' X') hok
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRegions gn a ∨ (st1.data.dmem.get? a).isNone) ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨σ', hpost, hlive, hdf2, hhk⟩
  -- a byte that the call leaves alone
  have keep : ∀ p, ¬σ.own p → ¬scratch st1.data Sr p → ¬InRegions gn p → (st1.data.dmem.get? p).isSome →
      st2.data.dmem.get? p = st1.data.dmem.get? p := fun p h1 h2 h3 h4 => hpost.frame p fun h => by
    rcases h with h | h | h | h
    exacts [h1 h, h2 h, h3 h, by rw [Option.isNone_iff_eq_none.mp h] at h4; cases h4]
  have hagK : Agree st1.data.dmem st2.data.dmem Bl' := fun p hp => by
    obtain ⟨-, h1, h2, h3⟩ := newBlk_byte hC hnbK hp
    exact keep p h1 (fun h => h2 (callee_out hC hSr hrsp1 h).2.2) (fun h => hgK h hp) h3
  have hfrm : Same st1.data.dmem st2.data.dmem (frB F m0) (frB F m0) (F + 8) := fun j hj =>
    keep _ (frame_not_own hC hrt (frame_in hC hj).1 (frame_in hC hj).2) (frame_scratch hC hSr hrsp1 hj)
      (frame_not_new hC hnbg hj) (hk0.getRt (frame_byte hC hj).2.1 (frame_byte hC hj).1)
  have hrt2 : RtOk rt σ0 m0 σ' st2.data := by
    refine ⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hhk, hpost.threads.1.trans hrt.threads.1,
      hpost.threads.2.trans hrt.threads.2⟩
    rcases hpost.owns a h with h' | h' | h'
    · exact hrt.own a h'
    · exact hk0.isNoneRt h'
    · exact (newBlk_byte hC hnbg h').1
  have hl2 : σ'.live.Perm (Bl' ++ σ0.live) := List.perm_iff_count.mpr fun a => by
    have h1 := hlive.count_eq a
    have h2 := hlv0.count_eq a
    have h3 := hBl.count_eq a
    simp only [List.count_append] at h1 h2 h3 ⊢
    omega
  refine ⟨CallEff.of_rt_free hpost hk0 hrt.own (fun _ h => .inl (.inl h))
      (fun a h => .inl (callee_out hC hSr hrsp1 h).1) (fun a h => (newBlk_byte hC hnbg h).1)
      (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) (fun r b n hr i hi h => ?_),
    nofun, fresh2_none hBp, (by rw [hBal]; nofun), (by rw [hBb]; nofun),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) hcv h))
      (fun h => .inr (.inl h)), hdf2, by rw [hg]; exact hP, σ', hrt2, hl2, fun x hx => ?_, hX' st2.data hX1 hagK hfrm⟩
  · rcases region_cases hstd (blkIn_none hAl hAb (L := [])) hr hi with ⟨-, rfl, hj⟩ | hmn | hn
    · rcases h with h | h | h
      exacts [frame_not_own hC hrt (frame_in hC hj).1 (frame_in hC hj).2 h, frame_scratch hC hSr hrsp1 hj h,
        frame_not_new hC hnbg hj h]
    · rcases h with h | h | h
      exacts [mine_not_own hrt hmn h, hmn.2.2.1 (callee_out hC hSr hrsp1 h).2.2, mine_not_new hnbg hmn h]
    · exact not_inRegions_nil hn
  · have hxl : x ∈ σ'.live := hl2.mem_iff.mpr (List.mem_append_left _ hx)
    exact ⟨(hrt2.rtAt.2.1.2.2 x hxl).1, (hnbK x hx).2.1, fun i hi =>
      ⟨((hnbK x hx).2.2 i hi).1, hrt2.rtAt.2.1.1 x hxl i hi⟩⟩

/-- **`drop_glue::<[Form]>(p, n)`** on a slice in a block that the method owns: the forms `fs`, their trees `ns`; the
method then owns `Bl'`. -/
theorem own_drop (hdrop : DropFormsSpec rt Sr) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {A B : Cut2}
    (hAl : A.rs.length ≤ N) (hAb : A.born = []) {q : Nat} (hBp : B.rs.length ≤ q) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k F S σ0 m0 A (Own rt σ0 m0 P Bl X) g st) (hstd : RegsOk F N σ0 S m0 A g)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call dropFormsLabel B.i))
    (hok : callOk2 [] [] [] A B q Sy [(0, 0, F)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {fs : List FormRs} {ns : List (Option Node)} {p : BitVec 64}
    (hBl : Bl.Perm (ns.flatMap formBlocks ++ Bl')) (hn : 0 < fs.length) (hp : SliceIn F m0 Bl' p (24 * fs.length))
    (hrdi : reg st1.data .rdi = p) (hrsi : (reg st1.data .rsi).toNat = fs.length) {Xr : MachineData → Prop}
    (hX1 : X st.data → Agree st.data.dmem st1.data.dmem Bl → FormSliceAt st1.data.dmem p fs ns ∧ Xr st1.data)
    (hX' : ∀ d2 : MachineData, Xr st1.data → Agree st1.data.dmem d2.dmem Bl' →
      Same st1.data.dmem d2.dmem (frB F m0) (frB F m0) (F + 8) → X' d2)
    (hg : ∀ d2, gC [] [] [] (A.envAt k g st.data) d2 = g := by exact fun _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtF k F S σ0 m0 B (Own rt σ0 m0 P Bl' X') g' st2) st1 :=
  own_call hC hSr hAl hAb hBp hBal hBb hA hstd hm hpc hok hcv hrsp hBl
    (X1 := fun d => FormSliceAt d.dmem p fs ns ∧ Xr d) hX1
    (fun σ hl hpw hrt _ hk0 hrsp1 hdf hX m hm' => by
      subst hm'
      exact hdrop σ fs ns _ (drop_pre hC hSr hrsp1 hk0 hrt hdf (Bl := Bl')
        (fun x hx => hl x (hBl.mem_iff.mpr hx)) ((hBl.pairwise_iff fun {_ _} h => Tables.apart_symm h).mp hpw) hX.1 hn
        hp hrdi hrsi))
    (fun d2 hX => hX' d2 hX.2) hg

/-- **`free(p)`**, `p` the block `x` that the method owns; it then owns `Bl'`. -/
theorem own_free (hfree : FreeSpec rt Sr) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {A B : Cut2}
    (hAl : A.rs.length ≤ N) (hAb : A.born = []) {q : Nat} (hBp : B.rs.length ≤ q) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k F S σ0 m0 A (Own rt σ0 m0 P Bl X) g st) (hstd : RegsOk F N σ0 S m0 A g)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i))
    (hok : callOk2 [] [] [] A B q Sy [(0, 0, F)] [] [] = true)
    (hcv : (A.dirty ++ [(0, 0, F)] ++ []).all (covered [] (exOf [] []) A B) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {x : BitVec 64 × Nat} (hBl : Bl.Perm ([x] ++ Bl'))
    (hrdi : reg st1.data .rdi = x.1) {Xr : MachineData → Prop}
    (hX1 : X st.data → Agree st.data.dmem st1.data.dmem Bl → Xr st1.data)
    (hX' : ∀ d2 : MachineData, Xr st1.data → Agree st1.data.dmem d2.dmem Bl' →
      Same st1.data.dmem d2.dmem (frB F m0) (frB F m0) (F + 8) → X' d2)
    (hg : ∀ d2, gC [] [] [] (A.envAt k g st.data) d2 = g := by exact fun _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtF k F S σ0 m0 B (Own rt σ0 m0 P Bl' X') g' st2) st1 := by
  refine own_call hC hSr hAl hAb hBp hBal hBb hA hstd hm hpc hok hcv hrsp hBl hX1
    (fun σ hl hpw hrt hR hk0 hrsp1 hdf _ m hm' => ?_) hX' hg
  subst hm'
  obtain ⟨hlx, hnb⟩ := hl x (hBl.mem_iff.mpr (List.mem_append_left _ (List.mem_singleton_self _)))
  have hr : (reg st1.data .rdi, x.2) = x := by rw [hrdi]
  refine Eventually.mono (hfree σ x.2 _ ⟨freePre_live hR (by show (reg st1.data .rdi, x.2) ∈ _; rw [hr]; exact hlx)
    fun i hi h => ?_, hdf⟩) fun st2 ⟨h1, h2, ⟨σ', hpost⟩, hdf2⟩ => ⟨h1, h2, ?_⟩
  · have h' : scratchRet st1.data Sr (x.1 + BitVec.ofNat 64 i) := by rw [← hrdi]; exact h
    exact newBlk_not_stack hC hnb hi (callee_stack hC hSr hrsp1 h').1
  · obtain ⟨hpost, hhk⟩ := hpost
    rw [hrdi] at hpost
    rcases hpost with ⟨h0, -⟩ | ⟨-, hpost, hl2⟩
    · exact absurd h0 (hrt.rtAt.2.1.2.2 x hlx).2.2.1
    · refine ⟨σ', RtPostFree.mono_rt hpost fun a h => ⟨x, List.mem_singleton_self _, h⟩, ?_, hdf2, hhk⟩
      rw [hl2]
      exact List.perm_cons_erase hlx

/-! ## Blocks passed to the method, now its own -/

variable {bs : List (BitVec 64 × Nat)}

omit [Host] in
/-- The runtime's state, seen from the entry's state with `bs` given to it. -/
theorem rtOk_give [Kraken.Labels] {σ : RtState} {d : MachineData} (h : RtOk rt σ0 m0 σ d) :
    RtOk rt (give σ0 bs) m0 σ d :=
  ⟨h.rtAt, fun a ha => (h.own a ha).imp_left .inl, h.hole, h.threads⟩

/-- **A cut whose regions are the function's to read, `bs` given to the runtime.** -/
theorem at_give (hC : Ctx F S [] (give σ0 bs) m0) {c : Cut2} (hcl : c.rs.length ≤ N) (hcb : c.born = [])
    {P0 P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k F S σ0 m0 c P0 g st) (hstd : RegsOk F N (give σ0 bs) S m0 c g) (hP : P' g st.data) :
    AtF k F S (give σ0 bs) m0 c P' g st := by
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept.mono_rt fun _ h => .inl h, hA.frame.mono fun a h => ?_,
    fun r b n hr _ i hi ho => ?_, (fun r hr => by rw [hcb] at hr; cases hr), hP⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (h.imp_left .inl))
    · exact .inr (.inr (.inl (h.imp_left .inl)))
    · exact .inr (.inr (.inr h))
  · rcases region_cases (k := k) (d := st.data) hstd (blkIn_none hcl hcb (L := [])) hr hi with ⟨-, rfl, hj⟩ | hmn | hn
    · exact (frame_ok hC (frame_in hC hj).1 (frame_in hC hj).2).2.2 ho
    · exact hmn.not_out hC ho
    · exact not_inRegions_nil hn

omit [Host] in
/-- **The read-only data, `bs` given to the runtime**: the constants and the tables are apart from `bs`. -/
theorem consts_give [Kraken.Labels] {areas : List (BitVec 64 × Nat)} (hc : FlushesConstsAt σ0 S areas m0)
    (hbs : ∀ x ∈ bs, x ∈ areas ∧ NoWrap x.1 x.2) : FlushesConstsAt (give σ0 bs) S areas m0 := by
  refine ⟨fun c hc' => ?_, fun ts hts => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hc.1 c hc'
    refine ⟨h1, h2, h3, fun i hi ho => ho.elim (h4 i hi) fun ⟨x, hx, hin⟩ => ?_⟩
    exact Tables.apart_ne (x := (_, 24)) (y := x) (h3 x (hbs x hx).1) h2.1 (hbs x hx).2 (inRange_add hi) hin
  · obtain ⟨h1, h2, h3⟩ := hc.2 ts hts
    refine ⟨h1, h2, fun t ht i hi ho => ho.elim (h3 t ht i hi) fun ⟨x, hx, hin⟩ => ?_⟩
    exact Tables.apart_ne (x := x) (y := (_, t.2.length)) (h2 x (hbs x hx).1 t ht) (hbs x hx).2 (h1 t ht).2.2.1 hin
      (inRange_add hi)

end

end

end ProverAsm.Bus.X64.LayoutTables.Memory
