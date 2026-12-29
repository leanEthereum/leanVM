module

public import ProverAsm.Bus.X64.LayoutTables.Clone.ChildCall
public import ProverAsm.Bus.X64.LayoutTables.Clone.Start
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Clone.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FieldEGlobal

/-!
# `clone_subtree`: an internal node's first child

At a positive height the first child's clone (`ie_step`, the contract at the height minus one), its
root a region (`ir_step`), the node's `malloc(640)` (`ia_step`) and its block (`im_step`). The copy so
far is the first child's clone `c`, the spare blocks `xs` (`PC`). Regions new at an edge are a block
of the copy (`fresh_block`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverX64V3Clmul.Verifier.FieldEGlobal

set_option Elab.async false

@[expose] public section

/-- The first child's clone `c` of the source's first child `e0`, at ghost 25 with its height (26)
and count (27), the height minus one (28); the spare blocks `xs g`. -/
def PC [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) (n : Node)
    (xs : (Nat → BitVec 64) → List (BitVec 64 × Nat)) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => d.df = false ∧ 0 < h ∧ (g 28).toNat = h - 1 ∧ (g 26).toNat = h - 1 ∧ ∃ e0 σ c,
    (edgesOf n)[0]? = some e0 ∧ (g 27).toNat = count e0 ∧ c.entries = e0.entries ∧ g 25 = c.addr ∧
    Built rt σ0 m0 σ d (h - 1) c (xs g)

/-- After `malloc(640)`: RAX (29) null, or the node's new block. -/
def Pim [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) (n : Node) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => (g 29 = 0 ∧ PC rt σ0 m0 h n (fun _ => []) g d) ∨
    (g 29 ≠ 0 ∧ PC rt σ0 m0 h n (fun g => [(g 29, 640)]) g d)

/-- At `ib`: the node's block. -/
def Pib [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (h : Nat) (n : Node) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => g 29 ≠ 0 ∧ PC rt σ0 m0 h n (fun g => [(g 29, 640)]) g d

/-- An internal node's block is 640 bytes. -/
theorem size_inner {d : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {n : Node}
    (hn : NodeAt d h par n) (hh : 0 < h) : Node.size (edgesOf n) = 640 := by
  obtain ⟨a, keys, es⟩ := n
  exact size_internal hn hh

/-- A cut's first five regions over ghosts that agree on their bases are another's. -/
theorem low_same {A B : Cut2} (hc : Std0 A = true) (hc' : Std0 B = true) {sz : Nat}
    (h4A : A.rs[4]? = some (4, sz)) (h4B : B.rs[4]? = some (4, sz)) {g g' : Nat → BitVec 64}
    (hg : ∀ j, j = 17 ∨ j = 5 ∨ j = 18 ∨ j = 19 ∨ j = 4 → g' j = g j) {r : Nat} (hr : r < 5) :
    (B.regions g')[r]? = (A.regions g)[r]? := by
  rw [Cut.regions_get, Cut.regions_get]
  rcases (by omega : r < 4 ∨ r = 4) with hr4 | rfl
  · rw [rs_get hc' hr4, rs_get hc hr4]
    match r, hr4 with
    | 0, _ => simp [rs0, hg 17 (by simp)]
    | 1, _ => simp [rs0, hg 5 (by simp)]
    | 2, _ => simp [rs0, hg 18 (by simp)]
    | 3, _ => simp [rs0, hg 19 (by simp)]
  · rw [h4A, h4B]
    simp [hg 4 (by simp)]

sym_walk wIe := run code jt cuts ie.i ie.S
sym_walk wIr := run code jt cuts ir.i ir.S
sym_walk wIa := run code jt cuts ia.i ia.S
sym_walk wIm := run code jt cuts im.i im.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {h : Nat}
  {par : Option (BitVec 64 × Nat)} {n : Node} {m0 : MachineData} {g : Nat → BitVec 64}
  {st : MachineState}

omit [Host] in
/-- **A region new at an edge, a new block's**: its bytes the runtime's at the entry or not data
memory then, apart from the regions below `5` and from those `hmid` says. -/
theorem fresh_block {B : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    {p : Nat} (hlen : B.rs.length = p + 1) (hborn : p ∈ B.born) {b : BitVec 64} {sz sz' : Nat}
    (hb : (B.regions g')[p]? = some (b, sz)) {σ : RtState} (hnb : NewBlk σ0 m0 σ d b sz')
    (hle : sz ≤ sz') (h0 : 0 < sz)
    (hlow : ∀ r2 < 5, ∀ b2 n2, (B.regions g')[r2]? = some (b2, n2) → 0 < n2 ∧ ∀ j < n2,
      (m0.dmem.get? (b2 + BitVec.ofNat 64 j)).isSome ∧ ¬σ0.own (b2 + BitVec.ofNat 64 j))
    (hmid : ∀ r2, 5 ≤ r2 → r2 < p → ∀ b2 n2, (B.regions g')[r2]? = some (b2, n2) →
      Apart b sz b2 n2) :
    Fresh2 m0 d (Out 192 [] σ0 S m0) B g' p :=
  fresh2_new hlen hborn hb (fun i hi => hnb.1 i (by omega))
    (by have := hnb.2.1; unfold NoWrap at this ⊢; omega)
    (fun r2 b2 n2 hne hb2 _ => by
      have hr2 : r2 < p + 1 := by have := regions_lt (B := B.toCut) (g' := g') hb2; omega
      rcases Nat.lt_or_ge r2 5 with h5 | h5
      · obtain ⟨hn2, he2⟩ := hlow r2 h5 b2 n2 hb2
        exact apart_of_new h0 (fun i hi => (hnb.2.2 i (by omega)).1) hn2 he2
      · exact hmid r2 h5 (by omega) b2 n2 hb2)
    fun i hi => ((hnb.2.2 i (by omega)).1).elim (fun h => .inl (.inl h))
      fun h => .inr (Option.isNone_iff_eq_none.mp h)

/-- The low regions of a cut `A` over the cut's ghosts: data memory at the entry, none the
runtime's. -/
theorem low_ok (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) A P g st (rtRel σ0.own)) (hc : Std0 A = true)
    (h4 : A.rs[4]? = some (4, Node.size (edgesOf n))) {B : Cut2} (hc' : Std0 B = true)
    (h4B : B.rs[4]? = some (4, Node.size (edgesOf n))) {g' : Nat → BitVec 64}
    (hg : ∀ j, j = 17 ∨ j = 5 ∨ j = 18 ∨ j = 19 ∨ j = 4 → g' j = g j) :
    ∀ r2 < 5, ∀ b2 n2, (B.regions g')[r2]? = some (b2, n2) → 0 < n2 ∧ ∀ j < n2,
      (m0.dmem.get? (b2 + BitVec.ofNat 64 j)).isSome ∧ ¬σ0.own (b2 + BitVec.ofNat 64 j) :=
  fun r2 h5 b2 n2 hb2 => by
    rw [low_same hc hc' h4 h4B hg h5] at hb2
    exact (src_std hpre hS hA hc h4).ok (ctx hpre hS) (k := k) (d := st.data) h5 hb2


/-- The ghosts after the first child's clone: 28 the height minus one. -/
def σie : List (Nat × Sym) := [(28, .bin .sub .W64 (.var 3) (.lit 1))]

/-- **The first child's clone**: a stop, or `ir` with the clone. -/
theorem ie_step (hp : Placed code k) (hIH : CloneAt rt Sr (h - 1)) (hSr : cloneStack Sr h ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) ie (Pe rt σ0 m0 h) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) ir (PC rt σ0 m0 h n (fun _ => [])) g' st' (rtRel σ0.own)) st :=
          by
  obtain ⟨hdf, hh, hrt⟩ := hA.p
  have hS : 192 ≤ S := by unfold cloneStack at hSr; omega
  have hstd : Std0 ie = true := by decide +kernel
  have h4 : ie.rs[4]? = some (4, Node.size (edgesOf n)) := by
    rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl
  have hj : 0 < (edgesOf n).length := by
    have := (nodeAt_child (pre_parts hpre).2.2.2.2.2.1 hh).1; omega
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hg3 : (g 3).toNat = h := by rw [h3]; exact (pre_parts hpre).2.2.2.2.1
  have hx : ((Sym.bin .sub .W64 (.var 3) (.lit 1)).eval (ie.envAt k g st.data)).toNat = h - 1 := by
    show (BinOp.apply .sub .W64 (g 3) (BitVec.ofNat 64 1)).toNat = _
    rw [ProverAsm.Bus.X64.LayoutOf.DyingNext.sub_toNat (by rw [hg3]; simp; omega), hg3]
    simp
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wIe ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine Eventually.mono (child_call (B := ir) hIH hSr hh hpre hA hstd h4 rfl rfl rfl
    hrt (fun b hb => hb) hdf
    (fun r hr b sz hb => absurd (regions_lt (B := ie.toCut) (g' := g) hb) (by
      have : ie.rs.length = 5 := rfl; omega)) hj hm hpc (lim := [(0, 0, 8)])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (o := 16) (rj := 25)
    (by decide) (by decide) (σc := σie) (by decide +kernel) (by decide +kernel) (fun _ q hq => by cases hq)
        (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hx ?_) fun st2 h => h.symm
  intro st2 σ' c bs hrtc _ _ _ hnode hent hperm hnew hl' hw0 hw8 hw16 hdf2
  refine ⟨hdf2, hh, ?_, hw8, (edgesOf n)[0], σ', c, List.getElem?_eq_getElem hj, hw16, hent, hw0,
    hrtc, hnode, bs, by simpa using hperm, hl', hnew⟩
  show ((sv σie 28).eval (ie.envAt k g st.data)).toNat = _
  exact hx


omit [Host] in
/-- A byte of the first `sz` bytes of a node's block is the node's. -/
theorem node_byte {t : Node} {sz : Nat} (hsz : sz ≤ Node.size (edgesOf t)) {xs : List (BitVec 64 × Nat)}
    {j : Nat} (hj : j < sz) : InRegions (xs ++ t.blocks) (t.addr + BitVec.ofNat 64 j) :=
  inRegions_right ⟨_, node_block t, inRange_add (by omega)⟩

/-- **The first child's clone's root**: a null root stops at `unwrap_failed`; else `ia`, the root a
region. -/
theorem ir_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) ir (PC rt σ0 m0 h n (fun _ => [])) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) ia (PC rt σ0 m0 h n (fun _ => [])) g' st' (rtRel σ0.own)) st :=
          by
  obtain ⟨hdf, hh, h28, h26, e0, σ, c, he0, h27, hent, h25, hB⟩ := hA.p
  have hstd : Std0 ir = true := by decide +kernel
  have h4 : ir.rs[4]? = some (4, Node.size (edgesOf n)) := by
    rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wIr ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hB' : Built rt σ0 m0 σ st'.data (h - 1) c [] :=
      hB.frame (hB.1.frame0 (R := fun _ => False) (fun a _ => hsame a) hk (fun _ h => h.elim) (fun _ h => h.elim)
        (fun _ _ _ _ h => h)) hk (R := fun _ => False) (fun a _ => hsame a) fun _ h => h.elim
    obtain ⟨-, hnb⟩ := built_live hB' (List.mem_append_right _ (node_block c))
    refine .done _ (.inr ⟨_, hA.next (B := ia) hm hpc (σ := []) (p := 5) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, hh, h28, h26, e0, σ, c, he0, h27, hent, h25, hB'⟩⟩)
    refine fresh_block (sz' := Node.size (edgesOf c)) rfl (by decide) (b := g 25) (sz := 544) rfl
      (by rw [h25]; exact hnb) (size_le _).1 (by decide)
      (low_ok hpre hS hA hstd h4 (by decide +kernel) (by rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl)
        fun _ _ => rfl) fun r2 h1 h2 => absurd h2 (by omega)

/-- **The node's `malloc(640)`**, `im` with its result. -/
theorem ia_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 192 ≤ S)
    (hpre : ClonePre rt S σ0 h par n m0)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) ia (PC rt σ0 m0 h n (fun _ => [])) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) im (Pim rt σ0 m0 h n) g' st' (rtRel σ0.own)) st := by
  have hS : 192 ≤ S := by omega
  have hC := ctx hpre hS
  obtain ⟨hdf, hh, h28, h26, e0, σ, c, he0, h27, hent, h25, hB⟩ := hA.p
  have hstd : Std0 ia = true := by decide +kernel
  have h4 : ia.rs[4]? = some (4, Node.size (edgesOf n)) := by
    rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl
  have hstdc := src_std hpre hS hA hstd h4
  have hb5 : (ia.envAt k g st.data).regions[5]? = some (g 25, 544) := rfl
  have hreg5 : ∀ r, 5 ≤ r → ∀ b sz, (ia.envAt k g st.data).regions[r]? = some (b, sz) →
      r = 5 ∧ b = c.addr ∧ sz = 544 := fun r hr b sz hb => by
    have : r < 6 := by have := regions_lt (B := ia.toCut) (g' := g) hb; have : ia.rs.length = 6 := rfl; omega
    obtain rfl : r = 5 := by omega
    rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
    exact ⟨rfl, hb.1.symm.trans h25, hb.2.symm⟩
  obtain ⟨hlive, hnb⟩ := built_live hB (List.mem_append_right _ (node_block c))
  have hsz := size_le (edgesOf c)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wIa ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hk1' : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hrt1 : RtOk rt σ0 m0 σ st1.data :=
    rtOk_leaf hC hA hstdc hm (lim := [(0, 0, 8)]) (by decide +kernel) (by decide +kernel) hB.1
      fun r hr b sz hb => by
        obtain ⟨-, rfl, rfl⟩ := hreg5 r hr b sz hb
        obtain ⟨-, hga, hno⟩ := Term.blk_ok hB.1 (by omega) hlive hnb
        exact ⟨by decide, fun l hl t ht hin => hga l hl t ht (inRange_sub (o := 0) (by simpa using hin)
          (by omega) (by omega)), fun i hi => hno i (by omega)⟩
  have hB1 : Built rt σ0 m0 σ st1.data (h - 1) c [] :=
    hB.frame hrt1 hk1' (hm.sameOutside_within hA.wf (lim := [(0, 0, 8)]) (by decide +kernel))
      fun q hq hin => not_built hB (lim_not_built hpre hS hA hstd (by decide +kernel) hq).1
        (lim_not_built hpre hS hA hstd (by decide +kernel) hq).2 (inRegions_right hin)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 192 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ (by decide +kernel : wIa.S0.reg .rsp = some (.ptr 0 0))]
    show (ia.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hstdc.frame']
    exact BitVec.add_zero _
  have hrdi : (reg st1.data .rdi).toNat = 640 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (by decide +kernel : wIa.S0.reg .rdi = some (.lit 640))]
    rfl
  have hPc := callee_rtPre_rt hC hSr hrsp hk1 hrt1
  have hblk5 : ∀ r, 5 ≤ r → ∀ b sz, (ia.envAt k g st.data).regions[r]? = some (b, sz) → ∀ j < sz,
      InRegions ([] ++ c.blocks) (b + BitVec.ofNat 64 j) := fun r hr b sz hb j hj => by
    obtain ⟨-, rfl, rfl⟩ := hreg5 r hr b sz hb
    exact node_byte (by omega) hj
  refine Eventually.mono (At2.call hA hm hpc (hmal σ) ⟨hPc, by rw [hrdi]; omega, (df_leaf hm).trans hdf⟩ rfl
    (σ := []) (res := [(.rax, 29)]) (resM := []) (p := 6) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ1, hAl⟩, hdf2⟩
  have hpost := hAl.1
  refine ⟨CallEff.of_rt hpost hk1 hB.1.2 (fun a h => .inl (.inl h))
      (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => h.elim)
      (fun r b sz hr j hj => hk1' _ (hA.wf.mapped r b sz hr j hj))
      (call_apart hC hstdc hSr hB hrt1 hrsp hblk5 (fun _ h => h)),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 29)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
  have g29 : gC [] [(.rax, 29)] [] (ia.envAt k g st.data) st2.data 29 = reg st2.data .rax := rfl
  have hown1 : ∀ a, σ1.own a → σ.own a ∨ (st1.data.dmem.get? a).isNone := fun a h =>
    (hpost.owns a h).elim .inl fun h => h.elim .inr False.elim
  have hR : ∀ q, (σ.own q ∨ scratch st1.data Sr q ∨ False ∨ (st1.data.dmem.get? q).isNone) →
      ¬InRegions c.blocks q := fun q hq hin => by
    obtain ⟨-, hno, hsome⟩ := built_byte hB1 (inRegions_right (xs := []) hin)
    rcases hq with h | h | h | h
    · exact hno h
    · exact built_not_scratch hC hSr hB1 hrsp (inRegions_right hin) h
    · exact h
    · rw [Option.isNone_iff_eq_none.mp h] at hsome; cases hsome
  have hrt2 : RtOk rt σ0 m0 σ1 st2.data := RtOk.of_post_rt hk1 hpost hAl.2.2 hrt1
  rw [hrdi] at hAl
  rcases hAl.2 with ⟨h0, hl⟩ | ⟨h0, hH, -, hl⟩
  · refine .inl ⟨by rw [g29]; exact h0, hdf2, hh, h28, h26, e0, σ1, c, he0, h27, hent, h25, ?_⟩
    have := built_call hB1 hrt2 hpost.keep hown1 hpost.frame hR (ns := []) (by rw [hl]; exact List.Perm.refl _)
      (fun b hb => by cases hb)
    simpa using this
  · have hnew : NewBlk σ0 m0 σ1 st2.data (reg st2.data .rax) 640 :=
      ⟨hH.1, hH.2.1, fun j hj => ⟨((hH.2.2 j hj).1.elim (fun h => hB.1.2 _ h)
        fun h => h.elim (fun h => hk1.isNoneRt h) False.elim), (hH.2.2 j hj).2.1⟩⟩
    refine .inr ⟨by rw [g29]; exact h0, hdf2, hh, h28, h26, e0, σ1, c, he0, h27, hent, h25, ?_⟩
    show Built rt σ0 m0 σ1 st2.data (h - 1) c [(reg st2.data .rax, 640)]
    have := built_call hB1 hrt2 hpost.keep hown1 hpost.frame hR
      (ns := [(reg st2.data .rax, 640)]) (List.Perm.of_eq hl)
      (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact hnew)
    simpa using this

/-- **The node's block**: a null block stops at `handle_alloc_error`; else `ib`, the block a region. -/
theorem im_step (hp : Placed code k) (hpre : ClonePre rt S σ0 h par n m0) (hS : 192 ≤ S)
    (hA : At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) im (Pim rt σ0 m0 h n) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 192 (Out 192 [] σ0 S m0) (Hp σ0 m0) ib (Pib rt σ0 m0 h n) g' st' (rtRel σ0.own)) st := by
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wIm ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · have h0 : g 29 ≠ 0 := fun h => by
      have := (zero_test (.var 29) hc.1).mpr h
      cases this
    obtain ⟨-, hdf, hh, h28, h26, e0, σ, c, he0, h27, hent, h25, hB⟩ := hA.p.resolve_left fun h => h0 h.1
    have hstd : Std0 im = true := by decide +kernel
    have h4 : im.rs[4]? = some (4, Node.size (edgesOf n)) := by
      rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hB' : Built rt σ0 m0 σ st'.data (h - 1) c [(g 29, 640)] :=
      hB.frame (hB.1.frame0 (R := fun _ => False) (fun a _ => hsame a) hk (fun _ h => h.elim) (fun _ h => h.elim)
        (fun _ _ _ _ h => h)) hk (R := fun _ => False) (fun a _ => hsame a) fun _ h => h.elim
    obtain ⟨-, hnb⟩ := built_live hB' (List.mem_cons_self (a := (g 29, 640)))
    have hok := built_ok hB'
    have hap : Apart (g 29) 640 c.addr (Node.size (edgesOf c)) :=
      (List.pairwise_cons.mp hok.1).1 _ (node_block c)
    refine .done _ (.inr ⟨_, hA.next (B := ib) hm hpc (σ := []) (p := 6) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨h0, (df_leaf hm).trans hdf, hh, h28, h26, e0, σ, c, he0, h27, hent, h25, hB'⟩⟩)
    refine fresh_block (sz' := 640) rfl (by decide) (b := g 29) (sz := 640) rfl hnb (le_refl _) (by decide)
      (low_ok hpre hS hA hstd h4 (by decide +kernel) (by rw [size_inner (pre_parts hpre).2.2.2.2.2.1 hh]; rfl)
        fun _ _ => rfl) fun r2 h1 h2 b2 n2 hb2 => ?_
    obtain rfl : r2 = 5 := by omega
    have : (ib.regions (gOf [] (im.envAt k g st.data)))[5]? = some (g 25, 544) := rfl
    rw [this, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [h25]
    have := (size_le (edgesOf c)).1
    unfold Apart at hap ⊢
    omega

end

end

end ProverAsm.Bus.X64.LayoutTables.Clone
