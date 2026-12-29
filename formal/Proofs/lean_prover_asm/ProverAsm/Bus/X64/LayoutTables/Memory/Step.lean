module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Kit
public import ProverAsm.Bus.X64.LayoutTables.Arith.Pre
public import ProverAsm.Bus.X64.LayoutTables.Recs.Malloc
public import ProverAsm.Bus.X64.LayoutTables.Recs.New
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public import ProverAsm.Bus.X64.LayoutTables.Memory.TailPair

/-!
# The steps of a method that builds forms on its frame

For any frame of `F` bytes and any number `N` of regions that the cuts only read (`Recs.Held`): a leaf and a `malloc`
(`a_mal`), a one-term form built inline made a record (`a_inline`), a `constant` built inline
made a record (`a_const`), `col`'s call (`a_col`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP blksAt formW formWr leafW keyW constW
  hasWord wroteLen inline_form inline_constE constNode constNode_blocks usize_has)
open ProverAsm.Bus.X64.LayoutTables.Arith (blkIn_mono)

set_option Elab.async false

@[expose] public section

/-- **A cut of the frame `F`** whose runtime calls start from `σ0`. -/
abbrev AtF [Host] (k F S : Nat) (σ0 : RtState) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)

/-- **A cut's regions from `N` on are its blocks `bl` (base ghost, bytes), born.** -/
theorem mk_blkIn [Kraken.Labels] {N : Nat} {c : Cut2} {rs0 bl : List (Nat × Nat)} (hrs : c.rs = rs0 ++ bl)
    (hN : rs0.length = N) (hborn : ∀ q < bl.length, N + q ∈ c.born) (hbN : ∀ j ∈ c.born, N ≤ j)
    {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)} (hL : ∀ x ∈ blksAt bl g, x ∈ L) : BlkIn N c g L := by
  intro j hj' b sz hb
  have hj : N ≤ j := hj'.elim id (hbN j)
  have hb' : ((rs0 ++ bl)[j]?).map (fun p => (g p.1, p.2)) = some (b, sz) := by
    rw [← hrs]; exact (Cut.regions_get c.toCut g j).symm.trans hb
  rw [List.getElem?_append_right (by omega), hN] at hb'
  obtain ⟨p, hp, hpe⟩ := Option.map_eq_some_iff.mp hb'
  refine ⟨?_, fun i hi => ⟨(b, sz), hL _ ?_, inRange_add hi⟩⟩
  · obtain ⟨q, rfl⟩ : ∃ q, j = N + q := ⟨j - N, by omega⟩
    refine hborn q ?_
    rcases Nat.lt_or_ge q bl.length with h | h
    · exact h
    · rw [show N + q - N = q by omega, List.getElem?_eq_none h] at hp; cases hp
  · rw [← hpe]
    exact List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, rfl⟩

/-- **A cut of at most `N` regions, none born from `N` on**: nothing to show of its blocks. -/
theorem blkIn_none [Kraken.Labels] {N : Nat} {c : Cut2} (h : c.rs.length ≤ N) (hb0 : c.born = [])
    {g : Nat → BitVec 64} {L : List (BitVec 64 × Nat)} : BlkIn N c g L := fun j hj b sz hb => by
  have := regions_lt (B := c.toCut) hb
  rw [hb0] at hj
  simp only [List.not_mem_nil, or_false] at hj
  omega

/-- The records at the entry: none. -/
abbrev sh0 : GShape := ⟨[], ⟨0, 8⟩, [], ⟨⟨⟨0, 8⟩, []⟩, ⟨⟨0, 8⟩, []⟩⟩, [], []⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The facts at the entry**: no record, no block. -/
theorem held_entry (hpre : RtPre rt S σ0 m0) (hdf : m0.df = false) {hz : List Nat} {P : (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} (hP : P g) :
    Held rt σ0 m0 F P { ts := [], cl := [], buf := false, hz := hz } [] g m0 := by
  refine ⟨hdf, hP, nofun, σ0, sh0, rtOk_entry hpre, ?_, fun x hx => ?_, ?_⟩
  · simp [GShape.blocks, Tables.tabsBlocks]
  · simp [GShape.blocks, Tables.tabsBlocks] at hx
  · exact ⟨⟨⟨rfl, fun i hi => by simp at hi⟩, rfl, fun i hi => by simp at hi⟩, fun h => by simp at h,
      fun f hf => by simp at hf, rfl, fun i hi => by simp at hi⟩

/-- **A leaf and `malloc(sz)`**, from a cut `A` (blocks `pad`, the regions from `N` on) to `B`: `HMal`, its result
ghost `j`, the ghosts' facts `P` becoming `Q`. -/
theorem a_mal (hmal : MallocSpec rt Sr) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {A B : Cut2} {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop} {r : GRecs}
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k F S σ0 m0 A (Held rt σ0 m0 F P r (padF g)) g st)
    (hstd : RegsOk F N σ0 S m0 A g)
    (hbl : ∀ L, (∀ x ∈ padF g, x ∈ L) → BlkIn N A g L) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B p Sy lim [] [] = true) (hwo : WriteOk N [] A lim = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi : Sy.reg .rdi = some (.lit sz)) (hsz : sz < 2 ^ 64)
    (h8 : 8 ≤ sz) (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn F r)
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = padF g)
    {Q : (Nat → BitVec 64) → Prop} (hP : ∀ d2, P g → Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', AtF k F S σ0 m0 B (fun g' d => HMal rt σ0 m0 F Q r (padF g') j sz g' d) g' st2) st1 := by
  have hF := Held.leaf hC hA hA.p hstd (hbl _ fun _ h => h) hm (callOk2_within hok) hwo hun hrec
  exact held_malloc hmal hC hSr hBl hBal hA hstd hm hpc hF
    (fun s _ => hbl _ fun x hx => List.mem_append_left _ hx) hok hcv hrsp
    (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; exact Nat.mod_eq_of_lt hsz) h8 hrec
    (fun d2 q hq => by rw [hBb] at hq; cases hq) hj hpad fun d2 => hP d2 hF.2.1

/-- **The words of a record built inline**: the height `0`. -/
theorem height0 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k F S σ0 m0 A P g st) {Sy : SState} {d' : MachineData} (hm : Match (A.envAt k g st.data) Sy d')
    (hstd : RegsOk F N σ0 S m0 A g) {o : Nat} (ho : o + 24 ≤ F + 8)
    (hw : hasWord A Sy ⟨0, o + 8, 8, .lit 0⟩ = true) : HeightsAt d'.dmem (off (frB F m0) o) 1 0 := fun i hi => by
  obtain rfl : i = 0 := by omega
  have hu := usize_has hA hm hw (hstd.frame' (k := k) (d := st.data)) (by show o + 8 + 8 ≤ F + 8; omega)
  refine ⟨0, ?_, le_refl _⟩
  rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hu

/-- **A one-term form built inline made a record**, from a cut `A` to `B`: the leaf writes the form at the frame's
`o`, its leaf in region `rl` and its key, the columns `ks`, in region `rk` (both blocks the code is filling); the
edge drops them, now the record's, of height `0`. -/
theorem a_inline (hC : Ctx F S [] σ0 m0) {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad pad0 : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k F S σ0 m0 A (Held rt σ0 m0 F P r pad) g st)
    (hstd : RegsOk F N σ0 S m0 A g) (hbl : BlkIn N A g pad)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 [] A B p Sy lim = true)
    (hw : writesWithin Sy lim = true) (hwo : WriteOk N [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP [] [] A B N) = true)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn F r)
    {o rk rl n : Nat} {bk bl : BitVec 64} (ho : o + 24 ≤ F + 8) (hbk : (A.regions g)[rk]? = some (bk, 8 * n))
    (hblr : (A.regions g)[rl]? = some (bl, 544)) (hn : n < 2 ^ 63) (hn0 : n ≠ 0) (hpk : (bk, 8 * n) ∈ pad)
    {ks : List Sym} (hks : ks.length = n)
    (hwr : (formW o rl ++ (leafW rl rk n).take 7 ++ keyW rk ks).all (hasWord A Sy) = true)
    (hlen : wroteLen Sy rl = true) (hp : pad.Perm ([(bl, 544), (bk, 8 * n)] ++ pad0)) :
    AtF k F S σ0 m0 B (Held rt σ0 m0 F P
      { r with fs := r.fs ++ [(o, .term (ks.map fun s => (s.eval (A.envAt k g st.data)).toNat) (eNew 1 0 0))] } pad0)
      g st' := by
  have hF := Held.leaf hC hA hA.p hstd hbl hm hw hwo hun hrec
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨hbk0, hbk8⟩ := hF.2.2.1 _ hpk
  have hform := inline_form hA hm hb0 (o := o) ho (rk := rk) (rl := rl) (n := n) hbk hblr hn hbk0 hbk8 hks hwr hlen
  have hfb : formBlocks (some (Node.mk bl [(⟨n, bk⟩, ks.map fun s => (s.eval (A.envAt k g st.data)).toNat,
      eNew 1 0 0)] [])) = [(bl, 544), (bk, 8 * n)] := Term.leaf_blocks _ _ hn0 _
  have hF2 := hF.addForm (o := o) (by rw [hfb]; exact hp) hform fun _ => height0 hA hm hstd ho
    (List.all_eq_true.mp hwr ⟨0, o + 8, 8, .lit 0⟩
      (List.mem_append_left _ (List.mem_append_left _ (by simp [formW]))))
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p
  exact held_edge hBl hBal hA hnb (blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    (fun q hq => by rw [hBb] at hq; cases hq) hF2

/-- **A `constant(v)` built inline made a record**, from a cut `A` to `B`: the leaf writes the form at the frame's
`o` and its leaf in region `rl` (a block the code is filling), `v`'s limbs `l`; the edge, which may name ghosts
`σs`, drops it, now the record's. -/
theorem a_const (hC : Ctx F S [] σ0 m0) {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop} {r : GRecs} {pad pad0 : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k F S σ0 m0 A (Held rt σ0 m0 F P r pad) g st)
    (hstd : RegsOk F N σ0 S m0 A g) (hbl : BlkIn N A g pad)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σs A B p Sy lim = true)
    (hw : writesWithin Sy lim = true) (hwo : WriteOk N [] A lim = true)
    (hcv : (A.dirty ++ lim).all (coveredP σs [] A B N) = true)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn F r)
    {o rl : Nat} {bl : BitVec 64} (ho : o + 24 ≤ F + 8) (hblr : (A.regions g)[rl]? = some (bl, 544))
    (v : E) (l : Nat × Nat × Nat) (hl0 : (v.limb 0).lane.toNat = l.1) (hl1 : (v.limb 1).lane.toNat = l.2.1)
    (hl2 : (v.limb 2).lane.toNat = l.2.2)
    (hwr : (formWr 0 o rl ++ constW rl l).all (hasWord A Sy) = true) (hlen : wroteLen Sy rl = true)
    (hp : pad.Perm ([(bl, 544)] ++ pad0)) {Q : (Nat → BitVec 64) → Prop}
    (hQ : P g → Q (gOf σs (A.envAt k g st.data))) :
    AtF k F S σ0 m0 B (Held rt σ0 m0 F Q { r with fs := r.fs ++ [(o, constant v)] } pad0)
      (gOf σs (A.envAt k g st.data)) st' := by
  have hF := Held.leaf hC hA hA.p hstd hbl hm hw hwo hun hrec
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hform := inline_constE hA hm hb0 (o := o) (by omega) hblr v l hl0 hl1 hl2 hwr hlen
  have hF2 := hF.addForm (o := o) (by rw [constNode_blocks bl v]; exact hp) hform fun _ => height0 hA hm hstd ho
    (List.all_eq_true.mp hwr ⟨0, o + 8, 8, .lit 0⟩ (List.mem_append_left _ (by simp [formWr])))
  obtain ⟨hdf, hP, hpk, σ, s, hrt, hperm, hnb, hat⟩ := hF2
  obtain ⟨-, -, -, σ1, s1, -, -, hnb1, -⟩ := hA.p
  exact held_edge hBl hBal hA hnb1 (blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    (fun q hq => by rw [hBb] at hq; cases hq) ⟨hdf, hQ hP, hpk, σ, s, hrt, hperm, hnb, hat⟩

/-! ## What a callee is given -/

variable {σ : RtState} {d1 : MachineData}

/-- **A result of 24 bytes on the frame at `o`** for a callee: off its stack, none of it the runtime's, apart from
the GOT slots. -/
theorem frameRegion (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = frB F m0)
    (hrt : RtOk rt σ0 m0 σ d1) {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ F + 8) :
    Regions σ d1 Sr [(frB F m0 + BitVec.ofNat 64 o, 24)] := by
  refine ⟨fun q hq => ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton] at hq
  subst hq
  refine ⟨frame_offStack hC hSr hrsp ho (n := 24) (by decide) ho', fun i hi => ?_, fun l hl t ht hin => ?_⟩
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame_not_own hC hrt (frame_in hC (j := o + i) (by omega)).1 (frame_in hC (j := o + i) (by omega)).2
  · obtain ⟨j, -, hj, he⟩ := frame_index hC (o := o) (l := 24) (by omega) hin
    exact (frame_byte hC (j := j) (by omega)).2.2.2.2 l hl t ht he.symm

/-- **`FlushesConstsAt` for a callee** entered at the frame's base, apart from the frame's ranges `ws` and the blocks
`bl` that the function allocated. -/
theorem consts_frame (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (hrsp : rspOf d1 = frB F m0)
    (hrt : RtOk rt σ0 m0 σ d1) (hkm : KeptMine σ0 S m0 d1) {areas : List (BitVec 64 × Nat)}
    (hc : FlushesConstsAt σ0 S areas m0) {ws : List (Nat × Nat)} (hws : ∀ w ∈ ws, 0 < w.2 ∧ w.1 + w.2 ≤ F + 8)
    {d0 : MachineData} {bl : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ bl, NewBlk σ0 m0 σ d0 x.1 x.2 ∧ 0 < x.2) :
    FlushesConstsAt σ Sr (frameAreas F m0 ws ++ bl) d1 := by
  refine ⟨consts_callee hC hSr hrsp hrt hkm hc.1 hws hnb, fun ts hts => ?_⟩
  refine tables_callee hC hSr hrsp hrt hkm (hc.2 ts hts).1 (hc.2 ts hts).2.2 ?_ hws hnb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hts
  rcases hts with rfl | rfl | rfl | rfl <;> decide +kernel

/-- **`col`'s precondition** at a callee entered at the frame's base, its result the frame's 24 bytes at `o`, the
exponent at most `1`. -/
theorem col_pre (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (h16 : (rspOf m0).toNat % 16 = 8) (hF : F % 16 = 0)
    {areas : List (BitVec 64 × Nat)} (hc : FlushesConstsAt σ0 S areas m0) (hrsp : rspOf d1 = frB F m0)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ d1)
    (hkm : KeptMine σ0 S m0 d1) (hdf : d1.df = false) {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ F + 8)
    (hrdi : reg d1 .rdi = frB F m0 + BitVec.ofNat 64 o) (hrdx : (reg d1 .rdx).toNat ≤ 1) : ColPre rt Sr σ d1 := by
  obtain ⟨h16', hret⟩ := ret_callee hC h16 hF hrt hrsp
  have hc' := consts_frame hC hSr hrsp hrt hkm hc (ws := [(o, 24)]) (by simpa using ho') (bl := []) (d0 := d1) nofun
  simp only [frameAreas, List.map_cons, List.map_nil, List.append_nil] at hc'
  obtain ⟨hT, -, hTo⟩ := hc'.2 clmulRodata (by simp)
  unfold ColPre
  rw [hrdi]
  refine ⟨callee_rtPre_rt hC hSr hrsp hk0 hrt, hdf, h16', hret, hrdx, fun i hi => ?_,
    frameRegion hC hSr hrsp hrt ho ho', hc'.1, hT, hTo⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hfb := frame_byte hC (j := o + i) (by omega)
  exact hk0.getRt hfb.2.1 hfb.1

/-- **`col(c, e)`** (`e ≤ 1`) into the frame's `o`, from a cut `A` to `B` with no block being filled: a record of
height `0`. -/
theorem a_col (hcol : ColSpec rt Sr) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (h16 : (rspOf m0).toNat % 16 = 8)
    (hF : F % 16 = 0) {areas : List (BitVec 64 × Nat)} (hc : FlushesConstsAt σ0 S areas m0) {A B : Cut2} {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = []) {P : (Nat → BitVec 64) → Prop} {r : GRecs}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k F S σ0 m0 A (Held rt σ0 m0 F P r []) g st)
    (hstd : RegsOk F N σ0 S m0 A g) (hbl : ∀ L, BlkIn N A g L) (hd : DirtyOk F A = true) {Sy : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call colLabel B.i)) {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ F + 8)
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 [] [] [] A B p Sy lim [(0, o, o + 24)] [] = true)
    (hwo : WriteOk N [] A lim = true) (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(0, o, o + 24)]).all (coveredP [] (exOf [] []) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o)) {c e : Nat}
    (hrsi : (reg st1.data .rsi).toNat = c) (hrdx : (reg st1.data .rdx).toNat = e) (he : e ≤ 1)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec : RecsIn F r)
    (hrecK : ∀ q ∈ r.recs, q.1 + q.2 ≤ o ∨ o + 24 ≤ q.1)
    (hg : ∀ d2, gC [] [] [] (A.envAt k g st.data) d2 = g := by exact fun _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtF k F S σ0 m0 B
      (Held rt σ0 m0 F P { r with fs := r.fs ++ [(o, col c e)] } []) g' st2) st1 := by
  have hw := callOk2_within hok
  have hF' := Held.leaf hC hA hA.p hstd (hbl _) hm hw hwo hun hrec
  have hkm := keptMine_leaf hC hA hd hm hw hlo
  refine held_new (l := colLabel) (B := B) (σs := []) (res := []) (padF := fun _ => []) (r := r)
    (r' := { r with fs := r.fs ++ [(o, col c e)] }) (Pc := fun σ => ColPre rt Sr σ) (Qc := fun σ => ColPost rt Sr σ)
    hcol hC hSr hBl hBal hA hstd hm hpc hF' (fun _ _ => hbl _) ho' hok hcv hrsp hrdi hrecK hrec
    (fun _ q hq => by rw [hBb] at hq; cases hq) (fun _ => rfl)
    (fun σ s hrt _ _ _ hrsp hk0 hdf hrdi => col_pre hC hSr h16 hF hc hrsp hk0 hrt hkm hdf ho ho' hrdi
      (by omega))
    (fun σ s d2 ⟨σ', t, hpost, hform, hh0, hNB, hno, hdf2, hhk⟩ =>
      ⟨σ', _, hpost, hno, hNB, hdf2, hhk, fun hat => ?_⟩)
    (Q := P) fun d2 => by rw [hg]; exact hF'.2.1
  have hrdi1 : reg st1.data .rdi = frB F m0 + BitVec.ofNat 64 o := (hm.regs .rdi _ hrdi).trans (hstd.ptr o)
  rw [hrsi, hrdx, hrdi1] at hform
  rw [hrdi1] at hh0
  obtain ⟨h1, h2⟩ := hat.push (o := o) (by rw [off]; exact hform) (fun _ i hi => by
    obtain rfl : i = 0 := by omega
    exact ⟨0, hh0, le_refl _⟩)
  exact ⟨_, h1, h2 ▸ List.perm_append_comm⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Memory
