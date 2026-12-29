module

public import ProverAsm.Bus.X64.LayoutTables.Memory.Step
public import ProverAsm.Bus.X64.LayoutTables.Placed.RecsX
public import ProverAsm.Bus.X64.LayoutTables.Placed.Kit
public import ProverAsm.Bus.X64.LayoutTables.Recs.Move

/-!
# The steps of a method that accumulates a sum on its frame

For any frame of `F` bytes: the records are forms (`rF`), one of them, at the frame's `o`, the accumulated sum, whose
height stays bounded as its tree is occupied (`Occ`, `Placed.RecOK`). A leaf that keeps or moves the records
(`leaf_mv`), an edge (`mv_edge`), `malloc` and its null test (`mv_mal`, `mv_blk`), a call of `prod`
(`mv_prod`), a one-term form built inline (`inline_at`), `<Form as Add>::add` (`mv_add`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Memory

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape PadOk coveredP formW leafW keyW hasWord wroteLen
  inline_form live_pairwise)
open ProverAsm.Bus.X64.LayoutTables.Placed
open ProverAsm.Statement.TranscriptTier (NotOwned)
open ProverAsm.Bus.X64.LayoutTables.Arith (blkIn_mono)

set_option Elab.async false

@[expose] public section

/-- The records `fs`, forms; those at an offset of `hz` of height `0`. -/
abbrev rF (hz : List Nat) (fs : List (Nat × FormRs)) : GRecs :=
  { ts := [], cl := [], buf := false, hz := hz, fs := fs }

theorem recs_rF (hz : List Nat) (fs : List (Nat × FormRs)) : (rF hz fs).recs = fs.map fun f => (f.1, 24) := by
  simp [GRecs.recs]

theorem recsIn_rF {F : Nat} {hz : List Nat} {fs : List (Nat × FormRs)} (h : ∀ q ∈ fs, q.1 + 24 ≤ F + 8) :
    RecsIn F (rF hz fs) := by
  intro q hq
  rw [recs_rF] at hq
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hq
  exact h f hf

/-- **The sum at the frame's `o`**: of height `0`, or its tree occupied. -/
def Occ [Kraken.Labels] (F : Nat) (m0 : MachineData) (o : Nat) (d : MachineData) : Prop :=
  RecOK d.dmem (off (frB F m0) o)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N : Nat} {σ0 : RtState} {m0 : MachineData} {hz : List Nat}
  {P : (Nat → BitVec 64) → Prop} {fs : List (Nat × FormRs)}

omit [Host] in
/-- `Occ` when the records' bytes and blocks are kept. -/
theorem occ_keep [Kraken.Labels] {d d' : MachineData} {s : GShape} (hat : GAt (rF hz fs) d.dmem (frB F m0) s)
    (hrs : ∀ q ∈ (rF hz fs).recs, Same d.dmem d'.dmem (off (frB F m0) q.1) (off (frB F m0) q.1) q.2)
    (hag : Agree d.dmem d'.dmem (s.blocks (rF hz fs))) {o : Nat} {f0 : FormRs} (hr0 : (o, f0) ∈ fs)
    (hX : Occ F m0 o d) : Occ F m0 o d' := by
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hr0
  have hs := hrs (o, 24) (by rw [recs_rF]; exact List.mem_map.mpr ⟨_, hr0, rfl⟩)
  have := recok_leaf (r := rF hz fs) hat hi (by rw [he]; exact hX) hag (a' := off (frB F m0) o) (by rw [he]; exact hs)
  exact this

/-- **A leaf that keeps or moves the records**, the sum's `Occ` with it. -/
theorem leaf_mv (hC : Ctx F S [] σ0 m0) {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k F S σ0 m0 c P0 g st) {pad : List (BitVec 64 × Nat)}
    (hF : Held rt σ0 m0 F P (rF hz fs) pad g st.data) (hstd : RegsOk F N σ0 S m0 c g) (hbl : BlkIn N c g pad)
    {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hwo : WriteOk N [] c lim = true) (ρ : Nat → Nat)
    (hmv : ((fs.map Prod.fst).all fun o => movedRe c Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ F + 8 ∧ ρ q.1 + 24 ≤ F + 8) (hz' : ∀ q ∈ fs, ρ q.1 ∈ hz → q.1 ∈ hz) :
    Held rt σ0 m0 F P (rF hz (fs.map fun q => (ρ q.1, q.2))) pad g d1 ∧
      ∀ {o f0}, (o, f0) ∈ fs → Occ F m0 o st.data → Occ F m0 (ρ o) d1 := by
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hsame : ∀ q ∈ fs, Same st.data.dmem d1.dmem (off (frB F m0) q.1) (off (frB F m0) (ρ q.1)) 24 := fun q hq =>
    same_movedRe hA hm hb0 (hfr q hq).1 (hfr q hq).2
      (List.all_eq_true.mp hmv q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩))
  suffices h : Held rt σ0 m0 F P (rF hz (fs.map fun q => (ρ q.1, q.2))) pad g d1 ∧
      ∀ o f0, (o, f0) ∈ fs → Occ F m0 o st.data → Occ F m0 (ρ o) d1 from ⟨h.1, h.2 _ _⟩
  refine Held.leafWithWX (X := fun d1 => ∀ o f0, (o, f0) ∈ fs → Occ F m0 o st.data → Occ F m0 (ρ o) d1) hC hA hF
    hstd hbl (W := []) (fun _ h => nomatch h) (fun _ h => nomatch h) hm hw hwo hF.2.2.1 fun s hat hag =>
      ⟨s, hat.reloc ρ hag (fun q hq => by simp [GRecs.recs] at hq) hsame hz', .refl _, fun o f0 hr0 hX => ?_⟩
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hr0
  have := recok_leaf (r := rF hz fs) hat hi (by rw [he]; exact hX) hag (a' := off (frB F m0) (ρ o))
    (by rw [he]; exact hsame _ hr0)
  exact this

omit [Host] in
theorem map_id_fs (fs : List (Nat × FormRs)) : (fs.map fun q => (id q.1, q.2)) = fs := by simp

/-- **A leaf's edge**, from `A` to `B`, that keeps or moves the records (`leaf_mv`) and may name ghosts `σs`. -/
theorem mv_edge (hC : Ctx F S [] σ0 m0) {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    (hBb : B.bounds = []) {pad : List (BitVec 64 × Nat)} {o : Nat} {f0 : FormRs} (hr0 : (o, f0) ∈ fs)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k F S σ0 m0 A (fun g d => Held rt σ0 m0 F P (rF hz fs) pad g d ∧ Occ F m0 o d) g st)
    (hstd : RegsOk F N σ0 S m0 A g) (hbl : BlkIn N A g pad) {Sy : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σs : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σs A B p Sy lim = true) (hw : writesWithin Sy lim = true)
    (hwo : WriteOk N [] A lim = true) (hcv : (A.dirty ++ lim).all (coveredP σs [] A B N) = true) (ρ : Nat → Nat)
    (hmv : ((fs.map Prod.fst).all fun o => movedRe A Sy o (ρ o)) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ F + 8 ∧ ρ q.1 + 24 ≤ F + 8) (hz' : ∀ q ∈ fs, ρ q.1 ∈ hz → q.1 ∈ hz)
    {Q : (Nat → BitVec 64) → Prop} (hQ : P g → Q (gOf σs (A.envAt k g st.data))) :
    AtF k F S σ0 m0 B (fun g d => Held rt σ0 m0 F Q (rF hz (fs.map fun q => (ρ q.1, q.2))) pad g d ∧
      Occ F m0 (ρ o) d) (gOf σs (A.envAt k g st.data)) st' := by
  obtain ⟨hF, hX⟩ := leaf_mv hC hA hA.p.1 hstd hbl hm hw hwo ρ hmv hfr hz'
  obtain ⟨-, -, -, σ, s, -, -, hnb, -⟩ := hA.p.1
  exact held_edge hBl hBal hA hnb (blkIn_mono hbl fun x hx => List.mem_append_left _ hx) hm hpc hok hcv
    (fun q hq => by rw [hBb] at hq; cases hq) ⟨⟨hF.1, hQ hF.2.1, hF.2.2⟩, hX hr0 hA.p.2⟩

/-- **A leaf and `malloc(sz)`**, from `A` to `B`, the records and the sum's `Occ` kept. -/
theorem mv_mal (hmal : MallocSpec rt Sr) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {A B : Cut2} {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = []) (hBb : B.bounds = [])
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {o : Nat} {f0 : FormRs} (hr0 : (o, f0) ∈ fs)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k F S σ0 m0 A (fun g d => Held rt σ0 m0 F P (rF hz fs) (padF g) g d ∧ Occ F m0 o d) g st)
    (hstd : RegsOk F N σ0 S m0 A g) (hbl : ∀ L, (∀ x ∈ padF g, x ∈ L) → BlkIn N A g L) {Sy : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i)) {σs : List (Nat × Sym)} {j : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σs [(.rax, j)] [] A B p Sy lim [] [] = true)
    (hwo : WriteOk N [] A lim = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi : Sy.reg .rdi = some (.lit sz)) (hsz : sz < 2 ^ 64)
    (h8 : 8 ≤ sz) (hmv : ((fs.map Prod.fst).all fun o => movedRe A Sy o o) = true)
    (hfr : ∀ q ∈ fs, q.1 + 24 ≤ F + 8)
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = padF g)
    {Q : (Nat → BitVec 64) → Prop} (hP : ∀ d2, P g → Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtF k F S σ0 m0 B
      (fun g' d => HMal rt σ0 m0 F Q (rF hz fs) (padF g') j sz g' d ∧ Occ F m0 o d) g' st2) st1 := by
  obtain ⟨hF, hX⟩ := leaf_mv hC hA hA.p.1 hstd (hbl _ fun _ h => h) hm (callOk2_within hok) hwo id hmv
    (fun q hq => ⟨hfr q hq, hfr q hq⟩) (fun _ _ h => h)
  rw [map_id_fs] at hF
  exact held_mallocX hmal hC hSr hBl hBal hA hstd hm hpc hF
    (fun s _ => hbl _ fun x hx => List.mem_append_left _ hx) hok hcv hrsp
    (by rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]; exact Nat.mod_eq_of_lt hsz) h8 (recsIn_rF hfr)
    (fun d2 q hq => by rw [hBb] at hq; cases hq) hj hpad (fun d2 => hP d2 hF.2.1) (X := Occ F m0 o)
    fun s d2 hat hrs hag => occ_keep hat hrs hag hr0 (hX hr0 hA.p.2)

/-- **The block `malloc` handed out**, from `A` to `B`: the last region, one the code fills. -/
theorem mv_blk (hC : Ctx F S [] σ0 m0) {A B : Cut2} {j sz : Nat} (hBr : B.rs = A.rs ++ [(j, sz)])
    (hBborn : A.rs.length ∈ B.born) (hBal : B.aliases = []) (hpos : ∀ q ∈ A.rs, 0 < q.2) (hsz : 0 < sz) {r : GRecs}
    {pad : List (BitVec 64 × Nat)} {o : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtF k F S σ0 m0 A (fun g d => HMal rt σ0 m0 F P r pad j sz g d ∧ Occ F m0 o d) g st)
    (hstd : RegsOk F N σ0 S m0 A g) (hnz : g j ≠ 0) (hbl : BlkIn N A g pad) {Sy : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 [] A B A.rs.length Sy [] = true) (hw : writesWithin Sy [] = true)
    (hcv : (A.dirty ++ []).all (covered [] [] A B) = true)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf [] (A.envAt k g st.data)) st'.data)).toNat < q.2) :
    AtF k F S σ0 m0 B (fun g' d => Held rt σ0 m0 F P r (pad ++ [(g j, sz)]) g' d ∧ Occ F m0 o d)
      (gOf [] (A.envAt k g st.data)) st' := by
  have hB := held_blk hC hBr hBborn hBal hpos hsz hA hstd hA.p.1 hnz hbl hm hpc hok hw hcv hbd
  refine hB.reP ⟨hB.p, ?_⟩
  exact RecOK.of_eq (Placed.same_of_nil hA hm hw) hA.p.2

/-- **A one-term form that a leaf built inline** at the frame's `od`, a record: its leaf in region `rl`, its key `ks` in
region `rk`, blocks the code was filling. -/
theorem inline_at {A : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtF k F S σ0 m0 A P0 g st) (hstd : RegsOk F N σ0 S m0 A g) {Sy : SState}
    {d1 : MachineData} (hm : Match (A.envAt k g st.data) Sy d1) {pad pad0 : List (BitVec 64 × Nat)}
    (hF : Held rt σ0 m0 F P (rF hz fs) pad g d1) {od rk rl n : Nat} {bk bl : BitVec 64} (hod : od + 24 ≤ F + 8)
    (hoz : od ∉ hz) (hbk : (A.regions g)[rk]? = some (bk, 8 * n)) (hblr : (A.regions g)[rl]? = some (bl, 544))
    (hn : n < 2 ^ 63) (hn0 : n ≠ 0) (hpk : (bk, 8 * n) ∈ pad) {ks : List Sym} (hks : ks.length = n)
    (hwr : (formW od rl ++ (leafW rl rk n).take 7 ++ keyW rk ks).all (hasWord A Sy) = true)
    (hlen : wroteLen Sy rl = true) (hp : pad.Perm ([(bl, 544), (bk, 8 * n)] ++ pad0)) :
    Held rt σ0 m0 F P
      (rF hz (fs ++ [(od, .term (ks.map fun s => (s.eval (A.envAt k g st.data)).toNat) (eNew 1 0 0))])) pad0 g d1 := by
  obtain ⟨hbk0, hbk8⟩ := hF.2.2.1 _ hpk
  have hform := inline_form hA hm (hstd.frame' (k := k) (d := st.data)) (o := od) hod (rk := rk) (rl := rl) (n := n)
    hbk hblr hn hbk0 hbk8 hks hwr hlen
  have hfb : formBlocks (some (Node.mk bl [(⟨n, bk⟩, ks.map fun s => (s.eval (A.envAt k g st.data)).toNat,
      eNew 1 0 0)] [])) = [(bl, 544), (bk, 8 * n)] := Term.leaf_blocks _ _ hn0 _
  exact hF.addForm (o := od) (by rw [hfb]; exact hp) hform fun h => absurd h hoz

omit [Host] in
/-- The first record made the last. -/
theorem gat_rotF {q : Nat × FormRs} {fs : List (Nat × FormRs)} {hz : List Nat} {d : DataMem} {fr : BitVec 64}
    {s : GShape} (h : GAt (rF hz (q :: fs)) d fr s) :
    ∃ s', GAt (rF hz (fs ++ [q])) d fr s' ∧ (s'.blocks (rF hz (fs ++ [q]))).Perm (s.blocks (rF hz (q :: fs))) := by
  obtain ⟨t, cols, names, fl, forms, vecs⟩ := s
  obtain ⟨ht, hc, hfl, hl, hfs⟩ := h
  obtain ⟨t0, l0, rfl⟩ : ∃ t0 l0, forms = t0 :: l0 := by
    cases forms with
    | nil => simp at hl
    | cons a l => exact ⟨a, l, rfl⟩
  simp only [List.length_cons] at hl
  refine ⟨⟨t, cols, names, fl, l0 ++ [t0], vecs⟩, ⟨ht, hc, hfl, by simp; omega, fun i hi hi' => ?_⟩, ?_⟩
  · simp only [List.length_append, List.length_singleton] at hi hi'
    rcases Nat.lt_or_ge i fs.length with h1 | h1
    · rw [List.getElem_append_left h1, List.getElem_append_left (show i < l0.length by omega)]
      have := hfs (i + 1) (by simp; omega) (by simp; omega)
      simpa using this
    · obtain rfl : i = fs.length := by omega
      rw [List.getElem_append_right (le_refl _), List.getElem_append_right (show l0.length ≤ fs.length by omega)]
      have := hfs 0 (by simp) (by simp)
      simpa [hl] using this
  · simp only [GShape.blocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.Perm.append_left _ List.perm_append_comm

omit [Host] in
/-- **The facts with the first record made the last.** -/
theorem rot [Kraken.Labels] {q : Nat × FormRs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    (h : Held rt σ0 m0 F P (rF hz (q :: fs)) pad g d) : Held rt σ0 m0 F P (rF hz (fs ++ [q])) pad g d := by
  obtain ⟨hdf, hQ, hpad, σ, s, hrt, hperm, hnb, hat⟩ := h
  obtain ⟨s', hat', hp⟩ := gat_rotF hat
  have hall : (pad ++ s'.blocks (rF hz (fs ++ [q]))).Perm (pad ++ s.blocks (rF hz (q :: fs))) :=
    List.Perm.append_left _ hp
  exact ⟨hdf, hQ, hpad, σ, s', hrt, hperm.trans (hall.append_right σ0.live).symm,
    fun x hx => hnb x (hall.mem_iff.mp hx), hat'⟩

/-! ## The calls -/

variable {σ : RtState} {d1 : MachineData}

/-- **`add`'s precondition** at a callee entered at the frame's base: the result the frame's 24 bytes at `od`, the
two forms its 24 bytes at `os` (`f`, sorted) and `ox` (`f2`), their trees new, live and pairwise apart. -/
theorem add_pre (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) (h16 : (rspOf m0).toNat % 16 = 8) (hF : F % 16 = 0)
    {areas : List (BitVec 64 × Nat)} (hcs : FlushesConstsAt σ0 S areas m0) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = frB F m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hkm : KeptMine σ0 S m0 d1)
    (hdf : d1.df = false) {od os ox : Nat}
    (hw : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ F + 8 ∧ 0 < w.2)
    (hwp : [(od, 24), (os, 24), (ox, 24)].Pairwise fun w w' : Nat × Nat => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    (hrdi : reg d1 .rdi = frB F m0 + BitVec.ofNat 64 od) (hrsi : reg d1 .rsi = frB F m0 + BitVec.ofNat 64 os)
    (hrdx : reg d1 .rdx = frB F m0 + BitVec.ofNat 64 ox) {f f2 : FormRs} {tf tg : Option Node}
    (hf : FormAt d1.dmem (frB F m0 + BitVec.ofNat 64 os) f tf) (hfs : f.Sorted)
    (hg : FormAt d1.dmem (frB F m0 + BitVec.ofNat 64 ox) f2 tg)
    (hbl : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2)
    (hbp : (formBlocks tf ++ formBlocks tg).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2) :
    FormAddPre rt Sr σ f f2 tf tg d1 := by
  have hnb : ∀ x ∈ formBlocks tf ++ formBlocks tg, x ∈ σ.live ∧ NewBlk σ0 m0 σ d1 x.1 x.2 ∧ 0 < x.2 := fun x hx =>
    ⟨(hbl x hx).1, (hbl x hx).2, (List.mem_append.mp hx).elim Tables.formBlocks_pos Tables.formBlocks_pos⟩
  obtain ⟨hA1, hA2, hA3, hA4⟩ := callee_env hC hSr hrsp hrt hk0 hw hwp hnb (Kept.refl _) hbp
  have hc := consts_frame hC hSr hrsp hrt hkm hcs (fun w hw' => ⟨(hw w hw').2.2, (hw w hw').2.1⟩)
    fun x hx => (hnb x hx).2
  obtain ⟨h16', -⟩ := ret_callee hC h16 hF hrt hrsp
  have hrs : [(reg d1 .rdi, 24), (reg d1 .rsi, 24), (reg d1 .rdx, 24)] =
      frameAreas F m0 [(od, 24), (os, 24), (ox, 24)] := by
    simp only [frameAreas, List.map_cons, List.map_nil, hrdi, hrsi, hrdx]
  unfold FormAddPre
  rw [hrs, show reg d1 .rsi = _ from hrsi, show reg d1 .rdx = _ from hrdx]
  exact ⟨callee_rtPre_rt hC hSr hrsp hk0 hrt, hdf, h16', hf, hfs, hg, hA3, hA1, hA2, hA4,
    fun c hc' => hc.1 c (by simp only [List.mem_singleton] at hc'; simp [hc']),
    fun ts hts => hc.2 ts (by simp at hts ⊢; tauto)⟩

/-- **`<Form as Add>::add` of the last two records**, from `A` to `B`, the leaf before the call done (`hF`): `f`
(sorted) at the frame's `os`, `f2` at `ox`, the records before them `rest`; their sum a record at `od`, occupied. -/
theorem mv_add (hadd : FormAddSpec rt Sr) (hC : Ctx F S [] σ0 m0) (hSr : formAddStack Sr + F ≤ S)
    (h16 : (rspOf m0).toNat % 16 = 8) (hF16 : F % 16 = 0) {areas : List (BitVec 64 × Nat)}
    (hcs : FlushesConstsAt σ0 S areas m0) {A B : Cut2} (hAd : DirtyOk F A = true) {p : Nat} (hBl : B.rs.length ≤ p)
    (hBal : B.aliases = []) {rest : List (Nat × FormRs)} {f f2 : FormRs} {od os ox : Nat}
    (hfs : f.Sorted) (hne : (f.add f2).terms ≠ []) (hoz : od ∉ hz) {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k F S σ0 m0 A P0 g st) (hstd : RegsOk F N σ0 S m0 A g)
    (hbl : ∀ L, BlkIn N A g L) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call formAddLabel B.i))
    (hF : Held rt σ0 m0 F P (rF hz (rest ++ [(os, f), (ox, f2)])) [] g st1.data)
    (hocc : ∀ t, FormAt st1.data.dmem (off (frB F m0) os) f t → Occupied t)
    (hw : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ F + 8 ∧ 0 < w.2)
    (hwp : [(od, 24), (os, 24), (ox, 24)].Pairwise fun w w' : Nat × Nat => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim [(0, od, od + 24), (0, os, os + 24), (0, ox, ox + 24)] [] = true)
    (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(0, od, od + 24), (0, os, os + 24), (0, ox, ox + 24)]).all
      (coveredP [] (exOf [] []) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 od))
    (hrsi : Sy.reg .rsi = some (.ptr 0 os)) (hrdx : Sy.reg .rdx = some (.ptr 0 ox))
    (hrec : ∀ q ∈ rest, q.1 + 24 ≤ F + 8 ∧ ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], q.1 + 24 ≤ w.1 ∨ w.1 + w.2 ≤ q.1)
    (hbd : ∀ d2, ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC [] [] [] (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hg : ∀ d2, gC [] [] [] (A.envAt k g st.data) d2 = g := by exact fun _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtF k F S σ0 m0 B
      (fun g d => Held rt σ0 m0 F P (rF hz (rest ++ [(od, f.add f2)])) [] g d ∧ Occ F m0 od d) g' st2) st1 := by
  have hwi := callOk2_within hok
  have hkm := keptMine_leaf hC hA hAd hm hwi hlo
  have hr : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = frB F m0 + BitVec.ofNat 64 o := fun r o h' => (hm.regs r _ h').trans (hstd.ptr o)
  have hrdi1 := hr .rdi od hrdi
  have hrsi1 := hr .rsi os hrsi
  have hrdx1 := hr .rdx ox hrdx
  have hget : ∀ {s s0 : GShape} {t0 t1 : Option Node}, s.forms = s0.forms ++ [t0, t1] →
      s0.forms.length = (rF hz rest).fs.length →
      s.forms.getD rest.length none = t0 ∧ s.forms.getD (rest.length + 1) none = t1 := fun {s s0 t0 t1} hst hl0 => by
    have hl0 : s0.forms.length = rest.length := hl0
    rw [hst, ← hl0]
    simp
  refine held_callX (l := formAddLabel) (B := B) (σs := []) (res := []) (padF := fun _ => [])
    (r := { rF hz rest with fs := rest ++ [(os, f), (ox, f2)] }) (rk := rF hz rest)
    (r' := { rF hz rest with fs := rest ++ [(od, f.add f2)] }) (ws := [(od, 24), (os, 24), (ox, 24)])
    (Pc := fun σ s => FormAddPre rt (formAddStack Sr) σ f f2 (s.forms.getD rest.length none)
      (s.forms.getD (rest.length + 1) none))
    (Qc := fun σ s => FormAddPost rt (formAddStack Sr) σ f f2 (s.forms.getD rest.length none)
      (s.forms.getD (rest.length + 1) none))
    (fun σ s => hadd _ σ _ _ _ _ le_rfl) hC hSr hBl hBal hA hstd hm hpc hF (fun w hw' => (hw w hw').2.1) hok hcv
    hrsp (fun q hq w hw' => ?_) (recsIn_rF fun q hq => (hrec q hq).1) hbd (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun s hat => ?_) (Q := P)
    (fun d2 => by rw [hg]; exact hF.2.1) (X := Occ F m0 od) (fun σ s sk d2 hat _ hq _ => ?_)
  · rw [recs_rF] at hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact (hrec q' hq').2 w hw'
  · obtain ⟨s0, t0, t1, -, hf0, hf1, hst, hl0, hbs, -⟩ := hat.pop2
    obtain ⟨e0, e1⟩ := hget hst hl0
    have hsl : (formBlocks t0 ++ formBlocks t1).Sublist
        ([] ++ GShape.blocks { rF hz rest with fs := rest ++ [(os, f), (ox, f2)] } s) := by
      rw [List.nil_append]
      exact hbs ▸ List.sublist_append_right _ _
    show FormAddPre rt (formAddStack Sr) σ f f2 _ _ st1.data
    rw [e0, e1]
    exact add_pre hC hSr h16 hF16 hcs hrt hrsp1 hk0 hkm hdf hw hwp hrdi1 hrsi1 hrdx1 hf0 hfs hf1
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsl.subset hx)), hnb x (hsl.subset hx)⟩)
      ((live_pairwise hrt hperm).sublist hsl)
  · obtain ⟨s0, t0, t1, hat0, -, -, hst, hl0, hbs, -, -⟩ := hat.pop2
    obtain ⟨e0, e1⟩ := hget hst hl0
    refine ⟨s0, formBlocks t0 ++ formBlocks t1, [], hat0, hbs ▸ List.perm_append_comm, hbl _, fun σ d2 hq => ?_⟩
    beta_reduce at hq
    rw [e0, e1] at hq
    obtain ⟨σ', n', hpost, hform, hswap, hhand, -, -, -, hno, hdf2, hhk⟩ := hq
    refine ⟨σ', formBlocks n', _, hpost, fun x h => ?_, fun x h hg => ?_,
      ⟨_, _, [], hswap, List.Perm.of_eq (List.append_nil _).symm, List.Perm.of_eq (List.append_nil _).symm⟩,
      fun b hb i hi => ((hhand b hb).2.2 i hi).1, hdf2, hhk, fun _ hat2 => ?_⟩
    · rcases h with h | h | h | h
      · exact .inl ⟨(od, 24), List.mem_cons_self, by rw [← hrdi1]; exact h⟩
      · exact .inl ⟨(os, 24), List.mem_cons_of_mem _ List.mem_cons_self, by rw [← hrsi1]; exact h⟩
      · exact .inl ⟨(ox, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          by rw [← hrdx1]; exact h⟩
      · exact .inr h
    · rcases h with h | h | h | h
      · exact hno x ⟨(reg st1.data .rdi, 24), List.mem_cons_self, h⟩
      · exact hno x ⟨(reg st1.data .rsi, 24), List.mem_cons_of_mem _ List.mem_cons_self, h⟩
      · exact hno x ⟨(reg st1.data .rdx, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
      · exact absurd h hg
    · obtain ⟨h1, h2⟩ := hat2.push (o := od) (by rw [off, ← hrdi1]; exact hform) fun hd => absurd hd hoz
      exact ⟨_, h1, h2 ▸ List.perm_append_comm⟩
  · -- the sum's tree occupied: `add` keeps `self`'s occupancy
    obtain ⟨s0, t0, t1, -, hf0, -, hst, hl0, -, -, -⟩ := hat.pop2
    obtain ⟨e0, -⟩ := hget hst hl0
    beta_reduce at hq
    rw [e0] at hq
    obtain ⟨σ', n', -, hform, -, -, -, -, hocc', -, -⟩ := hq
    refine RecOK.of_post (f := f.add f2) (t := n') ?_ (hocc' (hocc _ hf0)) hne
    rw [off, ← hrdi1]
    exact hform

/-- **`Form::default() + f2`**, from `A` to `B`, the leaf before the call done (`hF`): the empty form's root and length
at the frame's `os`, no record; `f2` the last record, at `ox`, the only one; the sum a record at `od`, occupied. -/
theorem mv_add0 (hadd : FormAddSpec rt Sr) (hC : Ctx F S [] σ0 m0) (hSr : formAddStack Sr + F ≤ S)
    (h16 : (rspOf m0).toNat % 16 = 8) (hF16 : F % 16 = 0) {areas : List (BitVec 64 × Nat)}
    (hcs : FlushesConstsAt σ0 S areas m0) {A B : Cut2} (hAd : DirtyOk F A = true) {p : Nat} (hBl : B.rs.length ≤ p)
    (hBal : B.aliases = []) (hBb : B.bounds = []) {f2 : FormRs} {od os ox : Nat}
    (hne : ((({} : FormRs)).add f2).terms ≠ []) (hoz : od ∉ hz) {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k F S σ0 m0 A P0 g st) (hstd : RegsOk F N σ0 S m0 A g)
    (hbl : ∀ L, BlkIn N A g L) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call formAddLabel B.i))
    (hF : Held rt σ0 m0 F P (rF hz [(ox, f2)]) [] g st1.data)
    (he0 : FormAt st1.data.dmem (frB F m0 + BitVec.ofNat 64 os) {} none)
    (hw : ∀ w ∈ [(od, 24), (os, 24), (ox, 24)], 8 ≤ w.1 ∧ w.1 + w.2 ≤ F + 8 ∧ 0 < w.2)
    (hwp : [(od, 24), (os, 24), (ox, 24)].Pairwise fun w w' : Nat × Nat => w.1 + w.2 ≤ w'.1 ∨ w'.1 + w'.2 ≤ w.1)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] [] A B p Sy lim [(0, od, od + 24), (0, os, os + 24), (0, ox, ox + 24)] [] = true)
    (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(0, od, od + 24), (0, os, os + 24), (0, ox, ox + 24)]).all
      (coveredP [] (exOf [] []) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 od))
    (hrsi : Sy.reg .rsi = some (.ptr 0 os)) (hrdx : Sy.reg .rdx = some (.ptr 0 ox))
    (hg : ∀ d2, gC [] [] [] (A.envAt k g st.data) d2 = g := by exact fun _ => rfl) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtF k F S σ0 m0 B
      (fun g d => Held rt σ0 m0 F P (rF hz [(od, (({} : FormRs)).add f2)]) [] g d ∧ Occ F m0 od d) g' st2) st1 := by
  have hwi := callOk2_within hok
  have hkm := keptMine_leaf hC hA hAd hm hwi hlo
  have hr : ∀ (r : Reg64) (o : Nat), Sy.reg r = some (.ptr 0 o) →
      reg st1.data r = frB F m0 + BitVec.ofNat 64 o := fun r o h' => (hm.regs r _ h').trans (hstd.ptr o)
  have hrdi1 := hr .rdi od hrdi
  have hrsi1 := hr .rsi os hrsi
  have hrdx1 := hr .rdx ox hrdx
  -- the only record
  have hone : ∀ s, GAt (rF hz [(ox, f2)]) st1.data.dmem (frB F m0) s → ∃ t, s.forms = [t] ∧
      FormAt st1.data.dmem (frB F m0 + BitVec.ofNat 64 ox) f2 t ∧ GAt (rF hz []) st1.data.dmem (frB F m0)
        { s with forms := [] } ∧ s.blocks (rF hz [(ox, f2)]) = GShape.blocks (rF hz []) { s with forms := [] } ++
          formBlocks t := fun s hat => by
    obtain ⟨h1, h2, h3, hl, hfs⟩ := hat
    obtain ⟨t, ht⟩ : ∃ t, s.forms = [t] := List.length_eq_one_iff.mp hl
    refine ⟨t, ht, ?_, ⟨h1, h2, h3, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, by simp [GShape.blocks, ht]⟩
    have := (hfs 0 (by simp) (by rw [ht]; simp)).1
    simpa [ht, off] using this
  refine held_callX (l := formAddLabel) (B := B) (σs := []) (res := []) (padF := fun _ => [])
    (r := rF hz [(ox, f2)]) (rk := rF hz []) (r' := rF hz [(od, (({} : FormRs)).add f2)])
    (ws := [(od, 24), (os, 24), (ox, 24)])
    (Pc := fun σ s => FormAddPre rt (formAddStack Sr) σ {} f2 none (s.forms.headD none))
    (Qc := fun σ s => FormAddPost rt (formAddStack Sr) σ {} f2 none (s.forms.headD none))
    (fun σ s => hadd _ σ _ _ _ _ le_rfl) hC hSr hBl hBal hA hstd hm hpc hF (fun w hw' => (hw w hw').2.1) hok hcv
    hrsp (fun q hq => by simp [GRecs.recs] at hq) (fun q hq => by simp [GRecs.recs] at hq)
    (fun d2 q hq => by rw [hBb] at hq; cases hq) (fun _ => rfl) (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_)
    (fun s hat => ?_) (Q := P) (fun d2 => by rw [hg]; exact hF.2.1) (X := Occ F m0 od)
    (fun σ s sk d2 hat _ hq _ => ?_)
  · obtain ⟨t, ht, hf1, -, hbs⟩ := hone s hat
    have hsl : (formBlocks none ++ formBlocks t).Sublist ([] ++ GShape.blocks (rF hz [(ox, f2)]) s) := by
      rw [List.nil_append, hbs]
      exact List.sublist_append_right _ _
    show FormAddPre rt (formAddStack Sr) σ {} f2 none (s.forms.headD none) st1.data
    rw [ht]
    exact add_pre hC hSr h16 hF16 hcs hrt hrsp1 hk0 hkm hdf hw hwp hrdi1 hrsi1 hrdx1 he0 FormRs.empty_sorted hf1
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsl.subset hx)), hnb x (hsl.subset hx)⟩)
      ((live_pairwise hrt hperm).sublist hsl)
  · obtain ⟨t, ht, -, hat0, hbs⟩ := hone s hat
    refine ⟨_, formBlocks t, [], hat0, by rw [hbs]; exact List.perm_append_comm, hbl _, fun σ d2 hq => ?_⟩
    beta_reduce at hq
    rw [ht] at hq
    obtain ⟨σ', n', hpost, hform, hswap, hhand, -, -, -, hno, hdf2, hhk⟩ := hq
    refine ⟨σ', formBlocks n', _, hpost, fun x h => ?_, fun x h hg => ?_,
      ⟨_, _, [], hswap, List.Perm.of_eq (List.append_nil _).symm, List.Perm.of_eq (List.append_nil _).symm⟩,
      fun b hb i hi => ((hhand b hb).2.2 i hi).1, hdf2, hhk, fun _ hat2 => ?_⟩
    · rcases h with h | h | h | h
      · exact .inl ⟨(od, 24), List.mem_cons_self, by rw [← hrdi1]; exact h⟩
      · exact .inl ⟨(os, 24), List.mem_cons_of_mem _ List.mem_cons_self, by rw [← hrsi1]; exact h⟩
      · exact .inl ⟨(ox, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          by rw [← hrdx1]; exact h⟩
      · exact .inr h
    · rcases h with h | h | h | h
      · exact hno x ⟨(reg st1.data .rdi, 24), List.mem_cons_self, h⟩
      · exact hno x ⟨(reg st1.data .rsi, 24), List.mem_cons_of_mem _ List.mem_cons_self, h⟩
      · exact hno x ⟨(reg st1.data .rdx, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
      · exact absurd h hg
    · obtain ⟨h1, h2⟩ := hat2.push (o := od) (by rw [off, ← hrdi1]; exact hform) fun hd => absurd hd hoz
      exact ⟨_, h1, h2 ▸ List.perm_append_comm⟩
  · obtain ⟨t, ht, -, -, -⟩ := hone s hat
    beta_reduce at hq
    rw [ht] at hq
    obtain ⟨σ', n', -, hform, -, -, -, -, hocc', -, -⟩ := hq
    refine RecOK.of_post (f := (({} : FormRs)).add f2) (t := n') ?_ (hocc' trivial) hne
    rw [off, ← hrdi1]
    exact hform

/-- **`prod(a, b, e)`** into the frame's `o`, from `A` to `B`, the leaf before the call done (`hF`): a record, the
sum's `Occ` kept. -/
theorem mv_prod (hprod : ProdSpec rt Sr) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S)
    (h16 : (rspOf m0).toNat % 16 = 8) (hF16 : F % 16 = 0) {areas : List (BitVec 64 × Nat)}
    (hcs : FlushesConstsAt σ0 S areas m0) {A B : Cut2} (hAd : DirtyOk F A = true) {p : Nat} (hBl : B.rs.length ≤ p)
    (hBal : B.aliases = []) (hBb : B.bounds = []) {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtF k F S σ0 m0 A P0 g st) (hstd : RegsOk F N σ0 S m0 A g)
    (hbl : ∀ L, BlkIn N A g L) {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call prodLabel B.i))
    (hF : Held rt σ0 m0 F P (rF hz fs) [] g st1.data) {oc : Nat} {fc : FormRs} (hr0 : (oc, fc) ∈ fs)
    (hne : fc.terms ≠ []) (hX : Occ F m0 oc st1.data) {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ F + 8) (hoz : o ∉ hz)
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [] [] A B p Sy lim [(0, o, o + 24)] [] = true) (hlo : LimOk A lim = true)
    (hcv : (A.dirty ++ lim ++ [(0, o, o + 24)]).all (coveredP σs (exOf [] []) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (.ptr 0 o)) {a b e : Nat}
    (hrsi : (reg st1.data .rsi).toNat = a) (hrdx : (reg st1.data .rdx).toNat = b) (hrcx : (reg st1.data .rcx).toNat = e)
    (hrec : ∀ q ∈ fs, q.1 + 24 ≤ F + 8 ∧ (q.1 + 24 ≤ o ∨ o + 24 ≤ q.1)) {Q : (Nat → BitVec 64) → Prop}
    (hQ : ∀ d2, P g → Q (gC σs [] [] (A.envAt k g st.data) d2)) :
    Eventually (step1 Host.exe) (fun st2 => AtStop st2 ∨ ∃ g', AtF k F S σ0 m0 B
      (fun g d => Held rt σ0 m0 F Q (rF hz (fs ++ [(o, prod a b e)])) [] g d ∧ Occ F m0 oc d) g' st2) st1 := by
  have hwi := callOk2_within hok
  have hkm := keptMine_leaf hC hA hAd hm hwi hlo
  have hrdi1 : reg st1.data .rdi = frB F m0 + BitVec.ofNat 64 o := (hm.regs .rdi _ hrdi).trans (hstd.ptr o)
  refine held_callX (l := prodLabel) (B := B) (σs := σs) (res := []) (padF := fun _ => []) (r := rF hz fs)
    (rk := rF hz fs) (r' := { rF hz fs with fs := fs ++ [(o, prod a b e)] }) (ws := [(o, 24)])
    (Pc := fun σ _ => ProdPre rt Sr σ) (Qc := fun σ _ => ProdPost rt Sr σ) (fun σ _ => hprod σ) hC hSr hBl hBal hA hstd
    hm hpc hF (by simpa using ho') hok hcv hrsp (fun q hq w hw' => ?_) (recsIn_rF fun q hq => (hrec q hq).1)
    (fun d2 q hq => by rw [hBb] at hq; cases hq) (fun _ => rfl) (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_)
    (fun s hat => ⟨s, [], [], hat, .refl _, hbl _, fun σ d2 hq => ?_⟩) (Q := Q) (fun d2 => hQ d2 hF.2.1)
    (X := Occ F m0 oc) (fun σ s sk d2 hat hsk hq hat2 => ?_)
  · rw [recs_rF] at hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    rw [List.mem_singleton.mp hw']
    exact (hrec q' hq').2
  · obtain ⟨h16', hret⟩ := ret_callee hC h16 hF16 hrt hrsp1
    have hc' := consts_frame hC hSr hrsp1 hrt hkm hcs (ws := [(o, 24)]) (by simpa using ho') (bl := []) (d0 := st1.data)
      nofun
    simp only [frameAreas, List.map_cons, List.map_nil, List.append_nil] at hc'
    obtain ⟨hT1, -, hTo1⟩ := hc'.2 clmulRodata (by simp)
    obtain ⟨hT2, -, hTo2⟩ := hc'.2 squareRodata (by simp)
    show ProdPre rt Sr σ st1.data
    unfold ProdPre
    rw [hrdi1]
    refine ⟨callee_rtPre_rt hC hSr hrsp1 hk0 hrt, hdf, h16', hret, fun i hi => ?_,
      frameRegion hC hSr hrsp1 hrt ho ho', hc'.1, fun t ht => (List.mem_append.mp ht).elim (hT1 t) (hT2 t),
      fun t ht => (List.mem_append.mp ht).elim (hTo1 t) (hTo2 t)⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hfb := frame_byte hC (j := o + i) (by omega)
    exact hk0.getRt hfb.2.1 hfb.1
  · obtain ⟨σ', n, hpost, hform, hNB, hno, -, hdf2, hhk⟩ := hq
    rw [hrsi, hrdx, hrcx, hrdi1] at hform
    refine ⟨σ', _, _, hpost.give _, fun a h => .inl ⟨(o, 24), List.mem_singleton_self _, by rw [← hrdi1]; exact h⟩,
      fun a h _ => hno a ⟨_, List.mem_singleton_self _, h⟩,
      ⟨[], _, [], ⟨σ.live, .refl _, hNB.2.2⟩, .refl _, by rw [List.append_nil]⟩,
      fun b hb i hi => ((hNB.1 b hb).2.2 i hi).1.imp_right (Or.imp_right False.elim), hdf2, hhk, fun _ hat2 => ?_⟩
    obtain ⟨h1, h2⟩ := hat2.push (o := o) (by rw [off]; exact hform) fun h => absurd h hoz
    exact ⟨_, h1, h2 ▸ List.perm_append_comm⟩
  · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hr0
    -- the sum's record is kept: its tree, nonempty, stays occupied
    have hk : ∀ s', GAt (rF hz fs) st1.data.dmem (frB F m0) s' → GAt (rF hz fs) d2.dmem (frB F m0) s' →
        Occ F m0 oc d2 := fun s' h h' => by
      have := recok_keep (r := rF hz fs) h h' hi (by rw [he]; exact hne) (by rw [he]; exact hX)
      rw [he] at this
      exact this
    exact hk sk hsk hat2

end

end

end ProverAsm.Bus.X64.LayoutTables.Memory
