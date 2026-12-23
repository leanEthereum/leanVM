module

public import ProverAsm.Layout.FillJob.Block.SiteNext
public import ProverAsm.Layout.FillJob.Block.Op

/-!
# The fills' block closures: a site's walks

For a table whose sites' cuts have the shared layout (`Block.SiteNext`), the walks from a site's cuts:

- `gA_step`: from a cut with site `s`'s value, `gpow`'s length `L` tested `≤` the next index `nx`: the leaves
  `OnceLock::initialize`'s call, `TABLES` built, `gpow[x]`'s load, at site `s + 1`'s start (`SiteIn`);
- `nB_step`: the same, the length tested `>`: the leaves `gpow[x]`'s load, the call (none when `TABLES` is built),
  `TABLES` built;
- `c_step`: from `TABLES` built, a panic for an index out of bounds, `TABLES[0][x]`'s load (`x < 2^16`) or past
  `clmul`'s call;
- `i_step`: from `OnceLock::initialize`'s return, `TABLES` built.

The table gives site `s + 1`'s row facts from site `s`'s and the edge's ghosts (`NextTF`): the edge keeps `kp`, sets
`nl` (site `s`'s value, the next index).
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Layout.GPowInit (GPowInitSpec gPowInitializeLabel)
open ProverAsm.Bus.X64.LayoutTables (ClmulPost ClmulSpec clmulLabel)

@[expose] public section

theorem svKeep_app {σ : List (Nat × Sym)} {l1 l2 : List Nat} : svKeep σ (l1 ++ l2) = (svKeep σ l1 && svKeep σ l2) :=
  List.all_append

theorem svIs_app {σ : List (Nat × Sym)} {l1 l2 : List (Nat × Sym)} :
    svIs σ (l1 ++ l2) = (svIs σ l1 && svIs σ l2) :=
  List.all_append

/-- `TABLES`' buffers, as an edge that sets them gives them. -/
theorem tIs_of [Kraken.Labels] {σ : List (Nat × Sym)} {E : Env} (h : svIs σ tIs = true) :
    gOf σ E 40 = E.load 5 8 8 ∧ gOf σ E 41 = E.load 5 32 8 :=
  ⟨gOf_svIs (x := 40) (e := .load 5 8 8) h (by simp [tIs]), gOf_svIs (x := 41) (e := .load 5 32 8) h (by simp [tIs])⟩

/-- `gpow`'s length at a site's `gpow[x]` load (ghost 43), but at the last site. -/
theorem len43 [Kraken.Labels] {B : Blk} {xv : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : PhaseF B xv false 0 g d) (hlen : B.a.gpow.size < 2 ^ 64) : g 43 = BitVec.ofNat 64 B.a.gpow.size :=
  BitVec.eq_of_toNat_eq (by rw [h.2.1 rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen])

section
variable [Host]

/-- **At site `s`'s start**: its `gpow[x]` load `Bg`, `TABLES` built `Bc`, or after `OnceLock::initialize` `Bi`, the
row the one at `g` (ghost 26). -/
def SiteIn (sh : Shape) (K : Sites) (B : Blk) (k s : Nat) (Bg Bc Bi : Cut2) (g : Nat → BitVec 64)
    (st : MachineState) : Prop :=
  ∃ g', (At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bg (AtSite sh K B s 0) g' st ∨
    At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bc (AtSite sh K B s 1) g' st ∨
    At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bi (AtSite sh K B s 2) g' st) ∧
    g' 26 = g 26

end

/-- **Site `s + 1`'s row facts** from row `j`'s facts `R j` at the leaf's start `E`: the edge keeping `kp`, setting `nl`,
the bytes the claims read kept. -/
def NextTF [Kraken.Labels] (K : Sites) (B : Blk) (s : Nat) (R : Nat → Prop) (kp : List Nat) (nl : List (Nat × Sym))
    (E : Env) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ j, R j → ∀ (g' : Nat → BitVec 64) (d' : MachineData), (∀ x ∈ kp, g' x = g x) →
    (∀ q ∈ nl, g' q.1 = q.2.eval E) → (∀ q, B.a.reads q → d'.dmem.get? q = d.dmem.get? q) → K.TF B j (s + 1) g' d'

section
variable [Host] {code : List Directive} {sh : Shape} {K : Sites} {k : Nat} {B : Blk} {A : Cut2}
  {g : Nat → BitVec 64} {st : MachineState}

/-- `TABLES`' buffers at a `TABLES[0][x]` load, whose region 7 is `TABLES[0]`: kept (40), and set (41). -/
theorem tIs_lo (hL : LoCut sh A) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) H A P g st) {σ : List (Nat × Sym)}
    (hk : svKeep σ [40] = true) (h : svIs σ [(41, .load 5 32 8)] = true) :
    gOf σ (A.envAt k g st.data) 40 = (A.envAt k g st.data).load 5 8 8 ∧
      gOf σ (A.envAt k g st.data) 41 = (A.envAt k g st.data).load 5 32 8 := by
  refine ⟨(gOf_svKeep hk (List.mem_singleton_self _)).trans ?_, gOf_svIs h (List.mem_singleton_self _)⟩
  have hal : (A.envAt k g st.data).load 5 8 8 = (A.envAt k g st.data).base 7 + BitVec.ofInt 64 0 :=
    hA.m.aliases (.load 5 8 8) 7 0 (alias_of hL.2.2.2.2.1 (by simp [siteAl, List.lookup]; rfl))
  rw [hal, ofInt_zero, BitVec.add_zero, base_of (v := 40) (n := 524288) (by rw [hL.2.1]; rfl)]
  rfl

/-- **From a cut with site `s`'s value, `gpow`'s length tested `≤` the next index**: site `s + 1`'s start. -/
theorem gA_step (X : SiteIx sh K) (hp : Placed code k) (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {Sc : Nat}
    (hgi : GPowInitSpec B.rt Sc) (hSc : Sc + 8 ≤ B.S) {A Bg Bc Bi : Cut2} (hc : sh.IsCut A = true)
    (hborn : A.born = []) (hret : A.ret = Bi.i) {s : Nat} (hBg : GCut sh Bg (X.idx (s + 1)))
    (hBc : CCut sh Bc (X.idx (s + 1))) (hBi : ICut sh Bi) {jt : List (Nat × Nat)} {cs : List Nat} {L nx : Sym}
    {S0 S1 S2 : SState} {σ0 σ1 σ2 : List (Nat × Sym)}
    (hw : run code jt cs A.i A.S = some
      [⟨[(onceS, true), (leS L nx, true)], S0, .call gPowInitializeLabel Bi.i⟩,
        ⟨[(onceS, false), (leS L nx, true)], S1, .at Bc.i⟩,
        ⟨[(leS L nx, false)], S2, .at Bg.i⟩])
    (he : (callOk2 σ0 [] [] A Bi 7 S0 (dirtyAll sh.fs) [(5, 0, 56)] [] && edgeOk2 σ1 A Bc 7 S1 (dirtyAll sh.fs) &&
      edgeOk2 σ2 A Bg 7 S2 (dirtyAll sh.fs)) = true)
    (hf : (sh.frameOk true S0 && sh.frameOk true S1 && sh.frameOk true S2) = true)
    (hrsp : S0.reg .rsp = some (.ptr 0 0)) {kp : List Nat} {nl : List (Nat × Sym)}
    (hk : (svKeep σ0 (rowKeep ++ kp) && svKeep σ1 (rowKeep ++ kp) && svKeep σ2 (rowKeep ++ kp)) = true)
    (his : (svIs σ0 nl && svIs σ1 (nl ++ tIs) && svIs σ2 (nl ++ gIs nx L (s + 1 == K.last))) = true)
    {P : (Nat → BitVec 64) → MachineData → Prop} {R : Nat → Prop}
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (hP : Gh sh B g ∧ Com sh B st.data ∧ ∃ j, RowF sh B j g st.data ∧ R j)
    (hL : ∀ j, R j → L.eval (A.envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size)
    (hnx : ∀ j, R j → nx.eval (A.envAt k g st.data) = BitVec.ofNat 64 (K.x B j (s + 1)) ∧ K.x B j (s + 1) < 2 ^ 64)
    (hT : NextTF K B s R kp nl (A.envAt k g st.data) g st.data) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SiteIn sh K B k (s + 1) Bg Bc Bi g st') st := by
  simp only [svKeep_app, svIs_app, Bool.and_eq_true] at he hf hk his
  obtain ⟨⟨e0, e1⟩, e2⟩ := he
  obtain ⟨⟨f0, f1⟩, f2⟩ := hf
  obtain ⟨⟨⟨r0, q0⟩, r1, q1⟩, r2, q2⟩ := hk
  obtain ⟨⟨i0, i1, t1⟩, i2, n2⟩ := his
  obtain ⟨hgh, hcom, j, hrow, hR⟩ := hP
  set E := A.envAt k g st.data with hE
  obtain ⟨gb, -, -, hlen, -⟩ := gpow_cut hpre hS8 hc hA hgh.2.2.1
  have hcnd : (leS L nx).eval E = decide (B.a.gpow.size ≤ K.x B j (s + 1)) :=
    leCond_eval (hL j hR) (hnx j hR).1 hlen (hnx j hR).2
  obtain ⟨v, hw0, hb0, hon⟩ := once_cut (k := k) hc hgh.2.2.2.2 hcom
  have tf : ∀ {σ : List (Nat × Sym)}, svKeep σ kp = true → svIs σ nl = true → ∀ d' : MachineData,
      (∀ q, B.a.reads q → d'.dmem.get? q = st.data.dmem.get? q) → K.TF B j (s + 1) (gOf σ E) d' :=
    fun hq hi d' hrd => hT j hR _ d' (fun x hx => gOf_svKeep hq hx) (fun q hq => gOf_svIs hi hq) hrd
  refine At2.walk hp hA hw ⟨by show (Host.addrOf (k + A.ret)).toBitVec = _; rw [hret], trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, ⟨c0, c1, _⟩, hpc⟩ => ?_, fun st' ⟨hm, ⟨c0, c1, _⟩, hpc⟩ => ?_,
      fun st' ⟨hm, ⟨c1, _⟩, hpc⟩ => ?_, trivial⟩
  · have hv0 : v ≠ 0 := by have := hon.symm.trans c0; simpa using this
    exact (next_i X hpre hS8 hgi hSc hc hborn hBi hA hgh hcom hrow hm hpc f0 hrsp e0 r0 hw0 hv0
      (of_decide_eq_true (hcnd.symm.trans c1)) (tf q0 i0)).mono fun _ h =>
        h.elim (fun h => .inr ⟨_, .inr (.inr h), gOf_svKeep r0 (by decide)⟩) .inl
  · have hv0 : v = 0 := by have := hon.symm.trans c0; simpa using this
    have hT2 := tIs_of (E := E) t1
    exact .done _ (.inr ⟨_, .inr (.inl (next_c X hpre hS8 hc hBc hA hgh hcom hrow hm hpc e1 le_rfl f1 r1 hT2.1 hT2.2
      (hb0 hv0) (of_decide_eq_true (hcnd.symm.trans c1)) (tf q1 i1 _))), gOf_svKeep r1 (by decide)⟩)
  · exact .done _ (.inr ⟨_, .inl (next_g X hpre hS8 hc (by omega) hBg hA hgh hcom hrow hm hpc e2 f2 r2 n2
      (hnx j hR).1 (hL j hR) (Nat.lt_of_not_le (of_decide_eq_false (hcnd.symm.trans c1))) (tf q2 i2 _)),
      gOf_svKeep r2 (by decide)⟩)

/-- **From a cut with site `s`'s value, `gpow`'s length tested `>` the next index**: site `s + 1`'s start. -/
theorem nB_step (X : SiteIx sh K) (hp : Placed code k) (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {Sc : Nat}
    (hgi : GPowInitSpec B.rt Sc) (hSc : Sc + 8 ≤ B.S) {A Bg Bc Bi : Cut2} (hc : sh.IsCut A = true)
    (hret : A.ret = Bi.i) {s : Nat} (hBg : GCut sh Bg (X.idx (s + 1))) (hBc : CCut sh Bc (X.idx (s + 1)))
    (hBi : ICut sh Bi) {jt : List (Nat × Nat)} {cs : List Nat} {L nx : Sym} {S0 S1 S2 : SState}
    {σ0 σ1 σ2 : List (Nat × Sym)}
    {R : Nat → Prop} (hcall : (∀ j, R j → Built st.data.dmem) ∨
      (A.born = [] ∧ S1.reg .rsp = some (.ptr 0 0)))
    (hw : run code jt cs A.i A.S = some
      [⟨[(gtS L nx, true)], S0, .at Bg.i⟩,
        ⟨[(onceS, true), (gtS L nx, false)], S1, .call gPowInitializeLabel Bi.i⟩,
        ⟨[(onceS, false), (gtS L nx, false)], S2, .at Bc.i⟩])
    {p2 : Nat} (he : (edgeOk2 σ0 A Bg 7 S0 (dirtyAll sh.fs) &&
      callOk2 σ1 [] [] A Bi 7 S1 (dirtyAll sh.fs) [(5, 0, 56)] [] && edgeOk2 σ2 A Bc p2 S2 (dirtyAll sh.fs)) = true)
    (hp2 : 7 ≤ p2) (hf : (sh.frameOk true S0 && sh.frameOk true S1 && sh.frameOk true S2) = true)
    {kp : List Nat} {nl : List (Nat × Sym)}
    (hk : (svKeep σ0 (rowKeep ++ kp) && svKeep σ1 (rowKeep ++ kp) && svKeep σ2 (rowKeep ++ kp)) = true)
    (his : (svIs σ0 (nl ++ gIs nx L (s + 1 == K.last)) && svIs σ1 nl && svIs σ2 nl) = true)
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) A P g st)
    (hP : Gh sh B g ∧ Com sh B st.data ∧ ∃ j, RowF sh B j g st.data ∧ R j)
    (hT2 : gOf σ2 (A.envAt k g st.data) 40 = (A.envAt k g st.data).load 5 8 8 ∧
      gOf σ2 (A.envAt k g st.data) 41 = (A.envAt k g st.data).load 5 32 8)
    (hL : ∀ j, R j → L.eval (A.envAt k g st.data) = BitVec.ofNat 64 B.a.gpow.size)
    (hnx : ∀ j, R j → nx.eval (A.envAt k g st.data) = BitVec.ofNat 64 (K.x B j (s + 1)) ∧ K.x B j (s + 1) < 2 ^ 64)
    (hT : NextTF K B s R kp nl (A.envAt k g st.data) g st.data) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ SiteIn sh K B k (s + 1) Bg Bc Bi g st') st := by
  simp only [svKeep_app, svIs_app, Bool.and_eq_true] at he hf hk his
  obtain ⟨⟨e0, e1⟩, e2⟩ := he
  obtain ⟨⟨f0, f1⟩, f2⟩ := hf
  obtain ⟨⟨⟨r0, q0⟩, r1, q1⟩, r2, q2⟩ := hk
  obtain ⟨⟨⟨i0, n0⟩, i1⟩, i2⟩ := his
  obtain ⟨hgh, hcom, j, hrow, hR⟩ := hP
  set E := A.envAt k g st.data with hE
  obtain ⟨gb, -, -, hlen, -⟩ := gpow_cut hpre hS8 hc hA hgh.2.2.1
  have hcnd : (gtS L nx).eval E = decide (K.x B j (s + 1) < B.a.gpow.size) :=
    gtCond_eval (hL j hR) (hnx j hR).1 hlen (hnx j hR).2
  obtain ⟨v, hw0, hb0, hon⟩ := once_cut (k := k) hc hgh.2.2.2.2 hcom
  have tf : ∀ {σ : List (Nat × Sym)}, svKeep σ kp = true → svIs σ nl = true → ∀ d' : MachineData,
      (∀ q, B.a.reads q → d'.dmem.get? q = st.data.dmem.get? q) → K.TF B j (s + 1) (gOf σ E) d' :=
    fun hq hi d' hrd => hT j hR _ d' (fun x hx => gOf_svKeep hq hx) (fun q hq => gOf_svIs hi hq) hrd
  refine At2.walk hp hA hw ⟨trivial, by show (Host.addrOf (k + A.ret)).toBitVec = _; rw [hret], trivial, trivial⟩
    ⟨fun st' ⟨hm, ⟨c0, _⟩, hpc⟩ => ?_, fun st1 ⟨hm, ⟨c0, c1, _⟩, hpc⟩ => ?_,
      fun st' ⟨hm, ⟨c0, c1, _⟩, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inr ⟨_, .inl (next_g X hpre hS8 hc (by omega) hBg hA hgh hcom hrow hm hpc e0 f0 r0 n0
      (hnx j hR).1 (hL j hR) (of_decide_eq_true (hcnd.symm.trans c0)) (tf q0 i0 _)),
      gOf_svKeep r0 (by decide)⟩)
  · have hv0 : v ≠ 0 := by have := hon.symm.trans c0; simpa using this
    have hle := Nat.le_of_not_lt (of_decide_eq_false (hcnd.symm.trans c1))
    rcases hcall with hB | ⟨hborn, hrsp⟩
    · exact absurd (hw0.2.symm.trans (hB j hR).2) hv0
    · exact (next_i X hpre hS8 hgi hSc hc hborn hBi hA hgh hcom hrow hm hpc f1 hrsp e1 r1 hw0 hv0 hle
        (tf q1 i1)).mono fun _ h => h.elim (fun h => .inr ⟨_, .inr (.inr h), gOf_svKeep r1 (by decide)⟩) .inl
  · have hv0 : v = 0 := by have := hon.symm.trans c0; simpa using this
    exact .done _ (.inr ⟨_, .inr (.inl (next_c X hpre hS8 hc hBc hA hgh hcom hrow hm hpc e2 hp2 f2 r2 hT2.1 hT2.2
      (hb0 hv0) (Nat.le_of_not_lt (of_decide_eq_false (hcnd.symm.trans c1))) (tf q2 i2 _))),
      gOf_svKeep r2 (by decide)⟩)

/-- **From after `OnceLock::initialize`'s return**: `TABLES` built. -/
theorem i_step (X : SiteIx sh K) (hp : Placed code k) (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {Bi Bc : Cut2} {s : Nat}
    (hBi : ICut sh Bi) (hBc : CCut sh Bc (X.idx s)) {jt : List (Nat × Nat)} {cs : List Nat}
    {cnd : List (SBool × Bool)} {Sy : SState} {σ : List (Nat × Sym)}
    (hw : run code jt cs Bi.i Bi.S = some [⟨cnd, Sy, .at Bc.i⟩])
    (hok : edgeOk2 σ Bi Bc 7 Sy (dirtyAll sh.fs) = true) (hf : sh.frameOk true Sy = true)
    (hkeep : svKeep σ (rowKeep ++ K.keep) = true) (his : svIs σ tIs = true)
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bi (AtSite sh K B s 2) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bc (AtSite sh K B s 1) g' st' ∧
        g' 26 = g 26) st := by
  simp only [svKeep_app, Bool.and_eq_true] at hkeep
  obtain ⟨hgh, hcom, j, hrow, hTF, hle, hb⟩ := hA.p
  have hT2 := tIs_of (E := Bi.envAt k g st.data) his
  refine At2.walk hp hA hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, next_c X hpre hS8 hBi.1 hBc hA
    hgh hcom hrow hm hpc hok le_rfl hf hkeep.1 hT2.1 hT2.2 hb hle
    fun hrd => K.move hTF (fun x hx => gOf_svKeep hkeep.2 hx) hrd, gOf_svKeep hkeep.1 (by decide)⟩, trivial⟩

/-- **From `TABLES` built**: a stop, `TABLES[0][x]`'s load (`x < 2^16`) or past `clmul`'s call. -/
theorem c_step (X : SiteIx sh K) (hp : Placed code k) (hpre : B.Pre sh) (hS8 : 8 ≤ B.S) {Sc : Nat} (hcl : ClmulSpec Sc)
    (hSc : Sc + 8 ≤ B.S) {Bc Bl Br : Cut2} {s : Nat} (hs : 1 ≤ s) (hBc : CCut sh Bc (X.idx s)) (hBl : LoCut sh Bl)
    (hBr : ICut sh Br) (hret : Bc.ret = Br.i) (hk45 : ∀ x ∈ K.keep, x ≠ 44 ∧ x ≠ 45) {d : Nat}
    (hstop : ∀ st : MachineState, st.pc = Host.addrOf (k + d) → 8 ≤ (rspOf st.data).toNat →
      Mapped st.data.dmem (rspOf st.data - 8#64) 8 → Eventually (step1 Host.exe) AtStop st)
    (h0 : 0 < sh.frameSize) {jt : List (Nat × Nat)} {cs : List Nat} {S0 S1 S2 S3 S4 : SState}
    {σ1 σ4 : List (Nat × Sym)}
    (hw : run code jt cs Bc.i Bc.S = some
      [⟨[(leS (.load 5 16 8) (X.idx s), true), (c16 (X.idx s), true)], S0, .at d⟩,
        ⟨[(leS (.load 5 16 8) (X.idx s), false), (c16 (X.idx s), true)], S1, .at Bl.i⟩,
        ⟨[(leS (.load 5 16 8) (loIx (X.idx s)), true), (c16 (X.idx s), false)], S2, .at d⟩,
        ⟨[(leS (.load 5 40 8) (hiIx (X.idx s)), true), (leS (.load 5 16 8) (loIx (X.idx s)), false),
          (c16 (X.idx s), false)], S3, .at d⟩,
        ⟨[(leS (.load 5 40 8) (hiIx (X.idx s)), false), (leS (.load 5 16 8) (loIx (X.idx s)), false),
          (c16 (X.idx s), false)], S4, .call clmulLabel Br.i⟩])
    (he : (edgeOk2 σ1 Bc Bl 8 S1 (dirtyAll sh.fs) &&
      callOk2 σ4 [(.rax, 44), (.rdx, 45)] [] Bc Br 7 S4 (dirtyAll sh.fs) [] []) = true)
    (hf : (sh.frameOk true S0 && sh.frameOk true S1 && sh.frameOk true S2 && sh.frameOk true S3 &&
      sh.frameOk true S4) = true)
    (hst : S0.reg .rsp = some (.ptr 0 8) ∧ S2.reg .rsp = some (.ptr 0 8) ∧ S3.reg .rsp = some (.ptr 0 8))
    (hrsp : S4.reg .rsp = some (.ptr 0 0))
    (hargs : S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (loIx (X.idx s)) (.lit 8)) 8) ∧
      S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (hiIx (X.idx s)) (.lit 8)) 8))
    (hk : (svKeep σ1 (rowKeep ++ 40 :: K.keep) && svIs σ1 [(50, X.idx s)] && svKeep σ4 (rowKeep ++ K.keep)) = true)
    (hA : At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bc (AtSite sh K B s 1) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
      (At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bl (AtSite sh K B s 4) g' st' ∨
      At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Br (AtSite sh K B s 3) g' st') ∧
        g' 26 = g 26) st := by
  simp only [svKeep_app, Bool.and_eq_true] at he hf hk
  obtain ⟨e1, e4⟩ := he
  obtain ⟨⟨⟨⟨-, f1⟩, -⟩, -⟩, f4⟩ := hf
  obtain ⟨⟨⟨k1r, k1⟩, i1⟩, k4r, k4⟩ := hk
  have hc := hBc.1
  obtain ⟨hgh, hcom, j, hrow, hTF, hle, hb⟩ := hA.p
  have hg22 := hgh.2.2.2.2
  set E := Bc.envAt k g st.data with hE
  have hx : (X.idx s).eval E = BitVec.ofNat 64 (K.x B j s) := X.idx_eval E hs hTF rfl
  have hx32 := X.x_lt hpre hTF s
  have hc16 := c16_eval hx hx32
  have hj32 := row_lt32 hrow
  have stop : ∀ {S : SState} {st' : MachineState}, Match E S st'.data → S.reg .rsp = some (.ptr 0 8) →
      st'.pc = Host.addrOf (k + d) → Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g',
        (At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Bl (AtSite sh K B s 4) g' st' ∨
        At2 k B.m0 8 (OutB B.S sh.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) Br (AtSite sh K B s 3) g' st') ∧
          g' 26 = g 26) st' := fun hm hr hpc =>
    (stop_leaf h0 hc hA hm hr hstop hpc).mono fun _ h => .inl h
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial,
      by show (Host.addrOf (k + Bc.ret)).toBitVec = _; rw [hret], trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => stop hm hst.1 hpc, fun st' ⟨hm, ⟨_, c1, _⟩, hpc⟩ => ?_,
      fun st' ⟨hm, _, hpc⟩ => stop hm hst.2.1 hpc, fun st' ⟨hm, _, hpc⟩ => stop hm hst.2.2 hpc,
      fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- `x < 2^16`: `TABLES[0][x]`'s load
    have hx16 : K.x B j s < 2 ^ 16 := by
      have := of_decide_eq_true (hc16.symm.trans c1)
      omega
    set g' := gOf σ1 E with hg'
    have hkr : ∀ x ∈ rowKeep, g' x = g x := fun x hx => gOf_svKeep k1r hx
    have hkK : ∀ x ∈ 40 :: K.keep, g' x = g x := fun x hx => gOf_svKeep k1 hx
    have h50 : g' 50 = BitVec.ofNat 64 (K.x B j s) := (gOf_svIs i1 (List.mem_singleton_self _)).trans hx
    have hb' : Built st'.data.dmem := built_agree hb fun q hq => t56_leaf hpre hS8 hc hA hm f1 hq
    obtain ⟨σr, hrt⟩ := hcom.2.1
    obtain ⟨b0, hu0, -⟩ := tables_buf hpre hS8 hrt hb (k := 0) (by decide)
    have hu0' := t56_usize_agree (by decide) hu0 fun q hq => t56_leaf hpre hS8 hc hA hm f1 hq
    have a40 : g' 40 = b0 := by
      rw [hkK 40 (List.mem_cons_self ..)]
      have hal : E.load 5 8 8 = E.base 7 + BitVec.ofInt 64 0 :=
        hA.m.aliases (.load 5 8 8) 7 0 (alias_of hBc.2.2.2.2.1 (by simp [siteAl, List.lookup]; rfl))
      rw [ofInt_zero, BitVec.add_zero, tables_load hc hg22 hu0 rfl, base_of (v := 40) (n := 524288)
        (by rw [hBc.2.1]; rfl)] at hal
      exact hal.symm
    have hrd : ∀ q, B.a.reads q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h =>
      reads_move hpre hS8 hc hA hm f1 h
    have hTF' := K.move hTF (fun x hx => hkK x (List.mem_cons_of_mem _ hx)) hrd
    refine .done _ (.inr ⟨g', .inl (hA.next (B := Bl) hm hpc e1 (fresh2_none (by rw [hBl.2.1]; simp [baseRs]))
      (fun q hq => ?_) (fun q hq => ?_)
      (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hBl.1 (hkr 17 (by decide))
        (hkr 22 (by decide)) (fun q hq => hq) a h fun _ h => h)
      (site_of hgh hrow hkr (com_leaf hpre hS8 hc hA hcom hm f1) (buf_leaf hpre hc hA hrow.2.2.2.2 hm f1) hTF'
        ⟨hle, hb', h50, hx16⟩)), hkr 26 (by decide)⟩)
    · rw [hBl.2.2.2.2.1] at hq
      simp only [siteAl, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact siteAl_ok hBl.2.1 (X.row90 hTF')
      · show Env.load (Bl.envAt k g' st'.data) 5 8 8 = (Bl.envAt k g' st'.data).base 7 + BitVec.ofInt 64 0
        rw [ofInt_zero, BitVec.add_zero, base_of (v := 40) (n := 524288) (by rw [hBl.2.1]; rfl), a40,
          tables_load hBl.1 ((hkr 22 (by decide)).trans hg22) hu0' rfl]
    · rw [hBl.2.2.2.2.2] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · show (g' 26).toNat < 32
        rw [hkr 26 (by decide)]
        exact hj32
      · show (g' 50).toNat < 65536
        rw [h50, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hx16
  · -- `clmul`'s call
    have hal : ∀ (d : MachineData) x, x ∈ rowKeep ++ K.keep →
        Cfg.gC σ4 [(.rax, 44), (.rdx, 45)] [] E d x = g x := fun d x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · have : x ≠ 44 ∧ x ≠ 45 := by simp only [rowKeep, List.mem_cons, List.not_mem_nil, or_false] at hx; omega
        rw [gC_clmul this.1 this.2]
        exact gOf_svKeep k4r hx
      · rw [gC_clmul (hk45 x hx).1 (hk45 x hx).2]
        exact gOf_svKeep k4 hx
    have hrdi : reg st1.data .rdi = kWord (LeanVM.Parameters.g ^ (K.x B j s % 2 ^ 16)) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hargs.1]
      have := tables_arg (t := 0) hpre hS8 hBc hA hg22 hb hcom (by decide) (loIx_eval hx) (Nat.mod_lt _ (by decide))
      simpa using this
    have hrsi : reg st1.data .rsi = kWord (LeanVM.Parameters.g ^ (2 ^ 16 * (K.x B j s / 2 ^ 16))) := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hargs.2]
      have := tables_arg (t := 1) hpre hS8 hBc hA hg22 hb hcom (by decide)
        (by rw [hiIx_eval hx hx32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by omega)
      simpa using this
    refine (clmul_call hcl hSc hpre hS8 hc hBr.1 hA hcom hb (tables_born hpre hS8 hBc hA hg22 hb hcom) hm hpc f4
      hrsp rfl e4 (by rw [hBr.2.1]; simp [baseRs]) (fun d => hal d 17 (List.mem_append_left _ (by decide)))
      (fun d => hal d 22 (List.mem_append_left _ (by decide))) (fun st2 q hq => ?_) (fun st2 q hq => ?_)
      fun st2 hq hcom2 hb2 hbuf2 hrd2 => ?_).mono fun _ h => .inr ⟨_, .inr h, hal _ 26 (List.mem_append_left _ (by decide))⟩
    · rw [hBr.2.2.2.2.1] at hq
      simp only [siteAl, List.mem_singleton] at hq
      subst hq
      exact siteAl_ok hBr.2.1 (X.row90 (K.move hTF (fun x hx => hal st2.data x (List.mem_append_right _ hx))
        (fun _ _ => rfl)))
    · rw [hBr.2.2.2.2.2] at hq
      simp only [List.mem_singleton] at hq
      subst hq
      show (Cfg.gC σ4 [(.rax, 44), (.rdx, 45)] [] E st2.data 26).toNat < 32
      rw [hal st2.data 26 (List.mem_append_left _ (by decide))]
      exact hj32
    · obtain ⟨-, hrax, hrdx, -⟩ := hq
      refine site_of hgh hrow (fun x hx => hal st2.data x (List.mem_append_left _ hx)) hcom2 (hbuf2 hrow.2.2.2.2)
        (K.move hTF (fun x hx => hal st2.data x (List.mem_append_right _ hx)) hrd2) ⟨hle, hb2, ?_, ?_⟩
      · show st2.data.regs.get64 .rax = _
        rw [show st2.data.regs.get64 .rax = reg st2.data .rax from rfl, hrax, hrdi, hrsi]
      · show st2.data.regs.get64 .rdx = _
        rw [show st2.data.regs.get64 .rdx = reg st2.data .rdx from rfl, hrdx, hrdi, hrsi]

end

end

end ProverAsm.Layout.FillJob.Block
