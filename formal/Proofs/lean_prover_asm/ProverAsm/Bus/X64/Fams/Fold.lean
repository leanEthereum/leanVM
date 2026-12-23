module

public import ProverAsm.Bus.X64.Fams.Search
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Model.Gkr.Products.Rows
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Fams.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldAndMessageScalarClosure0

/-!
# `fold_and_message_scalar`'s task: into the fold

The fold writes the task's rows `2 first .. endRow` into the stage, sixteen pairs of rows (3072
bytes) at the local area's byte 712, element by element: row `2 first + e / 4`'s child `e % 4` at
element `e` (`stageVal`), the rest of the stage zero (`StageAt`). From the search's end `e1`
(`e1_step`): to the message part's start `ms` with no row, or to the fold's head `h`, its first
row `2 first`, no run read past the search's.

The head's invariant (`HQ`): the row `pos` (ghost 40) below the rows' end, the stage written up to
it, the runs read (`RunsAt`: RDI at run `j`, R13 at run `j - 1` when the run is kept, the flag's
bit 0 in RDX, ghost 41), the runs before the kept one ending at or before `pos`.
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_keep gOf_lookup add_toNat)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 eq64 ult64 shl4)
open ProverAsm.Bus.X64.LayoutTables (E_toBytes_length)
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

sym_walk wE1 := run code jumpTargets cuts e1.i e1.S

@[expose] public section

/-! ## The stage -/

/-- The task's row `row` folded into the stage: the identity in a run of `identity`. -/
def rowOut (values : Array E) (r : E) (identity : List (Nat × Nat)) (row : Nat) : Array E :=
  LayerState.foldRowStaged values r row (decide (Covered identity row))

/-- The stage's element `e` once written: child `e % 4` of the task's row `2 first + e / 4`. -/
def stageVal (values : Array E) (r : E) (identity : List (Nat × Nat)) (index e : Nat) : E :=
  (rowOut values r identity (32 * index + e / 4)).getD (e % 4) 0

/-- The stage at `a`: its first `n` elements `val`, the rest zero. -/
def StageAt (d : DataMem) (a : BitVec 64) (n : Nat) (val : Nat → E) : Prop :=
  ∀ e < 128, EsAt d (a + BitVec.ofNat 64 (24 * e)) [if e < n then val e else 0]

/-- The stage's address: the local area's byte 712. -/
def stg (g : Nat → BitVec 64) : BitVec 64 := g 22 + BitVec.ofNat 64 712

/-! ## The fold's facts -/

/-- The fold's addresses: RBX the stage less `96 · 2 first` (ghost 44), the stage's row pointer
(45), the runs' end (46), the rows' `Vec` (63), the challenge (64). -/
structure FA (identity : List (Nat × Nat)) (index : Nat) (m0 : MachineData) (g : Nat → BitVec 64) :
    Prop where
  g44 : g 44 = stg g - BitVec.ofNat 64 (3072 * index)
  g45 : g 45 = g 44 + BitVec.ofNat 64 64
  g46 : g 46 = runsP m0 + BitVec.ofNat 64 (16 * identity.length)
  g63 : g 63 = objA m0 3
  g64 : g 64 = objA m0 4

/-- The runs read: `j` of them (RDI, ghost 43, at run `j`), the last one kept when `keep` (R13,
ghost 42, at run `j - 1`); the runs before the kept one end at or before `pos`. -/
def RunsAt (identity : List (Nat × Nat)) (m0 : MachineData) (g : Nat → BitVec 64) (pos : Nat)
    (keep : Bool) : Prop :=
  ∃ j ≤ identity.length, g 43 = runsP m0 + BitVec.ofNat 64 (16 * j) ∧
    (keep = true → 1 ≤ j ∧ g 42 = runsP m0 + BitVec.ofNat 64 (16 * (j - 1))) ∧
    ∀ i < (if keep then j - 1 else j), (identity.getD i (0, 0)).2 ≤ pos

/-- The fold's head: the row `pos` (ghost 40) from `2 first`, below the rows' end; the runs read,
kept by RDX's bit 0 (ghost 41); the stage written up to `pos`. -/
def HQ (values : Array E) (r : E) (identity : List (Nat × Nat)) (index : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  32 * index ≤ (g 40).toNat ∧ (g 40).toNat < (g 33).toNat ∧
    RunsAt identity m0 g (g 40).toNat ((g 41).getLsbD 0) ∧
    StageAt d.dmem (stg g) (4 * ((g 40).toNat - 32 * index)) (stageVal values r identity index)

/-- The fold done: the stage written up to the rows' end. -/
def MQ (values : Array E) (r : E) (identity : List (Nat × Nat)) (index : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  StageAt d.dmem (stg g) (4 * ((g 33).toNat - 32 * index)) (stageVal values r identity index)

/-! ## The edges -/

/-- The fold's writes' ranges: the local area's first 712 bytes. -/
def limF : List (Nat × Nat × Nat) := [(7, 0, 712)]

/-- `3072 · index`, as the code computes it. -/
def m3072 : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.var 3) (.lit 10)) (.bin .mul .W64 (.bin .shl .W64 (.var 3) (.lit 10)) (.lit 2))

/-- The edge from `e1` to the head: the first row, no run kept, the fold's addresses. -/
def σH0 : List (Nat × Sym) :=
  [(44, .bin .sub .W64 (.ptr 7 712) m3072), (43, .bin .add .W64 (.var 62) (.bin .shl .W64 (.var 36) (.lit 4))),
    (42, .reg .r13), (40, row0), (41, .lit 0),
    (45, .bin .add .W64 (.lit 776) (.bin .add .W64 (.ptr 7 0) (.un .neg .W64 m3072))),
    (46, .bin .add .W64 (.var 62) (.bin .shl .W64 (.var 61) (.lit 4))), (63, .load 2 24 8), (64, .load 2 32 8)]

theorem eM0 : edgeOk2 [] e1 ms 17 wE1.S0 limF = true := by heavy_decide
theorem eH0 : edgeOk2 σH0 e1 h 17 wE1.S1 limF = true := by heavy_decide

theorem h_kinds : kindsOk h ksB 17 = true := by decide +kernel
theorem ms_kinds : kindsOk ms ksB 17 = true := by decide +kernel

end

/-! ## Arithmetic -/

public section

theorem toBytes_zero : E.toBytes 0 = List.replicate 24 0 := by decide

theorem writesWithin_of {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p Sy lim = true) : writesWithin Sy lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h; exact h.1.1.2

end

section
variable [Host] {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- The stage's bytes: from the local area's byte 712 to its end, below the frame. -/
theorem stg_toNat (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} (hf : Fixed m0 48 g) (h22 : g 22 = g 17 - BitVec.ofNat 64 3784) :
    (stg g).toNat = (rspOf m0).toNat - 3120 ∧ (g 22).toNat = (rspOf m0).toNat - 3832 := by
  have hst := TaskPre.stack hpre.1
  have t22 := g22_toNat hpre hS hf h22
  refine ⟨?_, t22⟩
  rw [stg, toNat_add_ofNat _ _ (by rw [t22]; omega), t22]
  omega

omit [Host] in
/-- Stage bytes no write of the leaf covers keep the stage. -/
theorem stage_keep {d d' : DataMem} {W : BitVec 64 → Prop} (hs : SameOutside d d' W) {a : BitVec 64}
    {n : Nat} {val : Nat → E} (h : StageAt d a n val)
    (hout : ∀ e < 128, ∀ i < 24, ¬W (a + BitVec.ofNat 64 (24 * e) + BitVec.ofNat 64 i)) :
    StageAt d' a n val := fun e he =>
  ⟨(h e he).1, fun i hi => by
    have hi' : i < 24 := by simpa [E_toBytes_length] using hi
    rw [hs _ (hout e he i hi')]; exact (h e he).2 i hi⟩

/-- **The stage zero** at a cut whose words are `stageZ`'s, its local area region 7 at ghost 22. -/
theorem stage_zero (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {c : Cut2} (hc : c.rs.take 17 = baseRs 3784) (hw : ∀ w ∈ stageZ, w ∈ c.words)
    {g : Nat → BitVec 64} {d : MachineData} (hm : Match (c.envAt k g d) c.S d) (hf : Fixed m0 48 g)
    (h22 : g 22 = g 17 - BitVec.ofNat 64 3784) (val : Nat → E) : StageAt d.dmem (stg g) 0 val := by
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hf h22
  have hst := TaskPre.stack hpre.1
  have hb7 : (c.envAt k g d).base 7 = g 22 := base_of hc (by decide)
  intro e he
  simp only [Nat.not_lt_zero, ite_false]
  refine ⟨by unfold NoWrap; simp only [List.length_singleton]; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun i hi => ?_⟩
  have hi' : i < 24 := by simpa [E_toBytes_length] using hi
  simp only [List.flatMap_singleton, toBytes_zero, List.getElem_replicate]
  have hmem : (⟨7, 712 + 8 * (3 * e + i / 8), 8, .lit 0⟩ : Write) ∈ c.words :=
    hw _ (List.mem_map.mpr ⟨3 * e + i / 8, List.mem_range.mpr (by omega), rfl⟩)
  have := hm.known _ hmem (i % 8) (show i % 8 < 8 by omega)
  rw [hb7] at this
  have ea : stg g + BitVec.ofNat 64 (24 * e) + BitVec.ofNat 64 i =
      g 22 + BitVec.ofNat 64 (712 + 8 * (3 * e + i / 8) + i % 8) := by
    rw [stg, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show 712 + (24 * e + i) = 712 + 8 * (3 * e + i / 8) + i % 8 by omega]
  rw [ea]
  exact this.trans (by simp [Sym.eval, Sym.byteOf])

/-- A byte of the stage is past the local area's first 712 bytes. -/
theorem stage_not_limF (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {c : Cut2} {loc : Nat} (hc : c.rs.take 17 = baseRs loc) {g : Nat → BitVec 64}
    {d : MachineData} (hf : Fixed m0 48 g) (h22 : g 22 = g 17 - BitVec.ofNat 64 3784) :
    ∀ e < 128, ∀ i < 24, ¬InLim (c.envAt k g d) limF (stg g + BitVec.ofNat 64 (24 * e) + BitVec.ofNat 64 i) := by
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hf h22
  have hst := TaskPre.stack hpre.1
  intro e he i hi ⟨q, hq, b, sz, hb, h1, h2⟩
  simp only [limF, List.mem_singleton] at hq
  subst hq
  have eb : b = g 22 := (base_get hc (by decide) hb).1
  rw [eb, t22] at h1 h2
  have e1 : (stg g + BitVec.ofNat 64 (24 * e)).toNat = (rspOf m0).toNat - 3120 + 24 * e := by
    rw [toNat_add_ofNat _ _ (by omega), ts]
  rw [toNat_add_ofNat _ _ (by omega), e1] at h1 h2
  dsimp only at h1 h2
  omega

end

/-! ## From the search's end -/

public section

theorem shl10 (x : BitVec 64) : BinOp.apply .shl .W64 x 10#64 = x <<< 10 := by
  simp [BinOp.apply, NativeRustcX64.Sym.low, ext, shiftCount, shiftMask]

theorem mul2 (x : BitVec 64) : BinOp.apply .mul .W64 x 2#64 = x * 2#64 := by
  simp [BinOp.apply, NativeRustcX64.Sym.low, ext]

theorem neg64 (x : BitVec 64) : UnOp.apply .neg .W64 x = -x := by
  simp [UnOp.apply, NativeRustcX64.Sym.low, ext]

theorem shl_ofNat (x : BitVec 64) (n : Nat) : x <<< n = BitVec.ofNat 64 (2 ^ n * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mul_comm]

/-- `3072 · index`, the code's way. -/
theorem m3072_eval [Kraken.Labels] {env : Env} : m3072.eval env = BitVec.ofNat 64 (3072 * (env.vars 3).toNat) := by
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.vars 3) 10#64)
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.vars 3) 10#64) 2#64) = _
  rw [add64, mul2, shl10, shl_ofNat]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The runs before the search's count end at or before `s`. -/
theorem takeWhile_end {l : List (Nat × Nat)} {s i : Nat}
    (hi : i < (l.takeWhile fun r => decide (r.2 ≤ s)).length) : (l.getD i (0, 0)).2 ≤ s := by
  have hp := List.takeWhile_prefix (p := fun r : Nat × Nat => decide (r.2 ≤ s)) (l := l)
  have hl : i < l.length := lt_of_lt_of_le hi hp.length_le
  have he := hp.getElem hi
  have hm := List.all_eq_true.mp (List.all_takeWhile (l := l) (p := fun r : Nat × Nat => decide (r.2 ≤ s))) _
    (List.getElem_mem hi)
  rw [he] at hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
  simpa using hm

end

section
variable [Host] {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- The fold's aliases: the rows' word's, the rows' `Vec`'s, the challenge's. -/
theorem fold_alias {B : Cut2} {loc : Nat} (hBr : B.rs.take 17 = baseRs loc) {g : Nat → BitVec 64}
    {d : MachineData} (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d)
    (h60 : g 60 = objA m0 1) (h63 : g 63 = objA m0 3) (h64 : g 64 = objA m0 4) :
    ∀ q ∈ foldAl, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact task_alias hBr hB h60 q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show g 63 = _ + BitVec.ofInt 64 0
    rw [base_of hBr (by decide), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h63]
    exact (hB.obj 3 (by decide)).symm
  · show g 64 = _ + BitVec.ofInt 64 0
    rw [base_of hBr (by decide), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h64]
    exact (hB.obj 4 (by decide)).symm

/-- **From the search's end**: to the message part with no row, or to the fold's head at its first
row, the stage zero. -/
theorem e1_step (hp : Placed code k) (hpre : FamsPre S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) e1
      (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
        TQ pairs rows index m0 g ∧ SQ identity m0 g ∧ Q80 identity index g) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g',
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) ms
        (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
          TQ pairs rows index m0 g ∧ MQ values r identity index g d) g' st' ∨
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) h
        (fun g d => Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d ∧
          TQ pairs rows index m0 g ∧ FA identity index m0 g ∧ HQ values r identity index m0 g d) g' st') st := by
  obtain ⟨hB, tq, sq, q80⟩ := hA.p
  have hf := hA.fixed
  obtain ⟨h16, hp59, -, hl⟩ := sizes hpre
  let env := e1.envAt k g st.data
  have hz := stage_zero (k := k) hpre hS (c := e1) rfl (fun w hw => List.mem_append_right _ (List.mem_append_right _ hw))
    hA.m hf hB.g22 (stageVal values r identity index)
  have e0 := row0_toNat (env := env) (g3_index hpre hf) (by omega)
  -- the stage kept along a leaf that writes only the local area's first 712 bytes
  have keep : ∀ {σ : List (Nat × Sym)} {B : Cut2} {Sy : SState} {st' : MachineState},
      Match env Sy st'.data → edgeOk2 σ e1 B 17 Sy limF = true → σ.lookup 22 = none →
      StageAt st'.data.dmem (stg (gOf σ env)) 0 (stageVal values r identity index) := fun {σ B Sy st'} hm hok h22 => by
    have e22 : stg (gOf σ env) = stg g := by rw [stg, stg, gOf_keep h22]; rfl
    rw [e22]
    exact stage_keep (hm.sameOutside_within hA.wf (writesWithin_of hok)) hz
      (stage_not_limF (k := k) hpre hS (c := e1) rfl hf hB.g22)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wE1 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no row: the message part
    obtain ⟨tq', -⟩ := tq_keep (σ := []) (env := env) rfl (by decide) tq sq
    refine .done _ ⟨_, .inl (fstep hpre hS hA (fun h => h.1) (A := e1) (B := ms) (locA := 3784) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc eM0 (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) ksB ms_kinds rfl
      (fun j b len hj hh => absurd (no_new (B := ms) rfl hj hh) id) (fun hB' => task_alias rfl hB' tq'.2.2)
      (fun q hq => by cases hq) ⟨tq', ?_⟩)⟩
    have hle : (g 33).toNat ≤ 32 * index := by
      have := hc.1
      change (CmpOp.apply .ult .W64 (g 33) (row0.eval env) || CmpOp.apply .eq .W64 (g 33) (row0.eval env)) = true
        at this
      rw [ult64, eq64, Bool.or_eq_true, e0] at this
      rcases this with h1 | h1
      · simp only [decide_eq_true_eq] at h1; omega
      · rw [beq_iff_eq.mp h1, e0]
    have := keep hm eM0 rfl
    intro e he
    have e33 : gOf [] env 33 = g 33 := rfl
    rw [e33, show 4 * ((g 33).toNat - 32 * index) = 0 by omega]
    exact this e he
  · -- the first row: the fold's head
    have hlt : 32 * index < (g 33).toNat := by
      have := hc.1
      change (CmpOp.apply .ult .W64 (g 33) (row0.eval env) || CmpOp.apply .eq .W64 (g 33) (row0.eval env)) = false
        at this
      rw [ult64, eq64, Bool.or_eq_false_iff, e0] at this
      obtain ⟨h1, h2⟩ := this
      have h2' : (g 33).toNat ≠ (row0.eval env).toNat := fun h =>
        absurd (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h)) (by simp [h2])
      rw [e0] at h2'
      simp only [decide_eq_false_iff_not] at h1
      omega
    obtain ⟨tq', -⟩ := tq_keep (σ := σH0) (env := env) rfl (by decide) tq sq
    have g40 : (gOf σH0 env 40).toNat = 32 * index := by rw [gOf_lookup (T := row0) rfl]; exact e0
    have g41 : gOf σH0 env 41 = 0#64 := rfl
    have hj := q80
    have hjl : (g 36).toNat ≤ identity.length := by rw [hj]; exact (List.takeWhile_sublist _).length_le
    have g43 : gOf σH0 env 43 = runsP m0 + BitVec.ofNat 64 (16 * (g 36).toNat) := by
      rw [gOf_lookup (T := .bin .add .W64 (.var 62) (.bin .shl .W64 (.var 36) (.lit 4))) rfl]
      show BinOp.apply .add .W64 (g 62) (BinOp.apply .shl .W64 (g 36) 4#64) = _
      rw [add64, shl4, shl_ofNat, sq.2]
      rfl
    have g22 : gOf σH0 env 22 = g 22 := rfl
    have g3 : (env.vars 3).toNat = index := g3_index hpre hf
    have g44 : gOf σH0 env 44 = stg (gOf σH0 env) - BitVec.ofNat 64 (3072 * index) := by
      rw [gOf_lookup (T := .bin .sub .W64 (.ptr 7 712) m3072) rfl, stg, g22]
      show BinOp.apply .sub .W64 (env.base 7 + BitVec.ofInt 64 712) (m3072.eval env) = _
      rw [sub64, m3072_eval, g3, base_of (c := e1) rfl (by decide)]
      rfl
    have fa : FA identity index m0 (gOf σH0 env) := by
      refine ⟨g44, ?_, ?_, ?_, ?_⟩
      · rw [g44, gOf_lookup (T := .bin .add .W64 (.lit 776) (.bin .add .W64 (.ptr 7 0) (.un .neg .W64 m3072))) rfl,
          stg, g22]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 776) (BinOp.apply .add .W64 (env.base 7 + BitVec.ofInt 64 0)
          (UnOp.apply .neg .W64 (m3072.eval env))) = _
        rw [add64, add64, neg64, m3072_eval, g3, base_of (c := e1) rfl (by decide),
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
          show BitVec.ofNat 64 776 = BitVec.ofNat 64 712 + BitVec.ofNat 64 64 by decide]
        show BitVec.ofNat 64 712 + BitVec.ofNat 64 64 + (g 22 + -BitVec.ofNat 64 (3072 * index)) =
          g 22 + BitVec.ofNat 64 712 - BitVec.ofNat 64 (3072 * index) + BitVec.ofNat 64 64
        rw [BitVec.sub_eq_add_neg]
        ac_rfl
      · rw [gOf_lookup (T := .bin .add .W64 (.var 62) (.bin .shl .W64 (.var 61) (.lit 4))) rfl]
        show BinOp.apply .add .W64 (g 62) (BinOp.apply .shl .W64 (g 61) 4#64) = _
        rw [add64, shl4, shl_ofNat, sq.2, sq.1]
        rfl
      · rw [gOf_lookup (T := .load 2 24 8) rfl]
        exact env_word (k := k) (A := e1) (loc := 3784) hpre (by omega) rfl hB hf (j := 3) (by decide)
      · rw [gOf_lookup (T := .load 2 32 8) rfl]
        exact env_word (k := k) (A := e1) (loc := 3784) hpre (by omega) rfl hB hf (j := 4) (by decide)
    refine .done _ ⟨_, .inr (fstep hpre hS hA (fun h => h.1) (A := e1) (B := h) (locA := 3784) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc eH0 (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) ksB h_kinds rfl
      (fun j b len hj hh => absurd (no_new (B := h) rfl hj hh) id)
      (fun hB' => fold_alias rfl hB' tq'.2.2 fa.g63 fa.g64)
      (fun q hq => by cases hq) ⟨tq', fa, by rw [g40], by rw [g40]; exact tq'.2.1 ▸ hlt, ?_, ?_⟩)⟩
    · refine ⟨(g 36).toNat, hjl, g43, by rw [g41]; exact nofun, fun i hi => ?_⟩
      rw [g41] at hi
      rw [g40]
      exact takeWhile_end (by rw [← hj]; simpa using hi)
    · rw [g40, Nat.sub_self, Nat.mul_zero]
      exact keep hm eH0 rfl

end

end ProverAsm.Bus.X64.Fams
