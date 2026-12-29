module

public import ProverAsm.Bus.X64.LayoutTables.Limb.Kit
public import ProverAsm.Bus.X64.LayoutTables.Limb.Off
public import ProverAsm.Bus.X64.LayoutTables.Limb.WE0
public import ProverAsm.Bus.X64.LayoutTables.Limb.WE1
public import ProverAsm.Bus.X64.LayoutTables.Recs.Callee
public import ProverAsm.Bus.X64.LayoutTables.VcJt

/-!
# `limb`: from `value_column`'s return to `layout_limb`

`value_column`'s result (`v_step`: no column, or `malloc(16)`), the key's buffer (`m1_step`), the key
`[min(val, column), max(val, column)]` and `malloc(544)` (`n1_step`), the leaf (`m2_step`), and the term
`prod(val, column, 0)` built inline, a record at the frame's 64 (`n2_step`). `value_column`, `malloc` are entered at
the frame's 16.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP)
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure6

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sm : Nat} {σ0 : RtState} {cell val inOdd fill : Nat}
  {e o : Option Nat} {high : Bool} {m0 : MachineData} {cp : Caps}

/-- The facts at a cut with no record, besides `GK` the facts `Q`, the blocks `pad` being filled. -/
abbrev HQ (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (cp : Caps) (val inOdd fill : Nat)
    (Q : (Nat → BitVec 64) → Prop) (r : GRecs) (pad : List (BitVec 64 × Nat)) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  Held rt σ0 m0 640 (fun g => GK m0 cp val inOdd fill g ∧ Q g) r pad g d

/-- `GK` kept from `g` to `g'` that agrees on `gkJ`. -/
theorem HQ.keep {Q Q' : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64}
    {d : MachineData} (h : HQ rt σ0 m0 cp val inOdd fill Q r pad g d) (hk : ∀ j ∈ gkJ, g' j = g j)
    (hQ : Q g → Q' g') : HQ rt σ0 m0 cp val inOdd fill Q' r pad g' d :=
  ⟨h.1, ⟨h.2.1.1.keep hk, hQ h.2.1.2⟩, h.2.2⟩

/-- `GK` of a `HMal`. -/
theorem gk_hmal {Q : (Nat → BitVec 64) → Prop} {r : GRecs} {pad : List (BitVec 64 × Nat)} {j n : Nat}
    {g : Nat → BitVec 64} {d : MachineData}
    (h : HMal rt σ0 m0 640 (fun g => GK m0 cp val inOdd fill g ∧ Q g) r pad j n g d) :
    GK m0 cp val inOdd fill g ∧ Q g := by
  rcases h with ⟨-, hF⟩ | ⟨-, hF⟩ <;> exact hF.2.1

omit [Host] in
theorem lit_toNat [Kraken.Labels] {env : Env} {x : Nat} (hx : x < 2 ^ 64) : ((Sym.lit x).eval env).toNat = x := by
  show (BitVec.ofNat 64 x).toNat = x
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

/-! ## `value_column` -/

/-- **From the entry to `value_column`'s return**, for a walk to `value_column(f, t, a)`. -/
theorem entry_call (hp : Placed code k) {Sv : Nat} (hvc : ValueColumnSpec Sv) (hSv : Sv + 624 ≤ S)
    (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp)
    (hS : 640 ≤ S) {c : Nat} (hcell : cell = c) {f t a : Nat} {Sy : SState}
    (hw : run code jt cuts (entry c high).i (entry c high).S = some [⟨[], Sy, .call valueColumnLabel 70⟩])
    (hregs : Sy.reg .rsp = some (.ptr 0 16) ∧ Sy.reg .rdi = some (.lit f) ∧ Sy.reg .rsi = some (.lit t) ∧
      Sy.reg .rdx = some (.lit a))
    (hok : callOk2 [(41, .lit high.toNat)] [(.rax, 46), (.rdx, 47)] [] (entry c high) cV 21 Sy [(0, 0, 640)]
      [(0, 0, 16)] [] = true)
    (hcv : ((entry c high).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
      (coveredP [(41, .lit high.toNat)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry c high) cV 21) = true)
    (hft : f < 2 ^ 64 ∧ t < 2 ^ 64 ∧ a < 2 ^ 64) (hargs : ValueColumnArgs f t a)
    (hv : valueColumnRs f t a = keccakLimbTermsRs c high) :
    Eventually (step1 Host.exe) (fun st => ∃ g, AtL k S σ0 m0 cV
      (HQ rt σ0 m0 cp val inOdd fill (fun g => OptIs (g 46) (g 47) (keccakLimbTermsRs c high)) (rL []) []) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hC := ctx h hS
  have hA := entry_at (k := k) h hcp hC hcell (held0 (cp := cp) h)
  have hstd := stdK h hcp hC hA rfl gk0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hregs
  have hF := Held.leaf hC hA hA.p hstd (blkIn21 (by rfl) rfl) hm (callOk2_within hok) (by rfl) rfl (by decide)
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hrsp1 : rspOf st1.data = frB 640 m0 + BitVec.ofNat 64 16 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hr0]
    exact hstd.ptr 16
  have hlit : ∀ (r : Reg64) (x : Nat), Sy.reg r = some (.lit x) → x < 2 ^ 64 → (reg st1.data r).toNat = x :=
    fun r x hx hlt => by rw [show reg st1.data r = _ from hm.regs r _ hx]; exact lit_toNat hlt
  have hrdi := hlit .rdi f hr1 hft.1
  have hrsi := hlit .rsi t hr2 hft.2.1
  have hrdx := hlit .rdx a hr3 hft.2.2
  obtain ⟨σ, s, hrt, -⟩ := hF.2.2.2
  have hkm : KeptMine σ0 S m0 st1.data := keptMine_leaf hC hA rfl hm (callOk2_within hok) rfl
  have hjt : VcJtAt st1.data Sv := by
    have hC' := ctx_sub hC (d := 16) (by decide)
    have hbuf := (h.2.2.2.2.2.2.2.2.2.2.2.1).1
    exact vcJt_below h.2.2.2.2.2.2.2.2.2.2.2.1 hC'.stack.1 (show Sv + (640 - 16) ≤ S by omega)
      (hrsp1.trans (frB_add hC (by decide))) fun i hi =>
      hkm _ (mine_of_region hC' hbuf.1 ⟨hbuf.2.1, hbuf.2.2⟩ h.2.2.2.2.2.2.2.2.2.2.2.2 (fun _ _ => not_inRegions_nil) hi)
  refine held_pureD (l := valueColumnLabel) hvc hC (d := 16) (by decide) (by omega) (B := cV) (p := 21) (by decide)
    rfl hA hstd hm hpc hF (fun _ _ => blkIn21 (by rfl) rfl) hok hcv hr0 (by decide)
    (fun q hq => by simp [GRecs.recs] at hq) (fun _ q hq => by cases hq)
    ⟨(callee_rtPre_rt (ctx_sub hC (d := 16) (by decide)) (show Sv + (640 - 16) ≤ S by omega)
      (hrsp1.trans (frB_add hC (by decide))) hk1 hrt).1, by rw [hrdi, hrsi, hrdx]; exact hargs, hjt⟩
    (fun d2 hq => ⟨hq.1, hq.2.2.1, hq.2.2.2⟩) fun d2 hq => ⟨(gk0 (high := high)).keep fun j hj => ?_, ?_⟩
  · simp only [gkJ, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have := hq.2.1
    rw [hrdi, hrsi, hrdx, hv] at this
    exact this

/-- **From the entry of cell 8 with `high`** (no lane, no term) to `layout_limb`'s cut. -/
theorem entry_edge8 (hp : Placed code k) (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0)
    (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp) (hS : 640 ≤ S) (hcell : cell = 8) (hhigh : high = true) :
    Eventually (step1 Host.exe) (fun st => ∃ g, AtL k S σ0 m0 (cT false)
      (HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL []) []) g st) ⟨m0, Host.addrOf k⟩ := by
  subst hhigh
  have hC := ctx h hS
  have hA := entry_at (k := k) h hcp hC hcell (held0 (cp := cp) h)
  have hstd := stdK h hcp hC hA rfl gk0
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wE8t ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ =>
    .done _ ⟨gOf [(41, .lit 1)] ((entry 8 true).envAt k (g0 m0 cp (true).toNat val inOdd fill) m0), ?_⟩, trivial⟩
  have hF := Held.leaf hC hA hA.p hstd (blkIn21 (by rfl) rfl) hm (edgeOk2_within e8t_edge) (by rfl) rfl (by decide)
  obtain ⟨σ, s, -, -, hnb, -⟩ := hA.p.2.2.2
  have e1 : (cT false).rs.length ≤ 21 := by decide
  have e2 : HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL []) []
      (gOf [(41, .lit 1)] ((entry 8 true).envAt k (g0 m0 cp (true).toNat val inOdd fill) m0)) st'.data := by
    refine ⟨hF.1, ⟨GK.keep hF.2.1 fun j hj => ?_, trivial⟩, hF.2.2⟩
    simp only [gkJ, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have e3 := held_edge (p := 21) e1 rfl hA (σ := σ) (d0 := m0) (L := []) (fun _ h => nomatch h)
      (blkIn21 (by rfl) rfl) hm hpc
    e8t_edge e8t_cov (fun q hq => by cases hq) e2
  exact e3

/-! ## After `value_column` -/

/-- **`value_column`'s result**: no column (to `layout_limb`'s cut), or a column and `malloc(16)`. -/
theorem v_step (hp : Placed code k) (hmal : MallocSpec rt Sm) (hSm : Sm + 624 ≤ S)
    (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp)
    (hS : 640 ≤ S) {T : Option Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL k S σ0 m0 cV (HQ rt σ0 m0 cp val inOdd fill (fun g => OptIs (g 46) (g 47) T) (rL []) []) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (T = none ∧ ∃ g', AtL k S σ0 m0 (cT false) (HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL []) []) g' st') ∨
      (∃ col, T = some col ∧ col < 2 ^ 64 ∧ ∃ g', AtL k S σ0 m0 cM1 (fun g d =>
        HMal rt σ0 m0 640 (fun g => GK m0 cp val inOdd fill g ∧ g 47 = BitVec.ofNat 64 col) (rL []) [] 50 16 g d ∧
          True) g' st')) st := by
  have hC := ctx h hS
  obtain ⟨hgk, hT⟩ := hA.p.2.1
  have hstd := stdK h hcp hC hA (by decide) hgk
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wV ⟨trivial, rfl, trivial⟩
      ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have h1 := hc.1
    change (!(SBool.cmp .eq .W64 (.var 46) (.lit 1)).eval _) = true at h1
    rw [Bool.not_eq_true'] at h1
    have hne : g 46 ≠ BitVec.ofNat 64 1 := fun h46 => absurd ((eq_test (.var 46) 1 h1).mpr h46) (by decide)
    refine ⟨?_, g, ?_⟩
    · cases T with
      | none => rfl
      | some n => exact absurd hT.1 hne
    have hF := Held.leaf hC hA hA.p hstd (blkIn21 (by decide) rfl) hm v_within (by decide) rfl (by decide)
    obtain ⟨σ, s, -, -, hnb, -⟩ := hA.p.2.2.2
    have e1 : (cT false).rs.length ≤ 21 := by decide
    have e2 := HQ.keep hF (g' := gOf [] (cV.envAt k g st.data)) (fun j _ => rfl) (Q' := fun _ => True) fun _ => trivial
    have e3 := held_edge (p := 21) e1 rfl hA (σ := σ) (d0 := m0) (L := []) (fun _ h => nomatch h)
        (blkIn21 (by decide) rfl) hm hpc
      v_edge v_cov (fun q hq => by cases hq) e2
    exact e3
  · have h1 := hc.1
    change (!(SBool.cmp .eq .W64 (.var 46) (.lit 1)).eval _) = false at h1
    rw [Bool.not_eq_false'] at h1
    have h46 : g 46 = BitVec.ofNat 64 1 := (eq_test (.var 46) 1 h1).mp rfl
    obtain ⟨col, rfl, hcol⟩ : ∃ col, T = some col ∧ (g 47).toNat = col := by
      cases T with
      | none => exact absurd (hT.symm.trans h46) (by decide)
      | some n => exact ⟨n, rfl, hT.2⟩
    have hF := Held.leaf hC hA hA.p hstd (blkIn21 (by decide) rfl) hm (callOk2_within v_call) (by decide) rfl
      (by decide)
    have hrdi : (reg st1.data .rdi).toNat = 16 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ v_regs.2]
      exact lit_toNat (by decide)
    refine Eventually.mono (held_mallocXD (padF := fun _ => []) hmal hC (d := 16) (by decide) (by omega) (B := cM1)
      (p := 21) (by decide) rfl hA hstd hm hpc hF (fun _ _ => blkIn21 (by decide) rfl) v_call v_cov1 v_regs.1 hrdi
      (by decide) (by decide) (fun q hq => by simp [GRecs.recs] at hq) (fun _ q hq => by cases hq) (fun _ => rfl)
      (fun _ => rfl) (Q := fun g => GK m0 cp val inOdd fill g ∧ g 47 = BitVec.ofNat 64 col)
      (fun d2 => ⟨hF.2.1.1.keep fun j hj => ?_, by rw [← hcol]; show g 47 = _; simp⟩)
      (X := fun _ => True) fun _ _ _ _ _ => trivial) fun st2 hx => .inr ⟨col, rfl, hcol ▸ (g 47).isLt, hx⟩
    simp only [gkJ, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The key's buffer**: a null block stops at `handle_alloc_error`; a block is region 21. -/
theorem m1_step (hp : Placed code k) (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0)
    (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp) (hS : 640 ≤ S) {Q : (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL k S σ0 m0 cM1 (fun g d =>
      HMal rt σ0 m0 640 (fun g => GK m0 cp val inOdd fill g ∧ Q g) (rL []) [] 50 16 g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtL k S σ0 m0 cN1
      (fun g d => HQ rt σ0 m0 cp val inOdd fill Q (rL []) [(g 50, 16)] g d) g' st') st := by
  have hC := ctx h hS
  have hstd := stdK h hcp hC hA (by decide) (gk_hmal hA.p.1).1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM1 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 50 ≠ 0 := fun h0 => by
    have := (zero_test (.var 50) hc.1).mpr h0
    cases this
  have hB := held_blk hC (A := cM1) (B := cN1) rfl (by decide) rfl (by decide) (by decide) hA hstd hA.p.1 hnz
    (blkIn21 (by decide) rfl) hm hpc m1_edge m1_within (by decide) (fun q hq => by cases hq)
  exact hB.reP hB.p

/-- **The key `[min(val, column), max(val, column)]` and `malloc(544)`.** -/
theorem n1_step (hp : Placed code k) (hmal : MallocSpec rt Sm) (hSm : Sm + 624 ≤ S)
    (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp)
    (hS : 640 ≤ S) {col : Nat} (hcol : col < 2 ^ 64) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL k S σ0 m0 cN1 (fun g d => HQ rt σ0 m0 cp val inOdd fill (fun g => g 47 = BitVec.ofNat 64 col) (rL [])
      [(g 50, 16)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtL k S σ0 m0 cM2 (fun g d =>
      HMal rt σ0 m0 640 (fun g => GK m0 cp val inOdd fill g ∧ g 55 = BitVec.ofNat 64 (min val col) ∧
        g 56 = BitVec.ofNat 64 (max val col)) (rL []) [(g 50, 16)] 51 544 g d ∧ True) g' st') st := by
  have hC := ctx h hS
  obtain ⟨hgk, h47⟩ := hA.p.2.1
  have hstd := stdK h hcp hC hA (by decide) hgk
  have hval : val < 2 ^ 64 := hcp.2.2.2.2.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wN1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hbl : ∀ L, (∀ x ∈ [(g 50, 16)], x ∈ L) → BlkIn 21 cN1 g L := fun L hL =>
    mk_blkIn21 (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => hL x (by simpa using hx)
  have hF := Held.leaf hC hA hA.p hstd (hbl _ fun _ h => h) hm (callOk2_within n1_call) (by decide) rfl (by decide)
  have hrdi : (reg st1.data .rdi).toNat = 544 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ n1_regs.2]
    exact lit_toNat (by decide)
  have h47n : (g 47).toNat = col := by rw [h47, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcol]
  have h42n : (g 42).toNat = val := by rw [hgk.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hval]
  refine held_mallocXD (padF := fun g => [(g 50, 16)]) hmal hC (d := 16) (by decide) (by omega) (B := cM2)
    (p := 22) (by decide) rfl hA hstd hm hpc hF (fun _ _ => hbl _ fun x hx => List.mem_append_left _ hx) n1_call
    n1_cov n1_regs.1 hrdi (by decide) (by decide) (fun q hq => by simp [GRecs.recs] at hq)
    (fun _ q hq => by cases hq) (fun _ => rfl) (fun _ => rfl)
    (Q := fun g => GK m0 cp val inOdd fill g ∧ g 55 = BitVec.ofNat 64 (min val col) ∧
      g 56 = BitVec.ofNat 64 (max val col))
    (fun d2 => ⟨hgk.keep fun j hj => ?_, ?_, ?_⟩) (X := fun _ => True) fun _ _ _ _ _ => trivial
  · simp only [gkJ, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · apply BitVec.eq_of_toNat_eq
    show ((minS (.var 47) (.var 42)).eval (cN1.envAt k g st.data)).toNat = _
    rw [minS_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show min (g 47).toNat (g 42).toNat = _
    rw [h47n, h42n, Nat.min_comm]
  · apply BitVec.eq_of_toNat_eq
    show ((maxS (.var 47) (.var 42)).eval (cN1.envAt k g st.data)).toNat = _
    rw [maxS_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show max (g 47).toNat (g 42).toNat = _
    rw [h47n, h42n, Nat.max_comm]

/-- **The leaf**: a null block stops at `handle_alloc_error`; a block is region 22. -/
theorem m2_step (hp : Placed code k) (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0)
    (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp) (hS : 640 ≤ S) {Q : (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL k S σ0 m0 cM2 (fun g d =>
      HMal rt σ0 m0 640 (fun g => GK m0 cp val inOdd fill g ∧ Q g) (rL []) [(g 50, 16)] 51 544 g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtL k S σ0 m0 cN2
      (fun g d => HQ rt σ0 m0 cp val inOdd fill Q (rL []) [(g 50, 16), (g 51, 544)] g d) g' st') st := by
  have hC := ctx h hS
  have hstd := stdK h hcp hC hA (by decide) (gk_hmal hA.p.1).1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wM2 ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 51 ≠ 0 := fun h0 => by
    have := (zero_test (.var 51) hc.1).mpr h0
    cases this
  have hB := held_blk hC (A := cM2) (B := cN2) rfl (by decide) rfl (by decide) (by decide) hA hstd hA.p.1 hnz
    (mk_blkIn21 (bl := [(50, 16)]) rfl (by decide) (by decide) fun x hx => by simpa using hx) hm hpc m2_edge
    m2_within (by decide) (fun q hq => by cases hq)
  exact hB.reP hB.p

/-- **The term `prod(val, column, 0)` built inline**, a record at the frame's 64, to `layout_limb`'s cut. -/
theorem n2_step (hp : Placed code k) (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0)
    (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp) (hS : 640 ≤ S) {col : Nat} (hcol : col < 2 ^ 64)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL k S σ0 m0 cN2 (fun g d => HQ rt σ0 m0 cp val inOdd fill (fun g => g 55 = BitVec.ofNat 64 (min val col) ∧
      g 56 = BitVec.ofNat 64 (max val col)) (rL []) [(g 50, 16), (g 51, 544)] g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtL k S σ0 m0 (cT true)
      (HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL [(64, prod val col 0)]) []) g' st') st := by
  have hC := ctx h hS
  obtain ⟨hgk, h55, h56⟩ := hA.p.2.1
  have hstd := stdK h hcp hC hA (by decide) hgk
  have hval : val < 2 ^ 64 := hcp.2.2.2.2.2.1.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wN2 ⟨trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨g, ?_⟩, trivial⟩
  have hbl : BlkIn 21 cN2 g [(g 50, 16), (g 51, 544)] :=
    mk_blkIn21 (bl := [(50, 16), (51, 544)]) rfl (by decide) (by decide) fun x hx => by simpa using hx
  have hF := Held.leaf hC hA hA.p hstd hbl hm (edgeOk2_within n2_edge) (by decide) rfl (by decide)
  have hb0 := hstd.frame' (k := k) (d := st.data)
  obtain ⟨hbk0, hbk8⟩ := hF.2.2.1 (g 50, 16) (by simp)
  have hform := Tables.inline_form hA hm hb0 (o := 64) (by decide) (rk := 21) (rl := 22) (n := 2) (bk := g 50)
    (bl := g 51) rfl rfl (by decide) hbk0 hbk8 (ks := [.var 55, .var 56]) rfl n2_inline n2_len
  have hks : ([Sym.var 55, .var 56].map fun s => (s.eval (cN2.envAt k g st.data)).toNat) = [min val col, max val col] :=
      by
    show [(g 55).toNat, (g 56).toNat] = _
    rw [h55, h56, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hks, term_prod] at hform
  have hF2 := hF.addForm (o := 64) (pad' := []) (by
    show [(g 50, 16), (g 51, 544)].Perm
      ((Node.mk (g 51) [(⟨2, g 50⟩, [min val col, max val col], eNew 1 0 0)] []).blocks ++ [])
    rw [Term.leaf_blocks _ _ (by decide), List.append_nil]
    exact List.Perm.swap _ _ []) hform
  obtain ⟨σ, s, -, -, hnb, -⟩ := hA.p.2.2.2
  have e1 : (cT true).rs.length ≤ 21 := by decide
  have e2 := HQ.keep hF2 (g' := gOf [] (cN2.envAt k g st.data)) (fun j _ => rfl) (Q' := fun _ => True)
    fun _ => trivial
  have e3 := held_edge (p := 21) e1 rfl hA (σ := σ) (L := [(g 50, 16), (g 51, 544)] ++ s.blocks (rL [])) hnb
    (fun j hj b sz hb => (hbl j hj b sz hb).imp_right fun h i hi => by
      obtain ⟨x, hx, hxa⟩ := h i hi
      exact ⟨x, List.mem_append_left _ hx, hxa⟩)
    hm hpc n2_edge n2_cov (fun q hq => by cases hq) e2
  exact e3

end

end

end ProverAsm.Bus.X64.LayoutTables.Limb
