module

public import ProverAsm.Layout.TableFill.Keccak.Frame
public import ProverAsm.Layout.TableFill.Keccak.Walks
public import ProverAsm.Layout.TableFill.Tls
public import ProverAsm.Layout.TableFill.Set.Steps

/-!
# `KeccakTable::fill`: from the entry to `__tls_get_addr`'s return

`toHead`: the prologue and the stack probe. `kStep`: a turn of the windows' checks, window `i`'s entry of the array
(`ArrAt`) written; `kChain` the turns. `toM1`: the last turn and the array's copy to `80` (`frame_memcpy_kept`).
`pStep`, `pChain`: the padding block's turns (`PadAt`). `toM2`: the last turn and the block's copy to `37344`. `toT`:
the job's environment and `__tls_get_addr` (`tls_call`); the array's and the block's copies kept (`tls_keep`).
Memory since the entry is the call's stack and the bytes the fill writes (`MemAt`) up to the call.

The panic calls' leaves are refuted from their tests: the column count's (290) by `Entry.rcx` (`rcx_ok`), the rows'
(295) by `Entry.rowsLe` (`rows_ok`), a window's (283) by `Entry.winsH` (`win_ok`), the padding row's (399) by its
length `137` in ghost `62` (`PP`).
-/

namespace ProverAsm.Layout.TableFill.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.Witness.TableFill4 (code)
open ProverAsm.Bus.X64.LayoutTables (wrote wrote_spec usize_leaf bytes_at zero_test eq64)
open ProverAsm.Model.Witness.Tables (runRows)

@[expose] public section

section
variable [Kraken.Labels]

/-- **The head's ghosts** from the head on: the height (`60`), the table's rows' count (`61`). -/
def GH (c : Call) (g : Nat → BitVec 64) : Prop :=
  g 60 = BitVec.ofNat 64 c.a.height ∧ g 61 = BitVec.ofNat 64 c.a.trace.keccak.size

/-- The facts along the windows' checks: the head's ghosts, the array's first `i` entries, memory since the entry. -/
def KP (c : Call) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GH c g ∧ ArrAt c 2272 i d.dmem ∧ MemAt c d

/-- The facts along the padding block: the head's ghosts, the padding row's length, the array's copy, the block's
first `i` columns, memory since the entry. -/
def PP (c : Call) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GH c g ∧ g 62 = BitVec.ofNat 64 137 ∧ ArrAt c 80 137 d.dmem ∧ PadAt c 2272 i d.dmem ∧ MemAt c d

/-- The facts at the array's copy's return: the head's ghosts, the array's copy at `80`, memory since the entry. -/
def M1P (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GH c g ∧ ArrAt c 80 137 d.dmem ∧ MemAt c d

/-- The facts at the padding block's copy's return: the head's ghosts, the array's copy, the block's copy, memory
since the entry. -/
def M2P (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GH c g ∧ ArrAt c 80 137 d.dmem ∧ PadAt c 37344 137 d.dmem ∧ MemAt c d

/-- The facts the job's environment needs past the copies: the head's ghosts, the tasks' count (`64`, `⌈height /
32⌉`), the array's copy at `80`, the padding block's copy at `37344`. -/
def KX (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  GH c g ∧ g 64 = BitVec.ofNat 64 ((c.a.height + runRows - 1) / runRows) ∧ ArrAt c 80 137 d.dmem ∧
    PadAt c 37344 137 d.dmem

end

variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .keccak) (hS : O.fsz ≤ c.S)
  (hp : Placed code k)
include he hk hS hp

omit [Host] he hS hp in
theorem n_eq : c.n = 137 := by
  simp only [Call.n, hk, ProverAsm.Model.Witness.Tables.TableKind.nCommittedColumns]
  rfl

omit [Host] he hS hp in
theorem offsOk : OffsOk O c := ⟨by rw [n_eq hk]; rfl, by decide, by rw [hk]; rfl, by rw [hk]; rfl⟩

omit he hS hk hp in
/-- Region `0` at a cut with the head's regions: the frame. -/
theorem region0 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hAr : A.rs = rsH O) (d : MachineData) :
    (A.envAt k g d).regions[0]? = some (fb O c, O.fsz + 8) := by
  change (A.regions g)[0]? = _
  rw [Cut.regions_get, hAr]
  simp only [rsH, List.getElem?_cons_zero, Option.map_some]
  rw [eq_sub_of_add_eq hA.fixed.base]

omit hS hp in
/-- **RCX at a cut is the column count**, `137` (`Entry.rcx`): the column count's `assert_failed` (290) is not
reached. -/
theorem rcx_ok {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) : rcxE.eval (A.envAt k g st.data) = true := by
  have hr := he.rcx
  rw [n_eq hk] at hr
  show CmpOp.apply .eq .W64 (g 2) (BitVec.ofNat 64 137) = true
  rw [eq64, beq_iff_eq, show g 2 = _ from hA.fixed.regs .rcx]
  exact BitVec.eq_of_toNat_eq hr

omit hp in
/-- **The table's rows' count at the head**, the trace's word (region `8`). -/
theorem rows_load {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) head P g st) :
    (head.envAt k g st.data).load 8 0 8 = BitVec.ofNat 64 c.a.trace.keccak.size := by
  obtain ⟨ta, hta, htr⟩ := he.ctxAt.2.1
  have hrows : UsizeAt c.m0.dmem (off (off ta 160) 24) c.a.trace.keccak.size := htr.2.2.2.2.2.1.2.1
  have hAd : ∀ q ∈ head.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8) := fun q hq => by
    simp only [head, c1, List.mem_cons, List.not_mem_nil, or_false] at hq; exact .inl hq
  let env := head.envAt k g st.data
  have hl1 : env.load 1 24 8 = ta := by
    rw [ctx_word he hS hA rfl rfl hAd (by decide) hta, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hal := hA.m.aliases (.load 1 24 8) 8 (-(O.rowsLen : Int)) rfl
  have hb8 : env.base 8 = off (off ta 160) 24 := by
    have e : (Sym.load 1 24 8).eval env = env.load 1 24 8 := rfl
    rw [e, hl1] at hal
    rw [hal, off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofInt 64 _)]
    rw [show BitVec.ofInt 64 (-(O.rowsLen : Int)) + BitVec.ofNat 64 160 + BitVec.ofNat 64 24 = 0#64 by decide,
      BitVec.add_zero]
  refine load_usize (by rw [hb8, BitVec.add_zero]) (fun i hi => ?_) hrows
  have hrd := he.rowsReads ta hta i hi
  rw [hk] at hrd
  have ea : off (off ta 160) 24 + BitVec.ofNat 64 i = off ta (traceRowsOff .keccak + 24 + i) := by
    simp only [off, addr_add]; rfl
  rw [ea]
  refine reads_eq he hS hA rfl rfl hAd hrd ?_
  rw [← ea]
  exact usize_mapped hrows i hi

omit hp in
/-- **The table's rows at the head are at most the height** (`Entry.rowsLe`): the rows' `panic_fmt` (295) is not
reached. -/
theorem rows_ok {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) head P g st) :
    rowsS.eval (head.envAt k g st.data) = false := by
  have hAd : ∀ q ∈ head.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8) := fun q hq => by
    simp only [head, c1, List.mem_cons, List.not_mem_nil, or_false] at hq; exact .inl hq
  let env := head.envAt k g st.data
  have hrows : env.load 8 0 8 = BitVec.ofNat 64 c.a.trace.keccak.size := rows_load he hk hS hA
  have hr : c.a.trace.keccak.size < 2 ^ 64 := by
    obtain ⟨ta, -, htr⟩ := he.ctxAt.2.1
    exact htr.2.2.2.2.2.1.2.1.1
  have hhc := he.ctxAt.2.2.2.2.2.2
  have hh : env.load 1 88 8 = BitVec.ofNat 64 c.a.height := ctx_word he hS hA rfl rfl hAd (by decide) hhc
  have hle : c.a.trace.keccak.size ≤ c.a.height := by have := he.rowsLe; rw [hk] at this; exact this
  show (!(CmpOp.apply .ult .W64 (env.load 8 0 8) (env.load 1 88 8)) &&
    !(CmpOp.apply .eq .W64 (env.load 8 0 8) (env.load 1 88 8))) = false
  rw [hrows, hh, ProverX64V3Clmul.Trace.ult_apply hr hhc.1, ProverX64V3Clmul.Trace.eq_apply hr hhc.1]
  rcases Nat.lt_or_eq_of_le hle with h | h <;> simp [h]

omit hp in
/-- **Window `i`'s length is `0` or the height** (`Entry.winsH`) at a cut with the head's shape: its `assert_failed`
(283), under the tests that it is neither, is not reached. -/
theorem win_ok {i : Nat} (hi : i < 137) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st)
    (hAr : A.rs = rsH O) (hAa : A.aliases = aliasH O) (hAd : ∀ q ∈ A.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8))
    (hg60 : g 60 = BitVec.ofNat 64 c.a.height) {cs : List (SBool × Bool)} (hcs : CondsOk (A.envAt k g st.data) cs)
    (hE : WinSite.condOk cs (cmpE i) false = true) (hZ : WinSite.condOk cs (cmpZ i) false = true) : False := by
  let env := A.envAt k g st.data
  have hn := n_eq hk
  obtain ⟨-, hl0⟩ := win_at he (j := i) (by omega)
  have hlen : env.load 2 (16 * i + 8) 8 = BitVec.ofNat 64 (c.win i).2 :=
    wsl_word he hS hA hAr hAa hAd (by omega) hl0
  have hi' : i < c.a.windows.length := by rw [he.winLen]; omega
  have hw : c.win i = c.a.windows[i] := by simp [Call.win, List.getD_eq_getElem?_getD, hi']
  have hz := zero_test (.load 2 (16 * i + 8) 8) (condOk_eval hcs hZ)
  have he' := condOk_eval hcs hE
  change CmpOp.apply .eq .W64 (env.load 2 (16 * i + 8) 8) (g 60) = false at he'
  rw [eq64, hlen, hg60] at he'
  rcases he.winsH _ (hw ▸ List.getElem_mem hi') with h | h
  · exact absurd (hz.mpr (by change env.load 2 (16 * i + 8) 8 = 0; rw [hlen, h]; rfl)) (by decide)
  · rw [h] at he'
    simp at he'

/-- **The prologue and the stack probe**: from the entry to the head, memory since the entry `MemAt`. -/
theorem toHead : Eventually (step1 Host.exe) (fun st => ∃ g, At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) head
    (fun _ d => MemAt c d) g st) ⟨c.m0, Host.addrOf k⟩ := by
  have hO := offsOk hk
  have hA := entry_at (k := k) he hS hO.n hO.pos (os := []) (by decide) (H := fun _ _ => False)
    (P := fun _ d => MemAt c d) (MemAt.entry he)
  refine hA.walk hp wE ⟨trivial, trivial⟩ ⟨fun st1 hl => .done _ ⟨_, head_at he hS hO.n hO.pos hO.pad
    hO.rows hA hl.1 hl.2.2 (ex := []) (by decide) wE_0 wE_cov fun hfs => MemAt.step he hS (MemAt.entry he) hfs⟩,
    trivial⟩

/-- **The head to the windows' checks' first turn.** -/
theorem toK {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) head (fun _ d => MemAt c d) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) (cK 0)
      (KP c 0) g' st') st := by
  have hlv := wH_ok
  rw [wH] at hlv
  have hAd : ∀ q ∈ head.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8) := fun q hq => by
    simp only [head, c1, List.mem_cons, List.not_mem_nil, or_false] at hq; exact .inl hq
  refine hA.walk hp wH (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st1 hl => ?_)
  · have h := List.all_eq_true.mp hlv lf hlf
    simp only [hLeafOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨h, -⟩ | ⟨h, -⟩) | ⟨⟨h, -⟩, -⟩ <;> rw [h] <;> trivial
  · obtain ⟨hm, hcs, hpc⟩ := hl
    have h := List.all_eq_true.mp hlv lf hlf
    simp only [hLeafOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (⟨-, hc⟩ | ⟨-, hc⟩) | ⟨⟨h, hed⟩, hcov⟩
    · exact absurd (condOk_eval hcs hc) (by rw [rcx_ok he hk hA]; decide)
    · exact absurd (condOk_eval hcs hc) (by rw [rows_ok he hk hS hA]; decide)
    · rw [h] at hpc
      have hσ : ∀ q ∈ σH, 26 ≤ q.1 := by decide
      have h60 : (Sym.load 1 88 8).eval (head.envAt k g st.data) = BitVec.ofNat 64 c.a.height :=
        ctx_word he hS hA rfl rfl hAd (by decide) he.ctxAt.2.2.2.2.2.2
      exact .done _ (.inr ⟨_, head_edge (A := head) (B := cK 0) (σ := σH) he hS hA rfl rfl rfl rfl rfl hm hpc hσ
        hed hcov fun hfs => ⟨⟨h60, rows_load he hk hS hA⟩, fun _ h => absurd h (Nat.not_lt_zero _),
          MemAt.step he hS hA.p hfs⟩⟩)

omit hp in
/-- **Window `i`'s entry of the array**, from a leaf of a turn of the windows' checks: the entries before kept (the
leaf writes off them), entry `i` the tag and, for a window of the height, the address the leaf wrote. -/
theorem arr_leaf {i : Nat} (hi : i < 137) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st)
    (hAr : A.rs = rsH O) (hAa : A.aliases = aliasH O) (hAd : ∀ q ∈ A.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8))
    (hAro : A.ro = roH) (hg60 : g 60 = BitVec.ofNat 64 c.a.height) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data)
    {cs : List (SBool × Bool)} (hcs : CondsOk (A.envAt k g st.data) cs) {lim : List (Nat × Nat × Nat)}
    (hlim : writesWithin S lim = true) (hl : ∀ q ∈ lim, q.1 = 0 ∧ (q.2.2 ≤ 2272 ∨ 2272 + 16 * i ≤ q.2.1))
    (hArr : ArrAt c 2272 i st.data.dmem)
    (htag : ((WinSite.condOk cs (cmpZ i) true && wrote S 0 (2272 + 16 * i) (.lit 0)) ||
      (WinSite.condOk cs (cmpZ i) false && WinSite.condOk cs (cmpE i) true &&
        wrote S 0 (2272 + 16 * i) (.lit 1) && wrote S 0 (2280 + 16 * i) (.load 2 (16 * i) 8))) = true) :
    ArrAt c 2272 (i + 1) st1.data.dmem := by
  let env := A.envAt k g st.data
  have hf : O.fsz = 72464 := rfl
  have hso := hm.sameOutside_within hA.wf hlim
  have h0 := region0 hA hAr st.data
  have hn := n_eq hk
  obtain ⟨hw0, hl0⟩ := win_at he (j := i) (by omega)
  have hlen : env.load 2 (16 * i + 8) 8 = BitVec.ofNat 64 (c.win i).2 :=
    wsl_word he hS hA hAr hAa hAd (by omega) hl0
  have haddr : env.load 2 (16 * i) 8 = BitVec.ofNat 64 (c.win i).1.toNat :=
    wsl_word he hS hA hAr hAa hAd (by omega) hw0
  have hh : c.a.height < 2 ^ 64 := he.ctxAt.2.2.2.2.2.2.1
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · have keep : ∀ x, 2272 ≤ x → x < 2272 + 16 * i → st1.data.dmem.get? (fb O c + BitVec.ofNat 64 x) =
        st.data.dmem.get? (fb O c + BitVec.ofNat 64 x) := fun x h1 h2 =>
      frame_keep he hS hA.fixed hAr hAro (fun q hq => .inl (hl q hq).1) hA.wf hso (by omega)
        (fun q hq _ => by have := (hl q hq).2; omega)
    obtain ⟨h1, h2⟩ := hArr j hj
    exact ⟨usize_move h1 fun t ht => by rw [addr_add]; exact keep _ (by omega) (by omega),
      fun hne => ⟨usize_move (h2 hne).1 fun t ht => by rw [addr_add]; exact keep _ (by omega) (by omega), (h2 hne).2⟩⟩
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at htag
    rcases htag with ⟨hz, hw⟩ | ⟨⟨⟨hz, hE⟩, hw1⟩, hw2⟩
    · have hlen0 : (c.win j).2 = 0 := by
        have h := (zero_test (.load 2 (16 * j + 8) 8) (condOk_eval hcs hz)).mp rfl
        change env.load 2 (16 * j + 8) 8 = 0 at h
        rw [hlen] at h
        exact ofNat_inj64 hl0.1 (by decide) h
      have hu := usize_leaf hm h0 (by omega) (wrote_spec hw)
      exact ⟨by rw [ite_eq_left_of_eq_true _ _ (eq_true hlen0)]; exact hu, fun hne => absurd hlen0 hne⟩
    · have hne : (c.win j).2 ≠ 0 := fun h0' => by
        have h := (zero_test (.load 2 (16 * j + 8) 8) (condOk_eval hcs hz)).mpr (by
          change env.load 2 (16 * j + 8) 8 = 0
          rw [hlen, h0']
          rfl)
        exact absurd h (by decide)
      have heq : (c.win j).2 = c.a.height := by
        have h := condOk_eval hcs hE
        change CmpOp.apply .eq .W64 (env.load 2 (16 * j + 8) 8) (g 60) = true at h
        rw [eq64, beq_iff_eq, hlen, hg60] at h
        exact ofNat_inj64 hl0.1 hh h
      have hu1 := usize_leaf hm h0 (by omega) (wrote_spec hw1)
      have hu2 := usize_leaf hm h0 (by omega) (wrote_spec hw2)
      change UsizeAt _ _ (env.load 2 (16 * j) 8).toNat at hu2
      rw [haddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)] at hu2
      refine ⟨by rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]; exact hu1, fun _ => ⟨?_, heq⟩⟩
      rw [show 2272 + 16 * j + 8 = 2280 + 16 * j by omega]
      exact hu2

/-- **A turn of the windows' checks**: from turn `i`'s cut, a stop or turn `i + 1`'s, window `i`'s entry written. -/
theorem kStep {i : Nat} (hi : i < 136) (hok : kOk i = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) (cK i) (KP c i) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False)
      (cK (i + 1)) (KP c (i + 1)) g' st') st := by
  unfold kOk at hok
  have hAd : ∀ q ∈ (cK i).dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8) := fun q hq => by
    simp only [cK, cutH, List.mem_cons, List.not_mem_nil, or_false] at hq; exact .inl hq
  split at hok
  · rename_i lv hr
    refine hA.walk hp hr (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st1 hl => ?_)
    · have h := List.all_eq_true.mp hok lf hlf
      rcases lf with ⟨cs, S, stop⟩
      cases stop <;> trivial
    · obtain ⟨hm, hcs, hpc⟩ := hl
      have h := List.all_eq_true.mp hok lf hlf
      rcases lf with ⟨cs, S, stop⟩
      cases stop with
      | «at» d =>
        simp only [kLeafOk] at h
        split at h
        · rw [Bool.and_eq_true] at h
          exact (win_ok he hk hS (by omega) hA rfl rfl hAd hA.p.1.1 hcs h.1 h.2).elim
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨hd, hed⟩, hcov⟩, hlim⟩, htag⟩ := h
          subst hd
          exact .done _ (.inr ⟨_, head_edge (A := cK i) (B := cK (i + 1)) (σ := []) he hS hA rfl rfl rfl rfl rfl hm
            hpc (fun _ h => absurd h List.not_mem_nil) hed hcov fun hfs =>
              ⟨hA.p.1, arr_leaf he hk hS (by omega) hA rfl rfl hAd rfl hA.p.1.1 hm hcs hlim
                (fun q hq => by simp only [limK, List.mem_cons, List.not_mem_nil, or_false] at hq
                                rcases hq with rfl | rfl | rfl <;> exact ⟨rfl, by simp only; omega⟩) hA.p.2.1 htag,
                MemAt.step he hS hA.p.2.2 hfs⟩⟩)
      | _ => simp [kLeafOk] at h
  · simp at hok

/-- **The windows' checks' turns**: from turn `i`'s cut, a stop or the last turn's. -/
theorem kChain (hall : ∀ i < 136, kOk i = true) : ∀ m i, i + m = 136 → ∀ (g : Nat → BitVec 64) (st : MachineState),
    At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) (cK i) (KP c i) g st →
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False)
      (cK 136) (KP c 136) g' st') st := by
  intro m
  induction m with
  | zero =>
    intro i hi g st hA
    obtain rfl : i = 136 := (by omega)
    exact .done _ (.inr ⟨g, hA⟩)
  | succ m ih =>
    intro i hi g st hA
    refine (kStep he hk hS hp (by omega) (hall i (by omega)) hA).bind fun st1 h1 => ?_
    rcases h1 with h1 | ⟨g1, h1⟩
    · exact .done _ (.inl h1)
    · exact ih (i + 1) (by omega) g1 st1 h1

omit [Host] he hk hS hp in
/-- The head's shape of a cut of `KECCAK`'s. -/
theorem shapeH {i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {dirty : List (Nat × Nat × Nat)}
    (hd : ∀ q ∈ dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8)) : HeadShape O (cutH i ret regs words dirty) :=
  ⟨rfl, rfl, rfl, hd⟩

/-- **The last turn of the windows' checks and the array's copy**: a stop or the copy's return, the array at `80`. -/
theorem toM1 {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (hmc : MemcpySpec Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) (cK 136) (KP c 136) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cM1
      (M1P c) g' st') st := by
  have hf : O.fsz = 72464 := rfl
  have hO := offsOk hk
  have hlv := wK_ok
  rw [wK] at hlv
  have hsh : HeadShape O (cK 136) := shapeH fun q hq => by simp at hq; exact .inl hq
  have hMsh : HeadShape O cM1 := shapeH fun q hq => by simp at hq; exact .inl hq
  refine hA.walk hp wK (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st1 hl => ?_)
  · have h := List.all_eq_true.mp hlv lf hlf
    rw [kLastOk, Bool.or_eq_true] at h
    rcases h with h | h <;> simp only [Bool.and_eq_true, beq_iff_eq] at h
    · rw [h.1.1]; trivial
    · rw [h.1.1.1.1.1.1.1]; trivial
  · obtain ⟨hm, hcs, hpc⟩ := hl
    have h := List.all_eq_true.mp hlv lf hlf
    rw [kLastOk, Bool.or_eq_true] at h
    rcases h with h | h <;> simp only [Bool.and_eq_true, beq_iff_eq] at h
    · exact (win_ok he hk hS (i := 136) (by omega) hA rfl rfl hsh.dirty hA.p.1.1 hcs h.1.2 h.2).elim
    · obtain ⟨⟨⟨⟨⟨⟨⟨hst, hok⟩, hrdi⟩, hrsi⟩, hrdx⟩, hrsp⟩, hlim⟩, htag⟩ := h
      rw [hst] at hpc
      have hArr := arr_leaf he hk hS (i := 136) (by omega) hA rfl rfl hsh.dirty rfl hA.p.1.1 hm hcs hlim (by decide)
        hA.p.2.1 htag
      exact (frame_memcpy_kept he hS hO hSr hmc hA hsh hMsh rfl hA.p.2.2 hm hpc hrdi hrsi hrdx hrsp (by decide)
        (by decide) (by decide) (by decide) (by decide) (fun _ h => absurd h List.not_mem_nil)
        (fun q hq => by simp only [fr, List.mem_cons, List.not_mem_nil, or_false] at hq; exact .inl hq) hok wK_cov
        (P' := M1P c) fun st2 hmem hcp hkeep => ⟨hA.p.1, hArr.move fun x hx =>
          (hcp x (by omega)).trans (hkeep (2272 + x) (show 2272 + x < O.fsz by rw [hf]; omega)
            (.inr (show 80 + 2192 ≤ 2272 + x by omega))), hmem⟩).mono fun _ h => .inr ⟨_, h⟩

omit hp in
/-- **Column `i` of the padding block**, from a leaf of a turn of the padding block: the columns before and the array's
copy kept (the leaf writes off them), column `i` the padding row's word `i`. -/
theorem pad_leaf {i : Nat} (hi : i < 137) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st)
    (hAr : A.rs = rsH O) (hAa : A.aliases = aliasH O) (hAd : ∀ q ∈ A.dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8))
    (hAro : A.ro = roH) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {lim : List (Nat × Nat × Nat)}
    (hlim : writesWithin S lim = true) (hl : ∀ q ∈ lim, q.1 = 0 ∧ (q.2.2 ≤ 80 ∨ 2272 + 256 * i ≤ q.2.1))
    (hArr : ArrAt c 80 137 st.data.dmem) (hPad : PadAt c 2272 i st.data.dmem)
    (hw : (List.range 32).all (fun t => wrote S 0 (2272 + 256 * i + 8 * t) (.load 9 (8 * i) 8)) = true) :
    ArrAt c 80 137 st1.data.dmem ∧ PadAt c 2272 (i + 1) st1.data.dmem := by
  let env := A.envAt k g st.data
  have hf : O.fsz = 72464 := rfl
  have hO := offsOk hk
  have hso := hm.sameOutside_within hA.wf hlim
  have h0 := region0 hA hAr st.data
  have keep : ∀ x, (80 ≤ x ∧ x < 2272) ∨ (2272 ≤ x ∧ x < 2272 + 256 * i) →
      st1.data.dmem.get? (fb O c + BitVec.ofNat 64 x) = st.data.dmem.get? (fb O c + BitVec.ofNat 64 x) := fun x hx =>
    frame_keep he hS hA.fixed hAr hAro (fun q hq => .inl (hl q hq).1) hA.wf hso (by omega)
      (fun q hq _ => by have := (hl q hq).2; omega)
  refine ⟨hArr.keep fun x hx => keep _ (.inl (by omega)), fun j hj t ht s hs => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · rw [keep _ (.inr (by omega))]
    exact hPad j hj t ht s hs
  · -- the padding row: region `9`, at `pp`
    obtain ⟨⟨pp, ⟨cap, -, hpp, -⟩, hks⟩, -⟩ := he.ctxAt
    have hsz : c.kind.padding.size = 137 := hO.pad
    have hb9 : env.base 9 = pp := by
      have hal := aliasH_of_match (O := O) hA.m (by rw [show A.S.aliases = A.aliases from rfl, hAa])
        (.load 1 8 8, 9, 0) (by simp [aliasH])
      change env.load 1 8 8 = env.base 9 + BitVec.ofInt 64 0 at hal
      rw [ctx_word he hS hA hAr hAa hAd (by decide) hpp, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hal
      exact hal.symm
    have hlen : j < c.kind.padding.toList.length := by simp [hsz]; omega
    have hm0 := ((ProverAsm.Layout.FillJob.Block.ksAt_iff hks.1).mp hks) j hlen s hs
    have hst : st.data.dmem.get? (pp + BitVec.ofNat 64 (8 * j + s)) =
        c.m0.dmem.get? (pp + BitVec.ofNat 64 (8 * j + s)) :=
      reads_eq he hS hA hAr hAa hAd (he.padReads pp hpp _ (by omega)) (by rw [hm0]; rfl)
    have hb := bytes_at hm h0 (off := 2272 + 256 * j + 8 * t) (w := 8) (by omega)
      (wrote_spec (List.all_eq_true.mp hw t (List.mem_range.mpr ht))) s hs
    rw [addr_add] at hb
    rw [hb]
    change some (Sym.byteOf (env.load 9 (8 * j) 8) s) = _
    rw [byteOf_load hs le_rfl, hb9]
    show some ((st.data.dmem.get? (pp + BitVec.ofNat 64 (8 * j + s))).getD 0) = _
    rw [hst, hm0]
    have hj' : j < c.kind.padding.size := by omega
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj']

/-- **The array's copy's return to the padding block's first turn**: ghost `62` the padding row's length. -/
theorem toP0 {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cM1 (M1P c) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) (cP 0) (PP c 0) g'
      st') st := by
  have hf : O.fsz = 72464 := rfl
  refine hA.walk hp wM1 ⟨trivial, trivial⟩ ⟨fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hso := hm.sameOutside_within hA.wf wM1_lim
  have hMsh : HeadShape O cM1 := shapeH fun q hq => by simp at hq; exact .inl hq
  obtain ⟨⟨pp, ⟨-, -, -, hl16, -⟩, -⟩, -⟩ := he.ctxAt
  rw [(offsOk hk).pad] at hl16
  have h62 : (Sym.load 1 16 8).eval (cM1.envAt k g st.data) = BitVec.ofNat 64 137 :=
    ctx_word he hS hA rfl rfl hMsh.dirty (by decide) hl16
  refine .done _ ⟨_, fill_edge (A := cM1) (B := cP 0) (σ := σM1) he hS hA rfl rfl rfl rfl rfl hm hpc (by decide) wM1_0
    wM1_cov fun hfix hdf hkp => ⟨hA.p.1, h62, hA.p.2.1.keep fun x hx => frame_keep he hS hA.fixed rfl rfl
      (fun q hq => by simp only [List.mem_singleton] at hq; exact .inr hq) hA.wf hso (by omega)
      (fun q hq h0 => by simp only [List.mem_singleton] at hq; subst hq; simp at h0),
      fun _ h => absurd h (Nat.not_lt_zero _),
      ⟨hdf.trans hA.p.2.2.1, hA.p.2.2.2.1.trans hkp, fun p h1 h2 => (hfix p h1 h2).trans (hA.p.2.2.2.2 p h1 h2)⟩⟩⟩

/-- **A turn of the padding block**: from turn `i`'s cut, a stop or turn `i + 1`'s, column `i` written. -/
theorem pStep {i : Nat} (hi : i < 136) (hok : pOk i = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) (cP i) (PP c i) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False)
      (cP (i + 1)) (PP c (i + 1)) g' st') st := by
  unfold pOk at hok
  have hAd : ∀ q ∈ (cP i).dirty, q = (0, 0, O.fsz) ∨ q = (10, 0, 8) := fun q hq => by
    simp only [cP, cutH, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq
  split at hok
  · rename_i lv hr
    refine hA.walk hp hr (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st1 hl => ?_)
    · have h := List.all_eq_true.mp hok lf hlf
      rcases lf with ⟨cs, S, stop⟩
      cases stop <;> trivial
    · obtain ⟨hm, hcs, hpc⟩ := hl
      have h := List.all_eq_true.mp hok lf hlf
      rcases lf with ⟨cs, S, stop⟩
      cases stop with
      | «at» d =>
        simp only [pLeafOk] at h
        split at h
        · have e := condOk_eval hcs h
          change CmpOp.apply .eq .W64 (g 62) (BitVec.ofNat 64 i) = true at e
          rw [hA.p.2.1, eq64, beq_iff_eq] at e
          exact absurd (ofNat_inj64 (by decide) (by omega) e) (by omega)
        · simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨hd, hed⟩, hcov⟩, hlim⟩, hw⟩ := h
          subst hd
          have hpl := pad_leaf he hk hS (by omega) hA rfl rfl hAd rfl hm hlim
            (fun q hq => by simp only [limP, List.mem_singleton] at hq; subst hq; exact ⟨rfl, .inr le_rfl⟩)
            hA.p.2.2.1 hA.p.2.2.2.1 hw
          exact .done _ (.inr ⟨_, head_edge (A := cP i) (B := cP (i + 1)) (σ := []) he hS hA rfl rfl rfl rfl rfl hm
            hpc (fun _ h => absurd h List.not_mem_nil) hed hcov fun hfs =>
              ⟨hA.p.1, hA.p.2.1, hpl.1, hpl.2, MemAt.step he hS hA.p.2.2.2.2 hfs⟩⟩)
      | _ => simp [pLeafOk] at h
  · simp at hok

/-- **The padding block's turns**: from turn `i`'s cut, a stop or the last turn's. -/
theorem pChain (hall : ∀ i < 136, pOk i = true) : ∀ m i, i + m = 136 → ∀ (g : Nat → BitVec 64) (st : MachineState),
    At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) (cP i) (PP c i) g st →
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False)
      (cP 136) (PP c 136) g' st') st := by
  intro m
  induction m with
  | zero =>
    intro i hi g st hA
    obtain rfl : i = 136 := (by omega)
    exact .done _ (.inr ⟨g, hA⟩)
  | succ m ih =>
    intro i hi g st hA
    refine (pStep he hk hS hp (by omega) (hall i (by omega)) hA).bind fun st1 h1 => ?_
    rcases h1 with h1 | ⟨g1, h1⟩
    · exact .done _ (.inl h1)
    · exact ih (i + 1) (by omega) g1 st1 h1

/-- **The padding block's last turn and its copy**: a stop or the copy's return, the block at `37344`. -/
theorem toM2 {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (hmc : MemcpySpec Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) (cP 136) (PP c 136) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cM2
      (M2P c) g' st') st := by
  have hf : O.fsz = 72464 := rfl
  have hO := offsOk hk
  have hlv := wP_ok
  rw [wP] at hlv
  have hsh : HeadShape O (cP 136) := shapeH fun q hq => by simp at hq; exact hq
  have hMsh : HeadShape O cM2 := shapeH fun q hq => by simp at hq; exact hq
  refine hA.walk hp wP (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st1 hl => ?_)
  · have h := List.all_eq_true.mp hlv lf hlf
    rw [pLastOk, Bool.or_eq_true] at h
    rcases h with h | h <;> simp only [Bool.and_eq_true, beq_iff_eq] at h
    · rw [h.1]; trivial
    · rw [h.1.1.1.1.1.1.1]; trivial
  · obtain ⟨hm, hcs, hpc⟩ := hl
    have h := List.all_eq_true.mp hlv lf hlf
    rw [pLastOk, Bool.or_eq_true] at h
    rcases h with h | h <;> simp only [Bool.and_eq_true, beq_iff_eq] at h
    · have e := condOk_eval hcs h.2
      change CmpOp.apply .eq .W64 (g 62) (BitVec.ofNat 64 136) = true at e
      rw [hA.p.2.1, eq64] at e
      exact absurd e (by decide)
    · obtain ⟨⟨⟨⟨⟨⟨⟨hst, hok⟩, hrdi⟩, hrsi⟩, hrdx⟩, hrsp⟩, hlim⟩, hw⟩ := h
      rw [hst] at hpc
      have hpl := pad_leaf he hk hS (i := 136) (by omega) hA rfl rfl hsh.dirty rfl hm hlim (by decide) hA.p.2.2.1
        hA.p.2.2.2.1 hw
      exact (frame_memcpy_kept he hS hO hSr hmc hA hsh hMsh rfl hA.p.2.2.2.2 hm hpc hrdi hrsi hrdx hrsp (by decide)
        (by decide) (by decide) (by decide) (by decide) (fun _ h => absurd h List.not_mem_nil)
        (fun q hq => by simp only [fr, List.mem_cons, List.not_mem_nil, or_false] at hq; exact .inl hq) hok wP_cov
        (P' := M2P c) fun st2 hmem hcp hkeep => ⟨hA.p.1,
          hpl.1.keep fun x hx => hkeep (80 + x) (show 80 + x < O.fsz by rw [hf]; omega)
            (.inl (show 80 + x < 37344 by omega)),
          hpl.2.move fun x hx => (hcp x (by omega)).trans (hkeep (2272 + x) (show 2272 + x < O.fsz by rw [hf]; omega)
            (.inl (show 2272 + x < 37344 by omega))), hmem⟩).mono fun _ h => .inr ⟨_, h⟩

/-- **The job's environment and `__tls_get_addr`**: from the block's copy's return, `__tls_get_addr`'s return (`cT`),
ghost `63` the thread's block; the array's and the block's copies kept. -/
theorem toT {Sr : Nat} (hSr : Sr + O.fsz ≤ c.S) (htls : TlsGetAddrSpec c.rt Sr c.tb)
    (hplt : PltJmp "__tls_get_addr") {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cM2 (M2P c) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT
      (fun g d => AfterTls c Sr 63 g d ∧ KX c g d) g' st') st := by
  have hf : O.fsz = 72464 := rfl
  have hO := offsOk hk
  have hsh : HeadShape O cM2 := shapeH fun q hq => by simp at hq; exact hq
  have hTsh : HeadShape O cT := shapeH fun q hq => by simp at hq; exact hq
  refine hA.walk hp wM2 ⟨show (Host.addrOf (k + 105)).toBitVec = _ from rfl, trivial⟩ ⟨fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hso := hm.sameOutside_within hA.wf wM2_lim
  have hb0 := region0 hA rfl st.data
  have hrsp1 : rspOf st1.data = fb O c := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ wM2_regs.2]
    show (cM2.envAt k g st.data).base 0 + BitVec.ofInt 64 (0 : Int) = _
    rw [Env.base_eq hb0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have keep1 : ∀ x, (80 ≤ x ∧ x < 2272) ∨ (37344 ≤ x ∧ x < 72416) →
      st1.data.dmem.get? (fb O c + BitVec.ofNat 64 x) = st.data.dmem.get? (fb O c + BitVec.ofNat 64 x) := fun x hx =>
    frame_keep he hS hA.fixed rfl rfl (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> exact .inl rfl)
      hA.wf hso (by omega) (fun q hq _ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> simp only <;> omega)
  exact (tls_call he hS hO hSr htls hplt hA hsh hTsh rfl hA.p.2.2.2 hm hpc wM2_regs.1 wM2_regs.2
    (fun q hq => by simp only [σT, List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq; decide)
    (by decide) (fun q hq => by simp only [fr, List.mem_cons, List.not_mem_nil, or_false] at hq; exact .inl hq)
    wM2_1 wM2_cov fun st2 σ' hpost hlive hdf hmem h63 => by
      have keep2 : ∀ x, x < O.fsz + 8 →
          st2.data.dmem.get? (fb O c + BitVec.ofNat 64 x) = st1.data.dmem.get? (fb O c + BitVec.ofNat 64 x) :=
        fun x hx => tls_keep he hS hSr (fun _ h => h) hpost hrsp1 hmem.2.1 hx
      have h64 : Set.tasksS.eval (cM2.envAt k g st.data) =
          BitVec.ofNat 64 ((c.a.height + runRows - 1) / runRows) :=
        Set.tasks_eval he.ctxAt.2.2.2.2.2.2.1 hA.p.1.1
      exact ⟨⟨_, σ', hmem, hpost, hlive, hdf, h63⟩, hA.p.1, h64,
        hA.p.2.1.keep fun x hx => (keep2 _ (by omega)).trans (keep1 _ (.inl (by omega))),
        hA.p.2.2.1.keep fun x hx => (keep2 _ (by omega)).trans (keep1 _ (.inr (by omega)))⟩).mono
    fun _ h => ⟨_, h⟩

end

end ProverAsm.Layout.TableFill.Keccak
