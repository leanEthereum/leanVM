module

public import ProverAsm.Bus.X64.Sort.IpnKey.Facts

/-!
# An `ipnsort` by a key word: from the entry to a run over the whole slice

`entry_step`: from the entry to `c0`. `c0_step`: the first two keys choose the run's direction. `scan_step`: the run
goes on to the next element, ends the slice (`fin`), or breaks, and the function tail-calls its `quicksort` with no
ancestor pivot and the limit `2 ⌊log₂ n⌋`, at most `127` (`tail_done`); the callee's return is the function's.
`fin_ret`: a non-descending run over the whole slice returns, the slice sorted as it is.
-/

namespace ProverAsm.Bus.X64.Sort.IpnKey

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

section
variable [Host] {α : Type} {sz ko : Nat} {K : KeyElem α sz ko} {C : ScanCode sz ko} {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState}
  {xs : List α} {m0 : MachineData}

/-- The precondition. -/
abbrev Pre (K : KeyElem α sz ko) (rt : Runtime) (S : Nat) (σ : RtState) (xs : List α) (m0 : MachineData) : Prop :=
  SortPre rt S σ K.At sz 21 xs m0

/-- Where a run ends. -/
abbrev DoneP (K : KeyElem α sz ko) (rt : Runtime) (S : Nat) (σ : RtState) (xs : List α) (m0 : MachineData) :
    MachineState → Prop :=
  Done rt S σ K.At sz (List.Pairwise K.Le) xs m0

/-- A cut of the function. -/
abbrev AtP (sz : Nat) (k : Nat) (S : Nat) (xs : List α) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 0 (Out S 0 m0) (Hs m0 sz xs.length) c P g st

/-- The length, as the entry has it. -/
theorem rsi_eq (hpre : Pre K rt S σ xs m0) : reg m0 .rsi = BitVec.ofNat 64 xs.length := by
  rw [← hpre.2.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The slice's length bound. -/
theorem len_bound (hpre : Pre K rt S σ xs m0) : sz * xs.length < 2 ^ 64 := by
  have := slice_end hpre; omega

/-- The length's bound, elements being at least `8` bytes. -/
theorem len_lt (hpre : Pre K rt S σ xs m0) : xs.length < 2 ^ 61 := by
  have := len_bound hpre
  have := Nat.mul_le_mul_right xs.length (show 8 ≤ sz by have := K.hko; omega)
  omega

/-- The slice, the one area the cuts' regions lie in. -/
theorem slice_area (hpre : Pre K rt S σ xs m0) :
    ∀ x ∈ [(reg m0 .rdi, sz * xs.length)], OffStack m0 S x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 := fun x hx => by
  rw [List.mem_singleton] at hx
  subst hx
  exact ⟨(slice_facts hpre).1, elems_mapped hpre.2.1⟩

/-- **The scan's facts across a leaf** that writes nothing. -/
theorem base_leaf (hpre : Pre K rt S σ xs m0) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP sz k S xs m0 c P g st) (hrs0 : c.rs[0]? = some (17, 8))
    (hb : Base K rt σ xs m0 st.data) {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy [] = true) : Base K rt σ xs m0 st'.data := by
  obtain ⟨hdf, hinv, hv⟩ := hb
  obtain ⟨hinv', hv'⟩ := leaf_fr hpre (Nat.zero_le S) K.local hA hrs0 hm hw rfl hinv rfl hv
  exact ⟨hm.df.trans hdf, hinv', hv'⟩

/-- **The tail call of `quicksort`** from a scan leaf, the slice as it was: the function's return. -/
theorem tail_done (hq : QuicksortSpec C.ql rt S K.At sz K.Le 127) (hpre : Pre K rt S σ xs m0)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtP sz k S xs m0 c P g st) (hrs0 : c.rs[0]? = some (17, 8)) (hd : c.dirty = [(0, 0, 0)])
    (hb : Base K rt σ xs m0 st.data) {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Kraken.label! C.ql) (hok : ProverAsm.Commit.X64.Finish.tailOk 0 c.toCut Sy [] = true)
    (hw : writesWithin Sy [] = true)
    (hregs : Sy.reg .rdi = some (.var 5) ∧ Sy.reg .rsi = some (.var 4) ∧ Sy.reg .rdx = some (.lit 0) ∧
      Sy.reg .rcx = some limS) :
    Eventually (step1 Host.exe) (DoneP K rt S σ xs m0) st' := by
  obtain ⟨hrsp, hret, hsv, hso⟩ := ProverAsm.Commit.X64.Finish.At2.tail hA hm hok
  obtain ⟨hdf, hinv, hv⟩ := base_leaf hpre hA hrs0 hb hm hw
  have hk : Kept m0.dmem st'.data.dmem := hsv.2
  have hrdi : reg st'.data .rdi = reg m0 .rdi := (hm.regs .rdi _ hregs.1).trans (hA.fixed.regs .rdi)
  have hrsi : reg st'.data .rsi = reg m0 .rsi := (hm.regs .rsi _ hregs.2.1).trans (hA.fixed.regs .rsi)
  have hrdx : reg st'.data .rdx = 0 := hm.regs .rdx _ hregs.2.2.1
  have hso' : SameOutside m0.dmem st'.data.dmem (Before S sz xs.length m0) := hso.mono fun a h => by
    rcases h with h | h | h | h
    · rw [hd] at h; exact absurd h (noLim (by decide))
    · exact .inr (.inl h)
    · refine .inl ?_
      unfold Out at h; unfold scratch; rwa [Nat.sub_zero] at h
    · exact .inr (.inr h)
  have hpre0 : SortPre rt S σ K.At sz 0 xs m0 := ⟨hpre.1, hpre.2.1, hpre.2.2.1, Nat.zero_le _, hpre.2.2.2.2⟩
  have hP : QuicksortPre rt S σ K.At sz K.Le 127 xs st'.data :=
    ⟨tail_pre hpre0 hrsp hk hso' hinv hv hrdi hrsi hdf, .inl hrdx, fun h => absurd hrdx h,
      by rw [show reg st'.data .rcx = _ from hm.regs .rcx _ hregs.2.2.2]; exact lim_le _⟩
  have := hq σ xs st'.data hP
  obtain ⟨d1, pc⟩ := st'
  simp only at hpc
  subst hpc
  refine Eventually.mono this fun st h => ?_
  rcases h with ⟨h1, h2, h3⟩ | h
  · exact .inl ⟨h1.trans hret, h2.trans (by rw [hrsp]), tail_post hpre hrsp hsv hso' hinv hrdi h3⟩
  · exact .inr h

/-- **From the entry**: `c0`, the first two elements a region. -/
theorem entry_step (hp : Placed C.code k) (hpre : Pre K rt S σ xs m0) :
    Eventually (step1 Host.exe) (fun st => ∃ g, AtP sz k S xs m0 (c0 sz) (PC0 K rt σ xs m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre (Nat.zero_le S)
  have hn := hpre.2.2.2.1
  have hsz := K.hko
  obtain ⟨SE, hwE, okE, wwE⟩ := C.wE
  refine At2.walk hp hA hwE ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e5 : g0 m0 0 5 = reg m0 .rdi := g0_reg .rdi
  refine .done _ ⟨_, hA.next (B := c0 sz) hm hpc (σ := []) (p := 1) (lim := []) okE
    (fresh hpre (Nat.zero_le S) (slice_area hpre) hk (by show some (g0 m0 0 17, 8) = _; rw [g0_17]) rfl
      (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 _ => ?_))
    (fun q hq => by
      rw [List.mem_singleton.1 hq]
      show g0 m0 0 5 = g0 m0 0 5 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => absurd h (noLim (by decide))) .inr)
    (base_leaf hpre hA rfl ⟨hA.p, hpre.1.2.1, hpre.2.1⟩ hm wwE)⟩
  · have hr2 := regions_lt (B := (c0 sz).toCut) hb
    obtain rfl : r = 1 := by simp [c0] at hr2; omega
    have hb' : (some (g0 m0 0 5, 2 * sz) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    rw [e5, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have h2 := Nat.mul_le_mul_left sz (show 2 ≤ xs.length by omega)
    exact ⟨by omega, _, List.mem_singleton_self _, 0, by rw [Nat.mul_comm] at h2; omega,
      by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
  · have h1 := regions_lt (B := (c0 sz).toCut) hb
    have h2 := regions_lt (B := (c0 sz).toCut) hb2
    simp [c0] at h1 h2
    omega

/-- **A leaf at the scan's cut.** -/
theorem to_scan (hpre : Pre K rt S σ xs m0) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP sz k S xs m0 A P g st) (hd : A.dirty = [(0, 0, 0)])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {down : Bool}
    (hpc : st'.pc = Host.addrOf (k + (scanCut down).i)) {σ' : List (Nat × Sym)}
    (hok : edgeOk2 σ' A (scanCut down) 1 Sy [] = true) (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17)
    (hP : PScan K rt σ xs m0 down (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtP sz k S xs m0 (scanCut down) (PScan K rt σ xs m0 down) (gOf σ' (A.envAt k g st.data)) st' := by
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨-, i, -, hi, -, -, -, -, h22, -⟩ := id hP
  have hrs : ∀ g', ((scanCut down).regions g') = [(g' 17, 8), (g' 22, 8)] := fun g' => by cases down <;> rfl
  refine hA.next hm hpc hok
    (fresh hpre (Nat.zero_le S) (slice_area hpre) hk (by rw [hrs, h17, base17 hA]; rfl) (by cases down <;> rfl)
      (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 _ => ?_))
    (fun q hq => by cases down <;> cases hq) (fun q hq => by cases down <;> cases hq)
    (fun a h => h.elim (fun h => absurd h (noLim (by rw [hd]; decide))) .inr) hP
  · rw [hrs] at hb
    match r, hb with
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by decide, _, List.mem_singleton_self _, sz * i + ko, K.key_le hi, h22⟩
  · rw [hrs] at hb hb2
    match r, r2, hb, hb2 with
    | 1, 1, _, _ => exact absurd rfl hne

/-- **A leaf at `fin`.** -/
theorem to_fin {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP sz k S xs m0 A P g st) (hd : A.dirty = [(0, 0, 0)])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + fin.i))
    (hok : edgeOk2 [] A fin 1 Sy [] = true)
    (hP : PFin K rt σ xs m0 (gOf [] (A.envAt k g st.data)) st'.data) :
    AtP sz k S xs m0 fin (PFin K rt σ xs m0) (gOf [] (A.envAt k g st.data)) st' :=
  hA.next hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => absurd h (noLim (by rw [hd]; decide))) .inr) hP

/-- **From `c0`**: the scan at `2`, its direction the first two keys'. -/
theorem c0_step (hp : Placed C.code k) (hpre : Pre K rt S σ xs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP sz k S xs m0 (c0 sz) (PC0 K rt σ xs m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ down g', AtP sz k S xs m0 (scanCut down) (PScan K rt σ xs m0 down) g' st') st := by
  have hb : Base K rt σ xs m0 st.data := hA.p
  have hv := hb.2.2
  have hn := hpre.2.2.2.1
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  let E := (c0 sz).envAt k g st.data
  have hr1 : E.regions[1]? = some (reg m0 .rdi, 2 * sz) := by show some (g 5, 2 * sz) = _; rw [e5]
  have L16 : E.load 1 ko 8 = kb K xs 0 := load_key (env := E) hr1 hv (by omega) (by rw [Nat.mul_zero, Nat.zero_add])
  have L40 : E.load 1 (sz + ko) 8 = kb K xs 1 := load_key (env := E) hr1 hv (by omega) (by rw [Nat.mul_one])
  have k0 := kb_toNat hv (show 0 < xs.length by omega)
  have k1 := kb_toNat hv (show 1 < xs.length by omega)
  have h22 : gOf (σ0 sz ko) E 22 = reg m0 .rdi + BitVec.ofNat 64 (sz * 2 + ko) := by
    show BinOp.apply .add .W64 (g 5) (BitVec.ofNat 64 (2 * sz + ko)) = _
    simp only [BinOp.apply, low_W64, ext_W64, e5, Nat.mul_comm 2 sz]
  have x0 : xs[0]? = some xs[0] := List.getElem?_eq_getElem (by omega)
  have x1 : xs[1]? = some xs[1] := List.getElem?_eq_getElem (by omega)
  rw [kw_eq (by omega)] at k0
  rw [kw_eq (by omega)] at k1
  obtain ⟨SC, hwC, okC0Up, okC0Dn, wwC0⟩ := C.wC0
  refine At2.walk hp hA hwC ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hc1 : (c0C sz ko).eval E = true := hc.1
    simp only [c0C, ev_not, ev_ult, ev_load, L16, L40, k0, k1, Bool.not_eq_true', decide_eq_false_iff_not,
      Nat.not_lt] at hc1
    refine .done _ ⟨false, _, to_scan (down := false) hpre hA rfl hm hpc okC0Up rfl
      ⟨base_leaf hpre hA rfl hb hm wwC0, 2, le_rfl, by omega, rfl, L16, L40, L40, h22,
        by rw [kw_eq (by omega), kw_eq (by omega)]; simp [Nat.not_lt.2 hc1], adj_two x0 x1 hc1⟩⟩
  · have hc1 : (c0C sz ko).eval E = false := hc.1
    simp only [c0C, ev_not, ev_ult, ev_load, L16, L40, k0, k1, Bool.not_eq_false', decide_eq_true_eq] at hc1
    refine .done _ ⟨true, _, to_scan (down := true) hpre hA rfl hm hpc okC0Dn rfl
      ⟨base_leaf hpre hA rfl hb hm wwC0, 2, le_rfl, by omega, rfl, L16, L40, L40, h22,
        by rw [kw_eq (by omega), kw_eq (by omega)]; simp [hc1], adj_two x0 x1 hc1⟩⟩

/-- The scan's facts, unpacked, with the key at `i`. -/
theorem scan_facts (hpre : Pre K rt S σ xs m0) {down : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP sz k S xs m0 (scanCut down) (PScan K rt σ xs m0 down) g st) :
    ∃ i, 2 ≤ i ∧ i < xs.length ∧ g 20 = BitVec.ofNat 64 i ∧ g 4 = BitVec.ofNat 64 xs.length ∧
      ((scanCut down).envAt k g st.data).load 1 0 8 = kb K xs i ∧ (g 21).toNat = kw K xs (i - 1) ∧
      (kb K xs i).toNat = kw K xs i ∧ (if down then Desc K xs i else Asc K xs i) ∧
      down = decide (kw K xs 1 < kw K xs 0) ∧ g 22 = reg m0 .rdi + BitVec.ofNat 64 (sz * i + ko) ∧
      g 18 = kb K xs 0 ∧ g 19 = kb K xs 1 := by
  obtain ⟨⟨-, -, hv⟩, i, hi2, hi, h20, h18, h19, h21, h22, hdn, hrun⟩ := hA.p
  have hr1 : ((scanCut down).envAt k g st.data).regions[1]? = some (g 22, 8) := by cases down <;> rfl
  refine ⟨i, hi2, hi, h20, (hA.fixed.regs .rsi).trans (rsi_eq hpre), load_key hr1 hv hi (by rw [h22, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]),
    by rw [h21, kb_toNat hv (by omega)], kb_toNat hv hi, hrun, hdn, h22, h18, h19⟩

/-- Where a step of the scan goes: the function's end, the next element, or `fin`. -/
def ScanNext (K : KeyElem α sz ko) (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List α) (m0 : MachineData) (down : Bool)
    (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  DoneP K rt S σ xs m0 st' ∨
    (∃ g', AtP sz k S xs m0 (scanCut down) (PScan K rt σ xs m0 down) g' st' ∧ (g 20).toNat < (g' 20).toNat) ∨
    ∃ g', AtP sz k S xs m0 fin (PFin K rt σ xs m0) g' st'

omit [Host] in
/-- The run, one element longer. -/
theorem run_succ {down : Bool} {i : Nat} (hi : i < xs.length) (h1 : 1 ≤ i) (hrun : if down then Desc K xs i else Asc K xs i)
    (hd : down = true → kw K xs i < kw K xs (i - 1)) (hu : down = false → kw K xs (i - 1) ≤ kw K xs i) :
    if down then Desc K xs (i + 1) else Asc K xs (i + 1) := by
  have xa : xs[i - 1]? = some xs[i - 1] := List.getElem?_eq_getElem (by omega)
  have xb : xs[i]? = some xs[i] := List.getElem?_eq_getElem hi
  cases down
  · have := hu rfl
    rw [kw_eq (i := i - 1) (by omega), kw_eq (i := i) hi] at this
    exact adj_succ hrun h1 xa xb this
  · have := hd rfl
    rw [kw_eq (i := i - 1) (by omega), kw_eq (i := i) hi] at this
    exact adj_succ hrun h1 xa xb this

/-- **The scan's next element.** -/
theorem scan_next (hpre : Pre K rt S σ xs m0) {down : Bool} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtP sz k S xs m0 (scanCut down) (PScan K rt σ xs m0 down) g st) {Sy : SState}
    (hm : Match ((scanCut down).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (scanCut down).i))
    (hok : edgeOk2 (σ1 sz) (scanCut down) (scanCut down) 1 Sy [] = true) (hw : writesWithin Sy [] = true) {i : Nat}
    (h20 : g 20 = BitVec.ofNat 64 i) (hi : i + 1 < xs.length)
    (hrun : if down then Desc K xs (i + 1) else Asc K xs (i + 1)) :
    ∃ g', AtP sz k S xs m0 (scanCut down) (PScan K rt σ xs m0 down) g' st' ∧ (g 20).toNat < (g' 20).toNat := by
  obtain ⟨i', hi2', hi', h20', -, hL, -, -, -, hdn, h22, h18, h19⟩ := scan_facts hpre hA
  obtain rfl : i' = i := by
    rw [h20', ofNat_inj (by have := len_lt hpre; omega) (by have := len_lt hpre; omega)] at h20; exact h20
  have hrs0 : (scanCut down).rs[0]? = some (17, 8) := by cases down <;> rfl
  have hr1 : ((scanCut down).envAt k g st.data).regions[1]? = some (g 22, 8) := by cases down <;> rfl
  have e20 : gOf (σ1 sz) ((scanCut down).envAt k g st.data) 20 = BitVec.ofNat 64 (i' + 1) := by
    show BinOp.apply .add .W64 (g 20) (BitVec.ofNat 64 1) = _
    rw [h20']; simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
  have hb := hA.p.1
  refine ⟨_, to_scan hpre hA (by cases down <;> rfl) hm hpc hok rfl
    ⟨base_leaf hpre hA hrs0 hb hm hw, i' + 1, by omega, hi, e20, h18, h19, hL, ?_, hdn, hrun⟩, ?_⟩
  · show ((scanCut down).envAt k g st.data).base 1 + BitVec.ofInt 64 (sz : Int) = _
    rw [Env.base_eq hr1, h22, BitVec.add_assoc, BitVec.ofInt_natCast, ← BitVec.ofNat_add, Nat.mul_succ,
      Nat.add_right_comm]
  · have := len_lt hpre
    rw [e20, h20', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- **The run is the whole slice.** -/
theorem scan_fin (hpre : Pre K rt S σ xs m0) {down : Bool} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtP sz k S xs m0 (scanCut down) (PScan K rt σ xs m0 down) g st) {Sy : SState}
    (hm : Match ((scanCut down).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + fin.i))
    (hok : edgeOk2 [] (scanCut down) fin 1 Sy [] = true) (hw : writesWithin Sy [] = true)
    (hrun : if down then Desc K xs xs.length else Asc K xs xs.length) :
    ∃ g', AtP sz k S xs m0 fin (PFin K rt σ xs m0) g' st' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hdn, -, h18, h19⟩ := scan_facts hpre hA
  have hrs0 : (scanCut down).rs[0]? = some (17, 8) := by cases down <;> rfl
  refine ⟨_, to_fin hA (by cases down <;> rfl) hm hpc hok ⟨base_leaf hpre hA hrs0 hA.p.1 hm hw, h18, h19, ?_, ?_⟩⟩
  · intro h; rw [show down = true by simp [hdn, h]] at hrun; exact hrun
  · intro h; rw [show down = false by simp [hdn, h]] at hrun; exact hrun

/-- A scan leaf's conditions, as facts on the keys and the lengths. -/
local macro "norm_conds " h:ident : tactic =>
  `(tactic| simp only [CondsOk, AllOf, ev_not, ev_eq, ev_ult, ev_load, ev_var, ev_add, ev_lit, Coarsen.envAt_vars,
    Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, and_true] at $h:ident)

set_option linter.unusedSimpArgs false in
/-- **A step of the scan.** -/
theorem scan_step (hq : QuicksortSpec C.ql rt S K.At sz K.Le 127) (hp : Placed C.code k)
    (hpre : Pre K rt S σ xs m0) {down : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP sz k S xs m0 (scanCut down) (PScan K rt σ xs m0 down) g st) :
    Eventually (step1 Host.exe) (ScanNext K k S rt σ xs m0 down g) st := by
  obtain ⟨i, hi2, hi, h20, h4, hL, h21, hki, hrun, -, -, -, -⟩ := scan_facts hpre hA
  have hb := hA.p.1
  have hlb := len_lt hpre
  have hrs0 : (scanCut down).rs[0]? = some (17, 8) := by cases down <;> rfl
  have e1 : BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  have e1' : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := e1
  have q1 := ofNat_inj (a := i) (b := xs.length) (by omega) (by omega)
  have q2 := ofNat_inj (a := xs.length) (b := i + 1) (by omega) (by omega)
  have q3 := ofNat_inj (a := i + 1) (b := xs.length) (by omega) (by omega)
  have k21 : (g 21).toNat = kw K xs (i - 1) := h21
  obtain ⟨S0, S1, S2, hw, okT, ww0, regs0, okN, okF, ww2⟩ := C.wScan down
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact Eventually.mono (tail_done hq hpre hA hrs0 (by cases down <;> rfl) hb hm hpc okT ww0 regs0) fun _ h => .inl h
  · cases down <;>
    · norm_conds hc
      simp only [brkC, brk, ↓reduceIte, ev_not, ev_ult, ev_load, ev_var, Coarsen.envAt_vars, Bool.not_eq_true',
        Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, hL, hki, k21, h20, h4, e1, e1', q1, q2,
        q3] at hc
      omega
  · cases down <;>
    · norm_conds hc
      simp only [brkC, brk, ↓reduceIte, ev_not, ev_ult, ev_load, ev_var, Coarsen.envAt_vars, Bool.not_eq_true',
        Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, hL, hki, k21, h20, h4, e1, e1', q1, q2,
        q3] at hc
      exact .done _ (.inr (.inl (scan_next hpre hA hm hpc okN ww2 h20 (by omega)
        (run_succ hi (by omega) hrun (fun h => by first | omega | exact absurd h (by decide)) fun h => by first | omega | exact absurd h (by decide)))))
  · cases down <;>
    · norm_conds hc
      simp only [brkC, brk, ↓reduceIte, ev_not, ev_ult, ev_load, ev_var, Coarsen.envAt_vars, Bool.not_eq_true',
        Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, hL, hki, k21, h20, h4, e1, e1', q1, q2,
        q3] at hc
      have hrun' := run_succ hi (by omega) hrun (fun h => by first | omega | exact absurd h (by decide)) fun h => by first | omega | exact absurd h (by decide)
      rw [show i + 1 = xs.length by omega] at hrun'
      exact .done _ (.inr (.inr (scan_fin hpre hA hm hpc okF ww2 hrun')))

/-- **A non-descending run over the whole slice returns**, the slice sorted as it is. -/
theorem fin_ret (hpre : Pre K rt S σ xs m0) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtP sz k S xs m0 fin (PFin K rt σ xs m0) g st) {Sy : SState}
    (hm : Match (fin.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (fin.envAt k g st.data)))
    (hok : exitOk 0 fin.toCut Sy (.var 16) [] = true) (hw : writesWithin Sy [] = true)
    (hc : (SBool.not (.cmp .ult .W64 (.var 19) (.var 18))).eval (fin.envAt k g st.data) = true) :
    DoneP K rt S σ xs m0 st' := by
  obtain ⟨hb, h18, h19, -, hasc⟩ := hA.p
  have hn := hpre.2.2.2.1
  have k0 := kb_toNat hb.2.2 (show 0 < xs.length by omega)
  have k1 := kb_toNat hb.2.2 (show 1 < xs.length by omega)
  simp only [ev_not, ev_ult, ev_var, Coarsen.envAt_vars, h18, h19, k0, k1, Bool.not_eq_true',
    decide_eq_false_iff_not] at hc
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) hok
  obtain ⟨hdf, hinv, hv⟩ := base_leaf hpre hA rfl hb hm hw
  exact .inl ⟨e1, e2, post_of hpre (Nat.zero_le S) hA rfl rfl (fun a h => absurd h (noLim (by decide)))
    e3 hdf (hA.kept.trans (hm.kept_ro hA.wf)) e4 hinv hv (List.Perm.refl _)
    (pairwise_of_adj (R := K.Le) (fun _ _ _ h1 h2 => Nat.le_trans h1 h2) (hasc hc))⟩

end

end

end ProverAsm.Bus.X64.Sort.IpnKey
