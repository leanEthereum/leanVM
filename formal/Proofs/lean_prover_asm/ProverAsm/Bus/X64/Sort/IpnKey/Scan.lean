module

public import ProverAsm.Bus.X64.Sort.IpnKey.Facts
public import ProverAsm.Bus.X64.Sort.Stop

/-!
# An `ipnsort`'s scan: from the entry to a run over the whole slice

`entry_step`: from the entry to `c0`. `c0_step`: the first two elements choose the run's direction. `scan_step`: the
run goes on to the next element, ends the slice (`fin`), or breaks, and the function tail-calls its `quicksort` with
no ancestor pivot and the limit `2 ⌊log₂ n⌋`, at most `127` (`tail_done`); the callee's return is the function's.
`fin_ret`: a non-descending run over the whole slice returns, the slice sorted as it is.
-/

namespace ProverAsm.Bus.X64.Sort.IpnKey

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

section
variable [Host] {Stp : MachineState → Prop} {α : Type} {sz : Nat} {C : ScanElem α sz} {Cd : ScanCode C} {k : Nat}
  {rt : Runtime} {S : Nat} {σ : RtState} {xs : List α} {m0 : MachineData}

/-- The precondition. -/
abbrev Pre (C : ScanElem α sz) (rt : Runtime) (S : Nat) (σ : RtState) (xs : List α) (m0 : MachineData) : Prop :=
  SortPre rt S σ C.At sz 21 xs m0

/-- Where a run ends: the return, or `Stp`. -/
abbrev DonePS (Stp : MachineState → Prop) (C : ScanElem α sz) (rt : Runtime) (S : Nat) (σ : RtState) (xs : List α)
    (m0 : MachineData) : MachineState → Prop :=
  DoneS Stp rt S σ C.At sz (List.Pairwise C.Le) xs m0

/-- Where a run ends: the return, or a stop entry. -/
abbrev DoneP (C : ScanElem α sz) (rt : Runtime) (S : Nat) (σ : RtState) (xs : List α) (m0 : MachineData) :
    MachineState → Prop :=
  Done rt S σ C.At sz (List.Pairwise C.Le) xs m0

/-- A cut of the function. -/
abbrev AtP (C : ScanElem α sz) (k : Nat) (S : Nat) (xs : List α) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 C.H.F (Out S C.H.F m0) (Hs m0 sz xs.length) c P g st

/-- The length, as the entry has it. -/
theorem rsi_eq (hpre : Pre C rt S σ xs m0) : reg m0 .rsi = BitVec.ofNat 64 xs.length := by
  rw [← hpre.2.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The slice's length bound. -/
theorem len_bound (hpre : Pre C rt S σ xs m0) : sz * xs.length < 2 ^ 64 := by
  have := slice_end hpre; omega

/-- The length's bound, elements being at least `8` bytes. -/
theorem len_lt (hpre : Pre C rt S σ xs m0) : xs.length < 2 ^ 61 := by
  have := len_bound hpre
  have := Nat.mul_le_mul_right xs.length C.hsz
  omega

/-- The slice, the one area the cuts' regions lie in. -/
theorem slice_area (hpre : Pre C rt S σ xs m0) :
    ∀ x ∈ [(reg m0 .rdi, sz * xs.length)], OffStack m0 S x.1 x.2 ∧ Mapped m0.dmem x.1 x.2 := fun x hx => by
  rw [List.mem_singleton] at hx
  subst hx
  exact ⟨(slice_facts hpre).1, elems_mapped hpre.2.1⟩

/-- A cut's frame, region `0`. -/
theorem reg0 {c : Cut2} {F : Nat} (hrs0 : c.rs[0]? = some (17, F + 8)) {kk : Nat}
    {g : Nat → BitVec 64} {d : MachineData} : (c.envAt kk g d).regions[0]? = some (g 17, F + 8) := by
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, hrs0]; rfl

/-- **The scan's facts across a leaf** that writes the frame only. -/
theorem base_leaf (hpre : Pre C rt S σ xs m0) (hS : C.H.F ≤ S) {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP C k S xs m0 c P g st)
    (hrs0 : c.rs[0]? = some (17, C.H.F + 8)) (hb : Base C rt σ xs m0 st.data) {Sy : SState}
    (hm : Match (c.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : Fr C.H.F lim = true) : Base C rt σ xs m0 st'.data := by
  obtain ⟨hdf, hinv, hv⟩ := hb
  obtain ⟨hinv', hv'⟩ := leaf_fr hpre hS C.local hA hrs0 hm hw hl hinv rfl hv
  exact ⟨hm.df.trans hdf, hinv', hv'⟩

omit [Host] in
theorem fr_frame (F : Nat) : Fr F [(0, 0, F)] = true := by simp [Fr]

/-- The frame's dirty bytes are scratch. -/
theorem frame_scratch (hpre : Pre C rt S σ xs m0) (hS : C.H.F ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP C k S xs m0 c P g st) (hrs0 : c.rs[0]? = some (17, C.H.F + 8)) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) [(0, 0, C.H.F)] a) : scratch m0 S a := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨q, hq, b, n, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [reg0 hrs0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [base17 hA, ProverAsm.Bus.X64.LayoutTables.rsp_sub (by omega)] at h1 h2
  have ha := a.isLt
  unfold scratch InRange
  rw [BitVec.toNat_sub, ProverAsm.Bus.X64.LayoutTables.rsp_sub (by omega)]
  dsimp only at h1 h2
  omega

/-- **The tail call of `quicksort`** from a scan leaf, the slice as it was: the function's return. -/
theorem tail_done (hq : QuicksortS Stp Cd.ql rt S C.At sz C.Le 127) (hpre : Pre C rt S σ xs m0) (hS : C.H.F ≤ S)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtP C k S xs m0 c P g st) (hrs0 : c.rs[0]? = some (17, C.H.F + 8)) (hd : c.dirty = [(0, 0, C.H.F)])
    (hb : Base C rt σ xs m0 st.data) {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Kraken.label! Cd.ql) (hok : ProverAsm.Commit.X64.Finish.tailOk C.H.F c.toCut Sy [] = true)
    (hw : writesWithin Sy [] = true)
    (hregs : Sy.reg .rdi = some (.var 5) ∧ Sy.reg .rsi = some (.var 4) ∧ Sy.reg .rdx = some (.lit 0) ∧
      Sy.reg .rcx = some limS) :
    Eventually (step1 Host.exe) (DonePS Stp C rt S σ xs m0) st' := by
  obtain ⟨hrsp, hret, hsv, hso⟩ := ProverAsm.Commit.X64.Finish.At2.tail hA hm hok
  obtain ⟨hdf, hinv, hv⟩ := base_leaf hpre hS hA hrs0 hb hm hw rfl
  have hk : Kept m0.dmem st'.data.dmem := hsv.2
  have hrdi : reg st'.data .rdi = reg m0 .rdi := (hm.regs .rdi _ hregs.1).trans (hA.fixed.regs .rdi)
  have hrsi : reg st'.data .rsi = reg m0 .rsi := (hm.regs .rsi _ hregs.2.1).trans (hA.fixed.regs .rsi)
  have hrdx : reg st'.data .rdx = 0 := hm.regs .rdx _ hregs.2.2.1
  have hso' : SameOutside m0.dmem st'.data.dmem (Before S sz xs.length m0) := hso.mono fun a h => by
    rcases h with h | h | h | h
    · rw [hd, List.append_nil] at h; exact .inl (frame_scratch hpre hS hA hrs0 h)
    · exact .inr (.inl h)
    · refine .inl ?_
      unfold Out at h; unfold scratch
      exact Nat.lt_of_lt_of_le h (Nat.sub_le S _)
    · exact .inr (.inr h)
  have hpre0 : SortPre rt S σ C.At sz 0 xs m0 := ⟨hpre.1, hpre.2.1, hpre.2.2.1, Nat.zero_le _, hpre.2.2.2.2⟩
  have hP : QuicksortPre rt S σ C.At sz C.Le 127 xs st'.data :=
    ⟨tail_pre hpre0 hrsp hk hso' hinv hv hrdi hrsi hdf, .inl hrdx, fun h => absurd hrdx h,
      by rw [show reg st'.data .rcx = _ from hm.regs .rcx _ hregs.2.2.2]; exact lim_le _⟩
  have := hq σ xs st'.data hP
  obtain ⟨d1, pc⟩ := st'
  simp only at hpc
  subst hpc
  refine Eventually.mono this fun st h => ?_
  rcases h with ⟨h1, h2, h3⟩ | h
  · exact .inl ⟨h1.trans hret, h2.trans (by rw [hrsp]), tail_post C.moves.local C.mapped hpre hrsp hsv hso' hinv hrdi hv h3⟩
  · exact .inr h

/-- The frame's dirty bytes and a leaf's writes to them, at the next cut. -/
theorem frame_next {A B : Cut2} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h0A : A.rs[0]? = some (17, C.H.F + 8)) (h0B : B.rs[0]? = some (17, C.H.F + 8)) (h17 : g' 17 = g 17)
    (hd : A.dirty = [(0, 0, C.H.F)]) (hdB : B.dirty = [(0, 0, C.H.F)]) {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q = (0, 0, C.H.F)) {a : BitVec 64} (h : InLim (A.envAt k g d) (A.dirty ++ lim) a) :
    InLim (B.envAt k g' d') B.dirty a := by
  rw [hdB]
  refine frame_cov (E := A.envAt k g d) (reg0 h0A) (by rw [reg0 h0B, h17]) ?_
  obtain ⟨q, hq, h⟩ := h
  rw [hd, List.mem_append, List.mem_singleton] at hq
  rcases hq with rfl | hq
  · exact ⟨_, List.mem_singleton_self _, h⟩
  · obtain rfl := hl q hq
    exact ⟨_, List.mem_singleton_self _, h⟩

/-- **From the entry**: `c0`, the first two elements a region. -/
theorem entry_step (hp : Placed Cd.code k) (hpre : Pre C rt S σ xs m0) (hS : C.H.F ≤ S) :
    Eventually (step1 Host.exe) (fun st => ∃ g, AtP C k S xs m0 (c0 C.H sz) (PC0 C rt σ xs m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre hS
  have hn := hpre.2.2.2.1
  obtain ⟨SE, hwE, okE, wwE⟩ := Cd.wE
  refine At2.walk hp hA hwE ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have e5 : g0 m0 C.H.F 5 = reg m0 .rdi := g0_reg .rdi
  refine .done _ ⟨_, hA.next (B := c0 C.H sz) hm hpc (σ := []) (p := 1) (lim := []) okE
    (fresh hpre hS (slice_area hpre) hk (by show some (g0 m0 C.H.F 17, C.H.F + 8) = _; rw [g0_17]) rfl
      (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 _ => ?_))
    (fun q hq => by
      rw [List.mem_singleton.1 hq]
      show g0 m0 C.H.F 5 = g0 m0 C.H.F 5 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => absurd h (noLim fun q hq => by simp [Cut2.entry, Cut.entry] at hq)) .inr)
    (base_leaf (c := entry C.H) hpre hS hA rfl ⟨hA.p, hpre.1.2.1, hpre.2.1⟩ hm wwE rfl)⟩
  · have hr2 := regions_lt (B := (c0 C.H sz).toCut) hb
    obtain rfl : r = 1 := by simp [c0] at hr2; omega
    have hb' : (some (g0 m0 C.H.F 5, 2 * sz) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    rw [e5, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have h2 := Nat.mul_le_mul_left sz (show 2 ≤ xs.length by omega)
    have := C.hsz
    exact ⟨by omega, _, List.mem_singleton_self _, 0, by rw [Nat.mul_comm] at h2; omega,
      by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]⟩
  · have h1 := regions_lt (B := (c0 C.H sz).toCut) hb
    have h2 := regions_lt (B := (c0 C.H sz).toCut) hb2
    simp [c0] at h1 h2
    omega

/-- **A leaf at the scan's cut.** -/
theorem to_scan (hpre : Pre C rt S σ xs m0) (hS : C.H.F ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP C k S xs m0 A P g st)
    (h0A : A.rs[0]? = some (17, C.H.F + 8)) (hd : A.dirty = [(0, 0, C.H.F)])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {down : Bool}
    (hpc : st'.pc = Host.addrOf (k + (scanCut C.H down).i)) {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q = (0, 0, C.H.F))
    (hok : edgeOk2 σ' A (scanCut C.H down) 1 Sy lim = true) (h17 : gOf σ' (A.envAt k g st.data) 17 = g 17)
    (hP : PScan C rt σ xs m0 down (gOf σ' (A.envAt k g st.data)) st'.data) :
    AtP C k S xs m0 (scanCut C.H down) (PScan C rt σ xs m0 down) (gOf σ' (A.envAt k g st.data)) st' := by
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨-, i, -, hi, -, h22, hG, -⟩ := id hP
  have hrs : ∀ g', ((scanCut C.H down).regions g') = [(g' 17, C.H.F + 8), (g' 22, C.H.rsz)] := fun g' => by
    cases down <;> rfl
  have h0B : (scanCut C.H down).rs[0]? = some (17, C.H.F + 8) := by cases down <;> rfl
  refine hA.next hm hpc hok
    (fresh hpre hS (slice_area hpre) hk (by rw [hrs, h17, base17 hA]; rfl) (by cases down <;> rfl)
      (fun r b n hr hb => ?_) (fun r r2 b n b2 n2 hr hr2 hne hb hb2 _ => ?_))
    (fun q hq => C.al_ok ((scanCut C.H down).envAt k (gOf σ' (A.envAt k g st.data)) st'.data) xs i hG
      (by show ((scanCut C.H down).regions _)[1]? = _; rw [hrs]; rfl) q (by cases down <;> exact hq))
    (fun q hq => by cases down <;> cases hq)
    (fun a h => h.elim (fun h => .inl (frame_next h0A h0B h17 hd (by cases down <;> rfl) hl h)) .inr) hP
  · rw [hrs] at hb
    match r, hb with
    | 1, hb =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have := C.win_le hi
      have := C.hko
      exact ⟨C.hrsz, _, List.mem_singleton_self _, sz * i + C.ko, by omega, h22⟩
  · rw [hrs] at hb hb2
    match r, r2, hb, hb2 with
    | 1, 1, _, _ => exact absurd rfl hne

/-- **A leaf at `fin`.** -/
theorem to_fin {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : AtP C k S xs m0 A P g st)
    (h0A : A.rs[0]? = some (17, C.H.F + 8)) (hd : A.dirty = [(0, 0, C.H.F)])
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (fin C.H).i))
    (hok : edgeOk2 [] A (fin C.H) 1 Sy [] = true)
    (hP : PFin C rt σ xs m0 (gOf [] (A.envAt k g st.data)) st'.data) :
    AtP C k S xs m0 (fin C.H) (PFin C rt σ xs m0) (gOf [] (A.envAt k g st.data)) st' :=
  hA.next hm hpc hok (fresh2_none (by rfl)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (frame_next h0A rfl rfl hd rfl (fun q hq => by cases hq) h)) .inr) hP

/-- **From `c0`**: the scan at `2`, its direction the first two elements'. -/
theorem c0_step (hp : Placed Cd.code k) (hpre : Pre C rt S σ xs m0) (hS : C.H.F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP C k S xs m0 (c0 C.H sz) (PC0 C rt σ xs m0) g st) :
    Eventually (step1 Host.exe)
      (fun st' => ∃ down g', AtP C k S xs m0 (scanCut C.H down) (PScan C rt σ xs m0 down) g' st') st := by
  have hb : Base C rt σ xs m0 st.data := hA.p
  have hv := hb.2.2
  have hn := hpre.2.2.2.1
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  let E := (c0 C.H sz).envAt k g st.data
  have hr1 : E.regions[1]? = some (E.vars 5, 2 * sz) := rfl
  obtain ⟨hc0, hG, h17, h20, h22⟩ := C.c0_ok E xs (by omega) hr1 (by rw [Coarsen.envAt_vars, e5]; exact hv)
  rw [Coarsen.envAt_vars, e5, Nat.mul_comm] at h22
  have x0 : xs[0]? = some (xs.getD 0 C.dflt) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have x1 : xs[1]? = some (xs.getD 1 C.dflt) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  obtain ⟨SC, hwC, okC0Up, okC0Dn, wwC0⟩ := Cd.wC0
  have hl : ∀ q ∈ [(0, 0, C.H.F)], q = (0, 0, C.H.F) := fun q hq => List.mem_singleton.1 hq
  refine At2.walk hp hA hwC ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have hle := hc0.1 hc.1
    refine .done _ ⟨false, _, to_scan (down := false) hpre hS hA rfl rfl hm hpc hl okC0Up h17
      ⟨base_leaf hpre hS hA rfl hb hm wwC0 (fr_frame _), 2, le_rfl, by omega, h20, h22, hG,
        iff_of_false Bool.false_ne_true (not_not.2 hle), adj_two x0 x1 hle⟩⟩
  · have hle : ¬C.Le _ _ := fun h => Bool.false_ne_true (hc.1.symm.trans (hc0.2 h))
    refine .done _ ⟨true, _, to_scan (down := true) hpre hS hA rfl rfl hm hpc hl okC0Dn h17
      ⟨base_leaf hpre hS hA rfl hb hm wwC0 (fr_frame _), 2, le_rfl, by omega, h20, h22, hG,
        iff_of_true rfl hle, adj_two (R := fun a b => ¬C.Le a b) x0 x1 hle⟩⟩

/-- The scan's facts, unpacked, with the scan's window. -/
theorem scan_facts {down : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP C k S xs m0 (scanCut C.H down) (PScan C rt σ xs m0 down) g st) :
    ∃ i, 2 ≤ i ∧ i < xs.length ∧ g 20 = BitVec.ofNat 64 i ∧
      g 22 = reg m0 .rdi + BitVec.ofNat 64 (sz * i + C.ko) ∧ C.G g xs i ∧
      ((scanCut C.H down).envAt k g st.data).regions[1]? = some (g 22, C.H.rsz) ∧
      (down = true ↔ ¬C.Le (xs.getD 0 C.dflt) (xs.getD 1 C.dflt)) ∧ (if down then Desc C xs i else Asc C xs i) := by
  obtain ⟨-, i, hi2, hi, h20, h22, hG, hdn, hrun⟩ := hA.p
  exact ⟨i, hi2, hi, h20, h22, hG, by cases down <;> rfl, hdn, hrun⟩

/-- Where a step of the scan goes: the function's end, the next element, or `fin`. -/
def ScanNext (C : ScanElem α sz) (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List α) (m0 : MachineData)
    (down : Bool) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  DoneP C rt S σ xs m0 st' ∨
    (∃ g', AtP C k S xs m0 (scanCut C.H down) (PScan C rt σ xs m0 down) g' st' ∧ (g 20).toNat < (g' 20).toNat) ∨
    ∃ g', AtP C k S xs m0 (fin C.H) (PFin C rt σ xs m0) g' st'

/-- Where a step of the scan goes: the function's end or `Stp`, the next element, or `fin`. -/
def ScanNextS (Stp : MachineState → Prop) (C : ScanElem α sz) (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List α)
    (m0 : MachineData) (down : Bool) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  DonePS Stp C rt S σ xs m0 st' ∨
    (∃ g', AtP C k S xs m0 (scanCut C.H down) (PScan C rt σ xs m0 down) g' st' ∧ (g 20).toNat < (g' 20).toNat) ∨
    ∃ g', AtP C k S xs m0 (fin C.H) (PFin C rt σ xs m0) g' st'

omit [Host] in
/-- The run, one element longer. -/
theorem run_succ {down : Bool} {i : Nat} (hi : i < xs.length) (h1 : 1 ≤ i)
    (hrun : if down then Desc C xs i else Asc C xs i)
    (hd : C.Le (xs.getD (i - 1) C.dflt) (xs.getD i C.dflt) ↔ down = false) :
    if down then Desc C xs (i + 1) else Asc C xs (i + 1) := by
  have xa : xs[i - 1]? = some (xs.getD (i - 1) C.dflt) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have xb : xs[i]? = some (xs.getD i C.dflt) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  cases down
  · exact adj_succ hrun h1 xa xb (hd.2 rfl)
  · exact adj_succ (R := fun a b => ¬C.Le a b) hrun h1 xa xb fun h => absurd (hd.1 h) (by decide)

/-- **The scan's next element.** -/
theorem scan_next (hpre : Pre C rt S σ xs m0) (hS : C.H.F ≤ S) {down : Bool} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : AtP C k S xs m0 (scanCut C.H down) (PScan C rt σ xs m0 down) g st) {Sy : SState}
    (hm : Match ((scanCut C.H down).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + (scanCut C.H down).i))
    (hok : edgeOk2 C.σ1 (scanCut C.H down) (scanCut C.H down) 1 Sy [] = true) (hw : writesWithin Sy [] = true)
    {i : Nat} (h20 : g 20 = BitVec.ofNat 64 i) (hi : i + 1 < xs.length)
    (hG : C.G (gOf C.σ1 ((scanCut C.H down).envAt k g st.data)) xs (i + 1))
    (hrun : if down then Desc C xs (i + 1) else Asc C xs (i + 1)) :
    ∃ g', AtP C k S xs m0 (scanCut C.H down) (PScan C rt σ xs m0 down) g' st' ∧ (g 20).toNat < (g' 20).toNat := by
  obtain ⟨i', hi2', hi', h20', h22, -, hr1, hdn, -⟩ := scan_facts hA
  obtain rfl : i' = i := by
    rw [h20', ofNat_inj (by have := len_lt hpre; omega) (by have := len_lt hpre; omega)] at h20; exact h20
  have h0 : (scanCut C.H down).rs[0]? = some (17, C.H.F + 8) := by cases down <;> rfl
  obtain ⟨e17, e20, e22⟩ := C.σ1_eq ((scanCut C.H down).envAt k g st.data)
  have e20' : gOf C.σ1 ((scanCut C.H down).envAt k g st.data) 20 = BitVec.ofNat 64 (i' + 1) := by
    rw [e20, Coarsen.envAt_vars, h20', ← BitVec.ofNat_add]
  refine ⟨_, to_scan hpre hS hA h0 (by cases down <;> rfl) hm hpc (fun q hq => by cases hq) hok e17
    ⟨base_leaf hpre hS hA h0 hA.p.1 hm hw rfl, i' + 1, by omega, hi, e20', ?_, hG, hdn, hrun⟩, ?_⟩
  · rw [e22, Env.base_eq hr1, h22, BitVec.add_assoc, BitVec.ofInt_natCast, ← BitVec.ofNat_add, Nat.mul_succ,
      Nat.add_right_comm]
  · have := len_lt hpre
    rw [e20', h20', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- **The run is the whole slice.** -/
theorem scan_fin (hpre : Pre C rt S σ xs m0) (hS : C.H.F ≤ S) {down : Bool} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : AtP C k S xs m0 (scanCut C.H down) (PScan C rt σ xs m0 down) g st) {Sy : SState}
    (hm : Match ((scanCut C.H down).envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (fin C.H).i))
    (hok : edgeOk2 [] (scanCut C.H down) (fin C.H) 1 Sy [] = true) (hw : writesWithin Sy [] = true)
    (hrun : if down then Desc C xs xs.length else Asc C xs xs.length) :
    ∃ g', AtP C k S xs m0 (fin C.H) (PFin C rt σ xs m0) g' st' := by
  obtain ⟨i, -, -, -, -, hG, -, hdn, -⟩ := scan_facts hA
  have h0 : (scanCut C.H down).rs[0]? = some (17, C.H.F + 8) := by cases down <;> rfl
  refine ⟨_, to_fin hA h0 (by cases down <;> rfl) hm hpc hok
    ⟨base_leaf hpre hS hA h0 hA.p.1 hm hw rfl, C.fin_G _ _ i hG, fun h => ?_, fun h => ?_⟩⟩
  · rw [show down = true from hdn.2 h] at hrun; exact hrun
  · rw [show down = false by cases down <;> simp_all] at hrun; exact hrun

/-- **A step of the scan.** -/
theorem scan_step (hq : QuicksortS Stp Cd.ql rt S C.At sz C.Le 127) (hp : Placed Cd.code k)
    (hpre : Pre C rt S σ xs m0) (hS : C.H.F ≤ S) {down : Bool} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP C k S xs m0 (scanCut C.H down) (PScan C rt σ xs m0 down) g st) :
    Eventually (step1 Host.exe) (ScanNextS Stp C k S rt σ xs m0 down g) st := by
  obtain ⟨i, hi2, hi, h20, h22, hG, hr1, -, hrun⟩ := scan_facts hA
  have hb := hA.p.1
  have hlb := len_lt hpre
  have h4 : g 4 = BitVec.ofNat 64 xs.length := (hA.fixed.regs .rsi).trans (rsi_eq hpre)
  have h0 : (scanCut C.H down).rs[0]? = some (17, C.H.F + 8) := by cases down <;> rfl
  obtain ⟨hbrk, hG'⟩ := C.scan_ok ((scanCut C.H down).envAt k g st.data) xs (reg m0 .rdi) i hi2 hi hG h22 hr1 hb.2.2
  have e1 : BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add _ _).symm
  have q1 := ofNat_inj (a := i) (b := xs.length) (by omega) (by omega)
  have q2 := ofNat_inj (a := xs.length) (b := i + 1) (by omega) (by omega)
  have hX : (SBool.cmp .eq .W64 (.var 20) (.var 4)).eval ((scanCut C.H down).envAt k g st.data) =
      decide (i = xs.length) := by
    simp only [ev_eq, ev_var, Coarsen.envAt_vars, h20, h4, q1]
  have hY : (SBool.cmp .eq .W64 (.var 4) (.bin .add .W64 (.var 20) (.lit 1))).eval
      ((scanCut C.H down).envAt k g st.data) = decide (xs.length = i + 1) := by
    simp only [ev_eq, ev_add, ev_var, ev_lit, Coarsen.envAt_vars, h20, h4, e1, q2]
  have hle : (C.brk down).eval ((scanCut C.H down).envAt k g st.data) = false →
      (C.Le (xs.getD (i - 1) C.dflt) (xs.getD i C.dflt) ↔ down = false) := fun hc2 => by
    have h := (hbrk down).not.1 fun h => Bool.false_ne_true (hc2.symm.trans h)
    cases down <;> simp only [Bool.false_eq_true, iff_false, iff_true, not_not, Bool.true_eq_false] at h ⊢ <;>
      exact h
  obtain ⟨S0, S1, S2, hw, okT, ww0, regs0, okN, okF, ww2⟩ := Cd.wScan down
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact Eventually.mono (tail_done hq hpre hS hA h0 (by cases down <;> rfl) hb hm hpc okT ww0 regs0)
      fun _ h => .inl h
  · have h1 : (!(SBool.cmp .eq .W64 (.var 20) (.var 4)).eval ((scanCut C.H down).envAt k g st.data)) = false :=
      hc.1
    rw [hX] at h1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
    omega
  · have h1 : (!(SBool.cmp .eq .W64 (.var 4) (.bin .add .W64 (.var 20) (.lit 1))).eval
        ((scanCut C.H down).envAt k g st.data)) = true := hc.1
    rw [hY] at h1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact .done _ (.inr (.inl (scan_next hpre hS hA hm hpc okN ww2 h20 (by omega) hG'
      (run_succ hi (by omega) hrun (hle hc.2.1)))))
  · have h1 : (!(SBool.cmp .eq .W64 (.var 4) (.bin .add .W64 (.var 20) (.lit 1))).eval
        ((scanCut C.H down).envAt k g st.data)) = false := hc.1
    rw [hY] at h1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
    have hrun' := run_succ hi (by omega) hrun (hle hc.2.1)
    rw [show i + 1 = xs.length by omega] at hrun'
    exact .done _ (.inr (.inr (scan_fin hpre hS hA hm hpc okF ww2 hrun')))

/-- **A non-descending run over the whole slice returns**, the slice sorted as it is. -/
theorem fin_ret (hpre : Pre C rt S σ xs m0) (hS : C.H.F ≤ S) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtP C k S xs m0 (fin C.H) (PFin C rt σ xs m0) g st) {Sy : SState}
    (hm : Match ((fin C.H).envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((fin C.H).envAt k g st.data)))
    (hok : exitOk C.H.F (fin C.H).toCut Sy (.var 16) [] = true) (hw : writesWithin Sy [] = true)
    (hc : C.finC.eval ((fin C.H).envAt k g st.data) = true) :
    DonePS Stp C rt S σ xs m0 st' := by
  obtain ⟨hb, hGF, -, hasc⟩ := hA.p
  have hn := hpre.2.2.2.1
  have hle := (C.fin_ok _ xs (reg m0 .rdi) (by omega) hGF hb.2.2).1 hc
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc (lim := []) hok
  obtain ⟨hdf, hinv, hv⟩ := base_leaf hpre hS hA rfl hb hm hw rfl
  exact .inl ⟨e1, e2, post_of hpre hS hA rfl (by simp [fin, FrD]) (fun a h => absurd h (noLim (by decide)))
    e3 hdf (hA.kept.trans (hm.kept_ro hA.wf)) e4 hinv hv (List.Perm.refl _)
    (pairwise_of_adj (R := C.Le) C.le_trans (hasc hle))⟩

/-- The run over the whole slice is strictly descending, when `fin`'s condition is false. -/
theorem fin_desc (hpre : Pre C rt S σ xs m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP C k S xs m0 (fin C.H) (PFin C rt σ xs m0) g st)
    (hc : C.finC.eval ((fin C.H).envAt k g st.data) = false) : Desc C xs xs.length := by
  obtain ⟨hb, hGF, hdesc, -⟩ := hA.p
  have hn := hpre.2.2.2.1
  refine hdesc fun h => ?_
  have := (C.fin_ok ((fin C.H).envAt k g st.data) xs (reg m0 .rdi) (by omega) hGF hb.2.2).2 h
  rw [hc] at this
  exact absurd this (by decide)

end

end

end ProverAsm.Bus.X64.Sort.IpnKey
