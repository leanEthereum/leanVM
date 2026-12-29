module

public import ProverAsm.Bus.X64.LayoutTables.Limb.S1
public import ProverAsm.Bus.X64.LayoutTables.Limb.Callee

/-!
# `limb`: `layout_limb` and the first `add`

`layout_limb(lane(e), lane(o), in_odd, Some(fill))` entered at the frame's base, its result a record at the frame's
128 of height `0` (`ll_step`), and, with a term, `add(Form::default(), term)` entered at the frame's 16, the sum a
record at the frame's 152 (`lt_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP hasWord live_pairwise)
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure6

set_option Elab.async false

@[expose] public section

/-- `layout_limb`'s result: the lanes `e` and `o` as input columns, `in_odd` their flag, `fill` the missing one. -/
abbrev limbRs (e o : Option Nat) (inOdd fill : Nat) : FormRs :=
  layoutLimbRs (e.map (keccakInRs + ·)) (o.map (keccakInRs + ·)) inOdd (some fill)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {cell val inOdd fill : Nat}
  {e o : Option Nat} {high : Bool} {m0 : MachineData} {cp : Caps}

/-- **`layout_limb`**, from a walk from `cT t` to its call: its result a record at the frame's 128. -/
theorem ll_call (hp : Placed code k) {Sl : Nat} (hll : LayoutLimbSpec rt Sl) (hSl : layoutLimbStack Sl + 640 ≤ S)
    (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp)
    (hS : 640 ≤ S) {t : Bool} {Sy : SState}
    (hw : run code jt cuts (cT t).i (cT t).S = some [⟨[], Sy, .call layoutLimbLabel 130⟩])
    (hregs : Sy.reg .rsp = some (.ptr 0 0) ∧ Sy.reg .rdi = some (.ptr 0 128) ∧ Sy.reg .rsi = some (.var 3) ∧
      Sy.reg .rdx = some (.bin .add .W64 (.lit 18) (.var 2)) ∧ Sy.reg .rcx = some (.var 8) ∧
      Sy.reg .r8 = some (.bin .add .W64 (.lit 18) (.var 9)) ∧ Sy.reg .r9 = some (.var 43) ∧
      hasWord (cT t) Sy ⟨0, 8, 8, .lit 1⟩ = true ∧ hasWord (cT t) Sy ⟨0, 16, 8, .var 44⟩ = true ∧
      untouched Sy 0 64 24 = true)
    (hok : callOk2 [] [] [] (cT t) (cL t) 21 Sy [(0, 0, 640)] [(0, 0, 0), (0, 128, 152)] [] = true)
    (hcv : ((cT t).dirty ++ [(0, 0, 640)] ++ [(0, 0, 0), (0, 128, 152)]).all
      (coveredP [] (exOf [] []) (cT t) (cL t) 21) = true)
    {fs : List (Nat × FormRs)} (hfs : ∀ q ∈ fs, q.1 = 64) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL k S σ0 m0 (cT t) (HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL fs) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtL k S σ0 m0 (cL t) (fun g d =>
      HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL (fs ++ [(128, limbRs e o inOdd fill)]) [128]) [] g d ∧ True)
        g' st') st := by
  have hC := ctx h hS
  have hgk := hA.p.2.1.1
  have hstd := stdK h hcp hC hA rfl hgk
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6, hw8, hw16, hun⟩ := hregs
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hrecs : ∀ q ∈ (rL fs).recs, q = (64, 24) := fun q hq => by
    have hr : (rL fs).recs = fs.map fun f => (f.1, 24) := by simp [GRecs.recs]
    rw [hr] at hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    rw [hfs x hx]
  have hunr : ((rL fs).recs.all fun q => untouched Sy 0 q.1 q.2) = true :=
    List.all_eq_true.mpr fun q hq => by rw [hrecs q hq]; exact hun
  have hF0 := Held.leaf hC hA hA.p hstd (blkIn21 (Nat.le_of_ble_eq_true rfl) rfl) hm (callOk2_within hok) rfl hunr
    fun q hq => by rw [hrecs q hq]; decide
  have hF := Held.setHz hF0 (hz := [128]) fun o' ho' => by
    simp only [List.mem_singleton] at ho'
    subst ho'
    exact .inr ⟨fun q hq => by rw [hfs q hq]; decide, fun q hq => by simp at hq⟩
  have hkm : KeptMine σ0 S m0 st1.data := keptMine_leaf hC hA rfl hm (callOk2_within hok) rfl
  have hrdi : reg st1.data .rdi = frB 640 m0 + BitVec.ofNat 64 128 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hr1]
    exact hstd.ptr 128
  have he : OptIs (reg st1.data .rsi) (reg st1.data .rdx) (e.map (keccakInRs + ·)) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi _ hr2, show reg st1.data .rdx = _ from hm.regs .rdx _ hr3]
    show OptIs (g 3) (BinOp.apply .add .W64 (BitVec.ofNat 64 18) (g 2)) _
    rw [show g 3 = reg m0 .rdx from hA.fixed.regs .rdx, show g 2 = reg m0 .rcx from hA.fixed.regs .rcx]
    exact optIs_add18 h.2.2.2.1 h.2.2.2.2.2.1
  have ho : OptIs (reg st1.data .rcx) (reg st1.data .r8) (o.map (keccakInRs + ·)) := by
    rw [show reg st1.data .rcx = _ from hm.regs .rcx _ hr4, show reg st1.data .r8 = _ from hm.regs .r8 _ hr5]
    show OptIs (g 8) (BinOp.apply .add .W64 (BitVec.ofNat 64 18) (g 9)) _
    rw [show g 8 = reg m0 .r8 from hA.fixed.regs .r8, show g 9 = reg m0 .r9 from hA.fixed.regs .r9]
    exact optIs_add18 h.2.2.2.2.1 h.2.2.2.2.2.2.1
  have hfl : fill < 2 ^ 64 := hcp.2.2.2.2.2.2.2.1.1
  have hil : inOdd < 2 ^ 64 := hcp.2.2.2.2.2.2.1.1
  have htag := Tables.usize_has hA hm hw8 hb0 (by decide)
  rw [show ((Sym.lit 1).eval (cT t |>.envAt k g st.data)).toNat = 1 from lit_toNat (by decide)] at htag
  have hfill := Tables.usize_has hA hm hw16 hb0 (by decide)
  rw [show ((Sym.var 44).eval ((cT t).envAt k g st.data)).toNat = fill by
    show (g 44).toNat = fill
    rw [hgk.2.2.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfl]] at hfill
  have hr9 : (reg st1.data .r9).toNat = inOdd := by
    rw [show reg st1.data .r9 = _ from hm.regs .r9 _ hr6]
    show (g 43).toNat = inOdd
    rw [hgk.2.2.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hil]
  refine Eventually.mono (held_callXD (l := layoutLimbLabel)
    (Pc := fun σ _ => LayoutLimbPre rt (layoutLimbStack Sl) σ (e.map (keccakInRs + ·)) (o.map (keccakInRs + ·))
      (some fill))
    (Qc := fun σ _ => LayoutLimbPost rt (layoutLimbStack Sl) σ (e.map (keccakInRs + ·)) (o.map (keccakInRs + ·))
      (some fill))
    (fun σ _ => hll _ σ _ _ _ le_rfl) hC (d := 0) (Sr := layoutLimbStack Sl) (by decide) (by omega) (B := cL t)
        (p := 21)
    (Nat.le_of_ble_eq_true rfl) rfl hA hstd hm hpc hF (rk := rL fs [128])
    (r' := rL (fs ++ [(128, limbRs e o inOdd fill)]) [128]) (padF := fun _ => []) (ws := [(128, 24)])
    (fun w hw => by rw [List.mem_singleton.mp hw]; decide) hok hcv hr0
    (fun q hq w hw => by rw [List.mem_singleton.mp hw, hrecs q hq]; decide)
    (fun q hq => by rw [hrecs q hq]; decide) (fun q _ => Nat.zero_le _) (fun _ q hq => by cases hq) (fun _ => rfl)
    (fun σ _ hrt _ _ _ hrsp1 hk0 hdf => layoutLimbPre_of h hC hSl hrt (by rw [hrsp1]; exact BitVec.add_zero _) hk0
      hkm hdf hrdi he ho htag hfill)
    (fun s hat => ⟨s, [], [], hat, .refl _, blkIn21 (Nat.le_of_ble_eq_true rfl) rfl, fun σ d2 hq => ?_⟩)
    (Q := fun g => GK m0 cp val inOdd fill g ∧ True) (fun _ => ⟨hgk.keep fun _ _ => rfl, trivial⟩)
    (X := fun _ => True) fun _ _ _ _ _ _ _ _ => trivial) fun _ h => h
  obtain ⟨⟨σ', n, hpost, hform, hNB, -, hno, hdf2, hhk⟩, hh0⟩ := hq
  rw [hr9, hrdi] at hform
  rw [hrdi] at hh0
  refine ⟨σ', formBlocks n, InRange (reg st1.data .rdi) 24, hpost.give _,
    fun a ha => .inl ⟨(128, 24), List.mem_singleton_self _, by rw [hrdi] at ha; exact ha⟩,
    fun a ha _ => hno a ⟨(reg st1.data .rdi, 24), List.mem_singleton_self _, ha⟩,
    ⟨[], formBlocks n, [], ⟨σ.live, .refl _, hNB.2.2⟩, .refl _, by rw [List.append_nil]⟩,
    fun b hb i hi => ((hNB.1 b hb).2.2 i hi).1.imp_right (Or.imp_right False.elim), hdf2, hhk, fun _ hat2 => ?_⟩
  obtain ⟨h1, h2⟩ := hat2.push (o := 128) (f := limbRs e o inOdd fill) (by rw [off]; exact hform)
    fun _ => by rw [off]; exact hh0
  exact ⟨_, h1, by rw [h2]; exact List.perm_append_comm⟩

/-- **`layout_limb`** from `cT t`. -/
theorem ll_step (hp : Placed code k) {Sl : Nat} (hll : LayoutLimbSpec rt Sl) (hSl : layoutLimbStack Sl + 640 ≤ S)
    (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp)
    (hS : 640 ≤ S) (t : Bool) {fs : List (Nat × FormRs)} (hfs : ∀ q ∈ fs, q.1 = 64) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtL k S σ0 m0 (cT t) (HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL fs) []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtL k S σ0 m0 (cL t) (fun g d =>
      HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL (fs ++ [(128, limbRs e o inOdd fill)]) [128]) [] g d ∧ True)
        g' st') st := by
  cases t
  · exact ll_call hp hll hSl h hcp hS wTf (t_regs false) (t_call false) (t_cov false) hfs hA
  · exact ll_call hp hll hSl h hcp hS wTt (t_regs true) (t_call true) (t_cov true) hfs hA

omit [Host] in
theorem getD12 {s0 : List (Option Node)} (hl : s0.length = 1) {t0 t1 : Option Node} :
    (s0 ++ [t0, t1]).getD 1 none = t0 ∧ (s0 ++ [t0, t1]).getD 2 none = t1 := by
  match s0, hl with
  | [_], _ => exact ⟨rfl, rfl⟩

/-- **`add(Form::default(), term)`**, from `cL true`: the term moved to the frame's 200, `Form::default()` at 176,
the sum a record at the frame's 152. -/
theorem lt_step (hp : Placed code k) {Sa : Nat} (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 624 ≤ S)
    (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp)
    (hS : 640 ≤ S) {F L : FormRs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL k S σ0 m0 (cL true) (fun g d =>
      HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL [(64, F), (128, L)] [128]) [] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtL k S σ0 m0 cA (fun g d =>
      HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL [(128, L), (152, ({} : FormRs).add F)] [128]) [] g d ∧ True)
        g' st') st := by
  have hC := ctx h hS
  have hgk := hA.p.1.2.1.1
  have hstd := stdK h hcp hC hA rfl hgk
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLt ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr0, hr1, hr2, hr3, hz176, hz192, hun128, hmv64⟩ := lt_regs
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hwi := callOk2_within lt_call
  have hF1 : HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL [(128, L), (64, F)] [128]) [] g st.data :=
    Held.swap2 (rk := rL [] [128]) (a := (64, F)) (b := (128, L)) hA.p.1
  have hF2 := Held.leafRe hC hA hF1 hstd (blkIn21 (Nat.le_of_ble_eq_true rfl) rfl) hm hwi rfl rfl
    (fun q hq => by simp [GRecs.recs] at hq)
    (fun o => if o = 64 then 200 else o)
    (List.all_eq_true.mpr fun o ho => by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · simp [movedRe, Tables.movedOk, hun128]
      · simp [movedRe, hmv64])
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> simp)
    (fun q hq h' => by simp only [List.mem_cons, List.not_mem_nil,
        or_false] at hq; rcases hq with rfl | rfl <;> simp_all)
  have h176 := Tables.usize_has hA hm hz176 hb0 (by decide)
  have h192 := Tables.usize_has hA hm hz192 hb0 (by decide)
  rw [lit_toNat (by decide)] at h176 h192
  have hF3 : HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL [(128, L), (200, F)] [128]) [] g st1.data := hF2
  have hF4 := Held.addForm hF3 (o := 176) (f := {}) (t := none) (pad' := []) (.refl _)
    ⟨h176, by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h192, rfl⟩ (fun h' => by simp at h')
  have hF5 : HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL [(128, L), (176, {}), (200, F)] [128]) [] g st1.data :=
    Held.swap2 (rk := rL [(128, L)] [128]) (a := (200, F)) (b := (176, {})) hF4
  have hkm : KeptMine σ0 S m0 st1.data := keptMine_leaf hC hA rfl hm hwi rfl
  have hreg : ∀ (r : Reg64) (o : Nat), wLt.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = frB 640 m0 + BitVec.ofNat 64 o := fun r o h' => (hm.regs r _ h').trans (hstd.ptr o)
  have hrdi1 := hreg .rdi 152 hr1
  have hrsi1 := hreg .rsi 176 hr2
  have hrdx1 := hreg .rdx 200 hr3
  refine Eventually.mono (held_callXD (l := formAddLabel)
    (Pc := fun σ s => FormAddPre rt (formAddStack Sa) σ {} F (s.forms.getD 1 none) (s.forms.getD 2 none))
    (Qc := fun σ s => FormAddPost rt (formAddStack Sa) σ {} F (s.forms.getD 1 none) (s.forms.getD 2 none))
    (fun σ s => hadd _ σ _ _ _ _ le_rfl) hC (d := 16) (Sr := formAddStack Sa) (by decide) (by omega) (B := cA) (p := 21)
    (Nat.le_of_ble_eq_true rfl) rfl hA hstd hm hpc hF5 (rk := rL [(128, L)] [128])
    (r' := rL [(128, L), (152, ({} : FormRs).add F)] [128]) (padF := fun _ => [])
    (ws := [(152, 24), (176, 24), (200, 24)]) (fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl <;> decide)
    lt_call lt_cov hr0
    (fun q hq w hw => by
      simp [GRecs.recs] at hq; subst hq
      simp at hw; rcases hw with rfl | rfl | rfl <;> decide)
    (fun q hq => by simp [GRecs.recs] at hq; subst hq; decide)
    (fun q hq => by simp [GRecs.recs] at hq; subst hq; decide) (fun _ q hq => by cases hq) (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp1 hk0 hdf => ?_) (fun s hat => ?_)
    (Q := fun g => GK m0 cp val inOdd fill g ∧ True) (fun _ => ⟨hgk.keep fun _ _ => rfl, trivial⟩)
    (X := fun _ => True) fun _ _ _ _ _ _ _ _ => trivial) fun _ h => h
  · obtain ⟨s0, t0, t1, -, hf0, hf1, hst, hl0, hbs, -, -⟩ := hat.pop2 (rk := rL [(128, L)] [128])
      (a := (176, {})) (b := (200, F))
    obtain ⟨e0, e1⟩ := getD12 (t0 := t0) (t1 := t1) hl0
    rw [hst, e0, e1]
    have hbs' : GShape.blocks (rL [(128, L), (176, {}), (200, F)] [128]) s =
        GShape.blocks (rL [(128, L)] [128]) s0 ++ (formBlocks t0 ++ formBlocks t1) := hbs
    have hsub : ∀ x ∈ formBlocks t0 ++ formBlocks t1, x ∈ [] ++ GShape.blocks
        (rL [(128, L), (176, {}), (200, F)] [128]) s :=
      fun x hx => by
        rw [List.nil_append, hbs']
        exact List.mem_append_right _ hx
    have hsl : (formBlocks t0 ++ formBlocks t1).Sublist
        ([] ++ GShape.blocks (rL [(128, L), (176, {}), (200, F)] [128]) s) := by
      rw [List.nil_append, hbs']
      exact List.sublist_append_right _ _
    exact formAddPre16 h hC hSa hrt hrsp1 hk0 hkm hdf (by decide) (by decide) hrdi1 hrsi1 hrdx1 hf0
      FormRs.empty_sorted hf1
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      ((live_pairwise hrt hperm).sublist hsl)
  · obtain ⟨s0, t0, t1, hat0, -, -, hst, hl0, hbs, -, -⟩ := hat.pop2 (rk := rL [(128, L)] [128])
      (a := (176, {})) (b := (200, F))
    obtain ⟨e0, e1⟩ := getD12 (t0 := t0) (t1 := t1) hl0
    have hbs' : GShape.blocks (rL [(128, L), (176, {}), (200, F)] [128]) s =
        GShape.blocks (rL [(128, L)] [128]) s0 ++ (formBlocks t0 ++ formBlocks t1) := hbs
    refine ⟨s0, formBlocks t0 ++ formBlocks t1, [], hat0, by rw [hbs']; exact List.perm_append_comm,
      blkIn21 (Nat.le_of_ble_eq_true rfl) rfl, fun σ d2 hq => ?_⟩
    beta_reduce at hq
    rw [hst, e0, e1] at hq
    obtain ⟨σ', n', hpost, hform, hswap, hhand, -, -, -, hno, hdf2, hhk⟩ := hq
    refine ⟨σ', formBlocks n', fun p => InRange (reg st1.data .rdi) 24 p ∨ InRange (reg st1.data .rsi) 24 p ∨
      InRange (reg st1.data .rdx) 24 p ∨ InRegions (formBlocks t0 ++ formBlocks t1) p, hpost, fun x h' => ?_,
      fun x h' hg => ?_,
      ⟨_, _, [], hswap, List.Perm.of_eq (List.append_nil _).symm, List.Perm.of_eq (List.append_nil _).symm⟩,
      fun b hb i hi => ((hhand b hb).2.2 i hi).1, hdf2, hhk, fun _ hat2 => ?_⟩
    · rcases h' with h' | h' | h' | h'
      · exact .inl ⟨(152, 24), List.mem_cons_self, by rw [hrdi1] at h'; exact h'⟩
      · exact .inl ⟨(176, 24), List.mem_cons_of_mem _ List.mem_cons_self, by rw [hrsi1] at h'; exact h'⟩
      · exact .inl ⟨(200, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          by rw [hrdx1] at h'; exact h'⟩
      · exact .inr h'
    · rcases h' with h' | h' | h' | h'
      · exact hno x ⟨(reg st1.data .rdi, 24), List.mem_cons_self, h'⟩
      · exact hno x ⟨(reg st1.data .rsi, 24), List.mem_cons_of_mem _ List.mem_cons_self, h'⟩
      · exact hno x ⟨(reg st1.data .rdx, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h'⟩
      · exact absurd h' hg
    · obtain ⟨h1, h2⟩ := hat2.push (o := 152) (f := ({} : FormRs).add F) (by rw [off, ← hrdi1]; exact hform)
        fun hd => by simp at hd
      exact ⟨_, h1, h2 ▸ List.perm_append_comm⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Limb
