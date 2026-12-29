module

public import ProverAsm.Bus.X64.LayoutTables.Limb.Fin
public import ProverAsm.Heavy

/-!
# `limb`: from `value_column`'s return to the return

The sum moved to the frame's 176 then the last `add` (`a_step`), `Form::default()` there then the last `add`
(`lf_step`), the return (`x_step`), the paths after `layout_limb`'s cut (`tailF`, `tailT`) and after
`value_column` (`fromV`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape coveredP hasWord live_pairwise)
open ProverAsm.Statement.TranscriptTier (NotOwned)
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure6

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {cell val inOdd fill : Nat}
  {e o : Option Nat} {high : Bool} {m0 : MachineData} {cp : Caps}

/-- Where a run of `limb` ends: the return with `KeccakLimbPost`, or a stop entry. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (cell val inOdd fill : Nat) (e o : Option Nat) (high : Bool)
    (m0 : MachineData) (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    KeccakLimbPost rt S σ0 cell val inOdd fill e o high m0 st.data) ∨ AtStop st

/-- **The return**: `KeccakLimbPost`, the result holding `f`. -/
theorem x_step (hp : Placed code k) (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hS : 640 ≤ S)
    {f : FormRs} (hf : f = keccakLimbRs cell inOdd val fill e o high) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S σ0 m0 cX (PX rt σ0 m0 f) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 cell val inOdd fill e o high m0) st := by
  have hC := ctx h hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wX ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (.inl ?_), trivial⟩
  obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc x_exit
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := hm.sameOutside_within hA.wf (exitOk_within x_exit)
  have heq : ∀ x, st'.data.dmem.get? x = st.data.dmem.get? x := fun x => hs x fun ⟨_, hq, _⟩ => nomatch hq
  obtain ⟨σ, n, hrt, hlv, hnb, hpw, hform, hh, hno, hdf⟩ := hA.p
  have hsame : ∀ (a : BitVec 64) (l : Nat), Same st.data.dmem st'.data.dmem a a l := fun a l i _ => heq _
  have hag : ∀ L, Agree st.data.dmem st'.data.dmem L := fun L p _ => heq p
  have hrt' : RtOk rt σ0 m0 σ st'.data :=
    Tables.RtOk.write hrt hs hk (holeKept_of_match hm hA.wf rfl) fun a ⟨_, hq, _⟩ => nomatch hq
  have hnb' : ∀ x ∈ formBlocks n, NewBlk σ0 m0 σ st'.data x.1 x.2 := fun x hx => (hnb x hx).kept hk
  have hlo : (frB 640 m0).toNat = (rspOf m0).toNat - 640 := rsp_sub (by have := hC.hS; omega)
  refine ⟨e1, e2, σ, n, ⟨rtPost_saved e3 fun _ h => h, hrt'.1.1, hrt'.1.2.1, e4.mono fun a h' => ?_,
      fun a ha => ?_, hrt'.1.2.2, hrt'.threads⟩,
    hf ▸ hform.move (hsame _ 24) (hag _), ⟨fun x hx => handed_of hC (hnb' x hx) (Kept.refl _), hpw, hlv⟩,
    Tables.HeightsAt.move_one hh (hsame _ 24), hno, (df_leaf hm).trans hdf, hrt'.hole⟩
  · rcases h' with ⟨q, hq, b, sz, hb, h1, h2⟩ | h' | h' | h'
    · -- the frame below the return address
      have hd : cX.dirty ++ [] = [(0, 0, 640)] := rfl
      rw [hd, List.mem_singleton] at hq
      subst hq
      have hb' : (cX.regions g)[0]? = some (b, sz) := hb
      rw [show (cX.regions g)[0]? = some (g 17, 648) from rfl, base17 hA] at hb'
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      simp only at h1 h2
      refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      rw [hlo] at h1 h2
      have := hC.hS
      omega
    · exact h'.elim .inl fun h' => .inr (.inr (.inr h'))
    · rcases h' with h' | h' | ⟨q, hq, hin⟩
      · exact .inl h'
      · rcases out_scratch hC (Or.inr (Or.inl h') : Out 640 [] σ0 S m0 a) with h' | h' | h'
        · exact .inl h'
        · exact .inr (.inl h')
        · exact absurd h' not_inRegions_nil
      · rw [List.mem_singleton] at hq
        subst hq
        exact .inr (.inr (.inl hin))
    · exact .inr (.inr (.inr h'))
  · rcases hrt'.2 a ha with h' | h'
    · exact .inl h'
    · exact .inr (.inl h')

/-- **The sum moved to the frame's 176, then the last `add`.** -/
theorem a_step (hp : Placed code k) {Sa : Nat} (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 624 ≤ S)
    (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp)
    (hS : 640 ≤ S) {L F : FormRs} (hLs : L.Sorted) (hlen : (L.add F).terms.length ≤ 11) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtL k S σ0 m0 cA (fun g d =>
      HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL [(128, L), (152, F)] [128]) [] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', AtR k S σ0 m0 cX (PX rt σ0 m0 (L.add F)) g' st') ∨ AtStop st')
      st := by
  have hC := ctx h hS
  have hgk := hA.p.1.2.1.1
  have hstd := stdK h hcp hC hA rfl hgk
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wA ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr0, hr1, hr2, hr3, hun128, hmv152⟩ := a_regs
  have hwi := callOk2_within a_call
  have hF := Held.leafRe hC hA hA.p.1 hstd (blkIn21 (Nat.le_of_ble_eq_true rfl) rfl) hm hwi rfl rfl
    (fun q hq => by simp [GRecs.recs] at hq) (fun o => if o = 152 then 176 else o)
    (List.all_eq_true.mpr fun o ho => by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · simp [movedRe, Tables.movedOk, hun128]
      · simp [movedRe, hmv152])
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> simp)
    (fun q hq h' => by simp only [List.mem_cons, List.not_mem_nil,
        or_false] at hq; rcases hq with rfl | rfl <;> simp_all)
  have hF' : HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL [(128, L), (176, F)] [128]) [] g st1.data := hF
  exact Eventually.mono (fin_add h hcp hS hadd hSa rfl (Nat.le_of_ble_eq_true rfl) rfl rfl hA hgk hm hpc hLs hlen hF'
    hr0 hr1 hr2 hr3 rfl a_call a_cov) fun st2 h' => h'.imp_left fun h' => ⟨_, h'⟩

/-- **`Form::default()` at the frame's 176, then the last `add`.** -/
theorem lf_step (hp : Placed code k) {Sa : Nat} (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 624 ≤ S)
    (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp)
    (hS : 640 ≤ S) {L : FormRs} (hLs : L.Sorted) (hlen : (L.add {}).terms.length ≤ 11) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtL k S σ0 m0 (cL false) (fun g d =>
      HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL [(128, L)] [128]) [] g d ∧ True) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', AtR k S σ0 m0 cX (PX rt σ0 m0 (L.add {})) g' st') ∨ AtStop st')
      st := by
  have hC := ctx h hS
  have hgk := hA.p.1.2.1.1
  have hstd := stdK h hcp hC hA rfl hgk
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLf ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr0, hr1, hr2, hr3, hz176, hz192, hun128⟩ := lf_regs
  have hwi := callOk2_within lf_call
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hF := Held.leaf hC hA hA.p.1 hstd (blkIn21 (Nat.le_of_ble_eq_true rfl) rfl) hm hwi rfl
    (by simp [GRecs.recs, hun128]) (fun q hq => by simp [GRecs.recs] at hq; subst hq; decide)
  have h176 := Tables.usize_has hA hm hz176 hb0 (by decide)
  have h192 := Tables.usize_has hA hm hz192 hb0 (by decide)
  rw [lit_toNat (by decide)] at h176 h192
  have hF2 := Held.addForm hF (o := 176) (f := {}) (t := none) (pad' := []) (.refl _)
    ⟨h176, by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h192, rfl⟩ (fun h' => by simp at h')
  exact Eventually.mono (fin_add h hcp hS hadd hSa rfl (Nat.le_of_ble_eq_true rfl) rfl rfl hA hgk hm hpc hLs hlen hF2
    hr0 hr1 hr2 hr3 rfl lf_call lf_cov) fun st2 h' => h'.imp_left fun h' => ⟨_, h'⟩

/-- **After `layout_limb`'s cut, no term.** -/
theorem tailF (hp : Placed code k) {Sl Sa : Nat} (hll : LayoutLimbSpec rt Sl) (hSl : layoutLimbStack Sl + 640 ≤ S)
    (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 624 ≤ S)
    (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp)
    (hS : 640 ≤ S) (hT : keccakLimbTermsRs cell high = none) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL k S σ0 m0 (cT false) (HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL []) []) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 cell val inOdd fill e o high m0) st := by
  refine Eventually.bind (ll_step hp hll hSl h hcp hS false (fs := []) (fun q hq => nomatch hq) hA) fun st1 hx => ?_
  rcases hx with hx | ⟨g1, hA1⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (lf_step hp hadd hSa h hcp hS (layoutLimbRs_sorted _ _ _ _)
    (fin_len e o inOdd fill (by decide)) hA1) fun st2 hx => ?_
  rcases hx with ⟨g2, hA2⟩ | hx
  · exact x_step hp h hS (by unfold keccakLimbRs; rw [hT]; rfl) hA2
  · exact .done _ (.inr hx)

/-- **After `layout_limb`'s cut, the term `prod(val, column, 0)`.** -/
theorem tailT (hp : Placed code k) {Sl Sa : Nat} (hll : LayoutLimbSpec rt Sl) (hSl : layoutLimbStack Sl + 640 ≤ S)
    (hadd : FormAddSpec rt Sa) (hSa : formAddStack Sa + 624 ≤ S)
    (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp)
    (hS : 640 ≤ S) {col : Nat} (hT : keccakLimbTermsRs cell high = some col) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtL k S σ0 m0 (cT true) (HQ rt σ0 m0 cp val inOdd fill (fun _ => True) (rL [(64, prod val col 0)]) []) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 cell val inOdd fill e o high m0) st := by
  refine Eventually.bind (ll_step hp hll hSl h hcp hS true (fs := [(64, prod val col 0)])
    (fun q hq => by rw [List.mem_singleton.mp hq]) hA) fun st1 hx => ?_
  rcases hx with hx | ⟨g1, hA1⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (lt_step hp hadd hSa h hcp hS hA1) fun st2 hx => ?_
  rcases hx with hx | ⟨g2, hA2⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (a_step hp hadd hSa h hcp hS (layoutLimbRs_sorted _ _ _ _)
    (fin_len e o inOdd fill ((Tables.FormRs.add_length_le {} (prod val col 0)).trans
        (Nat.le_refl 1))) hA2) fun st3 hx => ?_
  rcases hx with ⟨g3, hA3⟩ | hx
  · exact x_step hp h hS (by unfold keccakLimbRs; rw [hT]; rfl) hA3
  · exact .done _ (.inr hx)

/-- **After `value_column`.** -/
theorem fromV (hp : Placed code k) {Sm Sl Sa : Nat} (hmal : MallocSpec rt Sm) (hSm : Sm + 624 ≤ S)
    (hll : LayoutLimbSpec rt Sl) (hSl : layoutLimbStack Sl + 640 ≤ S) (hadd : FormAddSpec rt Sa)
    (hSa : formAddStack Sa + 624 ≤ S)
    (h : KeccakLimbPre rt S σ0 cell val inOdd fill e o high m0) (hcp : CapsOk S σ0 cell val inOdd fill high m0 cp)
    (hS : 640 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL k S σ0 m0 cV (HQ rt σ0 m0 cp val inOdd fill (fun g => OptIs (g 46) (g 47) (keccakLimbTermsRs cell high))
      (rL []) []) g st) :
    Eventually (step1 Host.exe) (Done rt S σ0 cell val inOdd fill e o high m0) st := by
  refine Eventually.bind (v_step hp hmal hSm h hcp hS hA) fun st1 hx => ?_
  rcases hx with ⟨hT, g1, hA1⟩ | ⟨col, hT, hcol, g1, hA1⟩
  · exact tailF hp hll hSl hadd hSa h hcp hS hT hA1
  refine Eventually.bind (m1_step hp h hcp hS hA1) fun st2 hx => ?_
  rcases hx with hx | ⟨g2, hA2⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n1_step hp hmal hSm h hcp hS hcol hA2) fun st3 hx => ?_
  obtain ⟨g3, hA3⟩ := hx
  refine Eventually.bind (m2_step hp h hcp hS hA3) fun st4 hx => ?_
  rcases hx with hx | ⟨g4, hA4⟩
  · exact .done _ (.inr hx)
  refine Eventually.bind (n2_step hp h hcp hS hcol hA4) fun st5 hx => ?_
  obtain ⟨g5, hA5⟩ := hx
  exact tailT hp hll hSl hadd hSa h hcp hS hT hA5

end

end

end ProverAsm.Bus.X64.LayoutTables.Limb
