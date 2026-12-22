module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Prod1
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W2

/-!
# `tables`' phase G: `prod(b, v_pc, 0) + prod(b, pc, 1)`

From `gP`, `<Form as Add>::add` takes the two `prod`s at the frame's 200 and 408 and writes their sum at the
frame's 24 (`gP_step`): `g_callG`, the two forms' blocks the ones it takes.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- G's records at `gA1`: JUMP's columns, its empty `Flushes`, `prod(b, v_pc, 0) + prod(b, pc, 1)` at the frame's
24. -/
abbrev rA1 : GRecs := { rJ with fs := [(24, (prod 13 6 0).add (prod 13 0 1))] }

section
variable [Host] {k : Nat} {rt : Runtime} {S Sa : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`prod(b, v_pc, 0) + prod(b, pc, 1)`**, from `gP` to `gA1`: the sum at the frame's 24. -/
theorem gP_step (hp : Placed code k) (hadd : FormAddSpec rt Sa) (hSr : formAddStack Sa + 2064 ≤ S)
    (hpre : TablesPre rt S σ0 m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 gP (GFacts rt σ0 m0 14 rP []) g st) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 gA1
      (GFacts rt σ0 m0 14 rA1 []) g' st') st := by
  have hS : 2064 ≤ S := by unfold formAddStack at hSr; omega
  refine At2.walk hp hA (cuts := cutsG) (jt := jt) wGP ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ := gP_regs
  have hA0 : Std0 gP = true := by decide
  have hw := callOk2_within gP_call
  have hrod := rod_leaf hpre hS hA hA0 (by decide) hm hw (by decide)
  have hun : (rP.recs.all fun q => untouched wGP.S0 0 q.1 q.2) = true := gP_writes
  have hF := GFacts.leaf hpre hS hA hA0 hm hw (fun h => .inl h) hun (by decide)
  have hb0 := frame_region (d := st.data) hA hA0
  have hreg : ∀ (r : Reg64) (o : Nat), wGP.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = fr0 m0 + BitVec.ofNat 64 o := fun r o h => by
    rw [show reg st1.data r = _ from hm.regs r _ h]
    show (gP.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int) = _
    rw [BitVec.ofInt_natCast, Env.base_eq hb0]
  have hrdi := hreg .rdi 24 hr2
  have hrsi := hreg .rsi 200 hr3
  have hrdx := hreg .rdx 408 hr4
  -- the records' two forms
  have hshape : ∀ s, GAt rP st1.data.dmem (fr0 m0) s → ∃ t0 t1, s.forms = [t0, t1] := fun s hat =>
    List.length_eq_two.mp hat.2.2.2.1
  have hget : ∀ {s : GShape} {t0 t1 : Option Node}, s.forms = [t0, t1] →
      s.forms.getD 0 none = t0 ∧ s.forms.getD 1 none = t1 := fun hst => by rw [hst]; exact ⟨rfl, rfl⟩
  refine Eventually.mono (g_callG (Sr := formAddStack Sa) (l := formAddLabel) (B := gA1) (σs := []) (res := [])
    (padF := fun _ => []) (r := rP) (rk := rJ) (r' := rA1) (ws := [(24, 24), (200, 24), (408, 24)])
    (Pc := fun σ s => FormAddPre rt (formAddStack Sa) σ (prod 13 6 0) (prod 13 0 1) (s.forms.getD 0 none)
      (s.forms.getD 1 none))
    (Qc := fun σ s => FormAddPost rt (formAddStack Sa) σ (prod 13 6 0) (prod 13 0 1) (s.forms.getD 0 none)
      (s.forms.getD 1 none))
    (fun σ s => hadd _ σ _ _ _ _ le_rfl) hSr hpre hA0 (by decide) rfl (by decide) rfl rfl rfl rfl (by decide) hA
    hm hpc hF (by decide) gP_call (by decide) hr1 (by decide) (by decide) (fun _ _ _ => rfl) (fun _ => rfl)
    (fun σ s hrt hperm hnb hat hrsp hk0 hdf => ?_) (fun s hat => ?_) (Q := fun _ => True) fun _ => trivial)
    fun _ h => h.imp_right fun ⟨g', h⟩ => ⟨g', h.reP h.p.1⟩
  · -- `add`'s precondition
    obtain ⟨t0, t1, hst⟩ := hshape s hat
    obtain ⟨e0, e1⟩ := hget hst
    obtain ⟨-, -, -, -, hfs⟩ := hat
    have hf0 : FormAt st1.data.dmem (off (fr0 m0) 200) (prod 13 6 0) t0 := by
      have h0 := hfs 0 (by decide) (by simp [hst])
      simp only [hst, List.getElem_cons_zero] at h0
      exact h0
    have hf1 : FormAt st1.data.dmem (off (fr0 m0) 408) (prod 13 0 1) t1 := by
      have h1 := hfs 1 (by decide) (by simp [hst])
      simp only [hst, List.getElem_cons_succ, List.getElem_cons_zero] at h1
      exact h1
    have hsub : ∀ x ∈ formBlocks t0 ++ formBlocks t1, x ∈ [] ++ (g 22, 624) :: s.blocks rP := fun x hx =>
      List.mem_cons_of_mem _ (List.mem_append_right _ (by simpa [hst] using hx))
    have hsl : (formBlocks t0 ++ formBlocks t1).Sublist ([] ++ (g 22, 624) :: s.blocks rP) := by
      simp only [GShape.blocks, hst, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
      exact (List.sublist_append_right _ _).cons _
    show FormAddPre rt (formAddStack Sa) σ (prod 13 6 0) (prod 13 0 1) (s.forms.getD 0 none)
      (s.forms.getD 1 none) st1.data
    rw [e0, e1]
    exact formAddPre_of hpre hSr hrt hrsp hk0 hdf hrod (by decide) (by decide) hrdi hrsi hrdx hf0 hf1
      (fun x hx => ⟨hperm.mem_iff.mpr (List.mem_append_left _ (hsub x hx)), hnb x (hsub x hx)⟩)
      ((live_pairwise hrt hperm).sublist hsl)
  · -- the call takes the two forms' blocks and leaves the other records
    obtain ⟨t0, t1, hst⟩ := hshape s hat
    obtain ⟨e0, e1⟩ := hget hst
    obtain ⟨ht, hcol, hfl, -, -⟩ := hat
    refine ⟨{ s with forms := [] }, formBlocks (s.forms.getD 0 none) ++ formBlocks (s.forms.getD 1 none),
      ⟨ht, hcol, hfl, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩, ?_, fun j hj b sz hb i hi => ?_,
      fun σ d2 hq => ?_⟩
    · rw [e0, e1]
      refine List.perm_iff_count.mpr fun a => ?_
      simp only [GShape.blocks, hst, List.flatMap_cons, List.flatMap_nil, List.count_append]
      omega
    · have hj6 : j = 6 := by simpa [gP, cutG] using hj
      subst hj6
      rw [show (gP.regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨_, List.mem_cons_self, inRange_add hi⟩
    · obtain ⟨σ', n, hpost, hform, hswap, hhand, -, -, hno, hdf2⟩ := hq
      refine ⟨σ', formBlocks n, _, hpost, fun a h => ?_, fun a h hg => ?_, hswap, hhand, hdf2, fun hat2 => ?_⟩
      · rcases h with h | h | h | h
        · exact .inl ⟨(24, 24), List.mem_cons_self, by rw [← hrdi]; exact h⟩
        · exact .inl ⟨(200, 24), List.mem_cons_of_mem _ List.mem_cons_self, by rw [← hrsi]; exact h⟩
        · exact .inl ⟨(408, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            by rw [← hrdx]; exact h⟩
        · exact .inr h
      · rcases h with h | h | h | h
        · exact hno a ⟨(reg st1.data .rdi, 24), List.mem_cons_self, h⟩
        · exact hno a ⟨(reg st1.data .rsi, 24), List.mem_cons_of_mem _ List.mem_cons_self, h⟩
        · exact hno a ⟨(reg st1.data .rdx, 24), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
        · exact absurd h hg
      · obtain ⟨h1, h2⟩ := hat2.push (o := 24) (by rw [off, ← hrdi]; exact hform)
        exact ⟨_, h1, h2 ▸ List.perm_append_comm⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
