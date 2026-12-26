module

public import ProverAsm.Bus.X64.Sort.QsK.Edges
public import ProverAsm.Bus.X64.Sort.QsK.Shapes
public import ProverAsm.Bus.X64.Sort.Qs.Call
public import ProverAsm.Bus.X64.Sort.Move

/-!
# The 16-byte quicksorts: the facts their cuts carry

The shared facts (`Qs.Base`) at `PairAt`, `16` bytes, a shape's frame `s.F` and the order `Le`; and the shape's own:
the copy's alignment (`bd0_ok`), the entry's cut (`entry_at`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Commit.X64 (wfro_of)

set_option Elab.async false

@[expose] public section

/-- An element: two `usize`s. -/
abbrev T := Nat × Nat

/-- The precondition. -/
abbrev Pre [Kraken.Labels] (Le : T → T → Prop) (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List T)
    (m0 : MachineData) : Prop :=
  Qs.Pre PairAt 16 Le rt S L σ xs m0

/-- A cut of the function of shape `s`. -/
abbrev AtK [Host] (s : Shape) (k S : Nat) (σ : RtState) (xs : List T) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Qs.AtQ 16 s.F k S σ xs m0 c P g st

/-! ## The frame -/

/-- A shape's frame: `F` bytes, RSP at the entry 8 past a multiple of 16, so the copy at `copyO` is 16-aligned. -/
structure FrameOk (s : Shape) : Prop where
  copy : s.copyO + 16 ≤ s.F
  align : (s.F - s.copyO) % 16 = 8
  big : 64 ≤ s.F
  /-- A callee entered at the frame's base is entered aligned as the function was. -/
  f16 : s.F % 16 = 0

theorem frameOk_uu : FrameOk uu := ⟨by decide, by decide, by decide, by decide⟩
theorem frameOk_rng : FrameOk rng := ⟨by decide, by decide, by decide, by decide⟩

/-- The copy's slot is 16-aligned (`bd0`). -/
theorem bd0_ok [Kraken.Labels] {s : Shape} {env : Env} {b : BitVec 64} (hb : env.regions[0]? = some (b, s.F + 8))
    (hal : (b.toNat + s.copyO) % 16 = 0) (hnw : b.toNat + (s.F + 8) ≤ 2 ^ 64) (hc : s.copyO + 16 ≤ s.F) :
    ∀ q ∈ bd0 s, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [bd0, List.mem_singleton] at hq
  subst hq
  show (BinOp.apply .and .W64 ((Sym.ptr 0 s.copyO).eval env) (BitVec.ofNat 64 15)).toNat < 1
  rw [show (Sym.ptr 0 s.copyO).eval env = b + BitVec.ofNat 64 s.copyO from eval_ptr hb s.copyO]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {Le : T → T → Prop} {xs : List T} {m0 : MachineData}
  {k : Nat} {s : Shape}

/-- The entry's ghosts. -/
abbrev g0 (s : Shape) (m0 : MachineData) : Nat → BitVec 64 := entryG m0 s.F []

/-- The stack's bounds. -/
theorem stack_facts (hpre : Pre Le rt S L σ xs m0) : S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  stack_bounds hpre.1.1

/-- **At the entry**: the frame its one region, apart from the outer memory. -/
theorem entry_at (hs : FrameOk s) (hpre : Pre Le rt S L σ xs m0) (hS : s.F ≤ S) :
    AtK s k S σ xs m0 (entry s) (fun _ d => d.df = false) (g0 s m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hal := pre_align hpre.1.1
  have hF := rsp_sub (x := rspOf m0) (n := s.F) (by omega)
  have h17 : g0 s m0 17 = rspOf m0 - BitVec.ofNat 64 s.F := by
    rw [g0, entryG_low (by decide)]; rfl
  have hrs : ((Cut2.entry s.F [] [] [] 0 [] (bd0 s)).envAt k (entryG m0 s.F []) m0).regions =
      [(rspOf m0 - BitVec.ofNat 64 s.F, s.F + 8)] := by
    show [(g0 s m0 17, s.F + 8)] = _
    rw [h17]
  have hfr : ∀ i < s.F + 8, (rspOf m0 - BitVec.ofNat 64 s.F + BitVec.ofNat 64 i).toNat =
      (rspOf m0).toNat - s.F + i :=
    fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hF]
  refine At2.toRel <| At2.entry2b (wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_) (fun w hw => by cases hw)
    (fun r b n hr i hi hout => ?_)
    (bd0_ok (by rw [hrs]; rfl) (by rw [hF]; have := hs.align; omega) (by rw [hF]; omega) hs.copy)
    hpre.1.1.2.2.2.2.2.2.2.1
  · rw [hrs, List.mem_singleton] at hx
    subst hx
    unfold NoWrap; rw [hF]; omega
  · rw [hrs, List.mem_singleton] at hx
    subst hx
    intro i hi
    have := hpre.1.1.1.1.2.2 (S - s.F + i) (by omega)
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - s.F + i) =
        rspOf m0 - BitVec.ofNat 64 s.F + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0, hfr i hi]
      omega
    rwa [he] at this
  · rw [hrs]; exact List.pairwise_singleton _ _
  · have hr' : ((Cut2.entry s.F [] [] [] 0 [] (bd0 s)).envAt k (entryG m0 s.F []) m0).regions[r]? =
        some (b, n) := hr
    rw [hrs] at hr'
    match r, hr' with
    | 0, hr' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      have ha := hfr i hi
      rcases hout with h | h | h
      · refine hpre.1.1.1.2.2.2.1 _ ?_ h
        unfold scratchRet
        rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha]
        omega
      · rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha] at h
        omega
      · obtain ⟨hnw, hap⟩ := (slice_facts hpre.1.1).1
        unfold NoWrap at hnw
        unfold Apart at hap
        rw [rsp_sub hS0] at hap
        rw [inRange_iff (by omega), ha] at h
        omega

end

end

end ProverAsm.Bus.X64.Sort.QsK
