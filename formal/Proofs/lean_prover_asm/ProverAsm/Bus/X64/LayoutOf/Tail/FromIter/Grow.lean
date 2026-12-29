module

public import ProverAsm.Bus.X64.LayoutOf.Tail.TableDrop.Rules
import ProverAsm.Heavy

/-!
# A call of `realloc`

`AtO.regrow`: a call of `realloc` on a block of the function. It fails and changes nothing, or the first bytes of the
block are in a new block.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Eff blks Same frame_split inRegions_append inRegions_one inRegions_nil Al8
  SpecTo Spec.to)
open ProverAsm.Bus.X64.LayoutOf.Fn

public section

variable [Host] {z : Pm} {k nb Sr j n n0 : Nat} {wr : List Nat} {A B : Cut2} {rest : List Blk}
  {G G' : (Nat → BitVec 64) → Prop} {Q : DataMem → Prop} {Qe : BitVec 64 → DataMem → Prop} {g : Nat → BitVec 64}
  {st st1 : MachineState} {Sy : SState} {σs : List (Nat × Sym)} {q : BitVec 64}

/-- **A call of `realloc`** on the block of `n0` bytes at `q`, for `n` bytes. The result is the ghost `j`. -/
theorem AtO.regrow (C : z.Ok) (hA : AtO z k nb wr A (fun _ ↦ (q, n0) :: rest) (fun g d ↦ G g ∧ (Qe q d ∧ Q d)) g st)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "realloc" B.i))
    (hre : ReallocSpec z.rt Sr) (hSr : Sr + z.F ≤ z.S)
    (hok : callOk2 σs [(.rax, j)] [] A B B.rs.length Sy [(0, 0, z.F)] [] [] = true)
    (hck : callCk z.F nb wr A B σs [(.rax, j)] [] Sy [(0, 0, z.F)] [] = true) (hop : blks nb A g = [])
    (hrdi : reg st1.data .rdi = q) (hrsi : (reg st1.data .rsi).toNat = n) (h8 : 8 ≤ n)
    (hG : ∀ d2, G' (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2)) (hQ : Loc rest [] Q)
    (hmv : ∀ d d' p, Qe q d → Same d d' q p (min n0 n) → Qe p d') :
    Eventually (step1 Host.exe) (fun st2 ↦
      (∃ g', AtO z k nb wr B (fun _ ↦ (q, n0) :: rest) (fun g _ ↦ g j = 0) g' st2) ∨
      ∃ p g', AtO z k nb wr B (fun _ ↦ (p, n) :: rest) (fun g d ↦ (G' g ∧ g j = p ∧ p ≠ 0 ∧ Al8 p) ∧ (Qe p d ∧ Q d)) g'
        st2) st1 := by
  refine (AtO.callT (Stp := fun _ ↦ False) (τ := Option (BitVec 64))
    (bl' := fun t _ ↦ match t with | none => (q, n0) :: rest | some p => (p, n) :: rest)
    (P' := fun t g d ↦ match t with
      | none => g j = 0
      | some p => (G' g ∧ g j = p ∧ p ≠ 0 ∧ Al8 p) ∧ (Qe p d ∧ Q d)) C hA hm hpc
    (fun σ ↦ Spec.to (hre σ n0)) hok hck hSr (rest := rest)
    (fun a h ↦ by rw [hop] at h; exact (inRegions_nil h).elim) (fun σ H hrt hsp ↦ ?_)
    fun σ d2 H hsp hq ↦ ?_).mono fun _ h ↦ ?_
  · have hl := H.block (b := (q, n0)) List.mem_cons_self
    obtain ⟨h1, h2, -⟩ := H.apart.2.2 _ hl
    rw [hrdi, hrsi]
    refine ⟨hrt, hl, h1, h2, fun i hi hs ↦ ?_, by omega, H.df⟩
    exact (C.stack_byte (C.callee_stack hsp hSr hs)).2.1
      (H.block_byte ⟨_, List.mem_cons_self, inRange_base hi⟩).2.2.2
  · obtain ⟨⟨σ2, hres, hhole⟩, hdf⟩ := hq
    rw [hrdi, hrsi] at hres
    have hgj : gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax := by
      unfold gC
      simp only [List.find?_cons_of_pos, beq_self_eq_true]
    have hl := H.block (b := (q, n0)) List.mem_cons_self
    obtain ⟨hmap, -⟩ := H.apart.2.2 _ hl
    rcases hres with ⟨h0, hpost, hlive⟩ | ⟨h0, hpost, hh, hal, hby, hlive⟩
    · refine ⟨none, σ2, [(q, n0)], [(q, n0)], ⟨?_, hpost.1.1, hdf, hhole, ⟨σ.live.erase (q, n0),
        List.perm_cons_erase hl, by rw [hlive]; exact List.perm_cons_erase hl⟩,
        fun b hb a ha ↦ .inr (.inr ⟨b, hb, ha⟩)⟩, .rfl, .rfl,
        fun _ _ _ ↦ hgj.trans h0⟩
      exact frame_split hpost (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) fun x h ↦ by
        obtain ⟨_, h, _⟩ := h
        cases h
    · refine ⟨some (reg d2 .rax), σ2, [(q, n0)], [(reg d2 .rax, n)], ⟨?_, hpost.1.1, hdf, hhole,
        ⟨σ.live.erase (q, n0), List.perm_cons_erase hl, by rw [hlive]; exact .rfl⟩, fun b hb a ha ↦ ?_⟩, .rfl, .rfl,
        fun hs d' hd' ↦ ⟨⟨hG d2, hgj, h0, hal 3 (by decide) h8⟩, ?_⟩⟩
      · refine frame_split hpost (fun _ h ↦ .inr (inRegions_one.mpr h)) (fun _ h ↦ inRegions_one.mpr h) fun x h ↦ ?_
        obtain ⟨_, h, _⟩ := h
        cases h
      · rw [List.mem_singleton] at hb
        subst hb
        obtain ⟨i, hi, rfl⟩ := range_offset ha
        exact (hh.2.2 i hi).1.imp_right (Or.imp_right inRegions_one.mpr)
      · have hd' : ∀ a, InRegions ((reg d2 .rax, n) :: rest) a → d'.get? a = d2.dmem.get? a := fun a ha ↦
          hd' a ha (by rw [hop]; exact inRegions_nil)
        have hs : ∀ a, InRegions rest a → d2.dmem.get? a = st1.data.dmem.get? a := fun a ha ↦
          hs a ha fun ⟨_, h, _⟩ ↦ nomatch h
        have hold := (H.box st1.data.dmem fun _ _ _ ↦ rfl).2
        refine ⟨hmv st1.data.dmem d' _ hold.1 fun i hi ↦ ?_, hQ _ _ (fun a ha _ ↦
          (hd' a (inRegions_append (l := [_]).mpr (.inr ha))).trans (hs a ha)) hold.2⟩
        rw [hd' _ ⟨_, List.mem_cons_self, inRange_base (by omega)⟩]
        have := hby i (by simpa only [NativeRustcX64.bytesOf, List.length_map, List.length_range] using hi)
        rw [this]
        simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
        have hsm := hmap i (by omega)
        cases h : st1.data.dmem.get? (q + BitVec.ofNat 64 i) with
        | none => rw [h] at hsm; cases hsm
        | some b => rfl
  · rcases h with ⟨t, g', h⟩ | h
    · cases t with
      | none => exact .inl ⟨g', h⟩
      | some p => exact .inr ⟨p, g', h⟩
    · exact h.elim

end

#guard_axioms AtO.regrow

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
