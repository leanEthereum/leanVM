module

public import ProverAsm.Layout.TableFill.Head
public import ProverAsm.Layout.TableFill.Drain
public import ProverAsm.Layout.TableFill.End
public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# `Table::fill`'s dispatch from the kit's

`headMem_of`: at a cut with the head's regions after `__tls_get_addr`'s return (`AfterTls`), memory is `HeadMem`.
`At2.toBack`: from a cut whose first region is the frame to the dispatch's end (`cBack`).
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.DispKit
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Commit.X64 (InRange.exists inRange_add inRange_sub not_inRange_of_apart')

@[expose] public section

section
variable [Host] {k : Nat} {O : Offs} {c : Call} (he : Entry c) (hS : O.fsz ≤ c.S)
include he hS

/-- **Memory at the head** after `__tls_get_addr`'s return, at a cut with the head's regions and aliases whose dirty
ranges are the frame's and `filled`'s. -/
theorem headMem_of {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) A P g st) (hsh : HeadShape O A)
    {Sr res : Nat} {g' : Nat → BitVec 64} (hT : AfterTls c Sr res g' st.data) :
    ∃ σc, HeadMem c σc st.data.dmem := by
  obtain ⟨d1, σ', hmem, hpost, hlive, -, -⟩ := hT
  have h0 := he.rtPre.1.1
  have hfb := fb_toNat he hS (O := O)
  have hstk : ∀ {q : BitVec 64} {b : BitVec 64} {n : Nat}, InRange b n q →
      (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat ≤ b.toNat → b.toNat + n ≤ (rspOf c.m0).toNat →
      scratch c.m0 c.S q := fun h h1 h2 ↦ by
    unfold scratch
    exact inRange_sub h h1 (by rw [rsp_sub h0]; rw [rsp_sub h0] at h1; omega)
  refine ⟨σ', hA.kept, fun p hs hf ho hm ↦ hA.frame p ?_,
    ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, hlive, fun p hp ↦ ?_⟩
  · rintro (h | h | h | h)
    · obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
      rcases hsh.dirty q hq with rfl | rfl
      · obtain ⟨f1, f2⟩ := frame_of_inLim hA.fixed (by rw [hsh.rs]; rfl)
          ⟨_, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
        refine hs (hstk (b := fb O c) (n := O.fsz) ?_ (by rw [rsp_sub h0, hfb]; omega) (by omega))
        have hnw := frame_nw he hS (O := O)
        unfold NoWrap at hnw
        exact (inRange_iff (by omega)).mpr ⟨f1, f2⟩
      · have hb10 : (A.envAt k g st.data).base 10 = b := Env.base_eq hb
        rw [base10 hA hsh.rs hsh.al] at hb10
        subst hb10
        have hnw := (he.reg (r := (off c.ctx 96, 8)) (by simp [Call.ws]) (Nat.succ_pos _)).1.1
        exact hf ((inRange_iff hnw).mpr ⟨by simpa using h1, by simpa using h2⟩)
    · exact h
    · rcases h with h | h
      · exact ho h
      · exact hs (hstk h (le_refl _) (by rw [rsp_sub h0]; omega))
    · simp only [Unm, Option.isNone_iff_eq_none] at h
      rw [h] at hm
      cases hm
  · rcases hpost.2.2.2.2.1 p hp with h | h | h
    · exact .inl h
    · exact .inr (isNone_of_kept hmem.2.1 h)
    · exact h.elim

end

section
variable [Host] {k : Nat} {m0 : MachineData} {O : Offs} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **To the dispatch's end** (`cBack`), from a cut `A` whose first region is the frame and whose words hold the saved
registers' and the return address: the run keeps data memory mapped and changes only `R`, none of the saved words'
bytes; RSP `8` into the frame; every byte the run may change, and `A`'s dirty ranges, in the heap part. -/
theorem At2.toBack (hA : At2 k m0 O.fsz Out H A P g st) {X : List (Nat × Nat)}
    (hrs : A.rs = (17, O.fsz + 8) :: X) (hborn : 0 ∉ A.born) (hws : ∀ w ∈ savedWords O, w ∈ A.words) {i : Nat}
    (hpc : st'.pc = Host.addrOf (k + i)) (hrsp : rspOf st'.data = g 17 + 8#64)
    (hkept : Kept st.data.dmem st'.data.dmem) {R : BitVec 64 → Prop}
    (hso : SameOutside st.data.dmem st'.data.dmem R)
    (hkw : ∀ w ∈ savedWords O, ∀ j < w.n, ¬ R (g 17 + BitVec.ofNat 64 (w.off + j)))
    (hP : P' g st'.data) : At2 k m0 O.fsz Out (fun _ _ => True) (cBack O i) P' g st' := by
  have hR : ∀ r x, ((cBack O i).regions g)[r]? = some x → (A.regions g)[r]? = some x ∧ r < 1 := by
    intro r x h
    rw [Cut.regions_get] at h ⊢
    rcases r with _ | r
    · rw [hrs]
      exact ⟨h, Nat.one_pos⟩
    · simp [cBack] at h
  have hb0 : ∀ d, ((cBack O i).envAt k g d).base 0 = g 17 := fun d ↦ Env.base_eq (b := g 17) (n := O.fsz + 8) rfl
  have hbA : (A.envAt k g st.data).base 0 = g 17 :=
    Env.base_eq (b := g 17) (n := O.fsz + 8) (by
      change (A.regions g)[0]? = _
      rw [Cut.regions_get, hrs]; rfl)
  refine ⟨hpc, hA.fixed, ⟨fun r b n h => hA.wf.noWrap r b n (hR r _ h).1,
    fun r b n h j hj => hkept _ (hA.wf.mapped r b n (hR r _ h).1 j hj),
    fun r r' b b' n n' _ hne h h' => by
      have := (hR r _ h).2; have := (hR r' _ h').2; omega⟩,
    Cut2.match_of (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
      (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp),
    hA.kept.trans hkept, (hA.frame.trans hso).mono fun a h => ?_,
    fun r b n h hb => hA.outer r b n (hR r _ h).1 fun h' => by
      obtain rfl : r = 0 := by have := (hR r _ h).2; omega
      exact hborn h',
    fun r hr => (by cases hr), hP⟩
  · simp only [cBack, List.mem_singleton] at hp
    subst hp
    show rspOf st'.data = _
    rw [hrsp]
    rfl
  · change w ∈ savedWords O at hw
    have h := hA.m.known w (hws w hw) j hj
    change st.data.dmem.get? _ = _ at h
    change st'.data.dmem.get? (((cBack O i).envAt k g st'.data).base w.r + _) = _
    have hr0 : w.r = 0 := by
      simp only [savedWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hv : ∃ j, w.v = .var j := by
      simp only [savedWords, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨v, hv⟩ := hv
    rw [hr0, hb0, hso _ (hkw w hw j hj), ← hbA, ← hr0, h, hv]
    rfl
  · exact .inr (.inl trivial)

end

end

end ProverAsm.Layout.TableFill
