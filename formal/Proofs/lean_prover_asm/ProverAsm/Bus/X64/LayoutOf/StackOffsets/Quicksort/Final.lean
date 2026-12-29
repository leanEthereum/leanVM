module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Pres16

/-!
# `quicksort`'s small sort: the final merge

When both halves are sorted in the scratch (its words `0` and `n / 2`), `bidirectional_merge` merges
them into `v`, which then holds `keySort sizes xs` (`final_merge`), and the function returns.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

variable {Stp : MachineState → Prop}

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {sizes xs : List Nat}
  {e c sp : BitVec 64} {m0 : MachineData} {k : Nat}

/-- **The final merge**: the two sorted halves from the scratch into `v`, then to the return. Where
the merge's writes (`v`) meet a born region of the cut, they are in the call's written ranges. -/
theorem final_merge (hS : 200 ≤ S) (hmg : MergeS Stp rt (S - 128))
    (hpre : QuicksortPre rt S σ L sizes xs e c sp m0) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    {Sy : SState} (hA : At2 k m0 128 (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st (rtRel σ.own))
    (hcA : FrameCut A) (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {i : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call mergeLabel i)) (hi : x.i = i)
    {σ' : List (Nat × Sym)} {clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ' [] [] A x 1 Sy (writable A) clim [] = true)
    (hcl : ∀ r b n, (A.regions g)[r]? = some (b, n) → r ∈ A.born → ∀ i < n,
      InRange (reg m0 .rdi) (8 * xs.length) (b + BitVec.ofNat 64 i) →
      InLim (A.envAt k g st.data) clim (b + BitVec.ofNat 64 i))
    (hclv : ∀ a, InLim (A.envAt k g st.data) clim a → VS m0 a)
    (hrdi : reg st1.data .rdi = reg m0 .rdx) (hrsi : reg st1.data .rsi = BitVec.ofNat 64 xs.length)
    (hrdx : reg st1.data .rdx = reg m0 .rdi) (hrcx : reg st1.data .rcx = c)
    (h2 : 2 ≤ xs.length) (hN : xs.length ≤ 32)
    (hl : Piece m0 st1.data 0 (keySort sizes (W xs 0 (xs.length / 2))))
    (hr : Piece m0 st1.data (xs.length / 2)
      (keySort sizes (W xs (xs.length / 2) (xs.length - xs.length / 2))))
    (hinv1 : rt.Inv σ st1.data.dmem) (hdf1 : st1.data.df = false)
    (hkeep1 : Keeps σ S m0 st1.data.dmem) (hk01 : KeptRel (rtRel σ.own) m0.dmem st1.data.dmem) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g', At2 k m0 128 (Out σ S m0) (Hv m0) x (Pq rt σ S m0 x (PX m0 sizes xs)) g' st2 (rtRel σ.own)) ∨
        Stp st2) st1 := by
  have hS128 : 128 ≤ S := by omega
  have hS' : S - 128 + 128 ≤ S := by omega
  obtain ⟨-, -, hn, hlt, hnd, -⟩ := pre_parts hpre
  obtain ⟨hall, hpw⟩ := rsAll_ok hpre
  have hroom := room hpre hN
  have hnws := (s_region hpre).1.1
  have hnwv := (v_region hpre).1.1
  unfold NoWrap at hnws hnwv
  rw [hn] at hnwv
  obtain ⟨-, hfx⟩ := ww_of_callOk2 hok
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [base_of (B := A) (j := 17) (n := 136) hcA.1, base17 hA]
    exact BitVec.add_zero _
  have e17 : gOf σ' (A.envAt k g st.data) 17 = rspOf m0 - BitVec.ofNat 64 128 := by
    rw [← base17 hA]
    show (sv σ' 17).eval _ = _
    rw [fixed_sv hfx (by decide)]
    rfl
  set l := keySort sizes (W xs 0 (xs.length / 2))
  set r := keySort sizes (W xs (xs.length / 2) (xs.length - xs.length / 2))
  have hll : l.length = xs.length / 2 := length_keySort_W _ _ (by omega)
  have hrl : r.length = xs.length - xs.length / 2 := length_keySort_W _ _ (by omega)
  have hlr : (l ++ r).length = xs.length := by simp [hll, hrl]; omega
  have hsrc : UsizesAt st1.data.dmem (reg st1.data .rdi) (l ++ r) := by
    rw [hrdi]
    refine UsizesAt.append (by have := hl; unfold Piece at this; simpa using this) ?_ ?_
    · rw [hll]; exact hr
    · unfold NoWrap; rw [hlr]; omega
  have hW : W xs 0 xs.length = xs := by simp [W]
  have hmerge : List.merge l r (keyLeB sizes) = keySort sizes xs := by
    have := merge_windows sizes xs 0 (xs.length / 2) (xs.length - xs.length / 2)
    rw [Nat.zero_add, show xs.length / 2 + (xs.length - xs.length / 2) = xs.length by omega,
      hW] at this
    exact this
  have hap : Apart (reg m0 .rdi) (8 * xs.length) (reg m0 .rdx) (8 * (reg m0 .rcx).toNat) :=
    List.rel_of_pairwise_cons hpw (a' := (reg m0 .rdx, _)) (by simp)
  obtain ⟨hreg', hba'⟩ := x_regsOk (σ := σ) (S := S) (m0 := m0) e17
  have hG : ∀ q, InRange (reg st1.data .rdx) (8 * (l ++ r).length) q → VS m0 q := fun q hq => by
    rw [hrdx, hlr] at hq; exact .inl (by rw [hn]; exact hq)
  refine call_at hpre hS128 hS' hA hcA frameCut_x (by decide) rfl hm hrsp1 hpc (hmg σ sizes l r sp)
    (merge_pre hpre hS' hrsp1 hk01 hinv1 hdf1 hkeep1 hsrc (by rw [hrsi, hlr]; simp; omega)
      (by rw [hll, hlr]) (by omega) (keySort_sorted _ _) (keySort_sorted _ _)
      (by have := nodup_windows (sizes := sizes) hnd 0 (xs.length / 2) (xs.length - xs.length / 2)
          rwa [Nat.zero_add] at this)
      (fun x hx => hlt x (by rcases List.mem_append.mp hx with h | h <;> exact mem_of_keySort_W h))
      hrcx (by rw [hrdi, hlr]; exact .inr ⟨le_rfl, by simp only; omega⟩)
      (by rw [hrdx, hlr]; exact .inl ⟨le_rfl, le_rfl⟩)
      (by rw [hrdx, hrdi, hlr]; unfold Apart at hap ⊢; omega))
    hi hok hG (fun r b n hr hb i hi h => hcl r b n hr hb i hi (by rwa [hrdx, hlr] at h)) hclv
    (fun d2 h => ⟨h.1, h.2.2⟩) hreg' hba' (fun _ _ q hq => by cases hq) fun d2 h _ _ => ?_
  show UsizesAt d2.dmem (reg m0 .rdi) (keySort sizes xs)
  rw [← hmerge, ← hrdx]
  exact h.2.1

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
