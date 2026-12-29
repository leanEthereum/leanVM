module

public import ProverAsm.Bus.X64.Sort.Qs.Leaf
public import ProverAsm.Bus.X64.Sort.Tail
public import ProverAsm.Bus.X64.Sort.Stop

/-!
# `quicksort<(usize, Placement)>`: its tail calls

The function ends in a tail call of `heapsort` (the limit spent) or of the small sort (fewer than `33` elements) on
the loop's `cur`, after the done prefix `pre`: the callee's `SortPost` of `cur` is the function's of the slice
(`tail_sort`, by `tail_post_sub` and the runtime now).
-/

namespace ProverAsm.Bus.X64.Sort.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

section
variable [Host] {Stp : MachineState → Prop} {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz F : Nat}
  {Le : α → α → Prop}
  {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List α} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A tail call of a sort on `cur`**, after the done prefix `pre`: the function's end. -/
theorem tail_sort (hloc : Local At sz) (hmap : ElemMapped At sz) (hsz0 : 0 < sz) {l : Label} {n0 n1 : Nat}
    (hspec : UnstableS Stp l rt S At sz n0 n1 Le)
    (hpre : Pre At sz Le rt S L σ xs m0) (hA : AtQ sz F k S σ xs m0 A P g st) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Kraken.label! l)
    {lim : List (Nat × Nat × Nat)} (hok : ProverAsm.Commit.X64.Finish.tailOk F A.toCut Sy lim = true)
    {σc : RtState} {pre cur : List α} (hrt : RtNow sz rt S σ xs m0 σc st'.data)
    (hv : ElemsAt At sz st'.data.dmem (reg m0 .rdi) (pre ++ cur)) (hperm : (pre ++ cur).Perm xs)
    (hdone : Model.Sort.Done Le pre cur) (hrdi : reg st'.data .rdi = off (reg m0 .rdi) (sz * pre.length))
    (hrsi : reg st'.data .rsi = BitVec.ofNat 64 cur.length) (hn0 : n0 ≤ cur.length) (hn1 : cur.length ≤ n1)
    (hdf : st'.data.df = false) :
    Eventually (step1 Host.exe) (DonePS Stp At sz Le rt S σ xs m0) st' := by
  obtain ⟨hrsp, hret, hsv, -⟩ := ProverAsm.Commit.X64.Finish.At2.tail_rt hA hm hok
  have hk : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := hsv.kept
  have hlen : (pre ++ cur).length = xs.length := hperm.length_eq
  have hlen' : pre.length + cur.length = xs.length := by simpa using hlen
  have hend := slice_end hpre.1.1
  have hsz := hpre.1.1.2.2.2.2.2.1
  have hrsp0 : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 0 := by rw [hrsp]; exact (BitVec.sub_zero _).symm
  have hcur := (ElemsAt.append.mp hv).2
  have hpl : sz * pre.length + sz * cur.length = sz * xs.length := by rw [← Nat.mul_add, hlen']
  have hP : SortPre rt S σc At sz n0 cur st'.data ∧ cur.length ≤ n1 := by
    refine ⟨⟨hrt.rtPre hpre hk hrsp0 (by omega), by rw [hrdi]; exact hcur, ?_, hn0, ?_, by omega,
      ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩, hdf, tail_align (pre_align hpre.1.1) hrsp⟩, hn1⟩
    · have := Nat.le_mul_of_pos_left cur.length hsz0
      rw [hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [hrdi, off, toNat_add_ofNat _ _ (by omega)]; omega
    · rw [List.mem_singleton] at hr
      subst hr
      rw [hrdi]
      exact hrt.region hpre hrsp0 (by omega) (by omega)
  have hcall := hspec σc cur st'.data hP
  obtain ⟨d1, pc⟩ := st'
  simp only at hpc
  subst hpc
  refine Eventually.mono hcall fun st2 h => ?_
  rcases h with ⟨h1, h2, h3⟩ | h
  · obtain ⟨σ', ys', hrt', hlive, hno, hv', hp, hs, hdf'⟩ := tail_post_sub (post := []) hloc
      hmap hpre.1.1 (by simpa using hlen) (hrt.post (rtPost_saved hsv fun _ h => h)) hrt.2.2.2.2.2.2.1 (by simpa using hv) hrsp hrdi h3
    refine .inl ⟨h1.trans hret, h2.trans (by rw [hrsp]), σ', pre ++ ys', hrt', hlive.trans hrt.2.2.2.2.2.1, hno,
      by simpa using hv', ?_, done_fin hdone hp hs, hdf'⟩
    exact ((List.Perm.refl pre).append hp).trans hperm
  · exact .inr h

end

end

end ProverAsm.Bus.X64.Sort.Qs
