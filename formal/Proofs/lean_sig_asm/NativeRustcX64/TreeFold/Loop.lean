module

public import NativeRustcX64.TreeFold.Fin
public import NativeRustcX64.TreeFold.Iter1

/-!
# `tree_fold`'s loop (x86-64)

`iter_spec`: one level, from the loop head with `Inv m0 z z cur` to the next loop head or the
epilogue with `Inv m0 (z + 1) (z + 1) (stepOf ... cur)`. `loop_spec`: the whole loop.
-/

namespace NativeRustcX64.TreeFold

open NativeRustc NativeRustcX64.Sym NativeRustcX64.Hasher NativeRustcX64.KeccakF
  NativeRustcX64.Sphincs.TreeFold

public section

variable [Host] {k : Nat}

/-- **One level of the loop.** -/
theorem iter_spec (hp : Placed code k) (hc : Callees) {m0 m : MachineData} (hpre : TreeFoldPre m0)
    {z : Nat} {cur : List UInt8} (hz : z < nOf m0) (hinv : Inv m0 z z cur m) :
    Eventually (step1 Host.exe)
      (fun st => ((z + 1 < nOf m0 ∧ st.pc = Host.addrOf (k + label_1Offset)) ∨
        (z + 1 = nOf m0 ∧ st.pc = Host.addrOf (k + b7Offset))) ∧
        Inv m0 (z + 1) (z + 1) (stepOf (seedOf m0) (keyOf m0) (pathOf m0) z cur) st.data)
      ⟨m, Host.addrOf (k + b1Offset)⟩ := by
  obtain ⟨-, hmemset, hupdate, hfinal, -, -⟩ := hc
  refine Eventually.bind (b1_spec hp hmemset hpre hz hinv) fun st ⟨hpc, hi1, ha1, hc1, hh1⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (u2_spec hp hupdate hpre (a := []) ⟨hi1, ha1, hc1, hh1⟩) fun st ⟨hpc, hm2⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (u3_spec hp hupdate hpre hm2) fun st ⟨hpc, hm3⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (u4_spec hp hupdate hpre hm3) fun st ⟨hpc, hm4⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.bind (b5_spec hp hfinal hpre hm4) fun st ⟨hpc, hi5, hf5⟩ => ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  refine Eventually.mono (b6_spec hp hpre hz hi5 (length_hashBytes' _) hf5) fun st h => ?_
  have e : (Keccak.hashBytes (([] ++ seedOf m0) ++ levelAdrs (keyOf m0) z ++
      childrenOf (keyOf m0) cur (sibOf m0 z) z)).take 18 =
      stepOf (seedOf m0) (keyOf m0) (pathOf m0) z cur := by
    rw [stepOf, Sphincs.th, List.nil_append, getD_pathOf m0 hz]
  rw [e] at h
  exact h

/-- **The loop**: from the loop head with `Inv m0 z z (foldTo z)`, to the epilogue with every level
done. -/
theorem loop_spec (hp : Placed code k) (hc : Callees) {m0 m : MachineData}
    (hpre : TreeFoldPre m0) {z : Nat} (hz : z < nOf m0)
    (hinv : Inv m0 z z (foldTo (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) z) m) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = Host.addrOf (k + b7Offset) ∧
        Inv m0 (nOf m0) (nOf m0) (foldTo (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) (nOf m0))
          st.data)
      ⟨m, Host.addrOf (k + b1Offset)⟩ := by
  have e1 : label_1Offset = b1Offset := by decide +kernel
  refine Sym.loop (fun n st => st.pc = Host.addrOf (k + b1Offset) ∧ ∃ z, nOf m0 - z = n ∧
      z < nOf m0 ∧ Inv m0 z z (foldTo (seedOf m0) (keyOf m0) (leafOf m0) (pathOf m0) z) st.data)
    (fun n st ⟨hpc, z, hn, hz, hi⟩ => ?_) ⟨rfl, z, rfl, hz, hinv⟩
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc hn
  refine Eventually.mono (iter_spec hp hc hpre hz hi) fun st ⟨hpcs, hi'⟩ => ?_
  rcases hpcs with ⟨hlt, hpc⟩ | ⟨heq, hpc⟩
  · right
    exact ⟨nOf m0 - (z + 1), by omega, by rw [hpc, e1], z + 1, rfl, hlt, hi'⟩
  · left
    refine ⟨hpc, ?_⟩
    rw [← heq]
    exact hi'

end

end NativeRustcX64.TreeFold
