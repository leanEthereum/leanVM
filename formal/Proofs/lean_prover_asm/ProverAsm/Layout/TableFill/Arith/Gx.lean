module

public import ProverAsm.Layout.TableFill.Arith.Walks
public import ProverAsm.Layout.TableFill.Arith.Entry
public import ProverAsm.Layout.TableFill.Deref.Steps

/-!
# `Arith::fill`: the trace's ghosts

`DEREF`'s (`Deref.GX`) on `Arith`'s cuts, `is_xor` `x`: at the head from its walk's `xH` (`gx_head`), kept across the
windows' edges (`gx_stable`).
-/

namespace ProverAsm.Layout.TableFill.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Contract.Layout

@[expose] public section

variable [Host] {k : Nat} {c : Call} (he : Entry c) {x : Bool} (hk : c.kind = .arith x) (hS : (O x).fsz ≤ c.S)
include he hk hS

/-- **The trace's ghosts at the head**, from the head's walk's `xH`. -/
theorem gx_head {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 (O x).fsz (Out (O x) c) (fun _ _ => False) (head x) P g st) (g' : Nat → BitVec 64)
    (hx : ∀ q ∈ (W x).xH, g' q.1 = q.2.eval ((W x).head.envAt k g st.data)) : Deref.GX c g' := by
  obtain ⟨ta, hta, -⟩ := he.ctxAt.2.1
  have hAd : ∀ q ∈ (head x).dirty, q = (0, 0, (O x).fsz) ∨ q = (10, 0, 8) := fun q hq => by
    simp [head, c1] at hq; exact .inl hq
  refine ⟨?_, ta, hta, ?_⟩
  · rw [hx (61, .load 8 0 8) (List.mem_cons_self ..)]
    exact rowsCount_word he hS hA rfl rfl hAd (by rw [hk]; cases x <;> rfl)
  · rw [hx _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), hk]
    cases x
    · show BinOp.apply .add .W64 (((head false).envAt k g st.data).load 1 24 8) (BitVec.ofNat 64 32) = _
      rw [ctx_word he hS hA rfl rfl hAd (by decide) hta, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        ProverX64V3Clmul.Trace.add_apply]
      exact BitVec.add_comm _ _
    · show ((head true).envAt k g st.data).load 1 24 8 = BitVec.ofNat 64 0 + ta
      rw [ctx_word he hS hA rfl rfl hAd (by decide) hta, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact (BitVec.zero_add ta).symm

/-- `GX` and memory since the entry, across the windows' edges. -/
theorem gx_stable : XStable (O x) c (W x).G (fun g d => MemAt c d ∧ Deref.GX c g) := by
  intro g g' d d' hg hfs ⟨hm, h61, ta, hta, h62⟩
  have hn : c.n = 15 := n_eq hk
  have keep : ∀ i, 60 < i → i < 70 → g' i = g i := fun i h1 h2 => hg i fun j hj => by
    rw [hn] at hj; simp only [W]; omega
  refine ⟨MemAt.step he hS hm hfs, by rw [keep 61 (by decide) (by decide), h61], ta, hta, ?_⟩
  rw [keep 62 (by decide) (by decide), h62]

end

end ProverAsm.Layout.TableFill.Arith
