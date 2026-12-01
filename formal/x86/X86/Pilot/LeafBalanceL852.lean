module

public import X86.Pilot.LeafBalanceLayerChi
public import X86.Pilot.LeafBalanceW5

/-!
# `prove_balance`: `chi`'s block (852 to 872, `L852`)

For an empty point walk `w852` goes to the round's cut with `chi` empty (capacity 0, pointer 8). Else it calls
`__rust_alloc(16 len, 8)`; the block is fresh (`Own.cons`), and walk `w860` (the null check refuted) writes `chi`'s
vector `{len, block, 0}`, `λ`'s words, the round's length and `r = None` (`toCS`).
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceW5 X86.Code.F.Leaf_prove_balance_bdf7219a
open X86.Pilot.StackOpenDefs (at' psOf PsBytes)
open X86.Pilot.StackOpenHead (MkBytes StBytes)

@[expose] public section

/-- The words a walk to the round's cut writes, read back. -/
theorem wordsCS [Labels] {m : MachineData} {E : Env} {S : SState} {d : MachineData} (hm : Match E S d) (hwf : E.WF)
    (hr : S.regions[0]? = some 2400) (hb : E.regions[0]? = some (b0 m, 2400)) {lam : V} {len : Nat}
    {v : BitVec 64} (h40 : (loadSym S.mem 0 40 8).eval E = 0#64)
    (h56 : (loadSym S.mem 0 56 8).eval E = FieldPowers.lo lam) (h144 : (loadSym S.mem 0 144 8).eval E =
      FieldPowers.hi lam) (h64 : (loadSym S.mem 0 64 8).eval E = BitVec.ofNat 64 len)
    (h408 : (loadSym S.mem 0 408 8).eval E = BitVec.ofNat 64 len) (h416 : (loadSym S.mem 0 416 8).eval E = v)
    (h424 : (loadSym S.mem 0 424 8).eval E = 0#64) :
    WordsAt d.dmem (B m) [(8, 0#64), (24, FieldPowers.lo lam), (112, FieldPowers.hi lam), (32, BitVec.ofNat 64 len),
      (376, BitVec.ofNat 64 len), (384, v), (392, 0#64)] := by
  have e : ∀ o, B m + BitVec.ofNat 64 o = b0 m + BitVec.ofNat 64 (o + 32) := fun o => by
    rw [b0_off m (by omega), Nat.add_sub_cancel]; rfl
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [] <;> rw [e] <;>
    rw [hm.word hwf (r := 0) (sz := 2400) hr hb (by decide)]
  · exact h40
  · exact h56
  · exact h144
  · exact h64
  · exact h408
  · exact h416
  · exact h424

theorem zero_of [Labels] {E : Env} {x : Reg64} {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg x) (.reg x)) (.lit 0)).eval E = b) : b = true ↔ E.regs x = 0 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self] at h
  rw [← h, beq_iff_eq]
  rfl

/-- The spare buffers through writes missing frame 544 to 616. -/
theorem SpareAt.keep {d d' : DataMem} {m : MachineData} (h : SpareAt d m) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ o, 544 ≤ o → o < 616 → ¬X (fa m o)) : SpareAt d' m := by
  have kw : ∀ o, 544 ≤ o → o + 8 ≤ 616 → word d' (fa m o) = word d (fa m o) := fun o h1 h2 =>
    hf.word fun j hj hx => hX (o + j) (by omega) (by omega) (by rw [← fa_add]; exact hx)
  intro t ht
  obtain ⟨s0, s8, s16⟩ := h t ht
  exact ⟨(kw _ (by omega) (by omega)).trans s0, (kw _ (by omega) (by omega)).trans s8,
    (kw _ (by omega) (by omega)).trans s16⟩

/-- The round's cut's walk ranges. -/
def limB : List (Nat × Nat × Nat) := [(0, 40, 48), (0, 56, 72), (0, 144, 152), (0, 408, 432)]

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat}

end

end

end X86.Pilot.LeafBalanceLayer
