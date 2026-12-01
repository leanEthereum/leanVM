module

public import X86.Pilot.LayoutBuildTsKit
public import X86.Pilot.LayoutBuildPadHead
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Sym.Div
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Sym

/-!
# `cpu::layout::build`: the counts' cuts

`AtR o n i`: in the row counts' loop (353, and 366 after it) at table index `i`, the counts below `n` stored at 264,
the table order's bytes at 104. `ordWithin`: the order's bytes through a walk writing the frame away from them.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

/-- The count phase's words: the window slice, the width. -/
def LA (B : Bufs) (t : Nat) : List (Nat × BitVec 64) :=
  [(48, B.Wp + BitVec.ofNat 64 (16 * tbase t)), (72, BitVec.ofNat 64 (twid t))]

/-- A byte load of an environment. -/
theorem eload1 {E : Env} {r off : Nat} {b : UInt8} (h : E.mem0.get? (E.base r + BitVec.ofNat 64 off) = some b) :
    E.load r off 1 = BitVec.ofNat 64 b.toNat := by
  unfold Env.load
  rw [show List.range 1 = [0] from rfl]
  simp only [List.map_cons, List.map_nil, Nat.add_zero, h, Option.getD_some, X86.Sym.ofBytes_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, Nat.zero_mul, Nat.add_zero, BitVec.ofInt_natCast, Nat.zero_add]

/-- The next table index into R14's low byte. -/
theorem merge8 : ∀ i : Fin 5, BinOp.apply .merge .W8 (BitVec.ofNat 64 i.val)
    (UnOp.apply .trunc .W8 (BitVec.ofNat 64 (UInt8.ofNat (i.val + 1)).toNat)) = BitVec.ofNat 64 (i.val + 1) := by
  decide +kernel

section
variable [AllocModel] [XHostV]

/-- **In the row counts' loop** (353, or 366 past it) at index `i`: RSI and R14 `i`, RCX the trace's rows; the order's
bytes at 104, the counts below `n` at 264. -/
structure AtR (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (o n i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + o)
  i6 : i < 6
  rsp : rspOf st.data = F m
  rbx : reg st.data .rbx = BitVec.ofNat 64 t
  rbp : reg st.data .rbp = BitVec.ofNat 64 (skipS t)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (skipE t)
  r13 : reg st.data .r13 = layP m
  rsi : reg st.data .rsi = BitVec.ofNat 64 i
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  rcx : reg st.data .rcx = execP m + 56#64
  ts : TS D V m B t Pd pcap [] (LA B t) (DoneB t) st.data
  ob : ∀ j < 6, st.data.dmem.get? (F m + BitVec.ofNat 64 (104 + j)) = some (UInt8.ofNat j)
  nr : ∀ j < n, word st.data.dmem (F m + BitVec.ofNat 64 (264 + 8 * j)) = BitVec.ofNat 64 (nRows m j)

omit [AllocModel] [XHostV] in
/-- **The order's bytes through a walk** whose frame writes miss them. -/
theorem ordWithin {m : MachineData} {t : Nat} {d d' : DataMem} {R : List (BitVec 64 × Nat)}
    (hR : R[0]? = some (B0 m, 760)) (hnw : NoWrap (B0 m) 760) {lim : List (Nat × Nat × Nat)}
    (hlim : lim.all (fun p => p.1 == 0 && (decide (p.2.2 ≤ 128) || decide (166 ≤ p.2.1))) = true)
    (hf : SameOutside d d' fun a => ∃ p ∈ lim, ∃ b sz, R[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2)
    (ho : OrdAt t d (F m)) : OrdAt t d' (F m) :=
  ho.keep fun o ho' => hf _ fun ⟨p, hp, b, sz, hb, h1, h2⟩ => by
    have hp' := List.all_eq_true.mp hlim p hp
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hp'
    obtain ⟨hr, hx⟩ := hp'
    rw [hr, hR, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    unfold NoWrap at hnw
    rw [f_b0, toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

end

end

end X86.Pilot.LayoutBuild
