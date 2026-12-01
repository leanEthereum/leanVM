module

public import X86.Pilot.ADLow3
public import X86.Spec.Kit
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s low weights: to `eq_table_serial` and back (274 to 286)
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

/-- The low weights loop's frame words at claim `i` (`C3.ws`), the low weights' pointer `pl`. -/
def wsR (m : MachineData) (P : BitVec 64 × Nat) : List (Nat × BitVec 64) :=
  (16, BitVec.ofNat 64 (1024 * nc m)) :: (24, BitVec.ofNat 64 (40 * nc m)) :: (48, P.1) ::
    (160, BitVec.ofNat 64 (vars m)) :: (176, BitVec.ofNat 64 P.2) :: wsT m

def ws3 (m : MachineData) (i : Nat) (P : BitVec 64 × Nat) (pl : BitVec 64) : List (Nat × BitVec 64) :=
  (0, BitVec.ofNat 64 (1024 * nc m + 1024 - 1024 * i)) :: (8, pl + BitVec.ofNat 64 (16384 * i)) :: wsR m P

theorem wsR_le {m : MachineData} {P : BitVec 64 × Nat} {p : Nat × BitVec 64} (hp : p ∈ wsR m P) :
    16 ≤ p.1 ∧ p.1 ≤ 176 := by
  simp only [wsR, wsT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ws3_le {m : MachineData} {i : Nat} {P : BitVec 64 × Nat} {pl : BitVec 64} {p : Nat × BitVec 64}
    (hp : p ∈ ws3 m i P pl) : p.1 ≤ 176 := by
  simp only [ws3, List.mem_cons] at hp
  rcases hp with rfl | rfl | hp
  · simp
  · simp
  · exact (wsR_le hp).2

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **After `eq_table_serial`** (286) at claim `i`: the table of the point's low coordinates at frame offset 256, its
block at the head of the extra blocks; RBX and R12 the power's limbs. -/
structure A286 (k K : Nat) (m : MachineData) (n i : Nat) (P : BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 286)
  bd : Body K m st
  lt : i < nc m
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (40 * i)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (1024 * i)
  r15 : st.data.regs.get64 .r15 = P.1 + BitVec.ofNat 64 (16 * i)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (16 * (nc m - i))
  pv : pair (st.data.regs.get64 .r12) (st.data.regs.get64 .rbx) = FieldPowers.powF gS (gl (inOf m) n).2 i
  ws : WordsAt st.data.dmem (G m) (ws3 m i P (ptrAt st.data.dmem (fa m 104)))
  fs : FsAt m st.data.dmem (gl (inOf m) n).1
  pw : nc m ≤ P.2 ∧ ∀ t < nc m,
    word128 st.data.dmem (P.1 + BitVec.ofNat 64 (16 * t)) = FieldPowers.powF gS (gl (inOf m) n).2 t
  hp : Heap K m st.data.dmem (hs3 m) [blkR st.data.dmem (fa m 256) 16, (P.1, 16 * P.2)]
  pnw : NoWrap P.1 (16 * P.2)
  pmap : Mapped st.data.dmem P.1 (16 * P.2)
  ms : vecV st.data.dmem (fa m 232) = [ofW (BitVec.ofNat 64 n)]
  cs : vecV st.data.dmem (fa m 56) = []
  lw : vecV st.data.dmem (fa m 104) = lowWTo gS (inOf m) (gl (inOf m) n).2 i
  sm : SumsAt m st.data.dmem
  ev : VecAt st.data.dmem (fa m 256) 16
  el : lenAt st.data.dmem (fa m 256) = 1024
  evv : vecV st.data.dmem (fa m 256) = eqT gS (((inOf m).pt i).take 10)

omit [AllocModel] in
theorem inOf_pt (m : MachineData) (i : Nat) : (inOf m).pt i = elV m.dmem (ptP m i) (ptN m i) := by simp only [inOf]

omit [XHostV] [AllocModel] in
theorem hs3_hdr : ∀ v ∈ hs3 m, v = sv m ∨ ∃ o, v = fa m o ∧ o + 24 ≤ 256 := by
  intro v hv
  simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨232, rfl, by decide⟩
  · exact .inr ⟨56, rfl, by decide⟩
  · exact .inr ⟨104, rfl, by decide⟩

omit [XHostV] [AllocModel] in
/-- A 16-byte word through byte equality. -/
theorem word128_congr {d d' : DataMem} {a : BitVec 64} (h : ∀ j < 16, d'.get? (a + BitVec.ofNat 64 j) =
    d.get? (a + BitVec.ofNat 64 j)) : word128 d' a = word128 d a := by
  have h0 : word d' a = word d a := word_congr fun j hj => h j (by omega)
  have h8 : word d' (a + BitVec.ofNat 64 8) = word d (a + BitVec.ofNat 64 8) := word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)
  unfold word128
  rw [h0, h8]

end

end

end X86.Pilot.ADLow
