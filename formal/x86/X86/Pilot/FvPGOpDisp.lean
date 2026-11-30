module

public import X86.Pilot.FvPGOpCase

/-!
# `leanvm_fv_prove`'s guest: an instruction's dispatch (58 to 92 or the error)

`opDisp`: from `A58`, the case's walk `wd t v` (`Case`, `mD`): every leaf (`dStep`) is the error at 1094 with the
record failing `fill` or `op` (`errOp`, the model's `None` by `ops_none`), the record's fields in registers at 92
(`A92`, `regs_of`), or a cut its conditions refute (`ref_sem`).
-/

namespace X86.Pilot.FvPG

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn X86.Pilot.FvPOut X86.Pilot.FvPGOpWalks
open X86.Pilot.FvPGuest
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **At 92**: the record read and accepted, its fields in registers, the reader past it. -/
structure A92 (k K : Nat) (m : MachineData) (i : Nat) (hd : List Nat) (ops : List (List Nat)) (rest : List UInt8)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 92)
  bd : Body K m st
  ls : LS m i hd ops rest st.data
  rbp : reg st.data .rbp = word st.data.dmem (fa m 488)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (32 + 40 * i)
  r13 : reg st.data .r13 = BitVec.ofNat 64 i
  len : 48 ≤ rest.length
  ok : opOk (opW rest) = true
  rd : RdAt m st.data.dmem (rest.drop 48)
  regs : RegsOp st.data (opW rest)

omit [XHost] [AllocModel] in
theorem wsO_at (d : DataMem) : WordsAt d (G m) (wsO (word d (fa m 480)) (word d (fa m 488))) := by
  intro p hp
  simp only [wsO, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> rfl

omit [XHost] in
theorem LS.dmem {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8} {d d' : MachineData}
    (h : LS m i hd ops rest d) (e : d'.dmem = d.dmem) : LS m i hd ops rest d' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, e ▸ h3, e ▸ h4, e ▸ h5⟩

omit [XHost] in
theorem body_same {st : MachineState} (hB : Body K m st) {d' : MachineData} (pc : Int64)
    (hd : d'.dmem = st.data.dmem) (hsp : rspOf d' = G m) (hdf : d'.df = st.data.df) : Body K m ⟨d', pc⟩ :=
  ⟨hsp, by rw [hd]; exact hB.saves, hdf.trans hB.df, by rw [hd]; exact hB.fr, by rw [hd]; exact hB.kept⟩

omit [XHost] [AllocModel] in
theorem opW_get {g : List UInt8} (h : 48 ≤ g.length) {j : Nat} (hj : j < 12) :
    (opW g).getD j 0 = Nat.ofBytes ((List.range 4).map fun t => g.getD (4 * j + t) 0) :=
  words_get (n := 12) h hj

/-- The record's bytes at 1920. -/
theorem out_at {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8} {st : MachineState}
    (hA : A58 k K m i hd ops rest st) (h48 : 48 ≤ rest.length) :
    ∀ j < 48, st.data.dmem.get? (fa m (1920 + j)) = some (rest.getD j 0) := fun j hj => by
  have := hA.out h48 (j / 4) (by omega) (j % 4) (by omega)
  rwa [FvPNode.fa_add, show 4 * (j / 4) + j % 4 = j by omega] at this

/-- **The dispatch's conditions' facts** at 58. -/
theorem envF {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8} {st : MachineState}
    (hA : A58 k K m i hd ops rest st) (ret : BitVec 64) : EnvF (E3 m st.data ret) rest.length (opW rest) := by
  refine ⟨?_, fun h48 j hj => ?_, opW_lt rest⟩
  · rw [alZS_eval]
    show (low .W8 (reg st.data .rax) == 0) = _
    rw [hA.al]
    by_cases h : 12 ≤ rest.length / 4
    · rw [iteT h, decide_eq_false (by omega)]; rfl
    · rw [iteF h, decide_eq_true (by omega)]; rfl
  · have hb := out_at hA h48
    rw [show 1936 + 4 * j = 1920 + 4 * j + 16 by omega,
      ld3 (f := fun t => rest.getD (4 * j + t) 0) fun t ht => by
        rw [Nat.add_assoc]; exact hb (4 * j + t) (by omega),
      opW_get h48 hj]

/-- The record's offset pair at 1944 as one load. -/
theorem ld8 {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8} {st : MachineState}
    (hA : A58 k K m i hd ops rest st) (h48 : 48 ≤ rest.length) (ret : BitVec 64) :
    (E3 m st.data ret).load 0 1944 8 =
      BitVec.ofNat 64 ((opW rest).getD 2 0 + 2 ^ 32 * (opW rest).getD 3 0) := by
  have hb := out_at hA h48
  rw [show 1944 = 1928 + 16 from rfl, ld3 (f := fun t => rest.getD (8 + t) 0) fun t ht => by
    rw [show 1928 + t = 1920 + (8 + t) by omega]; exact hb (8 + t) (by omega), ofBytes8,
    opW_get h48 (j := 2) (by decide), opW_get h48 (j := 3) (by decide)]
  congr 3

/-- **The case's match** at 58. -/
theorem mD (hpre : Pre K Kn M m) {i : Nat} {hd : List Nat} {ops : List (List Nat)} {rest : List UInt8}
    {st : MachineState} (hA : A58 k K m i hd ops rest st) (ret : BitVec 64) {t v : Nat}
    (hc : Case rest.length (opW rest) t v) : Match (E3 m st.data ret) (dS t v) st.data := by
  have hB := hA.bd
  have himg := FvPHd.img_at hpre hB.fr
  have hE := envF hA ret
  by_cases h6 : t = 6
  · subst h6
    exact mSB hB.rsp ret
  obtain ⟨h48, ht⟩ := hc.ok h6
  have ht6 : t < 6 := by
    have := hc.t7; omega
  have hx : (E3 m st.data ret).load 0 1936 4 = BitVec.ofNat 64 t := by
    rw [← ht]; exact hE.ld h48 0 (by decide)
  have hd := mSD hpre hB.rsp hB.kept himg ret ht6 hx
  by_cases hv : (t = 3 ∨ t = 5) ∧ v < 3
  · rw [show dS t v = SV t v by unfold dS; rw [iteF h6, iteT hv]]
    refine mSV hpre hB.kept himg hd hv.2 ?_
    rcases hv.1 with h3 | h5
    · subst h3
      have := hc.v3 rfl
      rw [show vOff 3 = 1936 + 4 * 4 from rfl, hE.ld h48 4 (by decide)]
      congr 1; omega
    · subst h5
      have := hc.v5 rfl
      rw [show vOff 5 = 1936 + 4 * 11 from rfl, hE.ld h48 11 (by decide)]
      congr 1; omega
  · rw [show dS t v = SD t by unfold dS; rw [iteF h6, iteF hv]]
    exact hd

end

end

end X86.Pilot.FvPG
