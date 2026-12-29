module

public import ProverAsm.Bus.X64.LayoutTables.Arith.Facts
public import ProverAsm.Bus.X64.LayoutTables.Term.Call

/-!
# `flushes_arith`: what a callee is given

A callee entered at the frame's base after a leaf: its runtime precondition, the stack's alignment and return slot
(`frame_callee`), a result on the frame (`frameRegion`), the constants and the tables of `FlushesArithPre`
(`constsA`, `tablesA`), and `col`'s precondition (`colPreA`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {mul : Bool} {m0 d1 : MachineData}

/-- **A callee's runtime precondition, its stack's alignment and its return slot**, entered at the frame's base. -/
theorem frame_callee (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) (hSr : Sr + 688 ≤ S)
    (hrsp : rspOf d1 = frB 688 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ d1) :
    RtPre rt Sr σ d1 ∧ (rspOf d1).toNat % 16 = 8 ∧ ∀ i < 8, ¬σ.own (off (rspOf d1) i) :=
  ⟨callee_rtPre_rt hC hSr hrsp hk0 hrt, ret_callee hC h.1.2.2.1 (by decide) hrt hrsp⟩

/-- **A result of 24 bytes on the frame at `o`** for a callee: off its stack, none of it the runtime's, apart from
the GOT slots. -/
theorem frameRegion (hC : Ctx 688 S [] σ0 m0) (hSr : Sr + 688 ≤ S) (hrsp : rspOf d1 = frB 688 m0)
    (hrt : RtOk rt σ0 m0 σ d1) {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ 696) :
    Regions σ d1 Sr [(frB 688 m0 + BitVec.ofNat 64 o, 24)] := by
  refine ⟨fun q hq => ?_, List.pairwise_singleton _ _⟩
  rw [List.mem_singleton] at hq
  subst hq
  refine ⟨frame_offStack hC hSr hrsp ho (n := 24) (by decide) ho', fun i hi => ?_, fun l hl t ht hin => ?_⟩
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame_not_own hC hrt (frame_in hC (j := o + i) (by omega)).1 (frame_in hC (j := o + i) (by omega)).2
  · obtain ⟨j, -, hj, he⟩ := frame_index hC (o := o) (l := 24) (by omega) hin
    exact (frame_byte hC (j := j) (by omega)).2.2.2.2 l hl t ht he.symm

/-- **`E::ONE` and `E::GEN` for a callee**, apart from the frame's ranges `ws` and the blocks `bl`. -/
theorem constsA (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) (hSr : Sr + 688 ≤ S)
    (hrsp : rspOf d1 = frB 688 m0) (hrt : RtOk rt σ0 m0 σ d1) (hkm : KeptMine σ0 S m0 d1) {ws : List (Nat × Nat)}
    (hws : ∀ w ∈ ws, 0 < w.2 ∧ w.1 + w.2 ≤ 696) {d0 : MachineData} {bl : List (BitVec 64 × Nat)}
    (hnb : ∀ x ∈ bl, NewBlk σ0 m0 σ d0 x.1 x.2 ∧ 0 < x.2) :
    ConstsAt σ Sr (frameAreas 688 m0 ws ++ bl) [(oneLabel, eNew 1 0 0), (genLabel, eGen)] d1 :=
  consts_callee hC hSr hrsp hrt hkm h.2.2.2.2.1.1 hws hnb

/-- **A table list of `FlushesConstsAt` for a callee**, apart from the frame's ranges `ws` and the blocks `bl`. -/
theorem tablesA (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) (hSr : Sr + 688 ≤ S)
    (hrsp : rspOf d1 = frB 688 m0) (hrt : RtOk rt σ0 m0 σ d1) (hkm : KeptMine σ0 S m0 d1)
    {ts : List (Label × List UInt8)} (hts : ts ∈ [clmulRodata, squareRodata, stateDerivedRodata, flushesRodata])
    (hpos : ∀ t ∈ ts, 0 < t.2.length) {ws : List (Nat × Nat)} (hws : ∀ w ∈ ws, 0 < w.2 ∧ w.1 + w.2 ≤ 696)
    {d0 : MachineData} {bl : List (BitVec 64 × Nat)} (hnb : ∀ x ∈ bl, NewBlk σ0 m0 σ d0 x.1 x.2 ∧ 0 < x.2) :
    Statement.TablesAt d1 Sr ts ∧ (∀ b ∈ frameAreas 688 m0 ws ++ bl, Statement.ApartTables b.1 b.2 ts) ∧
      ∀ t ∈ ts, ∀ i < t.2.length, ¬σ.own (off (Kraken.label! t.1).toBitVec i) :=
  tables_callee hC hSr hrsp hrt hkm (h.2.2.2.2.1.2 ts hts).1 (h.2.2.2.2.1.2 ts hts).2.2 hpos hws hnb

omit [Host] in
theorem clmul_pos : ∀ t ∈ clmulRodata, 0 < t.2.length := by decide

/-- **`col`'s precondition** at a callee entered at the frame's base, its result the frame's 24 bytes at `o`, the
exponent at most `1`. -/
theorem colPreA (h : FlushesArithPre rt S σ0 mul m0) (hC : Ctx 688 S [] σ0 m0) (hSr : Sr + 688 ≤ S)
    (hrsp : rspOf d1 = frB 688 m0) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem) (hrt : RtOk rt σ0 m0 σ d1)
    (hkm : KeptMine σ0 S m0 d1) (hdf : d1.df = false) {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ 696)
    (hrdi : reg d1 .rdi = frB 688 m0 + BitVec.ofNat 64 o) (hrdx : (reg d1 .rdx).toNat ≤ 1) : ColPre rt Sr σ d1 := by
  obtain ⟨hR, h16, hret⟩ := frame_callee h hC hSr hrsp hk0 hrt
  have hc := constsA h hC hSr hrsp hrt hkm (ws := [(o, 24)]) (by simp; omega) (bl := []) (d0 := d1)
    (fun _ h => nomatch h)
  obtain ⟨hT, -, hTo⟩ := tablesA h hC hSr hrsp hrt hkm (ts := clmulRodata) (by simp) clmul_pos (ws := [(o, 24)])
    (by simp; omega) (bl := []) (d0 := d1) (fun _ h => nomatch h)
  simp only [frameAreas, List.map_cons, List.map_nil, List.append_nil] at hc
  unfold ColPre
  rw [hrdi]
  refine ⟨hR, hdf, h16, hret, hrdx, fun i hi => ?_, frameRegion hC hSr hrsp hrt ho ho', hc, hT, hTo⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk0.getRt (frame_byte hC (j := o + i) (by omega)).2.1 (frame_byte hC (j := o + i) (by omega)).1

end

end

end ProverAsm.Bus.X64.LayoutTables.Arith
