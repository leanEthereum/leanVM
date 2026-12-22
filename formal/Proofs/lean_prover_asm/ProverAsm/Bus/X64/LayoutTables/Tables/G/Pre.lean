module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Form

/-!
# `tables`' phase G: the constants a callee reads

A callee entered at the frame's base, after a leaf that kept the bytes the function never writes (`Rod`), reads
the entry's constants as its own contract states them: `E::ONE` and `E::GEN` (`consts_callee`), the tables of
`clmul` and `E::square` (`tables_callee`). `prodPre_of` assembles `prod`'s precondition from them.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 d1 : MachineData}

/-- A range off the entry's stack, data memory then and none of it the runtime's, is never written. -/
theorem rod_of_off (hpre : TablesPre rt S σ0 m0) {a : BitVec 64} {n : Nat} (hmap : Mapped m0.dmem a n)
    (hoff : OffStack m0 S a n) (hown : ∀ i < n, ¬σ0.own (off a i)) {i : Nat} (hi : i < n) :
    Rod σ0 S m0 (a + BitVec.ofNat 64 i) :=
  rod_of_buf hpre ⟨hmap, hoff⟩ hown hi

/-- **A range off the entry's stack is off a callee's**, entered at the frame's base. -/
theorem offStack_callee (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrsp : rspOf d1 = fr0 m0)
    {a : BitVec 64} {n : Nat} (h : OffStack m0 S a n) : OffStack d1 Sr a n := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnw, hap⟩ := h
  refine ⟨hnw, ?_⟩
  unfold Apart at hap ⊢
  unfold NoWrap at hnw
  have hfr : (fr0 m0).toNat = (rspOf m0).toNat - 2064 := rsp_sub (by omega)
  rw [rsp_sub hS0] at hap
  rw [hrsp, rsp_sub (by omega), hfr]
  omega

/-- A range off the entry's stack is apart from the frame's bytes. -/
theorem apart_frame_off (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) {a : BitVec 64} {n : Nat}
    (h : OffStack m0 S a n) {o l : Nat} (ho : o < 2072) (hol : o + l ≤ 2072) : Apart a n (fr0 m0 + BitVec.ofNat 64 o) l := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  obtain ⟨hnw, hap⟩ := h
  unfold Apart at hap ⊢
  rw [rsp_sub hS0] at hap
  rw [frame_off hpre hS (by omega)]
  omega

/-- A byte the entry's runtime did not own and that was data memory is not the runtime's at a cut. -/
theorem not_own_of (hrt : RtOk rt σ0 m0 σ d1) {a : BitVec 64} (hm : (m0.dmem.get? a).isSome) (h0 : ¬σ0.own a) :
    ¬σ.own a := fun ho => (hrt.2 a ho).elim h0 fun hu => by
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at hm
  cases hm

/-- **`E::ONE` and `E::GEN` for a callee** entered at the frame's base, apart from the frame's 24 bytes at `o`. -/
theorem consts_callee (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a) {o : Nat}
    (ho : o + 24 ≤ 2072) :
    ConstsAt σ Sr [(fr0 m0 + BitVec.ofNat 64 o, 24)] [(oneLabel, eNew 1 0 0), (genLabel, eGen)] d1 := by
  have hS : 2064 ≤ S := by omega
  intro c hc
  obtain ⟨hes, hoff, -, hown⟩ := hpre.2.2.2.2.2.2.1 c hc
  have hmap := esAt_mapped hes
  refine ⟨EsAt.same hes fun i hi => hrod _ (rod_of_off hpre hmap hoff hown (by simpa using hi)),
    offStack_callee hpre hSr hrsp hoff, fun w hw => ?_, fun i hi => ?_⟩
  · rw [List.mem_singleton] at hw
    subst hw
    exact apart_frame_off hpre hS hoff (by omega) ho
  · rw [off]
    exact not_own_of hrt (hmap i hi) (by rw [← off]; exact hown i hi)

/-- **Tables of the entry for a callee** entered at the frame's base: as `TablesPre` has them, none of them the
runtime's. -/
theorem tables_callee (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a)
    {ts : List (Label × List UInt8)} (hts : Statement.TablesAt m0 S ts)
    (hown : ∀ t ∈ ts, ∀ i < t.2.length, ¬σ0.own (off (Kraken.label! t.1).toBitVec i)) :
    Statement.TablesAt d1 Sr ts ∧ ∀ t ∈ ts, ∀ i < t.2.length, ¬σ.own (off (Kraken.label! t.1).toBitVec i) :=
  ⟨tablesAt_below hts (stack_facts hpre).1 hSr hrsp fun t ht i hi =>
      hrod _ (rod_of_buf hpre (hts t ht).2.1 (hown t ht) hi),
    fun t ht i hi => by
      rw [off]
      exact not_own_of hrt ((hts t ht).2.1.1 i hi) (by rw [← off]; exact hown t ht i hi)⟩

/-- The callee's stack alignment and return address, entered at the frame's base. -/
theorem ret_callee (hpre : TablesPre rt S σ0 m0) (hS : 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) : (rspOf d1).toNat % 16 = 8 ∧ ∀ i < 8, ¬σ.own (off (rspOf d1) i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h16 := (pre_parts hpre).2.1
  refine ⟨by rw [hrsp, rsp_sub (by omega)]; omega, fun i hi => ?_⟩
  rw [hrsp, off]
  exact (frame_mine hpre hS (by omega)).not_own hrt

/-- **`prod`'s precondition** at a callee entered at the frame's base, its result the frame's 24 bytes at `o`. -/
theorem prodPre_of (hpre : TablesPre rt S σ0 m0) (hSr : Sr + 2064 ≤ S) (hrt : RtOk rt σ0 m0 σ d1)
    (hrsp : rspOf d1 = fr0 m0) (hk0 : Kept m0.dmem d1.dmem) (hdf : d1.df = false)
    (hrod : ∀ a, Rod σ0 S m0 a → d1.dmem.get? a = m0.dmem.get? a) {o : Nat} (ho : 8 ≤ o) (ho' : o + 24 ≤ 2064)
    (hrdi : reg d1 .rdi = fr0 m0 + BitVec.ofNat 64 o) : ProdPre rt Sr σ d1 := by
  have hS : 2064 ≤ S := by omega
  obtain ⟨h16, hret⟩ := ret_callee hpre hS hrt hrsp
  obtain ⟨hT, hTo⟩ := tables_callee hpre hSr hrt hrsp hrod hpre.2.2.2.2.2.2.2.1 hpre.2.2.2.2.2.2.2.2.1
  have hreg := frame_regions hpre hSr hrt hrsp ho ho'
  have hc := consts_callee hpre hSr hrt hrsp hrod (o := o) (by omega)
  rw [← hrdi] at hreg hc
  refine ⟨rtPre_callee_rtPre (pre_rt hpre) hSr hrsp hk0 hrt, hdf, h16, hret, fun i hi => ?_, hreg, hc, hT, hTo⟩
  rw [hrdi, addr_add]
  exact hk0 _ (frame_mine hpre hS (by omega)).1

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables
