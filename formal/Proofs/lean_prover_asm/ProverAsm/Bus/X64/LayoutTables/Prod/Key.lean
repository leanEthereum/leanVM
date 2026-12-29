module

public import ProverAsm.Bus.X64.LayoutTables.Prod.Entry
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Prod.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutProd

/-!
# `prod`: the key and the loop's start

After `malloc(16)` a null block ends at `handle_alloc_error`, a stop entry; a block is the key's buffer
(`post1_step`). The buffer gets `min(a, b)` and `max(a, b)`, the base `E::GEN` and the accumulator
`E::ONE` are stored, and the exponent `0` goes to `malloc(544)` with the accumulator `gpow(0)`, any other
to the loop's head (`blk1_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Prod

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutProd ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

sym_walk wPost1 := run code (jumpTable code) cuts post1.i post1.S

sym_walk wBlk1 := run code (jumpTable code) cuts blk1.i blk1.S

/-- The key's words as the walk from `blk1` computes them. -/
def minS : Sym := .ite (.cmp .ult .W64 (.var 3) (.var 4)) (.var 3) (.var 4)
def maxS : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.var 3) (.var 4))) (.not (.cmp .eq .W64 (.var 3) (.var 4)))) (.var 3) (.var 4)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- The key's words from `blk1`'s ghosts: `min(a, b)` and `max(a, b)`. -/
theorem keyOk_of {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {g' : Nat → BitVec 64}
    (h30 : g' 30 = minS.eval (c.envAt k g st.data)) (h31 : g' 31 = maxS.eval (c.envAt k g st.data)) :
    KeyOk m0 g' := by
  have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  refine ⟨?_, ?_⟩
  · rw [h30, minS, min_eval]
    show min (g 4).toNat (g 3).toNat = _
    rw [h3, h4]
  · rw [h31, maxS, max_eval]
    show max (g 4).toNat (g 3).toNat = _
    rw [h3, h4]

/-- The regions past the first five of a cut with the key's buffer: the buffer. -/
theorem rs1_get {c : Cut2} (hrs : c.rs = rs1) {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (hb : (c.envAt k g d).regions[r]? = some (b, n)) (hr : 5 ≤ r) : r = 5 ∧ b = g 21 ∧ n = 16 := by
  have hb' : (c.regions g)[r]? = some (b, n) := hb
  rw [Cut.regions_get, hrs] at hb'
  match r, hr, hb' with
  | 5, _, hb' =>
    simp only [rs1, rs0, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    exact ⟨rfl, hb'.1.symm, hb'.2.symm⟩
  | r + 6, _, hb' => simp [rs1, rs0] at hb'

/-- **The key's buffer at a cut**: a live block the call allocated, not the runtime's, not on the stack. -/
theorem rs1_blk {c : Cut2} (hrs : c.rs = rs1) {σ1 : RtState} {d d' : MachineData}
    (hrt : RtOk rt σ0 m0 σ1 d) (hl : σ1.live = (g 21, 16) :: σ0.live) (hnb : NewBlk σ0 m0 σ1 d' (g 21) 16) :
    ∀ r, 5 ≤ r → ∀ b n, (c.envAt k g d').regions[r]? = some (b, n) →
      n < 2 ^ 64 ∧ GotApart b n ∧ ∀ i < n, ¬σ1.own (b + BitVec.ofNat 64 i) := fun r hr b n hb => by
  obtain ⟨-, rfl, rfl⟩ := rs1_get hrs hb hr
  exact blk_ok hrt (by norm_num) (by rw [hl]; exact List.mem_cons_self ..) hnb

/-- The key's buffer is not on the stack. -/
theorem rs1_ns {c : Cut2} (hrs : c.rs = rs1) (hC : Ctx 144 S [] σ0 m0) {σ1 : RtState} {d d' : MachineData}
    (hnb : NewBlk σ0 m0 σ1 d (g 21) 16) :
    ∀ r, 5 ≤ r → ∀ b n, (c.envAt k g d').regions[r]? = some (b, n) → ∀ i < n,
      ¬scratchRet m0 S (b + BitVec.ofNat 64 i) := fun r hr b n hb i hi => by
  obtain ⟨-, rfl, rfl⟩ := rs1_get hrs hb hr
  exact newBlk_not_stack hC hnb hi

/-! ## After `malloc(16)` -/

/-- **After `malloc(16)`**: a null block ends at `handle_alloc_error`; a block is the key's buffer. -/
theorem post1_step (hp : Placed code k) (hpre0 : ProdPre rt S σ0 m0) (hS : 144 ≤ S)
    (hA : At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) post1 (P1 rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g', At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) blk1 (PB rt σ0 m0) g' st' (rtRel σ0.own)) st := by
  have hT := hpre0.term
  have hC : Ctx 144 S [] σ0 m0 := hT.ctx (by omega)
  obtain ⟨hdf, σ1, hrt, hcase⟩ := hA.p
  have hstd0 : Std0 144 post1 = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wPost1 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  · have h0 : g 21 ≠ 0 := fun h => by
      have := (zero_test (.var 21) hc.1).mpr h
      cases this
    obtain ⟨-, hl, hnb, h8⟩ := hcase.resolve_left fun h => h0 h.1
    have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a =>
      (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) a fun ⟨q, hq, _⟩ => by cases hq
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hnb' := hnb.kept hk
    refine .done _ (.inr ⟨_, hA.next (B := blk1) hm hpc (σ := []) (p := 5) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq)
      (align_ok hC (pre_parts hT).2.2.1 (by decide) (os := [8, 40]) (by decide)
          (frame0 (by decide +kernel) (base17 hA)))
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨(df_leaf hm).trans hdf, h0, h8, σ1, hrt.frame0 (R := fun _ => False)
        (fun a _ => hsame a) hk (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ _ _ h => h), hl, hnb'⟩⟩)
    refine fresh2_new (by decide) (by decide) (b := g 21) (n := 16) rfl hnb'.1 hnb'.2.1
      (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => ?_
    · have hr2 : r2 < 5 := by
        have := regions_lt (B := blk1.toCut) hb2
        have : blk1.rs.length = 6 := rfl
        omega
      have hb2' : (post1.envAt k g st.data).regions[r2]? = some (b2, n2) := by
        rw [← region_same (c := post1) (c' := blk1) (d' := st'.data) hstd0 (by decide +kernel) hr2]
        exact hb2
      obtain ⟨hn2, he2⟩ := reg0_ok hC hstd hr2 hb2'
      exact apart_of_new (by decide) (fun i hi => (hnb'.2.2 i hi).1) hn2 he2
    · rcases (hnb'.2.2 i hi).1 with h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)

/-! ## The key, and the loop's start -/

/-- **The key, the base and the accumulator stored**: the exponent `0` goes to `malloc(544)` with the
accumulator `E::ONE`, `gpow(0)`; any other to the loop's head. -/
theorem blk1_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 144 ≤ S)
    (hpre0 : ProdPre rt S σ0 m0)
    (hA : At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) blk1 (PB rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) post2 (P2 rt σ0 m0) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 144 (Out 144 [] σ0 S m0) (Hp σ0 m0) head (PH rt σ0 m0) g' st' (rtRel σ0.own)) st := by
  have hT := hpre0.term
  have hC : Ctx 144 S [] σ0 m0 := hT.ctx (by omega)
  have hS : 144 ≤ S := by omega
  obtain ⟨hdf, hn0, h8, σ1, hrt, hl, hnb⟩ := hA.p
  have hstd0 : Std0 144 blk1 = true := by decide +kernel
  have hstd := std0_cut hT hC hA hstd0
  have h2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  set E0 := blk1.envAt k g st.data with hE0
  have hb5 : E0.regions[5]? = some (g 21, 16) := rfl
  have hr5 : ∀ r b n, E0.regions[r]? = some (b, n) → 5 ≤ r → r = 5 ∧ b = g 21 ∧ n = 16 := fun r b n hb hr => by
    have hr6 : r < 6 := by
      have := regions_lt (B := blk1.toCut) (g' := g) hb
      have : blk1.rs.length = 6 := rfl
      omega
    obtain rfl : r = 5 := by omega
    rw [hb5, Option.some.injEq, Prod.mk.injEq] at hb
    exact ⟨rfl, hb.1.symm, hb.2.symm⟩
  have hblk : ∀ r, 5 ≤ r → ∀ b n, E0.regions[r]? = some (b, n) →
      n < 2 ^ 64 ∧ GotApart b n ∧ ∀ i < n, ¬σ1.own (b + BitVec.ofNat 64 i) := fun r hr b n hb => by
    obtain ⟨-, rfl, rfl⟩ := hr5 r b n hb hr
    exact blk_ok hrt (by norm_num) (by rw [hl]; exact List.mem_cons_self ..) hnb
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wBlk1 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the exponent `0`: `malloc(544)`
    have hz : expo m0 = 0 := by
      have : g 2 = 0 := (zero_test (.var 2) hc.1).mp rfl
      rw [h2] at this
      rw [expo, this]; rfl
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 144 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show E0.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (hstd.frame')]
      exact BitVec.add_zero _
    have hrt1 : RtOk rt σ0 m0 σ1 st1.data :=
      rtOk_leaf hC hA hstd hm (lim := [(0, 0, 144), (5, 0, 16)]) (by decide +kernel)
        (by decide +kernel) hrt hblk
    have hPc := callee_rtPre_rt hC hSr hrsp hk0 hrt1
    have hpos : 0 < (reg st1.data .rdi).toNat := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 544) rfl]; show 0 < 544; decide
    refine Eventually.mono (At2.call hA hm hpc (hmal σ1) ⟨hPc, hpos, (df_leaf hm).trans hdf⟩ rfl
      (σ := [(23, .lit 1), (24, .lit 0), (25, .lit 0), (30, minS), (31, maxS)]) (res := [(.rax, 22)])
      (resM := []) (p := 6) (lim := [(0, 0, 144), (5, 0, 16)]) (clim := []) (cp := [])
      (Rc := fun a => σ1.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => .inl ⟨_, h⟩
    intro st2 ⟨⟨σ2, hal⟩, hdf2⟩
    have hpost := hal.1
    obtain ⟨heff, hrt2⟩ := malloc_eff_rt hC hSr hA hstd hk1 hrsp hrt1 (fun r hr b n hb i hi => by
      obtain ⟨-, rfl, rfl⟩ := hr5 r b n hb hr
      exact ⟨(hnb.2.2 i hi).2, newBlk_not_stack hC hnb hi⟩) hpost hal.2.2
    have hown2 : ∀ a, σ2.own a → σ1.own a ∨ (st1.data.dmem.get? a).isNone := fun a h => by
      rcases hpost.owns a h with h | h | h
      · exact .inl h
      · exact .inr h
      · exact h.elim
    refine ⟨heff, (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 22)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) h)) (fun h => .inr (.inl h)),
      hdf2, hn0, h8, keyOk_of hA rfl rfl, by rw [hz]; exact one_eq_gpow0, σ2, hrt2,
      (hnb.kept hk1).step_rt hpost.keep hown2 fun i hi => (hnb.2.2 i hi).2, ?_⟩
    have h22 : gC [(23, .lit 1), (24, .lit 0), (25, .lit 0), (30, minS), (31, maxS)] [(.rax, 22)] []
      E0 st2.data 22 = reg st2.data .rax := rfl
    have h21 : gC [(23, .lit 1), (24, .lit 0), (25, .lit 0), (30, minS), (31, maxS)] [(.rax, 22)] []
      E0 st2.data 21 = g 21 := rfl
    rw [h22, h21]
    have hrdi : (reg st1.data .rdi).toNat = 544 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.lit 544) rfl]; rfl
    rcases hal.2 with ⟨h0, hl2⟩ | ⟨h0, hH, hal8, hl2⟩
    · exact .inl ⟨h0, by rw [hl2, hl]⟩
    · rw [hrdi] at hl2 hH hal8
      exact .inr ⟨h0, by rw [hl2, hl], newBlk_of_handed_rt hk0 hrt1.2 hH, hal8 3 (by decide) (by decide)⟩
  · -- any other exponent: the loop's head
    have hnz : expo m0 ≠ 0 := by
      have h0 : g 2 ≠ 0 := fun h => by
        have := (zero_test (.var 2) hc.1).mpr h
        cases this
      rw [h2] at h0
      exact fun h => h0 (BitVec.eq_of_toNat_eq h)
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    refine .done _ (.inr ⟨_, hA.next (B := head) hm hpc
      (σ := [(23, .lit 1), (24, .lit 0), (25, .lit 0), (26, .lit 2), (27, .lit 0), (28, .lit 0), (29, .var 2),
        (30, minS), (31, maxS)]) (p := 6)
      (lim := [(0, 0, 144), (5, 0, 16)]) (by decide +kernel) (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨⟨(df_leaf hm).trans hdf, hn0, h8, σ1,
        rtOk_leaf hC hA hstd hm (lim := [(0, 0, 144), (5, 0, 16)]) (by decide +kernel)
          (by decide +kernel) hrt hblk,
        hl, hnb.kept hk⟩, keyOk_of hA rfl rfl, ?_, ?_⟩⟩)
    · show (g 2).toNat ≠ 0
      rw [h2]; exact hnz
    · show Pow (expo m0) (ofWords (BitVec.ofNat 64 2) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0)) (g 2).toNat
        (ofWords (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0))
      rw [h2, show ofWords (BitVec.ofNat 64 2) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = eGen by decide,
        show ofWords (BitVec.ofNat 64 1) (BitVec.ofNat 64 0) (BitVec.ofNat 64 0) = eNew 1 0 0 by decide]
      exact Pow.init _

end

end

end ProverAsm.Bus.X64.LayoutTables.Prod
