module

public import ProverAsm.Bus.X64.Coarsen.Head2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Coarsen.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrCoarsen

/-!
# `gkr::coarsen`: the second loop's run

`l2_step`: a run that coarsens to nothing, back to the head; else, with room in the `Vec`, the slot
after its runs (`t`); else `do_reserve_and_handle` (`RawVec.ReserveSpecFor`), whose return is `rv`.
-/

namespace ProverAsm.Bus.X64.Coarsen

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverX64V3Clmul.Bus.GkrCoarsen
open ProverAsm.Statement.TranscriptTier (VecHdr BlocksLive stackRegion)
open ProverAsm.Statement.RawVec

set_option Elab.async false

@[expose] public section

sym_walk wL2 := run code (jumpTable code) cuts l2.i l2.S

/-- The run's coarsened start and end, its words in region 2. -/
def ceil2 : Sym := .bin .sub .W64 (.load 2 0 8) (.bin .shr .W64 (.load 2 0 8) (.lit 1))
def floor2 : Sym := .bin .shr .W64 (.load 2 8 8) (.lit 1)

/-- The edges from `l2`: back to the head; to the slot; to `do_reserve_and_handle`'s return. -/
def σE2 : List (Nat × Sym) := [(20, .ptr 2 16)]
def σT : List (Nat × Sym) :=
  [(20, .ptr 2 16), (28, ceil2), (29, floor2), (32, .bin .add .W64 (.var 25) (.bin .shl .W64 (.var 26) (.lit 4)))]
def σR : List (Nat × Sym) := [(20, .ptr 2 16), (28, ceil2), (29, floor2)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {ones : List (Nat × Nat)}
  {m0 : MachineData}

/-- **`l2`'s regions**: the frame, or bytes the function only reads. -/
theorem l2_regions (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) l2 (PL2 rt σ0 m0 ones) g st)
    {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : (l2.envAt k g d).regions[r]? = some (b, n)) :
    (b = rspOf m0 - BitVec.ofNat 64 96 ∧ n = 104) ∨ ∀ i < n, Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨-, j, hj, hpos, -⟩ := hA.p
  have hr : (l2.envAt k g d).regions = [(g 17, 104), (g 5, 24), (g 20, 16)] := rfl
  rw [hr] at h
  match r, h with
  | 0, h =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨base17 hA, rfl⟩
  | 1, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
    exact .inr fun i hi => h5 ▸ res_mine hpre hi
  | 2, h =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hpos.2]
    exact .inr (run_facts hpre hS hj).2.2.2
  | r + 3, h => simp at h

/-- The ghosts of `l2`'s state. -/
theorem l2_facts (hpre : CoarsenPre rt S σ0 ones m0) (hS : 96 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) l2 (PL2 rt σ0 m0 ones) g st)
    {j : Nat} (hj : j < ones.length) (hpos : Pos ones m0 g j) :
    (Sym.ptr 2 16).eval (l2.envAt k g st.data) = reg m0 .rsi + BitVec.ofNat 64 (16 * (j + 1)) ∧
      (ceil2.eval (l2.envAt k g st.data)).toNat = (ones[j].1 + 1) / 2 ∧
      (floor2.eval (l2.envAt k g st.data)).toNat = ones[j].2 / 2 ∧
      (SBool.cmp .ult .W64 ceil2 floor2).eval (l2.envAt k g st.data) =
        decide ((ones[j].1 + 1) / 2 < ones[j].2 / 2) := by
  have hb2 : (l2.envAt k g st.data).regions[2]? = some (g 20, 16) := rfl
  obtain ⟨hx0, hy0⟩ := run_loads hpre hS hA (by decide +kernel) hj hpos.2 hb2
  have hx := (run_words hpre hj).1.1
  have hy := (run_words hpre hj).2.1
  have hceil : (ceil2.eval (l2.envAt k g st.data)).toNat = (ones[j].1 + 1) / 2 := by
    show (BinOp.apply .sub .W64 ((l2.envAt k g st.data).load 2 0 8)
      (BinOp.apply .shr .W64 ((l2.envAt k g st.data).load 2 0 8) (BitVec.ofNat 64 1))).toNat = _
    rw [hx0]; exact ceil_ofNat hx
  have hfloor : (floor2.eval (l2.envAt k g st.data)).toNat = ones[j].2 / 2 := by
    show (BinOp.apply .shr .W64 ((l2.envAt k g st.data).load 2 8 8) (BitVec.ofNat 64 1)).toNat = _
    rw [hy0]; exact floor_ofNat hy
  refine ⟨?_, hceil, hfloor, ?_⟩
  · show (l2.envAt k g st.data).base 2 + BitVec.ofInt 64 16 = _
    rw [Env.base_eq hb2, hpos.2, next16]
  · show CmpOp.apply .ult .W64 (ceil2.eval _) (floor2.eval _) = _
    rw [ult64, hceil, hfloor]

/-- **The second loop's run**: back to the head, the slot, or `do_reserve_and_handle`. -/
theorem l2_step (hp : Placed code k) (hres : ReserveSpecFor coreReserveSym 16 8 true rt Sr) (hSr : Sr + 96 ≤ S)
    (hpre : CoarsenPre rt S σ0 ones m0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) l2 (PL2 rt σ0 m0 ones) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) h2 (PH2 rt σ0 m0 ones) g' st' ∧
        jOf m0 g' = jOf m0 g + 1) ∨
      (∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) t (PT rt σ0 m0 ones) g' st' ∧
        jOf m0 g' = jOf m0 g + 1) ∨
      (∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) rv (PRv rt σ0 m0 ones) g' st' ∧
        jOf m0 g' = jOf m0 g + 1) ∨ AtStop st') st := by
  have hS : 96 ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h96 := toNat_sub_ofNat (x := rspOf m0) (n := 96) (by omega)
  obtain ⟨hdf, j, hj, hpos, hv⟩ := hA.p
  obtain ⟨hg20, hceil, hfloor, htest⟩ := l2_facts hpre hS hA hj hpos
  have hstep := coarsen_take_succ ones hj
  have h17 := base17 hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wL2 ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the run coarsens to nothing
    have hc1 : (SBool.cmp .ult .W64 ceil2 floor2).eval (l2.envAt k g st.data) = false := by
      have := hc.1
      simp only [SBool.eval, Bool.not_eq_true'] at this
      exact this
    rw [htest] at hc1
    have hlt : ¬ (ones[j].1 + 1) / 2 < ones[j].2 / 2 := by simpa using hc1
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    refine .done _ (.inl ⟨_, hA.next (B := h2) hm hpc (σ := σE2) (p := 2) (lim := [])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨(df_leaf hm).trans hdf, j + 1, hj, ⟨hpos.1, hg20⟩, ?_⟩, by rw [jOf_eq hpre hj hg20, jOf_eq hpre hj.le hpos.2]⟩)
    have hv' := hv.frame hpre (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) hk
      (fun _ _ _ _ h => (not_inLim_nil h).elim) fun a ha => (not_inLim_nil ha).elim
    have hout : outOf ones (j + 1) = outOf ones j := by
      show ProverAsm.Model.Gkr.coarsen (ones.take (j + 1)) 1 = ProverAsm.Model.Gkr.coarsen (ones.take j) 1
      rw [hstep]; simp [hlt]
    unfold VecInv at hv' ⊢
    rw [hout]
    exact hv'
  · -- room in the `Vec`: the slot after its runs
    have hc1 : (SBool.cmp .ult .W64 ceil2 floor2).eval (l2.envAt k g st.data) = true := by
      have := hc.2.1
      simp only [SBool.eval, Bool.not_eq_false'] at this
      exact this
    rw [htest] at hc1
    have hlt : (ones[j].1 + 1) / 2 < ones[j].2 / 2 := by simpa using hc1
    have hne : g 26 ≠ g 27 := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64, envAt_vars] using this
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hv' := hv.frame hpre (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) hk
      (fun _ _ _ _ h => (not_inLim_nil h).elim) fun a ha => (not_inLim_nil ha).elim
    obtain ⟨σ, hrt, hl, hnb, hr, hlen, hle, hcap, h0, h8⟩ := hv'
    have hlt26 : (g 26).toNat < (g 27).toNat := by
      have : (g 26).toNat ≠ (g 27).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
      omega
    have e32 : gOf σT (l2.envAt k g st.data) 32 = g 25 + BitVec.ofNat 64 (16 * (g 26).toNat) := by
      show BinOp.apply .add .W64 (g 25) (BinOp.apply .shl .W64 (g 26) (BitVec.ofNat 64 4)) = _
      rw [add64, shl4, shl4_eq]
    have hslot := (hnb.sub (o := 16 * (g 26).toNat) (n' := 16) (by omega) (by decide))
    rw [← e32] at hslot
    refine .done _ (.inr (.inl ⟨_, hA.next (B := t) hm hpc (σ := σT) (p := 2) (lim := [])
      (by decide +kernel)
      (fresh_blk (B := t) (g' := gOf σT (l2.envAt k g st.data)) hpre hS hA rfl rfl rfl rfl rfl
        (by decide) (by decide) rfl hslot)
      (fun q hq => ?_) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr)
      ⟨(df_leaf hm).trans hdf, j, hj, ⟨hpos.1, hg20⟩,
        ⟨σ, hrt, hl, hnb, hr, hlen, hle, hcap, h0, h8⟩, hlt26, ?_, e32⟩, by rw [jOf_eq hpre hj hg20, jOf_eq hpre hj.le hpos.2]⟩))
    · simp only [t, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 (g 25) (BinOp.apply .shl .W64 (g 26) (BitVec.ofNat 64 4)) =
        (t.envAt k (gOf σT (l2.envAt k g st.data)) st'.data).base 2 + BitVec.ofInt 64 0
      rw [Env.base_eq (env := t.envAt k (gOf σT (l2.envAt k g st.data)) st'.data)
        (b := gOf σT (l2.envAt k g st.data) 32) (n := 16) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl
    · show ProverAsm.Model.Gkr.coarsen (ones.take (j + 1)) 1 = ProverAsm.Model.Gkr.coarsen (ones.take j) 1 ++
        [((ceil2.eval (l2.envAt k g st.data)).toNat, (floor2.eval (l2.envAt k g st.data)).toNat)]
      rw [hstep, hceil, hfloor]; simp [hlt]
  · -- the `Vec` full: `do_reserve_and_handle`
    have hc1 : (SBool.cmp .ult .W64 ceil2 floor2).eval (l2.envAt k g st.data) = true := by
      have := hc.2.1
      simp only [SBool.eval, Bool.not_eq_false'] at this
      exact this
    rw [htest] at hc1
    have hlt : (ones[j].1 + 1) / 2 < ones[j].2 / 2 := by simpa using hc1
    have heq : g 26 = g 27 := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64, envAt_vars] using this
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 96)]) (by decide +kernel)
    have hv1 := hv.frame hpre hso1 hk1 (got_not_fr hpre hS hA rfl rfl (by decide)) fun a ha => wr_of_fr hpre hS hA rfl rfl (by decide) ha
    obtain ⟨σ, hrt, hl, hnb, hr, hlen, hle, hcap, h0, h8⟩ := hv1
    have hb0 : (l2.envAt k g st.data).regions[0]? = some (g 17, 104) := rfl
    have hg17 : (g 17).toNat = (rspOf m0).toNat - 96 := by rw [h17, h96]
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 96 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (l2.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0, h17]; exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 16 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 16) rfl]; exact eval_ptr hb0 16
    have hrdin : (g 17 + BitVec.ofNat 64 16).toNat = (rspOf m0).toNat - 80 := by
      rw [toNat_add_ofNat _ _ (by omega), hg17]; omega
    have hrsi : reg st1.data .rsi = g 26 := hm.regs .rsi (.var 26) rfl
    have hrdx : reg st1.data .rdx = BitVec.ofNat 64 1 := hm.regs .rdx (.lit 1) rfl
    have hrcx : reg st1.data .rcx = BitVec.ofNat 64 8 := hm.regs .rcx (.lit 8) rfl
    have hr8 : reg st1.data .r8 = BitVec.ofNat 64 16 := hm.regs .r8 (.lit 16) rfl
    have w27 := usize_known hA.m hm hb0 (off := 16) (v := .var 27) (by decide)
      (List.mem_of_getElem? (i := 7) rfl) (by decide +kernel)
    have w25 := usize_known hA.m hm hb0 (off := 24) (v := .var 25) (by decide)
      (List.mem_of_getElem? (i := 8) rfl) (by decide +kernel)
    have hscr : ∀ {x : BitVec 64}, scratch st1.data Sr x → scratchRet st1.data Sr x := fun {x} hx => by
      unfold scratch InRange at hx; unfold scratchRet InRange; omega
    -- a byte of the function's at the entry outside the callee's stack
    have hE : ∀ {x : BitVec 64}, ((rspOf m0).toNat - 96 ≤ x.toNat ∧ x.toNat < (rspOf m0).toNat + 8) ∨
        Mine σ0 S m0 x → (m0.dmem.get? x).isSome ∧ ¬σ0.own x ∧ ¬scratch st1.data Sr x := by
      intro x hx
      rcases hx with ⟨h1, h2⟩ | hx
      · obtain ⟨hm', ho, -⟩ := frame_ok hpre hS h1 h2
        refine ⟨hm', ho, fun hs => ?_⟩
        unfold scratch at hs
        rw [hrsp] at hs
        have h3 : (rspOf m0 - BitVec.ofNat 64 96 - BitVec.ofNat 64 Sr).toNat =
            (rspOf m0).toNat - 96 - Sr := by rw [toNat_sub_ofNat (by omega), h96]
        rw [inRange_iff (by omega), h3] at hs
        omega
      · exact ⟨hx.1, hx.2.1, fun hs => hx.2.2 (callee_stack hpre hSr hrsp (hscr hs)).1⟩
<<<<<<< HEAD
    -- the `Vec`'s block, of positive capacity, is apart from the stack's bytes
    have hcap0 : g 27 ≠ 0 := fun h => by
      have := h8.2
      rw [h] at this
      exact absurd this (by decide)
    have hblk16 : ({ cap := g 27, ptr := g 25 } : VecHdr).block 16 = [(g 25, 16 * (g 27).toNat)] := by
      unfold VecHdr.block
      exact ite_eq_right hcap0
    have hnwB := hnb.2.1
    have hapS : ∀ {q : BitVec 64} {n : Nat}, 0 < n →
        (∀ i < n, scratchRet m0 S (q + BitVec.ofNat 64 i)) → Apart (g 25) (16 * (g 27).toNat) q n :=
      fun {q n} hn hst => by
        refine Classical.byContradiction fun hap => ?_
        obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by have := h8.2; omega) hn hap
        obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
        obtain ⟨i', hi', he⟩ := addr_of_range h3 h4
        have hs := hst i' hi'
        rw [← he] at hs
        obtain ⟨hm', ho⟩ := stack_ok hpre hs
        rcases (hnb.2.2 i hi).1 with h | h
        · exact ho h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
    have e1 : (rspOf m0 - BitVec.ofNat 64 96 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 96 - Sr := by
      rw [toNat_sub_ofNat (by rw [h96]; omega), h96]
    have aR : Apart (g 25) (16 * (g 27).toNat) (g 17 + BitVec.ofNat 64 16) 16 :=
      hapS (by decide) fun i hi => frame_stack hpre hS
        (by rw [toNat_add_ofNat _ _ (by rw [hrdin]; omega), hrdin]; omega)
        (by rw [toNat_add_ofNat _ _ (by rw [hrdin]; omega), hrdin]; omega)
    have aSt : Apart (g 25) (16 * (g 27).toNat) (rspOf m0 - BitVec.ofNat 64 96 - BitVec.ofNat 64 Sr)
        (Sr + 8) :=
      hapS (by omega) fun i hi => (callee_stack hpre hSr hrsp (by
        unfold scratchRet InRange
        rw [hrsp, add_ofNat_sub]
        omega)).1
    have hPre : ReservePreFor 16 8 true rt Sr σ ⟨g 27, g 25⟩ st1.data := by
      refine ⟨(df_leaf hm).trans hdf, callee_rtPre hpre hSr hrsp hk0 hrt, ⟨?_, ?_⟩, ?_, ?_,
        fun _ => ⟨by rw [hrcx]; rfl, by rw [hr8]; rfl⟩, ?_, ?_, ?_⟩
      · show WordAt st1.data.dmem (reg st1.data .rdi) 8 (g 27).toNat
        rw [hrdi]; exact wordAt_of_usizeAt w27
      · show WordAt st1.data.dmem (reg st1.data .rdi + 8#64) 8 (g 25).toNat
        rw [hrdi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
        exact wordAt_of_usizeAt w25
      · show (reg st1.data .rsi).toNat ≤ (g 27).toNat
        rw [hrsi, heq]
      · show BlocksLive σ st1.data.dmem (VecHdr.block ⟨g 27, g 25⟩ 16)
        rw [hblk16]
        intro b hb
        rw [List.mem_singleton] at hb
        subst hb
        exact ⟨by rw [hl]; exact List.mem_cons_self, hnb.1, hnwB⟩
      · show ProverAsm.Statement.TranscriptTier.Disjoint
          ((reg st1.data .rdi, 16) :: stackRegion st1.data Sr :: VecHdr.block ⟨g 27, g 25⟩ 16)
        rw [hblk16, hrdi]
        unfold stackRegion
        rw [hrsp]
        refine ⟨fun r hr => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · unfold NoWrap; rw [hrdin]; omega
          · unfold NoWrap; rw [e1]; omega
          · exact hnwB
        · refine List.Pairwise.cons (fun r hr => ?_) (List.Pairwise.cons (fun r hr => ?_) (List.pairwise_singleton _ _))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · unfold Apart; dsimp only; rw [hrdin, e1]; omega
            · unfold Apart at aR ⊢; dsimp only at aR ⊢; omega
          · rw [List.mem_singleton] at hr
            subst hr
            unfold Apart at aSt ⊢; dsimp only at aSt ⊢; omega
      · rintro x ⟨r, hr, hin⟩
        rw [List.mem_singleton] at hr
||||||| merged common ancestors
    have hmine1 : ∀ {x : BitVec 64}, Mine σ0 S m0 x → st1.data.dmem.get? x = m0.dmem.get? x := by
      intro x hx
      rw [hso1 x fun ⟨q, hq, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_singleton] at hq
        subst hq
        rw [hb0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at h1 h2
        rw [hg17] at h1 h2
        exact hx.2.2 (frame_stack hpre hS (by omega) (by omega))]
      exact mine_kept hpre hS hA (by decide +kernel) hx
    obtain ⟨-, -, -, -, -, -, hgot, -⟩ := pre_parts hpre
    have hPre : LayoutOf.ReservePre rt Sr σ (g 27).toNat (g 25) st1.data := by
      refine ⟨callee_rtPre hpre hSr hrsp hk0 hrt, by rw [hrdi]; exact w27,
        by rw [hrdi, off, addr_add]; exact w25, ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩,
        by rw [hrsi, heq], by rw [hrcx]; rfl, by rw [hr8]; decide, by rw [hr8]; decide,
        fun _ => ?_,
        ⟨⟨fun l hl' => ?_, hgot.2⟩, fun l hl' i hi => mine_not_own hrt (got_mine hpre hl' hi)⟩,
        (df_leaf hm).trans hdf⟩
      · simp only [List.mem_singleton] at hr
=======
    have hPre : LayoutOf.ReservePre rt Sr σ (g 27).toNat (g 25) st1.data := by
      refine ⟨callee_rtPre hpre hSr hrsp hk0 hrt, by rw [hrdi]; exact w27,
        by rw [hrdi, off, addr_add]; exact w25, ⟨fun r hr => ?_, List.pairwise_singleton _ _⟩,
        by rw [hrsi, heq], by rw [hrcx]; rfl, by rw [hr8]; decide, by rw [hr8]; decide,
        fun _ => ?_, (df_leaf hm).trans hdf⟩
      · simp only [List.mem_singleton] at hr
>>>>>>> cody/prover-fv/a-merkle-int
        subst hr
<<<<<<< HEAD
        simp only at hin
        rw [hrdi, inRange_iff (by rw [hrdin]; omega), hrdin] at hin
        exact frame_not_own hpre hS hrt (by omega) (by omega)
      · intro l hl i hi hin
        rw [hrdi, inRange_iff (by rw [hrdin]; omega), hrdin] at hin
        exact (got_mine hpre hl hi).1.2.2 (frame_stack hpre hS (by omega) (by omega))
    have hG : (fun x => InRange (reg st1.data .rdi) 16 x ∨
        ProverAsm.Statement.TranscriptTier.InRegions (VecHdr.block ⟨g 27, g 25⟩ 16) x) =
        fun x => InRange (g 17 + BitVec.ofNat 64 16) 16 x ∨ InRange (g 25) (16 * (g 27).toNat) x := by
      funext x
      rw [hrdi, hblk16]
      simp [ProverAsm.Statement.TranscriptTier.InRegions]
    refine Eventually.mono (At2.callS hA hm hpc (hres σ ⟨g 27, g 25⟩) hPre rfl
||||||| merged common ancestors
        refine ⟨⟨by unfold NoWrap; rw [hrdi, hrdin]; omega, by
          unfold Apart; rw [hrdi, hrdin, hrsp, rsp_sub (by rw [h96]; omega), h96]; omega⟩,
          fun i hi => ?_⟩
        have hx : (off (reg st1.data .rdi) i).toNat = (rspOf m0).toNat - 80 + i := by
          rw [off, hrdi, toNat_add_ofNat _ _ (by rw [hrdin]; omega), hrdin]
        exact frame_not_own hpre hS hrt (by rw [hx]; omega) (by rw [hx]; omega)
      · show (g 25, (g 27).toNat * (reg st1.data .r8).toNat) ∈ σ.live
        rw [hr8, hl, show (BitVec.ofNat 64 16).toNat = 16 from rfl, Nat.mul_comm]
        exact List.mem_cons_self
      · obtain ⟨hby, hnw, hap, -⟩ := hgot.1 l hl'
        unfold Apart at hap
        rw [rsp_sub hS0] at hap
        refine ⟨fun i hi => ?_, hnw, ?_, fun a ha => ?_⟩
        · have hi8 : i < 8 := by simpa only [Int.toBytes_length] using hi
          rw [hmine1 (got_mine hpre hl' hi8)]
          exact hby i hi
        · unfold Apart; rw [hrsp, rsp_sub (by rw [h96]; omega), h96]; omega
        · simp only [List.mem_singleton] at ha
          subst ha
          unfold Apart; dsimp only; rw [hrdi, hrdin]; omega
    refine Eventually.mono (At2.callS hA hm hpc (hres σ (g 27).toNat (g 25)) hPre rfl
=======
        refine ⟨⟨by unfold NoWrap; rw [hrdi, hrdin]; omega, by
          unfold Apart; rw [hrdi, hrdin, hrsp, rsp_sub (by rw [h96]; omega), h96]; omega⟩,
          fun i hi => ?_, ?_⟩
        · have hx : (off (reg st1.data .rdi) i).toNat = (rspOf m0).toNat - 80 + i := by
            rw [off, hrdi, toNat_add_ofNat _ _ (by rw [hrdin]; omega), hrdin]
          exact frame_not_own hpre hS hrt (by rw [hx]; omega) (by rw [hx]; omega)
        · intro l hl' i hi hin
          rw [hrdi, inRange_iff (by rw [hrdin]; omega), hrdin] at hin
          exact (pre_rt hpre).2.2.2.2.2 l hl' i hi (frame_stack hpre hS (by omega) (by omega))
      · show (g 25, (g 27).toNat * (reg st1.data .r8).toNat) ∈ σ.live
        rw [hr8, hl, show (BitVec.ofNat 64 16).toNat = 16 from rfl, Nat.mul_comm]
        exact List.mem_cons_self
    refine Eventually.mono (At2.callS hA hm hpc (hres σ (g 27).toNat (g 25)) hPre rfl
>>>>>>> cody/prover-fv/a-merkle-int
      (σ := σR) (res := []) (resM := [(0, 16, 30), (0, 24, 31)]) (p := 2) (lim := [(0, 0, 96)])
      (clim := [(0, 16, 32)]) (cp := [])
      (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRange (g 25) (16 * (g 27).toNat) a ∨
        (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h => h.elim (fun h => .inr (.inr (.inl ⟨_, h, by rw [jOf_eq hpre hj hg20, jOf_eq hpre hj.le hpos.2]⟩)))
        fun h => .inr (.inr (.inr h))
    intro st2 ⟨σ', h', hpost, hraw, hroom, hcap', hp8', hbl', hby, hlive, hmv, hno, _, hdf2⟩
    rw [hG] at hpost
    rw [hrdi] at hraw hno
    rw [hrsi, hrdx] at hroom
    rw [hrsi] at hby
    simp only [show (BitVec.ofNat 64 1).toNat = 1 from rfl] at hroom
    dsimp only at hby
    have hcapn : h'.cap.toNat < 2 ^ 64 := h'.cap.isLt
    have hc' : UsizeAt st2.data.dmem (g 17 + BitVec.ofNat 64 16) h'.cap.toNat :=
      usizeAt_of_wordAt hraw.1 hcapn
    have hp' : UsizeAt st2.data.dmem (off (g 17 + BitVec.ofNat 64 16) 8) h'.ptr.toNat :=
      usizeAt_of_wordAt hraw.2 h'.ptr.isLt
    have hcap0' : h'.cap ≠ 0 := fun h => by rw [h] at hroom; simp at hroom
    have hblk' : h'.block 16 = [(h'.ptr, 16 * h'.cap.toNat)] := by
      unfold VecHdr.block
      exact ite_eq_right hcap0'
    rw [hblk', hblk16] at hlive
    rw [hblk', hblk16] at hmv
    rw [hblk'] at hbl'
    have hlive' : σ'.live = (h'.ptr, 16 * h'.cap.toNat) :: σ.live.erase (g 25, 16 * (g 27).toNat) := by
      rw [hlive]; rfl
    have hmem' : (h'.ptr, 16 * h'.cap.toNat) ∈ σ'.live := (hbl' _ (List.mem_singleton_self _)).1
    have hp0' : h'.ptr ≠ 0 := (hpost.2.2.1.2.2 _ hmem').2.2.1
    have hH : Handed Sr σ σ' (ProverAsm.Statement.TranscriptTier.InRegions [(g 25, 16 * (g 27).toNat)])
        st1.data st2.data h'.ptr
        (16 * h'.cap.toNat) := by
      rcases hmv with he | hH
      · have := congrArg (fun l => (l.head?.map Prod.snd)) he
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at this
        rw [heq] at hroom
        omega
      · exact hH _ (List.mem_singleton_self _)
    have hblk : ∀ {x : BitVec 64}, InRange (g 25) (16 * (g 27).toNat) x →
        ∃ i < 16 * (g 27).toNat, x = g 25 + BitVec.ofNat 64 i := fun {x} hx => by
      have hnw := hnb.2.1
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hx
      exact addr_of_range hx.1 hx.2
    have hreg1 : ∀ {x : BitVec 64}, ProverAsm.Statement.TranscriptTier.InRegions [(g 25, 16 * (g 27).toNat)] x →
        InRange (g 25) (16 * (g 27).toNat) x := fun {x} h => by
      obtain ⟨r, hr, hx⟩ := h
      rw [List.mem_singleton] at hr
      subst hr
      exact hx
    refine ⟨⟨hpost.2.2.2.1.mono fun a h => ?_, fun a h => ?_, fun r b n hr i hi h => ?_,
        hpost.1.2, hpost.1.1⟩,
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] [(0, 16, 30), (0, 24, 31)])
        (gC_gok _ _ _ _ _) (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
    · -- the callee's writes
      rcases h with h | h | (h | h) | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr (.inl h)))
      · refine .inl ⟨(0, 16, 32), List.mem_singleton_self _, g 17, 104, hb0, ?_, ?_⟩ <;>
        · rw [inRange_iff (by rw [hrdin]; omega), hrdin] at h
          dsimp only
          rw [hg17]
          omega
      · exact .inr (.inl (.inr (.inr (.inl h))))
      · exact .inr (.inl (.inr (.inr (.inr h))))
    · -- the callee's footprint is outer memory or was not data memory
      rcases h with h | h | h | h
      · exact (hrt.2.2.2 a h).elim (fun h => .inl (.inl h)) .inr
      · exact .inl (callee_out hpre hSr hrsp h)
      · obtain ⟨i, hi, rfl⟩ := hblk h
        exact (hnb.2.2 i hi).1.elim (fun h => .inl (.inl h)) .inr
      · exact .inr (unm_of_kept hk0 h)
    · -- and misses `l2`'s regions
      have hnw := hA.wf.noWrap r b n hr
      obtain ⟨hm', ho, hs⟩ := hE (x := b + BitVec.ofNat 64 i) (by
        rcases l2_regions hpre hS hA hr with ⟨rfl, rfl⟩ | hmine
        · refine .inl ?_
          rw [toNat_add_ofNat _ _ (by omega), h96]
          omega
        · exact .inr (hmine i hi))
      rcases h with h | h | h | h
      · exact (hrt.2.2.2 _ h).elim ho fun hu => by
          unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm'; cases hm'
      · exact hs h
      · obtain ⟨i', hi', he⟩ := hblk h
        rw [he] at hm' ho
        rcases (hnb.2.2 i' hi').1 with h | h
        · exact ho h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
      · have := hk0 _ hm'
        rw [Option.isNone_iff_eq_none.mp h] at this; cases this
    · -- after the call
      have hw30 : gC σR [] [(0, 16, 30), (0, 24, 31)] (l2.envAt k g st.data) st2.data 30 =
          BitVec.ofNat 64 h'.cap.toNat := by
        show word st2.data.dmem ((l2.envAt k g st.data).base 0 + BitVec.ofNat 64 16) = _
        rw [Env.base_eq hb0]; exact word_of_usizeAt hc'
      have hw31 : gC σR [] [(0, 16, 30), (0, 24, 31)] (l2.envAt k g st.data) st2.data 31 = h'.ptr := by
        show word st2.data.dmem ((l2.envAt k g st.data).base 0 + BitVec.ofNat 64 24) = _
        rw [Env.base_eq hb0, ← addr_add (o := 16) (i := 8)]
        rw [word_of_usizeAt hp']; simp
      have h30n : (BitVec.ofNat 64 h'.cap.toNat).toNat = h'.cap.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapn]
      have e26 : gC σR [] [(0, 16, 30), (0, 24, 31)] (l2.envAt k g st.data) st2.data 26 = g 26 := rfl
      have hold : ∀ {x : BitVec 64}, InRange (g 25) (16 * (g 27).toNat) x → σ0.own x ∨ Unm m0 x :=
        fun {x} hx => by obtain ⟨i, hi, rfl⟩ := hblk hx; exact (hnb.2.2 i hi).1
      refine ⟨hdf2, j, hj, ⟨hpos.1, hg20⟩,
<<<<<<< HEAD
        ⟨σ', ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a h => ?_⟩, ?_, ?_, ?_, hlen, ?_, ?_,
          ?_, ?_, ?_⟩, ?_, ?_⟩
      · rcases hpost.2.2.2.2.1 a h with h' | h' | h' | h'
        · exact hrt.2.2 a h'
||||||| merged common ancestors
        ⟨σ', ⟨hpost.2.1, hpost.2.2.1, fun a h => ?_⟩, ?_, ?_, ?_, hlen, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rcases hpost.2.2.2.2 a h with h' | h' | h' | h'
        · exact hrt.2.2 a h'
=======
        ⟨σ', ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a h => ?_⟩, ?_, ?_, ?_, hlen, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rcases hpost.2.2.2.2.1 a h with h' | h' | h' | h'
        · exact hrt.2.2.2 a h'
>>>>>>> cody/prover-fv/a-merkle-int
        · exact .inr (unm_of_kept hk0 h')
        · exact absurd h (hno a ⟨_, List.mem_singleton_self _, h'⟩)
        · exact hold h'
      · rw [hw30, hw31, h30n, hlive', hl, List.erase_cons_head]
      · rw [hw30, hw31, h30n]
        refine ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
        rcases (hH.2.2 i hi).1 with h | h | h
        · exact hrt.2.2.2 _ h
        · exact .inr (unm_of_kept hk0 h)
        · exact hold (hreg1 h)
      · rw [hw31]
        have hnw := hH.2.1
        refine RangesAt.move hr (by unfold NoWrap at hnw ⊢; rw [hlen]; omega) fun i hi => ?_
        rw [hlen] at hi
        have hb' := hby i (by simp [NativeRustcX64.bytesOf]; omega)
        rw [hb']
        simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hnb.1 i (by omega))
        rw [hy]; rfl
      · rw [hw30, h30n, e26]; omega
      · rw [hw30, h30n]; exact hcap'
      · rw [hw31]; exact hp0'
      · rw [hw31]; exact hp8'
      · rw [hw30, h30n]; omega
      · rw [hw30, h30n, e26]; omega
      · show ProverAsm.Model.Gkr.coarsen (ones.take (j + 1)) 1 = ProverAsm.Model.Gkr.coarsen (ones.take j) 1 ++
          [((ceil2.eval (l2.envAt k g st.data)).toNat, (floor2.eval (l2.envAt k g st.data)).toNat)]
        rw [hstep, hceil, hfloor]; simp [hlt]

end

end

end ProverAsm.Bus.X64.Coarsen
