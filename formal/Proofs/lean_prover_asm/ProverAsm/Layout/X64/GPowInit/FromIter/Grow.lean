module

public import ProverAsm.Layout.X64.GPowInit.FromIter.Loop
public import ProverAsm.Runtime.X64.Reserve

/-!
# `spec_from_iter`: the slot, the `Vec` grown

At `h` (`h_step`): with room in the `Vec`, the slot after its terms (`t`); else `isa`'s `do_reserve_and_handle`
(`RawVec.ReserveSpecFor`, `reserve_isa_spec`), whose return is `rv`, and from there (`rv_step`) the slot in the new
block.
-/

namespace ProverAsm.Layout.X64.GPowInit.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout.GPowInit ProverX64V3Clmul.Isa.FieldKFromIter
open ProverAsm.Bus.X64 (RtAt NewBlk)
open ProverAsm.Commit.X64 (unm_of_kept)
open ProverAsm.Bus.X64.Coarsen (Out Hp Mine Base base17 usize_leaf)
open ProverAsm.Statement.TranscriptTier (VecHdr BlocksLive stackRegion)
open ProverAsm.Statement.RawVec
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec)
open ProverAsm.Runtime.X64.Reserve (isaReserveSym)

set_option Elab.async false

@[expose] public section

sym_walk wH := run code (jumpTable code) cuts h.i h.S

sym_walk wRv := run code (jumpTable code) cuts rv.i rv.S

/-- RDX at `do_reserve_and_handle`'s call: the `Take`'s size hint, `1` for the last term and else `2`. -/
def rdxH : Sym :=
  .bin .add .W64 (.bin .merge .W8 (.lit 0) (.ite (SBool.cmp .eq .W64
    (.bin .add .W64 (.lit 3) (.bin .add .W64 (.var 34) (.var 33))) (.lit 2)).not (.lit 1) (.lit 0))) (.lit 1)

theorem rdxH_eq : wH.S1.reg .rdx = some rdxH := by decide +kernel

theorem rdxH_pos [Kraken.Labels] (env : Env) : 1 ≤ (rdxH.eval env).toNat := by
  simp only [rdxH, Sym.eval]
  split <;> decide

theorem mul8 (x : BitVec 64) : BinOp.apply .mul .W64 x (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, BitVec.toNat_mul, Nat.mul_comm]

/-- The slot after `i` terms, from the pointer (ghost `p`) and the length (33). -/
def slotOf (p : Nat) : Sym := .bin .add .W64 (.var p) (.bin .mul .W64 (.var 33) (.lit 8))

/-- The edge from `h` to `t`: the slot. -/
def σHT : List (Nat × Sym) := [(39, slotOf 35)]

/-- The edge from `rv` to `t`: the new capacity and pointer, the slot. -/
def σRT : List (Nat × Sym) := [(35, .var 38), (36, .var 37), (39, slotOf 38)]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {x s : K} {ps : BitVec 64} {n : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **The slot as `t`'s born region**, in the `Vec`'s block after its `i` terms, `i` below the capacity. -/
theorem fresh_slot (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) A P g st)
    (h0 : A.rs[0]? = some (17, 104)) (h1 : A.rs[1]? = some (5, 24)) (h2 : A.rs[2]? = some (19, 8))
    (h19 : g 19 = ps) {g' : Nat → BitVec 64} (e17 : g' 17 = g 17) (e5 : g' 5 = g 5) (e19 : g' 19 = g 19)
    {σ : RtState} {d : MachineData} {b : BitVec 64} {cap i : Nat} (hnb : NewBlk σ0 m0 σ d b (8 * cap))
    (hi : i < cap) (e39 : g' 39 = b + BitVec.ofNat 64 (8 * i)) : Fresh2 m0 d (Out σ0 S m0) t g' 3 := by
  have hB := hpre.base
  have hslot := hnb.sub (o := 8 * i) (n' := 8) (by omega) (by decide)
  rw [← e39] at hslot
  refine ProverAsm.Bus.X64.Coarsen.fresh_newBlk (B := t) rfl (by decide) (by decide) rfl hslot
    fun r2 hr2 b2 n2 hb2 => ?_
  have hb2' : (A.regions g)[r2]? = some (b2, n2) := by
    rw [Cut.regions_get] at hb2 ⊢
    match r2, hr2 with
    | 0, _ => rw [h0]; simpa [t, rs3, e17] using hb2
    | 1, _ => rw [h1]; simpa [t, rs3, e5] using hb2
    | 2, _ => rw [h2]; simpa [t, rs3, e19] using hb2
  refine ⟨?_, fun j hj => ent_of hB hS (rs3_ok hpre hS hA h0 h1 h2 h19 hr2 hb2' j hj)⟩
  rw [Cut.regions_get] at hb2'
  match r2, hr2 with
  | 0, _ => rw [h0] at hb2'; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2'; omega
  | 1, _ => rw [h1] at hb2'; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2'; omega
  | 2, _ => rw [h2] at hb2'; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2'; omega

/-- The slot's address. -/
theorem eval_slot {env : Env} {p : Nat} : (slotOf p).eval env = env.vars p + BitVec.ofNat 64 (8 * (env.vars 33).toNat) := by
  show BinOp.apply .add .W64 (env.vars p) (BinOp.apply .mul .W64 (env.vars 33) (BitVec.ofNat 64 8)) = _
  rw [ProverAsm.Bus.X64.Coarsen.add64, mul8]

/-- The slot as `t`'s alias: its address is region 3's base. -/
theorem slot_alias {g' : Nat → BitVec 64} {d : MachineData}
    (e39 : g' 39 = g' 35 + BitVec.ofNat 64 (8 * (g' 33).toNat)) :
    ∀ q ∈ t.aliases, q.1.eval (t.envAt k g' d) = (t.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [t, List.mem_singleton] at hq
  subst hq
  show (slotOf 35).eval (t.envAt k g' d) = _
  rw [eval_slot, Env.base_eq (env := t.envAt k g' d) (b := g' 39) (n := 8) rfl,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e39]
  rfl

/-- **At `h`**: room left goes to `t`, the slot after the terms; a full `Vec` grows through `isa`'s
`do_reserve_and_handle`, whose return is `rv`. -/
theorem h_step (hp : Placed code k) (hres : ReserveSpecFor isaReserveSym 8 8 true rt Sr) (hSr : Sr + 96 ≤ S)
    (hpre : FromIterPre rt S σ0 x s ps n m0)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) h (PH rt σ0 x s ps n m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) t (PT rt σ0 x s ps n m0) g' st' ∧
        (g' 33).toNat = (g 33).toNat) ∨
      (∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) rv (PRv rt σ0 x s ps n m0) g' st' ∧
        (g' 33).toNat = (g 33).toNat) ∨ AtStop st') st := by
  have hS : 96 ≤ S := by omega
  have hB := hpre.base
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  have h96 := toNat_sub_ofNat (x := rspOf m0) (n := 96) (by omega)
  obtain ⟨hh, hdf, hinp, hlp, hv⟩ := hA.p
  have h17 := base17 hA
  have hb0 : (h.envAt k g st.data).regions[0]? = some (g 17, 104) := rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wH ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- room in the `Vec`: the slot after its terms
    have hne : g 33 ≠ g 36 := by
      have := hc.1
      simp [SBool.eval, Sym.eval, ProverAsm.Bus.X64.Coarsen.eq64] at this
      exact this
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    obtain ⟨σ, hrt, hl, hnb, hks, hle, hcap, hpos⟩ :=
      hv.frame hB (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) hk
        fun a ha => (not_inLim_nil ha).elim
    have hlt : (g 33).toNat < (g 36).toNat := by
      have : (g 33).toNat ≠ (g 36).toNat := fun he => hne (BitVec.eq_of_toNat_eq he)
      omega
    have e39 : gOf σHT (h.envAt k g st.data) 39 = g 35 + BitVec.ofNat 64 (8 * (g 33).toNat) := by
      show (slotOf 35).eval (h.envAt k g st.data) = _
      rw [eval_slot]; rfl
    refine .done _ (.inl ⟨_, hA.next (B := t) hm hpc (σ := σHT) (p := 3) (lim := []) (by decide +kernel)
      (fresh_slot (g' := gOf σHT (h.envAt k g st.data)) hpre hS hA rfl rfl rfl hinp.1 rfl rfl rfl hnb hlt e39)
      (slot_alias e39) (fun q hq => by cases hq)
      (fun a ha => ha.elim (fun ha => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) ha)) .inr)
      ⟨hh.trans (hole_walk hm hA.wf rfl), (hm.df).trans hdf, ⟨hinp.1, hinp.2.1, hinp.2.2⟩, hlp,
        ⟨σ, hrt, hl, hnb, hks, hle, hcap, hpos⟩, hlt, e39⟩, rfl⟩)
  · -- the `Vec` full: `do_reserve_and_handle`
    have heq : g 33 = g 36 := by
      have := hc.1
      simp [SBool.eval, Sym.eval, ProverAsm.Bus.X64.Coarsen.eq64] at this
      exact this
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
    obtain ⟨σ, hrt, hl, hnb, hks, hle, hcap, hpos⟩ :=
      hv.frame hB (hm.sameOutside_within hA.wf (lim := [(0, 0, 96)]) (by decide +kernel)) hk1
        fun a ha => ProverAsm.Bus.X64.Coarsen.wr_of_fr hB hS hA rfl rfl (by decide) ha
    have hg17 : (g 17).toNat = (rspOf m0).toNat - 96 := by rw [h17, h96]
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 96 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (h.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0, h17]; exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = g 17 + BitVec.ofNat 64 8 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 0 8) rfl]; exact eval_ptr hb0 8
    have hrdin : (g 17 + BitVec.ofNat 64 8).toNat = (rspOf m0).toNat - 88 := by
      rw [toNat_add_ofNat _ _ (by omega), hg17]; omega
    have hrsi : reg st1.data .rsi = g 33 := hm.regs .rsi (.var 33) rfl
    have hrdx : 1 ≤ (reg st1.data .rdx).toNat := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx rdxH rdxH_eq]
      exact rdxH_pos _
    have hrcx : reg st1.data .rcx = BitVec.ofNat 64 8 := hm.regs .rcx (.lit 8) rfl
    have hr8 : reg st1.data .r8 = BitVec.ofNat 64 8 := hm.regs .r8 (.lit 8) rfl
    have w36 := ProverAsm.Bus.X64.Coarsen.usize_known hA.m hm hb0 (off := 8) (v := .var 36) (by decide)
      (List.mem_of_getElem? (i := 9) rfl) (by decide +kernel)
    have w35 := ProverAsm.Bus.X64.Coarsen.usize_known hA.m hm hb0 (off := 16) (v := .var 35) (by decide)
      (List.mem_of_getElem? (i := 10) rfl) (by decide +kernel)
    have hcap0 : g 36 ≠ 0 := fun he => by rw [he] at hpos; exact absurd hpos (by decide)
    have hblk8 : ({ cap := g 36, ptr := g 35 } : VecHdr).block 8 = [(g 35, 8 * (g 36).toNat)] := by
      unfold VecHdr.block
      exact ite_eq_right hcap0
    have hnwB := hnb.2.1
    unfold NoWrap at hnwB
    -- the `Vec`'s block is apart from the stack's bytes
    have hapS : ∀ {q : BitVec 64} {nq : Nat}, 0 < nq →
        (∀ i < nq, scratchRet m0 S (q + BitVec.ofNat 64 i)) → Apart (g 35) (8 * (g 36).toNat) q nq :=
      fun {q nq} hn hst => by
        refine Classical.byContradiction fun hap => ?_
        obtain ⟨a, ⟨ha1, ha2⟩, ha3, ha4⟩ := common_of_not_apart (by omega) hn hap
        obtain ⟨i, hi, rfl⟩ := addr_of_range ha1 ha2
        obtain ⟨i', hi', he⟩ := addr_of_range ha3 ha4
        have hs := hst i' hi'
        rw [← he] at hs
        obtain ⟨hm', ho⟩ := ProverAsm.Bus.X64.Coarsen.stack_ok hB hs
        rcases (hnb.2.2 i hi).1 with hx | hx
        · exact ho hx
        · unfold Unm at hx; rw [Option.isNone_iff_eq_none.mp hx] at hm'; cases hm'
    have e1 : (rspOf m0 - BitVec.ofNat 64 96 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 96 - Sr := by
      rw [toNat_sub_ofNat (by rw [h96]; omega), h96]
    have aR : Apart (g 35) (8 * (g 36).toNat) (g 17 + BitVec.ofNat 64 8) 16 :=
      hapS (by decide) fun i hi => ProverAsm.Bus.X64.Coarsen.frame_stack hB hS
        (by rw [toNat_add_ofNat _ _ (by rw [hrdin]; omega), hrdin]; omega)
        (by rw [toNat_add_ofNat _ _ (by rw [hrdin]; omega), hrdin]; omega)
    have aSt : Apart (g 35) (8 * (g 36).toNat) (rspOf m0 - BitVec.ofNat 64 96 - BitVec.ofNat 64 Sr) (Sr + 8) :=
      hapS (by omega) fun i hi => (ProverAsm.Bus.X64.Coarsen.callee_stack hB hSr hrsp (by
        unfold scratchRet InRange
        rw [hrsp, ProverAsm.Commit.X64.add_ofNat_sub]
        omega)).1
    have hPre : ReservePreFor 8 8 true rt Sr σ ⟨g 36, g 35⟩ st1.data := by
      refine ⟨(hm.df).trans hdf, ProverAsm.Bus.X64.Coarsen.callee_rtPre hB hSr hrsp hk0 hrt, ⟨?_, ?_⟩, ?_, ?_,
        fun _ => ⟨by rw [hrcx]; rfl, by rw [hr8]; rfl⟩, ?_, ?_, ?_⟩
      · show WordAt st1.data.dmem (reg st1.data .rdi) 8 (g 36).toNat
        rw [hrdi]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt w36
      · show WordAt st1.data.dmem (reg st1.data .rdi + 8#64) 8 (g 35).toNat
        rw [hrdi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
        exact ProverAsm.Bus.X64.wordAt_of_usizeAt w35
      · show (reg st1.data .rsi).toNat ≤ (g 36).toNat
        rw [hrsi, heq]
      · show BlocksLive σ st1.data.dmem (VecHdr.block ⟨g 36, g 35⟩ 8)
        rw [hblk8]
        intro b hb
        rw [List.mem_singleton] at hb
        subst hb
        exact ⟨by rw [hl]; exact List.mem_cons_self, hnb.1, hnb.2.1⟩
      · show ProverAsm.Statement.TranscriptTier.Disjoint
          ((reg st1.data .rdi, 16) :: stackRegion st1.data Sr :: VecHdr.block ⟨g 36, g 35⟩ 8)
        rw [hblk8, hrdi]
        unfold stackRegion
        rw [hrsp]
        refine ⟨fun r hr => ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · unfold NoWrap; rw [hrdin]; omega
          · unfold NoWrap; rw [e1]; omega
          · exact hnb.2.1
        · refine List.Pairwise.cons (fun r hr => ?_)
            (List.Pairwise.cons (fun r hr => ?_) (List.pairwise_singleton _ _))
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · unfold Apart; dsimp only; rw [hrdin, e1]; omega
            · unfold Apart at aR ⊢; dsimp only at aR ⊢; omega
          · rw [List.mem_singleton] at hr
            subst hr
            unfold Apart at aSt ⊢; dsimp only at aSt ⊢; omega
      · rintro a ⟨r, hr, hin⟩
        rw [List.mem_singleton] at hr
        subst hr
        simp only at hin
        rw [hrdi, inRange_iff (by rw [hrdin]; omega), hrdin] at hin
        exact ProverAsm.Bus.X64.Coarsen.frame_not_own hB hS hrt (by omega) (by omega)
      · intro l hl' i hi hin
        rw [hrdi, inRange_iff (by rw [hrdin]; omega), hrdin] at hin
        exact (ProverAsm.Bus.X64.Coarsen.got_mine hB hl' hi).1.2.2
          (ProverAsm.Bus.X64.Coarsen.frame_stack hB hS (by omega) (by omega))
    have hG : (fun a => InRange (reg st1.data .rdi) 16 a ∨
        ProverAsm.Statement.TranscriptTier.InRegions (VecHdr.block ⟨g 36, g 35⟩ 8) a) =
        fun a => InRange (g 17 + BitVec.ofNat 64 8) 16 a ∨ InRange (g 35) (8 * (g 36).toNat) a := by
      funext a
      rw [hrdi, hblk8]
      simp [ProverAsm.Statement.TranscriptTier.InRegions]
    have hblk : ∀ {a : BitVec 64}, InRange (g 35) (8 * (g 36).toNat) a →
        ∃ i < 8 * (g 36).toNat, a = g 35 + BitVec.ofNat 64 i := fun {a} ha => by
      rw [inRange_iff hnwB] at ha
      exact addr_of_range ha.1 ha.2
    have hold : ∀ {a : BitVec 64}, InRange (g 35) (8 * (g 36).toNat) a → σ0.own a ∨ Unm m0 a :=
      fun {a} ha => by obtain ⟨i, hi, rfl⟩ := hblk ha; exact (hnb.2.2 i hi).1
    refine Eventually.mono (At2.callS hA hm hpc (hres σ ⟨g 36, g 35⟩) hPre rfl
      (σ := []) (res := []) (resM := [(0, 8, 37), (0, 16, 38)]) (p := 3) (lim := [(0, 0, 96)])
      (clim := [(0, 8, 24)]) (cp := [])
      (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRange (g 35) (8 * (g 36).toNat) a ∨
        (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 hx => hx.elim (fun hx => .inr (.inl ⟨_, hx, rfl⟩)) fun hx => .inr (.inr hx)
    intro st2 ⟨σ', h', hpost, hraw, hroom, hcap', _, hbl', hby, hlive, hmv, hno, _, hhk, hdf2⟩
    rw [hG] at hpost
    rw [hrdi] at hraw hno
    rw [hrsi] at hroom hby
    dsimp only at hby
    have hroom' : (g 33).toNat + 1 ≤ h'.cap.toNat := by omega
    have hcapn : h'.cap.toNat < 2 ^ 64 := h'.cap.isLt
    have hc' : UsizeAt st2.data.dmem (g 17 + BitVec.ofNat 64 8) h'.cap.toNat :=
      ProverAsm.Bus.X64.usizeAt_of_wordAt hraw.1 hcapn
    have hp' : UsizeAt st2.data.dmem (off (g 17 + BitVec.ofNat 64 8) 8) h'.ptr.toNat :=
      ProverAsm.Bus.X64.usizeAt_of_wordAt hraw.2 h'.ptr.isLt
    have hcap0' : h'.cap ≠ 0 := fun he => by rw [he] at hroom'; simp at hroom'
    have hblk' : h'.block 8 = [(h'.ptr, 8 * h'.cap.toNat)] := by
      unfold VecHdr.block
      exact ite_eq_right hcap0'
    rw [hblk', hblk8] at hlive hmv
    rw [hblk'] at hbl'
    have hlive' : σ'.live = (h'.ptr, 8 * h'.cap.toNat) :: σ.live.erase (g 35, 8 * (g 36).toNat) := by
      rw [hlive]; rfl
    have hH : Handed Sr σ σ' (ProverAsm.Statement.TranscriptTier.InRegions [(g 35, 8 * (g 36).toNat)])
        st1.data st2.data h'.ptr (8 * h'.cap.toNat) := by
      rcases hmv with he | hH
      · have := congrArg (fun l => (l.head?.map Prod.snd)) he
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at this
        rw [← heq] at this
        omega
      · exact hH _ (List.mem_singleton_self _)
    have hreg1 : ∀ {a : BitVec 64},
        ProverAsm.Statement.TranscriptTier.InRegions [(g 35, 8 * (g 36).toNat)] a →
        InRange (g 35) (8 * (g 36).toNat) a := fun {a} ha => by
      obtain ⟨r, hr, hx⟩ := ha
      rw [List.mem_singleton] at hr
      subst hr
      exact hx
    refine ⟨⟨hpost.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r b nb hr i hi ha => ?_,
        hpost.1.2, hpost.1.1⟩,
      (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun a ha => ha.elim (fun ha => .inl (covered_all (ex := exOf [] [(0, 8, 37), (0, 16, 38)])
        (gC_gok _ _ _ _ _) (by decide +kernel) ha)) (fun ha => .inr (.inl ha)), ?_⟩
    · -- the callee's writes
      rcases ha with ha | ha | (ha | ha) | ha
      · exact .inr (.inl (.inl ha))
      · exact .inr (.inl (.inr (.inl ha)))
      · refine .inl ⟨(0, 8, 24), List.mem_singleton_self _, g 17, 104, hb0, ?_, ?_⟩ <;>
        · rw [inRange_iff (by rw [hrdin]; omega), hrdin] at ha
          dsimp only
          rw [hg17]
          omega
      · exact .inr (.inl (.inr (.inr (.inl ha))))
      · exact .inr (.inl (.inr (.inr (.inr ha))))
    · -- the callee's footprint is outer memory or was not data memory
      rcases ha with ha | ha | ha | ha
      · exact (hrt.2.2 a ha).elim (fun ha => .inl (.inl ha)) .inr
      · exact .inl (ProverAsm.Bus.X64.Coarsen.callee_out hB hSr hrsp ha)
      · exact (hold ha).elim (fun ha => .inl (.inl ha)) .inr
      · exact .inr (unm_of_kept hk0 ha)
    · -- and misses `h`'s regions
      have hfm : Fr m0 (b + BitVec.ofNat 64 i) ∨ Mine σ0 S m0 (b + BitVec.ofNat 64 i) := by
        rcases (show r < 3 ∨ 3 ≤ r by omega) with hr3 | hr3
        · exact rs3_ok hpre hS hA rfl rfl rfl hinp.1 hr3 hr i hi
        · rw [show (h.envAt k g st.data).regions = h.regions g from rfl, Cut.regions_get,
            List.getElem?_eq_none (by simp [h, rs3]; omega)] at hr
          cases hr
      obtain ⟨hm', ho⟩ := ent_of hB hS hfm
      rcases ha with ha | ha | ha | ha
      · exact (hrt.2.2 _ ha).elim ho fun hu => by
          unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hm'; cases hm'
      · exact not_scratch hB hSr hrsp (hfm.imp_right .inl) ha
      · rcases hold ha with hx | hx
        · exact ho hx
        · unfold Unm at hx; rw [Option.isNone_iff_eq_none.mp hx] at hm'; cases hm'
      · have := hk0 _ hm'
        rw [Option.isNone_iff_eq_none.mp ha] at this; cases this
    · -- after the call
      have hw37 : gC [] [] [(0, 8, 37), (0, 16, 38)] (h.envAt k g st.data) st2.data 37 =
          BitVec.ofNat 64 h'.cap.toNat := by
        show word st2.data.dmem ((h.envAt k g st.data).base 0 + BitVec.ofNat 64 8) = _
        rw [Env.base_eq hb0]; exact ProverAsm.Bus.X64.word_of_usizeAt hc'
      have hw38 : gC [] [] [(0, 8, 37), (0, 16, 38)] (h.envAt k g st.data) st2.data 38 = h'.ptr := by
        show word st2.data.dmem ((h.envAt k g st.data).base 0 + BitVec.ofNat 64 16) = _
        rw [Env.base_eq hb0, ← addr_add (o := 8) (i := 8)]
        rw [ProverAsm.Bus.X64.word_of_usizeAt hp']; simp
      have e33 : (gC [] [] [(0, 8, 37), (0, 16, 38)] (h.envAt k g st.data) st2.data 33).toNat = (g 33).toNat :=
        rfl
      have h37n : (BitVec.ofNat 64 h'.cap.toNat).toNat = h'.cap.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapn]
      refine ⟨(hh.trans (hole_walk hm hA.wf rfl)).trans hhk, hdf2, ⟨hinp.1, hinp.2.1, hinp.2.2⟩, hlp,
        ⟨σ', ⟨hpost.2.1, ⟨hpost.2.2.1, hpost.2.2.2.2.2⟩, fun a ha => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rcases hpost.2.2.2.2.1 a ha with hx | hx | hx | hx
        · exact hrt.2.2 a hx
        · exact .inr (unm_of_kept hk0 hx)
        · exact absurd ha (hno a ⟨_, List.mem_singleton_self _, hx⟩)
        · exact hold hx
      · rw [hw37, hw38, h37n, hlive', hl, List.erase_cons_head]
      · rw [hw37, hw38, h37n]
        refine ⟨hH.1, hH.2.1, fun i hi => ⟨?_, (hH.2.2 i hi).2.1⟩⟩
        rcases (hH.2.2 i hi).1 with hx | hx | hx
        · exact hrt.2.2 _ hx
        · exact .inr (unm_of_kept hk0 hx)
        · exact hold (hreg1 hx)
      · rw [hw38]
        have hnw := hH.2.1
        refine KsAt.move hks (by unfold NoWrap at hnw ⊢; rw [powersFrom_length]; omega) fun i hi => ?_
        rw [powersFrom_length] at hi
        rw [hby i (by simp [NativeRustcX64.bytesOf]; omega)]
        simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hnb.1 i (by omega))
        rw [hy]; rfl
      · rw [hw37, h37n]; omega
      · rw [hw37, h37n]; exact hcap'
      · rw [hw37, h37n]; omega
      · rw [hw37, h37n]; omega

/-- **At `rv`**: the slot in the grown `Vec`, at `t`. -/
theorem rv_step (hp : Placed code k) (hpre : FromIterPre rt S σ0 x s ps n m0) (hS : 96 ≤ S)
    (hA : At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) rv (PRv rt σ0 x s ps n m0) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 96 (Out σ0 S m0) (Hp σ0 m0) t (PT rt σ0 x s ps n m0) g' st' ∧
        (g' 33).toNat = (g 33).toNat) st := by
  have hB := hpre.base
  obtain ⟨hh, hdf, hinp, hlp, hv, hlt⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRv ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  obtain ⟨σ, hrt, hl, hnb, hks, hle, hcap, hpos⟩ :=
    hv.frame hB (hm.sameOutside_within hA.wf (lim := []) (by decide +kernel)) hk
      fun a ha => (not_inLim_nil ha).elim
  have e39 : gOf σRT (rv.envAt k g st.data) 39 = g 38 + BitVec.ofNat 64 (8 * (g 33).toNat) := by
    show (slotOf 38).eval (rv.envAt k g st.data) = _
    rw [eval_slot]; rfl
  exact .done _ ⟨_, hA.next (B := t) hm hpc (σ := σRT) (p := 3) (lim := []) (by decide +kernel)
    (fresh_slot (g' := gOf σRT (rv.envAt k g st.data)) hpre hS hA rfl rfl rfl hinp.1 rfl rfl rfl hnb hlt e39)
    (slot_alias e39) (fun q hq => by cases hq)
    (fun a ha => ha.elim (fun ha => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) ha)) .inr)
    ⟨hh.trans (hole_walk hm hA.wf rfl), (hm.df).trans hdf, ⟨hinp.1, hinp.2.1, hinp.2.2⟩, hlp,
      ⟨σ, hrt, hl, hnb, hks, hle, hcap, hpos⟩, hlt, e39⟩, rfl⟩

end

end

end ProverAsm.Layout.X64.GPowInit.FromIter
