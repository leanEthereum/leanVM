module

public import ProverAsm.Bus.X64.LayoutTables.Named.Edge
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Named.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.TablesClosure1

/-!
# `named`: a name's copy

A name of positive length (`lp`): `malloc(len)` through `callq *%rax` (`lp_step`); a null block stops at
`raw_vec::handle_error`, else `lq` (`lk_step`); `memcpy` of the name's bytes into the block (`lq_step`); the slot
filled with the block, then the next name or the return (`lc_step`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Named

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.LayoutTables.Term (Out Hp WriteOk Mine stack_ok callee_out callee_rtPre_rt callee_stackOk_rt
  frame_ok frame_in reg0_not_own reg0_ok malloc_eff_rt newBlk_not_stack mine_leaf df_leaf)
open ProverX64V3Clmul.Verifier.TablesClosure1

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {cs : List String}
  {ps : List (BitVec 64)} {m0 : MachineData}

/-- **A byte the copies keep is none of a callee's scratch stack**, entered 80 bytes down. -/
theorem made_not_scratch (hpre : NamedPre rt S σ0 cs ps m0) (hSr : Sr + 80 ≤ S) {σ : RtState} {d d1 : MachineData}
    {buf : BitVec 64} {names : List Buf} {xs : List (BitVec 64 × Nat)} (hB : Made rt σ0 m0 cs σ d buf names xs)
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 80) {a : BitVec 64}
    (ha : InRegions (xs ++ (buf, 24 * cs.length) :: names.flatMap (·.block 1)) a) : ¬scratch d1 Sr a := fun hs => by
  have hC := ctx hpre (by omega)
  obtain ⟨hm, ho⟩ := stack_ok hC (callee_out hC hSr hd hs).2.2
  rcases (made_byte hB ha).1 with h' | h'
  · exact ho h'
  · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm

/-- **A spare block is apart from a loop cut's regions**: the frame and what the function reads are data memory
at the entry none of the runtime's, the slot is in the buffer. -/
theorem spare_apart (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {i : Nat} {regs : List (Reg64 × Sym)}
    {words : List Write} {ret : Nat} {g : Nat → BitVec 64} (hg : Bases m0 g) {j : Nat} (hpos : Pos m0 cs j g)
    {σ : RtState} {d : MachineData} {names : List Buf} {xs : List (BitVec 64 × Nat)}
    (hB : Made rt σ0 m0 cs σ d (g 20) names xs) {x : BitVec 64 × Nat} (hx : x ∈ xs) (hx0 : 0 < x.2) {D : MachineData}
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : ((mk i regs words ret).envAt k g D).regions[r]? = some (b, n)) :
    Apart x.1 x.2 b n := by
  have hC := ctx hpre hS
  have hstd := loop_std (i := i) (regs := regs) (words := words) (ret := ret) hpre hS hg hpos
  have hnx := (made_live hB (List.mem_append_left _ hx)).2
  have hr6 := regions_lt (B := (mk i regs words ret).toCut) hr
  have hl6 : (mk i regs words ret).rs.length = 6 := rfl
  rcases Nat.lt_or_ge r 5 with h5 | h5
  · obtain ⟨hn, he⟩ := reg0_ok (k := k) (d := D) hC hstd h5 hr
    exact apart_of_new hx0 (fun t ht => (hnx.2.2 t ht).1) hn he
  · obtain rfl : r = 5 := by omega
    obtain ⟨rfl, rfl⟩ := reg_at (by show ((mk i regs words ret).regions g)[5]? = _; rw [mk_regions]; rfl) hr
    have hpw := made_pairwise hB
    rw [List.pairwise_append] at hpw
    have hap := hpw.2.2 x hx _ List.mem_cons_self
    have hbn := (made_live hB (List.mem_append_right _ List.mem_cons_self)).2.2.1
    unfold Apart at hap ⊢
    unfold NoWrap at hbn
    dsimp only at hap hbn
    have := hpos.1
    rw [hpos.2.2.2.1, toNat_add_ofNat _ _ (by omega)]
    omega

/-! ## `malloc(len)` -/

sym_walk wP := run code jt cuts lp.i lp.S

/-- The ghost after `malloc(len)`: the name's bytes. -/
def σM : List (Nat × Sym) := [(26, .load 4 0 8)]

/-- **A name's `malloc(len)`**, then `lk`. -/
theorem lp_step (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 80 ≤ S)
    (hpre : NamedPre rt S σ0 cs ps m0) {i : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lp (PP rt σ0 m0 cs ps i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lk (PK rt σ0 m0 cs ps i) g' st' (rtRel σ0.own)) st := by
  have hS : 80 ≤ S := by omega
  have hC := ctx hpre hS
  obtain ⟨⟨hdf, hpos, σ, names, hn, hB⟩, hlen⟩ := hA.p
  obtain ⟨s, q, hs, hq, h24, hL0, hL63⟩ := hlen
  have hg := base0 hA mk_nstd
  have hstd := loop_std (i := lp.i) (regs := [(.r13, .var 20), (.rax, .label "malloc"), (.rbp, .var 24)])
    (words := []) (ret := 32) hpre hS hg hpos
  have hip : i < ps.length := (List.getElem?_eq_some_iff.mp hq).1
  have hq' : ps[i] = q := (List.getElem?_eq_some_iff.mp hq).2
  have l0 : (lp.envAt k g st.data).load 4 0 8 = ps[i] := (name_loads hpre hS hA hpos hip).1
  have hbuf := (made_live hB (List.mem_append_right _ List.mem_cons_self)).2
  have hslot := slot_newBlk hpos hbuf
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wP ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  obtain ⟨hrt1, hB1, -⟩ := made_leaf hpre hS hA hpos hB hn hm (lim := [(0, 0, 16)]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hrdi : (reg st1.data .rdi).toNat = s.utf8ByteSize := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.var 24) rfl]; exact h24
  have hblk : ∀ r, 5 ≤ r → ∀ b n, (lp.envAt k g st.data).regions[r]? = some (b, n) → ∀ t < n,
      ¬σ.own (b + BitVec.ofNat 64 t) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 t) := fun r hr b n hb t ht => by
    have hr6 := regions_lt (B := lp.toCut) hb
    obtain rfl : r = 5 := by have : lp.rs.length = 6 := rfl; omega
    obtain ⟨rfl, rfl⟩ := reg_at (show (lp.regions g)[5]? = some (g 22, 24) from rfl) hb
    exact ⟨((slot_newBlk hpos (hbuf.kept hk1)).2.2 t ht).2, newBlk_not_stack hC hslot ht⟩
  have hPc := callee_rtPre_rt hC hSr hrsp hk0 hrt1
  refine Eventually.mono (At2.call hA hm hpc (hmal σ) ⟨hPc, by rw [hrdi]; omega, (df_leaf hm).trans hdf⟩ rfl
    (σ := σM) (res := [(.rax, 25)]) (resM := []) (p := 6) (lim := [(0, 0, 16)])
    (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ2, hal⟩, hdf2⟩
  obtain ⟨heff, hrt2⟩ := malloc_eff_rt hC hSr hA hstd hk1 hrsp hrt1 hblk hal.1 hal.2.2
  have hk2 : KeptRel (rtRel σ.own) st1.data.dmem st2.data.dmem := hal.1.keep
  refine ⟨heff, (fun c hc => by cases hc), fresh2_none (by decide), mk_aliases, (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 25)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
  have g25 : gC σM [(.rax, 25)] [] (lp.envAt k g st.data) st2.data 25 = reg st2.data .rax := rfl
  have g26 : gC σM [(.rax, 25)] [] (lp.envAt k g st.data) st2.data 26 = ps[i] := l0
  have g20 : gC σM [(.rax, 25)] [] (lp.envAt k g st.data) st2.data 20 = g 20 := rfl
  have g21 : gC σM [(.rax, 25)] [] (lp.envAt k g st.data) st2.data 21 = g 21 := rfl
  have g22 : gC σM [(.rax, 25)] [] (lp.envAt k g st.data) st2.data 22 = g 22 := rfl
  have g23 : gC σM [(.rax, 25)] [] (lp.envAt k g st.data) st2.data 23 = g 23 := rfl
  have g24 : gC σM [(.rax, 25)] [] (lp.envAt k g st.data) st2.data 24 = g 24 := rfl
  generalize gC σM [(.rax, 25)] [] (lp.envAt k g st.data) st2.data = G at g20 g21 g22 g23 g24 g25 g26 ⊢
  have hpos' : Pos m0 cs i G := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpos
    unfold Pos
    rw [g20, g21, g22, g23]
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have hown2 : ∀ a, σ2.own a → σ.own a ∨ (st1.data.dmem.get? a).isNone := fun a h =>
    (hal.1.owns a h).elim .inl fun h => h.elim .inr False.elim
  have hR : ∀ p, (σ.own p ∨ scratch st1.data Sr p ∨ False ∨ (st1.data.dmem.get? p).isNone) →
      ¬InRegions (kept (G 20) names) p := fun p hp hin => by
    rw [g20] at hin
    have hin' := kept_sub (xs := []) hB1.2.1 hin
    obtain ⟨-, hno, hsome⟩ := made_byte hB1 hin'
    rcases hp with h | h | h | h
    · exact hno h
    · exact made_not_scratch hpre hSr hB1 hrsp hin' h
    · exact h
    · rw [Option.isNone_iff_eq_none.mp h] at hsome; cases hsome
  have hlen' : Len cs ps i G := ⟨s, q, hs, hq, by rw [g24]; exact h24, hL0, hL63⟩
  rw [g20] at hR
  rw [hrdi] at hal
  refine ⟨hlen', by rw [g26]; exact List.getElem?_eq_getElem hip, ?_⟩
  rcases hal.2 with ⟨h0, hl⟩ | ⟨h0, hH, -, hl⟩
  · refine .inl ⟨by rw [g25]; exact h0, hdf2, hpos', σ2, names, hn, ?_⟩
    rw [g20]
    simpa using hB1.call hrt2 hk2 hown2 hal.1.frame hR (ns := []) (by rw [hl]; rfl) (fun b hb => by cases hb)
  · have hnew : NewBlk σ0 m0 σ2 st2.data (reg st2.data .rax) s.utf8ByteSize :=
      newBlk_of_handed_rt hk0 hrt1.2 hH
    refine .inr ⟨by rw [g25]; exact h0, hdf2, hpos', σ2, names, hn, ?_⟩
    rw [g20, g24, g25, h24]
    exact hB1.call hrt2 hk2 hown2 hal.1.frame hR (ns := [(reg st2.data .rax, s.utf8ByteSize)]) hl
      (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact hnew)

/-! ## The block -/

sym_walk wK := run code jt cuts lk.i lk.S

/-- **After `malloc(len)`**: a null block stops at `handle_error`; else `lq`. -/
theorem lk_step (hp : Placed code k) (hpre : NamedPre rt S σ0 cs ps m0) (hS : 80 ≤ S) {i : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lk (PK rt σ0 m0 cs ps i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 cs m0 st' ∨
      ∃ g', At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lq (PQ rt σ0 m0 cs ps i) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hlen, hq, hcase⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wK ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inl (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)))
  · have h0 : g 25 ≠ 0 := fun h => by
      have := (zero_test (.var 25) hc.1).mpr h
      cases this
    obtain ⟨-, hdf, hpos, σ, names, hn, hB⟩ := hcase.resolve_left fun h => h0 h.1
    obtain ⟨-, hB', -⟩ := made_leaf hpre hS hA hpos hB hn hm (lim := []) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    exact .done _ (.inr ⟨_, hA.next (B := lq) hm hpc (σ := []) (p := 6) (lim := []) (by decide +kernel)
      (fresh2_none (by decide)) mk_aliases (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      ⟨hlen, hq, h0, (df_leaf hm).trans hdf, hpos, σ, names, hn, hB'⟩⟩)

/-! ## `memcpy` -/

sym_walk wQ := run code jt cuts lq.i lq.S

/-- **The name's `memcpy`** into its block: then `lc`, the block holding the name's bytes. -/
theorem lq_step (hp : Placed code k) (hcpy : MemcpySpec Sr) (hSr : Sr + 80 ≤ S)
    (hpre : NamedPre rt S σ0 cs ps m0) {i : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lq (PQ rt σ0 m0 cs ps i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) lc (PC rt σ0 m0 cs ps i) g' st' (rtRel σ0.own)) st := by
  have hS : 80 ≤ S := by omega
  have hC := ctx hpre hS
  obtain ⟨hlen, hq, h0, hdf, hpos, σ, names, hn, hB⟩ := hA.p
  obtain ⟨s, q, hs, hq2, h24, hL0, hL63⟩ := hlen
  have hqq : q = g 26 := Option.some.inj (hq2.symm.trans hq)
  subst hqq
  have hg := base0 hA mk_nstd
  have hstd := loop_std (i := lq.i) (regs := [(.rbp, .var 24), (.rax, .var 25), (.r13, .var 26)])
    (words := bufW) (ret := 39) hpre hS hg hpos
  set L := s.utf8ByteSize with hLdef
  have hi : i < cs.length := hpos.1
  have hip : i < ps.length := (List.getElem?_eq_some_iff.mp hq).1
  have hsi : cs[i] = s := (List.getElem?_eq_some_iff.mp hs).2
  have hpi : ps[i] = g 26 := (List.getElem?_eq_some_iff.mp hq).2
  -- the name's bytes: the function's to read
  have hsm := str_mem (a := reg m0 .rsi) hi hip
  rw [hsi, hpi] at hsm
  have hsb : ∀ t < L, Mine [] σ0 S m0 (g 26 + BitVec.ofNat 64 t) := fun t ht => ro_mine hpre hS hsm ht
  have hsnw : NoWrap (g 26) L := ro_noWrap hpre hsm
  have hsby : BytesAt m0.dmem (g 26) s.toUTF8.toList := by
    have := ((pre_parts hpre).2.2.1.2 i hi hip).2.2
    rwa [hsi, hpi] at this
  -- the new block: a spare one
  have hxin : (g 25, (g 24).toNat) ∈ [(g 25, (g 24).toNat)] := List.mem_singleton_self _
  have hnb := (made_live hB (List.mem_append_left _ hxin)).2
  rw [h24] at hnb
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wQ ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  obtain ⟨hrt1, hB1, -⟩ := made_leaf hpre hS hA hpos hB hn hm (lim := [(0, 0, 8)]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 80 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = g 25 := hm.regs .rdi (.var 25) rfl
  have hrsi : reg st1.data .rsi = g 26 := hm.regs .rsi (.var 26) rfl
  have hrdx : (reg st1.data .rdx).toNat = L := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.var 24) rfl]; exact h24
  have hsrc1 : ∀ t < L, st1.data.dmem.get? (g 26 + BitVec.ofNat 64 t) = m0.dmem.get? (g 26 + BitVec.ofNat 64 t) :=
    fun t ht => mine_leaf hC hA (std0_dirty mk_nstd) hm (lim := [(0, 0, 8)]) (by decide +kernel) (by decide +kernel)
      (hsb t ht)
  have hnew1 := hnb.kept hk1
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sr ∧ st1.data.df = false := by
    refine ⟨?_, callee_stackOk_rt hC hSr hrsp hk0, (df_leaf hm).trans hdf⟩
    simp only [MemcpyPre, hrdi, hrsi, hrdx]
    refine ⟨callee_stackOk_rt hC (by omega) hrsp hk0, hnew1.1, fun t ht => by rw [hsrc1 t ht]; exact (hsb t ht).1,
      hnew1.2.1, hsnw, apart_of_new hL0 (fun t ht => (hnew1.2.2 t ht).1) hL0
        fun t ht => ⟨(hsb t ht).1, (hsb t ht).2.1⟩, ?_⟩
    rw [hrsp]
    exact apart_of_new hL0 (fun t ht => (hnew1.2.2 t ht).1) (by decide) fun t ht =>
      ⟨(frame_ok hC (frame_in hC (j := t) (by omega)).1 (frame_in hC (j := t) (by omega)).2).1,
        (frame_ok hC (frame_in hC (j := t) (by omega)).1 (frame_in hC (j := t) (by omega)).2).2.1⟩
  have hnwx := hnew1.2.1
  have hnotk : ∀ p, InRange (g 25) L p → ¬InRegions (kept (g 20) names) p := fun p hp =>
    spare_not_kept hB1 hxin (by rw [h24]; exact hp)
  refine Eventually.mono (At2.call hA hm hpc hcpy hPc rfl (σ := []) (res := []) (resM := []) (p := 6)
    (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (Rc := fun a => scratch st1.data Sr a ∨ InRange (g 25) L a) (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨⟨dd, ⟨_, hby, hsa, hsv⟩, hsd⟩, hkept⟩, hdf2⟩
  dsimp only at hby hsa
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hsa
  have hfr : SameOutside st1.data.dmem st2.data.dmem (fun a => scratch st1.data Sr a ∨ InRange (g 25) L a) :=
    fun a ha => (hsd a fun hs => ha (.inl hs)).trans (hsa a fun ht => ha (.inr ht))
  have hhk : HoleKept st1.data st2.data := HoleKept.of_sameOutside hfr fun a ha => ha.elim
    (fun hs => hk0.getRt (stack_ok hC (callee_out hC hSr hrsp hs).2.2).2
        (stack_ok hC (callee_out hC hSr hrsp hs).2.2).1)
    fun hr => hnew1.1.isSome_of_inRange hr
  have hrt2 : RtOk rt σ0 m0 σ st2.data := hrt1.frame hfr hkept hhk
    (fun a ha ho => ha.elim
      (fun hs => by
        obtain ⟨hm', hn'⟩ := stack_ok hC (callee_out hC hSr hrsp hs).2.2
        rcases hrt1.2 a ho with h | h
        · exact hn' h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm')
      fun hr => by
        unfold NoWrap at hnwx
        rw [inRange_iff hnwx] at hr
        obtain ⟨t, ht, rfl⟩ := addr_of_range hr.1 hr.2
        exact (hnew1.2.2 t ht).2 ho)
    (fun l hl t ht hr => hr.elim
      (fun hs => hC.got l hl t ht (callee_out hC hSr hrsp hs).2.2)
      fun hr => newBlk_gotApart hpre hnew1 l hl t ht hr)
  have hB2 : Made rt σ0 m0 cs σ st2.data (g 20) names [(g 25, (g 24).toNat)] :=
    hB1.frame hrt2 hkept hfr fun p hp hin => hp.elim
      (fun hs => made_not_scratch hpre hSr hB1 hrsp (kept_sub hB1.2.1 hin) hs) fun hx => hnotk p hx hin
  refine ⟨⟨hfr.mono fun a ha => .inr (.inl ha),
      fun a ha => ha.elim (fun h => .inl (callee_out hC hSr hrsp h).1)
        fun h => by
          unfold NoWrap at hnwx
          rw [inRange_iff hnwx] at h
          obtain ⟨t, ht, rfl⟩ := addr_of_range h.1 h.2
          exact (hnew1.2.2 t ht).1.elim (fun h => .inl (.inl h)) .inr,
      fun r b n hr t ht hrc => ?_, Kept.toRel hkept, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (by decide), mk_aliases, (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h)),
    ⟨s, g 26, hs, hq, h24, hL0, hL63⟩, h0, ⟨hdf2, hpos, σ, names, hn, hB2⟩, fun s' hs' => ?_⟩
  · rcases hrc with h | h
    · refine ProverAsm.Bus.X64.LayoutTables.Term.scratch_miss hC hSr hstd hrsp (fun r hr b n hb t ht => ?_) hr ht h
      have hr6 := regions_lt (B := lq.toCut) hb
      obtain rfl : r = 5 := by have : lq.rs.length = 6 := rfl; omega
      obtain ⟨rfl, rfl⟩ := reg_at (show (lq.regions g)[5]? = some (g 22, 24) from rfl) hb
      have hbuf := (made_live hB (List.mem_append_right _ List.mem_cons_self)).2
      exact newBlk_not_stack hC (slot_newBlk hpos hbuf) ht
    · have hap := spare_apart (k := k) (D := st.data) hpre hS hg hpos hB hxin (by rw [h24]; exact hL0) hr
      rw [h24] at hap
      have hnb' := hA.wf.noWrap r b n hr
      exact not_apart_of h (inRange_add ht) hnwx hnb' hap
  · -- the block holds the name's bytes
    rw [hs, Option.some.injEq] at hs'
    subst hs'
    have hsrc : NativeRustcX64.bytesOf st1.data.dmem (g 26) L = s.toUTF8.toList := by
      rw [← NativeRustcX64.Hasher.bytesOf_of_bytesAt hsby, String.length_toList_toUTF8]
      unfold NativeRustcX64.bytesOf
      exact List.map_congr_left fun t ht => by rw [hsrc1 t (List.mem_range.mp ht)]
    intro t ht
    rw [hsd _ fun hs => made_not_scratch hpre hSr hB1 hrsp
      (inRegions_left ⟨_, List.mem_singleton_self _, by rw [h24]; exact inRange_add (by
        rw [String.length_toList_toUTF8] at ht; exact ht)⟩) hs]
    have := hby t (by rw [hsrc]; exact ht)
    simp only [hsrc] at this
    exact this

end

end

end ProverAsm.Bus.X64.LayoutTables.Named
