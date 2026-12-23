module

public import ProverAsm.Bus.X64.Balance.Steps.Slot
public import ProverAsm.Bus.X64.Balance.Steps.Alloc
public import Elf.X64.Sym.Cfg.RtMix
public import Bridge.ProverAsm.Statement.RawVec

/-!
# `prove_balance`'s shapes: the buffer grown

The shapes' buffer full (1620), the code calls `do_reserve_and_handle(&vec.buf, len, 1)` (`lean_vm_core`'s copy, the
pairs' alignment `8` and size `16` in RCX and R8) on the `Vec` at `272(%rsp)` (`ReserveSpecFor`); after it (1621)
the `Vec`'s capacity and buffer are the call's memory results (ghosts 1034, 1035) and the buffer, regrown or moved,
replaces the old one as the newest of the blocks (`StateB.regrow`).

The call's gift is the `RawVecInner` in the frame, within the call's ranges `clim` of region 0, and the old buffer,
which no region of `c1620` covers (`rt_call_eff_mix`, from `CallEff.of_rtpost_mix`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Statement.RawVec
open ProverAsm.Statement.TranscriptTier (VecHdr Disjoint NotOwned BlocksLive Moved stackRegion)
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)

@[expose] public section

/-- The pairs moved: the bytes of `ys`'s pairs at `b` now at `b'`. -/
theorem PairsAt.move {d d' : DataMem} {b b' : BitVec 64} {ys : List (Nat × Nat)} (h : PairsAt d b ys)
    (hby : BytesAt d' b' (NativeRustcX64.bytesOf d b (16 * ys.length))) (hnw : NoWrap b' (16 * ys.length)) : PairsAt d' b' ys := by
  have hmv : ∀ {o v}, o + 8 ≤ 16 * ys.length → UsizeAt d (off b o) v → UsizeAt d' (off b' o) v := fun {o v} ho hu => by
    have := usizeAt_of_bytes (d := d') (a := off b' o) (x := BitVec.ofNat 64 v) fun t ht => by
      have hb := hby (o + t) (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega)
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range] at hb
      rw [off_add_ofNat, hb, ← off_add_ofNat, bytes_of_usizeAt hu t ht]
      rfl
    rwa [toNat_ofNat_lt hu.1] at this
  refine ⟨hnw, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 j hj
  exact ⟨hmv (by omega) h1, hmv (by omega) h2⟩

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {σ : RtState}

/-- **The state's facts across a call that regrows the newest block** `(b, n)` of the blocks into `(b', n')`,
entered at the frame's base with `Sr` bytes of stack: the call's gift on the entry's stack or in the old block, the
runtime owning none of the gift but the old block; the new block the runtime's, not data memory or the old block's
before the call, and in place of the old among the live blocks. The older blocks' bytes kept. -/
theorem StateB.regrow (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {d1 d2 : MachineData}
    (hd : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) {b : BitVec 64} {n : Nat} {L0 : List (BitVec 64 × Nat)}
    (hs : StateB rt σ0 m0 a σ ((b, n) :: L0) d1) {σ' : RtState} {G : BitVec 64 → Prop}
    (hpost : RtPost rt Sr σ σ' G d1 d2) (hG : ∀ p, G p → scratchRet m0 S p ∨ InRange b n p)
    (hGo : ∀ p, G p → σ'.own p → InRange b n p) {b' : BitVec 64} {n' : Nat} (hn' : 0 < n')
    (hlive : σ'.live = (b', n') :: σ.live.erase (b, n))
    (hnew : ∀ i < n', σ.own (b' + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (b' + BitVec.ofNat 64 i)).isNone ∨
      InRange b n (b' + BitVec.ofNat 64 i)) :
    StateB rt σ0 m0 a σ' ((b', n') :: L0) d2 ∧ ∀ q, InBlk L0 q → d2.dmem.get? q = d1.dmem.get? q := by
  obtain ⟨hrt, hk0, hB, hin⟩ := hs
  have hfr := hpost.2.2.2.1
  have hk : Kept d1.dmem d2.dmem := hpost.1.2
  obtain ⟨hn, ⟨-, hnwO, hsrcO⟩, -⟩ := hB.2 _ List.mem_cons_self
  have hsrc : ∀ p, InRange b n p → σ0.own p ∨ Unm m0 p := fun p hp => by
    rw [inRange_iff hnwO] at hp
    obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
    exact (hsrcO i hi).1
  have hstk : ∀ p, scratchRet m0 S p → ¬(σ0.own p ∨ Unm m0 p) := fun p hp =>
    not_src (stack_entry h hp).1 (stack_entry h hp).2
  have hblk : ∀ q, InBlk L0 q → d2.dmem.get? q = d1.dmem.get? q := fun q hq => hfr q fun hc => by
    obtain ⟨hsq, hno, hmq⟩ := blk_byte hB (InBlk.cons hq (b, n))
    rcases hc with hc | hc | hc | hc
    · exact hno hc
    · exact hstk q (scratch_byte h hSr hd hc).2 hsq
    · rcases hG q hc with hc | hc
      · exact hstk q hc hsq
      · rw [inRange_iff hnwO] at hc
        exact not_head hB hq hc
    · rw [Option.isNone_iff_eq_none.mp hc] at hmq
      cases hmq
  have hown : ∀ q, σ'.own q → σ0.own q ∨ Unm m0 q := fun q hq => by
    rcases hpost.2.2.2.2.1 q hq with h1 | h1 | h1
    · exact hrt.2.2 q h1
    · exact .inr (unm_of_kept hk0 h1)
    · exact hsrc q (hGo q h1 hq)
  have hla := hpost.2.2.1
  have hmemE : ∀ x ∈ L0, x ∈ σ.live.erase (b, n) := fun x hx => by
    refine (List.mem_erase_of_ne fun he => ?_).mpr (hB.2 x (List.mem_cons_of_mem _ hx)).2.2
    have hap := (List.pairwise_cons.mp hB.1).1 x hx
    rw [he] at hap
    unfold Apart at hap
    omega
  have hmemL : ∀ x ∈ L0, x ∈ σ'.live := fun x hx => by
    rw [hlive]
    exact List.mem_cons_of_mem _ (hmemE x hx)
  have hnewL : (b', n') ∈ σ'.live := by
    rw [hlive]
    exact List.mem_cons_self
  obtain ⟨hmapN, hnwN, -⟩ := hla.2.2 _ hnewL
  refine ⟨⟨⟨hpost.2.1, ⟨hla, hpost.2.2.2.2.2⟩, hown⟩, hk0.trans hk,
    ⟨List.Pairwise.cons (fun x hx => ?_) (List.pairwise_cons.mp hB.1).2, fun x hx => ?_⟩, fun q hq => ?_⟩, hblk⟩
  · have hd' := hla.2.1
    unfold LiveDisjoint at hd'
    rw [hlive] at hd'
    exact (List.pairwise_cons.mp hd').1 x (hmemE x hx)
  · rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨hn', ⟨hmapN, hnwN, fun i hi => ⟨?_, hla.1 _ hnewL i hi⟩⟩, hnewL⟩
      rcases hnew i hi with h1 | h1 | h1
      · exact hrt.2.2 _ h1
      · exact .inr (unm_of_kept hk0 h1)
      · exact hsrc _ h1
    · obtain ⟨hxn, ⟨hmx, hnwx, hsx⟩, -⟩ := hB.2 x (List.mem_cons_of_mem _ hx)
      exact ⟨hxn, ⟨fun i hi => hk _ (hmx i hi), hnwx, fun i hi => ⟨(hsx i hi).1, hla.1 x (hmemL x hx) i hi⟩⟩,
        hmemL x hx⟩
  · obtain ⟨hmq, hnq, hsq⟩ := input_byte h hq
    refine (hfr q fun hc => ?_).trans (hin q hq)
    rcases hc with hc | hc | hc | hc
    · exact entry_not_own hrt hmq hnq hc
    · exact hsq (scratch_byte h hSr hd hc).2
    · rcases hG q hc with hc | hc
      · exact hsq hc
      · exact not_src hmq hnq (hsrc q hc)
    · have := hk0 q hmq
      rw [Option.isNone_iff_eq_none.mp hc] at this
      cases this

/-- **A byte of the frame** below the return address and its 8 bytes is on the entry's stack. -/
theorem frame_scr (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {o : Nat} (ho : o < fsz + 8) :
    scratchRet m0 S (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  unfold scratchRet
  rw [inRange_iff (by rw [hlo]; omega), hlo, toNat_add_ofNat _ _ (by rw [hlf]; omega), hlf]
  omega

omit [Kraken.Labels] in
/-- **A block of `L` is apart from bytes** that were data memory at the entry and none of the runtime's then. -/
theorem blk_apart {d : MachineData} {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d L) {x : BitVec 64 × Nat}
    (hx : x ∈ L) {q : BitVec 64} {n : Nat} (hn : 0 < n)
    (hq : ∀ j < n, (m0.dmem.get? (q + BitVec.ofNat 64 j)).isSome ∧ ¬σ0.own (q + BitVec.ofNat 64 j)) :
    Apart x.1 x.2 q n := by
  obtain ⟨hxn, ⟨-, -, hsx⟩, -⟩ := hB.2 x hx
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨p, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hxn hn hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  have := (hsx i hi).1
  rw [hj'] at this
  exact not_src (hq j hj).1 (hq j hj).2 this

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **A call into the runtime from a cut whose gift is partly outside the cut's regions**, entered at the frame's
base with `Sr` bytes of stack: its effect, when the gift `G` lies in the call's ranges `clim` or in `Gx`, whose bytes
were the runtime's at the entry or not data memory and are none of the cut's regions'. -/
theorem rt_call_eff_mix (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st)
    (h0 : c.rs[0]? = some (17, fsz + 72)) {st1 : MachineState}
    (hd : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz) (hk1 : Kept st.data.dmem st1.data.dmem)
    {σ σ' : RtState} (hrt : RtAt rt σ0 m0 σ st1.data) {G Gx : BitVec 64 → Prop} {d2 : MachineData}
    (hpost : RtPost rt Sr σ σ' G st1.data d2) {clim : List (Nat × Nat × Nat)}
    (hG : ∀ p, G p → InLim (c.envAt k g st.data) clim p ∨ Gx p) (hGx : ∀ p, Gx p → σ0.own p ∨ Unm m0 p)
    (hGr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬Gx (b + BitVec.ofNat 64 i))
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (c.envAt k g st.data) (Out σ0 S pool wp T sc a m0) m0 B g' p clim
      (fun q => σ.own q ∨ scratch st1.data Sr q ∨ Gx q ∨ (st1.data.dmem.get? q).isNone) st1.data d2 := by
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  refine CallEff.of_rtpost_mix hpost hk0 (fun q hq => (hrt.2.2 q hq).imp_left .inl)
    (fun q hq => .inl (callee_out h hSr hd hq)) hG (fun q hq => (hGx q hq).imp_left .inl)
    (fun r b n hr i hi => hk1 _ (hA.wf.mapped r b n hr i hi)) fun r b n hr i hi hc => ?_
  obtain ⟨hno, hst⟩ := hreg r b n hr i hi
  rcases hc with hc | hc | hc
  · exact hno hc
  · obtain ⟨hs, hlt⟩ := scratch_below h hSr hd hc
    rcases hst with rfl | hst
    · rw [region0 hA h0, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨hS0, hS1⟩ := stack_facts h
      have hfz : fsz = 2464 := rfl
      rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at hlt
      omega
    · exact hst hs
  · exact hGr r b n hr i hi hc

/-- The call at 1620: `do_reserve_and_handle`, the `Vec`'s capacity and buffer its memory results. -/
def cb1620 : CallB :=
  { B := c1621, p := 7, res := [], resM := [(0, 280, 1034), (0, 288, 1035)], clim := [(0, 280, 296)],
    σ := some [(32, .var 36), (33, .var 38), (34, .var 39), (35, .var 40), (36, .var 41)],
    ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 35), (.rsi, .var 34), (.rdx, .var 33),
    (.rcx, .var 32), (.r8, .var 37)] }


omit [Host] in
/-- A `Vec`'s block of a positive capacity. -/
theorem block_pos {c p : BitVec 64} (hc : c ≠ 0) : ({ cap := c, ptr := p } : VecHdr).block 16 = [(p, 16 * c.toNat)] := by
  unfold VecHdr.block
  exact ite_eq_right hc

/-- **`do_reserve_and_handle` at 1620**: after it, the room for block `i`'s pair (`c1621`), or a stop. -/
theorem e1620_1621 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hres : ReserveSpecFor coreReserveSym 16 8 true rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1620 (BaseB rt S σ0 m0 a c1620 Q1620) g st)
    {lf : Leaf} (hok : leafOk c1620 (.callTo cb1620) lf = true) {st1 : MachineState}
    (hl : lf.Holds (c1620.envAt k g st.data) k st1) (hstop : lf.stop = .call coreReserveSym 1621) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1621
      (BaseB rt S σ0 m0 a c1621 Q1621) g' st2) ∨ AtStop st2) st1 := by
  have hS : fsz ≤ S := by omega
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hlf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  obtain ⟨hlim, hlow, hex, hrsp⟩ := leafOk_call_low hok
  have hw := leafOk_call_within hok
  have hσ := leafOk_call_sigma (c := cb1620) rfl hok
  have hws := leafOk_call_ws (c := cb1620) rfl hok
  obtain ⟨hdf, hargs, σ, L, hs, hreg, hq⟩ := hA.p
  obtain ⟨L0, p, ks, i, hV, hi, hk4, h1034, h31, h34, h32, h33, h37, h35, h36, h41, h38, h39, h40r, hbg⟩ := hq
  have hm := hl.1
  have h0 : c1620.rs[0]? = some (17, fsz + 72) := by rw [show c1620.rs = rsF from rfl, rsF_eq]; rfl
  have hb0 := region0 hA h0 (d := st.data)
  have hs1 := StateB.leaf h hS hA hreg hs hm hw (limOk_of hlim)
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hkB : ∀ q, InBlk L q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    blk_kept h hS hA hreg hs1.2.2.1 hm hw (limOk_of hlim) (by unfold limOf; rw [hws]; rfl)
  -- the frame's base and the `Vec`'s slot
  set fb := rspOf m0 - BitVec.ofNat 64 fsz with hfb
  have h17 : g 17 = fb := base17 hA
  have hfr : ∀ o, o < fsz + 72 → (fb + BitVec.ofNat 64 o).toNat = fb.toNat + o := fun o ho =>
    toNat_add_ofNat _ _ (by rw [hlf]; omega)
  have hregs : ∀ r v, (r, v) ∈ cb1620.args → reg st1.data r = v.eval (c1620.envAt k g st.data) := fun r v hr =>
    hm.regs r _ (leafOk_call_arg hok hr)
  have hrdi : reg st1.data .rdi = fb + BitVec.ofNat 64 280 := by
    rw [hregs .rdi (.var 35) (by simp [cb1620])]; exact h35.trans (by rw [h17])
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 (chunk (ks.take i)).length := by
    rw [hregs .rsi (.var 34) (by simp [cb1620])]; exact h34
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 1 := by rw [hregs .rdx (.var 33) (by simp [cb1620])]; exact h33
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 8 := by rw [hregs .rcx (.var 32) (by simp [cb1620])]; exact h32
  have hr8 : reg st1.data .r8 = BitVec.ofNat 64 16 := by rw [hregs .r8 (.var 37) (by simp [cb1620])]; exact h37
  -- the `Vec` before the call
  have hV1 := hV.keep hkB
  obtain ⟨hL, hblks, hpos0, -, h63, hpr⟩ := hV1
  set len := (chunk (ks.take i)).length with hlen
  have hlen64 : len < 2 ^ 64 := by omega
  have hnone : ∀ o, 8 ≤ o → ∀ t < 8, findWrite 0 (o + t) lf.S.mem = none := fun o ho t ht => by
    rw [hws]
    simp only [findWrite]
    split
    · rename_i hc
      omega
    · rfl
  have hcapU : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 280) len := by
    have := LayoutTables.known_usize hA hm (r := 0) (o := 280) (v := .var 1034) (by decide) hb0 (by omega) (hnone 280 (by omega))
    rwa [show (Sym.var 1034).eval (c1620.envAt k g st.data) = g 1034 from rfl, h1034, toNat_ofNat_lt hlen64] at this
  have hptrU : UsizeAt st1.data.dmem (fb + BitVec.ofNat 64 288) (g 1035).toNat :=
    LayoutTables.known_usize hA hm (r := 0) (o := 288) (v := .var 1035) (by decide) hb0 (by omega) (hnone 288 (by omega))
  have hcap0 : BitVec.ofNat 64 len ≠ 0 := fun he => by
    have := congrArg BitVec.toNat he
    rw [toNat_ofNat_lt hlen64] at this
    exact absurd this (by rw [show (0 : BitVec 64).toNat = 0 from rfl]; omega)
  have hblk16 := block_pos (p := g 1035) hcap0
  rw [toNat_ofNat_lt hlen64] at hblk16
  have hmemB : (g 1035, 16 * len) ∈ L := by rw [hL]; exact List.mem_cons_self
  obtain ⟨-, ⟨hmapB, hnwB, hsrcB⟩, hliveB⟩ := hs1.2.2.1.2 _ hmemB
  have hsrc : ∀ q, InRange (g 1035) (16 * len) q → σ0.own q ∨ Unm m0 q := fun q hq => by
    rw [inRange_iff hnwB] at hq
    obtain ⟨j, hj, rfl⟩ := addr_of_range hq.1 hq.2
    exact (hsrcB j hj).1
  have hframe : ∀ j < 16, (m0.dmem.get? (fb + BitVec.ofNat 64 280 + BitVec.ofNat 64 j)).isSome ∧
      ¬σ0.own (fb + BitVec.ofNat 64 280 + BitVec.ofNat 64 j) := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨h1, h2, -⟩ := frame_entry h hS (i := 280 + j) (by omega)
    exact ⟨h1, h2⟩
  have hinR : ∀ q, InRange (fb + BitVec.ofNat 64 280) 16 q → ∃ j < 16, q = fb + BitVec.ofNat 64 280 + BitVec.ofNat 64 j :=
    fun q hq => by
      rw [inRange_iff (by rw [hfr 280 (by omega)]; omega)] at hq
      exact addr_of_range hq.1 hq.2
  have hstkU : ∀ j < Sr + 8, scratchRet m0 S (rspOf st1.data - BitVec.ofNat 64 Sr + BitVec.ofNat 64 j) := fun j hj =>
    (callee_stack h hSr hrsp1 (by
      unfold scratchRet InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]
      exact hj)).1
  have hdr : ReservePreFor 16 8 true rt Sr σ ⟨BitVec.ofNat 64 len, g 1035⟩ st1.data := by
    refine ⟨hm.df.trans hdf, callee_rtPre h hSr hrsp1 hs1.2.1 hs1.1, ?_, ?_, ?_,
      fun _ => ⟨by rw [hrcx]; rfl, by rw [hr8]; rfl⟩, ?_, ?_, ?_⟩
    · show RawVecAt st1.data.dmem (reg st1.data .rdi) _
      rw [hrdi]
      refine ⟨by rw [toNat_ofNat_lt hlen64]; exact wordAt_of_usizeAt hcapU, ?_⟩
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact wordAt_of_usizeAt hptrU
    · show (reg st1.data .rsi).toNat ≤ (BitVec.ofNat 64 len).toNat
      rw [hrsi]
    · show BlocksLive σ st1.data.dmem (VecHdr.block ⟨BitVec.ofNat 64 len, g 1035⟩ 16)
      rw [hblk16]
      intro x hx
      rw [List.mem_singleton] at hx
      subst hx
      exact ⟨hliveB, hmapB, hnwB⟩
    · show Disjoint ((reg st1.data .rdi, 16) :: stackRegion st1.data Sr ::
        VecHdr.block ⟨BitVec.ofNat 64 len, g 1035⟩ 16)
      rw [hblk16, hrdi]
      unfold stackRegion
      have hst := toNat_sub_ofNat (x := rspOf st1.data) (n := Sr) (by rw [hrsp1, hlf]; omega)
      rw [hrsp1] at hst ⊢
      have hapF := blk_apart hs1.2.2.1 hmemB (by decide : 0 < 16) hframe
      have hapS := blk_apart hs1.2.2.1 hmemB (n := Sr + 8) (by omega) fun j hj => by
        have := hstkU j hj
        rw [hrsp1] at this
        exact stack_entry h this
      refine ⟨fun r hr => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · unfold NoWrap; rw [hfr 280 (by omega)]; omega
        · unfold NoWrap; dsimp only; rw [hst, hlf]; omega
        · exact hnwB
      · refine List.Pairwise.cons (fun r hr => ?_) (List.Pairwise.cons (fun r hr => ?_) (List.pairwise_singleton _ _))
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · unfold Apart; dsimp only; rw [hfr 280 (by omega), hst, hlf]; omega
          · unfold Apart at hapF ⊢; dsimp only at hapF ⊢; omega
        · rw [List.mem_singleton] at hr
          subst hr
          unfold Apart at hapS ⊢; dsimp only at hapS ⊢; omega
    · rintro x ⟨r, hr, hin⟩
      rw [List.mem_singleton] at hr
      subst hr
      rw [hrdi] at hin
      obtain ⟨j, hj, rfl⟩ := hinR x hin
      exact entry_not_own hs1.1 (hframe j hj).1 (hframe j hj).2
    · intro l hl t ht hin
      rw [hrdi] at hin
      obtain ⟨j, hj, he⟩ := hinR _ hin
      refine (pre_rt h).2.2.2.2.2 l hl t ht ?_
      rw [he, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_scr h hS (by omega)
  have he : callEntry (c1620.envAt k g st.data) lf.stop = some (Kraken.Labels.label! coreReserveSym) := by
    rw [hstop]; rfl
  refine (Balance.At2.callStep (Stp := AtStop) hA hok hl he (hres σ ⟨BitVec.ofNat 64 len, g 1035⟩) hdr
    (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ InRange (g 1035) (16 * len) q ∨
      (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := BaseB rt S σ0 m0 a c1621 Q1621) (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => h.imp (fun h => ⟨_, h⟩) id
  obtain ⟨σ', h', hpost, hraw, hroom, hcap', -, hbl', hby, hlive, hmv, hno, -, hdf2⟩ := hq2
  dsimp only at hroom hby hlive hmv
  rw [hrsi, hrdx, toNat_ofNat_lt hlen64, show (BitVec.ofNat 64 1).toNat = 1 from rfl] at hroom
  rw [hrsi, toNat_ofNat_lt hlen64] at hby
  rw [hrdi] at hraw hno hpost
  have hcap'0 : h'.cap ≠ 0 := fun he => by
    rw [he, show (0 : BitVec 64).toNat = 0 from rfl] at hroom
    omega
  have hblk' : h'.block 16 = [(h'.ptr, 16 * h'.cap.toNat)] := block_pos hcap'0
  rw [hblk16] at hpost hlive hmv
  rw [hblk'] at hlive hmv hbl'
  -- the gift: the `RawVecInner` in the frame, or the old buffer
  have hGs : ∀ q, (InRange (fb + BitVec.ofNat 64 280) 16 q ∨
      ProverAsm.Statement.Commit.X64.InRegions [(g 1035, 16 * len)] q) →
      InRange (fb + BitVec.ofNat 64 280) 16 q ∨ InRange (g 1035) (16 * len) q := fun q hq => hq.imp_right fun hq => by
    obtain ⟨r, hr, hin⟩ := hq
    rw [List.mem_singleton] at hr
    subst hr
    exact hin
  have hcall := rt_call_eff_mix (B := c1621)
    (g' := cb1620.ghosts c1620 lf.S (c1620.envAt k g st.data) st2.data) (p := 7) h hSr hA h0 hrsp1 hk1 hs1.1 hpost
    (Gx := InRange (g 1035) (16 * len)) (clim := [(0, 280, 296)])
    (fun q hq => (hGs q hq).imp_left fun hq => by
      rw [inRange_iff (by rw [hfr 280 (by omega)]; omega), hfr 280 (by omega)] at hq
      exact ⟨(0, 280, 296), List.mem_singleton_self _, fb, fsz + 72, hb0, hq.1, by dsimp only; omega⟩)
    hsrc
    (fun r b n hr j hj hc => by
      rcases Nat.lt_or_ge r 7 with h7 | h7
      · have := old_byte h hS hreg h7 hr j hj
        exact not_src this.1 this.2 (hsrc _ hc)
      · exact (no_new rfl h7 hr).elim)
    (fun r b n hr j hj => RegOk.bytes h hS hreg hs1.1 hs1.2.2.1 hr hj)
  -- the state's facts after the call
  rw [hL] at hs1
  obtain ⟨hs2, hkeep⟩ := StateB.regrow (b' := h'.ptr) (n' := 16 * h'.cap.toNat) h hSr hrsp1 hs1 hpost
    (fun q hq => (hGs q hq).imp_left fun hq => by
      obtain ⟨j, hj, rfl⟩ := hinR q hq
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frame_scr h hS (by omega))
    (fun q hq ho => (hGs q hq).resolve_left fun hq' => hno q ⟨_, List.mem_singleton_self _, hq'⟩ ho)
    (by omega) (by rw [hlive]; rfl)
    (fun j hj => by
      rcases hmv with he | hH
      · simp only [List.cons.injEq, Prod.mk.injEq, and_true] at he
        obtain ⟨he1, he2⟩ := he
        rw [he1]
        refine .inr (.inr ?_)
        rw [he2] at hj
        rw [inRange_iff hnwB, toNat_add_ofNat _ _ (by unfold NoWrap at hnwB; omega)]
        omega
      · obtain ⟨-, -, hH⟩ := hH _ List.mem_cons_self
        exact ((hH j hj).1).imp_right fun h => h.imp_right fun ⟨r, hr, hin⟩ => by
          rw [List.mem_singleton] at hr
          subst hr
          exact hin)
  -- the ghosts after the call
  set g' := cb1620.ghosts c1620 lf.S (c1620.envAt k g st.data) st2.data with hg'
  have gv : ∀ j, g' j = gC [(32, .var 36), (33, .var 38), (34, .var 39), (35, .var 40), (36, .var 41)] []
      [(0, 280, 1034), (0, 288, 1035)] (c1620.envAt k g st.data) st2.data j := fun j => by
    show gC (sigmaOf c1620 cb1620.B lf.S (exOf cb1620.res cb1620.resM)) cb1620.res cb1620.resM _ _ j = _
    rw [hσ]
    rfl
  have hg : ∀ j < 31, g' j = g j := fun j hj => gC_low hlow hex _ _ hj
  have g1034 : g' 1034 = BitVec.ofNat 64 h'.cap.toNat := by
    rw [gv]
    show word st2.data.dmem ((c1620.envAt k g st.data).base 0 + BitVec.ofNat 64 280) = _
    rw [Env.base_eq hb0]
    exact word_of_usizeAt (usizeAt_of_wordAt hraw.1 h'.cap.isLt)
  have g1035 : g' 1035 = h'.ptr := by
    rw [gv]
    show word st2.data.dmem ((c1620.envAt k g st.data).base 0 + BitVec.ofNat 64 288) = _
    rw [Env.base_eq hb0]
    have := hraw.2
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add] at this
    rw [word_of_usizeAt (usizeAt_of_wordAt this h'.ptr.isLt), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hregB : RegOk σ0 S m0 c1621 entryB g' ((h'.ptr, 16 * h'.cap.toNat) :: L0) :=
    regOkB_of h hA (extA := []) (List.append_nil _).symm rfl hg (List.append_nil _).symm
      fun r b n h7 hb => (no_new rfl h7 hb).elim
  have h0B : (c1621.envAt k g' st2.data).regions[0]? = some (fb, fsz + 72) := by
    show (c1621.regions _)[0]? = _
    rw [Cut.regions_get, show c1621.rs = rsF from rfl, rsF_eq]
    simp only [List.getElem?_cons_zero, Option.map_some, hg 17 (by decide), h17]
  have hnwN : NoWrap h'.ptr (16 * h'.cap.toNat) := (hbl' _ List.mem_cons_self).2.2
  refine ⟨hcall, fun q hq => by simp [cb1620] at hq,
    freshB h hS hregB hs2.2.2.1 (fun q hq => by simpa using List.all_eq_true.mp (by decide : c1621.rs.all (0 < ·.2) = true) q hq)
      (fun r h7 hr => absurd hr (by show ¬r < 7; omega))
      (fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim),
    (fun _ hq => by cases hq), fun q hq => alignF_ok h hS h0B q hq, hdf2,
    fun j hj => (hg _ (by omega)).trans (hargs j hj), σ', (h'.ptr, 16 * h'.cap.toNat) :: L0, hs2, hregB, L0, p,
    ks, i, h'.cap.toNat,
    ⟨by rw [g1035], ⟨(Scan.keep (i := 0) ⟨hblks.1, hblks.2.1, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      hkeep).1, hblks.2.1, hblks.2.2⟩, hpos0, by omega, hcap',
      by rw [g1035]; exact hpr.move hby (by unfold NoWrap at hnwN ⊢; omega)⟩,
    hi, hk4, by omega, g1034, by rw [gv]; exact h31, by rw [gv]; exact h36, by rw [gv]; exact h41,
    by rw [gv]; exact h38, by rw [gv]; exact h39, by rw [gv]; exact h40r,
    hbg.keep (by rw [gv]; rfl) (by rw [gv]; rfl)⟩


/-- **The buffer full** (`c1620`): after `do_reserve_and_handle`, the room for block `i`'s pair, or a stop. -/
theorem step_c1620 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hres : ReserveSpecFor coreReserveSym 16 8 true rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1620 (BaseB rt S σ0 m0 a c1620 Q1620) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1621
      (BaseB rt S σ0 m0 a c1621 Q1621) g st) ∨ AtStop st) st := by
  have hw := w1620_ok
  rw [w1620] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1620 ⟨rfl, trivial⟩
    ⟨fun st' hl => e1620_1621 h hSr hres hA h1 hl rfl, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
