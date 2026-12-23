module

public import ProverAsm.Bus.X64.Balance.Start
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Cfg.RtMix

/-!
# `leaf::prove_balance`: calls from a cut

What every call of `prove_balance` into the runtime or the C library needs, for any cut whose region 0 is the frame
(`(17, fsz + 72)`, RSP 8 into it), entered from a state `m0` with `BalancePre`:

- `base17`: the frame's base is `fsz` below the entry's RSP; `call_rsp` a call leaf's RSP, the callee's entry;
- `frame_entry`: the frame's bytes are data memory at the entry, not the runtime's, not outer memory;
- `callee_stack`, `callee_out`, `callee_rtPre`: a callee entered at the frame's base with `Sr` bytes of stack:
  its stack is the function's, outer memory, and `RtPre` holds there for the runtime at `σ` (`RtAt`);
- `frame_lim`, `rtAt_leaf`: a leaf's writes to the frame below the return address keep the runtime (`RtAt`);
- `rt_call_eff`: a call into the runtime's `RtPost` as the callee's effect (`CallEff`); `rt_call_eff_mix` when part
  of the gift lies outside the cut's regions (`CallEff.of_rtpost_mix`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- The entry's runtime precondition. -/
theorem pre_rt (h : BalancePre rt S σ0 T pool wp cell sc a m0) : RtPre rt S σ0 m0 := (pre_frame h).2.1

/-- The stack's bounds at the entry. -/
theorem stack_facts (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 72 ≤ 2 ^ 64 :=
  ⟨(pre_rt h).1.1, (pre_frame h).2.2.2.1⟩

/-- **The frame's bytes**, from `fsz` below the entry's RSP to 72 above it: data memory at the entry, none of the
runtime's, none of the outer memory. -/
theorem frame_entry (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {i : Nat} (hi : i < fsz + 72) :
    (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i)).isSome ∧
      ¬σ0.own (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) ∧
      ¬Out σ0 S pool wp T sc a m0 (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i) := by
  have hx := (start_facts h hS).1 _ List.mem_cons_self
  exact ⟨hx.2.1 i hi, fun ho => hx.2.2 i hi (.inl ho), hx.2.2 i hi⟩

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

/-- A callee's stack, entered `fsz` bytes below the entry's RSP with `Sr` bytes, is the function's, below the
frame's return slot. -/
theorem callee_stack (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {p : BitVec 64} (hp : scratchRet d Sr p) :
    scratchRet m0 S p ∧ p.toNat < (rspOf m0).toNat - fsz + 8 := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  unfold scratchRet at hp ⊢
  rw [hd] at hp
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - fsz - Sr := by
    rw [toNat_sub_ofNat (by omega), hf]
  rw [inRange_iff (by omega), h3] at hp
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack is the function's outer memory. -/
theorem callee_out (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {p : BitVec 64} (hp : scratch d Sr p) : Out σ0 S pool wp T sc a m0 p := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  unfold scratch at hp
  rw [hd] at hp
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - fsz - Sr := by
    rw [toNat_sub_ofNat (by omega), hf]
  rw [inRange_iff (by omega), h3] at hp
  refine .inr (.inl ?_)
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- A callee's scratch stack (RSP `fsz` below the entry's) is the function's stack below the frame. -/
theorem scratch_below (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {p : BitVec 64} (hp : scratch d Sr p) :
    scratchRet m0 S p ∧ p.toNat < (rspOf m0).toNat - fsz := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have hf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  have hs : scratchRet d Sr p := by
    unfold scratch at hp; unfold scratchRet
    rw [hd] at hp ⊢
    have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - fsz - Sr := by
      rw [toNat_sub_ofNat (by omega), hf]
    rw [inRange_iff (by omega), h3] at hp ⊢
    omega
  refine ⟨(callee_stack h hSr hd hs).1, ?_⟩
  unfold scratch at hp
  rw [hd] at hp
  have h3 : (rspOf m0 - BitVec.ofNat 64 fsz - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - fsz - Sr := by
    rw [toNat_sub_ofNat (by omega), hf]
  rw [inRange_iff (by omega), h3] at hp
  omega

/-- A byte of the entry's data memory, none of the runtime's then, is none of the runtime's at `σ`. -/
theorem entry_not_own {σ : RtState} {d : MachineData} (hrt : RtAt rt σ0 m0 σ d) {p : BitVec 64}
    (hm : (m0.dmem.get? p).isSome) (hn : ¬σ0.own p) : ¬σ.own p := fun ho => by
  rcases hrt.2.2 p ho with h | h
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- **A callee's runtime precondition**, entered `fsz` bytes below the entry's RSP with `Sr` bytes of stack. -/
theorem callee_rtPre (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {σ : RtState}
    {d : MachineData} (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) (hk : Kept m0.dmem d.dmem)
    (hrt : RtAt rt σ0 m0 σ d) : RtPre rt Sr σ d := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hpre := pre_rt h
  have hfz : fsz = 2464 := rfl
  have hf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  refine ⟨⟨by rw [hd, hf]; omega, by rw [hd, hf]; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1.1,
    fun p hp ho => ?_, hrt.2.1.2, fun l hl i hi hs => hpre.2.2.2.2.2 l hl i hi (callee_stack h hSr hd hs).1⟩
  · have := hk _ (hpre.1.2.2 (S - fsz - Sr + i) (by omega))
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz - Sr + i) =
        rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [hd, toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
        toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega), hf]; omega), toNat_sub_ofNat (by omega), hf]
      omega
    rwa [he] at this
  · obtain ⟨hs, -⟩ := callee_stack h hSr hd hp
    unfold scratchRet at hs
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0] at hs
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := p) (n := S + 8)
      (by rw [toNat_sub_ofNat hS0]; omega) (by rw [toNat_sub_ofNat hS0]; omega)
    exact entry_not_own hrt (hpre.1.2.2 i hi) (hpre.2.2.2.1 _ (by
      unfold scratchRet
      rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega),
        toNat_sub_ofNat hS0]
      omega)) ho

end

section
variable [Host] {k : Nat} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {a : BalanceArgs}
  {m0 : MachineData}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The frame's base**: `fsz` below the entry's RSP. -/
theorem base17 (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st) : g 17 = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [← hA.fixed.base]; bv_omega

/-- Region 0 of a cut whose first region is the frame. -/
theorem region0 (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st) (h0 : c.rs[0]? = some (17, fsz + 72)) {d : MachineData} :
    (c.envAt k g d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72) := by
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, h0, Option.map_some, base17 hA]

/-- **A call leaf's RSP** (the return slot, offset 0 of the frame): the callee's entry, `fsz` below the entry's. -/
theorem call_rsp (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st) (h0 : c.rs[0]? = some (17, fsz + 72))
    {Sy : SState} {d : MachineData} (hm : Match (c.envAt k g st.data) Sy d) (hr : Sy.reg .rsp = some (.ptr 0 0)) :
    rspOf d = rspOf m0 - BitVec.ofNat 64 fsz := by
  rw [show rspOf d = _ from hm.regs .rsp _ hr]
  show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
  rw [Env.base_eq (region0 hA h0)]
  exact BitVec.add_zero _

/-- **A call into the runtime from a cut**, entered at the frame's base with `Sr` bytes of stack, the runtime at
`σ`: its effect (`CallEff`), when each byte of the cut's regions is none of the runtime's and is the frame's or off
the entry's stack, and the gift `G` is outer memory or was not data memory. -/
theorem rt_call_eff {rt : Runtime} {Sr : Nat} {cell : BitVec 64}
    {a : BalanceArgs} (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st) (h0 : c.rs[0]? = some (17, fsz + 72)) {st1 : MachineState}
    (hd : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 fsz) (hk1 : Kept st.data.dmem st1.data.dmem)
    {σ σ' : RtState} (hrt : RtAt rt σ0 m0 σ st1.data) {G : BitVec 64 → Prop} {d2 : MachineData}
    (hpost : RtPost rt Sr σ σ' G st1.data d2) (hG : ∀ p, G p → Out σ0 S pool wp T sc a m0 p ∨ Unm m0 p)
    (hGr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬G (b + BitVec.ofNat 64 i))
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬σ.own (b + BitVec.ofNat 64 i) ∧ (r = 0 ∨ ¬scratchRet m0 S (b + BitVec.ofNat 64 i)))
    {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)} :
    CallEff (c.envAt k g st.data) (Out σ0 S pool wp T sc a m0) m0 B g' p clim
      (fun q => σ.own q ∨ scratch st1.data Sr q ∨ G q ∨ (st1.data.dmem.get? q).isNone) st1.data d2 := by
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  refine CallEff.of_rtpost hpost hk0 (fun q hq => (hrt.2.2 q hq).imp_left .inl)
    (fun q hq => .inl (callee_out h hSr hd hq)) hG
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

/-- **A call into the runtime from a cut whose gift is partly outside the cut's regions**, entered at the frame's
base with `Sr` bytes of stack: its effect, when the gift `G` lies in the call's ranges `clim` or in `Gx`, whose bytes
were the runtime's at the entry or not data memory and are none of the cut's regions'. -/
theorem rt_call_eff_mix {rt : Runtime} {Sr : Nat} {cell : BitVec 64} (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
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

/-- **A byte of the frame's range below the return address** (`(0, 0, fsz)` of a cut whose region 0 is the frame) is
the entry's stack and none of the runtime's at the entry. -/
theorem frame_lim {rt : Runtime} {cell : BitVec 64}
    {a : BalanceArgs} (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st) (h0 : c.rs[0]? = some (17, fsz + 72)) {d : MachineData}
    {p : BitVec 64} (hp : InLim (c.envAt k g d) [(0, 0, fsz)] p) :
    scratchRet m0 S p ∧ (m0.dmem.get? p).isSome ∧ ¬σ0.own p := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
  simp only [List.mem_singleton] at hq
  subst hq
  rw [region0 hA h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hf := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  simp only at h1 h2
  rw [hf] at h1 h2
  have he := eq_add_dist (b := rspOf m0 - BitVec.ofNat 64 fsz) (p := p) (by rw [hf]; omega)
  rw [hf] at he
  obtain ⟨hm, hn, -⟩ := frame_entry h hS (i := p.toNat - ((rspOf m0).toNat - fsz)) (by omega)
  rw [← he] at hm hn
  refine ⟨?_, hm, hn⟩
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0]
  omega

/-- **The runtime across a leaf that writes only the frame below the return address.** -/
theorem rtAt_leaf {rt : Runtime} {cell : BitVec 64}
    {a : BalanceArgs} (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st) (h0 : c.rs[0]? = some (17, fsz + 72)) {Sy : SState}
    {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, fsz)] = true)
    {σ : RtState} (hrt : RtAt rt σ0 m0 σ st.data) : RtAt rt σ0 m0 σ st'.data :=
  hrt.frame (hm.sameOutside_within hA.wf hw) (hm.kept_ro hA.wf)
    (fun p hp => by
      obtain ⟨-, hm0, hn⟩ := frame_lim h hS hA h0 hp
      exact entry_not_own hrt hm0 hn)
    fun l hl i hi hp => (pre_rt h).2.2.2.2.2 l hl i hi (frame_lim h hS hA h0 hp).1

/-- The runtime at the entry. -/
theorem rtAt_entry {rt : Runtime} {cell : BitVec 64}
    {a : BalanceArgs} (h : BalancePre rt S σ0 T pool wp cell sc a m0) : RtAt rt σ0 m0 σ0 m0 :=
  ⟨(pre_rt h).2.1, ⟨(pre_rt h).2.2.1, (pre_rt h).2.2.2.2.1⟩, fun _ h => .inl h⟩

end

theorem rsF_eq : rsF = [(17, fsz + 72), (5, 120), (18, 8), (19, 8), (20, 8), (21, 8), (22, 8)] := by decide

theorem labsF_eq : labsF = [(gotLabel "malloc", 2), (gotLabel "free", 3), (gotLabel "memcpy", 4),
    (gotLabel "memset", 5), (gotLabel "syscall", 6)] := by decide

section
variable [Host] {k : Nat} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {a : BalanceArgs}
  {m0 : MachineData} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut's first seven regions are the start's**, when its regions begin with `rsF` and its labels are
`labsF`: the frame's base is fixed, the result's is the entry's RDI, the GOT slots' their labels. -/
theorem regions_rsF (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF) {r : Nat} (hr : r < 7) :
    (c.regions g)[r]? = (startRegions m0)[r]? := by
  have hlab : ∀ l j, labsF.lookup l = some j → (c.envAt k g st.data).base j = (Kraken.Labels.label! l).toBitVec :=
    fun l j h => hA.m.labels l j (by show c.labels.lookup l = _; rw [hl]; exact h)
  have hreg : ∀ j < 7, (c.regions g)[j]? = rsF[j]?.map fun p => (g p.1, p.2) := fun j hj => by
    rw [Cut.regions_get, hrs, List.getElem?_append_left (by rw [rsF_eq]; simp; omega)]
  have hbase : ∀ j < 7, ∀ q, rsF[j]? = some q → (c.envAt k g st.data).base j = g q.1 := fun j hj q hq => by
    show ((c.regions g)[j]?.map (·.1)).getD 0 = _
    rw [hreg j hj, hq]
    rfl
  rw [hreg r hr]
  rw [rsF_eq] at hbase ⊢
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  · show some (g 17, fsz + 72) = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 72)
    rw [base17 hA]
  · show some (g 5, 120) = some (reg m0 .rdi, 120)
    rw [show g 5 = g Reg64.rdi.idx from rfl, hA.fixed.regs .rdi]
  · show some (g 18, 8) = _
    rw [show g 18 = _ from (hbase 2 (by decide) (18, 8) rfl).symm.trans (hlab (gotLabel "malloc") 2 rfl)]
    rfl
  · show some (g 19, 8) = _
    rw [show g 19 = _ from (hbase 3 (by decide) (19, 8) rfl).symm.trans (hlab (gotLabel "free") 3 rfl)]
    rfl
  · show some (g 20, 8) = _
    rw [show g 20 = _ from (hbase 4 (by decide) (20, 8) rfl).symm.trans (hlab (gotLabel "memcpy") 4 rfl)]
    rfl
  · show some (g 21, 8) = _
    rw [show g 21 = _ from (hbase 5 (by decide) (21, 8) rfl).symm.trans (hlab (gotLabel "memset") 5 rfl)]
    rfl
  · show some (g 22, 8) = _
    rw [show g 22 = _ from (hbase 6 (by decide) (22, 8) rfl).symm.trans (hlab (gotLabel "syscall") 6 rfl)]
    rfl




/-- **A byte is as at the entry** at a cut whose regions begin with the start's and whose dirty ranges lie in the
frame, the result or a born region, when it is neither the stack arguments' nor the result's, none of the runtime's,
off the stack, not outer memory and data memory at the entry. -/
theorem byte_kept {rt : Runtime} {cell : BitVec 64} {a : BalanceArgs}
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c P g st) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF)
    (hd : ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ c.born ∧ ∃ j n, c.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n)) {p : BitVec 64}
    (hreg : ¬InRegions [(off (rspOf m0) 8, 64), (reg m0 .rdi, 120)] p) (hown : ¬σ0.own p)
    (hret : ¬scratchRet m0 S p) (hout : ¬Out σ0 S pool wp T sc a m0 p) (hmap : (m0.dmem.get? p).isSome) :
    st.data.dmem.get? p = m0.dmem.get? p := by
  have hnu : ¬Unm m0 p := fun hu => by
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none] at hu
    rw [hu] at hmap
    cases hmap
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  refine hA.frame p fun hx => ?_
  rcases hx with ⟨q, hq, b, sz, hb, h1, h2⟩ | hx | hx | hx
  · rcases hd q hq with ⟨h0, hq2⟩ | ⟨h0, hq2⟩ | ⟨hborn, j, n, hj, hq2⟩
    · rw [show (c.envAt k g st.data).regions = c.regions g from rfl, h0, regions_rsF hA hrs hl (by decide)] at hb
      simp only [startRegions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)] at h1 h2
      by_cases hlt : p.toNat < (rspOf m0).toNat + 8
      · refine hret ?_
        unfold scratchRet
        rw [inRange_iff (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat hS0]; omega),
          ProverAsm.Commit.X64.toNat_sub_ofNat hS0]
        omega
      · refine hreg ⟨_, List.mem_cons_self, ?_⟩
        rw [inRange_iff (by unfold off; rw [toNat_add_ofNat _ _ (by omega)]; omega)]
        unfold off
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
    · rw [show (c.envAt k g st.data).regions = c.regions g from rfl, h0, regions_rsF hA hrs hl (by decide)] at hb
      simp only [startRegions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine hreg ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      have := hA.wf.noWrap 1 _ _ (by rw [show (c.envAt k g st.data).regions = c.regions g from rfl,
        regions_rsF hA hrs hl (by decide)]; rfl)
      rw [inRange_iff this]
      omega
    · have hb' : (c.regions g)[q.1]? = some (g j, n) := by rw [Cut.regions_get, hj]; rfl
      rw [show (c.envAt k g st.data).regions = c.regions g from rfl, hb'] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨i, hi, rfl⟩ := addr_of_range (b := g j) (a := p) (n := n) (by omega) (by omega)
      rcases hA.born q.1 hborn _ _ hb' i hi with ho | hu
      · exact hout ho
      · exact hnu (by unfold Unm; rw [hu]; rfl)
  · rcases hx with ho | hu
    · exact hown ho
    · exact hnu hu
  · exact hout hx
  · exact hnu hx

/-- **An input is as at the entry** at a cut whose regions begin with the start's and whose dirty ranges lie in the
frame, the result or a born region: the inputs are none of these, of the heap part, nor outer memory. -/
theorem input_kept {rt : Runtime} {cell : BitVec 64} {a : BalanceArgs}
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c P g st) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF)
    (hd : ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ c.born ∧ ∃ j n, c.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n)) {p : BitVec 64} (hp : a.inputs p) :
    st.data.dmem.get? p = m0.dmem.get? p := by
  obtain ⟨hreg, hown, -, -, hret, hmap⟩ := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p hp
  refine byte_kept h hS hA hrs hl hd (fun ⟨r, hr, hq⟩ => hreg ⟨r, ?_, hq⟩) hown hret (input_not_out h hp) hmap
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self

end

/-! ## The entry's regions past the result: the sides' blocks and the tables -/

/-- The regions `BalancePre` names before the sides' blocks: the stack arguments, the result, the `ProverState`'s. -/
def preRs (m0 : MachineData) (a : BalanceArgs) : List (BitVec 64 × Nat) :=
  balanceArgs m0 ++ (reg m0 .rdi, 120) :: a.ps.regions (BitVec.ofNat 64 (stackArg m0 8))

/-- A byte of a range is in no range apart from it. -/
theorem not_inRange_of_apart {b b' p : BitVec 64} {n n' : Nat} (hap : Apart b n b' n') (hnw : NoWrap b n)
    (hnw' : NoWrap b' n') (hp : InRange b' n' p) : ¬InRange b n p := fun hq => by
  rw [inRange_iff hnw] at hq
  rw [inRange_iff hnw'] at hp
  unfold Apart at hap
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- **The entry's regions**, the sides' blocks and the tables among them. -/
theorem pre_regs (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    Regions σ0 m0 S (preRs m0 a ++ balanceBlocks m0 a ++
      ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.balanceRodata) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := h
  exact regions_left hreg

/-- **The entry's regions with the round constants**, which `duplex` reads. -/
theorem pre_regsRc (h : BalancePre rt S σ0 T pool wp cell sc a m0) :
    Regions σ0 m0 S (preRs m0 a ++ balanceBlocks m0 a ++
      ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.balanceRodata ++
        [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := h
  exact hreg

/-- The tables' regions are apart from the regions before them. -/
theorem tables_apart (h : BalancePre rt S σ0 T pool wp cell sc a m0) {x y : BitVec 64 × Nat}
    (hx : x ∈ preRs m0 a ++ balanceBlocks m0 a)
    (hy : y ∈ ProverAsm.Statement.tableRegions ProverAsm.Statement.Bus.balanceRodata) : Apart x.1 x.2 y.1 y.2 :=
  (List.pairwise_append.mp (pre_regs h).2).2.2 x hx y hy

/-- The sides' blocks are apart from the regions before them. -/
theorem blocks_apart (h : BalancePre rt S σ0 T pool wp cell sc a m0) {x y : BitVec 64 × Nat}
    (hx : x ∈ preRs m0 a) (hy : y ∈ balanceBlocks m0 a) : Apart x.1 x.2 y.1 y.2 :=
  (List.pairwise_append.mp (List.pairwise_append.mp (pre_regs h).2).1).2.2 x hx y hy

/-- **A range off the entry's stack is off a callee's**, entered at the frame's base. -/
theorem offStack_callee (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) {d : MachineData}
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {b : BitVec 64} {n : Nat} (ho : OffStack m0 S b n) :
    OffStack d Sr b n := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  refine ⟨ho.1, ?_⟩
  have h2 := ho.2
  unfold Apart at h2 ⊢
  rw [hd, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  rw [toNat_sub_ofNat hS0] at h2
  omega

/-- **A range off the entry's stack is apart from a frame slot** below the return address. -/
theorem offStack_slot (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {b : BitVec 64} {n : Nat}
    (ho : OffStack m0 S b n) {o w : Nat} (how : o + w ≤ fsz + 8) :
    Apart b n (rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) w := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hfz : fsz = 2464 := rfl
  have h2 := ho.2
  unfold Apart at h2 ⊢
  rw [toNat_sub_ofNat hS0] at h2
  rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  omega

/-- A byte of a range off the entry's stack is not on it. -/
theorem offStack_not_ret (h : BalancePre rt S σ0 T pool wp cell sc a m0) {b : BitVec 64} {n : Nat}
    (ho : OffStack m0 S b n) {i : Nat} (hi : i < n) : ¬scratchRet m0 S (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts h
  have hnw := ho.1
  have h2 := ho.2
  unfold NoWrap at hnw
  unfold Apart at h2
  rw [toNat_sub_ofNat hS0] at h2
  unfold scratchRet
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0, toNat_add_ofNat _ _ (by omega)]
  omega

end

end

end ProverAsm.Bus.X64.Balance
