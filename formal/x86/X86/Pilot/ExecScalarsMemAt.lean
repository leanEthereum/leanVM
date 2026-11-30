module

public import X86.Pilot.ExecScalarsMemKeep
public import X86.Pilot.ExecScalarsMemSpec
public import X86.Spec.Bytes
public import X86.Cfg.Tac2

/-!
# `cpu::execute::execute_scalars`: a `Mem` callee called from the loop

A call from the loop runs with RSP at `F8 m` (the frame and its return slot); the callee's window is the callees'
stack `WinM m` below the frame. `frSt st d1`: a call leaf's memory under the caller's registers, where `Body` holds
(`keep_scr`). `memCallAt_of`: a `Mem` callee's entry facts (`MemCallAt`) from `Body`; `ret_body`: `Body` after it
(`keep_mem`); `fr_call`, `walk_agree`: frame bytes kept by a callee or a walk.
-/

namespace X86.Pilot.ExecScalarsMemAt

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemKeep X86.Pilot.ExecScalarsMemSpec

@[expose] public section

/-- A word written whole, read as a `u32`: its low 32 bits. -/
theorem u32_of_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 2 ^ 32)
    (h : word d a = BitVec.ofNat 64 v) : u32 d a = v := by
  have h4 := X86.Sym.loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
    rw [hb]
    rfl
  have b0 := byteOf_word hm h (i := 0) (by decide)
  have b1 := byteOf_word hm h (i := 1) (by decide)
  have b2 := byteOf_word hm h (i := 2) (by decide)
  have b3 := byteOf_word hm h (i := 3) (by decide)
  have u : ∀ x : Nat, (UInt8.ofNat x).toNat = x % 256 := fun x => by simp
  unfold u32 wordN
  rw [h4, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, X86.Sym.ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast,
    Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat, b0, b1, b2, b3, u]
  omega

variable [AllocModel]

/-- The frame with its return slot: RSP at a call from the loop. -/
def F8 (m : MachineData) : BitVec 64 := R 1744 m

/-- The callees' stack below the frame. -/
def WinM (m : MachineData) (q : BitVec 64) : Prop := InRange (Wn m) (stack + cStk) q

/-- A call leaf's machine `d1` under the caller's registers. -/
def frSt (st : MachineState) (d1 : MachineData) : MachineState := ⟨{ d1 with regs := st.data.regs }, st.pc⟩

/-- A walk's writes `lim` (region offsets from `F8`) miss the frame bytes `[o, o + n)`. -/
def offL (lim : List (Nat × Nat × Nat)) (o n : Nat) : Bool :=
  lim.all fun p => decide (p.2.2 ≤ 8 + o) || decide (8 + o + n ≤ p.2.1)

/-- A walk's writes `lim` are the return slot or frame scratch. -/
def inScr8 (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun p => decide (p.2.2 ≤ 8) ||
    (decide (8 ≤ p.2.1) && scrR.any fun r => decide (r.1 + 8 ≤ p.2.1) && decide (p.2.2 ≤ r.1 + r.2 + 8))

section
variable {m : MachineData} (hs : Stk (1736 + cStk) m)
include hs

theorem f8_nat : (F8 m).toNat = (rspOf m).toNat - 1744 :=
  toNat_below (by have := hs.sp; have : cStk = 4096 := rfl; omega)

theorem f8_at (o : Nat) : F8 m + BitVec.ofNat 64 (8 + o) = at' (Fr m) o := by
  have e1 := f8_nat hs
  have e2 := fr_nat hs
  have hF := fr_nw hs
  have := hs.sp
  have : cStk = 4096 := rfl
  apply BitVec.eq_of_toNat_eq
  unfold at'
  by_cases ho : (Fr m).toNat + o < 2 ^ 64
  · rw [X86.Sym.toNat_add_ofNat _ _ (by omega), X86.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, e1, e2]
    omega

theorem f8_add : F8 m + BitVec.ofNat 64 8 = Fr m := by
  have h := f8_at hs 0
  rwa [at0] at h

theorem w_call {d1 : MachineData} (hr : rspOf d1 = F8 m) : W (cStk - 8) d1 = Wn m := by
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have := hs.sp
  have : cStk = 4096 := rfl
  apply BitVec.eq_of_toNat_eq
  unfold W
  rw [toNat_below (by rw [hr, e1]; omega), hr, e1]
  rw [e2]
  omega

theorem win_eq {d1 : MachineData} (hr : rspOf d1 = F8 m) : Win d1 = WinM m := by
  funext q
  unfold Win WinM
  rw [w_call hs hr]

/-- The frame with its return slot is data memory where `Body` holds. -/
theorem f8_map {S : Sem} {GR : GRep S} {st : MachineState} (bd : Body GR m st) :
    Mapped st.data.dmem (F8 m) 1752 ∧ NoWrap (F8 m) 1752 := by
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hW := hs.wNw
  unfold NoWrap at hW
  change (Wn m).toNat + _ ≤ _ at hW
  have e : Wn m + BitVec.ofNat 64 (stack + cStk - 8) = F8 m := by
    apply BitVec.eq_of_toNat_eq
    rw [X86.Sym.toNat_add_ofNat _ _ (by omega_only [hW, hc])]
    omega_only [e1, e2, hsp, hc]
  refine ⟨?_, by unfold NoWrap; omega_only [e1, e2, hsp, hc, hW]⟩
  rw [← e]
  exact (hs.wMap.shift (by omega_only [hc])).of_kept bd.cf.kept

omit hs [AllocModel] in
theorem agree_trans {d d1 d2 : DataMem} {a : BitVec 64} {n : Nat} (h1 : Agree d d1 a n) (h2 : Agree d1 d2 a n) :
    Agree d d2 a n := fun i hi => (h2 i hi).trans (h1 i hi)

/-- A frame byte is not in the callees' stack. -/
theorem winM_fr {o n i : Nat} (hon : o + n ≤ 1744) (hi : i < n) : ¬WinM m (at' (Fr m) o + BitVec.ofNat 64 i) := by
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have hF := fr_nw hs
  have := hs.sp
  have hW := (win_facts hs).1
  unfold NoWrap nWn at hW
  unfold WinM at'
  rw [X86.Sym.inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- A frame byte is in the stack window. -/
theorem fr_win {o n i : Nat} (hon : o + n ≤ 1744) (hi : i < n) :
    InRange (Wn m) nWn (at' (Fr m) o + BitVec.ofNat 64 i) := by
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have hF := fr_nw hs
  have hsp := hs.sp
  have hW := (win_facts hs).1
  unfold NoWrap at hW
  unfold at'
  rw [X86.Sym.inRange_iff hW, BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)]
  unfold nWn
  omega

/-- Frame bytes apart from another frame range. -/
theorem fr_apart {o n o2 n2 i : Nat} (hon : o + n ≤ 1744) (ho2 : o2 + n2 ≤ 1744)
    (hd : o + n ≤ o2 ∨ o2 + n2 ≤ o) (hi : i < n) :
    ¬InRange (at' (Fr m) o2) n2 (at' (Fr m) o + BitVec.ofNat 64 i) := by
  have hF := fr_nw hs
  unfold at'
  rw [inRange_add_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- A frame byte is no byte of the `Mem`'s blocks. -/
theorem fr_notInMem {S : Sem} {GR : GRep S} {st : MachineState} (bd : Body GR m st) {o n i : Nat}
    (hon : o + n ≤ 1744) (hi : i < n) : ¬InMem st.data.dmem (at' (Fr m) 272) (at' (Fr m) o + BitVec.ofNat 64 i) :=
  fun h => by
    have := win_some bd (fr_win hs hon hi)
    rw [inMem_fresh bd h] at this
    exact absurd this (by decide)

omit hs [AllocModel] in
/-- A walk's narrow load of a region. -/
theorem match_wordN [Labels] {env : X86.Sym.Env} {S : X86.Sym.SState} {d : MachineData} (hm : X86.Sym.Match env S d)
    (hwf : env.WF) {r o n sz sz' : Nat} {b : BitVec 64} (hr : S.regions[r]? = some sz)
    (hb : env.regions[r]? = some (b, sz')) (hle : o + n ≤ sz) (hn : n ≤ 8) :
    wordN d.dmem (b + BitVec.ofNat 64 o) n = (X86.Sym.loadSym S.mem r o n).eval env := by
  have h := hm.read hwf hr hle hn
  rw [X86.Sym.Env.base_eq hb] at h
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A walk's writes (`frR`'s form from `F8`) are scratch. -/
theorem scr_of8 {lim : List (Nat × Nat × Nat)} (hl : inScr8 lim = true) {q : BitVec 64}
    (hq : ∃ p ∈ lim, (F8 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + p.2.2) : Scr m q := by
  obtain ⟨p, hp, h1, h2⟩ := hq
  have e1 := f8_nat hs
  have e2 := fr_nat hs
  have e3 := wn_nat hs
  have hF := fr_nw hs
  have := hs.sp
  have : cStk = 4096 := rfl
  have hb := List.all_eq_true.mp hl p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases hb with hb | ⟨hb8, hb⟩
  · refine .inr ?_
    have hW := (win_facts hs).1
    unfold NoWrap nWn at hW
    rw [X86.Sym.inRange_iff (by omega)]
    omega
  · obtain ⟨⟨lo, len⟩, hr, hb'⟩ := List.any_eq_true.mp hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
    have hle : lo + len ≤ 1744 := scrR_le _ hr
    refine .inl ⟨(lo, len), hr, ?_⟩
    unfold at'
    rw [inRange_add_iff (by dsimp only; omega)]
    dsimp only at hb' ⊢
    omega

/-- **Frame bytes a walk does not write** (`offL`). -/
theorem walk_agree {d d1 : DataMem} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d d1 fun q => ∃ p ∈ lim, (F8 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + p.2.2)
    {o n : Nat} (hon : o + n ≤ 1744) (hl : offL lim o n = true) : Agree d d1 (at' (Fr m) o) n := fun i hi => by
  have e1 := f8_nat hs
  have e2 := fr_nat hs
  have hF := fr_nw hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have eq : (at' (Fr m) o + BitVec.ofNat 64 i).toNat = (Fr m).toNat + (o + i) := by
    unfold at'
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)]
  refine hf _ fun hx => ?_
  obtain ⟨p, hp, h1, h2⟩ := hx
  have hb := List.all_eq_true.mp hl p hp
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
  rw [eq] at h1 h2
  omega_only [e1, e2, hsp, hc, h1, h2, hb, hi, hon]

/-- **A `Mem` callee's entry facts** at a call leaf `d1` whose memory, under the caller's registers, holds `Body`. -/
theorem memCallAt_of {S : Sem} {GR : GRep S} {st : MachineState} (bd : Body GR m st) {d1 : MachineData}
    (hd : d1.dmem = st.data.dmem) (hdf : d1.df = st.data.df) (hr : rspOf d1 = F8 m) :
    MemCallAt d1 (at' (Fr m) 272) := by
  have hrep := bd.rep
  have hw := w_call hs hr
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have e3 := f8_nat hs
  have hsp := hs.sp
  have hF := fr_nw hs
  have hc : cStk = 4096 := rfl
  obtain ⟨hWn, hWg⟩ := win_facts hs
  unfold NoWrap nWn at hWn
  unfold Apart nWn at hWg
  have hfm : Mapped st.data.dmem (Fr m) 1744 := (fr_map hs).1.of_kept bd.cf.kept
  have eM : (at' (Fr m) 272).toNat = (Fr m).toNat + 272 := X86.Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, e3]; omega_only [hsp, hc]
  · rw [hw, hd]; exact (hs.wMap.mono (by omega_only [hc])).of_kept bd.cf.kept
  · rw [hw]; unfold NoWrap; omega_only [hWn, hc]
  · rw [hw]; unfold Apart; omega_only [hWg, hc]
  · rw [hdf, bd.cf.df]; exact hs.df
  · rw [hd]
    exact ⟨hrep.pages, hrep.used, by rw [e296]; exact hrep.links, by rw [at_add]; exact hrep.chains,
      by rw [at_add]; exact hrep.edges, by rw [at_add]; exact hrep.unread, (List.pairwise_append.mp hrep.apart).1,
      fun b hb h0 => hrep.own b (List.mem_append_left _ hb) h0, by rw [e296]; exact hrep.half,
      fun b hb h0 => hrep.gh b (List.mem_append_left _ hb) h0⟩
  · rw [hd]; exact hfm.shift (by decide)
  · unfold NoWrap; rw [eM]; omega_only [hF]
  · rw [hw]; unfold Apart; rw [eM]; omega_only [e1, e2, hsp, hc]
  · unfold Apart; rw [eM]; omega_only [e1, e2, hsp, hc, hWg, hF]
  · rw [hw, hd]
    intro b hb h0
    exact (hrep.win b (List.mem_append_left _ hb) h0).mono (Nat.le_refl _) (by unfold nWn; omega_only [hc])
  · rw [hd]
    intro b hb h0
    have h := hrep.win b (List.mem_append_left _ hb) h0
    unfold Apart nWn at h
    unfold Apart
    rw [eM]
    omega_only [h, e1, e2, hsp, hc, hF]
  · rw [hr, e3]
    have := bd.al
    omega_only [this, hsp, hc]

end

theorem memEff_mono {d d' : DataMem} {M : BitVec 64} {X Y : BitVec 64 → Prop} {mw : MemW}
    (he : MemEff d d' M X mw) (h : ∀ q, X q → Y q) : MemEff d d' M Y mw :=
  ⟨he.dec, he.inv, he.same.mono fun q hq => by
    rcases hq with hq | hq | hq | hq | hq
    · exact .inl hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl (h q hq)))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq))), he.new, he.live, he.kept⟩

/-- **`Body` after a `Mem` callee** writing scratch bytes besides the `Mem`. -/
theorem ret_body {S : Sem} {GR : GRep S} {m : MachineData} {st st2 : MachineState} {mw : MemW}
    {x : MemW × S.G × AdvW} {tr : TrW} (bd : Body GR m st) (hd : DecAt GR m st.data.dmem x tr)
    {X : BitVec 64 → Prop} (he : MemEff st.data.dmem st2.data.dmem (at' (Fr m) 272) X mw)
    (hX : ∀ q, X q → Scr m q)
    (hdf : st2.data.df = st.data.df) (hrsp : rspOf st2.data = Fr m) :
    Body GR m st2 ∧ DecAt GR m st2.data.dmem (mw, x.2.1, x.2.2) tr :=
  keep_mem bd (memEff_mono he hX) hd hdf (hrsp.trans bd.rsp.symm)

/-- **Frame bytes a `Mem` callee keeps**: outside the `Mem`'s header and its extra writes. -/
theorem fr_call {S : Sem} {GR : GRep S} {m : MachineData} {st st2 : MachineState} {mw : MemW}
    {X : BitVec 64 → Prop} (bd : Body GR m st) (he : MemEff st.data.dmem st2.data.dmem (at' (Fr m) 272) X mw)
    {o n : Nat} (hon : o + n ≤ 1744) (hh : o + n ≤ 272 ∨ 416 ≤ o)
    (hX : ∀ i < n, ¬X (at' (Fr m) o + BitVec.ofNat 64 i)) : Agree st.data.dmem st2.data.dmem (at' (Fr m) o) n :=
  fun i hi => by
  have hs := bd.stk
  have hF := fr_nw hs
  have hq : InRange (Wn m) nWn (at' (Fr m) o + BitVec.ofNat 64 i) := by
    have e1 := fr_nat hs
    have e2 := wn_nat hs
    have hsp := hs.sp
    have hW := (win_facts hs).1
    unfold NoWrap at hW
    unfold at'
    rw [X86.Sym.inRange_iff hW, BitVec.add_assoc, ← BitVec.ofNat_add, X86.Sym.toNat_add_ofNat _ _ (by omega)]
    unfold nWn
    omega
  refine he.same _ fun h => ?_
  rcases h with h | h | h | h | h
  · unfold at' at h
    rw [inRange_add_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
      X86.Sym.toNat_add_ofNat _ _ (by omega)] at h
    omega
  · have := win_some bd hq
    rw [inMem_fresh bd h] at this
    exact absurd this (by decide)
  · exact hX i hi h
  · have := bd.cf.kept _ (win_some bd hq)
    rw [h] at this
    exact absurd this (by decide)
  · exact win_notBase hs hq h

end

end X86.Pilot.ExecScalarsMemAt
