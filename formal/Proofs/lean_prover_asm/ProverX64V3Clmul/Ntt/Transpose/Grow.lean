module

public import ProverX64V3Clmul.Ntt.Transpose.Regrow
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: the lines' growth

With fewer lines than the tile needs (`needOf`, `⌈len_tile / 8⌉`), `.L…_13` calls
`do_reserve_and_handle` past the capacity (`c98_c379`, through `ReserveSpecFor`) or goes to the
growth (`c98_c117`). At `c379` and `c117` (`PG`): the tile's facts, the old length `len` (ghost `69`)
with `8 · len` below the tile's length, the lines to add (ghost `70`), the scratch borrowed with lines
enough.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0
open ProverAsm.Statement.TranscriptTier (VecHdr BlocksLive InRegions NotOwned Moved stackRegion)
open ProverAsm.Statement.RawVec
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne inRange_one)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The lines a tile needs: `⌈chunk / 8⌉`. -/
def needOf (x : Ctx) : Nat := (x.c.chunk + 7) / 8

/-- **In the lines' growth** (`c379`, `c117`, `c132`): the tile's facts, the old length (ghost `j`:
`69`, then `73`), the tile longer than its words, the lines to add (ghost `70`), the scratch
borrowed at lines `l` enough for the tile, its length the old one, its buffer as `B` has it. -/
def PG [Kraken.Labels] (x : Ctx) (j : Nat) (B : BitVec 64 → Prop) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  TS x g d ∧ (g j).toNat * 8 < x.c.chunk ∧ g 70 = BitVec.ofNat 64 (needOf x - (g j).toNat) ∧
    ∃ l, RtIn x d l (g j).toNat (2 ^ 64 - 1) ∧ needOf x ≤ l.2 ∧ B l.1

end

public section

/-- The `RawVecInner` of lines `l`'s block: none without lines, else the lines'. -/
theorem block_hdrOf {l : BitVec 64 × Nat} (hl : l.2 < 2 ^ 64) :
    (hdrOf l).block 64 = if l.2 = 0 then [] else [lineBlock l] := by
  have e : (BitVec.ofNat 64 l.2).toNat = l.2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  by_cases h : l.2 = 0
  · simp [VecHdr.block, hdrOf, h]
  · have h' : ¬ BitVec.ofNat 64 l.2 = 0#64 := fun he ↦ h (by rw [← e, he]; rfl)
    simp [VecHdr.block, hdrOf, h, e, lineBlock, lineBytes, h']

/-- The lines to add, as the code computes them: `need - len`. -/
theorem v70_toNat [Kraken.Labels] {env : Env} {len c : Nat} (hl : (Sym.load 8 24 8).eval env = BitVec.ofNat 64 len)
    (h43 : env.vars 43 = BitVec.ofNat 64 c) (hc : c + 7 < 2 ^ 64) (hlen : len * 8 < 2 ^ 64)
    (hle : len ≤ (c + 7) / 8) : (v70S.eval env).toNat = (c + 7) / 8 - len := by
  have hn := needS_eval h43 hc
  show (needS.eval env - (Sym.load 8 24 8).eval env).toNat = _
  rw [hl, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn, len_toNat hlen]; omega), hn, len_toNat hlen]

/-- The callee's stack below a smaller RSP-relative bound is the larger one's. -/
theorem scratch_mono_le {m : MachineData} {S S' : Nat} (hS : S ≤ (rspOf m).toNat) (hle : S' ≤ S)
    {p : BitVec 64} (hp : scratch m S' p) : scratch m S p := by
  unfold scratch InRange at *
  have := p.isLt
  have := (rspOf m).isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hp ⊢
  rw [Nat.mod_eq_of_lt (show S' < 2 ^ 64 by omega)] at hp
  rw [Nat.mod_eq_of_lt (show S < 2 ^ 64 by omega)]
  omega

section
variable [Kraken.Labels] {x : Ctx}

/-- The frame's base. -/
theorem Ok.fb_toNat (hx : Ok x) : x.fb.toNat = x.rsp0.toNat - 176 := by
  have h := (hx.frameByte (i := 0) (by decide)).1
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h

/-- **The callees' stack at a call from the frame's base**: outer memory and the call's stack. -/
theorem Ok.calleeS (hx : Ok x) {d : MachineData} (hrsp : rspOf d = x.fb) {p : BitVec 64}
    (h : scratch d x.S p) : InRange x.lo (x.n - 176) p ∧ scratchRet x.m0 x.n p := by
  obtain ⟨h1, -, -⟩ := hx.n_toNat
  have hfb := hx.fb_toNat
  have hS : x.S + 56 ≤ (rspOf d).toNat := by
    rw [hrsp, hfb]; simp only [Ctx.n, tlmStack, tlmFrame] at h1; omega
  refine ⟨hx.calleeStack hrsp (scratch_mono_le hS (by omega) h), hx.calleeRet hrsp ?_⟩
  refine scratchRet_mono hS (S' := x.S) (by omega) ?_
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

/-- A byte of the call's stack is none of the runtime's memory at the entry. -/
theorem Ok.stackNotRtMem (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.n p) :
    ¬ RtMem x.σ0 x.T x.lines x.m0.dmem p := fun h ↦ by
  rcases h with h | h | ⟨i, hi, h⟩
  · exact hx.stackNotOwn hp h
  · have := hx.stackMapped hp
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact hx.scratchOff i hi p (.inr h) hp

omit [Kraken.Labels] in
/-- The `RawVecInner`'s bytes, the cell's from `8` to `24`, are a range of region `8`. -/
theorem inLim_cell8 {env : Env} (hb8 : env.regions[8]? = some (x.cell, 40))
    (hnw : NoWrap x.cell scratchCellBytes) {a : BitVec 64} (h : InRange (x.cell + 8#64) 16 a) :
    InLim env [(8, 8, 24)] a := by
  unfold NoWrap scratchCellBytes at hnw
  have e : (x.cell + 8#64).toNat = x.cell.toNat + 8 := toNat_add_ofNat _ 8 (by omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
  exact ⟨_, List.mem_singleton_self _, x.cell, 40, hb8, by dsimp only; omega, by dsimp only; omega⟩

end

section
variable [Host] {k : Nat} {x : Ctx}

/-- **`do_reserve_and_handle`'s call** from `.L…_13`, past the capacity: to `c379` with the lines
grown, or to a stop. -/
theorem c98_c379 (hx : Ok x) (hres : ReserveSpecFor pcsReserveSym lineBytes lineBytes true x.rt x.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hh x) c98 (PT x) g st (rtRel x.Rel))
    {l : BitVec 64 × Nat} {len : Nat} (hIn : RtIn x st.data l len 0) (hs : len * 8 < x.c.chunk)
    {st1 : MachineState} (hm : Match (c98.envAt k g st.data) w98.S8 st1.data)
    (hpc : Stop.Ok (c98.envAt k g st.data) k st1 (.call reserveLbl 379)) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ (∃ g', At2 k x.m0 176 x.Out (Hh x) c379 (PG x 69 fun _ ↦ True) g' st2 (rtRel x.Rel)) ∨
        AtStop st2) st1 := by
  obtain ⟨⟨hHG, hlo, hhi, hdone, hmo, -, hdf⟩, hVG⟩ := hA.p
  obtain ⟨σ, hrt0, hF0, hot0, hR⟩ := hIn
  let env := c98.envAt k g st.data
  have h0 := hx.tlsT
  have hb8 : env.regions[8]? = some (x.cell, 40) := by
    show some (g 29, 40) = _; rw [hHG.2.2.2.2.1]
  obtain ⟨hlen, -, -⟩ := cell_loads hb8 hF0
  have h43 : env.vars 43 = BitVec.ofNat 64 x.c.chunk := hVG.2.2.2.2.2.2.2.1
  have hnwL : l.1.toNat + 64 * l.2 ≤ 2 ^ 64 := hF0.2.2.2.2.2.2.1
  have hl64 : l.2 < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos l.2 with h | h
    · rw [h]; decide
    · have := l.1.isLt; omega
  have hlenl : len ≤ l.2 := hF0.2.2.2.1.2
  have hcnw : NoWrap x.cell scratchCellBytes := hF0.2.2.2.2.2.2.2.2.2
  have h8c := TS.chunk8 hx (g := g) (d := st.data) ⟨hHG, hVG, hlo, hhi, hdone, hmo, hdf⟩
  have hlen8 : len * 8 < 2 ^ 64 := by omega
  have hc7 : x.c.chunk + 7 < 2 ^ 64 := by omega
  -- The walk's writes: the frame and the borrow flag.
  have hok := w98_8
  have hwi : writesWithin w98.S8 [(0, 0, 104), (8, 0, 8)] = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf hwi
  have hk1 : KeptRel (rtRel x.Rel) x.m0.dmem st1.data.dmem := hA.kept.trans hk
  obtain ⟨hIn1, hWf⟩ := c98_borrow hx hA (by decide) hm hwi w98_8_flag ⟨σ, hrt0, hF0, hot0, hR⟩
  obtain ⟨σ1, hrt1, hF1, hot1, hR1⟩ := hIn1
  -- The registers at the call.
  have hrsp1 : rspOf st1.data = x.fb := (hm.regs .rsp _ w98_8_regs.1).trans (by
    show env.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (b := g 17) (n := 184) rfl, g17_eq hA,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have hrdi : reg st1.data .rdi = x.cell + 8#64 := (hm.regs .rdi _ w98_8_regs.2.1).trans hHG.2.2.2.2.2.1
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 len := (hm.regs .rsi _ w98_8_regs.2.2.1).trans hlen
  have hrdx : (reg st1.data .rdx).toNat = needOf x - len := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ w98_8_regs.2.2.2.1]
    exact v70_toNat hlen h43 hc7 hlen8 (by omega)
  have hrsiN : (reg st1.data .rsi).toNat = len := by rw [hrsi, len_toNat hlen8]
  have hbase : (c98.envAt k g st.data).regions.length = 14 := rfl
  -- The block of the old lines.
  have hblk := block_hdrOf hl64
  have hR0 := hR1.1 0 h0
  rw [lines0_zero] at hR0
  have hstack : ∀ p, InRange (rspOf st1.data - BitVec.ofNat 64 x.S) (x.S + 8) p → scratchRet x.m0 x.n p :=
    fun p hp ↦ by
      obtain ⟨h1, -, -⟩ := hx.n_toNat
      have hfb := hx.fb_toNat
      exact hx.calleeRet hrsp1 (scratchRet_mono (by rw [hrsp1, hfb]; simp only [Ctx.n, tlmStack, tlmFrame] at h1; omega)
        (by omega) hp)
  have hcellb : ∀ p, InRange (x.cell + 8#64) 16 p → InRange x.cell scratchCellBytes p := fun p h ↦ cell8_sub hcnw h
  have hpre : ReservePreFor lineBytes lineBytes true x.rt x.S σ1 (hdrOf l) st1.data := by
    refine ⟨hm.df.trans hdf, RtPre.mono (hx.rtPreCall hrt1 hR1.2.2.2.1 hk1 hrsp1) (by omega), ⟨?_, ?_⟩,
      ?_, ?_, fun _ ↦ ⟨?_, ?_⟩, ?_, fun p hp ↦ ?_, fun s hs' i hi hin ↦ ?_⟩
    · rw [hrdi, show (hdrOf l).cap.toNat = l.2 from by
        show (BitVec.ofNat 64 l.2).toNat = l.2; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]]
      exact hF1.2.1
    · rw [hrdi, BitVec.add_assoc]; exact hF1.2.2.1
    · rw [hrsiN, show (hdrOf l).cap.toNat = l.2 from by
        show (BitVec.ofNat 64 l.2).toNat = l.2; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl64]]
      exact hlenl
    · show BlocksLive σ1 st1.data.dmem ((hdrOf l).block 64)
      rw [hblk]
      split
      · intro b hb; exact absurd hb List.not_mem_nil
      · next hl0 =>
        intro b hb
        rw [List.mem_singleton] at hb
        subst hb
        exact ⟨hR0.1 (Nat.pos_of_ne_zero hl0), hF1.2.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.1⟩
    · rw [show reg st1.data .rcx = _ from hm.regs .rcx _ w98_8_regs.2.2.2.2.1]; rfl
    · rw [show reg st1.data .r8 = _ from hm.regs .r8 _ w98_8_regs.2.2.2.2.2]; rfl
    · obtain ⟨h1, h2, -⟩ := hx.n_toNat
      have hfb := hx.fb_toNat
      have hN : x.n = 176 + 56 + x.S := by simp only [Ctx.n, tlmStack, tlmFrame]
      have hc40 : x.cell.toNat + 40 ≤ 2 ^ 64 := hcnw
      have nw1 : NoWrap (x.cell + 8#64) 16 := by
        unfold NoWrap
        rw [toNat_add_ofNat _ 8 (by omega)]; omega
      have e2 : (rspOf st1.data - BitVec.ofNat 64 x.S).toNat = x.fb.toNat - x.S := by
        rw [hrsp1, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x.S < 2 ^ 64 by omega)]
        omega
      have nw2 : NoWrap (rspOf st1.data - BitVec.ofNat 64 x.S) (x.S + 8) := by
        unfold NoWrap; rw [e2]; omega
      have stk : ∀ j < x.S + 8, scratchRet x.m0 x.n (rspOf st1.data - BitVec.ofNat 64 x.S + BitVec.ofNat 64 j) :=
        fun j hj ↦ hstack _ (inRange_self hj)
      have cel : ∀ i < 16, InRange x.cell scratchCellBytes (x.cell + 8#64 + BitVec.ofNat 64 i) :=
        fun i hi ↦ hcellb _ (inRange_self hi)
      have ap12 : Apart (x.cell + 8#64) 16 (rspOf st1.data - BitVec.ofNat 64 x.S) (x.S + 8) :=
        apart_of_ne (by decide) (by omega) fun i hi j hj he ↦
          (hx.linesOff _ (.inl (cel i hi))).1 (he ▸ stk j hj)
      rw [hrdi]
      show ProverAsm.Statement.TranscriptTier.Disjoint
        ((x.cell + 8#64, 16) :: (rspOf st1.data - BitVec.ofNat 64 x.S, x.S + 8) :: (hdrOf l).block 64)
      rw [hblk]
      split
      · refine ⟨fun r hr ↦ ?_, List.pairwise_pair.mpr ap12⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact nw1
        · exact nw2
      · next hl0 =>
        have hlp : 0 < lineBytes * l.2 := by unfold lineBytes; omega
        have lin : ∀ j < lineBytes * l.2, InRange (lineBlock l).1 (lineBlock l).2 (l.1 + BitVec.ofNat 64 j) :=
          fun j hj ↦ inRange_self hj
        refine ⟨fun r hr ↦ ?_, List.Pairwise.cons (fun r hr ↦ ?_)
          (List.Pairwise.cons (fun r hr ↦ ?_) (List.pairwise_singleton _ _))⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact nw1
          · exact nw2
          · exact hF1.2.2.2.2.2.2.1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ap12
          · exact apart_of_ne (Nat.succ_pos _) hlp fun i hi j hj he ↦
              (hR0.2.2 _ (cel i hi)).2 (he ▸ lin j hj)
        · rw [List.mem_singleton] at hr
          subst hr
          exact apart_of_ne (by omega) hlp fun i hi j hj he ↦
            hx.stackNotRtMem (stk i hi) (he ▸ hR1.2.1 0 h0 _ (by rw [lines0_zero]; exact lin j hj))
    · rw [hrdi] at hp
      obtain ⟨b, hb, hp⟩ := hp
      rw [List.mem_singleton] at hb
      subst hb
      exact (hR0.2.2 p (hcellb p hp)).1
    · rw [hrdi] at hin
      exact (hx.linesOff _ (.inl (hcellb _ hin))).2 s hs' i hi (inRange_one.mpr rfl)
  have unm : ∀ p, (st1.data.dmem.get? p).isNone → x.Out p ∨ Unm x.m0 p := fun p h ↦
    (hk1.isNoneRt h).imp_left .inr
  have e18 : g 18 = gotAddr "memcpy" :=
    (Env.base_eq (env := env) (b := g 18) (n := 8) rfl).symm.trans (hA.m.labels _ 2 rfl)
  have e19 : g 19 = gotAddr "memset" :=
    (Env.base_eq (env := env) (b := g 19) (n := 8) rfl).symm.trans (hA.m.labels _ 3 rfl)
  have hneed : len < needOf x := by unfold needOf; omega
  rw [reserveLbl_eq] at hpc
  refine Eventually.mono (At2.callS (H' := Hh x) (P' := PG x 69 fun _ ↦ True) hA hm hpc (hres σ1 (hdrOf l)) hpre rfl
    (σ := [(69, .load 8 24 8), (70, v70S)]) (res := []) (resM := []) (p := 14)
    (lim := [(0, 0, 104), (8, 0, 8)]) (clim := [(8, 8, 24)]) (cp := [])
    (Rc := fun a ↦ σ1.own a ∨ scratch st1.data x.S a ∨ InRange (lineBlock l).1 (lineBlock l).2 a ∨
      (st1.data.dmem.get? a).isNone) hok ?_) fun st2 h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  rintro st2 ⟨σ', h', hpost, hraw, hroom, -, hal', hbl', -, hlive, hmv, hno, -, hhk, hdf2⟩
  rw [hrdi] at hpost hraw hno
  rw [hrsiN, hrdx] at hroom
  let g' := gC [(69, .load 8 24 8), (70, v70S)] [] [] env st2.data
  have e30 : g' 30 = g 30 := rfl
  have h69 : g' 69 = BitVec.ofNat 64 len := hlen
  have h69n : (g' 69).toNat = len := by rw [h69, len_toNat hlen8]
  have h70 : (g' 70).toNat = needOf x - len := by
    rw [← hrdx, show reg st1.data .rdx = _ from hm.regs .rdx _ w98_8_regs.2.2.2.1]
    rfl
  have hcapN : needOf x ≤ h'.cap.toNat := by omega
  have hown1 : ∀ p, σ1.own p → x.Out p ∨ Unm x.m0 p := hR1.2.2.2.2.2
  have hfoot : ∀ a, InLim env [(0, 0, 104), (8, 0, 8)] a ∨ (σ1.own a ∨ scratch st1.data x.S a ∨
      (InRange (x.cell + 8#64) 16 a ∨ InRegions ((hdrOf l).block lineBytes) a) ∨
      (st1.data.dmem.get? a).isNone) → Foot x a := fun a h ↦ by
    rcases h with h | h | h | (h | h) | h
    · exact hWf a h
    · exact (hown1 a h).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
    · exact .inl (hx.calleeS hrsp1 h).2
    · exact .inr (.inr (.inr ⟨0, h0, .inl (hcellb a h)⟩))
    · exact (hR1.linesOut h0 (inRegions_hdrOf h)).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
    · exact (unm a h).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
  have hs2 := hW.trans hpost.2.2.2.1
  have hmo2 := hmo.trans hx hs2 hfoot
  refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_,
      hpost.1.2.map_rt fun a h ↦ h.elim (fun h ↦ ⟨.inl h, own_rel hrt1 (fun i hi ↦ (hR1.1 i hi).1) hR1.2.2.2.1 a h⟩)
        fun h ↦ ⟨.inr (.inr (.inl (inRegions_hdrOf h))), hR1.linesRel h0 (inRegions_hdrOf h)⟩, hpost.1.1⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide),
    fun q hq ↦ aliasesV_eval (c := c379) (g' := g') hx rfl hHG hVG hmo2 q
      (by rw [show c379.aliases = aliasesV from rfl] at hq; exact hq),
    fun q hq ↦ by simp [c379, base] at hq, fun a h ↦ ?_,
    ⟨⟨hHG, hVG, hlo, hhi, hdone.trans hx (Nat.le_of_lt hhi) hs2 hfoot, hmo2, hdf2⟩, by rw [h69n]; exact hs,
      BitVec.eq_of_toNat_eq (by rw [h70, h69n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]),
      (h'.ptr, h'.cap.toNat), by
        rw [h69n]
        exact RtIn.of_reserve hx hrt1 hF1 hot1.1 hot1.2 hR1 hk1 (fun p h ↦ (hx.calleeS hrsp1 h).2) hpost hraw
          (by omega) (by omega) hal' hbl' hlive hmv hno hhk, hcapN, trivial⟩⟩
  · rcases h with h | h | (h | h) | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · exact .inl (inLim_cell8 hb8 hcnw h)
    · exact .inr (.inl (.inr (.inr (.inl (inRegions_hdrOf h)))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  · rcases h with h | h | h | h
    · exact hown1 a h
    · exact .inl (.inl (hx.calleeS hrsp1 h).1)
    · exact hR1.linesOut h0 h
    · exact unm a h
  · have hr14 : r < 14 := by
      refine Nat.lt_of_not_le fun hc ↦ ?_
      have h' : (c98.regions g)[r]? = some (b, n) := hr
      rw [Cut.regions_get, List.getElem?_eq_none (by show 14 ≤ r; exact hc)] at h'
      cases h'
    obtain ⟨-, hoff⟩ := regV_off hx (c := c98) rfl hHG hVG (g17_eq hA) (hA.fixed.regs .rdi) e18 e19 hr14 hr
    rcases h with h | h | h | h
    · exact hoff i hi (hR1.2.2.2.1 _ h)
    · exact hA.outer r b n hr (by simp [c98, base]) i hi (.inl (hx.calleeS hrsp1 h).1)
    · exact hoff i hi (hR1.2.1 0 h0 _ (by rw [lines0_zero]; exact h))
    · exact (unm _ h).elim (hA.outer r b n hr (by simp [c98, base]) i hi) fun h ↦ hoff i hi (.inr (.inl h))
  · rcases covered_cov (gC_gok _ [] [] env st2.data) w98_8_cov (H' := Hh x g')
        (fun a h ↦ by unfold Hh at h ⊢; rwa [e30]) a h with h | h
    · exact .inl h
    · exact .inr (.inl h)

end

end

end ProverX64V3Clmul.Ntt.Transpose
