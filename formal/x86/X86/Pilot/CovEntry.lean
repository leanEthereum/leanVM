module

public import X86.Pilot.CovDefs
public import X86.Pilot.CovEntryWalks
public import X86.Cfg.Sim2HeapBridge

/-!
# `coverage::sorted_firsts`: from the entry to the fill loop

`atEntry`: the caller's state at the entry cut `c0`, no heap. `toC16`: the entry's walk to `__rust_alloc(8 n, 8)`, the
block `c16`'s heap range (`At2H.rustAlloc`), `n` positive. `toC21`: `c16`'s walk into the fill loop at `i = 0`.
-/

namespace X86.Pilot.CovEntry

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.Cov
open X86.Code.F.Coverage_sorted_firsts (code jumps)

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m0 : MachineData}

omit [AllocModel] in
theorem c0_H (g : Nat → BitVec 64) (d : MachineData) : c0.H k g d = [] := rfl

/-- **The entry**: the caller's state at `c0`, no heap. -/
theorem atEntry (hpre : Pre m0) :
    At2H k m0 176 (allocO m0 176 120) c0 (fun _ _ => True) (entryG m0 176 []) ⟨m0, Host.addrOf k⟩ := by
  have hw := hpre.win
  obtain ⟨hW, hF⟩ := hw.nat
  have hsp := hw.sp
  have hwn := hw.nw
  have hwg := hw.g
  unfold NoWrap at hwn
  unfold Apart at hwg
  have hr : (c0.regions (entryG m0 176 [])) = [(rspOf m0 - BitVec.ofNat 64 176, 184)] := rfl
  have hnw : NoWrap (rspOf m0 - BitVec.ofNat 64 176) 184 := by unfold NoWrap; omega
  have hE : At2 k m0 176 (allocO m0 176 120 ++ c0.H k (entryG m0 176 []) m0) c0.toCut2 (fun _ _ => True)
      (entryG m0 176 []) ⟨m0, Host.addrOf k⟩ := by
    rw [c0_H, List.append_nil]
    refine At2.entry2 (rest := []) (labs := []) (lw := []) (ret := 16) ?_ (fun w hw => by cases hw) ?_ hw.onw
      trivial
    · apply Env.wf_of
      · show AllOf _ [(rspOf m0 - BitVec.ofNat 64 176, 184)]
        exact ⟨⟨hpre.fMap, hnw⟩, trivial⟩
      · exact List.pairwise_singleton _ _
    · intro r b n hb o ho
      have hb' : (c0.regions (entryG m0 176 []))[r]? = some (b, n) := hb
      rw [hr] at hb'
      match r, hb' with
      | 0, hb' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho
        unfold Apart
        rcases ho with rfl | rfl
        · simp only
          rw [hW, show (rspOf m0 - BitVec.ofNat 64 176).toNat = (rspOf m0).toNat - 176 from toNat_below (by omega)]
          omega
        · simp only
          rw [show (rspOf m0 - BitVec.ofNat 64 176).toNat = (rspOf m0).toNat - 176 from toNat_below (by omega)]
          rw [hW] at hwg
          omega
  exact At2H.ofAt2 hE rfl (fun _ h => by cases h) (fun _ h => by cases h) List.Pairwise.nil

/-- The `rust_alloc` label. -/
abbrev raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

/-- **The entry to `c16`**: `__rust_alloc(8 n, 8)`, its block the heap range; `n = 0` excluded. -/
theorem toC16 (hp : Placed code k) (hpre : Pre m0) (hn : nOf m0 ≠ 0)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) :
    Eventually stepX (fun st => ∃ g, At2H k m0 176 (allocO m0 176 120) c16 (P16 m0) g st)
      ⟨m0, Host.addrOf k⟩ := by
  have hA := atEntry (k := k) hpre
  have hN : entryG m0 176 [] Reg64.rdx.idx = reg m0 .rdx := hA.fixed.regs .rdx
  have h8 : (reg m0 .rdx).toNat * 8 < 2 ^ 64 := by have := hpre.nLt; unfold nOf at this; omega
  refine hA.walk hp w0 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exfalso
    have h0 := nz_cond hc.1
    change entryG m0 176 [] Reg64.rdx.idx = 0 at h0
    rw [hN] at h0
    exact hn (by unfold nOf; rw [h0]; rfl)
  · have hc1 := hc.1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (entryG m0 176 [] Reg64.rdx.idx)
      (entryG m0 176 [] Reg64.rdx.idx)) (BitVec.ofNat 64 0) = false at hc1
    have hsz : RustAlloc.sizeOf st1.data = (reg m0 .rdx).toNat * 8 := by
      show (st1.data.regs.get64 .rdi).toNat = _
      rw [hm.regs .rdi _ di0]
      show (BinOp.apply .mul .W64 (entryG m0 176 [] Reg64.rdx.idx) (BitVec.ofNat 64 8)).toNat = _
      rw [hN]
      exact CovFill.mul8_toNat h8
    have hal : RustAlloc.alignOf st1.data = 8 := by
      show (st1.data.regs.get64 .rsi).toNat = _
      rw [hm.regs .rsi _ si0]
      rfl
    have hlv := hA.live_leaf (reg_memO m0 176 120) hm lim0 fit0
    refine X86.Eventually.mono (At2H.rustAlloc hA hpre.win (by decide) hm hpc hra rfl ok0 fc0
      (by rw [hal]; decide) fun st2 hq => ?_) fun _ h => ⟨_, h⟩
    have e21 : gCH [] [(.rax, 21)] [] c0 c16 w0.S1 (c0.envAt k (entryG m0 176 []) m0) st2.data 21 =
        reg st2.data .rax := gC_res
    have eN : gCH [] [(.rax, 21)] [] c0 c16 w0.S1 (c0.envAt k (entryG m0 176 []) m0) st2.data Reg64.rdx.idx =
        reg m0 .rdx := (gC_var (by decide) (by decide) gs16 (by decide)).trans hN
    obtain ⟨⟨-, hok2, -⟩, h0⟩ := hq
    obtain ⟨hF, -, hadd, -⟩ := hok2 h0
    obtain ⟨-, hnone, -, -⟩ := hF
    rw [hsz] at hnone hadd
    have hpos : 0 < (reg m0 .rdx).toNat := by
      rcases Nat.eq_zero_or_pos (reg m0 .rdx).toNat with h | h
      · rw [hN, BitVec.eq_of_toNat_eq (h.trans rfl : (reg m0 .rdx).toNat = (0#64).toNat)] at hc1
        simp [CmpOp.apply, BinOp.apply] at hc1
      · exact h
    have hk1 := hm.kept hA.wf
    refine ⟨?_, fun q hq => (by cases hq), ?_⟩
    · show [((Sym.var 21).eval _, ((Sym.bin .mul .W64 (.var Reg64.rdx.idx) (.lit 8)).eval _).toNat)] = _
      rw [CovFill.ev_var, CovFill.ev_bin, CovFill.ev_var, CovFill.ev_lit, CovFill.vars_env, e21, eN,
        CovFill.mul8_toNat h8, hsz]
    · refine ⟨fun q hq => ?_, ⟨?_, h0, fun i hi => ?_⟩, ?_, ?_⟩
      · have hne : q ≠ reg st2.data .rax := by
          rintro rfl
          have h1 := hk1 _ (hA.kept _ hq)
          have := hnone 0 (by omega)
          rw [BitVec.add_zero] at this
          rw [this] at h1
          cases h1
        exact (hadd.2 q hne).trans ((hlv q).trans rfl)
      · rw [e21, eN]
        exact hadd.1
      · rw [e21]
        rw [eN] at hi
        cases h : m0.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) with
        | none => rfl
        | some v =>
          have h1 := hk1 _ (hA.kept _ (by rw [h]; rfl))
          rw [hnone i hi] at h1
          cases h1
      · rw [eN]
        exact hpos
      · rw [eN]
        exact hpre.nLt

/-- **`c16` to the fill loop** at `i = 0`; a null block traps. -/
theorem toC21 (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m0 176 (allocO m0 176 120) c16 (P16 m0) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m0 176 (allocO m0 176 120) CovFill.c21 (FillP m0) g' st') st := by
  obtain ⟨hkp, hblk, hpos, hlt⟩ := hA.p
  have h8 : (g Reg64.rdx.idx).toNat * 8 < 2 ^ 64 := by omega
  refine hA.walk hp w16 (by walk_ret) ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (hblk.nz (nz_cond hc.1)).elim
  · let E := c16.envAt k g st.data
    have e19 := At2H.g'_eq (env := E) inf16_19
    have e18 := At2H.g'_eq (env := E) inf16_18
    have eN := At2H.g'_keep (env := E) inf16_N
    have hlv := hA.live_leaf (reg_memO m0 176 120) hm lim16 (by decide)
    have hH : c16.H k g st.data = [(g 21, (g Reg64.rdx.idx).toNat * 8)] := by
      show [((Sym.var 21).eval E, ((Sym.bin .mul .W64 (.var Reg64.rdx.idx) (.lit 8)).eval E).toNat)] = _
      rw [CovFill.ev_var, CovFill.ev_bin, CovFill.ev_var, CovFill.ev_lit, CovFill.vars_env, CovFill.mul8_toNat h8]
    have hnw : (g 21).toNat + (g Reg64.rdx.idx).toNat * 8 ≤ 2 ^ 64 :=
      hA.hnw (g 21, (g Reg64.rdx.idx).toNat * 8) (by rw [hH]; exact List.mem_cons_self)
    refine .done _ ⟨_, hA.next (B := CovFill.c21) (P' := FillP m0) (σ0 := σ16) (p := 1) hm hpc ok16
      (fun q hq b n hb => ?_) (pw_one (by decide)) (At2H.aliases_of al16) ?_⟩
    · simp only [CovFill.c21, List.mem_singleton] at hq
      subst hq
      simp only at hb
      rw [show (CovFill.c21.regions (At2H.g' σ16 c16 CovFill.c21 w16.S1 E))[1]? =
        some (At2H.g' σ16 c16 CovFill.c21 w16.S1 E 20, 8) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [hH]
      refine ⟨_, rfl, ?_⟩
      have e20 := At2H.g'_eq (env := E) (show (infer σ16 [] c16.toCut CovFill.c21.toCut w16.S1).lookup 20 =
        some (.bin .add .W64 (.var 21) (.bin .mul .W64 (.lit 0) (.lit 8))) by decide +kernel)
      have h2 : (At2H.g' σ16 c16 CovFill.c21 w16.S1 E 20).toNat = (g 21).toNat := by
        rw [e20, CovFill.ev_bin, CovFill.ev_bin, CovFill.ev_var, CovFill.ev_lit, CovFill.ev_lit, CovFill.vars_env]
        have := CovFill.elt_toNat (a := g 21) (b := BitVec.ofNat 64 0) (by simp; omega)
        simpa using this
      unfold Within
      simp only
      omega
    · have t19 : (At2H.g' σ16 c16 CovFill.c21 w16.S1 E 19).toNat = 0 := by rw [e19, CovFill.ev_lit]; rfl
      refine ⟨⟨?_, ?_, fun t ht => absurd (t19 ▸ ht) (Nat.not_lt_zero t)⟩,
        fun q hq => (hlv q).trans (hkp q hq), ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [t19, eN]
        exact hpos
      · rw [eN]
        exact h8
      · rw [e18, eN, CovFill.ev_var, CovFill.vars_env, hlv]
        exact hblk.lv
      · rw [e18, CovFill.ev_var, CovFill.vars_env]
        exact hblk.nz
      · rw [e18, eN, CovFill.ev_var, CovFill.vars_env]
        exact hblk.born
      · rw [eN]
        exact hlt

end

end

end X86.Pilot.CovEntry
