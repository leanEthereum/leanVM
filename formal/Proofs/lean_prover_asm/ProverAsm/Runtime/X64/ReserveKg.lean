module

public import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Runtime.X64.FinishGrowKg
public meta import ProverAsm.Runtime.X64.Reserve
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal4
public meta import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal4
import ProverAsm.Heavy
public import Elf.X64.Sym.Cfg.RtKeep
import Elf.X64.Sym.Cfg.RtPost

/-!
# `do_reserve_and_handle` of `keccak_gkr`, by its cuts

The copy of `RawVecInner::reserve::do_reserve_and_handle` in `keccak_gkr` (`reserveSym`), for
`Vec<(usize, &[usize])>` (24-byte elements aligned to 8): as `lean_vm_core`'s (`Reserve.lean`, whose
frame lemmas and `PostQ` it uses) with the least capacity 4 and the size 24 in its code (no layout
argument), calling `keccak_gkr`'s `finish_grow` (`FinishGrowKg.lean`). `reserve_spec` proves
`ReserveSpecFor reserveSym 24 8 false` from `finish_grow`'s contract, `reserve_kg_spec` from the
allocator's.
-/

namespace ProverAsm.Runtime.X64.ReserveKg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Std.AllocGlobal4

set_option Elab.async false

public section

@[expose] public section

/-- `RawVecInner::reserve::do_reserve_and_handle::<Global>`, `keccak_gkr`'s. -/
def reserveSym : Label :=
  "_RINvNvMs2_NtCsgFX3jaOk65H_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalECsgcXrHLfkoV6_21keccak_gkr_x86v3clmul"

/-- The entry: the frame (two pushes, 24 bytes, the callee's return slot: 48 bytes), region 1
the `RawVecInner` (RDI, 16 bytes); the call of `finish_grow` returns to directive 20. -/
def entry : Cut2 := Cut2.entry 48 [(5, 16)] [] [] 20

/-- `len + additional` overflows: the call of `handle_error` returns to 32. -/
def ovf : Cut2 where
  i := 29
  rs := [(17, 56), (5, 16)]
  regs := [(.rsp, .ptr 0 8)]
  words := Reserve.frameWords
  dirty := [(0, 0, 48)]
  ret := 32

/-- After `finish_grow`: R14 the new capacity (ghost 20), the result's tag (ghost 21) and pointer
(ghost 22); the call of `handle_error` returns to 36. -/
def post : Cut2 where
  i := 20
  rs := [(17, 56), (5, 16)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 20), (.rbp, .var 7), (.r12, .var 12),
    (.r13, .var 13), (.r15, .var 15)]
  words := Reserve.frameWords ++ [⟨0, 8, 8, .var 21⟩, ⟨0, 16, 8, .var 22⟩]
  dirty := [(0, 0, 48)]
  ret := 36

sym_walk wEntry := run code (jumpTable code) [29] entry.i entry.S
sym_walk wOvf := run code (jumpTable code) [] ovf.i ovf.S
sym_walk wPost := run code (jumpTable code) [] post.i post.S

end

open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of NoH bytesOf_congr)
open ProverAsm.Runtime.X64.Reserve (OutR EntR frameR pre_parts stack_okR frame_factsR cut_regionsR
  regions_entR okq inLim_entR not_entR RtAtR PostQ bytesAt_prefix apart_of wordAt_at load_wordAt
  inLim_frame rtpre_calleeR inLim_outR entry_atR g0R sumS dblS m1S max_ite ult_eq cOvf
  not_got_stackR frame_not_got raw_not_got)

/-! ## The new capacity -/

@[expose] public section

/-- The new capacity: the larger of `len + additional` and twice the capacity, at least 4. -/
def ncapKgS : Sym := .ite (.not (.cmp .ult .W64 m1S (.lit 5))) m1S (.lit 4)

end

/-- **The new capacity** is at least `len + additional` (which does not overflow) and 4. -/
theorem ncapKg_spec [Kraken.Labels] {env : Env} (hov : cOvf.eval env = false) :
    (env.vars 3).toNat + (env.vars 4).toNat ≤ (ncapKgS.eval env).toNat ∧
      4 ≤ (ncapKgS.eval env).toNat := by
  have hs : (sumS.eval env).toNat = (env.vars 3).toNat + (env.vars 4).toNat := by
    simp only [cOvf, SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq,
      bne_eq_false_iff_eq, BitVec.unsigned] at hov
    simp only [sumS, Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    have := BitVec.toNat_add (env.vars 3) (env.vars 4)
    omega
  have e1 : m1S.eval env = if (!(sumS.eval env).ult (dblS.eval env) &&
      !(sumS.eval env) == (dblS.eval env)) = true then sumS.eval env else dblS.eval env := by
    simp only [m1S, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have e2 : ncapKgS.eval env = if (!(m1S.eval env).ult (BitVec.ofNat 64 5)) = true then m1S.eval env
      else BitVec.ofNat 64 4 := by
    simp only [ncapKgS, Sym.eval, SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  have hm := max_ite (sumS.eval env) (dblS.eval env)
  rw [← e1] at hm
  rw [e2, ult_eq]
  by_cases h5 : (m1S.eval env).toNat < 5
  · have : (BitVec.ofNat 64 5).toNat = 5 := rfl
    have h4 : (BitVec.ofNat 64 4).toNat = 4 := rfl
    simp only [this, h5, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, h4]
    omega
  · have : (BitVec.ofNat 64 5).toNat = 5 := rfl
    simp only [this, h5, decide_false, Bool.not_false, ite_true]
    omega

/-! ## The proof -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ0 : RtState} {h : VecHdr}
  {m0 : MachineData}

/-- **The entry's walk**: `len + additional` overflows (`ovf`), or the call of `finish_grow`. -/
theorem entry_step (hp : NativeRustcX64.Placed code k) (hfg : FinishGrowKg.FgSpecKg rt Sf 24)
    (hS : Sf + 48 ≤ S) (hpre : ReservePreFor 24 8 false rt S σ0 h m0) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 48 (OutR σ0 S 24 h m0) NoH ovf (fun _ _ => True) g' st') ∨
      (∃ g', At2 k m0 48 (OutR σ0 S 24 h m0) NoH post (PostQ 8 rt σ0 S 24 h m0) g' st' (rtRel (Reserve.RlsR σ0 24 h))))
      ⟨m0, Host.addrOf k⟩ := by
  have hS48 : 48 ≤ S := by omega
  have hA : At2 k m0 48 (OutR σ0 S 24 h m0) NoH entry (fun _ d => d.df = false) (g0R m0)
      ⟨m0, Host.addrOf k⟩ := entry_atR (k := k) hpre hS48
  obtain ⟨hS1, hS0, hnwa, hapa, holdp, -⟩ := pre_parts hpre
  have hg4 : g0R m0 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hg3 : g0R m0 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have hreg : (entry.envAt k (g0R m0) m0).regions = frameR m0 :=
    cut_regionsR (c := entry) rfl hA.fixed
  have hlo := rsp_sub (x := rspOf m0) hS0
  have h48 := rsp_sub (x := rspOf m0) (n := 48) (by omega)
  refine At2.walk hp hA (cuts := [29]) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inl ⟨_, hA.next (B := ovf) hm hpc (σ := []) (p := 2) (lim := [(0, 0, 48)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq)
      (fun q hq => by cases hq)
      (fun a h => .inl (covered_all (ex := []) (l := entry.dirty ++ [(0, 0, 48)]) (fun _ _ => rfl)
        (by decide +kernel) (h.elim id False.elim))) trivial⟩)
  intro st1 ⟨hm, hc, hpc⟩
  have hov : cOvf.eval (entry.envAt k (g0R m0) m0) = false := hc.1
  obtain ⟨hn1, hn4⟩ := ncapKg_spec hov
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 48 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    show (entry.envAt k (g0R m0) m0).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := entry.envAt k (g0R m0) m0) (b := rspOf m0 - BitVec.ofNat 64 48)
      (n := 56) (by rw [hreg]; rfl)]
    exact BitVec.add_zero _
  have hb1 : (entry.envAt k (g0R m0) m0).base 1 = reg m0 .rdi :=
    Env.base_eq (env := entry.envAt k (g0R m0) m0) (n := 16) (by rw [hreg]; rfl)
  have hraw := hpre.2.2.1
  have hrsi1 : reg st1.data .rsi = h.cap := by
    show st1.data.regs.get64 .rsi = _
    rw [hm.regs .rsi (.load 1 0 8) rfl]
    show (entry.envAt k (g0R m0) m0).load 1 0 8 = _
    rw [load_wordAt (by rw [hb1, BitVec.add_zero]; exact hraw.1), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hrdx1 : reg st1.data .rdx = h.ptr := by
    show st1.data.regs.get64 .rdx = _
    rw [hm.regs .rdx (.load 1 8 8) rfl]
    show (entry.envAt k (g0R m0) m0).load 1 8 8 = _
    rw [load_wordAt (by rw [hb1]; exact hraw.2), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrdi1 : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 48 + BitVec.ofNat 64 8 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi (.ptr 0 8) rfl]
    show (entry.envAt k (g0R m0) m0).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq (env := entry.envAt k (g0R m0) m0) (b := rspOf m0 - BitVec.ofNat 64 48)
      (n := 56) (by rw [hreg]; rfl)]
    rfl
  have hout : (reg st1.data .rdi).toNat = (rspOf m0).toNat - 40 := by
    rw [hrdi1, toNat_add_ofNat _ _ (by rw [h48]; omega), h48]
    omega
  have hrcx1 : reg st1.data .rcx = ncapKgS.eval (entry.envAt k (g0R m0) m0) := hm.regs .rcx ncapKgS rfl
  have hr8 : (reg st1.data .r8).toNat = 24 := by
    rw [show reg st1.data .r8 = BitVec.ofNat 64 24 from hm.regs .r8 (.lit 24) rfl]; rfl
  have hhdr : FinishGrow.hdr st1.data = h := by
    cases h; simp only [FinishGrow.hdr, hrsi1, hrdx1]
  have hold1 : FinishGrow.old 24 st1.data = h.block 24 := by
    unfold FinishGrow.old; rw [hhdr]
  have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) (by decide +kernel)
  have hfr : ∀ a, InLim (entry.envAt k (g0R m0) m0) [(0, 0, 48)] a →
      (rspOf m0).toNat - 48 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat :=
    fun a hin => inLim_frame (by omega) hreg hin
  have hinv : rt.Inv σ0 st1.data.dmem := rt.inv_frame σ0 _ _ hpre.2.1.2.1 fun a ha =>
    hso1 a fun hin => (stack_okR hpre (by have := (hfr a hin).1; omega)
      (by have := (hfr a hin).2; omega)).2.1 ha
  have hPc := rtpre_calleeR hpre hS hrsp hk1 hinv
    (ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpre.2.1.2.2.2.2.1 hso1
      (frame_not_got hpre hS48 hreg))
  -- the 24 of the new block
  have hnb : 8 ≤ FinishGrow.nbOf 24 st1.data := by
    unfold FinishGrow.nbOf
    rw [hrcx1]
    omega
  have hFg : FinishGrowKg.FgPreKg rt Sf 24 σ0 st1.data := by
    have hrsf : (rspOf st1.data - BitVec.ofNat 64 Sf).toNat = (rspOf m0).toNat - 48 - Sf := by
      rw [hrsp, rsp_sub (by rw [h48]; omega), h48]
    refine ⟨hm.df.trans hA.p, hPc, hnb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr8⟩
    · rw [hold1]
      exact fun b hb => ⟨(hpre.2.2.2.2.1 b hb).1, fun i hi => hk1 _ ((hpre.2.2.2.2.1 b hb).2.1 i hi),
        (hpre.2.2.2.2.1 b hb).2.2⟩
    · intro i hi
      exact hk1 _ (stack_okR hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)).1
    · unfold NoWrap; omega
    · unfold Apart; rw [hrsf, hout]; omega
    · intro i hi
      exact (stack_okR hpre (a := reg st1.data .rdi + BitVec.ofNat 64 i)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)
        (by rw [toNat_add_ofNat _ _ (by omega), hout]; omega)).2.1
    · rw [hold1]
      intro r hr
      obtain ⟨hnw, -, hap⟩ := holdp r hr
      unfold Apart at hap ⊢
      rw [hlo] at hap
      rw [hrsf, hout]
      omega
    · intro l hl i hi hin
      rw [inRange_nat (by unfold NoWrap; omega), hout] at hin
      exact not_got_stackR hpre (by omega) (by omega) l hl i hi rfl
  have hb0 : (entry.envAt k (g0R m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    rw [hreg]; rfl
  have hbase0 : (entry.envAt k (g0R m0) m0).base 0 = rspOf m0 - BitVec.ofNat 64 48 :=
    Env.base_eq hb0
  have hnwo : NoWrap (reg st1.data .rdi) 24 := by unfold NoWrap; omega
  have hscr : ∀ a, scratch st1.data Sf a → InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a := by
    intro a ha
    unfold scratch at ha
    rw [hrsp] at ha
    have h3 : (rspOf m0 - BitVec.ofNat 64 48 - BitVec.ofNat 64 Sf).toNat =
        (rspOf m0).toNat - 48 - Sf := by rw [rsp_sub (by omega), h48]
    rw [inRange_iff (by omega), h3] at ha
    rw [inRange_iff (by rw [hlo]; omega), hlo]
    omega
  refine Eventually.mono (At2.call hA.toRel hm hpc (hfg σ0) hFg rfl (σ := [(20, ncapKgS)]) (res := [])
    (resM := [(0, 8, 21), (0, 16, 22)]) (p := 2) (lim := [(0, 0, 48)]) (clim := [(0, 8, 32)])
    (cp := [])
    (Rc := fun a => σ0.own a ∨ scratch st1.data Sf a ∨ InRegions (h.block 24) a ∨
      (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => .inr ⟨_, h⟩
  intro st2 ⟨hdf2, σ1, hpost, hown1, hres⟩
  have hg20 : gC [(20, ncapKgS)] [] [(0, 8, 21), (0, 16, 22)] (entry.envAt k (g0R m0) m0) st2.data 20 =
      ncapKgS.eval (entry.envAt k (g0R m0) m0) := rfl
  have hg21 : gC [(20, ncapKgS)] [] [(0, 8, 21), (0, 16, 22)] (entry.envAt k (g0R m0) m0) st2.data 21 =
      word st2.data.dmem (reg st1.data .rdi) := by
    show word _ ((entry.envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 8) = _
    rw [hbase0, hrdi1]
  have hg22 : gC [(20, ncapKgS)] [] [(0, 8, 21), (0, 16, 22)] (entry.envAt k (g0R m0) m0) st2.data 22 =
      word st2.data.dmem (reg st1.data .rdi + 8#64) := by
    show word _ ((entry.envAt k (g0R m0) m0).base 0 + BitVec.ofNat 64 16) = _
    rw [hbase0, hrdi1, addr_add]
  have hentR : ∀ r b n, (entry.envAt k (g0R m0) m0).regions[r]? = some (b, n) →
      ∀ i < n, EntR σ0 S 24 h m0 (b + BitVec.ofNat 64 i) :=
    fun r b n hr i hi => (regions_entR hpre hS48 hreg hr).2 i hi
  refine ⟨⟨hpost.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r b n hr i hi ha => ?_,
      hpost.keepGive.map_rt (f := fun R a => (σ0.own a ∨ scratch st1.data Sf a ∨ InRegions (h.block 24) a ∨
        (st1.data.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a)) fun a ha => ha.elim (fun ho => ⟨.inl ho, .inl (.inl ho)⟩)
        fun ho => ⟨.inr (.inr (.inl (hold1 ▸ ho))), .inl (.inr (hold1 ▸ ho))⟩, hpost.regs⟩,
    (fun c hc => by cases hc), fresh2_none (by decide : post.rs.length ≤ 2),
    (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a hh => .inl (covered_all (ex := exOf [] [(0, 8, 21), (0, 16, 22)]) (gC_gok _ _ _ _ _)
      (by decide +kernel) (hh.elim id False.elim)), ?_⟩
  · -- the callee's footprint
    rcases ha with ha | ha | ha | ha
    · exact .inr (.inl (.inl ha))
    · exact .inr (.inl (.inr (.inl ha)))
    · rcases ha with ha | ha
      · refine .inl ⟨(0, 8, 32), List.mem_singleton_self _, _, 56, hb0, ?_, ?_⟩ <;>
        · rw [inRange_nat hnwo, hout] at ha
          simp only
          rw [h48]
          omega
      · exact .inr (.inl (.inr (.inr (.inl (hold1 ▸ ha)))))
    · exact .inr (.inl (.inr (.inr (.inr ha))))
  · rcases ha with ha | ha | ha | ha
    · exact .inl (.inl ha)
    · exact .inl (.inr (.inl (hscr a ha)))
    · exact .inl (.inr (.inr ha))
    · exact .inr (unm_of_kept hk1 ha)
  · have he := hentR r b n hr i hi
    rcases ha with ha | ha | ha | ha
    · exact he.2 (.inl ha)
    · exact he.2 (.inr (.inl (hscr _ ha)))
    · exact he.2 (.inr (.inr ha))
    · have := hk1 _ he.1
      rw [Option.isNone_iff_eq_none.mp ha] at this
      cases this
  · -- `PostQ`
    have hn1' : (g0R m0 3).toNat + (g0R m0 4).toNat ≤
        (ncapKgS.eval (entry.envAt k (g0R m0) m0)).toNat := hn1
    rw [hg4, hg3] at hn1'
    refine ⟨hdf2, by rw [hg20]; omega, by rw [hg20]; exact hn4, ?_⟩
    rw [hg21, hg22, hg20]
    rcases hres with ⟨hw, -⟩ | ⟨hw0, hb, hq, hal, hH, hby, hlv, hhk⟩
    · exact .inl hw
    have hhk2 : HoleKept m0 st2.data :=
      (HoleKept.of_sameOutside hso1 fun a hin => (stack_okR hpre (by have := (hfr a hin).1; omega)
        (by have := (hfr a hin).2; omega)).1).trans hhk
    have hnb' : FinishGrow.nbOf 24 st1.data = 24 * (ncapKgS.eval (entry.envAt k (g0R m0) m0)).toNat := by
      unfold FinishGrow.nbOf; rw [hrcx1]
    rw [hnb'] at hb hH hby hlv
    rw [hold1] at hH hlv
    rw [hhdr] at hby
    refine .inr ⟨hw0, σ1, ⟨hpost.2.1, hpost.2.2.1, hpost.tail, fun a ha => ?_⟩, hhk2,
      by omega, hq, hal 3 (by decide) hFg.2.2.1, ⟨hH.1, hH.2.1, fun i hi => ?_⟩, ?_, hlv⟩
    · rcases hown1 a ha with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (unm_of_kept hk1 h1))
      · exact .inr (.inr (hold1 ▸ h1))
    · obtain ⟨h1, h2, -⟩ := hH.2.2 i hi
      have h1' : σ0.own (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) ∨
          Unm m0 (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) ∨
          InRegions (h.block 24) (word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) :=
        h1.elim .inl fun h => h.elim (fun h => .inr (.inl (unm_of_kept hk1 h))) fun h => .inr (.inr h)
      refine ⟨h1'.elim .inl fun h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h), h2,
        fun hs => ?_⟩
      unfold scratchRet at hs
      rw [inRange_iff (by rw [hlo]; omega), hlo] at hs
      obtain ⟨hm0, ho0, hr0⟩ := stack_okR hpre
        (a := word st2.data.dmem (reg st1.data .rdi + 8#64) + BitVec.ofNat 64 i) (by omega) (by omega)
      rcases h1' with h1' | h1' | h1'
      · exact ho0 h1'
      · unfold Unm at h1'; rw [Option.isNone_iff_eq_none.mp h1'] at hm0; cases hm0
      · exact hr0 h1'
    · -- the old block's first bytes
      have hlen := hpre.2.2.2.1
      refine bytesAt_prefix (K := min (24 * h.cap.toNat)
        (24 * (ncapKgS.eval (entry.envAt k (g0R m0) m0)).toNat))
        (Nat.le_min.mpr ⟨Nat.mul_le_mul_left _ hlen, Nat.mul_le_mul_left _ (by omega)⟩) ?_
      rw [FinishGrow.bytesOf_congr (d := m0.dmem) (d' := st1.data.dmem) fun i hi => ?_] at hby
      · exact hby
      · have hcap : h.cap ≠ 0 := by
          intro h0; rw [h0] at hi; simp at hi
        refine hso1 _ fun hin => ?_
        have hfr' := hfr _ hin
        have hmem : (h.ptr, 24 * h.cap.toNat) ∈ h.block 24 := by
          unfold VecHdr.block
          split
          · exact absurd ‹_› hcap
          · exact List.mem_singleton_self _
        exact (stack_okR hpre (a := h.ptr + BitVec.ofNat 64 i) (by omega) (by omega)).2.2
          ⟨_, hmem, by unfold InRange; rw [add_ofNat_sub]; omega⟩

/-- **After `finish_grow`**: its error stops at `handle_error`; else the `RawVecInner` takes the
new capacity and block, and the function returns. -/
theorem post_step (hp : NativeRustcX64.Placed code k) (hpre : ReservePreFor 24 8 false rt S σ0 h m0)
    (hS48 : 48 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutR σ0 S 24 h m0) NoH post (PostQ 8 rt σ0 S 24 h m0) g st (rtRel (Reserve.RlsR σ0 24 h))) :
    Eventually (step1 Host.exe) (fun st' => (st'.pc = retOf m0 ∧
      rspOf st'.data = rspOf m0 + 8#64 ∧ ReservePostFor 24 8 rt S σ0 h m0 st'.data) ∨
      AtStop st') st := by
  obtain ⟨hS1, hS0, hnwa, hapa, holdp, -⟩ := pre_parts hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hreg : (post.envAt k g st.data).regions = frameR m0 := cut_regionsR (c := post) rfl hA.fixed
  have hb1 : (post.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 16) := by rw [hreg]; rfl
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wPost ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · intro st' ⟨hm, hc, hpc⟩
    exact .done _ (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))
  intro st' ⟨hm, hc, hpc⟩
  obtain ⟨hdf, hn1, hn4, htag⟩ := hA.p
  have h21 : g 21 ≠ 1#64 := fun h1 => by
    have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
        (post.envAt k g st.data) = false := hc.1
    have hv : (post.envAt k g st.data).vars 21 = 1#64 := h1
    simp only [SBool.eval, Sym.eval, hv] at hc1
    revert hc1
    decide
  obtain ⟨-, σ1, hrt, hhk, hb, hq, hal, hH, hby, hlv⟩ := htag.resolve_left h21
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc (lim := [(1, 0, 16)]) (by decide +kernel)
  have hso := hm.sameOutside_within hA.wf (lim := [(1, 0, 16)]) (by decide +kernel)
  have hW : ∀ a, InLim (post.envAt k g st.data) [(1, 0, 16)] a → EntR σ0 S 24 h m0 a :=
    fun a hin => inLim_entR hpre hS48 hreg (by decide) hin
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hrt' : RtAtR rt σ0 24 h m0 σ1 st'.data :=
    ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha => hso a fun hin => not_entR (hrt.2.2.2 a ha) (hW a hin),
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
      RtTail.frame hrt.2.2.1 hso (raw_not_got hpre hb1),
      hrt.2.2.2⟩
  have hw0 := wordAt_at hm hb1 (off := 0) (v := .var 20) (by decide) (by decide +kernel)
  have hw8 := wordAt_at hm hb1 (off := 8) (v := .var 22) (by decide) (by decide +kernel)
  rw [BitVec.add_zero] at hw0
  have h20 : g 20 ≠ 0 := fun h0 => by rw [h0] at hn4; simp at hn4
  have hblk : (⟨g 20, g 22⟩ : VecHdr).block 24 = [(g 22, 24 * (g 20).toNat)] := by
    unfold VecHdr.block
    split
    · exact absurd ‹_› h20
    · rfl
  have hN : 0 < 24 * (g 20).toNat := Nat.mul_pos (by decide) (by omega)
  have hlen : 24 * (reg m0 .rsi).toNat ≤ 24 * (g 20).toNat :=
    Nat.mul_le_mul_left _ (by omega)
  have hbad : ∀ j < 24 * (g 20).toNat, σ0.own (g 22 + BitVec.ofNat 64 j) ∨
      Unm m0 (g 22 + BitVec.ofNat 64 j) ∨ InRegions (h.block 24) (g 22 + BitVec.ofNat 64 j) :=
    fun j hj => (hH.2.2 j hj).1
  have hraw : ∀ i < 16, EntR σ0 S 24 h m0 (reg m0 .rdi + BitVec.ofNat 64 i) :=
    (frame_factsR hpre hS48).1 (reg m0 .rdi, 16) (by simp [frameR]) |>.2
  refine .done _ (.inl ⟨h1, h2, σ1, ⟨g 20, g 22⟩, ⟨saved_rt _ h3 fun _ h => h, hrt'.1, hrt'.2.1, h4.mono fun a ha => ?_,
    fun a ha => ?_, hrt'.2.2.1⟩, ⟨hw0, hw8⟩, by show _ ≤ (g 20).toNat; omega,
    by show 24 * (g 20).toNat < 2 ^ 63; omega, hal, ?_, ?_, ?_, ?_, ?_, ?_,
    hhk.trans (HoleKept.of_sameOutside hso fun a hin =>
      hA.kept.getRt (fun hr => (hW a hin).2 (Or.elim hr .inl fun h => .inr (.inr h))) (hW a hin).1), hm.df.trans hdf⟩)
  · rcases ha with ha | ha | ha | ha
    · rcases inLim_outR hS0 hS48 hnwa hreg (by decide) ha with ha | ha
      · exact .inr (.inl ha)
      · exact .inr (.inr (.inl (.inl ha)))
    · exact ha.elim
    · rcases ha with ha | ha | ha
      · exact .inl ha
      · refine .inr (.inl ?_)
        unfold scratch
        rw [inRange_iff (by rw [hlo]; omega), hlo] at ha ⊢
        omega
      · exact .inr (.inr (.inl (.inr ha)))
    · exact .inr (.inr (.inr ha))
  · rcases hrt'.2.2.2 a ha with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))
  · rw [hblk]
    intro b hb'
    rw [List.mem_singleton] at hb'
    subst hb'
    exact ⟨by rw [hlv]; exact List.mem_cons_self .., fun j hj => hk _ (hH.1 j hj), hH.2.1⟩
  · intro j hj
    have hj' : j < 24 * (g 20).toNat := by
      simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hj; omega
    rw [hso _ fun hin => not_entR (hbad j hj') (hW _ hin)]
    exact hby j hj
  · rw [hblk]; exact hlv
  · refine .inr fun b hb' => ?_
    rw [hblk, List.mem_singleton] at hb'
    subst hb'
    exact ⟨fun j hj => hk _ (hH.1 j hj), hH.2.1, hH.2.2⟩
  · rintro p ⟨r, hr, hin⟩ ho
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (a := p) (n := 16)
      ((inRange_nat hnwa).mp hin).1 ((inRange_nat hnwa).mp hin).2
    exact not_entR (hrt'.2.2.2 _ ho) (hraw i hi)
  · rw [hblk]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        stackRegion]
      exact ⟨hnwa, by unfold NoWrap; rw [hlo]; omega, hH.2.1⟩
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true,
        stackRegion]
      refine ⟨⟨hapa, apart_of (by omega) hN hraw hbad fun x he hb' => not_entR hb' he⟩,
        apart_of (by omega) hN (P := fun x => (m0.dmem.get? x).isSome ∧ ¬σ0.own x ∧
          ¬InRegions (h.block 24) x)
          (Q := fun x => σ0.own x ∨ Unm m0 x ∨ InRegions (h.block 24) x)
          (fun i hi => ?_) hbad fun x hx hb' => ?_⟩
      · have ht : (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat =
            (rspOf m0).toNat - S + i := by rw [toNat_add_ofNat _ _ (by omega), hlo]
        exact stack_okR hpre (by omega) (by omega)
      · rcases hb' with hb' | hb' | hb'
        · exact hx.2.1 hb'
        · have := hx.1; unfold Unm at hb'; rw [Option.isNone_iff_eq_none.mp hb'] at this; cases this
        · exact hx.2.2 hb'

/-- `len + additional` overflowed: `handle_error`. -/
theorem ovf_step (hp : NativeRustcX64.Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    {Q : MachineState → Prop}
    (hA : At2 k m0 48 (OutR σ0 S 24 h m0) NoH ovf (fun _ _ => True) g st) :
    Eventually (step1 Host.exe) (fun st' => Q st' ∨ AtStop st') st := by
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wOvf ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  intro st' ⟨hm, hc, hpc⟩
  exact .done _ (.inr (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩))

end


/-- **`do_reserve_and_handle` of `keccak_gkr` meets `ReserveSpecFor reserveSym 24 8 false`**, given
`finish_grow`'s contract with 48 bytes less of stack. -/
theorem reserve_spec [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) {rt : Runtime} {S Sf : Nat}
    (hfg : FinishGrowKg.FgSpecKg rt Sf 24) (hS : Sf + 48 ≤ S) :
    ReserveSpecFor reserveSym 24 8 false rt S := by
  intro σ0 h m0 hpre
  rw [show Kraken.label! reserveSym = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step hp hfg hS hpre) fun st hst => ?_
  rcases hst with ⟨g, hA⟩ | ⟨g, hA⟩
  · exact ovf_step hp hA
  · exact post_step hp hpre (by omega) hA

/-- **`do_reserve_and_handle` of `keccak_gkr`**, from the allocator's contracts: `finish_grow`
takes 48 bytes of stack and the allocator `Sr`, `do_reserve_and_handle` 48 more. -/
theorem reserve_kg_spec [Host] {k kf : Nat} (hp : NativeRustcX64.Placed code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow4.code kf) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 96 ≤ S) :
    ReserveSpecFor reserveSym 24 8 false rt S :=
  reserve_spec hp (FinishGrowKg.fg_spec hpf hmal hre (S := Sr + 48) (Nat.le_refl _)) (by omega)

end

#guard_axioms reserve_kg_spec
end ProverAsm.Runtime.X64.ReserveKg
