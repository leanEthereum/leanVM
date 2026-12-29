module

public import ProverAsm.Bus.X64.LayoutTables.Extend.Start
public import ProverAsm.Bus.X64.LayoutTables.ContractCallees
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.Extend.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormSpecExtend

/-!
# `spec_extend`: from the entry to the loop

From the entry (`entry_step`): an empty slice goes to `done`; `n` forms with room for them go to `head` with the
old buffer; fewer than `n` elements free, `do_reserve_and_handle`, back at `res` (`ResP`) with a buffer with room.
From `res` (`res_step`): to `head`, or `done` for an empty slice. A leaf that writes the frame only, from a cut
with the heap and no clone, enters the loop before form `0` (`start_head`) or ends with no form (`start_done`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Extend

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive LiveSwap NotOwned stackRegion)
open ProverX64V3Clmul.Verifier.LayoutFormSpecExtend

set_option Elab.async false

@[expose] public section

/-- The test before `do_reserve_and_handle`: the count `n` above the free elements `cap - len`. -/
abbrev roomC : SBool :=
  .and (.not (.cmp .ult .W64 nS (.bin .sub .W64 (.load 1 0 8) (.load 1 16 8))))
    (.not (.cmp .eq .W64 nS (.bin .sub .W64 (.load 1 0 8) (.load 1 16 8))))

/-- **The room test**: taken when the `n` forms do not fit after the `l` elements in the capacity `c`. -/
theorem room_iff [Kraken.Labels] {env : Env} {bb : Bool} {c l n : Nat} (hl : l ≤ c) (hc : c < 2 ^ 64)
    (hn : n < 2 ^ 64) (h0 : env.load 1 0 8 = BitVec.ofNat 64 c) (h16 : env.load 1 16 8 = BitVec.ofNat 64 l)
    (hN : nS.eval env = BitVec.ofNat 64 n) (h : roomC.eval env = bb) : bb = true ↔ c < l + n := by
  rw [gt_test _ _ h, hN]
  have e : (Sym.bin .sub .W64 (.load 1 0 8) (.load 1 16 8)).eval env = BitVec.ofNat 64 c - BitVec.ofNat 64 l := by
    show BinOp.apply .sub .W64 (env.load 1 0 8) (env.load 1 16 8) = _
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, h0, h16]
  have hle : BitVec.ofNat 64 l ≤ BitVec.ofNat 64 c := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hc]
    exact hl
  rw [e, BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr H : Nat} {σ0 : RtState} {b : Buf} {l : Nat} {fs : List FormRs}
  {ts : List (Option Node)} {hs : List Nat} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {lim : List (Nat × Nat × Nat)}

/-- A byte a leaf writes on the frame (region 0, within its 104 bytes) is on the stack. -/
theorem lim_stack (hC : Ctx 96 S [] (σX σ0 b) m0) {E : Env}
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 96, 104))
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 104)) = true) {a : BitVec 64} (ha : InLim E lim a) :
    scratchRet m0 S a := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  have hlo := rsp_sub (x := rspOf m0) (n := 96) (by omega)
  obtain ⟨q, hq, bb, sz, hb, h1, h2⟩ := ha
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rw [hq'.1, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [hlo] at h1 h2
  exact frame_stack hC (by omega) (by omega)

/-- A cut with two regions has no region 3. -/
theorem no_reg3 (h2 : A.rs.length = 2) {d : MachineData} {bb : BitVec 64} {n : Nat}
    (hb : (A.envAt k g d).regions[3]? = some (bb, n)) : False := by
  have hb' : (A.regions g)[3]? = some (bb, n) := hb
  rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb'
  cases hb'

/-- **Into the loop before form `0`**, from a `Std` cut with two regions and the heap with no clone, by a leaf
that writes the frame only: the count `n` (nonzero) in ghost 34. -/
theorem start_head (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0)
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) A P g st (rtRel (σX σ0 b).own)) (hAs : Std A = true)
    (h2 : A.rs.length = 2) (hdf : st.data.df = false) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + head.i)) {e34 : Sym} (hok : edgeOk2 (σ0Head e34) A head 2 Sy lim = true)
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 104)) = true)
    (hcov : (A.dirty ++ lim).all (covered (σ0Head e34) [] A head) = true)
    (h34 : e34.eval (A.envAt k g st.data) = BitVec.ofNat 64 fs.length) (hne : fs ≠ []) {b' : Buf}
    (hH : Heap rt σ0 b l fs m0 b' [] st.data) :
    At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) head (LoopP rt σ0 b l fs m0 0)
      (gOf (σ0Head e34) (A.envAt k g st.data)) st' (rtRel (σX σ0 b).own) := by
  obtain ⟨σ, -, hv, hroom, hsz, -, -, -, -, -⟩ := id hH
  obtain ⟨-, h8, h16⟩ := vec_loads hA hAs hv
  have hfr : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 96, 104) := by
    rw [show (A.envAt k g st.data).regions[0]? = (A.regions g)[0]? from rfl, region_get hAs (by decide),
      ← base17 hA]
    rfl
  have hl' : lim.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ 104)) || (q.1 == 3 && decide (q.2.2 ≤ 24))) = true :=
    List.all_eq_true.mpr fun q hq => by
      have := List.all_eq_true.mp hl q hq
      simp only [Bool.or_eq_true, this, true_or]
  obtain ⟨hH', -⟩ := heap_leaf (fs' := []) h hC hA hm (edgeOk2_within hok) hl' hfr
    (fun bb n hb => (no_reg3 h2 hb).elim) hH ⟨rfl, fun i hi => absurd hi (by simp)⟩ (fun _ hx => hx)
    (by simp; omega)
  have hlen : 0 < fs.length := List.length_pos_iff.mpr hne
  refine to_head h hC hA hm hpc hok rfl rfl rfl (e31 := .lit 0) (e32 := slotS) rfl rfl rfl rfl
    (fun a ha => ha.elim (fun ha => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov ha)) .inr)
    ⟨(df_leaf hm).trans hdf, hlen, rfl, ?_, ?_, b', [], ?_, hH', ?_, TreeHts.nil⟩
  · show (A.envAt k g st.data).load 1 16 8 = _
    rw [h16, Nat.add_zero]
  · show e34.eval (A.envAt k g st.data) = _
    rw [h34, Nat.sub_zero]
  · exact slotS_eval h8 h16 (by omega)
  · rw [List.take_zero]
    exact ⟨rfl, fun i hi => absurd hi (by simp)⟩

/-- **To `done` with no form**, from a `Std` cut with two regions and the heap with no clone, by a leaf that
writes the frame only. -/
theorem start_done (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0)
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) A P g st (rtRel (σX σ0 b).own)) (hAs : Std A = true)
    (h2 : A.rs.length = 2) (hdf : st.data.df = false) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + done.i)) (hok : edgeOk2 [(33, .load 1 16 8)] A done 2 Sy lim = true)
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 104)) = true)
    (hcov : (A.dirty ++ lim).all (covered [(33, .load 1 16 8)] [] A done) = true) (hnil : fs = []) {b' : Buf}
    (hH : Heap rt σ0 b l fs m0 b' [] st.data) :
    At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) done (DoneP rt σ0 b l fs m0)
      (gOf [(33, .load 1 16 8)] (A.envAt k g st.data)) st' (rtRel (σX σ0 b).own) := by
  obtain ⟨σ, -, hv, -, -, -, -, -, -, -⟩ := id hH
  obtain ⟨-, -, h16⟩ := vec_loads hA hAs hv
  have hfr : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 96, 104) := by
    rw [show (A.envAt k g st.data).regions[0]? = (A.regions g)[0]? from rfl, region_get hAs (by decide),
      ← base17 hA]
    rfl
  have hl' : lim.all (fun q => (q.1 == 0 && decide (q.2.2 ≤ 104)) || (q.1 == 3 && decide (q.2.2 ≤ 24))) = true :=
    List.all_eq_true.mpr fun q hq => by
      have := List.all_eq_true.mp hl q hq
      simp only [Bool.or_eq_true, this, true_or]
  obtain ⟨hH', -⟩ := heap_leaf (fs' := []) h hC hA hm (edgeOk2_within hok) hl' hfr
    (fun bb n hb => (no_reg3 h2 hb).elim) hH ⟨rfl, fun i hi => absurd hi (by simp)⟩ (fun _ hx => hx)
    (by simp only [List.length_nil, Nat.add_zero]; exact hv.2.2.2.1)
  subst hnil
  refine hA.next hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a ha => ha.elim (fun ha => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov ha)) .inr)
    ⟨(df_leaf hm).trans hdf, ?_, b', [], hH', ⟨rfl, fun i hi => absurd hi (by simp)⟩, TreeHts.nil⟩
  show (A.envAt k g st.data).load 1 16 8 = _
  rw [h16, List.length_nil, Nat.add_zero]

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- **From the entry**: an empty slice to `done`; the `n` forms fitting to `head` with the old buffer; otherwise
`do_reserve_and_handle` to `res`, or a stop. -/
theorem entry_step (hp : Placed code k) (hres : VerifierReserveSpec rt Sr 24) (hSr : Sr + 96 ≤ S)
    (h : SpecExtendPre rt S H σ0 b l fs ts hs m0) (hC : Ctx 96 S [] (σX σ0 b) m0) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨
      (∃ g, At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) res (ResP rt σ0 b l fs m0) g st
          (rtRel (σX σ0 b).own)) ∨
      (∃ g, At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) head (LoopP rt σ0 b l fs m0 0) g st
          (rtRel (σX σ0 b).own)) ∨
      ∃ g, At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) done (DoneP rt σ0 b l fs m0) g st
          (rtRel (σX σ0 b).own))
      ⟨m0, Host.addrOf k⟩ := by
  have hA := (entry_at (k := k) h hC).toRel (rel := rtRel (σX σ0 b).own)
  have hAs : Std entry = true := by decide
  have hstd := std_cut h hA hAs nofun
  have hv := h.2.2.2.1
  have hcn : b.cap < 2 ^ 64 := by have := h.2.2.2.2.1; omega
  have hn := len_lt h
  obtain ⟨h0, -, h16⟩ := vec_loads hA hAs hv
  have hN : nS.eval (entry.envAt k (g0 m0) m0) = BitVec.ofNat 64 fs.length :=
    nS_eval (p := reg m0 .rsi) ((base0 hA).2.2.2.trans h.2.2.2.2.2.1) (base0 hA).2.2.1 hn
  have hfr : (entry.envAt k (g0 m0) m0).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 96, 104) := by
    rw [entry_regions]; rfl
  have hrt0 : RtOk rt (σX σ0 b) m0 σ0 m0 :=
    ⟨⟨(pre_rt h).2.1, (pre_rt h).2.2.1, (pre_rt h).2.2.2.2.1⟩, fun a h => .inl (.inl h), HoleKept.refl m0, rfl, rfl⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨rfl, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- fewer than `n` free: `do_reserve_and_handle`
    have hlt : b.cap < l + fs.length := (room_iff hv.2.2.2.1 hcn (by omega) h0 h16 hN hc.1).mp rfl
    have hok : callOk2 [(34, nS)] [] [] entry res 2 wEntry.S0 [(0, 0, 96)] [(1, 0, 16)] [] = true := by
      decide +kernel
    have hw := callOk2_within hok
    have hl : [(0, 0, 96)].all (fun q : Nat × Nat × Nat => q.1 == 0 && decide (q.2.2 ≤ 104)) = true := by decide
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hsame : ∀ a, ¬scratchRet m0 S a → st1.data.dmem.get? a = m0.dmem.get? a := fun a hns =>
      hm.sameOutside_within hA.wf hw a fun hin => hns (lim_stack hC hfr hl hin)
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 96 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      exact (hstd.ptr 0).trans (BitVec.add_zero _)
    have hrdi : reg st1.data .rdi = reg m0 .rdi := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 1 0) rfl]
      show (entry.envAt k (g0 m0) m0).base 1 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (show (entry.envAt k (g0 m0) m0).regions[1]? = some (reg m0 .rdi, 24) by
        rw [entry_regions]; rfl)]
      exact BitVec.add_zero _
    have hrsi : (reg st1.data .rsi).toNat = l := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi (.load 1 16 8) rfl]
      show ((entry.envAt k (g0 m0) m0).load 1 16 8).toNat = l
      rw [h16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hv.2.2.2.1; omega)]
    have hrdx : (reg st1.data .rdx).toNat = fs.length := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx nS rfl, hN, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    have hrcx : (reg st1.data .rcx).toNat = 24 := by
      rw [show reg st1.data .rcx = _ from hm.regs .rcx (.lit 24) rfl]
      rfl
    have hrt1 : RtOk rt (σX σ0 b) m0 σ0 st1.data :=
      rtOk_leaf hC hA hstd hm hw (by decide +kernel) hrt0 fun r hr bb n hb => by
        rw [entry_regions, List.getElem?_eq_none (by simp; omega)] at hb
        cases hb
    have hpre := reserve_pre h hC hSr hrsp hk1 ((df_leaf hm).trans h.2.1) hrt1
      (fun i hi => hsame _ (vec_mine h hi).2.2.1) hrdi hrsi hrcx
    refine Eventually.mono (At2.callS (Stp := AtStop) hA hm hpc (hres σ0 (hdr b)) hpre rfl (σ := [(34, nS)])
      (res := []) (resM := []) (p := 2) (lim := [(0, 0, 96)]) (clim := [(1, 0, 16)]) (cp := []) hok
      (Rc := fun a => σ0.own a ∨ scratch st1.data Sr a ∨ InRegions (b.block 24) a ∨
        (st1.data.dmem.get? a).isNone) fun st2 hQ => ?_) fun st2 h => h.elim (fun h => .inr (.inl ⟨_, h⟩)) .inl
    obtain ⟨σ', h', hrp, -, -, -, -, -, -, -, -, -, -, -, hdf2⟩ := id hQ
    rw [Pair.hdr_block b hcn] at hrp
    refine ⟨reserve_eff h hC hSr hrsp hk1 hrdi hrp, nofun, fresh2_none (by decide), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      (fun a ha => ha.elim (fun ha => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) ha))
        (fun ha => .inr (.inl ha))),
      hdf2, hN, ?_⟩
    exact reserve_heap h hC hSr hrsp hk1 hrt1.hole
      (fun a ha => hsame a (ha.elim (fun hv' => by
        obtain ⟨hnw, -, -, -⟩ := pre_rs h (r := (reg m0 .rdi, 24)) (List.mem_cons_self ..)
        have hnw' : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := hnw
        rw [inRange_iff hnw'] at hv'
        obtain ⟨j, hj, rfl⟩ := addr_of_range hv'.1 hv'.2
        exact (vec_mine h hj).2.2.1) fun ho => (old_mine h ho).2.2))
      hrdi hrsi hrdx (by have := hv.2.2.2.1; omega) hQ
  · -- an empty slice: `done`
    have hnil : fs = [] := nil_of_eq h (by
      have := (eqv_test _ _ hc.1).mp rfl
      rwa [show (Sym.var 4).eval (entry.envAt k (g0 m0) m0) = g0 m0 4 from rfl,
        show (Sym.var 3).eval (entry.envAt k (g0 m0) m0) = g0 m0 3 from rfl, (base0 hA).2.2.1,
        (base0 hA).2.2.2] at this)
    have hroom : l + fs.length ≤ b.cap := by rw [hnil]; exact hv.2.2.2.1
    exact .done _ (.inr (.inr (.inr ⟨_, start_done (lim := [(0, 0, 96)]) h hC hA hAs rfl h.2.1 hm hpc
      (by decide +kernel) (by decide) (by decide +kernel) hnil (heap0 h hroom)⟩)))
  · -- room for the `n` forms: `head`, with the old buffer
    have hroom : l + fs.length ≤ b.cap :=
      Nat.le_of_not_lt fun hlt => absurd ((room_iff hv.2.2.2.1 hcn (by omega) h0 h16 hN hc.2.1).mpr hlt)
        Bool.false_ne_true
    have hne : fs ≠ [] := fun hnil => by
      have he : (SBool.cmp .eq .W64 (.var 4) (.var 3)).eval (entry.envAt k (g0 m0) m0) = true := by
        refine (eqv_test (env := entry.envAt k (g0 m0) m0) (.var 4) (.var 3) rfl).mpr ?_
        show g0 m0 4 = g0 m0 3
        rw [(base0 hA).2.2.1, (base0 hA).2.2.2, h.2.2.2.2.2.1, hnil]
        exact (BitVec.add_zero _).symm
      rw [hc.1] at he
      cases he
    exact .done _ (.inr (.inr (.inl ⟨_, start_head (lim := [(0, 0, 96)]) h hC hA hAs rfl h.2.1 hm hpc
      (by decide +kernel) (by decide) (by decide +kernel) hN hne (heap0 h hroom)⟩)))

sym_walk wRes := run code (jumpTable code) cuts res.i res.S

/-- **After `do_reserve_and_handle`**: to `head`, or to `done` for an empty slice. -/
theorem res_step (hp : Placed code k) (h : SpecExtendPre rt S H σ0 b l fs ts hs m0)
    (hC : Ctx 96 S [] (σX σ0 b) m0)
    (hA : At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) res (ResP rt σ0 b l fs m0) g st
        (rtRel (σX σ0 b).own)) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) head (LoopP rt σ0 b l fs m0 0) g st
          (rtRel (σX σ0 b).own)) ∨
      ∃ g, At2 k m0 96 (Out 96 [] (σX σ0 b) S m0) (Hp (σX σ0 b) m0) done (DoneP rt σ0 b l fs m0) g st
          (rtRel (σX σ0 b).own)) st := by
  have hAs : Std res = true := by decide
  obtain ⟨hdf, h34, b', hH⟩ := hA.p
  have e4 : (Sym.var 4).eval (res.envAt k g st.data) = reg m0 .rsi := (base0 hA).2.2.1
  have e3 : (Sym.var 3).eval (res.envAt k g st.data) = reg m0 .rdx := (base0 hA).2.2.2
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRes ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- a nonempty slice: `head`
    have hne : fs ≠ [] := fun hnil => by
      have he : (SBool.cmp .eq .W64 (.var 4) (.var 3)).eval (res.envAt k g st.data) = true := by
        refine (eqv_test (env := res.envAt k g st.data) (.var 4) (.var 3) rfl).mpr ?_
        rw [e4, e3, h.2.2.2.2.2.1, hnil]
        exact (BitVec.add_zero _).symm
      have hc1 : (!(SBool.cmp .eq .W64 (.var 4) (.var 3)).eval (res.envAt k g st.data)) = true := hc.1
      rw [he] at hc1
      cases hc1
    exact .done _ (.inl ⟨_, start_head (lim := [(0, 16, 24)]) (e34 := .var 34) h hC hA hAs rfl hdf hm hpc
      (by decide +kernel) (by decide) (by decide +kernel) h34 hne hH⟩)
  · -- an empty slice: `done`
    have hnil : fs = [] := nil_of_eq h (by
      have he : (SBool.cmp .eq .W64 (.var 4) (.var 3)).eval (res.envAt k g st.data) = true := by
        have hc1 : (!(SBool.cmp .eq .W64 (.var 4) (.var 3)).eval (res.envAt k g st.data)) = false := hc.1
        revert hc1
        cases (SBool.cmp .eq .W64 (.var 4) (.var 3)).eval (res.envAt k g st.data) <;> simp
      have := (eqv_test _ _ he).mp rfl
      rwa [e4, e3] at this)
    exact .done _ (.inr ⟨_, start_done (lim := [(0, 16, 24)]) h hC hA hAs rfl hdf hm hpc (by decide +kernel)
      (by decide) (by decide +kernel) hnil hH⟩)

end

end

end ProverAsm.Bus.X64.LayoutTables.Extend
