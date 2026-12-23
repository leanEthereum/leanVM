module

public import ProverX64V3Clmul.Ntt.Transpose.Tile
public import ProverX64V3Clmul.Runtime.Register
public import ProverAsm.Runtime.X64.GotSlots
public meta import ProverX64V3Clmul.Ntt.Transpose.Walks

/-!
# `transpose_lane_major`'s task closure: `register`

At the head's leaf at the call of `register` (`head_step`'s `kReg`: the thread's first use of
`SCRATCH`, its state byte `1`), `head_c365` takes `register`'s contract with the runtime's live
blocks kept (`RegisterLive`) to the cut `c365`, at a tile's start (`PT`). `c365_c98` sets the state
byte to `0` (alive) and reaches `.L…_13` (`c98`).

A call from the frame's base gives its callee the `56 + S` bytes below the frame (`Ok.rtPreCall`);
the runtime's state after it is `RtNow` again when the call keeps the live blocks
(`RtNow.of_post`).
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0
open ProverAsm.Witness.X64.Tramp.Run (inRange_one)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- **`register`'s contract with the live blocks kept**: `RegisterPost` with `σ'.live = σ.live` for
`KeepsLive` (`__cxa_thread_atexit_impl` records the destructor in the runtime's own memory and hands
out no block). -/
def RegisterLive [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! registerLbl) (Runtime.Register.RegisterPre rt S σ)
    (fun m m' ↦ (∃ σ', RtPost rt (S + 56) σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∧
      m'.df = false)

end

public section

theorem cxa_mem : "__cxa_thread_atexit_impl" ∈ runtimeSyms := by decide

/-- **A scratch survives its state byte set to `0`** (alive). -/
theorem ScratchAt.setAlive {d d' : DataMem} {cell : BitVec 64} {line : BitVec 64 × Nat}
    (h : ScratchAt d cell line) (hk : Kept d d') (hs : SameOutside d d' (· = cell + 32#64))
    (hb : d'.get? (cell + 32#64) = some 0) : ScratchAt d' cell line := by
  obtain ⟨h0, h8, h16, ⟨len, h24, hlen⟩, -, hal, hnw, hmap, hcm, hcnw⟩ := h
  have ne : ∀ j, j < 32 → cell + BitVec.ofNat 64 j ≠ cell + BitVec.ofNat 64 32 := fun j hj he ↦ by
    unfold NoWrap scratchCellBytes at hcnw
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  have off : ∀ o, o + 8 ≤ 32 → ∀ i < 8, (d.get? (cell + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome →
      ¬ cell + BitVec.ofNat 64 o + BitVec.ofNat 64 i = cell + 32#64 := fun o ho i hi _ he ↦
    ne (o + i) (by omega) (by rw [← add_ofNat_add]; exact he)
  refine ⟨h0.of_sameOutside hs fun i hi _ he ↦ ne i (by omega) he, h8.of_sameOutside hs (off 8 (by decide)),
    h16.of_sameOutside hs (off 16 (by decide)), ⟨len, h24.of_sameOutside hs (off 24 (by decide)), hlen⟩,
    ⟨0, wordAt_of_digits (by decide) fun i hi ↦ ?_, .inl rfl⟩, hal, hnw, fun i hi ↦ hk _ (hmap i hi),
    fun i hi ↦ hk _ (hcm i hi), hcnw⟩
  obtain rfl : i = 0 := by omega
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hb]
  rfl

variable [Kraken.Labels] {x : Ctx}

theorem Ok.cxa (hx : Ok x) : (Kraken.label! "__cxa_thread_atexit_impl").toBitVec ≠ 0 :=
  hx.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The callees' stack is the call's stack below the frame. -/
theorem Ok.fb_sub (hx : Ok x) : x.fb - BitVec.ofNat 64 (x.S + 56) = x.lo := by
  obtain ⟨n1, n2, n3⟩ := hx.n_toNat
  have hfb := (hx.frameByte (i := 0) (by decide)).1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hfb
  apply BitVec.eq_of_toNat_eq
  simp only [Ctx.lo]
  rw [BitVec.toNat_sub, BitVec.toNat_sub, hfb, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Ctx.n, tlmStack, tlmFrame, Ctx.rsp0] at *
  omega

/-- A byte of the callees' stack, at a call from the frame's base, is outer memory. -/
theorem Ok.calleeStack (hx : Ok x) {d : MachineData} (hrsp : rspOf d = x.fb) {p : BitVec 64}
    (h : scratch d (x.S + 56) p) : InRange x.lo (x.n - 176) p := by
  unfold scratch at h
  rw [hrsp, hx.fb_sub] at h
  rwa [show x.n - 176 = x.S + 56 by simp only [Ctx.n, tlmStack, tlmFrame]; omega]

/-- A byte of the callees' stack or the return address, at a call from the frame's base, is one of
the call's stack. -/
theorem Ok.calleeRet (hx : Ok x) {d : MachineData} (hrsp : rspOf d = x.fb) {p : BitVec 64}
    (h : scratchRet d (x.S + 56) p) : scratchRet x.m0 x.n p := by
  unfold scratchRet at *
  rw [hrsp, hx.fb_sub] at h
  show InRange x.lo (x.n + 8) p
  unfold InRange at *
  have : x.S + 56 + 8 ≤ x.n + 8 := by simp only [Ctx.n, tlmStack, tlmFrame]; omega
  omega

/-- **The runtime's precondition at a call from the frame's base**, for `S + 56` bytes of stack
(`register`'s `56` and its callee's `S`), from the runtime at `σ`, which owns only what it owned at
the entry, what was not data memory or the scratches' lines then. -/
theorem Ok.rtPreCall (hx : Ok x) {σ : RtState} {d : MachineData} (hrt : RtAt x.rt σ d.dmem)
    (hown : ∀ p, σ.own p → x.σ0.own p ∨ (x.m0.dmem.get? p).isNone ∨
      ∃ i < x.T, InRange (lineBlock (x.lines i)).1 (lineBlock (x.lines i)).2 p)
    (hk : Kept x.m0.dmem d.dmem) (hrsp : rspOf d = x.fb) : RtPre x.rt (x.S + 56) σ d := by
  obtain ⟨n1, n2, n3⟩ := hx.n_toNat
  have hfb := (hx.frameByte (i := 0) (by decide)).1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hfb
  have hst0 := hx.stack
  refine ⟨⟨?_, ?_, ?_⟩, hrt.1, hrt.2.1, fun p hp ho ↦ ?_, hrt.2.2,
    fun l hl i hi hp ↦ hx.gotOffStack hl hi (hx.calleeRet hrsp hp)⟩
  · rw [hrsp, hfb]; simp only [Ctx.n, tlmStack, tlmFrame, Ctx.rsp0] at *; omega
  · rw [hrsp, hfb]; simp only [Ctx.rsp0] at *; omega
  · rw [hrsp, hx.fb_sub]
    intro i hi
    exact hk _ (hst0.2.2 i (by simp only [Ctx.n, tlmStack, tlmFrame] at *; omega))
  · have hr := hx.calleeRet hrsp hp
    rcases hown p ho with h | h | ⟨i, hi, h⟩
    · exact hx.stackNotOwn hr h
    · have := hx.stackMapped hr
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact hx.scratchOff i hi p (.inr h) hr

/-- **The runtime at a tile after a call** that keeps the live blocks and whose stack is the call's. -/
theorem RtNow.of_post (hx : Ok x) {σ σ' : RtState} {l : BitVec 64 × Nat} {d d' : MachineData}
    {S : Nat} (hst : RtStep x.rt x.T x.tbs x.off x.σ0 x.lines σ (Function.update x.lines 0 l) x.m0 d)
    (ho : ∀ p, σ.own p → x.Out p ∨ Unm x.m0 p) (hk0 : Kept x.m0.dmem d.dmem)
    (hpost : RtPost x.rt S σ σ' (fun _ ↦ False) d d') (hlive : σ'.live = σ.live)
    (hscr : ∀ p, scratch d S p → scratchRet x.m0 x.n p) : RtNow x d' := by
  obtain ⟨-, hts, h3, h4, h5, h6⟩ := hst
  obtain ⟨hsv, hinv, hla, hso, hown, hgot⟩ := hpost
  have unm : ∀ p, (d.dmem.get? p).isNone → Unm x.m0 p := fun p h ↦ by
    unfold Unm
    cases h0 : x.m0.dmem.get? p
    · rfl
    · have := hk0 p (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  refine ⟨σ', l, ⟨⟨hinv, hla, hgot⟩, fun i hi ↦ ?_, h3, fun b hb hn ↦ by rw [hlive]; exact h4 b hb hn,
    fun p hp ↦ ?_, fun b hb hn ↦ h6 b (by rw [← hlive]; exact hb) hn⟩, fun p hp ↦ ?_⟩
  · obtain ⟨hsc, hlv, hdis, hcell⟩ := hts i hi
    refine ⟨hsc.of_sameOutside hsv.2 hso fun j hj hm hR ↦ ?_, fun h ↦ by rw [hlive]; exact hlv h,
      hdis, fun p hp ↦ ⟨fun ho' ↦ ?_, (hcell p hp).2⟩⟩
    · rcases hR with h | h | h | h
      · exact (hcell _ (inRange_self hj)).1 h
      · exact hx.scratchOff i hi _ (.inl (inRange_self hj)) (hscr _ h)
      · exact h
      · rw [Option.isNone_iff_eq_none.mp h] at hm
        cases hm
    · rcases hown p ho' with h | h | h
      · exact (hcell p hp).1 h
      · have := mapped_of_inRange hsc.2.2.2.2.2.2.2.2.1 hp
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
      · exact h
  · rcases hown p hp with h | h | h
    · exact h5 p h
    · exact .inr (.inl (unm p h))
    · exact h.elim
  · rcases hown p hp with h | h | h
    · exact ho p h
    · exact .inr (unm p h)
    · exact h.elim

/-- **The runtime at a tile after the state byte set to `0`.** -/
theorem RtNow.setAlive (hx : Ok x) {d d' : MachineData} (h : RtNow x d) (hk : Kept d.dmem d'.dmem)
    (hs : SameOutside d.dmem d'.dmem (· = x.cell + 32#64))
    (hb : d'.dmem.get? (x.cell + 32#64) = some 0) : RtNow x d' := by
  obtain ⟨σ, l, ⟨hrt, hts, h3, h4, h5, h6⟩, ho⟩ := h
  have hin : InRange x.cell scratchCellBytes (x.cell + 32#64) := inRange_self (i := 32) (by decide)
  have hnot := ((hts 0 hx.tlsT).2.2.2 _ hin).1
  refine ⟨σ, l, ⟨⟨x.rt.inv_frame σ _ _ hrt.1 fun p hp ↦ hs p fun he ↦ hnot (he ▸ hp),
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2 hs
      fun l hl i hi he ↦ (hx.linesOff _ (.inl hin)).2 l hl i hi (inRange_one.mpr he)⟩,
    fun i hi ↦ ⟨?_, (hts i hi).2.1, (hts i hi).2.2.1, (hts i hi).2.2.2⟩, h3, h4, h5, h6⟩, ho⟩
  by_cases hi0 : i = 0
  · subst hi0
    exact ScratchAt.setAlive (hts 0 hi).1 hk hs hb
  · exact (hts i hi).1.of_sameOutside hk hs fun j hj _ he ↦
      (hts 0 hx.tlsT).2.2.1 i hi (Ne.symm hi0) _ (.inl hin) (he ▸ .inl (inRange_self hj))

omit [Kraken.Labels] in
/-- A byte of a range of the cell (region `8`) is the cell's. -/
theorem cell_lim {env : Env} (hb8 : env.regions[8]? = some (x.cell, 40)) {o e : Nat} (he : e ≤ 40)
    {a : BitVec 64} (h : InLim env [(8, o, e)] a) : InRange x.cell scratchCellBytes a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb8] at hb
  cases hb
  dsimp only at h1 h2
  have := a.isLt
  unfold InRange scratchCellBytes
  rw [BitVec.toNat_sub]
  omega

omit [Kraken.Labels] in
/-- The state byte's range is the cell's byte `32`. -/
theorem cell_lim32 {env : Env} (hb8 : env.regions[8]? = some (x.cell, 40)) {a : BitVec 64}
    (h : InLim env [(8, 32, 33)] a) : a = x.cell + 32#64 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb8] at hb
  cases hb
  dsimp only at h1 h2
  have := a.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

end

public section
variable [Host] {k : Nat} {x : Ctx}

/-- **`register`'s call**: from the head's leaf at the call to `c365`, at a tile's start (`PT`). -/
theorem head_c365 (hx : Ok x) (hreg : RegisterLive x.rt x.S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 176 x.Out (Hh x) head (Ph x) g st) {S : SState}
    {st1 : MachineState} (hok : callOk2 σReg [] [] head c365 9 S [(0, 0, 120)] [] [] = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0))
    (hm : Match (head.envAt k (gD x g) st.data) S st1.data)
    (hpc : Stop.Ok (head.envAt k (gD x g) st.data) k st1 (.call registerLbl 365)) :
    Eventually (step1 Host.exe)
      (fun st2 ↦ ∃ g', At2 k x.m0 176 x.Out (Hh x) c365 (PT x) g' st2) st1 := by
  have hA' := head_gD hA
  obtain ⟨hHG, hlo, hhi, hdone, hmo, hrt, hdf⟩ := hA'.p
  let env := head.envAt k (gD x g) st.data
  have hwi : writesWithin S [(0, 0, 120)] = true := by
    simp only [callOk2, Bool.and_eq_true] at hok
    exact hok.1.1.1.1.2
  have hk := hm.kept_ro hA'.wf
  have hW := hm.sameOutside_within hA'.wf hwi
  have hWs : ∀ a, InLim env [(0, 0, 120)] a → scratchRet x.m0 x.n a := fun a h ↦
    (hx.frameLim (c := head) rfl (g17_eq hA') (by decide) h).1
  have hk1 : Kept x.m0.dmem st1.data.dmem := hA'.kept.trans hk
  have hrsp1 : rspOf st1.data = x.fb := (hm.regs .rsp _ hrsp).trans (by
    show env.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (b := gD x g 17) (n := 184) rfl, g17_eq hA',
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
  have e18 : gD x g 18 = gotAddr "memcpy" :=
    (Env.base_eq (env := env) (b := gD x g 18) (n := 8) rfl).symm.trans (hA'.m.labels _ 2 rfl)
  have e19 : gD x g 19 = gotAddr "memset" :=
    (Env.base_eq (env := env) (b := gD x g 19) (n := 8) rfl).symm.trans (hA'.m.labels _ 3 rfl)
  obtain ⟨σ, l, hst1, ho1⟩ := hrt.trans hx hk hW hWs
  have hpre1 := hx.rtPreCall hst1.1 hst1.2.2.2.2.1 hk1 hrsp1
  have unm : ∀ p, (st1.data.dmem.get? p).isNone → Unm x.m0 p := fun p h ↦ by
    unfold Unm
    cases h0 : x.m0.dmem.get? p
    · rfl
    · have := hk1 p (by rw [h0]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  -- The head's regions are none of the runtime's, nor on the callee's stack.
  have happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch st1.data (x.S + 56) (b + BitVec.ofNat 64 i) ∨
        (fun _ ↦ False) (b + BitVec.ofNat 64 i)) := fun r b n hr i hi h ↦ by
    have hout := hA'.outer r b n hr (by simp [head]) i hi
    have hr9 : r < 9 := by
      have h' : (head.regions (gD x g))[r]? = some (b, n) := hr
      rw [Cut.regions_get] at h'
      refine Nat.lt_of_not_le fun hc ↦ ?_
      rw [List.getElem?_eq_none (by show 9 ≤ r; exact hc)] at h'
      cases h'
    have hmap0 := hx.mappedH (c := head) rfl hHG (g17_eq hA') (hA'.fixed.regs .rdi) e18 e19 hr9 hr
      i hi
    rcases h with h | h | h
    · rcases ho1 _ h with h | h
      · exact hout h
      · unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at hmap0
        cases hmap0
    · exact hout (.inl (hx.calleeStack hrsp1 h))
    · exact h
  refine Eventually.mono (At2.call (H' := Hh x) (P' := PT x) hA' hm hpc (hreg σ)
    ⟨hpre1, hm.df.trans hdf, (RtPre.gotAt hpre1 (List.singleton_sublist.mpr cxa_mem)
      (areas := []) fun _ h ↦ absurd h List.not_mem_nil).1, hx.cxa⟩ rfl
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data (x.S + 56) a ∨ (fun _ ↦ False) a ∨
      (st1.data.dmem.get? a).isNone) hok fun st2 ⟨⟨σ', hpost, hlive⟩, hdf2⟩ ↦ ?_)
    fun st2 h ↦ ⟨_, h⟩
  let g' := gC σReg [] [] env st2.data
  have hHG' : HG x g' := hHG
  have e30 : g' 30 = gD x g 30 := rfl
  have hfoot : ∀ a, (InLim env [(0, 0, 120)] a ∨ (σ.own a ∨ scratch st1.data (x.S + 56) a ∨
      (fun _ ↦ False) a ∨ (st1.data.dmem.get? a).isNone)) → Foot x a := fun a h ↦ by
    rcases h with h | h | h | h | h
    · exact .inl (hWs a h)
    · exact (ho1 a h).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
    · exact .inl (outLow (hx.calleeStack hrsp1 h))
    · exact h.elim
    · exact .inr (.inr (.inl (unm a h)))
  have hs2 := hW.trans hpost.2.2.2.1
  have hmo2 := hmo.trans hx hs2 hfoot
  refine ⟨CallEff.of_rtpost (E := env) (Out := x.Out) (B := c365) (g' := g') (p := 9) (clim := [])
      hpost hk1 ho1 (fun a h ↦ .inl (.inl (hx.calleeStack hrsp1 h))) (fun _ h ↦ h.elim)
      (fun r b n hr i hi ↦ hk _ (hA'.wf.mapped r b n hr i hi)) happ,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by decide),
    fun q hq ↦ aliasesH_eval (c := c365) hx rfl hHG' hmo2 q
      (by rw [show c365.aliases = aliasesH from rfl] at hq; exact hq),
    fun q hq ↦ by simp [c365, base] at hq, fun a h ↦ ?_,
    ⟨⟨hHG', hlo, hhi, hdone.trans hx (Nat.le_of_lt hhi) hs2 hfoot, hmo2,
      RtNow.of_post hx hst1 ho1 hk1 hpost hlive fun p h ↦ outLow (hx.calleeStack hrsp1 h), hdf2⟩,
      head_VG hx hA'.p rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩⟩
  rcases covered_cov (gC_gok σReg [] [] env st2.data) headReg_cov (H' := Hh x g')
      (fun a h ↦ by unfold Hh at h ⊢; rwa [e30]) a h with h | h
  · exact .inl h
  · exact .inr (.inl h)

/-- **After `register`, `.L…_13`**: the state byte set to `0` (alive). -/
theorem c365_c98 (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 176 x.Out (Hh x) c365 (PT x) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 176 x.Out (Hh x) c98 (PT x) g' st') st := by
  obtain ⟨⟨hHG, hlo, hhi, hdone, hmo, hrt, hdf⟩, hVG⟩ := hA.p
  let env := c365.envAt k g st.data
  have hb8 : env.regions[8]? = some (x.cell, 40) := by
    show some (g 29, 40) = _; rw [hHG.2.2.2.2.1]
  refine At2.walk hp hA w365 ⟨trivial, trivial, trivial⟩
    ⟨?_, fun _ ⟨_, hc, _⟩ ↦ by
      have h := hc.1
      change CmpOp.apply .eq .W64 ((Sym.load 8 0 8).eval env) (BitVec.ofNat 64 0) = false at h
      rw [(cell_vals hx hb8 hrt).1] at h
      exact absurd h (by decide), trivial⟩
  intro st' ⟨hm, _, hpc⟩
  refine .done _ ⟨gOf [] env, ?_⟩
  have hok := w365_0
  have hwi : writesWithin w365.S0 [(8, 32, 33)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hk := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf hwi
  have hs32 : SameOutside st.data.dmem st'.data.dmem (· = x.cell + 32#64) :=
    hW.mono fun a h ↦ cell_lim32 hb8 h
  have hb : st'.data.dmem.get? (x.cell + 32#64) = some 0 := by
    have h := hm.bytesAt_write hb8 (o := 32) (n := 1) (v := .lit 0) (by decide) fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact w365_state
    have h0 := h 0 (by simp)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    rw [h0, show (Sym.lit 0).eval env = 0#64 from rfl]
    decide
  have hfoot : ∀ a, InLim env [(8, 32, 33)] a → Foot x a := fun a h ↦
    .inr (.inr (.inr ⟨0, hx.tlsT, .inl (cell_lim hb8 (by decide) h)⟩))
  have hk' : Kept x.m0.dmem st'.data.dmem := hA.kept.trans hk
  have hmo' := hmo.trans hx hW hfoot
  have e17 : gOf [] env 17 = x.fb := g17_eq hA
  have hP' : PT x (gOf [] env) st'.data :=
    ⟨⟨hHG, hlo, hhi, hdone.trans hx (Nat.le_of_lt hhi) hW hfoot, hmo',
      hrt.setAlive hx hk hs32 hb, hm.df.trans hdf⟩, hVG⟩
  exact hA.next (S := w365.S0) (B := c98) (σ := []) (p := 9) (lim := [(8, 32, 33)]) hm hpc hok
    (fresh98 hx hHG hVG e17 hk')
    (fun q hq ↦ aliasesV_eval (c := c98) hx rfl hHG hVG hmo' q hq)
    (fun q hq ↦ by simp [c98, base] at hq)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) w365_cov (H' := Hh x (gOf [] env)) fun _ h ↦ h) hP'

end

end ProverX64V3Clmul.Ntt.Transpose
