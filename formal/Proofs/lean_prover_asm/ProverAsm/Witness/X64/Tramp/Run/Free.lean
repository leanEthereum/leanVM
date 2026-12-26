module

public import ProverAsm.Witness.X64.Tramp.Run.Slice
public meta import ProverAsm.Witness.X64.Tramp.Run.Walks

/-!
# `run`'s trampoline: a block task's frees

`c26_step`: with the task's block of the column done, `free` of `u` reaches `c32`; `c32_step`:
`free` of the state reaches the task's end (`c34`), the runtime as at the entry.
-/

namespace ProverAsm.Witness.X64.Tramp.Run

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- A block task's facts with its block of the column done, but the runtime. -/
def PD0 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseG x g ∧ TaskG x g ∧ BlockG x g ∧ ColDone x x.start ((g 25).toNat + 1) d.dmem ∧
    d.df = false ∧ g 32 ≠ 0 ∧ g 38 ≠ 0

/-- At the frees (`c26`): the block done, the state and `u` live. -/
def P26 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PD0 x g d ∧ RtNow x [(g 38, blockBytes), (g 32, blockBytes)] d.dmem

/-- After the first free (`c32`): the state live. -/
def P32 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PD0 x g d ∧ RtNow x [(g 32, blockBytes)] d.dmem

section
variable [Host] {k : Nat} {x : Ctx}

/-- **`free` of a live block of the trampoline's at a cut from the head on**: the runtime with the
block off, the finished blocks kept, as `At2.call` asks for it. -/
theorem free_eff (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 st2 : MachineState} {S : SState}
    (hA : At2 k x.m0 48 x.Out (Hh x) A P g st (rtRel x.σ0.own)) (hrs : A.rs = rs9) (hl : A.labels = labs)
    (hborn : A.born = []) (hB : BaseG x g) (hm : Match (A.envAt k g st.data) S st1.data)
    (hr : rspOf st1.data = x.fr - 8#64) {σ : RtState} (hrtσ : RtAt x.rt σ st1.data.dmem)
    (htls : TlsScratch σ x.T x.tbs x.off x.lines st1.data.dmem)
    {b : BitVec 64} {bs : List (BitVec 64 × Nat)} (hlive : σ.live = ((b, blockBytes) :: bs) ++ x.σ0.live)
    (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p) (hthr : SameThreads x.σ0 σ)
    (hborn' : ∀ c ∈ (b, blockBytes) :: bs, ∀ i < c.2,
      x.σ0.own (c.1 + BitVec.ofNat 64 i) ∨ Unm x.m0 (c.1 + BitVec.ofNat 64 i))
    (hhole : ∀ q, InHole q → Unm x.m0 q → (st1.data.dmem.get? q).isNone)
    (hrdi : reg st1.data .rdi = b) (hb0 : b ≠ 0)
    (hpost : FreePost x.rt x.S' σ blockBytes st1.data st2.data) {t : Nat} (ht : t ≤ x.nBlocks)
    (hcol : ColDone x x.start t st1.data.dmem) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) x.Out x.m0 B g' p []
      (fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨ InRange b blockBytes a ∨
        (st1.data.dmem.get? a).isNone) st1.data st2.data (rtRel x.σ0.own) ∧
      RtNow x bs st2.data.dmem ∧ ColDone x x.start t st2.data.dmem := by
  have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  obtain ⟨σ', hrp, hrt2⟩ := RtNow.free hx.tls htls hlive hown hthr hborn' hk1 hhole (hx.cellOff hr) hrdi hb0
    hpost
  have hG : ∀ a, InRange b blockBytes a → x.σ0.own a ∨ Unm x.m0 a := fun a h ↦ by
    obtain ⟨e, hj⟩ := eq_add_of_inRange h
    rw [e]; exact hborn' _ List.mem_cons_self _ hj
  have hframe := hrp.2.2.2.1
  refine ⟨hx.callEff hA hrs hl hborn hB hm hr hframe hrp.1
    (fun a h ↦ h.elim (fun h ↦ ⟨.inl h, hown a h⟩) fun h ↦ ⟨.inr (.inr (.inl h)), hG a h⟩)
    fun a h ↦ rtFoot hown hG h, hrt2,
    hcol.rtCall hx ht hr hk1 hown (fun a h hin ↦ ?_) hframe⟩
  have hbB := hx.blockByte (bs := (b, blockBytes) :: bs) ⟨σ, hrtσ, htls, hlive, hown, hborn', hhole, hthr⟩
    List.mem_cons_self h
  exact hbB.2.2 hin


/-- **The first free**: `free` of `u`. -/
theorem c26_step (hp : Placed code k) (hx : Ok x) (hfs : FreeSpec x.rt x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c26 (P26 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (Hh x) c32 (P32 x) g' st' (rtRel x.σ0.own) ∧ g' 25 = g 25) st := by
  obtain ⟨⟨hB, ht, hbg, hcol, hdf, h32, h38⟩, hrt⟩ := hA.p
  have hB' := hB
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w26 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c26.envAt k g st.data
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) chk_26.1
  have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hrt1 := rtNow_leaf hx rfl hA f20 hm hW hrt
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call rfl hm chk_26.2.1).trans f20
  have tle : (g 25).toNat + 1 ≤ x.nBlocks := by have := ht.2.1; have := hx.stopLe; omega
  have hcol1 := hcol.frame hx tle hW fun a h hin ↦ (hx.colOff a hin).1 (hx.limFrame rfl f20 h)
  obtain ⟨σ, hrtσ, htls, hlive, hown, hborn, hhole, hthr⟩ := hrt1
  have hrdi : reg st1.data .rdi = g 38 := hm.regs .rdi (.var 38) chk_26.2.2.1
  have hmem : (g 38, blockBytes) ∈ σ.live := by rw [hlive]; simp
  obtain ⟨hM, hNW, -⟩ := hrtσ.2.1.2.2 _ hmem
  refine (At2.call hA hm hpc (B := c32) (hfs σ blockBytes)
    ⟨⟨hx.rtPre hr hk1 hrtσ hown, .inr ⟨by rw [hrdi]; exact hmem, by rw [hrdi]; exact hM,
      by rw [hrdi]; exact hNW, by
        rw [hrdi]
        intro i hi hs
        have h := hx.stackOff (hx.calleeRet hr hs)
        exact (hborn (g 38, blockBytes) (by simp) i hi).elim h.1 h.2.1⟩⟩, hm.df.trans hdf⟩
    rfl (σ := []) (res := []) (resM := []) (p := 9) (lim := [(4, 0, 1320)]) (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨ InRange (g 38) blockBytes a ∨
      (st1.data.dmem.get? a).isNone) chk_26.2.2.2 fun st2 ⟨hpost, hdf2⟩ ↦ ?_).mono
    fun st2 h ↦ ⟨_, h, rfl⟩
  obtain ⟨heff, hrt2, hcol2⟩ := free_eff hx hA rfl rfl rfl hB' hm hr hrtσ htls hlive hown hthr hborn hhole
    hrdi (by assumption) hpost tle hcol1
  exact ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (by decide),
    baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21]), frameAlign_ok hx rfl rfl f20,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) (by decide +kernel)
      (H' := Hh x (gC [] [] [] env st2.data)) (fun a h ↦ h) a h).elim .inl
        fun h ↦ .inr (.inl h), ⟨⟨hB', ht, hbg, hcol2, hdf2, h32, h38⟩, hrt2⟩⟩

/-- **The second free**: `free` of the state. -/
theorem c32_step (hp : Placed code k) (hx : Ok x) (hfs : FreeSpec x.rt x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hh x) c32 (P32 x) g st (rtRel x.σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k x.m0 48 x.Out (H34 x) c34 (P34 x) g' st' (rtRel x.σ0.own) ∧ g' 25 = g 25) st := by
  obtain ⟨⟨hB, ht, hbg, hcol, hdf, h32, h38⟩, hrt⟩ := hA.p
  have hB' := hB
  obtain ⟨⟨f20, f21⟩, f26, f22, f23, f24, f28⟩ := hB
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w32 ⟨rfl, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c32.envAt k g st.data
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 1320)]) chk_32.1
  have hk1 : KeptOff x.σ0.own x.m0.dmem st1.data.dmem := (hA.kept.trans (hm.kept_ro hA.wf)).off
  have hrt1 := rtNow_leaf hx rfl hA f20 hm hW hrt
  have hr : rspOf st1.data = x.fr - 8#64 := (rsp_call rfl hm chk_32.2.1).trans f20
  have tle : (g 25).toNat + 1 ≤ x.nBlocks := by have := ht.2.1; have := hx.stopLe; omega
  have hcol1 := hcol.frame hx tle hW fun a h hin ↦ (hx.colOff a hin).1 (hx.limFrame rfl f20 h)
  obtain ⟨σ, hrtσ, htls, hlive, hown, hborn, hhole, hthr⟩ := hrt1
  have hrdi : reg st1.data .rdi = g 32 := hm.regs .rdi (.var 32) chk_32.2.2.1
  have hmem : (g 32, blockBytes) ∈ σ.live := by rw [hlive]; simp
  obtain ⟨hM, hNW, -⟩ := hrtσ.2.1.2.2 _ hmem
  refine (At2.call hA hm hpc (B := c34) (hfs σ blockBytes)
    ⟨⟨hx.rtPre hr hk1 hrtσ hown, .inr ⟨by rw [hrdi]; exact hmem, by rw [hrdi]; exact hM,
      by rw [hrdi]; exact hNW, by
        rw [hrdi]
        intro i hi hs
        have h := hx.stackOff (hx.calleeRet hr hs)
        exact (hborn (g 32, blockBytes) (by simp) i hi).elim h.1 h.2.1⟩⟩, hm.df.trans hdf⟩
    rfl (σ := []) (res := []) (resM := []) (p := 9) (lim := [(4, 0, 1320)]) (clim := []) (cp := [])
    (Rc := fun a ↦ σ.own a ∨ scratch st1.data x.S' a ∨ InRange (g 32) blockBytes a ∨
      (st1.data.dmem.get? a).isNone) chk_32.2.2.2 fun st2 ⟨hpost, hdf2⟩ ↦ ?_).mono
    fun st2 h ↦ ⟨_, h, rfl⟩
  obtain ⟨heff, hrt2, hcol2⟩ := free_eff hx hA rfl rfl rfl hB' hm hr hrtσ htls hlive hown hthr hborn hhole
    hrdi (by assumption) hpost tle hcol1
  exact ⟨heff, (fun c hc ↦ by cases hc), fresh2_none (by decide),
    baseAliases_ok rfl rfl (by show g 26 = g 21; rw [f26, f21]), frameAlign_ok hx rfl rfl f20,
    fun a h ↦ (covered_cov (gC_gok [] [] [] env st2.data) (by decide +kernel)
      (H' := H34 x (gC [] [] [] env st2.data)) (fun a h ↦ by obtain ⟨t, a1, a2, a3⟩ := h; exact ⟨t, a1, show t < (g 25).toNat + 1 by omega, a3⟩) a h).elim .inl
        fun h ↦ .inr (.inl h), ⟨hB', ht, hrt2, hcol2, hdf2⟩⟩

end

end

end ProverAsm.Witness.X64.Tramp.Run
