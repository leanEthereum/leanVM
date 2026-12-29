module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafUp
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the root's split, up to its new root's header

The climb reached the root (`rp0`, `PR`): the old root `l` and the right half `r` around the key going
up. The code loads the old root (175, `rp0_step`), takes the new root (`malloc(640)`, `rp1_step`), stops
at `handle_alloc_error` on null (`rp2_step`), and writes the new root's first edge, its length `0` and its
parent `0`, the height plus one (178) not zero (`rp3_step`). Throughout, `Up` holds with the new root one
of the blocks handed out (`PRt`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq load_usize usize_wrote)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- **The root's split from `rp1` on**: `PR`'s, the old root (175), the blocks handed out `ws`. -/
def PRt (ws : List (BitVec 64 × Nat)) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ l kup r, Up rt S σ0 m0 f g tf tg (g' 170).toNat [] l kup r ws g' d ∧ RootK kup r g' ∧ g' 175 = l.addr

/-- The new root (176) handed out, the height (177) as before. -/
def PRn (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  g' 176 ≠ 0 ∧ g' 177 = g' 170 ∧ PRt rt S σ0 m0 f g tf tg [(g' 176, 640)] g' d

/-- `rp2`: after `malloc(640)` (176): null, or the new root. -/
def PRp2 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  g' 176 = 0 ∨ PRn rt S σ0 m0 f g tf tg g' d

/-- `rp4`: the new root's parent `0` and first edge, the old root; the height plus one (178) not zero. -/
def PRp4 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  PRn rt S σ0 m0 f g tf tg g' d ∧ g' 178 = g' 177 + 1 ∧ g' 178 ≠ 0 ∧ UsizeAt d.dmem (g' 176) 0 ∧
    UsizeAt d.dmem (off (g' 176) 544) (g' 175).toNat

end

sym_walk wRp0 := run code jt cuts rp0.i rp0.S
sym_walk wRp1 := run code jt cuts rp1.i rp1.S
sym_walk wRp2 := run code jt cuts rp2.i rp2.S
sym_walk wRp3 := run code jt cuts rp3.i rp3.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **A leaf whose writes are on the frame** changes memory only on the scratch stack. -/
theorem frame_same (hS : 368 ≤ S) (hC : Ctx rt 368 S (xs0 m0 tf) σ0 m0) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {st' : MachineState}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true) :
    SameOutside st.data.dmem st'.data.dmem (scratchRet m0 S) := fun a ha =>
  hm.sameOutside_within hA.wf hw a fun hR => ha (by
    have hf := frame_of_lim hA (rs0_of_std hc) hS hC hl hR
    exact frame_stack hC hf.1 hf.2)

/-- `Up`'s `d.df`. -/
theorem up_df {hl : Nat} {ctx : Path} {l r : Node} {kup : KV} {ws : List (BitVec 64 × Nat)} {d : MachineData}
    (hU : Up rt S σ0 m0 f g tf tg hl ctx l kup r ws g' d) : d.df = false := by
  obtain ⟨σ, bl, hW, -⟩ := up_worldM hU
  exact hW.2.1

/-- **The old root loaded** (`rp0`): a null root stops at `unwrap_failed`; else `rp1`. -/
theorem rp0_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) rp0 (PR rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) rp1 (PRt rt S σ0 m0 f g tf tg []) g'' st'
          (rtRel σ0.own) ∧
        μ (.rp 1) g'' < μ (.rp 0) g') st := by
  have hC := ctx hpre hS
  have hc : Std0 rp0 = true := by decide +kernel
  obtain ⟨l, kup, r, hU, hK⟩ := hA.p
  have hroot := (up_self hpre hS hU).2 rfl
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wRp0 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
    fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set env := rp0.envAt k g' st.data with henv
  have hs := frame_same hS hC hA hc hm (lim := [(0, 40, 48), (0, 48, 56), (0, 88, 96), (0, 176, 184)])
    (by decide +kernel) (by decide +kernel)
  set g'' := gOf [(175, .load 5 0 8)] env with hg''
  have hg : ∀ j, j ≠ 175 → g'' j = g' j := fun j hj => by
    rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have g175 : g'' 175 = l.addr := by
    show (Sym.load 5 0 8).eval env = _
    rw [show (Sym.load 5 0 8).eval env = env.load 5 0 8 from rfl,
      load_usize (by
        rw [Env.base_eq (self_region hA hc), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hroot),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hU' := up_ws hpre hS hU (hm.kept_ro hA.wf) (df_leaf hm) hs (fun _ h => .inr h) (g'' := g'')
    fun j hj => hg j (by unfold UpG at hj; omega)
  refine .done _ (.inr ⟨g'', next_as hA hm hpc (B := rp1) (σ := [(175, .load 5 0 8)]) (p := 6)
    (lim := [(0, 40, 48), (0, 48, 56), (0, 88, 96), (0, 176, 184)]) (by decide +kernel) (by decide +kernel)
    (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    ⟨l, kup, r, by rw [← hg'', hg 170 (by decide)]; exact hU', ?_, g175⟩, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)
  rw [← hg'']
  obtain ⟨k1, k2, k3, k4, k5⟩ := hK
  exact ⟨(hg 174 (by decide)).trans k1, (hg 171 (by decide)).trans k2, (hg 172 (by decide)).trans k3,
    (hg 173 (by decide)).trans k4, by rw [hg 107 (by decide), hg 108 (by decide), hg 109 (by decide)]; exact k5⟩

/-- **`malloc(640)` for the new root** (`rp1`), on to `rp2`; the height (177) read before. -/
theorem rp1_step (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) rp1 (PRt rt S σ0 m0 f g tf tg []) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) rp2 (PRp2 rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ (.rp 2) g'' < μ (.rp 1) g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 rp1 = true := by decide +kernel
  obtain ⟨l, kup, r, hU, hK, h175⟩ := hA.p
  have hh := (up_self hpre hS hU).1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wRp1 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hs1 := frame_same hS hC hA hc hm (lim := [(0, 0, 8)]) (by decide +kernel) (by decide +kernel)
  have hU1 := up_ws hpre hS hU hk1 (df_leaf hm) hs1 (fun _ h => .inr h) (g'' := g') fun _ _ => rfl
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  have hrdi : reg st1.data .rdi = BitVec.ofNat 64 640 := hm.regs .rdi (.lit 640) (by decide +kernel)
  obtain ⟨σ, bl, hWM1, -, -, hmalU⟩ := up_malloc hpre hSr hU1 hrsp
  have hrt := hWM1.1
  have hPc := callee_rtPre_rt hC hSr hrsp hk01 hrt
  refine Eventually.mono (At2.call hA hm hpc (hmal σ) ⟨hPc, by rw [hrdi]; decide, up_df hU1⟩ rfl (B := rp2)
    (σ := [(177, .load 5 8 8)]) (res := [(.rax, 176)]) (resM := []) (p := 6) (lim := [(0, 0, 8)]) (clim := [])
    (cp := []) (H' := Hp σ0 m0) (P' := PRp2 rt S σ0 m0 f g tf tg)
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩
  intro st2 ⟨⟨σ', hal⟩, hdf2⟩
  have hpost := hal.1
  set env := rp1.envAt k g' st.data
  set g'' := gC [(177, .load 5 8 8)] [(.rax, 176)] [] env st2.data with hg''
  have g176 : g'' 176 = reg st2.data .rax := rfl
  have hg : ∀ j, j ≠ 176 → j ≠ 177 → g'' j = g' j := fun j h1 h2 => by
    rw [show g'' j = _ from gC_gok [(177, .load 5 8 8)] [(.rax, 176)] [] env st2.data j
      (by simp [exOf]; omega), sv_of_not_mem _ (by simp; omega)]
    rfl
  have g177 : g'' 177 = g' 170 := by
    rw [show g'' 177 = _ from gC_gok [(177, .load 5 8 8)] [(.rax, 176)] [] env st2.data 177
      (by simp [exOf])]
    show env.load 5 8 8 = _
    rw [load_usize (by rw [Env.base_eq (self_region hA hc)]; exact hh), List.length_nil, Nat.add_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨CallEff.of_rt hpost hk01 hrt.2 (fun _ h => .inl (.inl h))
      (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => h.elim)
      (fun r b sz hr j hj => hk1 _ (hA.wf.mapped r b sz hr j hj))
      (call_apart0 hpre hS hA hc hSr hrt hrsp (G := fun _ => False) (fun a h => h.elim) fun r h6 b sz hr => by
        have := regions_lt (B := rp1.toCut) (g' := g') hr
        have : rp1.rs.length = 6 := rfl
        omega),
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 176)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
  rw [hrdi, show (BitVec.ofNat 64 640).toNat = 640 from rfl] at hal
  rcases hmalU hal hdf2 (g'' := g'') (fun j hj => hg j (by unfold UpG at hj; omega)
    (by unfold UpG at hj; omega)) with h0 | ⟨hp0, -, hU2⟩
  · exact .inl (by rw [g176]; exact h0)
  refine .inr ⟨by rw [g176]; exact hp0, g177.trans (hg 170 (by decide) (by decide)).symm, l, kup, r,
    by rw [hg 170 (by decide) (by decide), g176]; exact hU2, ?_, (hg 175 (by decide) (by decide)).trans h175⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := hK
  exact ⟨(hg 174 (by decide) (by decide)).trans k1, (hg 171 (by decide) (by decide)).trans k2,
    (hg 172 (by decide) (by decide)).trans k3, (hg 173 (by decide) (by decide)).trans k4,
    by rw [hg 107 (by decide) (by decide), hg 108 (by decide) (by decide), hg 109 (by decide) (by decide)]; exact k5⟩

/-- **After `malloc(640)`** (`rp2`): null stops at `handle_alloc_error`; else `rp3`, the new root a
region. -/
theorem rp2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) rp2 (PRp2 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) rp3 (PRn rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.rp 3) g'' < μ (.rp 2) g') st := by
  have hc : Std0 rp2 = true := by decide +kernel
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wRp2 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  have h176 : g' 176 ≠ 0 := fun h0 => by have := (zero_test (.var 176) hcd.1).mpr h0; cases this
  obtain ⟨-, h177, l, kup, r, hU, hK, h175⟩ := hA.p.resolve_left h176
  have hmem := mem_same hm hA.wf (by decide +kernel)
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st.data.dmem := hA.kept
  obtain ⟨σ, bl, hWM, -, hbl, -⟩ := up_worldM hU
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have hg : gOf [] (rp2.envAt k g' st.data) = g' := funext fun _ => rfl
  have e6 : (rp3.regions g')[6]? = some (g' 176, 640) := rfl
  refine .done _ (.inr ⟨_, next_as hA hm hpc (B := rp3) (σ := []) (p := 6) (lim := []) (by decide +kernel)
    (by decide +kernel) ?_ (fun q hq => by cases hq) (fun q hq => by cases hq) ?_, mu_rank rfl (by simp [Pos.Ok])
        (by decide)⟩)
  · rw [hg]
    refine fresh2_kept (fresh_worldM_rw hpre hS hk0 hWM (by decide +kernel) h17 h5 ⟨h18, h19, h20, h21⟩
      (fun r hr b sz hb => ?_) (fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_)) (hm.kept_ro hA.wf)
    · have : r < 7 := by have := regions_lt (B := rp3.toCut) hb; have : rp3.rs.length = 7 := rfl; omega
      obtain rfl : r = 6 := by omega
      rw [e6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by decide, by decide, _, hbl (g' 176, 640) (by simp), 0, by simp, by simp⟩
    · have : r < 7 := by have := regions_lt (B := rp3.toCut) hb; have : rp3.rs.length = 7 := rfl; omega
      have : r2 < 7 := by have := regions_lt (B := rp3.toCut) hb2; have : rp3.rs.length = 7 := rfl; omega
      omega
  · rw [hg]
    exact ⟨h176, h177, l, kup, r, up_ws hpre hS hU (fun a h => by rw [hmem]; exact h) (df_leaf hm)
      (R := fun _ => False) (fun p _ => by rw [hmem]; rfl) (fun _ h => h.elim) fun _ _ => rfl, hK, h175⟩

/-- **The new root's header** (`rp3`): its first edge the old root, its length `0`, its parent `0`; the
height plus one (178) zero stops at `unwrap_failed`; else `rp4`, the halves regions. -/
theorem rp3_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) rp3 (PRn rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) rp4 (PRp4 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.rp 4) g'' < μ (.rp 3) g') st := by
  have hC := ctx hpre hS
  have hc : Std0 rp3 = true := by decide +kernel
  obtain ⟨h176, h177, l, kup, r, hU, hK, h175⟩ := hA.p
  obtain ⟨σ, bl, hWM, hk0, hbl, hpw, -⟩ := up_worldM hU
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have hnr : (g' 176, 640) ∈ bl := hbl (g' 176, 640) (by simp)
  have hnwn : NoWrap (g' 176) 640 := worldM_nowrap hpre hWM hnr
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wRp3 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  set env := rp3.envAt k g' st.data with henv
  have e6 : env.regions[6]? = some (g' 176, 640) := rfl
  have h178 : (Sym.bin .add .W64 (.var 177) (.lit 1)).eval env ≠ 0 := fun h0 => by
    have := (eq_test (.bin .add .W64 (.var 177) (.lit 1)) 0 hcd.1).mpr h0; cases this
  have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := leaf_region hS hC hA hc hm (l1 := []) (l2 := [(6, 544, 552), (6, 538, 540), (6, 0, 8)])
    (by decide +kernel) (by decide) (r := 6) rfl hnwn (by decide +kernel)
  set g'' := gOf [(178, .bin .add .W64 (.var 177) (.lit 1))] env with hg''
  have hg : ∀ j, j ≠ 178 → g'' j = g' j := fun j hj => by
    rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have hU' := up_ws hpre hS hU hk1 (df_leaf hm) hs (fun p h => h.elim .inr fun h => .inl ⟨(g' 176, 640), by simp, h⟩)
    (g'' := g'') fun j hj => hg j (by unfold UpG at hj; omega)
  -- the halves' nodes: regions 7 and 8, apart from the new root and each other
  obtain ⟨la, lks, les⟩ := l
  obtain ⟨ra, rks, res⟩ := r
  have hla : (la, Node.size les) ∈ bl := hbl (la, Node.size les) (by simp [Clone.blocks_mk])
  have hra : (ra, Node.size res) ∈ bl := hbl (ra, Node.size res) (by simp [Clone.blocks_mk])
  have hsl := Clone.size_le les
  have hsr := Clone.size_le res
  have hp1 := List.pairwise_append.mp hpw
  have hp2 := List.pairwise_append.mp hp1.1
  have hap_ln : Apart la (Node.size les) (g' 176) 640 :=
    hp1.2.2 (la, Node.size les) (by simp [Clone.blocks_mk]) (g' 176, 640) (by simp)
  have hap_rn : Apart ra (Node.size res) (g' 176) 640 :=
    hp1.2.2 (ra, Node.size res) (by simp [Clone.blocks_mk]) (g' 176, 640) (by simp)
  have hap_lr : Apart la (Node.size les) ra (Node.size res) :=
    hp2.2.2 (la, Node.size les) (by simp [Clone.blocks_mk]) (ra, Node.size res) (by simp [Clone.blocks_mk])
  have e7 : (rp4.regions g'')[7]? = some (la, 544) := by
    show (some (g'' 175, 544) : Option (BitVec 64 × Nat)) = _; rw [hg 175 (by decide), h175]; rfl
  have e8 : (rp4.regions g'')[8]? = some (ra, 544) := by
    show (some (g'' 174, 544) : Option (BitVec 64 × Nat)) = _; rw [hg 174 (by decide), hK.1]; rfl
  have e6' : (rp4.regions g'')[6]? = some (g' 176, 640) := by
    show (some (g'' 176, 640) : Option (BitVec 64 × Nat)) = _; rw [hg 176 (by decide)]
  have key : ∀ r b sz, 6 ≤ r → (rp4.regions g'')[r]? = some (b, sz) →
      (r = 6 ∧ b = g' 176 ∧ sz = 640) ∨ (r = 7 ∧ b = la ∧ sz = 544) ∨ (r = 8 ∧ b = ra ∧ sz = 544) := by
    intro r b sz hr hb
    have : r < 9 := by have := regions_lt (B := rp4.toCut) hb; have : rp4.rs.length = 9 := rfl; omega
    obtain rfl | rfl | rfl : r = 6 ∨ r = 7 ∨ r = 8 := by omega
    · rw [e6', Option.some.injEq, Prod.mk.injEq] at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
    · rw [e7, Option.some.injEq, Prod.mk.injEq] at hb; exact .inr (.inl ⟨rfl, hb.1.symm, hb.2.symm⟩)
    · rw [e8, Option.some.injEq, Prod.mk.injEq] at hb; exact .inr (.inr ⟨rfl, hb.1.symm, hb.2.symm⟩)
  have hsub : ∀ {a n b m : Nat} {x y : BitVec 64}, Apart x a y b → n ≤ a → m ≤ b → Apart x n y m :=
    fun h h1 h2 => by unfold Apart at h ⊢; omega
  have hfr : Fresh2 m0 st'.data (Out 368 (xs0 m0 tf) σ0 S m0) rp4 g'' 7 := fun r hr =>
    fresh2_kept (fresh_worldM_rw hpre hS hk0 hWM (B := rp4) (by decide +kernel)
      ((hg 17 (by decide)).trans h17) ((hg 5 (by decide)).trans h5)
      ⟨(hg 18 (by decide)).trans h18, (hg 19 (by decide)).trans h19, (hg 20 (by decide)).trans h20,
        (hg 21 (by decide)).trans h21⟩
      (fun r hr b sz hb => by
        rcases key r b sz hr hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨by decide, by decide, _, hnr, 0, by simp, by simp⟩
        · exact ⟨by decide, by decide, _, hla, 0, by simpa using hsl.1, by simp⟩
        · exact ⟨by decide, by decide, _, hra, 0, by simpa using hsr.1, by simp⟩)
      (fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => by
        rcases key r b sz hr hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases key r2 b2 sz2 hr2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        all_goals first
          | exact absurd rfl hne
          | exact hsub hap_ln hsl.1 le_rfl
          | exact hsub (apart_symm hap_ln) le_rfl hsl.1
          | exact hsub hap_rn hsr.1 le_rfl
          | exact hsub (apart_symm hap_rn) le_rfl hsr.1
          | exact hsub hap_lr hsl.1 hsr.1
          | exact hsub (apart_symm hap_lr) hsr.1 hsl.1))
      hk1 r (by omega)
  have hw0 := usize_wrote hm e6 (o := 0) (by omega) (v := .lit 0) (by decide +kernel)
  rw [show ((Sym.lit 0).eval env).toNat = 0 from rfl] at hw0
  have hw544 := usize_wrote hm e6 (o := 544) (by omega) (v := .var 175) (by decide +kernel)
  have hK' : RootK kup (.mk ra rks res) g'' := by
    obtain ⟨k1, k2, k3, k4, k5⟩ := hK
    exact ⟨(hg 174 (by decide)).trans k1, (hg 171 (by decide)).trans k2, (hg 172 (by decide)).trans k3,
      (hg 173 (by decide)).trans k4, by rw [hg 107 (by decide), hg 108 (by decide), hg 109 (by decide)]; exact k5⟩
  have hP : PRp4 rt S σ0 m0 f g tf tg g'' st'.data :=
    ⟨⟨by rw [hg 176 (by decide)]; exact h176, by rw [hg 177 (by decide), hg 170 (by decide)]; exact h177,
      .mk la lks les, kup, .mk ra rks res, by rw [hg 170 (by decide), hg 176 (by decide)]; exact hU', hK',
      (hg 175 (by decide)).trans h175⟩,
      by rw [hg 177 (by decide)]; show BinOp.apply .add .W64 (g' 177) (BitVec.ofNat 64 1) = _; rw [add_eq]; rfl,
      h178, by rw [hg 176 (by decide)]; simpa [off] using hw0,
      by rw [hg 176 (by decide), hg 175 (by decide)]; exact hw544⟩
  exact .done _ (.inr ⟨g'', next_as hA hm hpc (B := rp4) (σ := [(178, .bin .add .W64 (.var 177) (.lit 1))])
    (p := 7) (lim := [(6, 544, 552), (6, 538, 540), (6, 0, 8)]) (by decide +kernel) (by decide +kernel) hfr
    (fun q hq => by cases hq)
    (fun q hq => alignB_bd (g' := g'') hpre hS (c := rp4) (by decide +kernel) ((hg 17 (by decide)).trans h17) q
      (by rwa [show rp4.bounds = alignB from rfl] at hq)) hP, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
