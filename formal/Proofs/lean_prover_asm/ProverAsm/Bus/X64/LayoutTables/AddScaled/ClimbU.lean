module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.RootSplit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the climb at a parent

The climb below a parent `p` (`u`, `PU`): the code reads the split child's index `i` in `p` (its word at
536) and `p`'s length. With room (`p` below eleven keys) it goes on to the insertion into `p` (`uf0`,
`PUf0`); a full `p` splits: `malloc(640)` for its right half (`us1`, `PUs1`), the middle (133), the side of
the key going up (131) and its index in that half (132) as the leaf's split has them (`SplitI`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- The full parent's split at the child's edge `i`: the middle (133), the side of the key going up (131, its
low byte `1` for the right half), its index in that half (132). -/
def SplitI (i : Nat) (g' : Nat → BitVec 64) : Prop :=
  (g' 133).toNat = midOld i ∧ low .W8 (g' 131) = low .W8 (BitVec.ofNat 64 (if i ≤ 5 then 0 else 1)) ∧
    (g' 132).toNat = (if i ≤ 5 then i else i - (midOld i + 1))

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- `uf0`: the parent `p` (100) with room, the child's index `i` (110), `p`'s length (111). -/
def PUf0 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ p i ctx l kup r, Up rt S σ0 m0 f g tf tg (g' 103).toNat ((p, i) :: ctx) l kup r [] g' d ∧ g' 100 = p.addr ∧
    g' 101 = l.addr ∧ g' 102 = r.addr ∧ UpKey kup g' ∧ (g' 110).toNat = i ∧ (g' 111).toNat = p.keys.length ∧
    p.keys.length < 11

/-- The full parent `p` (100), its right half's block (130) handed out. -/
def PUn (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  g' 130 ≠ 0 ∧ ∃ p i ctx l kup r,
    Up rt S σ0 m0 f g tf tg (g' 103).toNat ((p, i) :: ctx) l kup r [(g' 130, 640)] g' d ∧ g' 100 = p.addr ∧
    g' 101 = l.addr ∧ g' 102 = r.addr ∧ UpKey kup g' ∧ p.keys.length = 11 ∧ (g' 111).toNat = 11 ∧ SplitI i g'

/-- `us1`: after `malloc(640)` (130) for the full parent's right half: null, or the new block. -/
def PUs1 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  g' 130 = 0 ∨ PUn rt S σ0 m0 f g tf tg g' d

end

/-- The middle key's index in the full node: `4` left of edge `5`, `5` at edges `5` and `6`, `6` above. -/
theorem midOld_eq (i : Nat) : midOld i = if i < 5 then 4 else if i < 7 then 5 else 6 := by
  unfold midOld splitIdx
  by_cases h1 : i ≤ 5 <;> by_cases h2 : i < 5 <;> by_cases h3 : i < 7 <;> by_cases h4 : i = 6 <;>
    simp [h1, h2, h3, h4] <;> omega

/-- The tests on the child's index `i` (and the parent's length) as the code computes them. -/
theorem u_cmp : ∀ i < 12,
    CmpOp.apply .ult .W64 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 i)) (BitVec.ofNat 64 11) = decide (i < 11) ∧
    CmpOp.apply .eq .W64 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 i)) (BitVec.ofNat 64 5) = decide (i = 5) ∧
    CmpOp.apply .eq .W32 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 i)) (BitVec.ofNat 64 6) = decide (i = 6) ∧
    CmpOp.apply .ult .W16 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 i)) (BitVec.ofNat 64 5) = decide (i < 5) ∧
    (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 i)).toNat = i ∧
    (7 ≤ i → (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551609)
      (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 i))).toNat = i - 7) := by
  decide +kernel

/-- A child's index in its parent, its word at 536. -/
theorem nodeAt_idx {d : DataMem} {h : Nat} {p : BitVec 64} {j : Nat} {n : Node}
    (hn : NodeAt d h (some (p, j)) n) : WordAt d (off n.addr 536) 2 j := by
  obtain ⟨a, ks, es⟩ := n
  rw [NodeAt.eq_def] at hn
  exact hn.2.2.1.2

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {hl : Nat} {p : Node} {i : Nat} {ctx : Path} {l r : Node} {kup : KV}
  {ws : List (BitVec 64 × Nat)} {g' : Nat → BitVec 64} {d : MachineData}

/-- **The climb's head**: the child's edge in its parent, the parent one more child than keys, the left half
below it. -/
theorem up_head (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: ctx) l kup r ws g' d) :
    i < p.edges.length ∧ p.edges.length = p.keys.length + 1 ∧ NodeAt d.dmem hl (some (p.addr, i)) l := by
  obtain ⟨t, h, k, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd, -, -, -, -, hPS, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hnl, -⟩ := hU
  exact ⟨(hPS.ok _ List.mem_cons_self).2, (hPS.ok _ List.mem_cons_self).1, hnl⟩

end

sym_walk wU := run code jt cuts u.i u.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **`malloc(640)` for the full parent's right half**, from a leaf of `u`'s walk that set the split's ghosts
`σc` (111 and 131 to 133): on to `us1`. -/
theorem u_malloc {Sr : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) u (PU rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own))
    {p : Node} {i : Nat} {cx : Path} {l : Node} {kup : KV} {r : Node}
    (hU : Up rt S σ0 m0 f g tf tg (g' 103).toNat ((p, i) :: cx) l kup r [] g' st.data)
    (hP : g' 100 = p.addr ∧ g' 101 = l.addr ∧ g' 102 = r.addr ∧ g' 165 = off (g' 101) 536 ∧ UpKey kup g')
    (hlen : p.keys.length = 11) {Sy : SState} {st1 : MachineState}
    (hm : Match (u.envAt k g' st.data) Sy st1.data) (hpc : Stop.Ok (u.envAt k g' st.data) k st1 (.call "malloc" 513))
    (hs1 : SameOutside st.data.dmem st1.data.dmem (scratchRet m0 S))
    (hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 368) (hrdi : reg st1.data .rdi = BitVec.ofNat 64 640)
    {σc : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σc [(.rax, 130)] [] u us1 7 Sy lim [] [] = true)
    (hcov : (u.dirty ++ lim ++ []).all (covered σc (exOf [(.rax, 130)] []) u us1) = true)
    (hσ : ∀ j, j ∉ [111, 131, 132, 133] → sv σc j = .var j)
    (hSI : ∀ g'' : Nat → BitVec 64, (∀ j, j ≠ 130 → g'' j = (sv σc j).eval (u.envAt k g' st.data)) →
      (g'' 111).toNat = 11 ∧ SplitI i g'') :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us1 (PUs1 rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ (.us 1) g'' < μ .u g') st1 := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 u = true := by decide +kernel
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hU1 := up_ws hpre hS hU hk1 (df_leaf hm) hs1 (fun _ h => .inr h) (g'' := g') fun _ _ => rfl
  obtain ⟨σ, bl, hWM, hpar, hbl, hmalU⟩ := up_malloc hpre hSr hU1 hrsp
  have hrt := hWM.1
  obtain ⟨g100, g101, g102, g165, hK⟩ := hP
  -- the cut's regions from 6 on, the parent and the child's index word: bytes of the world's blocks
  have hreg : ∀ r, 6 ≤ r → ∀ b sz, (u.regions g')[r]? = some (b, sz) → ∀ j < sz,
      InRegions bl (b + BitVec.ofNat 64 j) := by
    intro r hr b sz hb j hj
    have : r < 8 := by have := regions_lt (B := u.toCut) hb; have : u.rs.length = 8 := rfl; omega
    obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
    · rw [show (u.regions g')[6]? = some (g' 100, 640) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨_, hpar _ List.mem_cons_self, by rw [g100]; exact Clone.inRange_add hj⟩
    · rw [show (u.regions g')[7]? = some (g' 165, 2) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨la, lks, les⟩ := l
      have := (Clone.size_le les).1
      refine ⟨(la, Node.size les), hbl _ (by simp [Clone.blocks_mk]), ?_⟩
      rw [g165, g101, show (Node.mk la lks les).addr = la from rfl, off, addr_add]
      exact Clone.inRange_add (by omega)
  have hPc := callee_rtPre_rt hC hSr hrsp hk01 hrt
  refine Eventually.mono (At2.call hA hm hpc (hmal σ) ⟨hPc, by rw [hrdi]; decide, up_df hU1⟩ rfl (B := us1)
    (σ := σc) (res := [(.rax, 130)]) (resM := []) (p := 7) (lim := lim) (clim := []) (cp := [])
    (H' := Hp σ0 m0) (P' := PUs1 rt S σ0 m0 f g tf tg)
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    hok ?_) fun st2 h => ⟨_, h, mu_cl (x := 0) (y := 0)
      (by rw [gC_gok σc [(.rax, 130)] [] _ st2.data 22 (by simp [exOf]), hσ 22 (by decide)]; rfl)
      (by rw [gC_gok σc [(.rax, 130)] [] _ st2.data 103 (by simp [exOf]), hσ 103 (by decide)]; rfl)
      rfl rfl rfl (by decide) (by simp only [QB]; omega)⟩
  intro st2 ⟨⟨σ', hal⟩, hdf2⟩
  have hpost := hal.1
  set env := u.envAt k g' st.data
  set g'' := gC σc [(.rax, 130)] [] env st2.data with hg''
  have g130 : g'' 130 = reg st2.data .rax := rfl
  have hgs : ∀ j, j ≠ 130 → g'' j = (sv σc j).eval env := fun j hj =>
    gC_gok σc [(.rax, 130)] [] env st2.data j (by simp [exOf]; omega)
  have hg : ∀ j, j ∉ [130, 111, 131, 132, 133] → g'' j = g' j := fun j hj => by
    rw [hgs j (by simp at hj; omega), hσ j (by simp at hj ⊢; omega)]; rfl
  refine ⟨CallEff.of_rt hpost hk01 hrt.2 (fun _ h => .inl (.inl h))
      (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => h.elim)
      (fun r b sz hr j hj => hk1 _ (hA.wf.mapped r b sz hr j hj))
      (call_apart0 hpre hS hA hc hSr hrt hrsp (G := fun _ => False) (fun a h => h.elim)
        fun r h6 b sz hr j hj => by
          have hw := worldM_byte hpre hS hk01 hWM (.inr (hreg r h6 b sz hr j hj))
          exact ⟨hw.2.1, hw.2.2, id⟩),
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 130)] []) (gC_gok _ _ _ _ _) hcov h))
      (fun h => .inr (.inl h)), ?_⟩
  rw [hrdi, show (BitVec.ofNat 64 640).toNat = 640 from rfl] at hal
  rcases hmalU hal hdf2 (g'' := g'') (fun j hj => hg j (by unfold UpG at hj; simp; omega)) with
    h0 | ⟨hp0, -, hU2⟩
  · exact .inl (by rw [g130]; exact h0)
  obtain ⟨h111, hSp⟩ := hSI g'' hgs
  obtain ⟨k1, k2, k3, k4⟩ := hK
  refine .inr ⟨by rw [g130]; exact hp0, p, i, cx, l, kup, r, by rw [hg 103 (by decide), g130]; exact hU2,
    (hg 100 (by decide)).trans g100, (hg 101 (by decide)).trans g101, (hg 102 (by decide)).trans g102,
    ⟨(hg 104 (by decide)).trans k1, (hg 105 (by decide)).trans k2, (hg 106 (by decide)).trans k3,
      by rw [hg 107 (by decide), hg 108 (by decide), hg 109 (by decide)]; exact k4⟩, hlen, h111, hSp⟩

/-- The ghosts `u → uf0` sets: the parent (100), the child's index (110), the parent's length (111). -/
abbrev σUf0 : List (Nat × Sym) :=
  [(100, .ptr 6 0), (110, .un (.zext .W16) .W32 (.load 7 0 2)), (111, .un (.zext .W16) .W32 (.load 6 538 2))]

/-- **The climb at a parent** (`u`): with room, on to the insertion into it (`uf0`); full, `malloc(640)` for
its right half, on to `us1`. -/
theorem u_step (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) u (PU rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf0 (PUf0 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.uf 0) g'' < μ .u g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us1 (PUs1 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.us 1) g'' < μ .u g'))
      st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 u = true := by decide +kernel
  obtain ⟨p, i, cx, l, kup, r, hU, hP⟩ := hA.p
  have hP' := hP
  obtain ⟨g100, g101, g102, g165, hK⟩ := hP'
  obtain ⟨hi, hel, hnl⟩ := up_head hU
  have hpar := up_parent hpre hS hU
  obtain ⟨σ, bl, hWM, hk0, hbl, -, hparb⟩ := up_worldM hU
  set env := u.envAt k g' st.data with henv
  -- the parent's length and the child's index
  obtain ⟨hks, hL⟩ : p.keys.length ≤ 11 ∧ env.load 6 538 2 = BitVec.ofNat 64 p.keys.length := by
    obtain ⟨a, ks, es⟩ := p
    have hn : NodeAt st.data.dmem ((g' 103).toNat + 1) (parOf cx) (.mk a ks (es.set i l)) := hpar
    refine ⟨by rw [NodeAt.eq_def] at hn; exact hn.1, node_len hn ?_ rfl⟩
    rw [Env.base_eq (show env.regions[6]? = some (g' 100, 640) from rfl), g100]; rfl
  have hi12 : i < 12 := by omega
  have hI : env.load 7 0 2 = BitVec.ofNat 64 i := by
    refine ProverAsm.Bus.X64.LayoutOf.DyingNext.load_word (by decide) ?_ (by omega)
    rw [Env.base_eq (show env.regions[7]? = some (g' 165, 2) from rfl), g165, g101,
      show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact nodeAt_idx hnl
  obtain ⟨c11, c5, c6, c4, ci, c7⟩ := u_cmp i hi12
  have cL := (u_cmp p.keys.length (by omega)).1
  have cLi := (u_cmp p.keys.length (by omega)).2.2.2.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wU ⟨trivial, rfl, rfl, rfl, rfl, trivial⟩ ?_
  -- a full parent: `malloc(640)` from the leaf's frame
  have hfull : ∀ (h : CmpOp.apply .ult .W64 (UnOp.apply (.zext .W16) .W32 (env.load 6 538 2))
      (BitVec.ofNat 64 11) = false), p.keys.length = 11 := fun h => by
    rw [hL, cL] at h; simp at h; omega
  have h111 : ((Sym.un (.zext .W16) .W32 (.load 6 538 2)).eval env).toNat = p.keys.length := by
    show (UnOp.apply (.zext .W16) .W32 (env.load 6 538 2)).toNat = _
    rw [hL, cLi]
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_,
    fun st1 ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- room: on to `uf0`
    have hroom : p.keys.length < 11 := by
      have h : CmpOp.apply .ult .W64 (UnOp.apply (.zext .W16) .W32 (env.load 6 538 2))
        (BitVec.ofNat 64 11) = true := hcd.1
      rw [hL, cL] at h; simpa using h
    have hs := frame_same hS hC hA hc hm (lim := [(0, 104, 112), (0, 168, 176), (0, 112, 120)])
      (by decide +kernel) (by decide +kernel)
    set g'' := gOf σUf0 env with hg''
    have hg : ∀ j, j ∉ [100, 110, 111] → g'' j = g' j := fun j hj => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp at hj ⊢; omega)]; rfl
    have hU' := up_ws hpre hS hU (hm.kept_ro hA.wf) (df_leaf hm) hs (fun _ h => .inr h) (g'' := g'')
      fun j hj => hg j (by unfold UpG at hj; simp; omega)
    have hnw : NoWrap p.addr 640 := worldM_nowrap hpre hWM (hparb _ List.mem_cons_self)
    have hsplit : ∀ q ∈ u.dirty ++ [(0, 104, 112), (0, 168, 176), (0, 112, 120)], (q.1 = 6 ∧ q.2.2 ≤ 640) ∨
        q ∈ ([(0, 0, 368), (5, 0, 24), (0, 104, 112), (0, 168, 176), (0, 112, 120)] : List (Nat × Nat × Nat)) := by
      decide +kernel
    refine .done _ (.inl ⟨g'', At2.nextOut hA hm hpc (B := uf0) (σ := σUf0) (p := 6)
      (lim := [(0, 104, 112), (0, 168, 176), (0, 112, 120)]) (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl))
      (fun q hq => by cases hq) (fun q hq => by cases hq) ?_
      ⟨p, i, cx, l, kup, r, by rw [← hg'', hg 103 (by decide)]; exact hU', ?_, (hg 101 (by decide)).trans g101,
        (hg 102 (by decide)).trans g102, ?_, ?_, ?_, hroom⟩,
      mu_cl (x := 0) (y := 0) (hg 22 (by decide)) (hg 103 (by decide)) rfl rfl rfl (by decide)
        (by simp only [QB]; omega)⟩)
    · rintro a (⟨q, hq, b', sz, hb', h1, h2⟩ | h')
      · rcases hsplit q hq with ⟨h6, hq2⟩ | hq'
        · rw [h6, show env.regions[6]? = some (g' 100, 640) from rfl, Option.some.injEq, Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          have hnw' := hnw
          unfold NoWrap at hnw'
          have hin : InRegions bl a := ⟨_, hparb _ List.mem_cons_self, (inRange_iff hnw).mpr (by rw [← g100]; omega)⟩
          exact (worldM_out hWM hin (g' := g'')).elim (fun h => .inr (.inr (.inl h))) fun h => .inr (.inl h)
        · exact .inl (covered_all (σ := σUf0) (ex := []) (fun _ _ => rfl) (by decide +kernel)
            ⟨q, hq', b', sz, hb', h1, h2⟩)
      · exact .inr (.inl h')
    · show (Sym.ptr 6 0).eval env = _
      rw [ptr_eval (show env.regions[6]? = some (g' 100, 640) from rfl), g100]
    · obtain ⟨k1, k2, k3, k4⟩ := hK
      exact ⟨(hg 104 (by decide)).trans k1, (hg 105 (by decide)).trans k2, (hg 106 (by decide)).trans k3,
        by rw [← hg'', hg 107 (by decide), hg 108 (by decide), hg 109 (by decide)]; exact k4⟩
    · show (UnOp.apply (.zext .W16) .W32 (env.load 7 0 2)).toNat = i
      rw [hI, ci]
    · exact h111
  · -- `i = 5`: the middle `5`, the key going up in the left half at `5`
    have e5 : CmpOp.apply .eq .W64 (UnOp.apply (.zext .W16) .W32 (env.load 7 0 2)) (BitVec.ofNat 64 5) = true :=
      hcd.1
    rw [hI, c5] at e5
    have hi5 : i = 5 := by simpa using e5
    have hlen := hfull hcd.2.2.1
    refine Eventually.mono (u_malloc hmal hSr hpre hA hU hP hlen hm hpc
      (frame_same hS hC hA hc hm (lim := [(0, 0, 8), (0, 24, 32), (0, 32, 40), (0, 104, 112), (0, 168, 176),
        (0, 112, 120)]) (by decide +kernel) (by decide +kernel))
      (rsp_leaf hA hc hm (by decide +kernel)) (hm.regs .rdi (.lit 640) (by decide +kernel))
      (lim := [(0, 0, 8), (0, 24, 32), (0, 32, 40), (0, 104, 112), (0, 168, 176), (0, 112, 120)])
      (σc := [(131, .lit 0), (111, .un (.zext .W16) .W32 (.load 6 538 2)), (132, .un (.zext .W16) .W32 (.load 7 0 2)),
        (133, .un (.zext .W16) .W32 (.load 7 0 2))])
      (by decide +kernel) (by decide +kernel) (fun j hj => sv_of_not_mem _ (by simp at hj ⊢; omega)) ?_)
      fun _ h => .inr h
    intro g'' hgs
    refine ⟨by rw [hgs 111 (by decide), ← hlen]; exact h111, ?_, ?_, ?_⟩
    · rw [hgs 133 (by decide), midOld_eq]
      show (UnOp.apply (.zext .W16) .W32 (env.load 7 0 2)).toNat = _
      rw [hI, ci, hi5]; rfl
    · rw [hgs 131 (by decide), ite_eq_left (by omega)]; rfl
    · rw [hgs 132 (by decide), ite_eq_left (by omega)]
      show (UnOp.apply (.zext .W16) .W32 (env.load 7 0 2)).toNat = _
      rw [hI, ci]
  · -- `i ≥ 7`: the middle `6`, the key going up in the right half at `i - 7`
    have e6 : (!CmpOp.apply .eq .W32 (UnOp.apply (.zext .W16) .W32 (env.load 7 0 2)) (BitVec.ofNat 64 6)) = true :=
      hcd.1
    have e5 : CmpOp.apply .eq .W64 (UnOp.apply (.zext .W16) .W32 (env.load 7 0 2)) (BitVec.ofNat 64 5) = false :=
      hcd.2.1
    have e4 : (!CmpOp.apply .ult .W16 (UnOp.apply (.zext .W16) .W32 (env.load 7 0 2)) (BitVec.ofNat 64 5)) = true :=
      hcd.2.2.1
    rw [hI, c6] at e6
    rw [hI, c5] at e5
    rw [hI, c4] at e4
    have hi7 : 7 ≤ i := by simp at e6 e5 e4; omega
    have hlen := hfull hcd.2.2.2.1
    refine Eventually.mono (u_malloc hmal hSr hpre hA hU hP hlen hm hpc
      (frame_same hS hC hA hc hm (lim := [(0, 0, 8), (0, 24, 32), (0, 32, 40), (0, 104, 112), (0, 168, 176),
        (0, 112, 120)]) (by decide +kernel) (by decide +kernel))
      (rsp_leaf hA hc hm (by decide +kernel)) (hm.regs .rdi (.lit 640) (by decide +kernel))
      (lim := [(0, 0, 8), (0, 24, 32), (0, 32, 40), (0, 104, 112), (0, 168, 176), (0, 112, 120)])
      (σc := [(131, .bin .merge .W8 (.reg .r14) (.lit 1)), (111, .un (.zext .W16) .W32 (.load 6 538 2)),
        (132, .bin .add .W64 (.lit 18446744073709551609) (.un (.zext .W16) .W32 (.load 7 0 2))), (133, .lit 6)])
      (by decide +kernel) (by decide +kernel) (fun j hj => sv_of_not_mem _ (by simp at hj ⊢; omega)) ?_)
      fun _ h => .inr h
    intro g'' hgs
    refine ⟨by rw [hgs 111 (by decide), ← hlen]; exact h111, ?_, ?_, ?_⟩
    · rw [hgs 133 (by decide), midOld_eq, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl
    · rw [hgs 131 (by decide), ite_eq_right (by omega)]
      exact low_replaceLow .W8 _ _
    · rw [hgs 132 (by decide), ite_eq_right (by omega), midOld_eq, ite_eq_right (by omega), ite_eq_right (by omega)]
      show (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551609)
        (UnOp.apply (.zext .W16) .W32 (env.load 7 0 2))).toNat = _
      rw [hI, c7 hi7]
  · -- `i = 6`: the middle `5`, the key going up in the right half at `0`
    have e6 : (!CmpOp.apply .eq .W32 (UnOp.apply (.zext .W16) .W32 (env.load 7 0 2)) (BitVec.ofNat 64 6)) = false :=
      hcd.1
    rw [hI, c6] at e6
    have hi6 : i = 6 := by simpa using e6
    have hlen := hfull hcd.2.2.2.1
    refine Eventually.mono (u_malloc hmal hSr hpre hA hU hP hlen hm hpc
      (frame_same hS hC hA hc hm (lim := [(0, 0, 8), (0, 32, 40), (0, 24, 32), (0, 104, 112), (0, 168, 176),
        (0, 112, 120)]) (by decide +kernel) (by decide +kernel))
      (rsp_leaf hA hc hm (by decide +kernel)) (hm.regs .rdi (.lit 640) (by decide +kernel))
      (lim := [(0, 0, 8), (0, 32, 40), (0, 24, 32), (0, 104, 112), (0, 168, 176), (0, 112, 120)])
      (σc := [(131, .bin .merge .W8 (.reg .r14) (.lit 1)), (111, .un (.zext .W16) .W32 (.load 6 538 2)),
        (132, .lit 0), (133, .lit 5)])
      (by decide +kernel) (by decide +kernel) (fun j hj => sv_of_not_mem _ (by simp at hj ⊢; omega)) ?_)
      fun _ h => .inr h
    intro g'' hgs
    subst hi6
    refine ⟨by rw [hgs 111 (by decide), ← hlen]; exact h111, ?_, ?_, ?_⟩
    · rw [hgs 133 (by decide)]; rfl
    · rw [hgs 131 (by decide), ite_eq_right (by omega)]
      exact low_replaceLow .W8 _ _
    · rw [hgs 132 (by decide)]; rfl
  · -- `i < 5`: the middle `4`, the key going up in the left half at `i`
    have e4 : (!CmpOp.apply .ult .W16 (UnOp.apply (.zext .W16) .W32 (env.load 7 0 2)) (BitVec.ofNat 64 5)) = false :=
      hcd.1
    rw [hI, c4] at e4
    have hi4 : i < 5 := by simpa using e4
    have hlen := hfull hcd.2.1
    refine Eventually.mono (u_malloc hmal hSr hpre hA hU hP hlen hm hpc
      (frame_same hS hC hA hc hm (lim := [(0, 0, 8), (0, 24, 32), (0, 32, 40), (0, 104, 112), (0, 168, 176),
        (0, 112, 120)]) (by decide +kernel) (by decide +kernel))
      (rsp_leaf hA hc hm (by decide +kernel)) (hm.regs .rdi (.lit 640) (by decide +kernel))
      (lim := [(0, 0, 8), (0, 24, 32), (0, 32, 40), (0, 104, 112), (0, 168, 176), (0, 112, 120)])
      (σc := [(131, .lit 0), (111, .un (.zext .W16) .W32 (.load 6 538 2)), (132, .un (.zext .W16) .W32 (.load 7 0 2)),
        (133, .lit 4)])
      (by decide +kernel) (by decide +kernel) (fun j hj => sv_of_not_mem _ (by simp at hj ⊢; omega)) ?_)
      fun _ h => .inr h
    intro g'' hgs
    refine ⟨by rw [hgs 111 (by decide), ← hlen]; exact h111, ?_, ?_, ?_⟩
    · rw [hgs 133 (by decide), midOld_eq, ite_eq_left hi4]; rfl
    · rw [hgs 131 (by decide), ite_eq_left (by omega)]; rfl
    · rw [hgs 132 (by decide), ite_eq_left (by omega)]
      show (UnOp.apply (.zext .W16) .W32 (env.load 7 0 2)).toNat = _
      rw [hI, ci]

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
