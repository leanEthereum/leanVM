module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Update
public import ProverAsm.Bus.X64.LayoutTables.Term.Call
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the product `E::ONE * c`

At `v` the code calls `<E as Mul>::mul(176(%rsp), &E::ONE, 288(%rsp))` (`v_step`): `E::ONE` at its label
is the entry's (`ConstsAt`, bytes the function only reads), the coefficient the frame's words 25 to 27
(`Got`). After it the product is at `176(%rsp)` (ghosts 52 to 54) and the entry's value, at
`r13 + 24 · rbx + 272`, is the cut's region 6 (`PV2`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (count)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- `E::ONE` is `1`. -/
theorem eNew_one : eNew 1 0 0 = 1 := rfl

/-- **`HitAt` across ghosts** that agree on the ones it names. -/
theorem hitAt_congr [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData} {f g : FormRs}
    {tf tg : Option Node} {t : Node} {h k : Nat} {c : E} {T : Node} {ctx : Path} {nd : Node}
    {g' g'' : Nat → BitVec 64} {d : MachineData}
    (he : ∀ j ∈ [22, 23, 24, 25, 26, 27, 30, 49], g'' j = g' j)
    (hH : HitAt rt σ0 m0 f g tf tg t h k c T ctx nd g' d) : HitAt rt σ0 m0 f g tf tg t h k c T ctx nd g'' d := by
  obtain ⟨kb, m, σ, fc, ⟨ho, hk, ht, hus, hl, hfe, h22⟩, hW, hfc, hp, h30, hsh, hi, hm, hent⟩ := hH
  have e : ∀ j ∈ [22, 23, 24, 25, 26, 27, 30, 49], g' j = g'' j := fun j hj => (he j hj).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at e
  obtain ⟨e22, e23, e24, e25, e26, e27, e30, e49⟩ := e
  rw [e25, e26, e27] at hl
  rw [e23, e24] at hfe
  rw [e22] at h22
  rw [e30] at h30
  refine ⟨kb, m, σ, fc, ⟨ho, hk, ht, hus, hl, hfe, h22⟩, hW, hfc, hp, h30, hsh, ?_⟩
  rw [← e49]
  exact ⟨hi, hm, hent⟩

/-- Three times an index, by 8, plus 272: the value's offset. -/
theorem val_off (x : BitVec 64) (hx : x.toNat < 12) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x 2#64)) 8#64)
      (272#64) = BitVec.ofNat 64 (272 + 24 * x.toNat) ∧
    (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x 2#64)).toNat = 3 * x.toNat := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  have h2 : (x * 2#64).toNat = 2 * x.toNat := by
    rw [BitVec.toNat_mul, show (2#64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  have h3 : (x + x * 2#64).toNat = 3 * x.toNat := by
    rw [BitVec.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨BitVec.eq_of_toNat_eq ?_, h3⟩
  rw [BitVec.toNat_add, BitVec.toNat_mul, h3, BitVec.toNat_ofNat]
  simp only [Width.bits]
  rw [show (272#64).toNat = 272 from rfl, show (8 : Nat) % 2 ^ 64 = 8 from rfl,
    Nat.mod_eq_of_lt (a := 3 * x.toNat * 8) (by omega), Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

sym_walk wV := run code jt cuts v.i v.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

local notation "Out0" => Out 368 (xs0 m0 tf) σ0 S m0

/-- A frame word's byte the cut knows, after a leaf that did not write it. -/
theorem frame_known (hA : At2 k m0 368 Out0 (Hp σ0 m0) v (PV rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) {Sy : SState}
    {d' : MachineData} (hm : Match (v.envAt k g' st.data) Sy d') {o j : Nat}
        (hw : (⟨0, o, 8, .var j⟩ : Write) ∈ v.words)
    (hb : (v.envAt k g' st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 368, 376)) (ho : o + 8 ≤ 376)
    (hnone : ∀ i < 8, findWrite 0 (o + i) Sy.mem = none) :
    UsizeAt d'.dmem (off (rspOf m0 - BitVec.ofNat 64 368) o) (g' j).toNat :=
  usizeAt_of_bytes fun i hi => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem 0 _ _ hb (o + i) (by omega)]
    unfold memByte
    rw [hnone i hi]
    have := hA.m.known _ hw i hi
    rwa [Env.base_eq hb] at this

/-- `self`'s bytes and its tree's blocks do not wrap. -/
theorem xs0_nowrap (hpre : AddScaledPre rt S σ0 f g tf tg m0) {r : BitVec 64 × Nat} (hr : r ∈ xs0 m0 tf) :
    NoWrap r.1 r.2 := by
  rcases List.mem_cons.mp hr with rfl | hr
  · exact (pre_apart hpre).1 _ List.mem_cons_self
  · exact (blk_ok hpre (List.mem_append_left _ hr)).2.2.1

/-- **`E::ONE * c`**: on to `v2`, the product at `176(%rsp)`. -/
theorem v_step (hp : Placed code k) (hmul : EMulSpec Sr) (hSr : addScaledStack Sr ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 Out0 (Hp σ0 m0) v (PV rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 Out0 (Hp σ0 m0) v2 (PV2 rt σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .v2 g'' < μ .v g') st := by
  unfold addScaledStack at hSr
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hc : Std0 v = true := by decide
  obtain ⟨b17, b5, -⟩ := base0 hA hc
  let env := v.envAt k g' st.data
  have hb0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 368, 376) := by
    rw [region_get hc (by decide), ← b17]; rfl
  have hlo := rsp_sub (x := rspOf m0) (n := 368) (by omega)
  have hfr := fun {j : Nat} (hj : j < 376) => frame_toNat hC (F := 368) (j := j) hj
  obtain ⟨t, h, kk, c, T, ctx', nd, hH⟩ := hA.p
  have hH0 := hH
  obtain ⟨kb, m, σ, fc, hG, hW, hfc, hplug, h30, ⟨hl, hPS, hsh⟩, hi, hm, hent⟩ := hH
  obtain ⟨a, ks, es⟩ := nd
  have hnd := hit_node hW hplug hPS hsh
  replace hi : (g' 49).toNat < ks.length := hi
  have h11 : ks.length ≤ 11 := by rw [NodeAt.eq_def] at hnd; exact hnd.1
  have hblk : (a, Node.size es) ∈ formBlocks (some T) := by
    obtain ⟨R, hR⟩ := blocks_plug_perm ctx' hPS.ok
    have := hR (.mk a ks es)
    rw [hplug] at this
    exact this.mem_iff.mpr (List.mem_append_left _ (by rw [Clone.blocks_mk]; exact List.mem_cons_self))
  have hsz : 544 ≤ Node.size es ∧ Node.size es ≤ 640 := by unfold Node.size; split <;> omega
  have hnwN : NoWrap a (Node.size es) := world_nowrap hpre hW (List.mem_append_left _ hblk)
  unfold NoWrap at hnwN
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wV ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm1, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hW1 := world_leaf hpre hS hA hc hm1 (lim := [(0, 0, 8)]) (by decide +kernel) rfl hW
  have hrsp := rsp_leaf hA hc hm1 (by decide +kernel)
  have hptr : ∀ (o : Nat), (Sym.ptr 0 o).eval env = rspOf m0 - BitVec.ofNat 64 368 + BitVec.ofNat 64 o :=
    fun o => by
      show env.base 0 + BitVec.ofInt 64 o = _
      rw [Env.base_eq hb0]; rfl
  have hrdi : reg st1.data .rdi = rspOf m0 - BitVec.ofNat 64 368 + BitVec.ofNat 64 184 :=
    (hm1.regs .rdi (.ptr 0 184) (by decide +kernel)).trans (hptr 184)
  have hrdx : reg st1.data .rdx = rspOf m0 - BitVec.ofNat 64 368 + BitVec.ofNat 64 296 :=
    (hm1.regs .rdx (.ptr 0 296) (by decide +kernel)).trans (hptr 296)
  have hrsi : reg st1.data .rsi = (Kraken.Labels.label! oneLabel).toBitVec :=
    hm1.regs .rsi (.label oneLabel) (by decide +kernel)
  -- `E::ONE` at its label: the entry's bytes
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcon, hts⟩ := pre_parts hpre
  obtain ⟨hone, hoffO, hapO, hownO⟩ := hcon (oneLabel, eNew 1 0 0) (List.mem_singleton_self _)
  have hx : EsAt st1.data.dmem (Kraken.Labels.label! oneLabel).toBitVec [eNew 1 0 0] := by
    refine ⟨hone.1, fun i hi => ?_⟩
    have hi24 : i < 24 := by simpa [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hi
    have hmine : Mine (xs0 m0 tf) σ0 S m0 ((Kraken.Labels.label! oneLabel).toBitVec + BitVec.ofNat 64 i) :=
      mine_of_region hC (fun j hj => by
          have := hone.2 j (by simpa [E.toBytes, K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hj)
          rw [this]; rfl) hoffO hownO
        (fun j hj hx => by
          obtain ⟨r, hr, hin⟩ := hx
          have hnw0 := hoffO.1
          exact not_apart_of (Clone.inRange_add hj) hin hnw0 (xs0_nowrap hpre hr) (hapO r hr)) hi24
    rw [mine_leaf hC hA (std0_dirty hc) hm1 (lim := [(0, 0, 8)]) (by decide +kernel) (by decide) hmine]
    exact hone.2 i hi
  -- the coefficient at `288(%rsp)`
  have hfa : ∀ o, o < 376 → (rspOf m0 - BitVec.ofNat 64 368 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 368 + o :=
    fun o ho => hfr ho
  have hy : EsAt st1.data.dmem (rspOf m0 - BitVec.ofNat 64 368 + BitVec.ofNat 64 296) [c] := by
    rw [hG.2.2.2.2.1]
    refine esAt_of_limbs (by unfold NoWrap; rw [hfa 296 (by omega)]; omega) fun j => ?_
    have e : ∀ o, rspOf m0 - BitVec.ofNat 64 368 + BitVec.ofNat 64 296 + BitVec.ofNat 64 o =
        off (rspOf m0 - BitVec.ofNat 64 368) (296 + o) := fun o => by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    match j with
    | ⟨0, _⟩ =>
      exact frame_known hA hm1 (o := 296) (j := 25) (by decide) hb0 (by omega) (by decide +kernel)
    | ⟨1, _⟩ =>
      exact frame_known hA hm1 (o := 304) (j := 26) (by decide) hb0 (by omega) (by decide +kernel)
    | ⟨2, _⟩ =>
      exact frame_known hA hm1 (o := 312) (j := 27) (by decide) hb0 (by omega) (by decide +kernel)
  -- the tables
  obtain ⟨htc, htx, hto⟩ := hts clmulRodata (List.mem_cons_self ..)
  have htab : Statement.TablesAt st1.data Sr clmulRodata :=
    tablesAt_below htc hS0 (by omega) hrsp fun t ht i hi => by
      obtain ⟨-, hmap, hnw, hap⟩ := htc t ht
      refine mine_leaf hC hA (std0_dirty hc) hm1 (lim := [(0, 0, 8)]) (by decide +kernel) (by decide)
        (mine_of_region hC hmap ⟨hnw, hap⟩ (hto t ht) (fun j hj hx => ?_) hi)
      obtain ⟨r, hr, hin⟩ := hx
      exact not_apart_of hin (Clone.inRange_add hj) (xs0_nowrap hpre hr) hnw (htx r hr t ht)
  -- the callee's operands
  have hoff : ∀ o, 8 ≤ o → o + 24 ≤ 376 → OffStack st1.data Sr
      (rspOf m0 - BitVec.ofNat 64 368 + BitVec.ofNat 64 o) 24 :=
    fun o h1 h2 => by
      refine ⟨by unfold NoWrap; rw [hfa o (by omega)]; omega, ?_⟩
      unfold Apart
      rw [hrsp, rsp_sub (by rw [hlo]; omega), hlo, hfa o (by omega)]
      omega
  have hPc : EMulPre Sr (eNew 1 0 0) c st1.data :=
    ⟨callee_stackOk_rt hC (by omega) hrsp hk01, htab, by rw [hrsi]; exact hx, by rw [hrdx]; exact hy,
      by
        rw [hrdi]
        intro j hj
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hk1 _ (hA.wf.mapped 0 _ _ hb0 (184 + j) (by omega)),
      by rw [hrdi]; exact hoff 184 (by omega) (by omega),
      by
        rw [hrsi]
        refine ⟨hoffO.1, ?_⟩
        have hap := hoffO.2
        have hnw := hoffO.1
        unfold NoWrap at hnw
        unfold Apart at hap ⊢
        dsimp only at hap hnw
        rw [rsp_sub hS0] at hap
        rw [hrsp, rsp_sub (by rw [hlo]; omega), hlo]
        omega,
      by rw [hrdx]; exact hoff 296 (by omega) (by omega)⟩
  have hrt1 := hW1.1
  have hdf1 := hW1.2.1
  let σv : List (Nat × Sym) := [(50, .bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))),
    (55, .bin .sub .W64 (.var 22) (.lit 1)),
    (51, .bin .add .W64 (.bin .add .W64 (.var 30)
      (.bin .mul .W64 (.bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))) (.lit 8))) (.lit 272))]
  let resM : List (Nat × Nat × Nat) := [(0, 184, 52), (0, 192, 53), (0, 200, 54)]
  refine Eventually.mono (At2.call hA hm1 hpc (hmul (eNew 1 0 0) c) hPc rfl (B := v2) (σ := σv) (res := [])
    (resM := resM) (p := 6) (lim := [(0, 0, 8)]) (clim := [(0, 184, 208)]) (cp := [])
    (Rc := scratch st1.data Sr) (by decide +kernel) ?_) fun st2 h => ⟨_, h, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩
  intro st2 ⟨hsv, hes, hso, hdf2⟩
  -- the ghosts after the call
  have hx49 : (g' 49).toNat < 12 := by omega
  obtain ⟨hoffv, h3⟩ := val_off (g' 49) hx49
  have g51 : gC σv [] resM env st2.data 51 = a + BitVec.ofNat 64 (272 + 24 * (g' 49).toNat) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 30) _) _ = _
    rw [h30]
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 a
      (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 49) (BinOp.apply .mul .W64 (g' 49) 2#64)) 8#64)) 272#64 = _
    rw [← hoffv]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.add_assoc]
  -- a value byte: in the tree's node block
  have hvb : ∀ j < 24, InRegions (formBlocks (some T)) (a + BitVec.ofNat 64 (272 + 24 * (g' 49).toNat) +
      BitVec.ofNat 64 j) := fun j hj =>
    ⟨_, hblk, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact Clone.inRange_add (by omega)⟩
  have hvt := fun j (hj : j < 24) => tree_byte hpre hS hA.kept hW (hvb j hj)
  have hvN : ∀ j < 24, (a + BitVec.ofNat 64 (272 + 24 * (g' 49).toNat) + BitVec.ofNat 64 j).toNat =
      a.toNat + (272 + 24 * (g' 49).toNat) + j := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  -- the world after the call
  have hW2 : World rt σ0 m0 tf σ fc (some T) [] st2.data := by
    have hh : HoleKept st1.data st2.data := holeKept_of_entry_rt hso hk01 fun p hp => by
      rcases hp with hp | hp
      · rw [hrdi, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfa 184 (by omega)]; omega),
          hfa 184 (by omega)] at hp
        exact ⟨(frame_ok hC (by omega) (by omega)).1, (frame_ok hC (by omega) (by omega)).2.1⟩
      · exact stack_ok hC (callee_out hC (by omega) hrsp hp).2.2
    refine world_frame hW1 hsv.2 hso hh (fun p hp => ?_) (fun l hl j hj hr => ?_) (hdf2.trans hdf1)
    · rcases hp with hp | hp
      · rw [hrdi, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfa 184 (by omega)]; omega),
          hfa 184 (by omega)] at hp
        obtain ⟨h1, h2, h3, -⟩ := frame_free hpre hS hW1 (p := p) (by omega) (by omega)
        exact ⟨h1, h2, h3⟩
      · obtain ⟨-, -, hs⟩ := callee_out hC (by omega) hrsp hp
        obtain ⟨hm0, ho0⟩ := stack_ok hC hs
        refine ⟨fun ho => (hrt1.2 p ho).elim ho0 fun h => ?_, fun h => (hC.xs p ⟨_, List.mem_cons_self, h⟩).2.2 hs,
          fun h => (world_byte hpre hS hk01 hW1 (.inr (by simpa using h))).2.2 hs⟩
        unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm0; cases hm0
    · rcases hr with hp | hp
      · rw [hrdi, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfa 184 (by omega)]; omega),
          hfa 184 (by omega)] at hp
        exact (frame_free hpre hS hW1 (p := gotAddr l + BitVec.ofNat 64 j) (by omega) (by omega)).2.2.2 l hl j hj rfl
      · exact hC.pre.2.2.2.2.2 l hl j hj (callee_out hC (by omega) hrsp hp).2.2
  refine ⟨⟨hso.mono fun p hp => hp.elim (fun h => .inl ?_) fun h => .inr (.inl h),
      fun p h => .inl (callee_out hC (by omega) hrsp h).1,
      fun r b n hr i hi h => call_apart0 hpre hS hA hc (by omega) hrt1 hrsp (G := fun _ => False)
        (fun _ h => h.elim) (fun r h6 b sz hr => by
          have := regions_lt (B := v.toCut) (g' := g') hr
          have : v.rs.length = 6 := rfl
          omega) r b n hr i hi (.inr (.inl h)), Kept.toRel hsv.2, hsv.1⟩,
    (fun c hc => by cases hc), ?_, ?_, ?_,
    fun p h => h.elim (fun h => .inl (covered_all (ex := exOf [] resM) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h)), ?_⟩
  · -- the product's bytes: the frame's `[184, 208)`
    rw [hrdi, ProverX64V3Clmul.Runtime.inRange_iff (by rw [hfa 184 (by omega)]; omega),
      hfa 184 (by omega)] at h
    obtain ⟨h1, h2⟩ := h
    exact ⟨(0, 184, 208), List.mem_singleton_self _, _, _, hb0, by dsimp only; rw [hlo]; omega,
      by dsimp only; rw [hlo]; omega⟩
  · -- region 6, the value: new, born
    intro r hr b n hb
    have hr6 : r = 6 := by
      have := regions_lt (B := v2.toCut) hb
      have : v2.rs.length = 7 := rfl
      omega
    subst hr6
    have hb' : (some (gC σv [] resM env st2.data 51, 24) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    rw [g51, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨fun j hj => hsv.2 _ (hk1 _ (world_byte hpre hS hA.kept hW (.inr (by simpa using hvb j hj))).1),
      by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega, fun r2 b2 n2 hne hb2 _ => ?_,
      fun h => absurd (by decide) h, fun _ j hj => ?_⟩
    · have hr2 : r2 < 6 := by
        have := regions_lt (B := v2.toCut) hb2
        have : v2.rs.length = 7 := rfl
        omega
      have e := region_get (c := v2) (k := k) (g' := gC σv [] resM env st2.data) (d := st2.data)
        (by decide) hr2
      rw [show (v2.envAt k (gC σv [] resM env st2.data) st2.data).regions[r2]? =
        (v2.regions (gC σv [] resM env st2.data))[r2]? from rfl, hb2] at e
      have hb2' : (v.envAt k g' st.data).regions[r2]? = some (b2, n2) := by
        rw [region_get hc hr2, e]
        match r2, hr2 with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
        | 3, _ => rfl
        | 4, _ => rfl
        | 5, _ => rfl
      have hn2 : 0 < n2 := by
        rw [region_get hc hr2] at hb2'
        match r2, hr2 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
          simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hb2'; omega
      refine apart_of_pt (by decide) hn2 fun i hi j hj he => ?_
      obtain ⟨hno, hself, hgot⟩ := hvt i hi
      obtain ⟨b17', -, b18, b19, b20, b21⟩ := base0 hA hc
      rw [region_get hc hr2] at hb2'
      have hgo : ∀ l ∈ syms, b2 = gotAddr l ∧ n2 = 8 → False := fun l hl hb => by
        obtain ⟨rfl, rfl⟩ := hb
        exact hgot l (syms_runtime hl) j hj he
      match r2, hr2 with
      | 0, _ =>
        simp only [rs0, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [b17'] at he
        exact (frame_free hpre hS hW (p := rspOf m0 - BitVec.ofNat 64 368 + BitVec.ofNat 64 j)
          (by rw [hfa j hj]; omega) (by rw [hfa j hj]; omega)).2.2.1 (he ▸ hvb i hi)
      | 1, _ =>
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2'
        exact hgo "malloc" (by simp [syms]) ⟨hb2'.1.symm.trans b18, hb2'.2.symm⟩
      | 2, _ =>
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2'
        exact hgo "memcpy" (by simp [syms]) ⟨hb2'.1.symm.trans b19, hb2'.2.symm⟩
      | 3, _ =>
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2'
        exact hgo "free" (by simp [syms]) ⟨hb2'.1.symm.trans b20, hb2'.2.symm⟩
      | 4, _ =>
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2'
        exact hgo "memmove" (by simp [syms]) ⟨hb2'.1.symm.trans b21, hb2'.2.symm⟩
      | 5, _ =>
        simp only [rs0, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        rw [b5] at he
        exact hself (he ▸ Clone.inRange_add hj)
    · -- born: `self`'s tree's at the entry (outer memory), or handed out since
      obtain ⟨bk, hbk, i', hi', he⟩ := InRegions.cases (hvb j hj)
      rcases hW.2.2.2.2.2.1 bk (List.mem_append_left _ hbk) with ht | hnb
      · exact .inl (.inr (.inr ⟨bk, List.mem_cons_of_mem _ ht, he ▸ Clone.inRange_add hi'⟩))
      · rcases (hnb.2.2 i' hi').1 with ho | hu
        · exact .inl (.inl (he ▸ ho))
        · exact .inr (by unfold Unm at hu; rw [he]; exact Option.isNone_iff_eq_none.mp hu)
  · -- the value's alias: `r13 + 8 · rbx` is 272 below it
    intro q hq
    have hal : v2.aliases = [(.bin .add .W64 (.var 30) (.bin .mul .W64 (.var 50) (.lit 8)), 6, -272)] := rfl
    rw [hal, List.mem_singleton] at hq
    subst hq
    have hb6 : (v2.envAt k (gC σv [] resM env st2.data) st2.data).regions[6]? =
        some (gC σv [] resM env st2.data 51, 24) := rfl
    show BinOp.apply .add .W64 (g' 30) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (g' 49) (BinOp.apply .mul .W64 (g' 49) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [Env.base_eq hb6]
    show _ = BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 30) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (g' 49) (BinOp.apply .mul .W64 (g' 49) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)))
      (BitVec.ofNat 64 272) + BitVec.ofInt 64 (-272)
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [BitVec.add_assoc, show BitVec.ofNat 64 272 + BitVec.ofInt 64 (-272) = 0#64 from by decide,
      BitVec.add_zero]
  · -- `176(%rsp)` 16-byte aligned
    intro q hq
    have hbd : v2.bounds = [aligned 176] := rfl
    rw [hbd, List.mem_singleton] at hq
    subst hq
    have hb0' : (v2.envAt k (gC σv [] resM env st2.data) st2.data).base 0 = rspOf m0 - BitVec.ofNat 64 368 := by
      rw [Env.base_eq (region_get (c := v2) (k := k) (g' := gC σv [] resM env st2.data) (d := st2.data)
        (by decide) (i := 0) (by decide))]
      exact b17
    show (BinOp.apply .and .W64 ((v2.envAt k (gC σv [] resM env st2.data) st2.data).base 0 +
      BitVec.ofInt 64 184) (BitVec.ofNat 64 15)).toNat < 1
    rw [and15_toNat, hb0', show BitVec.ofInt 64 184 = BitVec.ofNat 64 184 from rfl, hfa 184 (by omega)]
    have h16 := (pre_parts hpre).2.2.1
    omega
  · -- the facts
    have hH2 : HitAt rt σ0 m0 f g tf tg t h kk c T ctx' (.mk a ks es) g' st2.data :=
      ⟨kb, m, σ, fc, hG, hW2, hfc, hplug, h30, ⟨hl, hPS, hsh⟩, hi, hm, hent⟩
    have hprod := Term.ofWords_of_esAt (b := rspOf m0 - BitVec.ofNat 64 368) (o := 184) (by rw [← hrdi]; exact hes)
    refine ⟨t, h, kk, c, T, ctx', .mk a ks es, hitAt_congr (fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) hH2, ?_, h3, ?_, ?_⟩
    · show eNew 1 0 0 * c = eNew (UInt64.ofBitVec (word st2.data.dmem (env.base 0 + BitVec.ofNat 64 184)))
        (UInt64.ofBitVec (word st2.data.dmem (env.base 0 + BitVec.ofNat 64 192)))
        (UInt64.ofBitVec (word st2.data.dmem (env.base 0 + BitVec.ofNat 64 200)))
      rw [Env.base_eq hb0]
      exact hprod.symm
    · exact g51
    · show BinOp.apply .sub .W64 (g' 22) (BitVec.ofNat 64 1) = g' 22 - 1
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rfl

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
