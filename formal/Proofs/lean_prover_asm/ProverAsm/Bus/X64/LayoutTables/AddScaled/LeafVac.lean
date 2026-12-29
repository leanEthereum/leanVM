module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafMove
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafSplit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the leaf edge where the key goes

`vac_step`: at the leaf's edge `i` (49) of its `L` keys (40), the key's clone a valid `Vec` (its length
not `usize::MAX`, the `Option`'s niche). With room (`L < 11`), at the end (`i = L`) straight to the key's
slot (`lw`), else the keys' `memmove` (to `lf1`); full (`L = 11`), the split (`ls0`) with its middle
(63), side (64) and index in the half (62) by `i`.

- `search_leaf`: the search's facts across a leaf whose writes are on the frame.
- `cmp_eq_lit`, `cmp_ult_lit`: a walk's tests of a ghost against a literal.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq cmp_eq cmp_ult cmp_ult16)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## Tests and sizes -/

theorem cmp_eq_lit (x : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 x (BitVec.ofNat 64 n) = decide (x.toNat = n) := by
  rw [cmp_eq]
  have e : x = BitVec.ofNat 64 n ↔ x.toNat = n :=
    ⟨fun h => by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn],
      fun h => BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])⟩
  by_cases h : x.toNat = n
  · rw [decide_eq_true h, beq_iff_eq.mpr (e.mpr h)]
  · rw [decide_eq_false h]; exact beq_false_of_ne fun h' => h (e.mp h')

theorem cmp_ult_lit (x : BitVec 64) {n : Nat} (hn : n < 2 ^ 64) :
    CmpOp.apply .ult .W64 x (BitVec.ofNat 64 n) = decide (x.toNat < n) := by
  rw [cmp_ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- `24 · i` as the walk computes it (`8i + 2 · 8i`). -/
abbrev e57S : Sym := .bin .add .W64 (.bin .mul .W64 (.var 49) (.lit 8))
  (.bin .mul .W64 (.bin .mul .W64 (.var 49) (.lit 8)) (.lit 2))

/-- `24 · (L - i)` as the walk computes it, in 32 bits. -/
abbrev e58S : Sym :=
  .bin .add .W64 (.bin .shl .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 40)) (.var 49)) (.lit 3))
    (.bin .mul .W64 (.bin .shl .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 40)) (.var 49)) (.lit 3)) (.lit 2))

/-- Three times the edge. -/
abbrev e50S : Sym := .bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))

/-- The key's slot, `8 · (3 · i)` past the keys (56). -/
abbrev slotS : Sym := .bin .add .W64 (.var 56) (.bin .mul .W64 e50S (.lit 8))

theorem e57_val : ∀ i < 12, (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 2))).toNat = 24 * i := by decide +kernel

theorem e58_val : ∀ L < 12, ∀ i < 12, i < L →
    (BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 L))
      (BitVec.ofNat 64 i)) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 L))
        (BitVec.ofNat 64 i)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat = 24 * (L - i) := by decide +kernel

/-- `i - 7` as the walk computes it. -/
theorem sub7_val : ∀ i < 12, 7 ≤ i →
    (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551609) (BitVec.ofNat 64 i)).toNat = i - 7 := by
  decide +kernel

theorem ofNat_toNat_eq {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt x.isLt]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st st' : MachineState}

/-- **The search's facts across a leaf whose writes are on the frame.** -/
theorem search_leaf (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true)
    {t : Node} {h kk : Nat} {kb : Buf} {m : List Nat} {c : E} {T : Node} {H : Nat} {cx : Path} {nd : Node}
    {hl0 : Nat} (hs : Search rt σ0 m0 f g tf tg t h kk kb m c T H cx nd hl0 g' st.data) :
    Search rt σ0 m0 f g tf tg t h kk kb m c T H cx nd hl0 g' st'.data := by
  obtain ⟨σ, xs, hG, hW, hCl, hSp, hH, hAr, hlen, hPS, hn, h30⟩ := hs
  have hs1 := leaf_same hpre hS hA hc hm hw hl hW
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  refine ⟨σ, xs, hG, world_leaf hpre hS hA hc hm hw hl hW,
    clone_same hCl hs1 fun a ha h => h (.inr ⟨_, List.mem_append_right _ ha.choose_spec.1, ha.choose_spec.2⟩),
    fun b hb => (hSp b hb).kept hk, Clone.usizeAt_congr hs1 hH fun j hj h => h (.inl ?_), hAr, hlen, hPS,
    Clone.nodeAt_congr _ hn (hs1.mono fun p hp hin => hp (.inr ?_)), h30⟩
  · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact Clone.inRange_add (by omega)
  · obtain ⟨b, hb, hr⟩ := hin
    exact ⟨b, List.mem_append_left _ (by show _ ∈ T.blocks; rw [← hAr.1]; exact blocks_plug cx nd hPS.ok b hb), hr⟩

end

/-! ## The edge where the key goes -/

/-- The ghosts `vac → lw` sets: three times the edge, the key's slot, the length word. -/
abbrev σVacLw : List (Nat × Sym) := [(50, e50S), (59, slotS), (60, .bin .add .W64 (.var 30) (.lit 538))]

/-- The ghosts `vac → lf1` sets: `24 · i`, the keys' size, the key's slot. -/
abbrev σVacLf1 : List (Nat × Sym) := [(57, e57S), (58, e58S), (59, slotS)]

/-- The ghosts `vac → ls0` sets at `i = 5`, `i ≥ 7`, `i = 6`, `i < 5`. -/
abbrev σVacI5 : List (Nat × Sym) := [(62, .var 49), (63, .var 49), (64, .lit 0)]
abbrev σVacI7 : List (Nat × Sym) :=
    [(62, .bin .add .W64 (.lit 18446744073709551609) (.var 49)), (63, .lit 6), (64, .lit 1)]
abbrev σVacI6 : List (Nat × Sym) := [(62, .lit 0), (63, .lit 5), (64, .lit 1)]
abbrev σVacI4 : List (Nat × Sym) := [(62, .var 49), (63, .lit 4), (64, .lit 0)]

sym_walk wVac := run code jt cuts vac.i vac.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The full leaf** after `vac`'s leaf: `PLs0`, from the split's ghosts. -/
theorem pls0_of (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) vac (PVac rt σ0 m0 f g tf tg) g' st (rtRel σ0.own))
    {Sy : SState} {st' : MachineState} (hm : Match (vac.envAt k g' st.data) Sy st'.data)
    (hw : writesWithin Sy [(0, 16, 24), (0, 24, 28)] = true) {gB : Nat → BitVec 64}
    (hg : ∀ j, LeafG j → gB j = g' j) (h11 : 11 ≤ (g' 40).toNat) (hsp : SplitG gB) :
    PLs0 rt σ0 m0 f g tf tg gB st'.data := by
  obtain ⟨t, h, kk, kb, m, c, T, H, cx, nd, hSe, hf, h40, h56⟩ := hA.p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hn, h30⟩ := id hSe
  obtain ⟨a, ks, es⟩ := nd
  obtain rfl : es = [] := by rw [NodeAt.eq_def] at hn; exact hn.2.2.2.2.1 rfl
  have hl11 : ks.length ≤ 11 := by rw [NodeAt.eq_def] at hn; exact hn.1
  have hSe' := search_leaf hpre hS hA (by decide +kernel) hm hw (by decide +kernel) hSe
  have hL : LeafAt rt σ0 m0 f g tf tg t h kk kb m c T H cx a ks g' st'.data :=
    ⟨hSe', hf, h40, by rw [h56, h30]⟩
  obtain ⟨h63, h64, h62⟩ := hsp
  refine ⟨t, h, kk, kb, m, c, T, H, cx, a, ks, leafAt_congr hL hg, ?_, ?_, ?_, ?_⟩
  · have : (g' 40).toNat = ks.length := h40; omega
  · exact h63
  · exact h64
  · exact h62

/-- **The leaf edge where the key goes** (`vac`): the key's slot (`lw`), the keys' `memmove` (to `lf1`),
or the full leaf's split (`ls0`). -/
theorem vac_step (hp : Placed code k) {Sr : Nat} (hmm : MemmoveSpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) vac (PVac rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) lw (PLw rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ .lw g'' < μ .vac g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) lf1 (PLf1 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ .lf1 g'' < μ .vac g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls0 (PLs0 rt σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.ls 0) g'' < μ .vac g'))
      st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 vac = true := by decide +kernel
  obtain ⟨t, h, kk, kb, m, c, T, H, cx, nd, hSe, hf, h40, h56⟩ := hA.p
  obtain ⟨σ, xs, hG, hW, hCl, hSp, hH, hAr, hlenH, hPS, hn, h30⟩ := id hSe
  obtain ⟨a, ks, es⟩ := nd
  obtain rfl : es = [] := by rw [NodeAt.eq_def] at hn; exact hn.2.2.2.2.1 rfl
  have hl11 : ks.length ≤ 11 := by rw [NodeAt.eq_def] at hn; exact hn.1
  have hlenw : WordAt st.data.dmem (off a 538) 2 ks.length := by rw [NodeAt.eq_def] at hn; exact hn.2.1
  have hpar : ParAt st.data.dmem a (parOf cx) := nodeAt_par hn
  have ha30 : g' 30 = a := h30
  have h56' : g' 56 = g' 30 + 8#64 := by rw [h56, h30]
  have hLf : LeafAt rt σ0 m0 f g tf tg t h kk kb m c T H cx a ks g' st.data := ⟨hSe, hf, h40, h56'⟩
  have h40' : (g' 40).toNat = ks.length := h40
  obtain ⟨f1, -⟩ := findKey_spec m ks
  have hf' : findKey m ks = ((g' 49).toNat, false) := hf
  rw [hf'] at f1
  set i := (g' 49).toNat with hi
  have hil : i ≤ ks.length := by simpa using f1
  have h49 : g' 49 = BitVec.ofNat 64 i := ofNat_toNat_eq rfl
  have h40v : g' 40 = BitVec.ofNat 64 ks.length := ofNat_toNat_eq h40'
  have h29 : (g' 29).toNat = m.length := hCl.1
  have hcap : m.length < 2 ^ 63 := Nat.lt_of_le_of_lt hG.2.2.2.1.1.1.2.2.2.1 hG.2.2.2.1.1.1.2.2.2.2.1
  have hblk := leaf_blk hAr.1 hPS.ok
  have hnw : NoWrap a 544 := world_nowrap hpre hW (List.mem_append_left _ hblk)
  have hnw' := hnw
  unfold NoWrap at hnw'
  have h56n : (g' 56).toNat = a.toNat + 8 := by rw [h56', ha30]; exact toNat_add_ofNat _ _ (by omega)
  have hLG : ∀ σs : List (Nat × Sym), (∀ q ∈ σs, ¬LeafG q.1) → ∀ (env : Env) j, LeafG j → gOf σs env j = env.vars j :=
    fun σs hσ env j hj => by
      rw [gOf, sv_of_not_mem _ fun q hq e => hσ q hq (e ▸ hj)]
      rfl
  -- a test of the room: `L < 11`
  have hroom : ∀ b, CmpOp.apply .ult .W16 (g' 40) (BitVec.ofNat 64 11) = b → (ks.length < 11 ↔ b = true) :=
    fun b hb => by
      rw [h40v, cmp_ult16 (by omega) (by decide)] at hb
      subst hb; simp
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wVac
    ⟨trivial, trivial, rfl, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the clone's length `usize::MAX`: none
    exfalso
    have e : CmpOp.apply .eq .W64 (g' 29) (BitVec.ofNat 64 18446744073709551615) = true := hcd.1
    rw [cmp_eq_lit _ (by decide)] at e
    simp only [decide_eq_true_eq] at e
    omega
  · -- at the end of a leaf with room: the key's slot
    have c1 : (CmpOp.apply .ult .W64 (g' 40) (g' 49) || CmpOp.apply .eq .W64 (g' 40) (g' 49)) = true := hcd.1
    have hr := (hroom _ hcd.2.1).mpr rfl
    rw [cmp_ult, cmp_eq, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at c1
    have hiL : i = ks.length := by
      rcases c1 with e | e
      · omega
      · rw [hi, ← e, h40']
    have hmem := mem_same hm hA.wf (by decide +kernel)
    set gB := gOf σVacLw (vac.envAt k g' st.data) with hgB
    have hgL : ∀ j, LeafG j → gB j = g' j := hLG σVacLw (by simp [LeafG]) _
    have hgap : Gap st'.data.dmem a ks (gB 49).toNat true true := by
      rw [hgL 49 (by unfold LeafG; omega), ← hi, hiL, hmem]
      exact gap_end (gap_leaf hn _)
    have hF : Fit rt S σ0 m0 f g tf tg true true gB st'.data :=
      ⟨t, h, kk, kb, m, c, T, H, cx, a, ks, st.data, leafAt_congr hLf hgL, hr, hA.kept,
        fun p hp => by rw [hmem]; exact hp, (df_leaf hm).trans hW.2.1,
        fun p _ => by rw [hmem]; rfl, hgap, by rw [hmem]; exact hlenw, by rw [hmem]; exact hpar⟩
    have hsl : SlotW gB := by
      show BinOp.apply .add .W64 (g' 56) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 49)
        (BinOp.apply .mul .W64 (g' 49) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = gB 56 +
            (gB 49 + gB 49 * 2#64) * 8#64
      rw [hgL 56 (by unfold LeafG; omega), hgL 49 (by unfold LeafG; omega), add_eq, mul_eq, add_eq, mul_eq]
    have h50 : gB 50 = gB 49 + gB 49 * 2#64 := by
      show BinOp.apply .add .W64 (g' 49) (BinOp.apply .mul .W64 (g' 49) (BitVec.ofNat 64 2)) = _
      rw [hgL 49 (by unfold LeafG; omega), add_eq, mul_eq]
    have h60 : gB 60 = gB 30 + 538#64 := by
      show BinOp.apply .add .W64 (g' 30) (BitVec.ofNat 64 538) = _
      rw [hgL 30 (by unfold LeafG; omega), add_eq]
    have h56B : gB 56 = gB 30 + 8#64 := by
      rw [hgL 56 (by unfold LeafG; omega), hgL 30 (by unfold LeafG; omega)]; exact h56'
    obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
    have h59o := slot_eq hsl h56B
    refine .done _ (.inl ⟨gB, next_as hA hm hpc (B := lw) (σ := σVacLw) (p := 6) (lim := [])
      (by decide +kernel) (by decide +kernel)
      (lw_fresh hpre hS hF h17 h5 ⟨h18, h19, h20, h21⟩ h59o h60) ?_ (fun q hq => by cases hq)
      ⟨hF, hsl, h50, h60⟩, mu_rank (hgL 22 (by unfold LeafG; omega)) (by simp [Pos.Ok]) (by decide)⟩)
    intro q hq
    simp only [lw, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show BinOp.apply .add .W64 (gB 30) (BinOp.apply .mul .W64 (gB 50) (BitVec.ofNat 64 8)) =
        gB 59 + BitVec.ofInt 64 (-8)
      rw [add_eq, mul_eq, h59o, h50, off, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, show BitVec.ofInt 64 (-8) = -8 from rfl, n2, n8, n24]
      ring
    · show gB 30 = gB 60 + BitVec.ofInt 64 (-538)
      rw [h60, show BitVec.ofInt 64 (-538) = -538 from rfl, n538]
      ring
  · -- inside a leaf with room: the keys' `memmove`
    have c1 : (CmpOp.apply .ult .W64 (g' 40) (g' 49) || CmpOp.apply .eq .W64 (g' 40) (g' 49)) = false := hcd.1
    have hr := (hroom _ hcd.2.1).mpr rfl
    rw [cmp_ult, cmp_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne] at c1
    have hiL : i < ks.length := by
      rcases Nat.lt_or_ge i ks.length with h' | h'
      · exact h'
      · exact absurd (BitVec.eq_of_toNat_eq (by omega)) c1.2
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hrsp := rsp_leaf hA hc hm (by decide +kernel)
    have hwb : ∀ p, InRange a 544 p ∨ InBufs ks p → InRegions (formBlocks (some T) ++ xs) p := fun p hp =>
      hp.elim (fun h => ⟨_, List.mem_append_left _ hblk, h⟩) fun h => (leaf_bufs hpre hW hAr.1 hPS.ok hn h).2
    have hsr : ∀ p, InRange a 544 p ∨ InBufs ks p → ¬scratchRet m0 S p := fun p hp =>
      (world_byte hpre hS hA.kept hW (.inr (hwb p hp))).2.2
    have hs1 : SameOutside st.data.dmem st1.data.dmem (scratchRet m0 S) := fun p hp =>
      hm.sameOutside_within hA.wf (lim := [(0, 0, 8), (0, 16, 24), (0, 24, 32), (0, 32, 40)])
        (by decide +kernel) p fun hR => hp (by
          have hf := frame_of_lim hA (rs0_of_std hc) hS hC
            (lim := [(0, 0, 8), (0, 16, 24), (0, 24, 32), (0, 32, 40)]) (by decide +kernel) hR
          exact frame_stack hC hf.1 hf.2)
    have hnot : ∀ p, scratchRet m0 S p → ¬InRange a 544 p ∧ ¬InBufs ks p := fun p h =>
      ⟨fun h' => hsr p (.inl h') h, fun h' => hsr p (.inr h') h⟩
    have hgap1 := gap_keep (gap_leaf hn i) hr hs1 hnot
    obtain ⟨hlen1, hpar1⟩ := lenPar_keep hlenw hpar hnw hs1 (o := 8) (n := 0) (le_refl _) (by omega)
      fun p h => .inl (hnot p h).1
    set env := vac.envAt k g' st.data
    have he57 : (e57S.eval env).toNat = 24 * i := by
      show (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g' 49) (BitVec.ofNat 64 8))
        (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g' 49) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))).toNat = _
      rw [h49]; exact e57_val i (by omega)
    have he58 : (e58S.eval env).toNat = 24 * (ks.length - i) := by
      show (BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32 (UnOp.apply .trunc .W32 (g' 40))
        (g' 49)) (BitVec.ofNat 64 3)) (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 (BinOp.apply .sub .W32
        (UnOp.apply .trunc .W32 (g' 40)) (g' 49)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat = _
      rw [h49, h40v]; exact e58_val _ (by omega) i (by omega) hiL
    have hslot : slotS.eval env = off a (8 + 24 * i) := by
      show BinOp.apply .add .W64 (g' 56) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 49)
        (BinOp.apply .mul .W64 (g' 49) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      apply BitVec.eq_of_toNat_eq
      rw [add_eq, mul_eq, add_eq, mul_eq, off, toNat_add_ofNat _ _ (by omega)]
      simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [h56n, ← hi]
      omega
    have hrdi : reg st1.data .rdi = off a (32 + 24 * i) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .add .W64 (.lit 24) (.bin .add .W64 (.var 56) e57S))
        (by decide +kernel)]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BinOp.apply .add .W64 (g' 56) (e57S.eval env)) = _
      apply BitVec.eq_of_toNat_eq
      rw [add_eq, add_eq, off, toNat_add_ofNat _ _ (by omega)]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [h56n, he57]
      omega
    have hrsi : reg st1.data .rsi = off a (8 + 24 * i) := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi slotS (by decide +kernel)]; exact hslot
    have hrdx : (reg st1.data .rdx).toNat = 24 * (ks.length - i) := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx e58S (by decide +kernel)]; exact he58
    have hwb1 : ∀ x < 544, (st1.data.dmem.get? (a + BitVec.ofNat 64 x)).isSome ∧
        ¬scratchRet m0 S (a + BitVec.ofNat 64 x) := fun x hx =>
      ⟨hk1 _ (world_byte hpre hS hA.kept hW (.inr (hwb _ (.inl (Clone.inRange_add hx))))).1,
        hsr _ (.inl (Clone.inRange_add hx))⟩
    have hPc : MemmovePre Sr st1.data ∧ st1.data.df = false :=
      ⟨memmove_pre hpre hS hSr hk01 hrsp hnw hwb1 (by omega) (by omega) (by omega) (by omega) hrdi hrsi hrdx,
        (df_leaf hm).trans hW.2.1⟩
    refine Eventually.mono (At2.call hA hm hpc hmm hPc rfl (B := lf1) (σ := σVacLf1) (res := []) (resM := [])
      (p := 6) (lim := [(0, 0, 8), (0, 16, 24), (0, 24, 32), (0, 32, 40)]) (clim := []) (cp := [])
      (Rc := fun p => scratch st1.data Sr p ∨ InRange (off a (32 + 24 * i)) (24 * (ks.length - i)) p)
      (by decide +kernel) ?_) fun st2 h => .inr (.inl ⟨_, h, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)
    intro st2 ⟨hq, hdf2⟩
    obtain ⟨hby, hs12, hk12, hsv⟩ :=
      memmove_post hpre hS hSr hrsp (fun x hx => (hwb1 x hx).2) (by omega) hrdi hrsi hrdx hq
    have hdst : ∀ p, InRange (off a (32 + 24 * i)) (24 * (ks.length - i)) p → InRange a 544 p := fun p h =>
      inRange_leaf h (by omega)
    set gB := gC σVacLf1 [] [] env st2.data
    have hgO : ∀ j, gB j = gOf σVacLf1 env j := fun j => gC_gok σVacLf1 [] [] env st2.data j (by simp [exOf])
    have hgL : ∀ j, LeafG j → gB j = g' j := fun j hj => (hgO j).trans (hLG σVacLf1 (by simp [LeafG]) env j hj)
    refine ⟨⟨hs12.mono fun p hp => .inr (.inl hp),
        fun p hp => hp.elim (fun h => .inl (callee_out hC hSr hrsp h).1) fun h =>
          (world_out hW (hwb p (.inl (hdst p h))) (g' := g')).elim .inl fun h => h.elim (fun h => .inl (.inl h)) .inr,
        fun r b sz hr j hj hrc => ?_, Kept.toRel hk12, hsv⟩,
      (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
      (fun q hq => by cases hq),
      fun p h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
        (fun h => .inr (.inl h)), ?_⟩
    · have hr6 : r < 6 := by
        have := regions_lt (B := vac.toCut) (g' := g') hr
        have : vac.rs.length = 6 := rfl
        omega
      rcases hrc with h | h
      · exact std_not_scratch hpre hS hA hc hSr hrsp hr6 hr hj h
      · exact world_not_std hpre hS hA hc hA.kept hW hr6 hr hj (hwb _ (.inl (hdst _ h)))
    -- the keys moved
    have hR12 : ∀ p, (scratch st1.data Sr p ∨ InRange (off a (32 + 24 * i)) (24 * (ks.length - i)) p) →
        InRange (off a (32 + 24 * i)) (24 * (ks.length - i)) p ∨ ¬(InRange a 544 p ∨ InBufs ks p) :=
      fun p hp => hp.elim (fun h => .inr fun h' => hsr p h' (callee_out hC hSr hrsp h).2.2) .inl
    have hgap2 : Gap st2.data.dmem a ks i true false :=
      gap_keys (by omega) hil hgap1 hby hs12 hR12 fun p h => (leaf_bufs hpre hW hAr.1 hPS.ok hn h).1
    obtain ⟨hlen2, hpar2⟩ := lenPar_keep hlen1 hpar1 hnw hs12 (by omega) (by omega) fun p hp =>
      (hR12 p hp).elim .inr fun h => .inl fun h' => h (.inl h')
    have hs02 : SameOutside st.data.dmem st2.data.dmem (fun p => InRange a 544 p ∨ scratchRet m0 S p) :=
      (hs1.trans hs12).mono fun p hp => by
        rcases hp with h | h | h
        · exact .inr h
        · exact .inr (callee_out hC hSr hrsp h).2.2
        · exact .inl (hdst p h)
    have hF : Fit rt S σ0 m0 f g tf tg true false gB st2.data :=
      ⟨t, h, kk, kb, m, c, T, H, cx, a, ks, st.data, leafAt_congr hLf hgL, hr, hA.kept, hk1.trans hk12, hdf2,
        hs02, by rw [hgL 49 (by unfold LeafG; omega)]; exact hgap2, hlen2, hpar2⟩
    refine ⟨hF, ?_, ?_, ?_⟩
    · show gOf σVacLf1 env 59 = gB 56 + (gB 49 + gB 49 * 2#64) * 8#64
      rw [hgL 56 (by unfold LeafG; omega), hgL 49 (by unfold LeafG; omega)]
      show BinOp.apply .add .W64 (g' 56) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 49)
        (BinOp.apply .mul .W64 (g' 49) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [add_eq, mul_eq, add_eq, mul_eq]
    · rw [hgO 57, hgL 49 (by unfold LeafG; omega)]; exact he57
    · rw [hgO 58, hgL 49 (by unfold LeafG; omega), hgL 40 (by unfold LeafG; omega), h40']; exact he58
  -- the full leaf: the split's ghosts by the edge
  · -- `i = 5`
    have e1 : CmpOp.apply .eq .W64 (g' 49) (BitVec.ofNat 64 5) = true := hcd.1
    have hr := (hroom _ hcd.2.2.1).not.mpr (by simp)
    rw [cmp_eq_lit _ (by decide), decide_eq_true_eq] at e1
    have hgL : ∀ j, LeafG j → gOf σVacI5 (vac.envAt k g' st.data) j = g' j := hLG σVacI5 (by simp [LeafG]) _
    refine .done _ (.inr (.inr ⟨_, next_as hA hm hpc (B := ls0) (σ := σVacI5) (p := 6)
        (lim := [(0, 16, 24), (0, 24, 28)])
      (by decide +kernel) (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) (pls0_of hpre hS hA hm (by decide +kernel) hgL (by omega) ?_), mu_rank rfl
          (by simp [Pos.Ok]) (by decide)⟩))
    show (g' 49).toNat = midOld _ ∧ BitVec.ofNat 64 0 = _ ∧ (g' 49).toNat = _
    rw [hgL 49 (by unfold LeafG; omega), e1]
    decide
  · -- `i ≥ 7`
    have e1 : (!CmpOp.apply .eq .W64 (g' 49) (BitVec.ofNat 64 6)) = true := hcd.1
    have e2 : CmpOp.apply .eq .W64 (g' 49) (BitVec.ofNat 64 5) = false := hcd.2.1
    have e3 : (!CmpOp.apply .ult .W64 (g' 49) (BitVec.ofNat 64 5)) = true := hcd.2.2.1
    have hr := (hroom _ hcd.2.2.2.1).not.mpr (by simp)
    rw [cmp_eq_lit _ (by decide)] at e1 e2
    rw [cmp_ult_lit _ (by decide)] at e3
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at e1 e2 e3
    have hi7 : 7 ≤ i := by omega
    have hgL : ∀ j, LeafG j → gOf σVacI7 (vac.envAt k g' st.data) j = g' j := hLG σVacI7 (by simp [LeafG]) _
    refine .done _ (.inr (.inr ⟨_, next_as hA hm hpc (B := ls0) (σ := σVacI7) (p := 6)
        (lim := [(0, 16, 24), (0, 24, 28)])
      (by decide +kernel) (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) (pls0_of hpre hS hA hm (by decide +kernel) hgL (by omega) ?_), mu_rank rfl
          (by simp [Pos.Ok]) (by decide)⟩))
    show (BitVec.ofNat 64 6).toNat = midOld _ ∧ BitVec.ofNat 64 1 = _ ∧
      (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551609) (g' 49)).toNat = _
    rw [hgL 49 (by unfold LeafG; omega), h49, sub7_val i (by omega) hi7]
    have : ∀ i < 12, 7 ≤ i → (BitVec.ofNat 64 6).toNat = midOld i ∧
        BitVec.ofNat 64 1 = (if i ≤ 5 then 0#64 else 1#64) ∧
        i - 7 = (if i ≤ 5 then i else i - (midOld i + 1)) := by decide
    have hb : (BitVec.ofNat 64 i).toNat = i := by rw [← h49]
    rw [hb]
    exact this i (by omega) hi7
  · -- `i = 6`
    have e1 : (!CmpOp.apply .eq .W64 (g' 49) (BitVec.ofNat 64 6)) = false := hcd.1
    have hr := (hroom _ hcd.2.2.2.1).not.mpr (by simp)
    rw [cmp_eq_lit _ (by decide)] at e1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at e1
    have hgL : ∀ j, LeafG j → gOf σVacI6 (vac.envAt k g' st.data) j = g' j := hLG σVacI6 (by simp [LeafG]) _
    refine .done _ (.inr (.inr ⟨_, next_as hA hm hpc (B := ls0) (σ := σVacI6) (p := 6)
        (lim := [(0, 16, 24), (0, 24, 28)])
      (by decide +kernel) (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) (pls0_of hpre hS hA hm (by decide +kernel) hgL (by omega) ?_), mu_rank rfl
          (by simp [Pos.Ok]) (by decide)⟩))
    show (BitVec.ofNat 64 5).toNat = midOld _ ∧ BitVec.ofNat 64 1 = _ ∧ (BitVec.ofNat 64 0).toNat = _
    rw [hgL 49 (by unfold LeafG; omega), e1]
    decide
  · -- `i < 5`
    have e1 : (!CmpOp.apply .ult .W64 (g' 49) (BitVec.ofNat 64 5)) = false := hcd.1
    have hr := (hroom _ hcd.2.1).not.mpr (by simp)
    rw [cmp_ult_lit _ (by decide)] at e1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at e1
    have hgL : ∀ j, LeafG j → gOf σVacI4 (vac.envAt k g' st.data) j = g' j := hLG σVacI4 (by simp [LeafG]) _
    refine .done _ (.inr (.inr ⟨_, next_as hA hm hpc (B := ls0) (σ := σVacI4) (p := 6)
        (lim := [(0, 16, 24), (0, 24, 28)])
      (by decide +kernel) (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq)
      (fun q hq => by cases hq) (pls0_of hpre hS hA hm (by decide +kernel) hgL (by omega) ?_), mu_rank rfl
          (by simp [Pos.Ok]) (by decide)⟩))
    show (BitVec.ofNat 64 4).toNat = midOld _ ∧ BitVec.ofNat 64 0 = _ ∧ (g' 49).toNat = _
    rw [hgL 49 (by unfold LeafG; omega)]
    have : ∀ i < 5, (BitVec.ofNat 64 4).toNat = midOld i ∧ BitVec.ofNat 64 0 = (if i ≤ 5 then 0#64 else 1#64) ∧
        i = (if i ≤ 5 then i else i - (midOld i + 1)) := by decide
    exact this _ e1

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
