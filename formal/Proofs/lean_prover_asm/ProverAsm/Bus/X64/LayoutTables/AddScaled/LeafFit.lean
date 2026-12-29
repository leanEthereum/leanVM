module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafInv
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Search
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the leaf with room

The steps of segment L's insertion into a leaf with room: `lf2_step` (the gap made, to `lw`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

theorem n2 : (2#64 : BitVec 64) = 2 := rfl
theorem n8 : (8#64 : BitVec 64) = 8 := rfl
theorem n24 : (24#64 : BitVec 64) = 24 := rfl
theorem n538 : (538#64 : BitVec 64) = 538 := rfl

/-- The key's slot as an offset of the leaf. -/
theorem slot_eq {g' : Nat → BitVec 64} (hs : SlotW g') (h56 : g' 56 = g' 30 + 8#64) :
    g' 59 = off (g' 30) (8 + 24 * (g' 49).toNat) := by
  rw [hs, h56, off, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, n2, n8, n24]
  ring

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
  {Sy : SState} {rel : Option (BitVec 64 → Prop)}

/-- **`At2.next` whose source's dirty bytes may be outer memory** at the target: a region of the outer
memory written and not a region at the target (a node of `self`'s tree the target forgets). -/
theorem At2.nextOut (hA : At2 k m0 fsz Out H A P g st rel)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true)
    (hfr : Fresh2 m0 st'.data Out B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hcov : ∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim) a ∨ H g a →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty a ∨
        H' (gOf σ (A.envAt k g st.data)) a ∨ Out a ∨ Unm m0 a)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 fsz Out H' B P' (gOf σ (A.envAt k g st.data)) st' rel := by
  simp only [edgeOk2, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfx, hr⟩, hvr⟩, hw⟩, hinh⟩, hro⟩, hlim⟩, hbo⟩, hlo⟩ := hok
  have hv : GOk σ [] (A.envAt k g st.data) (gOf σ (A.envAt k g st.data)) := fun _ _ => rfl
  have hk := hm.kept_ro hA.wf
  have hwf := hA.wf
  refine ⟨hpc, hA.fixed.of_low fun j hj => by simp only [gOf, fixed_sv hfx hj]; rfl,
    wf_inherit2 hv hA.wf hinh hro
      (fun r' b nA hA' => .inr fun i hi => hk _ (hwf.mapped r' b nA hA' i hi)) hfr,
    Cut2.match_of (fun q hq => regOk_eval hv hm (List.all_eq_true.mp hr q hq))
      (fun w hw' i hi => by
        obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes hv hm (List.all_eq_true.mp hw w hw')
        rw [hb]
        exact hby i hi)
      (labels_inherit hv (fun l r h => hA.m.labels l r h) hlo) hal
      (fun p hp => vregOk_eval hv hm (List.all_eq_true.mp hvr p hp)) hbd,
    hA.kept.trans hk, ?_, outer_inherit hv hA.outer hinh hbo hfr,
    born_inherit hv hA.born hinh hbo hfr, hP⟩
  refine (hA.frame.trans (hm.sameOutside_within hA.wf hlim)).mono fun a h => ?_
  rcases h with (h | h | h | h) | h
  · exact hcov a (.inl (inLim_append.mpr (.inl h)))
  · exact hcov a (.inr h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact hcov a (.inl (inLim_append.mpr (.inr h)))

end

/-- The ghosts `lf2 → lw` sets: three times the edge, the length word. -/
abbrev σLw : List (Nat × Sym) :=
  [(50, .bin .add .W64 (.var 49) (.bin .mul .W64 (.var 49) (.lit 2))), (60, .bin .add .W64 (.var 30) (.lit 538))]

sym_walk wLf2 := run code jt cuts lf2.i lf2.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **`lw`'s regions, new**: the key's slot and the leaf's length word, in the leaf's block. -/
theorem lw_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {gB : Nat → BitVec 64}
    {d : MachineData} (hF : Fit rt S σ0 m0 f g tf tg true true gB d)
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove")
    (h59 : gB 59 = off (gB 30) (8 + 24 * (gB 49).toNat)) (h60 : gB 60 = off (gB 30) 538) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) lw gB 6 := by
  obtain ⟨t, h, kk, kb, m, c, T, H, cx, a, ks, d0, ⟨⟨σ, xs, -, hW, -, -, -, hAr, -, hPS, -, h30⟩, hf, h40, -⟩,
    hl, hk0, hk, -⟩ := hF
  obtain ⟨f1, -⟩ := findKey_spec m ks
  rw [hf] at f1
  have hi : (gB 49).toNat ≤ 10 := by simp at f1; omega
  have hblk : (a, 544) ∈ formBlocks (some T) ++ xs := by
    refine List.mem_append_left _ ?_
    show _ ∈ T.blocks
    rw [← hAr.1]
    exact blocks_plug cx _ hPS.ok _ (by rw [Clone.blocks_mk]; exact List.mem_cons_self)
  have h30' : gB 30 = a := h30
  refine fresh2_kept (fresh_world_rw hpre hS hk0 hW (by decide +kernel) h17 h5 hgot ?_ ?_) hk
  · intro r hr b sz hb
    have : r < 8 := by have := regions_lt (B := lw.toCut) hb; have : lw.rs.length = 8 := rfl; omega
    match r, hr, this with
    | 6, _, _ =>
      rw [show (lw.regions gB)[6]? = some (gB 59, 288) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by decide, by decide, _, hblk, 8 + 24 * (gB 49).toNat, by omega, by rw [h59, h30']⟩
    | 7, _, _ =>
      rw [show (lw.regions gB)[7]? = some (gB 60, 2) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by decide, by decide, _, hblk, 538, by omega, by rw [h60, h30']⟩
  · intro r r2 hr hr2 hne b sz b2 sz2 hb hb2
    have : r < 8 := by have := regions_lt (B := lw.toCut) hb; have : lw.rs.length = 8 := rfl; omega
    have : r2 < 8 := by have := regions_lt (B := lw.toCut) hb2; have : lw.rs.length = 8 := rfl; omega
    have hnw : NoWrap a 544 := world_nowrap hpre hW hblk
    unfold NoWrap at hnw
    have e59 : (gB 59).toNat = a.toNat + (8 + 24 * (gB 49).toNat) := by
      rw [h59, h30', off, toNat_add_ofNat _ _ (by omega)]
    have e60 : (gB 60).toNat = a.toNat + 538 := by rw [h60, h30', off, toNat_add_ofNat _ _ (by omega)]
    have e6 : (lw.regions gB)[6]? = some (gB 59, 288) := rfl
    have e7 : (lw.regions gB)[7]? = some (gB 60, 2) := rfl
    obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
    · obtain rfl : r2 = 7 := by omega
      rw [e6, Option.some.injEq, Prod.mk.injEq] at hb
      rw [e7, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart; omega
    · obtain rfl : r2 = 6 := by omega
      rw [e7, Option.some.injEq, Prod.mk.injEq] at hb
      rw [e6, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart; omega

/-- **The gap made** (`lf2`): on to the key's slot (`lw`). -/
theorem lf2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) lf2 (PLf2 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) lw (PLw rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .lw g'' < μ .lf2 g') st := by
  have hc : Std0 lf2 = true := by decide +kernel
  obtain ⟨hF, hsl⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLf2 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _
      ⟨gOf σLw (lf2.envAt k g' st.data), ?_, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩, trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  have hg : ∀ j, j ≠ 50 → j ≠ 60 → gOf σLw (lf2.envAt k g' st.data) j = g' j := fun j h1 h2 => by
    rw [gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have h50 : gOf σLw (lf2.envAt k g' st.data) 50 = g' 49 + g' 49 * 2#64 := by
    show BinOp.apply .add .W64 (g' 49) (BinOp.apply .mul .W64 (g' 49) (BitVec.ofNat 64 2)) = _
    rw [add_eq, mul_eq]
  have h60 : gOf σLw (lf2.envAt k g' st.data) 60 = g' 30 + 538#64 := by
    show BinOp.apply .add .W64 (g' 30) (BitVec.ofNat 64 538) = _
    rw [add_eq]
  set gB := gOf σLw (lf2.envAt k g' st.data) with hgB
  rw [← hg 49 (by decide) (by decide)] at h50
  rw [← hg 30 (by decide) (by decide)] at h60
  have hLG : ∀ j, LeafG j → gB j = g' j := fun j hj => hg j (by unfold LeafG at hj; omega)
    (by unfold LeafG at hj; omega)
  have hF' := fit_congr hF hLG hmem (df_leaf hm)
  have h56 : gB 56 = gB 30 + 8#64 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨-, -, -, h56⟩, -⟩ := hF'
    exact h56
  have hsl' : SlotW gB := by
    unfold SlotW at hsl ⊢; rw [hg 59 (by decide) (by decide), hg 56 (by decide) (by decide),
      hg 49 (by decide) (by decide)]; exact hsl
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have h59o := slot_eq hsl' h56
  refine next_as hA hm hpc (B := lw) (σ := σLw) (p := 6) (lim := []) (by decide +kernel) (by decide +kernel)
    (lw_fresh hpre hS hF' ((hg 17 (by decide) (by decide)).trans h17) ((hg 5 (by decide) (by decide)).trans h5)
      ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
        (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩ h59o h60) ?_
            (fun q hq => by cases hq) ⟨hF', hsl', h50, h60⟩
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

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
