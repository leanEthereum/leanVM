module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentHalfKey
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the half's new edge and its children's relinks

At `ui4` the code writes the half's new edge (the right half `r` at `j + 1`) and its length: the half is `insP`'s
half but for its children's links from `j + 1` on (`chalf_link`, `CHLink`). It relinks them first
`(L + 1 - j) % 4` one at a time (`uj0`, `uj1`), then four at a time (`uk0` to `uk4`). The last relinked, the halves
are the full parent's, so the climb goes on one level up (`u`), or at the root to the new root (`rp0`)
(`hlink_up`, `hlink_root`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq usize_wrote load_usize base_of gOf_some gOf_cut)
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk InW)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## The relinks' states -/

/-- The half's relinks' facts on `insP` of the half `P`: its address (152), its children (125), at most eight, two
past the index `j`. -/
abbrev RelG (P : Node) (j : Nat) (g' : Nat → BitVec 64) : Prop :=
  g' 152 = P.addr ∧ g' 125 = BitVec.ofNat 64 P.edges.length ∧ j + 2 ≤ P.edges.length ∧ P.edges.length ≤ 8

/-- The remainder's facts: the index plus one (150), the edges from the new one (169), the step (121) below the
steps (122), `(N - 1 - j) % 4` of the `N` children, the children past the index (157). -/
abbrev EJd : HFacts := fun P j g' =>
  RelG P j g' ∧ (g' 150).toNat = j + 1 ∧ g' 169 = off P.addr (552 + 8 * j) ∧ (g' 121).toNat < (g' 122).toNat ∧
    (g' 122).toNat = (P.edges.length - 1 - j) % 4 ∧ (g' 157).toNat = P.edges.length - 2 - j

/-- `uj0`: the remainder's, child `150 + 121`'s edge (119). -/
abbrev EJ0 : HFacts := fun P j g' => EJd P j g' ∧ g' 119 = off (g' 169) (8 * (g' 121).toNat)

/-- `uj1`: the remainder's, the parent (164), child `150 + 121` (166) loaded. -/
abbrev EJ1 : HFacts := fun P j g' =>
  EJd P j g' ∧ g' 164 = g' 100 ∧ ∃ h : (g' 150).toNat + (g' 121).toNat < P.edges.length,
    g' 166 = P.edges[(g' 150).toNat + (g' 121).toNat].addr

/-- The unrolled loop's facts: four children from 150 on, a multiple of four to the end, their edges (124). -/
abbrev EQd : HFacts := fun P j g' =>
  RelG P j g' ∧ (g' 150).toNat + 4 ≤ P.edges.length ∧ (P.edges.length - (g' 150).toNat) % 4 = 0 ∧
    g' 124 = off P.addr (544 + 8 * (g' 150).toNat)

/-- `uk m`, `uk4`: the unrolled loop's, child `150 + m` (166) loaded; at `uk4` the parent (164). -/
abbrev EQm (m : Nat) : HFacts := fun P j g' =>
  EQd P j g' ∧ (m = 3 → g' 164 = g' 100) ∧ ∃ h : (g' 150).toNat + m < P.edges.length,
    g' 166 = P.edges[(g' 150).toNat + m].addr

/-! ## The relinks' lemmas -/

/-- `insP`'s address is its node's. -/
theorem insP_addr (p : Node) (i : Nat) (l : Node) (kup : KV) (r : Node) : (insP p i l kup r).addr = p.addr := rfl

/-- **A word of a region the leaf did not write**, in memory after the leaf: as the walk loads it. -/
theorem load_ro [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m) {r n : Nat}
    {b : BitVec 64} (hb : env.regions[r]? = some (b, n)) (hn : 8 ≤ n)
    (hno : ∀ t < 8, findWrite r (0 + t) Sy.mem = none) {v : Nat} (hv : UsizeAt m.dmem b v) :
    env.load r 0 8 = BitVec.ofNat 64 v := by
  have hu : UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 0) v := by
    rw [Env.base_eq hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    refine ⟨hv.1, fun t ht => ?_⟩
    have h := hv.2 t ht
    have ht8 : t < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using ht
    have hno' : findWrite r t Sy.mem = none := by simpa using hno t ht8
    rw [hm.mem r b n hb t (by omega)] at h
    unfold memByte at h
    simpa [hno'] using h
  exact load_usize hu

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **The half's relinks' state in the same memory**, other ghosts: the facts `E` to `E'`, with `insP` of the
half's edges in memory. -/
theorem hlink_same (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat} {E E' : HFacts}
    {g' g'' : Nat → BitVec 64} {d d' : MachineData} (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J E) g' d)
    (hg : ∀ x, BaseG x → g'' x = g' x)
    (hE : ∀ P j, E P j g' →
      (∀ k (hk : k < P.edges.length), UsizeAt d.dmem (off P.addr (544 + 8 * k)) P.edges[k].addr.toNat) →
      E' P j g'') (hd : d'.dmem = d.dmem)
    (hdf : d'.df = d.df) : PSp rt S σ0 m0 f g tf tg true (CHLink J E') g'' d' := by
  obtain ⟨h130, p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, hlen, g111, hSI, hk1, hdf1, hs1, hO, hL, hJ1,
    hMK, hMV, hE0⟩ := hP
  have e103 : g'' 103 = g' 103 := hg 103 (by unfold BaseG SpG UpG; omega)
  have e130 : g'' 130 = g' 130 := hg 130 (by unfold BaseG SpG UpG; omega)
  refine psp_of hpre hS hU (fun j hj => hg j (.inl hj)) (by rw [hg 131 (by unfold BaseG SpG UpG; omega)]) h130
    ⟨g100, g101, g102, hK, hlen, g111, hSI⟩ (by rw [hd]; exact hk1) (by rw [hdf]; exact hdf1) (by rw [hd]; exact hs1)
    ?_
  show NodeAt d'.dmem ((g'' 103).toNat + 1) (otherPar cx i) (otherN (g'' 130) p i l) ∧ _
  rw [e103, e130, hd]
  exact ⟨hO, hL, hJ1, midKey_congr hMK hg, midV_congr hMV hg, hE _ _ hE0 (link_edge hL)⟩

/-- **The half in the relinks**: `insP` of it, its blocks apart and the world's, its edges in memory; the parent's
640 bytes the world's, its first word apart from the children. -/
theorem hlink_node (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat} {E : HFacts}
    {g' : Nat → BitVec 64} {d : MachineData} (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J E) g' d) :
    ∃ P j, E P j g' ∧ BlocksOk P.blocks ∧ Node.size P.edges = 640 ∧
      (∀ k (hk : k < P.edges.length), UsizeAt d.dmem (off P.addr (544 + 8 * k)) P.edges[k].addr.toNat) ∧
      (∀ k (hk : k < P.edges.length), Apart (g' 100) 8 P.edges[k].addr 544) ∧
      ∃ σ bl, WorldM rt σ0 m0 tf σ bl d ∧ KeptRel (rtRel σ0.own) m0.dmem d.dmem ∧ (∀ b ∈ P.blocks, b ∈ bl) ∧
        (g' 100, 640) ∈ bl ∧ NoWrap (g' 100) 640 := by
  obtain ⟨-, p, i, cx, l, kup, r, d1, hU, g100, -, -, -, hlen, -, -, hk1, hdf1, hs1, -, hL, -, -, -, hE0⟩ := hP
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, -, hnwp, -, hbl, hbo⟩ := psp_world hpre hS hU hk1 hdf1 hs1
  obtain ⟨hie, hel, -⟩ := up_head hU
  have he12 : p.edges.length = 12 := by omega
  have hi11 : i ≤ 11 := by omega
  obtain ⟨hPok, -, hPO, hPbl, -⟩ := half_parts hel hie hlen hbo (b := g' 130) (kup := kup) (r := r) (l := l)
  obtain ⟨hHa, -, hHe, hjL, -⟩ := half_shape hlen he12 hi11 (g' 130) l
  have hjE : halfIdx i < (halfN (g' 130) p i l).edges.length := by omega
  have hPsz := insP_size hjE l kup r
  have hw : ∀ x ∈ (insP (halfN (g' 130) p i l) (halfIdx i) l kup r).blocks, x ∈ bl := fun x hx =>
    (List.mem_append.mp (hPbl x (List.mem_append_left _ hx))).elim (hbl x) fun h => (List.mem_singleton.mp h) ▸ hbb
  rw [← g100] at hpb hnwp
  refine ⟨_, _, hE0, hPok, hPsz, link_edge hL, fun k hk => ?_, σ, bl, hWM, hk0, hw, hpb, hnwp⟩
  have hcb : ∀ t < 544, InRegions (insP (halfN (g' 130) p i l) (halfIdx i) l kup r).blocks
      ((insP (halfN (g' 130) p i l) (halfIdx i) l kup r).edges[k].addr + BitVec.ofNat 64 t) := fun t ht =>
    ⟨_, child_blk hk, Clone.inRange_add (by have := (Clone.size_le
      ((insP (halfN (g' 130) p i l) (halfIdx i) l kup r).edges[k]).edges).1; omega)⟩
  by_cases h5 : i ≤ 5
  · have hPa : (insP (halfN (g' 130) p i l) (halfIdx i) l kup r).addr = g' 100 := by
      rw [insP_addr, hHa, g100]; simp [h5]
    have := edges_child_apart hPok hPsz hk (o := 0) (n := 8) (by omega) (by decide)
    rwa [hPa, off_zero] at this
  · have hoth : otherN (g' 130) p i l = hL0 p i l := by simp only [otherN, h5, ite_false]
    have hosz : Node.size (hL0 p i l).edges = 640 := by
      obtain ⟨a, ks, es⟩ := p
      exact size_ne fun h0 => by
        have := congrArg List.length h0
        simp only [hL0, Node.edges, List.length_take, List.length_set, List.length_nil] at this he12
        omega
    refine apart_of_sep (Q := InRegions (otherN (g' 130) p i l).blocks) (by decide) (by decide) (fun t ht => ?_)
      fun t ht hq => hPO _ (hcb t ht) hq
    rw [hoth]
    refine ⟨_, own_blk _, ?_⟩
    rw [hosz, show (hL0 p i l).addr = p.addr from rfl, ← g100]
    exact Clone.inRange_add (by omega)

/-- **A relink loop's cut's regions, new**: each in a block of `insP` of the half or the parent's 640 bytes. -/
theorem hlink_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat} {E : HFacts}
    {g' : Nat → BitVec 64} {d : MachineData} (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J E) g' d) {B : Cut2}
    (hc : Std0 B = true) (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : g' 5 = reg m0 .rdi)
    (hgot : g' 18 = gotAddr "malloc" ∧ g' 19 = gotAddr "memcpy" ∧ g' 20 = gotAddr "free" ∧
      g' 21 = gotAddr "memmove")
    (hreg : ∀ P j, E P j g' → BlocksOk P.blocks → Node.size P.edges = 640 →
      (∀ k (hk : k < P.edges.length), Apart (g' 100) 8 P.edges[k].addr 544) →
      (∀ r, 6 ≤ r → ∀ b sz, (B.regions g')[r]? = some (b, sz) → r ∈ B.born ∧ 0 < sz ∧
        ∃ t ∈ P.blocks ++ [(g' 100, 640)], ∃ o, o + sz ≤ t.2 ∧ b = t.1 + BitVec.ofNat 64 o) ∧
      (∀ r r2, 6 ≤ r → 6 ≤ r2 → r ≠ r2 → ∀ b sz b2 sz2, (B.regions g')[r]? = some (b, sz) →
        (B.regions g')[r2]? = some (b2, sz2) → Apart b sz b2 sz2)) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) B g' 6 := by
  obtain ⟨P, j, hE, hbo, hsz, -, hap, σ, bl, hWM, hk0, hPbl, hpb, -⟩ := hlink_node hpre hS hP
  obtain ⟨h1, h2⟩ := hreg P j hE hbo hsz hap
  refine fresh_worldM_rw hpre hS hk0 hWM hc h17 h5 hgot (fun r hr b sz hb => ?_) h2
  obtain ⟨a1, a2, t, ht, o, ho, hb'⟩ := h1 r hr b sz hb
  refine ⟨a1, a2, t, ?_, o, ho, hb'⟩
  rcases List.mem_append.mp ht with ht | ht
  · exact hPbl t ht
  · rw [List.mem_singleton.mp ht]; exact hpb

/-- **A child of `insP` of the half**: its first 544 bytes do not wrap and are outer memory or the heap part. -/
theorem hlink_child (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat} {E : HFacts}
    {g' : Nat → BitVec 64} {d : MachineData} (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J E) g' d)
    {cA : BitVec 64} (hC : ∀ P j, E P j g' → ∃ k, ∃ h : k < P.edges.length, cA = P.edges[k].addr) :
    NoWrap cA 544 ∧ ∀ q, InRange cA 544 q → ∀ g'' : Nat → BitVec 64,
      Out 368 (xs0 m0 tf) σ0 S m0 q ∨ Hp σ0 m0 g'' q := by
  obtain ⟨P, j, hE, hbo, -, -, -, σ, bl, hWM, -, hPbl, -⟩ := hlink_node hpre hS hP
  obtain ⟨k, hk, rfl⟩ := hC P j hE
  have hb := child_blk hk
  have hsz := (Clone.size_le P.edges[k].edges).1
  have hnw : NoWrap _ _ := hbo.2 _ hb
  dsimp only at hnw
  refine ⟨by unfold NoWrap at hnw ⊢; omega, fun q hq g'' => worldM_out hWM ⟨_, hPbl _ hb, ?_⟩⟩
  unfold InRange at hq ⊢
  dsimp only
  omega

/-- **The middle key's capacity** below `2^63`. -/
theorem chlink_cap (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat} {E : HFacts}
    {g' : Nat → BitVec 64} {d : MachineData} (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J E) g' d) :
    (g' 137).toNat < 2 ^ 63 := by
  obtain ⟨-, p, i, cx, l, kup, r, d1, hU, -, -, -, -, hlen, -, -, -, -, -, -, -, -, ⟨hm, e137, -, -⟩, -, -⟩ := hP
  obtain ⟨hie, hel, -⟩ := up_head hU
  have hkb := up_midKey hpre hS hU hlen (g' 130)
  rw [(split_halves hlen (by omega) (by omega) l kup r (g' 130)).2.2, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hm, Option.getD_some] at hkb
  rw [e137, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hkb.2.1

/-- **The half with the key, its new edge and its length**: `insP` of it with its children from the new edge on
to relink (`J`). Memory changed on the stack and in the half's 640 bytes; the half's slots, the new edge `r` and the
length one more as the caller has them (`hH`). -/
theorem chalf_link (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {E E' : HFacts} {J : Nat}
    {g' g'' : Nat → BitVec 64} {d d' : MachineData}
    (hP : PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true true true true E) g' d) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = false) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ H j, E H j g' → ∀ q, R q → scratchRet m0 S q ∨ InRange H.addr 640 q)
    (hH : ∀ H j par kup, E H j g' → UpKey kup g' → HSide (S := S) (m0 := m0) d.dmem H j kup →
      HalfAt d.dmem H j par kup true true true true true →
      Gap d'.dmem H.addr H.keys j true true ∧ KeyAt d'.dmem H.addr j kup ∧ ValAt d'.dmem H.addr j kup ∧
        EGap d'.dmem H.addr H.edges (j + 1) true ∧ ParAt d'.dmem H.addr par ∧
        UsizeAt d'.dmem (off H.addr (552 + 8 * j)) (g' 102).toNat ∧
        WordAt d'.dmem (off H.addr 538) 2 (H.keys.length + 1))
    (hJ : ∀ H j, E H j g' → J = j + 1) (hg : ∀ x, BaseG x → g'' x = g' x)
    (hE : ∀ H j, E H j g' → H.keys.length ≤ 6 → ∀ P : Node, P.addr = H.addr →
      P.edges.length = H.keys.length + 2 → E' P j g'') :
    PSp rt S σ0 m0 f g tf tg true (CHLink J E') g'' d' := by
  obtain ⟨h130, p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, hlen, g111, hSI, hk1, hdf1, hs1, hO,
    ⟨d2, hH2, hr2, hk2, hs2⟩, hHA, hMK, hMV, hE0⟩ := hP
  obtain ⟨hside, hoff, hfr, hPok, hscrP⟩ := half_side hpre hS hU hlen hk1 hdf1 hs1 hHA.1
  obtain ⟨hgap, hkey, hval, hegap, hpar, hnew, hlenW⟩ := hH _ _ (halfPar cx i) kup hE0 hK hside hHA
  have hRs := hR _ _ hE0
  obtain ⟨hie, hel, -⟩ := up_head hU
  have he12 : p.edges.length = 12 := by omega
  have hi11 : i ≤ 11 := by omega
  obtain ⟨-, -, hHe, hjL, hHl⟩ := half_shape hlen he12 hi11 (g' 130) l
  have hH6 := half_len hlen he12 hi11 (g' 130) l
  have hJ' := hJ _ _ hE0
  have hE' := hE _ _ hE0 hH6 (insP (halfN (g' 130) p i l) (halfIdx i) l kup r) (insP_addr ..) (by
    obtain ⟨h1, h2⟩ := insP_len (i := halfIdx i) hHe (by omega) l kup r
    omega)
  have hO' : NodeAt d'.dmem ((g' 103).toNat + 1) (otherPar cx i) (otherN (g' 130) p i l) :=
    Clone.nodeAt_congr _ hO fun q hq => hs q fun hr => hoff q (hRs q hr) (not_not.mp hq)
  rw [g102] at hnew
  -- the half's link state
  have hL : LinkAt d'.dmem (g' 103).toNat (halfPar cx i) (insP (halfN (g' 130) p i l) (halfIdx i) l kup r)
      (halfIdx i + 1) := by
    generalize halfN (g' 130) p i l = H at hH2 hHe hjL hHl hH6 hPok hgap hkey hval hegap hpar hnew hlenW hs2 hscrP hRs
    generalize halfIdx i = j at hjL hHl hPok hgap hkey hval hegap hnew hscrP ⊢
    obtain ⟨a, ks, es⟩ := H
    simp only [Node.keys, Node.edges, Node.addr] at hHe hjL hHl hH6 hgap hkey hval hegap hpar hnew hlenW hs2 hRs
    have hset := set_of_get hHl
    refine link_init hHe (by omega) (by omega) (by rw [hset]; exact hH2) hr2 hPok (hs2.trans hs) (fun q hq => ?_)
      hgap ⟨hkey, hval⟩ (by rw [hset]; exact hegap) (by rw [show 544 + 8 * (j + 1) = 552 + 8 * j by omega]; exact hnew)
      hlenW hpar
    rcases hq with (h | h) | h
    · exact .inr (hscrP q h)
    · exact .inl h
    · rcases hRs q h with h' | h'
      · exact .inr (hscrP q h')
      · exact .inl h'
  have e103 : g'' 103 = g' 103 := hg 103 (by unfold BaseG SpG UpG; omega)
  have e130 : g'' 130 = g' 130 := hg 130 (by unfold BaseG SpG UpG; omega)
  refine psp_of hpre hS hU (fun j hj => hg j (.inl hj)) (by rw [hg 131 (by unfold BaseG SpG UpG; omega)]) h130
    ⟨g100, g101, g102, hK, hlen, g111, hSI⟩ (hk1.trans hk) hdf ((hs1.trans hs).mono fun q hq => ?_) ?_
  · rcases hq with h | h
    · rcases h with h | h | h | ⟨h, -⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · cases h
    · rcases hRs q h with h' | h'
      · exact .inl h'
      · exact .inr ((hfr q h').elim .inl fun h => .inr (.inl h))
  · show NodeAt d'.dmem ((g'' 103).toNat + 1) (otherPar cx i) (otherN (g'' 130) p i l) ∧ _
    rw [e103, e130, hJ']
    exact ⟨hO', hL, le_refl _, midKey_congr hMK hg, midV_congr hMV hg, hE'⟩

end

/-! ## The new edge -/

/-- The tests on the index `j` and the length `L` at `ui4`, the remainder's steps, the length word `L + 1`, the
end `L + 2`. -/
theorem ui4_arith : ∀ j ≤ 6, ∀ L ≤ 6, j ≤ L →
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 (j + 1)) (BinOp.apply .add .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 2)) =
      true ∧
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 (L - j)) (BitVec.ofNat 64 3) = decide (L - j < 3) ∧
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 L)
      (BitVec.ofNat 64 j)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 0) =
      decide ((L + 1 - j) % 4 = 0) ∧
    (BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 j))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3)).toNat = (L + 1 - j) % 4 ∧
    UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 1))) =
      BitVec.ofNat 64 (L + 1) ∧
    BinOp.apply .add .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 2) = BitVec.ofNat 64 (L + 2) := by
  decide +kernel

/-- `c + (p + 8 j)`: a slot of the edges. -/
theorem edge_off' (p : BitVec 64) (j c : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 c) (BinOp.apply .add .W64 p (BinOp.apply .mul .W64 (BitVec.ofNat 64 j)
      (BitVec.ofNat 64 8))) = off p (c + 8 * j) := by
  rw [add_eq, add_eq, mul_eq, off, ← BitVec.ofNat_mul, BitVec.ofNat_add]
  ac_rfl

/-- The edges' alias: `x + 8 y` the edges at `z` less 544. -/
theorem al_e544 {x y z : BitVec 64} (h : z = BinOp.apply .add .W64 (BinOp.apply .add .W64 x
    (BinOp.apply .mul .W64 y (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544)) :
    BinOp.apply .add .W64 x (BinOp.apply .mul .W64 y (BitVec.ofNat 64 8)) = z + BitVec.ofInt 64 (-544) := by
  rw [h, add_eq (BinOp.apply .add .W64 _ _), BitVec.add_assoc,
    show BitVec.ofNat 64 544 + BitVec.ofInt 64 (-544) = 0#64 by decide, BitVec.add_zero]

/-- The remainder's steps, `(L + 1 - j) & 3`. -/
abbrev remS : Sym := .bin .and .W32 (.bin .add .W32 (.bin .sub .W32 (.var 158) (.var 132)) (.lit 1)) (.lit 3)

/-- The half's edges from the new one. -/
abbrev s169 : Sym := .bin .add .W64 (.lit 552) (.bin .add .W64 (.var 152) (.bin .mul .W64 (.var 132) (.lit 8)))

/-- The ghosts `ui4 → uk0` sets: the end (125), the four edges (124). -/
abbrev σUk0 : List (Nat × Sym) :=
  [(125, .bin .add .W64 (.var 158) (.lit 2)), (158, remS),
    (124, .bin .add .W64 (.bin .add .W64 (.var 152) (.bin .mul .W64 (.var 150) (.lit 8))) (.lit 544))]

/-- The ghosts `ui4 → uj0` sets: the edges from the new one (169), the step (121), the end (125), the steps
(122), the edge (119). -/
abbrev σUj0 : List (Nat × Sym) :=
  [(169, s169), (121, .lit 0), (125, .bin .add .W64 (.var 158) (.lit 2)), (122, remS),
    (119, .bin .add .W64 s169 (.bin .mul .W64 (.lit 0) (.lit 8)))]

/-- The half's length word `L + 1`, as `ui4` writes it. -/
abbrev lenS1h : Sym := .un .trunc .W16 (.un .trunc .W32 (.bin .add .W64 (.var 158) (.lit 1)))

/-- The new edge and the length word `ui4`'s leaves write. -/
abbrev limU4 : List (Nat × Nat × Nat) := [(7, 0, 2), (6, 0, 8)]

sym_walk wUi4 := run code jt cuts ui4.i ui4.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The half's new edge and length** (`ui4`): on to the remainder's relinks (`uj0`) or the unrolled ones
(`uk0`); its other exits impossible. -/
theorem ui4_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ui4
      (PSp rt S σ0 m0 f g tf tg false (CHalf m0 S true true true true true EU4)) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uk0
        (PSp rt S σ0 m0 f g tf tg true (CHLink (g'' 150).toNat EQd)) g'' st' (rtRel σ0.own) ∧ μ .uk0 g'' < μ
            (.ui 4) g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uj0
        (PSp rt S σ0 m0 f g tf tg true (CHLink ((g'' 150).toNat + (g'' 121).toNat) EJ0)) g'' st' (rtRel σ0.own) ∧
        μ .uj0 g'' < μ (.ui 4) g')) st := by
  have hc : Std0 ui4 = true := by decide +kernel
  have hP := hA.p
  have hdf := psp_df hP
  obtain ⟨H, j, σ, bl, hE, hL6, hjL, hel, hWM, hk0, hHb, hnwH, -, -, -⟩ := chalf_world hpre hS hP
  obtain ⟨⟨h152, h132, -, h157, h158, h150⟩, h162, h163, -⟩ := id hE
  set a := H.addr with ha
  set L := H.keys.length with hLdef
  have hnw' := hnwH
  unfold NoWrap at hnw'
  have e132 : g' 132 = BitVec.ofNat 64 j := by rw [bv_nat (g' 132), h132]
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := ui4_arith j (by omega) L hL6 hjL
  set env := ui4.envAt k g' st.data with henv
  have r6 : env.regions[6]? = some (g' 162, 8) := rfl
  have r7 : env.regions[7]? = some (g' 163, 2) := rfl
  have t162 : (g' 162).toNat = a.toNat + (552 + 8 * j) := by rw [h162, off, toNat_add_ofNat _ _ (by omega)]
  have t163 : (g' 163).toNat = a.toNat + 538 := by rw [h163, off, toNat_add_ofNat _ _ (by omega)]
  -- a byte of regions 6 and 7: the half's
  have hin67 : ∀ (qq : Nat × Nat × Nat) (b' : BitVec 64) (sz : Nat) (q : BitVec 64),
      (qq.1 = 6 ∧ qq.2.2 ≤ 8) ∨ (qq.1 = 7 ∧ qq.2.2 ≤ 2) → env.regions[qq.1]? = some (b', sz) →
      b'.toNat + qq.2.1 ≤ q.toNat → q.toNat < b'.toNat + qq.2.2 →
      ∃ y < 640, ((538 ≤ y ∧ y < 540) ∨ (552 + 8 * j ≤ y ∧ y < 560 + 8 * j)) ∧ q = a + BitVec.ofNat 64 y := by
    intro qq b' sz q hq hb' h1 h2
    rcases hq with ⟨h6, hq2⟩ | ⟨h7, hq2⟩
    · rw [h6, r6, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [t162] at h1 h2
      exact ⟨q.toNat - a.toNat, by omega, by omega,
        BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)⟩
    · rw [h7, r7, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [t163] at h1 h2
      exact ⟨q.toNat - a.toNat, by omega, by omega,
        BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)⟩
  have hlim : ∀ q, InLim env limU4 q → ∃ y < 640, ((538 ≤ y ∧ y < 540) ∨ (552 + 8 * j ≤ y ∧ y < 560 + 8 * j)) ∧
      q = a + BitVec.ofNat 64 y := by
    intro q ⟨qq, hq, b', sz, hb', h1, h2⟩
    simp only [limU4, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hin67 _ b' sz q (.inr ⟨rfl, le_refl _⟩) hb' h1 h2
    · exact hin67 _ b' sz q (.inl ⟨rfl, le_refl _⟩) hb' h1 h2
  have hsplit : ∀ qq ∈ ui4.dirty ++ limU4, (qq.1 = 6 ∧ qq.2.2 ≤ 8) ∨ (qq.1 = 7 ∧ qq.2.2 ≤ 2) ∨
      qq ∈ ([(0, 0, 368), (5, 0, 24)] : List (Nat × Nat × Nat)) := by decide +kernel
  -- the half with its new edge and length, its children from the new one on to relink
  have hlink : ∀ {Sy : SState} {st' : MachineState}, Match env Sy st'.data → writesWithin Sy limU4 = true →
      (∀ t < 8, findWrite 6 (0 + t) Sy.mem = some (.var 102, t)) →
      (∀ t < 2, findWrite 7 (0 + t) Sy.mem = some (lenS1h, t)) →
      ∀ {E' : HFacts} {g'' : Nat → BitVec 64}, (∀ x, BaseG x → g'' x = g' x) →
      (∀ P : Node, P.addr = a → P.edges.length = L + 2 → E' P j g'') →
      PSp rt S σ0 m0 f g tf tg true (CHLink (j + 1) E') g'' st'.data := by
    intro Sy st' hm hw w6 w7 E' g'' hg hE'
    have hs : SameOutside st.data.dmem st'.data.dmem (InLim env limU4) := (hm.sameOutside_within hA.wf hw)
    have hnew : UsizeAt st'.data.dmem (off a (552 + 8 * j)) (g' 102).toNat := by
      have := usize_wrote hm r6 (o := 0) (by omega) w6
      rwa [h162, off_add, Nat.add_zero] at this
    have hlenW : WordAt st'.data.dmem (off a 538) 2 (L + 1) := by
      have := word16_wrote_sym hm r7 (o := 0) (by omega) (show L + 1 < 2 ^ 16 by omega) (v := lenS1h) (by
        show UnOp.apply .trunc .W16 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (g' 158) (BitVec.ofNat 64 1))) = _
        rw [h158, c4]) w7
      rwa [h163, off_add, Nat.add_zero] at this
    refine chalf_link hpre hS hP (hm.kept_ro hA.wf) ((df_leaf hm).trans hdf) hs (fun H' j' hE' q hq => ?_)
      (fun H' j' par kup hE' hK hside hHA => ?_) (fun H' j' hE' => ?_) hg fun H' j' hE' h6 P hPa hPe => ?_
    · obtain ⟨y, hy, -, rfl⟩ := hlim q hq
      exact .inr (by rw [← hE'.1.1, h152]; exact Clone.inRange_add hy)
    · obtain ⟨⟨e152', e132', -, -, e158', -⟩, -⟩ := hE'
      have ha' : H'.addr = a := e152'.symm.trans h152
      have hj : j' = j := by rw [← e132', h132]
      subst hj
      have hL' : H'.keys.length = L := by
        have := hside.1
        have e := congrArg BitVec.toNat (e158'.symm.trans h158)
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
      have hR : ∀ q, InLim env limU4 q → scratchRet m0 S q ∨ ∃ y < 640, ((538 ≤ y ∧ y < 540) ∨
          (552 + 8 * j' ≤ y ∧ y < 560 + 8 * j')) ∧ q = H'.addr + BitVec.ofNat 64 y := fun q hq =>
        .inr (by rw [ha']; exact hlim q hq)
      have h6 := hside.1
      obtain ⟨-, hparR, hkey, hval⟩ := half_rest (kh := true) (kv := true) hside hHA hs hR (fun y hy => by omega)
        (fun _ y hy => .inr (by omega)) (fun _ y hy => .inr (by omega))
      refine ⟨half_gap hside hHA.1 hs hR (fun y hy e he => .inr (by rw [slot_true_eq]; split <;> omega))
          (fun y hy e he => .inr (by rw [slot_true_eq]; split <;> omega)), hkey rfl, hval rfl,
        half_egap hside hHA.2.1 hs hR (fun y hy e he => by rw [slot_true_eq]; split <;> omega),
        hparR, by rw [ha']; exact hnew, by rw [ha', hL']; exact hlenW⟩
    · rw [← hE'.1.2.1, h132]
    · obtain ⟨⟨e152', e132', -, -, e158', -⟩, -⟩ := hE'
      have hj : j' = j := by rw [← e132', h132]
      subst hj
      have hL' : H'.keys.length = L := by
        have e := congrArg BitVec.toNat (e158'.symm.trans h158)
        rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e
      exact hE' P (hPa.trans (e152'.symm.trans h152)) (by omega)
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have hcov : ∀ {σ : List (Nat × Sym)} {B : Cut2} {D : MachineData},
      ([(0, 0, 368), (5, 0, 24)] : List (Nat × Nat × Nat)).all (covered σ [] ui4 B) = true →
      ∀ q, InLim env (ui4.dirty ++ limU4) q ∨ Hp σ0 m0 g' q →
        InLim (B.envAt k (gOf σ env) D) B.dirty q ∨ Hp σ0 m0 (gOf σ env) q ∨ Out 368 (xs0 m0 tf) σ0 S m0 q ∨
          Unm m0 q := by
    intro σ B D hall q hq
    rcases hq with ⟨qq, hq, b', sz, hb', h1, h2⟩ | h'
    · rcases hsplit qq hq with hq' | hq' | hq'
      · obtain ⟨y, hy, -, rfl⟩ := hin67 qq b' sz q (.inl hq') hb' h1 h2
        exact .inr ((worldM_out hWM ⟨_, hHb, Clone.inRange_add hy⟩ (g' := gOf σ env)).elim
          (fun h => .inr (.inl h)) .inl)
      · obtain ⟨y, hy, -, rfl⟩ := hin67 qq b' sz q (.inr hq') hb' h1 h2
        exact .inr ((worldM_out hWM ⟨_, hHb, Clone.inRange_add hy⟩ (g' := gOf σ env)).elim
          (fun h => .inr (.inl h)) .inl)
      · exact .inl (covered_all (σ := σ) (ex := []) (fun _ _ => rfl) hall ⟨qq, hq', b', sz, hb', h1, h2⟩)
    · exact .inr (.inl h')
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUi4
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_,
    fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨_, hcd, _⟩ => ?_,
    fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  -- the index past the length: impossible
  · exfalso
    have h : (!CmpOp.apply .ult .W32 (g' 150) (BinOp.apply .add .W64 (g' 158) (BitVec.ofNat 64 2))) = true := hcd.2.1
    rw [h150, h158, c0] at h
    exact Bool.false_ne_true h
  · exfalso
    have h : (!CmpOp.apply .ult .W32 (g' 150) (BinOp.apply .add .W64 (g' 158) (BitVec.ofNat 64 2))) = true :=
      hcd.2.2.1
    rw [h150, h158, c0] at h
    exact Bool.false_ne_true h
  · exfalso
    have h : (!CmpOp.apply .ult .W32 (g' 150) (BinOp.apply .add .W64 (g' 158) (BitVec.ofNat 64 2))) = true :=
      hcd.2.2.1
    rw [h150, h158, c0] at h
    exact Bool.false_ne_true h
  -- fewer than three children past the index and their count a multiple of four: impossible
  · exfalso
    have h1 : CmpOp.apply .ult .W32 (g' 157) (BitVec.ofNat 64 3) = true := hcd.2.1
    have h2 : CmpOp.apply .eq .W32 (remS.eval env) (BitVec.ofNat 64 0) = true := hcd.2.2.1
    rw [h157, c1] at h1
    rw [show remS.eval env = BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32 (g' 158) (g' 132))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3) from rfl, h158, e132, c2] at h2
    simp at h1 h2
    omega
  · exfalso
    have h1 : CmpOp.apply .ult .W32 (g' 157) (BitVec.ofNat 64 3) = true := hcd.2.2.1
    have h2 : CmpOp.apply .eq .W32 (remS.eval env) (BitVec.ofNat 64 0) = true := hcd.2.2.2.1
    rw [h157, c1] at h1
    rw [show remS.eval env = BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32 (g' 158) (g' 132))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3) from rfl, h158, e132, c2] at h2
    simp at h1 h2
    omega
  · exfalso
    have h1 : CmpOp.apply .ult .W32 (g' 157) (BitVec.ofNat 64 3) = true := hcd.2.2.1
    have h2 : CmpOp.apply .eq .W32 (remS.eval env) (BitVec.ofNat 64 0) = true := hcd.2.2.2.1
    rw [h157, c1] at h1
    rw [show remS.eval env = BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32 (g' 158) (g' 132))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3) from rfl, h158, e132, c2] at h2
    simp at h1 h2
    omega
  · -- four at a time
    have h1 : CmpOp.apply .ult .W32 (g' 157) (BitVec.ofNat 64 3) = false := hcd.1
    have h2 : CmpOp.apply .eq .W32 (remS.eval env) (BitVec.ofNat 64 0) = true := hcd.2.1
    rw [h157, c1] at h1
    rw [show remS.eval env = BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32 (g' 158) (g' 132))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3) from rfl, h158, e132, c2] at h2
    simp at h1 h2
    set gq := gOf σUk0 env with hgq
    have hg : ∀ x, x ≠ 125 → x ≠ 158 → x ≠ 124 → gq x = g' x := fun x h1 h2 h3 => by
      rw [hgq, gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have q150 : (gq 150).toNat = j + 1 := by rw [hg 150 (by decide) (by decide) (by decide), h150,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have q125 : gq 125 = BitVec.ofNat 64 (L + 2) := by
      show BinOp.apply .add .W64 (g' 158) (BitVec.ofNat 64 2) = _; rw [h158, c5]
    have q124' : gq 124 = BinOp.apply .add .W64 (BinOp.apply .add .W64 (gq 152) (BinOp.apply .mul .W64 (gq 150)
        (BitVec.ofNat 64 8))) (BitVec.ofNat 64 544) := by
      rw [hg 152 (by decide) (by decide) (by decide), hg 150 (by decide) (by decide) (by decide)]; rfl
    have q124 : gq 124 = off a (544 + 8 * (gq 150).toNat) := by
      rw [q124', hg 152 (by decide) (by decide) (by decide), hg 150 (by decide) (by decide) (by decide), h152, h150,
        edge_off, ← h150, q150.symm.trans (by rw [hg 150 (by decide) (by decide) (by decide)])]
    have hPk := hlink hm (by decide +kernel) (by decide +kernel) (by decide +kernel) (E' := EQd) (g'' := gq)
      (fun x hx => hg x (by unfold BaseG SpG UpG at hx; omega) (by unfold BaseG SpG UpG at hx; omega)
        (by unfold BaseG SpG UpG at hx; omega)) fun P hPa hPe =>
        ⟨⟨by rw [hg 152 (by decide) (by decide) (by decide), h152, hPa], by rw [q125, hPe], by omega, by omega⟩,
          by rw [q150]; omega, by rw [q150, hPe]; omega, by rw [q124, hPa]⟩
    rw [show j + 1 = (gq 150).toNat from q150.symm] at hPk
    refine .done _ (.inl ⟨gq, At2.nextOut hA hm hpc (B := uk0) (σ := σUk0) (p := 6) (lim := limU4)
      (by decide +kernel) ?_ ?_ (fun q hq => alignB_bd hpre hS (c := uk0) (by decide +kernel)
        ((hg 17 (by decide) (by decide) (by decide)).trans h17) q hq) (hcov (by decide +kernel)) hPk,
      mu_cl (x := 0) (y := 5 * upC (gq 150) + 4) rfl rfl rfl rfl rfl (by decide)
        (upC_lt _ _ _ (by decide) (by decide))⟩)
    · refine hlink_fresh hpre hS hPk (by decide +kernel) ((hg 17 (by decide) (by decide) (by decide)).trans h17)
        ((hg 5 (by decide) (by decide) (by decide)).trans h5)
        ⟨(hg 18 (by decide) (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide) (by decide)).trans h19,
          (hg 20 (by decide) (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide) (by decide)).trans h21⟩
        fun P j' hE' hbo hsz _ => ⟨fun r hr b' sz hb => ?_, fun r r2 hr hr2 hne b' sz b2 sz2 hb hb2 => ?_⟩
      · obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := uk0) (x := 124) (n0 := 32) rfl hr hb
        obtain ⟨⟨-, -, -, hP8⟩, h4, -, e124⟩ := hE'
        exact ⟨by decide, by decide, _, List.mem_append_left _ (own_blk P), 544 + 8 * (gq 150).toNat,
          by rw [hsz]; omega, e124⟩
      · obtain ⟨rfl, -, -⟩ := reg_one (B := uk0) (x := 124) (n0 := 32) rfl hr hb
        obtain ⟨rfl, -, -⟩ := reg_one (B := uk0) (x := 124) (n0 := 32) rfl hr2 hb2
        exact absurd rfl hne
    · intro q hq
      simp only [uk0, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact al_e544 q124'
  · -- the remainder first
    have h2 : CmpOp.apply .eq .W32 (remS.eval env) (BitVec.ofNat 64 0) = false := hcd.1
    rw [show remS.eval env = BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32 (g' 158) (g' 132))
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3) from rfl, h158, e132, c2] at h2
    simp at h2
    set gq := gOf σUj0 env with hgq
    have hg : ∀ x, x ∉ [169, 121, 125, 122, 119] → gq x = g' x := fun x hx => by
      rw [hgq, gOf, sv_of_not_mem _ (by simp at hx ⊢; omega)]; rfl
    have q150 : (gq 150).toNat = j + 1 := by rw [hg 150 (by decide), h150, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    have q121 : gq 121 = BitVec.ofNat 64 0 := rfl
    have q125 : gq 125 = BitVec.ofNat 64 (L + 2) := by
      show BinOp.apply .add .W64 (g' 158) (BitVec.ofNat 64 2) = _; rw [h158, c5]
    have q122 : (gq 122).toNat = (L + 1 - j) % 4 := by
      show (BinOp.apply .and .W32 (BinOp.apply .add .W32 (BinOp.apply .sub .W32 (g' 158) (g' 132))
        (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3)).toNat = _
      rw [h158, e132, c3]
    have q169 : gq 169 = off a (552 + 8 * j) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 552) (BinOp.apply .add .W64 (g' 152) (BinOp.apply .mul .W64 (g' 132)
        (BitVec.ofNat 64 8))) = _
      rw [h152, e132, edge_off']
    have q119 : gq 119 = off (gq 169) (8 * (gq 121).toNat) := by
      show BinOp.apply .add .W64 (gq 169) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 8)) = _
      rw [q121, add_eq, off]
      rfl
    have q157 : (gq 157).toNat = L - j := by rw [hg 157 (by decide), h157, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
    have hPj := hlink hm (by decide +kernel) (by decide +kernel) (by decide +kernel) (E' := EJ0) (g'' := gq)
      (fun x hx => hg x (by unfold BaseG SpG UpG at hx; simp; omega)) fun P hPa hPe =>
        ⟨⟨⟨by rw [hg 152 (by decide), h152, hPa], by rw [q125, hPe], by omega, by omega⟩, q150, by rw [q169, hPa],
          by rw [q121, q122]; simp; omega, by rw [q122, hPe]; omega, by rw [q157, hPe]; omega⟩, q119⟩
    rw [show j + 1 = (gq 150).toNat + (gq 121).toNat by rw [q150, q121]; rfl] at hPj
    refine .done _ (.inr ⟨gq, At2.nextOut hA hm hpc (B := uj0) (σ := σUj0) (p := 6) (lim := limU4)
      (by decide +kernel) ?_ ?_ (fun q hq => alignB_bd hpre hS (c := uj0) (by decide +kernel)
        ((hg 17 (by decide)).trans h17) q hq) (hcov (by decide +kernel)) hPj,
      mu_cl (x := 0) (y := 2 * upC (gq 121) + 1) rfl rfl rfl rfl rfl (by decide)
        (upC_lt _ _ _ (by decide) (by decide))⟩)
    · refine hlink_fresh hpre hS hPj (by decide +kernel) ((hg 17 (by decide)).trans h17)
        ((hg 5 (by decide)).trans h5)
        ⟨(hg 18 (by decide)).trans h18, (hg 19 (by decide)).trans h19, (hg 20 (by decide)).trans h20,
          (hg 21 (by decide)).trans h21⟩
        fun P j' hE' hbo hsz _ => ⟨fun r hr b' sz hb => ?_, fun r r2 hr hr2 hne b' sz b2 sz2 hb hb2 => ?_⟩
      · obtain ⟨rfl, rfl, rfl⟩ := reg_one (B := uj0) (x := 119) (n0 := 8) rfl hr hb
        obtain ⟨⟨⟨e152', -, hj2, hP8⟩, e150', e169', -⟩, e119'⟩ := hE'
        refine ⟨by decide, by decide, _, List.mem_append_left _ (own_blk P), 552 + 8 * j' + 8 * (gq 121).toNat,
          by rw [hsz, q121, BitVec.toNat_ofNat]; omega, ?_⟩
        rw [e119', e169', off_add]
      · obtain ⟨rfl, -, -⟩ := reg_one (B := uj0) (x := 119) (n0 := 8) rfl hr hb
        obtain ⟨rfl, -, -⟩ := reg_one (B := uj0) (x := 119) (n0 := 8) rfl hr2 hb2
        exact absurd rfl hne
    · intro q hq
      simp only [uj0, mkA, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      show BinOp.apply .add .W64 (gq 169) (BinOp.apply .mul .W64 (gq 121) (BitVec.ofNat 64 8)) =
        gq 119 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rfl

end

/-! ## The exits -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

omit [Host] in
/-- `insP`'s child `i` is the child put there. -/
theorem insP_child {p : Node} {i : Nat} (hi : i < p.edges.length) (l : Node) (kup : KV) (r : Node) :
    ∃ h : i < (insP p i l kup r).edges.length, (insP p i l kup r).edges[i] = l := by
  obtain ⟨a, ks, es⟩ := p
  simp only [Node.edges] at hi
  have hl : i < ((es.set i l).insertIdx (i + 1) r).length := by
    rw [List.length_insertIdx_of_le_length (by simp; omega)]; simp; omega
  refine ⟨hl, ?_⟩
  show ((es.set i l).insertIdx (i + 1) r)[i] = l
  rw [List.getElem_insertIdx_of_lt (by omega), List.getElem_set_self]

/-- **`u`'s regions, new**, in the climb below a parent: the parent's 640 bytes, the child's index word. -/
theorem u_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {hl : Nat} {p : Node} {i : Nat}
    {cx : Path} {l : Node} {kup : KV} {r : Node} {gB : Nat → BitVec 64} {d : MachineData}
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [] gB d) (h100 : gB 100 = p.addr)
    (h165 : gB 165 = off l.addr 536) (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove") :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) u gB 6 := by
  obtain ⟨σ, bl, hWM, hk0, hbo, hPbl, -⟩ := up_insP hpre hU
  obtain ⟨hie, -, -⟩ := up_head hU
  obtain ⟨hl', hlc⟩ := insP_child hie l kup r
  have hsz := insP_size hie l kup r
  have hlb : (l.addr, Node.size l.edges) ∈ (insP p i l kup r).blocks := by
    have := child_blk hl'
    rwa [hlc] at this
  have hap : Apart p.addr 640 l.addr (Node.size l.edges) := by
    have := own_child_apart (a := p.addr) (ks := (insP p i l kup r).keys) (es := (insP p i l kup r).edges) hbo hl'
    rwa [show Node.size (insP p i l kup r).edges = 640 from hsz, hlc] at this
  have hs544 := (Clone.size_le l.edges).1
  have hnwp : NoWrap p.addr 640 := by
    have := hbo.2 _ (own_blk (insP p i l kup r)); rwa [hsz] at this
  have hnwl : NoWrap l.addr (Node.size l.edges) := hbo.2 _ hlb
  have hpb : (p.addr, 640) ∈ bl := by have := hPbl _ (own_blk (insP p i l kup r)); rwa [hsz] at this
  refine fresh_parts hpre hS hk0 hWM (by decide +kernel) (L := [(100, 640), (165, 2)]) rfl (by decide) h17 h5 hgot
    ?_ ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨by decide, _, hpb, 0, by dsimp only; omega, by rw [h100]; exact (BitVec.add_zero _).symm⟩
    · exact ⟨by decide, _, hPbl _ hlb, 536, by dsimp only; omega, h165⟩
  · refine .cons ?_ (.cons (fun _ h => by simp at h) .nil)
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show Apart (gB 100) 640 (gB 165) 2
    rw [h100, h165, ← off_zero p.addr]
    exact apart_sub hnwp hnwl hap (by omega) (by omega) (by decide) (by decide)

/-- **The half's relinks done, the climb one level up** (`u`): the parent's parent link `x`, nonzero. -/
theorem hlink_up (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat} {E : HFacts}
    {g' gN : Nat → BitVec 64} {d : MachineData} (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J E) g' d)
    (hJ : ∀ P j, E P j g' → J = P.edges.length) (hg : ∀ x, UpG x → gN x = g' x) {x : BitVec 64}
    (hld : ∀ v, UsizeAt d.dmem (g' 100) v → x = BitVec.ofNat 64 v) (hx : x ≠ 0) (h100 : gN 100 = x)
    (h101 : gN 101 = g' 100) (h102 : gN 102 = g' 130)
    (h103 : gN 103 = BinOp.apply .add .W64 (g' 103) (BitVec.ofNat 64 1)) (h104 : gN 104 = g' 137)
    (h105 : gN 105 = g' 134) (h106 : gN 106 = g' 140) (h107 : gN 107 = g' 159) (h108 : gN 108 = g' 160)
    (h109 : gN 109 = g' 161) (h165 : gN 165 = off (g' 100) 536) (h17 : gN 17 = rspOf m0 - BitVec.ofNat 64 368)
    (h5 : gN 5 = reg m0 .rdi)
    (hgot : gN 18 = gotAddr "malloc" ∧ gN 19 = gotAddr "memcpy" ∧ gN 20 = gotAddr "free" ∧
      gN 21 = gotAddr "memmove") :
    PU rt S σ0 m0 f g tf tg gN d ∧ (gN 103).toNat = (g' 103).toNat + 1 ∧
      Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) u gN 6 := by
  obtain ⟨p, i, cx, l, kup, r, hUp, hLa, hRa, ⟨hm, hkey⟩, ⟨hm2, e137, e134, e140⟩, ⟨hm3, hv⟩, hlt, hpar⟩ :=
    hlink_done hpre hS hP hJ hg
  have t103 : (gN 103).toNat = (g' 103).toNat + 1 := by
    rw [h103, add_eq, toNat_add_ofNat _ _ hlt]
  rcases hpar with ⟨-, hz⟩ | ⟨pp, ii, cx', rfl, hu, hne⟩
  · exact absurd (hld 0 hz) hx
  have g100 : gN 100 = pp.addr := by rw [h100, hld _ hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have g165 : gN 165 = off (splitLeft p i l kup r).addr 536 := by rw [h165, hLa]
  rw [← t103] at hUp
  refine ⟨⟨pp, ii, cx', _, _, _, hUp, g100, h101.trans hLa.symm, h102.trans hRa.symm, g165.trans (by rw [h101, hLa]),
    ?_⟩, t103, u_fresh hpre hS hUp g100 g165 h17 h5 hgot⟩
  rw [hkey]
  refine ⟨by rw [h104, e137], by rw [h105, e134], by rw [h106, e140], ?_⟩
  rw [h107, h108, h109]; exact hv

/-- **The half's relinks done at the root**: on to the new root (`rp0`), the parent's parent link `x` zero. -/
theorem hlink_root (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {J : Nat} {E : HFacts}
    {g' gN : Nat → BitVec 64} {d : MachineData} (hP : PSp rt S σ0 m0 f g tf tg true (CHLink J E) g' d)
    (hJ : ∀ P j, E P j g' → J = P.edges.length) (hg : ∀ x, UpG x → gN x = g' x) {x : BitVec 64}
    (hld : ∀ v, UsizeAt d.dmem (g' 100) v → x = BitVec.ofNat 64 v) (hx : x = 0)
    (h170 : gN 170 = BinOp.apply .add .W64 (g' 103) (BitVec.ofNat 64 1)) (h174 : gN 174 = g' 130)
    (h171 : gN 171 = g' 134) (h172 : gN 172 = g' 140) (h173 : gN 173 = g' 137) (h107 : gN 107 = g' 159)
    (h108 : gN 108 = g' 160) (h109 : gN 109 = g' 161) :
    PR rt S σ0 m0 f g tf tg gN d := by
  obtain ⟨p, i, cx, l, kup, r, hUp, hLa, hRa, ⟨hm, hkey⟩, ⟨hm2, e137, e134, e140⟩, ⟨hm3, hv⟩, hlt, hpar⟩ :=
    hlink_done hpre hS hP hJ hg
  have t170 : (gN 170).toNat = (g' 103).toNat + 1 := by
    rw [h170, add_eq, toNat_add_ofNat _ _ hlt]
  rcases hpar with ⟨rfl, -⟩ | ⟨pp, ii, cx', -, hu, hne⟩
  · rw [← t170] at hUp
    refine ⟨_, _, _, hUp, h174.trans hRa.symm, ?_⟩
    rw [hkey]
    exact ⟨by rw [h171, e134], by rw [h172, e140], by rw [h173, e137], by rw [h107, h108, h109]; exact hv⟩
  · exfalso
    have := (hld _ hu).symm.trans hx
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    exact hne this

/-- **A leaf's relink of the half's child `J`** (region `r` at `cA`): its parent link (the half, 152; `J`) and the
frame words written. -/
theorem hlink_leaf (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {k : Nat} {A : Cut2}
    {J : Nat} {E E' : HFacts} {g' gN : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A
      (PSp rt S σ0 m0 f g tf tg true (CHLink J E)) g' st (rtRel σ0.own)) (hc : Std0 A = true)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g' st.data) Sy st'.data)
    {fr : List (Nat × Nat × Nat)} (hfr : fr.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true) {r : Nat}
    {cA : BitVec 64} (hb : (A.envAt k g' st.data).regions[r]? = some (cA, 544))
    (hC : ∀ P j, E P j g' → ∃ h : J < P.edges.length, cA = P.edges[J].addr)
    (hw : writesWithin Sy (fr ++ [(r, 536, 538), (r, 0, 8)]) = true)
    (h152 : ∀ P j, E P j g' → g' 152 = P.addr) {x : Sym} (hx : x.eval (A.envAt k g' st.data) = BitVec.ofNat 64 J)
    (hJ : J < 2 ^ 16) (w0 : ∀ t < 8, findWrite r (0 + t) Sy.mem = some (.var 152, t))
    (w536 : ∀ t < 2, findWrite r (536 + t) Sy.mem = some (x, t)) (hg : ∀ x, BaseG x → gN x = g' x)
    (hE' : ∀ P j, E P j g' →
      (∀ k (hk : k < P.edges.length), UsizeAt st.data.dmem (off P.addr (544 + 8 * k)) P.edges[k].addr.toNat) →
      E' P j gN) :
    PSp rt S σ0 m0 f g tf tg true (CHLink (J + 1) E') gN st'.data := by
  have hP := hlink_same hpre hS hA.p (E' := fun P j g => E P j g ∧
    ∀ k (hk : k < P.edges.length), UsizeAt st.data.dmem (off P.addr (544 + 8 * k)) P.edges[k].addr.toNat)
    (fun _ _ => rfl) (fun P j h he => ⟨h, he⟩) rfl rfl
  have hC0 := ctx hpre hS
  obtain ⟨hnw, -⟩ := hlink_child hpre hS hP fun P j hE => ⟨J, hC P j hE.1⟩
  have hs := leaf_link hA hc hS hC0 hm hfr hb hnw hw
  obtain ⟨hpw, hjw⟩ := relink_leaf hm hb hJ hx w0 w536
  have hdf : st.data.df = false := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hP; exact h
  exact hlink_relink hpre hS hP (fun P j hE => hC P j hE.1) (hm.kept_ro hA.wf) ((df_leaf hm).trans hdf) hs
    (fun q hq => hq) (fun P j hE => by rw [← h152 P j hE.1]; exact hpw) hjw hg fun P j hE => hE' P j hE.1 hE.2

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
