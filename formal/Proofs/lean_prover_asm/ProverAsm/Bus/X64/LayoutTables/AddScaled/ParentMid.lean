module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentCopy

/-!
# `Form::add_scaled`: the full parent cut to its left half

Once the keys and values past the middle are copied, the code writes the parent's length `mid` (`us5`): the
parent is its left part `hL0` (`nodeAt_cut`), its children past the middle still in memory below it; the new
node holds the keys past the middle (`gap_copied`); the middle's value is read. A failed check panics (`us6`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq load_usize)
open ProverAsm.Bus.X64.LayoutTables.Clone (BlocksOk)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-- A node's keys at their slots, as `NodeAt` has them at any height. -/
theorem gap_node {d : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64} {ks : List KV}
    {es : List Node} (hn : NodeAt d h par (.mk a ks es)) (i : Nat) : Gap d a ks i false false := by
  rw [NodeAt.eq_def] at hn
  intro j hj
  simp only [slot, Bool.false_and]
  exact hn.2.2.2.1 j hj

/-- A byte of a key's words, of the keys at their slots, is in the keys' blocks. -/
theorem bufs_rest {d : DataMem} {a : BitVec 64} {ks : List KV} {i : Nat} (hg : Gap d a ks i false false)
    (es : List Node) {q : BitVec 64} (h : InBufs ks q) :
    InRegions (ks.flatMap (·.1.block 8) ++ (es.map Node.blocks).flatten) q := by
  obtain ⟨j, hj, hr⟩ := h
  have hk := (hg j hj).1
  rw [slot_false] at hk
  have hcap : ks[j].2.1.length ≤ ks[j].1.cap := hk.1.2.2.2.1
  refine ⟨(ks[j].1.ptr, 8 * ks[j].1.cap), List.mem_append_left _ (List.mem_flatMap.mpr ⟨ks[j], List.getElem_mem hj,
    ?_⟩), by unfold InRange at hr ⊢; dsimp only; omega⟩
  have : 0 < ks[j].2.1.length := by unfold InRange at hr; omega
  simp [Buf.block, show ks[j].1.cap ≠ 0 by omega]

/-- **A node cut to its first `m` keys**: its length word written `m`, memory otherwise changed off its blocks;
its children past `m` still in memory below it. -/
theorem nodeAt_cut {d d' : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {a : BitVec 64} {ks : List KV}
    {es : List Node} (hn : NodeAt d (h + 1) par (.mk a ks es)) (hbo : BlocksOk (Node.mk a ks es).blocks)
    {R : BitVec 64 → Prop} (hs : SameOutside d d' R)
    (hR : ∀ q, R q → InRange (off a 538) 2 q ∨ ¬InRegions (Node.mk a ks es).blocks q) {m : Nat}
    (hm : m ≤ ks.length) (hw : WordAt d' (off a 538) 2 m) :
    NodeAt d' (h + 1) par (.mk a (ks.take m) (es.take (m + 1))) ∧
      ∀ j (hj : j < es.length), m + 1 ≤ j →
        UsizeAt d' (off a (544 + 8 * j)) es[j].addr.toNat ∧ NodeAt d' h (some (a, j)) es[j] := by
  have hpar := nodeAt_par hn
  rw [NodeAt.eq_def] at hn
  obtain ⟨hl, -, -, hkv, -, hpos⟩ := hn
  obtain ⟨hel, hes⟩ := hpos (by omega)
  have hsz : Node.size es = 640 := size_ne fun h0 => by rw [h0] at hel; simp at hel
  have hnw : NoWrap a 640 := by
    have := hbo.2 _ (own_blk (Node.mk a ks es))
    dsimp only [Node.addr, Node.edges] at this
    rwa [hsz] at this
  have hnw' := hnw
  unfold NoWrap at hnw'
  -- a byte of the node off its length word is kept, and so is a byte of its keys' buffers and children
  have hown : ∀ x < 640, (x < 538 ∨ 540 ≤ x) → ¬R (a + BitVec.ofNat 64 x) := fun x hx hx' hr =>
    (hR _ hr).elim (fun h' => by
        rw [inRange_off_iff hnw (by omega) (by omega), toNat_add_ofNat _ _ (by omega)] at h'
        omega)
      fun h' => h' (Clone.inRegions_node (by rw [hsz]; omega))
  have hrest : ∀ q, InRegions (ks.flatMap (·.1.block 8) ++ (es.map Node.blocks).flatten) q → ¬R q :=
    fun q hq hr => (hR q hr).elim
      (fun h' => Clone.rest_not_node hbo hq (by
        rw [hsz]; exact Clone.inRange_sub (o := 538) (n := 640) h' (by omega) (by decide)))
      fun h' => h' (Clone.rest_in_blocks hq)
  have hoff : ∀ o t, o + t < 640 → (o + t < 538 ∨ 540 ≤ o + t) → ¬R (off a o + BitVec.ofNat 64 t) :=
    fun o t h h' hr => by rw [off, addr_add] at hr; exact hown _ h h' hr
  have hchild : ∀ j (hj : j < es.length) q' H, NodeAt d H q' es[j] → NodeAt d' H q' es[j] := fun j hj q' H hc =>
    Clone.nodeAt_congr _ hc fun q hq => hs q fun hr => hrest q (Clone.child_in_rest hj (not_not.mp hq)) hr
  have hedge : ∀ j (hj : j < es.length), UsizeAt d' (off a (544 + 8 * j)) es[j].addr.toNat := fun j hj =>
    Clone.usizeAt_congr hs (hes j hj).1 fun t ht => hoff _ _ (by omega) (.inr (by omega))
  have hkl : (ks.take m).length = m := by rw [List.length_take]; omega
  refine ⟨?_, fun j hj _ => ⟨hedge j hj, hchild j hj _ _ (hes j hj).2⟩⟩
  rw [NodeAt.eq_def]
  refine ⟨by omega, by rw [hkl]; exact hw, ?_, fun i hi => ?_, fun h0 => absurd h0 (by omega),
    fun _ => ⟨by rw [List.length_take, hkl]; omega, fun j hj => ?_⟩⟩
  · have := parAt_congr hpar hs (fun t ht => hown t (by omega) (.inl (by omega)))
      (fun t ht => hoff _ _ (by omega) (.inl (by omega)))
    cases par with
    | none => exact this
    | some q => exact this
  · rw [hkl] at hi
    have hi' : i < ks.length := by omega
    rw [List.getElem_take]
    obtain ⟨hk, hv⟩ := hkv i hi'
    have hcap : ks[i].2.1.length ≤ ks[i].1.cap := hk.1.2.2.2.1
    exact ⟨Clone.usizesAt_congr hs hk (fun t ht => hoff _ _ (by omega) (.inl (by omega)))
      fun u hu hr => hrest _ (Clone.key_in_rest hi' (by omega)) hr,
      Clone.esAt_congr hs hv fun t ht => hoff _ _ (by omega) (.inl (by omega))⟩
  · rw [List.length_take] at hj
    have hj' : j < es.length := by omega
    rw [List.getElem_take]
    exact ⟨hedge j hj', hchild j hj' _ _ (hes j hj').2⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64}

/-- **The parent with `l` at its edge**: its blocks apart. -/
theorem setEdge_ok (hpre : AddScaledPre rt S σ0 f g tf tg m0) {hl : Nat} {p : Node} {i : Nat} {cx : Path}
    {l : Node} {kup : KV} {r : Node} {b : BitVec 64} {d : MachineData}
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [(b, 640)] g' d) : BlocksOk (p.setEdge i l).blocks := by
  obtain ⟨σ, bl, hWM, hk0, hbo, hbl, -⟩ := up_insP_ws hpre hU
  obtain ⟨hie, hel, -⟩ := up_head hU
  have hP := insP_parts hel hie l kup r
  refine ⟨?_, fun x hx => hbo.2 x (List.mem_append_left _ (hP.mem_iff.mpr (List.mem_append_left _ hx)))⟩
  exact (List.pairwise_append.mp ((hP.pairwise_iff fun h => apart_symm h).mp (List.pairwise_append.mp hbo.1).1)).1

end

/-- The middle's value (143 to 145). -/
abbrev MidVal (p : Node) (i : Nat) (g' : Nat → BitVec 64) : Prop :=
  ∃ h : midOld i < p.keys.length, Limbs p.keys[midOld i].2.2 (g' 143) (g' 144) (g' 145)

/-- `us6`, `us7`: the parent its left part `hL0`, its edges past the middle in memory with their children; the new
node's header and its keys past the middle; the middle key and value; the new node's length (141) and plus one
(142). -/
abbrev CMid : SpC := fun p i cx l _ _ g' d =>
  NodeAt d ((g' 103).toNat + 1) (parOf cx) (hL0 p i l) ∧
    (∀ j (hj : j < (p.setEdge i l).edges.length), midOld i + 1 ≤ j →
      UsizeAt d (off p.addr (544 + 8 * j)) (p.setEdge i l).edges[j].addr.toNat ∧
      NodeAt d (g' 103).toNat (some (p.addr, j)) (p.setEdge i l).edges[j]) ∧
    UsizeAt d (g' 130) 0 ∧ WordAt d (off (g' 130) 538) 2 (10 - midOld i) ∧
    Gap d (g' 130) (p.keys.drop (midOld i + 1)) 0 false false ∧ MidKey p i g' ∧ MidVal p i g' ∧
    (g' 141).toNat = 10 - midOld i ∧ (g' 142).toNat = 11 - midOld i

/-- The ghosts `us5 → us6` sets: the new node's length (141) and plus one (142), the middle's value. -/
abbrev σUs6 : List (Nat × Sym) :=
  [(141, .un (.zext .W16) .W32 (.load 7 538 2)), (142, .bin .add .W64 (.un (.zext .W16) .W32 (.load 7 538 2)) (.lit 1)),
    (143, .loadx 6 272 (.var 138) 8), (144, .loadx 6 280 (.var 138) 8), (145, .loadx 6 288 (.var 138) 8)]

/-- The frame words `us5 → us6` writes: the middle's value. -/
abbrev limUs5 : List (Nat × Nat × Nat) := [(0, 192, 200), (0, 184, 192), (0, 200, 208)]

/-- The new node's length `10 - mid` and plus one as the code reads them; the parent's length `mid`. -/
theorem mid_len : ∀ j < 7,
    (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 (10 - j))).toNat = 10 - j ∧
    (BinOp.apply .add .W64 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 (10 - j))) (BitVec.ofNat 64 1)).toNat =
      11 - j ∧ UnOp.apply .trunc .W16 (BitVec.ofNat 64 j) = BitVec.ofNat 64 j := by
  decide +kernel

sym_walk wUs5 := run code jt cuts us5.i us5.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The parent cut to its left part** (`us5`): its length `mid`, the middle's value read, on to `us6`; a failed
length check panics. -/
theorem us5_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us5
      (PSp rt S σ0 m0 f g tf tg false (CCopy true)) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0)
      (Hp σ0 m0) us6 (PSp rt S σ0 m0 f g tf tg false CMid) g'' st' (rtRel σ0.own) ∧ μ (.us 6) g'' < μ (.us 5) g') st :=
          by
  have hC := ctx hpre hS
  have hc : Std0 us5 = true := by decide +kernel
  obtain ⟨h130, ⟨a, ks, es⟩, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, hlen, g111, hSI, hk, hdf, hs0, hn, hu0,
    hw538, hcp8, hcp272, g138, g139, hmk, g137, g134, g140⟩ := hA.p
  have hcp272 := hcp272 rfl
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, -, -⟩ := psp_world hpre hS hU hk hdf hs0
  replace hlen : ks.length = 11 := hlen
  set mid := midOld i with hmid
  have hmb := midOld_bounds i
  have g133 : (g' 133).toNat = mid := hSI.1
  obtain ⟨-, hel, -⟩ := up_head hU
  replace hel : es.length = 12 := by have : es.length = ks.length + 1 := hel; omega
  have hsz12 : Node.size (es.set i l) = 640 := size_ne fun h0 => by
    have := congrArg List.length h0
    rw [List.length_set] at this
    simp only [List.length_nil] at this
    omega
  set b := g' 130 with hb_def
  set env := us5.envAt k g' st.data with henv
  have e6 : env.regions[6]? = some (g' 100, 640) := rfl
  have e7 : env.regions[7]? = some (g' 130, 640) := rfl
  have hb6 : env.base 6 = a := (Env.base_eq e6).trans g100
  have hb7 : env.base 7 = b := Env.base_eq e7
  have hn' : NodeAt st.data.dmem ((g' 103).toNat + 1) (parOf cx) (.mk a ks (es.set i l)) := hn
  have hbo : BlocksOk (Node.mk a ks (es.set i l)).blocks := setEdge_ok hpre hU
  have hoff := split_off hpre hS hU
  have hgp := gap_node hn' 0
  have hbR := gap_copied hlen (by omega) hgp (by unfold NoWrap at hnwb ⊢; omega) hcp8 hcp272 0
  obtain ⟨hml, hmv, hmc⟩ := mid_len mid (by omega)
  -- the new node's length and the middle's value
  have hl7 : env.load 7 538 2 = BitVec.ofNat 64 (10 - mid) :=
    ProverAsm.Bus.X64.LayoutOf.DyingNext.load_word (by decide) (by rw [hb7]; exact hw538) (by omega)
  have hvm := (hgp mid hmk).2
  rw [slot_false] at hvm
  unfold ValAt at hvm
  have hlimb : ∀ j : Fin 3, env.load 6 (272 + 8 * j.val + (g' 138).toNat) 8 =
      BitVec.ofNat 64 (ks[mid].2.2.limb j).lane.toNat := fun j => by
    refine load_usize ?_
    rw [hb6, g138, show 272 + 8 * j.val + 24 * mid = 272 + 24 * mid + 8 * j.val by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc]
    exact esAt_limb hvm j
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUs5 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
    fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  -- the leaf writes the frame and the parent's length word
  have hs : SameOutside st.data.dmem st'.data.dmem (fun q => scratchRet m0 S q ∨ InRange (off a 538) 2 q) :=
    fun q hq => hm.sameOutside_within hA.wf (lim := limUs5 ++ [(6, 538, 540)]) (by decide +kernel) q fun hR => hq (by
      rcases inLim_append.mp hR with h | ⟨q', hq', b', sz', hb', h1, h2⟩
      · have hf := frame_of_lim hA (rs0_of_std hc) hS hC (by decide +kernel) h
        exact .inl (frame_stack hC hf.1 hf.2)
      · simp only [List.mem_singleton] at hq'
        subst hq'
        rw [e6, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        dsimp only at h1 h2
        rw [g100] at h1 h2
        exact .inr ((inRange_off_iff hnwp (by omega) (by omega)).mpr ⟨h1, by omega⟩))
  have hk' : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hw' : WordAt st'.data.dmem (off a 538) 2 mid := by
    have := word16_wrote_sym hm e6 (o := 538) (by decide) (show mid < 2 ^ 16 by omega) (v := .un .trunc .W16 (.var 133))
      (by show UnOp.apply .trunc .W16 (g' 133) = _
          rw [show g' 133 = BitVec.ofNat 64 mid by rw [← g133, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
          exact hmc) (by decide +kernel)
    rwa [g100] at this
  have hR : ∀ q, scratchRet m0 S q ∨ InRange (off a 538) 2 q →
      InRange (off a 538) 2 q ∨ ¬InRegions (Node.mk a ks (es.set i l)).blocks q := fun q hq =>
    hq.elim (fun h => .inr fun h' => (hoff q (.inl h')).1 h) .inl
  obtain ⟨hL, hRe⟩ := nodeAt_cut hn' hbo hs hR (by omega) hw'
  -- the new node: off the parent's length word and the stack
  have hbsr : ∀ x < 640, ¬scratchRet m0 S (b + BitVec.ofNat 64 x) := fun x hx =>
    (worldM_byte hpre hS hk0 hWM (.inr ⟨_, hbb, Clone.inRange_add hx⟩)).2.2
  have hbx : ∀ x < 640, st'.data.dmem.get? (b + BitVec.ofNat 64 x) = st.data.dmem.get? (b + BitVec.ofNat 64 x) :=
    fun x hx => hs _ fun h => h.elim (hbsr x hx) fun h => not_inRange_of_apart hnwb hnwp (apart_symm hap) hx
      (Clone.inRange_sub (o := 538) (n := 640) h (by omega) (by decide))
  have hbR' : Gap st'.data.dmem b (ks.drop (mid + 1)) 0 false false := by
    refine gap_keep hbR (by rw [List.length_drop]; omega) hs fun q hq => ?_
    have hbuf : InBufs (ks.drop (mid + 1)) q → InRegions (Node.mk a ks (es.set i l)).blocks q := fun h =>
      Clone.rest_in_blocks (bufs_rest hgp _ (inBufs_drop h))
    rcases hq with h | h
    · refine ⟨fun h' => ?_, fun h' => (hoff q (.inl (hbuf h'))).1 h⟩
      obtain ⟨x, hx, rfl⟩ : ∃ x < 544, q = b + BitVec.ofNat 64 x := by
        obtain ⟨_, hb', x, hx, e⟩ := InRegions.cases (rs := [(b, 544)]) ⟨_, List.mem_singleton_self _, h'⟩
        rw [List.mem_singleton.mp hb'] at hx e; exact ⟨x, hx, e⟩
      exact hbsr x (by omega) h
    · have hp : InRange a 640 q := Clone.inRange_sub (o := 538) (n := 640) h (by omega) (by decide)
      refine ⟨fun h' => ?_, fun h' => Clone.rest_not_node hbo (bufs_rest hgp _ (inBufs_drop h'))
        (by rw [hsz12]; exact hp)⟩
      obtain ⟨x, hx, rfl⟩ : ∃ x < 640, q = a + BitVec.ofNat 64 x := by
        obtain ⟨_, hb', x, hx, e⟩ := InRegions.cases (rs := [(a, 640)]) ⟨_, List.mem_singleton_self _, hp⟩
        rw [List.mem_singleton.mp hb'] at hx e; exact ⟨x, hx, e⟩
      have h0 : InRange (b + BitVec.ofNat 64 0) 544 (a + BitVec.ofNat 64 x) := by simpa using h'
      exact not_inRange_of_apart (b := a) hnwp hnwb hap hx (Clone.inRange_sub (o := 0) (n := 640) h0 (by omega)
        (by decide))
  refine .done _ (.inr ⟨_, next_as hA hm hpc (B := us6) (σ := σUs6) (p := 8)
    (lim := limUs5 ++ [(6, 538, 540)]) (by decide +kernel) (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl))
    (fun q hq => by cases hq) ?_ ?_, mu_cl rfl rfl rfl rfl rfl (by decide) (by decide)⟩)
  · intro q hq
    simp only [us6, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show (BinOp.apply .add .W64 (UnOp.apply (.zext .W16) .W32 (env.load 7 538 2)) (BitVec.ofNat 64 1)).toNat < 13
    rw [hl7, hmv]; omega
  have hg : ∀ j, j ∉ [141, 142, 143, 144, 145] → gOf σUs6 env j = g' j := fun j hj => by
    rw [gOf, sv_of_not_mem _ (by simp at hj ⊢; omega)]; rfl
  refine psp_of hpre hS hU (fun j hj => hg j (by unfold SpG UpG at hj; simp; omega)) (by rw [hg 131 (by decide)])
    h130 ⟨g100, g101, g102, hK, hlen, g111, hSI⟩ (hk.trans hk') ((df_leaf hm).trans hdf)
    ((hs0.trans hs).mono fun q hq => ?_) ⟨?_, ?_, ?_, ?_, ?_, ⟨hmk, ?_, ?_, ?_⟩, ⟨hmk, ?_⟩, ?_, ?_⟩
  · rcases hq with h | h | h
    · exact h
    · exact .inl h
    · exact .inr (.inr (.inl (.inl (Clone.inRange_sub (o := 538) (n := 640) h (by omega) (by decide)))))
  · rw [hg 103 (by decide)]; exact hL
  · intro j hj hj'
    rw [hg 103 (by decide)]
    exact hRe j hj hj'
  · rw [hg 130 (by decide)]
    exact UsizeAt.of_eq hu0 fun t ht => hbx t (by omega)
  · rw [hg 130 (by decide)]
    exact WordAt.of_agree hw538 fun t ht => by rw [off, addr_add]; exact hbx _ (by omega)
  · rw [hg 130 (by decide)]; exact hbR'
  · rw [hg 137 (by decide)]; exact g137
  · rw [hg 134 (by decide)]; exact g134
  · rw [hg 140 (by decide)]; exact g140
  · show Limbs _ (env.load 6 (272 + (g' 138).toNat) 8) (env.load 6 (280 + (g' 138).toNat) 8)
      (env.load 6 (288 + (g' 138).toNat) 8)
    rw [show 280 + (g' 138).toNat = 272 + 8 * (1 : Fin 3).val + (g' 138).toNat by simp,
      show 288 + (g' 138).toNat = 272 + 8 * (2 : Fin 3).val + (g' 138).toNat by simp,
      show 272 + (g' 138).toNat = 272 + 8 * (0 : Fin 3).val + (g' 138).toNat by simp, hlimb, hlimb, hlimb]
    exact limbs_eq _
  · show (UnOp.apply (.zext .W16) .W32 (env.load 7 538 2)).toNat = _
    rw [hl7, hml]
  · show (BinOp.apply .add .W64 (UnOp.apply (.zext .W16) .W32 (env.load 7 538 2)) (BitVec.ofNat 64 1)).toNat = _
    rw [hl7, hmv]

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
