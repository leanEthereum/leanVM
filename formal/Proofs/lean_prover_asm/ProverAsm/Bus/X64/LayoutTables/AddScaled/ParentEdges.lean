module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentMid

/-!
# `Form::add_scaled`: the full parent's edges past the middle copied

The code checks the new node's length against the parent's (`us6`, a failed check panics), then copies the
parent's edges past the middle into the new node (`us7`, `memcpy`): the new node is the right part `hR0` but for
its children's links (`LinkAt` from `0`).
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

/-- The new node's relinks from child `J` on (`us8` from `0`): the parent its left part, the new node its right part
with its children from `J` on not relinked; the middle key and value, the new node's length (141); the loop's facts
`E`. -/
abbrev CNew (J : Nat) (E : Node → Nat → Node → (Nat → BitVec 64) → Prop) : SpC := fun p i cx l _ _ g' d =>
  NodeAt d ((g' 103).toNat + 1) (parOf cx) (hL0 p i l) ∧ LinkAt d (g' 103).toNat none (hR0 (g' 130) p i l) J ∧
    MidKey p i g' ∧ MidVal p i g' ∧ (g' 141).toNat = 10 - midOld i ∧
    (hR0 (g' 130) p i l).edges.length = 11 - midOld i ∧ E p i l g'

/-- A node's first keys and edges: their blocks the node's. -/
theorem blocks_take {a : BitVec 64} {ks : List KV} {es : List Node} {m n : Nat} (hes : es ≠ []) (hn : 1 ≤ n) :
    ∀ x ∈ (Node.mk a (ks.take m) (es.take n)).blocks, x ∈ (Node.mk a ks es).blocks := by
  have hne : es.take n ≠ [] := fun h0 => by
    have := congrArg List.length h0
    simp only [List.length_take, List.length_nil] at this
    have : 0 < es.length := List.length_pos_iff.mpr hes
    omega
  intro x hx
  rw [Clone.blocks_mk, size_ne hne] at hx
  rw [Clone.blocks_mk, size_ne hes]
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_flatten, List.mem_map] at hx ⊢
  rcases hx with (rfl | ⟨k, hk, hx⟩) | ⟨_, ⟨c, hc, rfl⟩, hx⟩
  · exact .inl (.inl rfl)
  · exact .inl (.inr ⟨k, List.mem_of_mem_take hk, hx⟩)
  · exact .inr ⟨_, ⟨c, List.mem_of_mem_take hc, rfl⟩, hx⟩

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **`PSp` in the same memory.** -/
theorem psp_same {half : Bool} {C : SpC} {g' : Nat → BitVec 64} {d d' : MachineData}
    (h : PSp rt S σ0 m0 f g tf tg half C g' d) (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) :
    PSp rt S σ0 m0 f g tf tg half C g' d' := by
  obtain ⟨h130, p, i, cx, l, kup, r, d1, hU, h1, h2, h3, h4, h5, h6, h7, hk, hdf1, hs, hC⟩ := h
  exact ⟨h130, p, i, cx, l, kup, r, d1, hU, h1, h2, h3, h4, h5, h6, h7, by rw [hd]; exact hk, by rw [hdf]; exact hdf1,
    by rw [hd]; exact hs, by rw [hd]; exact hC⟩

end

/-- The check `11 - mid = (10 - mid) + 1` as the code computes it, and the edges' copy's size. -/
theorem us6_cmp : ∀ j < 7,
    CmpOp.apply .eq .W32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 11) (BitVec.ofNat 64 j)) (BitVec.ofNat 64 (11 - j)) =
      true ∧
    (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (BitVec.ofNat 64 (11 - j)) (BitVec.ofNat 64 8))).toNat =
      8 * (11 - j) ∧
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 552) =
      BitVec.ofNat 64 (552 + 8 * j) := by
  decide +kernel

sym_walk wUs6 := run code jt cuts us6.i us6.S
sym_walk wUs7 := run code jt cuts us7.i us7.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The new node's length checked** (`us6`): on to the edges' copy (`us7`). -/
theorem us6_step (hp : Placed code k)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us6 (PSp rt S σ0 m0 f g tf tg false CMid) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0)
      (Hp σ0 m0) us7 (PSp rt S σ0 m0 f g tf tg false CMid) g'' st' (rtRel σ0.own) ∧ μ (.us 7) g'' < μ (.us 6) g') st :=
          by
  have hc : Std0 us6 = true := by decide +kernel
  have hP := hA.p
  obtain ⟨-, p, i, cx, l, kup, r, d1, -, -, -, -, -, -, -, hSI, -, -, -, -, -, -, -, -, -, -, -, g142⟩ := id hP
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUs6 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
    fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  have hg : gOf [] (us6.envAt k g' st.data) = g' := funext fun _ => rfl
  refine .done _ (.inr ⟨_, next_as hA hm hpc (B := us7) (σ := []) (p := 8) (lim := []) (by decide +kernel)
    (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq) ?_ ?_, mu_cl rfl rfl rfl rfl rfl
        (by decide) (by decide)⟩)
  · intro q hq
    simp only [us7, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    rw [hg]
    show (g' 142).toNat < 13
    have := midOld_bounds i
    omega
  · rw [hg]
    exact psp_same hP hmem ((df_leaf hm))

/-- **The parent's edges past the middle copied** (`us7`): the edges' `memcpy` into the new node, on to `us8`. -/
theorem us7_step (hp : Placed code k) {Sr : Nat} (hcpy : MemcpySpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us7 (PSp rt S σ0 m0 f g tf tg false CMid) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us8
      (PSp rt S σ0 m0 f g tf tg false (CNew 0 fun _ _ _ _ => True)) g'' st' (rtRel σ0.own) ∧ μ (.us 8) g'' < μ
          (.us 7) g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 us7 = true := by decide +kernel
  obtain ⟨h130, ⟨a, ks, es⟩, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, hlen, g111, hSI, hk, hdf, hs0, hL, hRe,
    hu0, hw538, hbR, hmk, hmv, g141, g142⟩ := hA.p
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, -, -⟩ := psp_world hpre hS hU hk hdf hs0
  replace hlen : ks.length = 11 := hlen
  obtain ⟨hie, hel, -⟩ := up_head hU
  replace hel : es.length = 12 := by have : es.length = ks.length + 1 := hel; omega
  set mid := midOld i with hmid
  have hmb := midOld_bounds i
  set b := g' 130 with hb_def
  set env := us7.envAt k g' st.data with henv
  have e6 : env.regions[6]? = some (g' 100, 640) := rfl
  have e7 : env.regions[7]? = some (g' 130, 640) := rfl
  have hb6 : env.base 6 = a := (Env.base_eq e6).trans g100
  have hbo : BlocksOk (Node.mk a ks (es.set i l)).blocks := setEdge_ok hpre hU
  have hoff := split_off hpre hS hU
  have g133 : (g' 133).toNat = mid := hSI.1
  have e133 : g' 133 = BitVec.ofNat 64 mid := by rw [← g133, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e142 : g' 142 = BitVec.ofNat 64 (11 - mid) := by rw [← g142, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨-, c8, c552⟩ := us6_cmp mid (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUs7 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  have hs1 := frame_same hS hC hA hc hm (lim := [(0, 0, 8)]) (by decide +kernel) (by decide +kernel)
  have hrdi : reg st1.data .rdi = off b 544 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 7 544) (by decide +kernel)]
    show env.base 7 + BitVec.ofInt 64 544 = _
    rw [Env.base_eq e7]; rfl
  have hrsi : reg st1.data .rsi = off a (552 + 8 * mid) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.bin .add .W64 (.ptr 6 0) (.bin .add .W64
      (.bin .mul .W64 (.var 133) (.lit 8)) (.lit 552))) (by decide +kernel)]
    show BinOp.apply .add .W64 (env.base 6 + BitVec.ofInt 64 0) (BinOp.apply .add .W64
      (BinOp.apply .mul .W64 (g' 133) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 552)) = _
    rw [e133, c552, hb6, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, add_eq]
  have hrdx : (reg st1.data .rdx).toNat = 8 * (11 - mid) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.un .trunc .W32 (.bin .mul .W64 (.var 142) (.lit 8)))
      (by decide +kernel)]
    show (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (g' 142) (BitVec.ofNat 64 8))).toNat = _
    rw [e142, c8]
  refine copy_call hcpy hSr hpre hA hc hm hpc hrsp hs1 ((df_leaf hm).trans hdf) hWM hk0
    (B := us8) (P' := PSp rt S σ0 m0 f g tf tg false (CNew 0 fun _ _ _ _ => True)) (pA := .us 7) (pB := .us 8)
    (hμ := fun _ h22 h103 => mu_cl h22 h103 rfl rfl rfl (by decide) (by decide)) (h22 := rfl) (h103 := rfl)
    (pa := a) (b := b) hpb hbb (apart_symm hap) (by rw [e6, g100]; rfl) e7 rfl (o := 544) (N := 56)
    (by omega) (by omega) (by omega) (by omega) (by omega) hrdi hrsi hrdx (σc := [])
    (lim := [(0, 0, 8)]) (by decide +kernel) (by decide +kernel) (le_refl _)
    fun st2 hby hs2 hk2 hdf2 => ⟨fun q hq => by simp [us8, mk] at hq, fun q hq => by simp [us8, mk] at hq, ?_⟩
  have hg : gC [] [] [] env st2.data = g' := funext fun j => gC_gok [] [] [] env st2.data j (by simp [exOf])
  rw [hg]
  -- memory changed only on the stack and in the new node past 544
  have hR2 : ∀ q, scratchRet m0 S q ∨ InRange (off b 544) (8 * (11 - mid)) q →
      ¬InRegions (Node.mk a ks (es.set i l)).blocks q := fun q hq h' => by
    have := hoff q (.inl h')
    exact hq.elim this.1 fun h => this.2 (Clone.inRange_sub (o := 544) (n := 640) h (by omega) (by decide))
  have hkeep : ∀ {H : Nat} {q' : Option (BitVec 64 × Nat)} {n : Node},
      (∀ x ∈ n.blocks, x ∈ (Node.mk a ks (es.set i l)).blocks) → NodeAt st.data.dmem H q' n →
      NodeAt st2.data.dmem H q' n := fun hsub hn => Clone.nodeAt_congr _ hn fun q hq => hs2 q fun h =>
    hR2 q h (by obtain ⟨x, hx, hr⟩ := not_not.mp hq; exact ⟨x, hsub x hx, hr⟩)
  have hsubL : ∀ x ∈ (hL0 (Node.mk a ks es) i l).blocks, x ∈ (Node.mk a ks (es.set i l)).blocks :=
    blocks_take (fun h0 => by
      have := congrArg List.length h0
      rw [List.length_set] at this
      simp only [List.length_nil] at this
      omega) (by omega)
  have hbsr : ∀ x < 640, ¬scratchRet m0 S (b + BitVec.ofNat 64 x) := fun x hx =>
    (worldM_byte hpre hS hk0 hWM (.inr ⟨_, hbb, Clone.inRange_add hx⟩)).2.2
  have hbx : ∀ x < 544, st2.data.dmem.get? (b + BitVec.ofNat 64 x) = st.data.dmem.get? (b + BitVec.ofNat 64 x) :=
    fun x hx => hs2 _ fun h => h.elim (hbsr x (by omega)) fun h => by
      rw [inRange_off_iff hnwb (by omega) (by omega), toNat_add_ofNat _ _ (by unfold NoWrap at hnwb; omega)] at h
      omega
  have hgp : Gap st2.data.dmem b (ks.drop (mid + 1)) 0 false false := by
    have hbuf : ∀ q, InBufs (ks.drop (mid + 1)) q → InRegions (Node.mk a ks (es.set i l)).blocks q := fun q h => by
      obtain ⟨x, hx, hr⟩ := bufs_rest hbR [] h
      refine ⟨x, ?_, hr⟩
      rw [Clone.blocks_mk]
      simp only [List.map_nil, List.flatten_nil, List.append_nil, List.mem_flatMap] at hx
      obtain ⟨k, hk, hx⟩ := hx
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_of_mem_drop hk, hx⟩))
    refine gap_keep hbR (by rw [List.length_drop]; omega) hs2 fun q hq => ?_
    have hnw544 : NoWrap b 544 := by unfold NoWrap at hnwb ⊢; omega
    rcases hq with h | h
    · refine ⟨fun h' => ?_, fun h' => (hoff q (.inl (hbuf q h'))).1 h⟩
      obtain ⟨x, hx, rfl⟩ : ∃ x < 544, q = b + BitVec.ofNat 64 x := by
        obtain ⟨_, hb', x, hx, e⟩ := InRegions.cases (rs := [(b, 544)]) ⟨_, List.mem_singleton_self _, h'⟩
        rw [List.mem_singleton.mp hb'] at hx e; exact ⟨x, hx, e⟩
      exact hbsr x (by omega) h
    · refine ⟨fun h' => ?_, fun h' => (hoff q (.inl (hbuf q h'))).2
        (Clone.inRange_sub (o := 544) (n := 640) h (by omega) (by decide))⟩
      rw [inRange_off_iff hnwb (by omega) (by omega)] at h
      rw [inRange_iff hnw544] at h'
      omega
  refine ⟨h130, ⟨a, ks, es⟩, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, hlen, g111, hSI, hk.trans hk2, hdf2,
    (hs0.trans hs2).mono fun q hq => ?_, hkeep hsubL hL, ?_, hmk, hmv, g141, ?_, trivial⟩
  · rcases hq with h | h | h
    · exact h
    · exact .inl h
    · exact .inr (.inl (Clone.inRange_sub (o := 544) (n := 640) h (by omega) (by decide)))
  rotate_left
  · show ((es.set i l).drop (mid + 1)).length = _
    rw [List.length_drop, List.length_set]; omega
  -- the right part: its keys, length, no parent, its edges copied, its children in memory
  have hRl : (ks.drop (mid + 1)).length = 10 - mid := by rw [List.length_drop]; omega
  have hEl : ((es.set i l).drop (mid + 1)).length = 11 - mid := by rw [List.length_drop, List.length_set]; omega
  show LinkAt _ _ none (.mk b (ks.drop (mid + 1)) ((es.set i l).drop (mid + 1))) 0
  refine ⟨by omega, ?_, ?_, fun j hj => ?_, by rw [hEl, hRl]; omega, fun j hj => ⟨?_, fun h => absurd h (by omega),
    fun _ => ⟨some (a, mid + 1 + j), ?_⟩⟩⟩
  · rw [hRl]; exact WordAt.of_agree hw538 fun t ht => by rw [off, addr_add]; exact hbx _ (by omega)
  · exact UsizeAt.of_eq hu0 fun t ht => hbx t (by omega)
  · have := hgp j hj
    simp only [slot_false] at this
    exact this
  · rw [hEl] at hj
    rw [List.getElem_drop]
    have hsrc := (hRe (mid + 1 + j) (show mid + 1 + j < (es.set i l).length by rw [List.length_set]; omega)
        (by omega)).1
    rw [show 544 + 8 * (mid + 1 + j) = 552 + 8 * mid + 8 * j by omega, ← off_add] at hsrc
    have := usizeAt_copied hby hsrc (by omega)
    rwa [off_add] at this
  · rw [hEl] at hj
    rw [List.getElem_drop]
    refine hkeep (fun x hx => ?_) (hRe (mid + 1 + j)
        (show mid + 1 + j < (es.set i l).length by rw [List.length_set]; omega) (by omega)).2
    exact child_mem (show mid + 1 + j < (es.set i l).length by rw [List.length_set]; omega) hx

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
