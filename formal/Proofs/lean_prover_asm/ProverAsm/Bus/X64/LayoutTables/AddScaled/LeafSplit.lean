module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Clone
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Climb
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafInv
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Value
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Search
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafMove
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the full leaf's split

The key goes in at the edge `i` of a leaf with eleven keys (`ls0`). The code takes a new leaf
(`malloc(544)`, `ls0_step`), stops at `handle_alloc_error` on null, else goes on with the new leaf a
region (`ls1_step`). Until the halves are written the world holds with the new leaf a spare block
(`Full`).

- `world_malloc`: the world and its spare blocks across `malloc` from the frame, the new block one
  more spare block; the world's bytes kept.
- `leaf_same`: a leaf whose writes are on the frame keeps the world's bytes.
- `clone_same`: the key's clone kept by memory that keeps its block.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq load_usize usize_wrote)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## The world's bytes -/

/-- A byte of `self` or of the world's blocks. -/
def WorldByte (m0 : MachineData) (n : Option Node) (xs : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop :=
  InRange (reg m0 .rdi) 24 a ∨ InRegions (formBlocks n ++ xs) a

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {σ : RtState} {fc : FormRs} {n : Option Node} {xs : List (BitVec 64 × Nat)}

/-- **`malloc` from the frame**: the world's bytes kept; the result null, or a new block, one more spare
block of the world. -/
theorem world_malloc (hpre : AddScaledPre rt S σ0 f g tf tg m0) {Sr : Nat} (hSr : Sr + 368 ≤ S)
    {d d' : MachineData} (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hW : World rt σ0 m0 tf σ fc n xs d)
    (hSp : Spare σ0 m0 σ xs d) (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 368) {σ' : RtState}
    {p : BitVec 64} {sz : Nat} {al : BitVec 64 → Prop} (hal : Allocated rt Sr σ σ' d d' p sz al)
    (hdf : d'.df = false) :
    SameOutside d.dmem d'.dmem (fun a => ¬WorldByte m0 n xs a) ∧
      (p = 0 ∨ p ≠ 0 ∧ al p ∧ World rt σ0 m0 tf σ' fc n ((p, sz) :: xs) d' ∧
        Spare σ0 m0 σ' ((p, sz) :: xs) d') := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hpost := hal.1
  refine ⟨fun a ha => hpost.2.2.2.1 a fun h => ?_, ?_⟩
  · obtain ⟨hm, ho, hsr⟩ := world_byte hpre hS hk0 hW (not_not.mp ha)
    rcases h with h | h | h | h
    · exact ho h
    · exact hsr (callee_out hC hSr hd h).2.2
    · exact h
    · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  rcases hal.2 with ⟨h0, -⟩ | ⟨hp0, hH, halign, hlive⟩
  · exact .inl h0
  have hk12 : KeptRel (rtRel σ.own) d.dmem d'.dmem := hpost.keep
  have hnb : NewBlk σ0 m0 σ' d' p sz := newBlk_of_handed_rt hk0 hW.1.2 hH
  have hxs : ∀ x ∈ xs, NewBlk σ0 m0 σ' d' x.1 x.2 := fun x hx =>
    newBlk_post (hSp x hx) hpost.toFree fun _ _ h => h
  have hdis := hpost.2.2.1.2.1
  unfold LiveDisjoint at hdis
  rw [hlive] at hdis
  obtain ⟨r1, -, h1⟩ := hW.2.2.2.2.1
  have hpw : (formBlocks n ++ ((p, sz) :: xs)).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := by
    have h2 : ((p, sz) :: ((formBlocks n ++ xs) ++ r1)).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 :=
      ((h1.cons _).pairwise_iff fun {_ _} h => apart_symm h).mp hdis
    exact (List.perm_middle.pairwise_iff fun {_ _} h => apart_symm h).mpr
      (h2.sublist ((List.sublist_append_left _ r1).cons_cons _))
  obtain ⟨r, hr⟩ := swapLive_spare hW.2.2.2.2.1
  have hnew : ∀ b ∈ (p, sz) :: xs, NewBlk σ0 m0 σ' d' b.1 b.2 := fun b hb =>
    (List.mem_cons.mp hb).elim (fun e => e ▸ hnb) (hxs b)
  exact .inr ⟨hp0, halign, world_post hpre hSr hk0 hW hd hpost.toFree hal.2.2 hdf (G := fun _ => False)
    (fun a h => h.elim) ⟨r, hr, by rw [hlive]; exact hr.cons _⟩ hnew hpw, hnew⟩

/-- **A leaf whose writes are on the frame keeps the world's bytes.** -/
theorem leaf_same (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true)
    (hW : World rt σ0 m0 tf σ fc n xs st.data) :
    SameOutside st.data.dmem st'.data.dmem (fun a => ¬WorldByte m0 n xs a) := by
  have hC := ctx hpre hS
  refine fun a ha => hm.sameOutside_within hA.wf hw a fun hR => ?_
  have hf := frame_of_lim hA (rs0_of_std hc) hS hC hl hR
  exact (world_byte hpre hS hA.kept hW (not_not.mp ha)).2.2 (frame_stack hC hf.1 hf.2)

/-- **A leaf whose writes are on the frame and in region `r`**: memory changes only on the scratch stack
and in that region. -/
theorem leaf_region (hS : 368 ≤ S) (hC : Ctx rt 368 S (xs0 m0 tf) σ0 m0) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g' : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    {Sy : SState} (hm : Match (A.envAt k g' st.data) Sy st'.data) {l1 l2 : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy (l1 ++ l2) = true) (hl1 : l1.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true)
    {r : Nat} {b : BitVec 64} {sz : Nat} (hr : (A.regions g')[r]? = some (b, sz)) (hnw : NoWrap b sz)
    (hl2 : l2.all (fun q => q.1 == r && decide (q.2.2 ≤ sz)) = true) :
    SameOutside st.data.dmem st'.data.dmem (fun a => scratchRet m0 S a ∨ InRange b sz a) := by
  refine fun a ha => hm.sameOutside_within hA.wf hw a fun hR => ha ?_
  rcases inLim_append.mp hR with h | h
  · have hf := frame_of_lim hA (rs0_of_std hc) hS hC hl1 h
    exact .inl (frame_stack hC hf.1 hf.2)
  · obtain ⟨q, hq, b', sz', hb', h1, h2⟩ := h
    have hq' := List.all_eq_true.mp hl2 q hq
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
    have hb'' : (A.regions g')[q.1]? = some (b', sz') := hb'
    rw [hq'.1, hr, Option.some.injEq, Prod.mk.injEq] at hb''
    obtain ⟨rfl, rfl⟩ := hb''
    unfold NoWrap at hnw
    exact .inr ((inRange_iff hnw).mpr ⟨by omega, by omega⟩)

/-- **The world across writes to the scratch stack and a spare block.** -/
theorem world_spare (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {d d' : MachineData}
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hW : World rt σ0 m0 tf σ fc n xs d) (hSp : Spare σ0 m0 σ xs d)
    {x : BitVec 64 × Nat} (hx : x ∈ xs) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = false)
    (hs : SameOutside d.dmem d'.dmem (fun a => scratchRet m0 S a ∨ InRange x.1 x.2 a)) :
    World rt σ0 m0 tf σ fc n xs d' := by
  have hC := ctx hpre hS
  refine world_frame hW hk hs (HoleKept.of_sameOutside hs fun a h => h.elim
      (fun h => hk0.getRt (stack_ok hC h).2 (stack_ok hC h).1)
      fun h => (hSp x hx).1.isSome_of_inRange h) (fun a h => ?_) (fun l hl t ht h => ?_) hdf
  · rcases h with h | h
    · refine ⟨fun ho => ?_, fun hr => (hC.xs a ⟨_, List.mem_cons_self, hr⟩).2.2 h, fun ⟨b, hb, hr⟩ =>
        (world_byte hpre hS hk0 hW (.inr ⟨b, List.mem_append_left _ hb, hr⟩)).2.2 h⟩
      obtain ⟨hm, hno⟩ := stack_ok hC h
      rcases hW.1.2 a ho with h' | h'
      · exact hno h'
      · unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at hm; cases hm
    · obtain ⟨-, hself, htree⟩ := spare_byte hpre hS hW hSp hx h
      exact ⟨(world_byte hpre hS hk0 hW (.inr ⟨x, List.mem_append_right _ hx, h⟩)).2.1, hself, htree⟩
  · rcases h with h | h
    · exact hC.pre.2.2.2.2.2 l hl t ht h
    · exact world_not_got hpre hW (.inr ⟨x, List.mem_append_right _ hx, h⟩) hl ht rfl

end

/-- Eight times three times `x`. -/
theorem triple8_toNat {x : BitVec 64} (h : x.toNat ≤ 11) :
    (BinOp.apply .mul .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8)).toNat = 24 * x.toNat := by
  rw [mul_eq (BinOp.apply .add .W64 x _), BitVec.toNat_mul, triple_toNat h, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show 3 * x.toNat * 8 < 2 ^ 64 by omega)]
  omega

/-- **The key's clone kept** by memory that keeps its block. -/
theorem clone_same {m : List Nat} {xs : List (BitVec 64 × Nat)} {g' : Nat → BitVec 64} {d d' : MachineData}
    (h : Clone m xs g' d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, InRegions xs a → ¬R a) : Clone m xs g' d' := by
  obtain ⟨h29, hcw, hxs, h8, ha⟩ := h
  refine ⟨h29, fun i hi => Clone.usizeAt_congr hs (hcw i hi) fun j hj => hR _ ?_, hxs, h8, ha⟩
  have hm0 : m.length ≠ 0 := by omega
  have hx : (g' 28, 8 * m.length) ∈ xs := by rw [hxs]; simp [Buf.block, hm0]
  exact ⟨_, hx, by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact Clone.inRange_add (by omega)⟩

/-- **The full leaf's split** with the key at the edge `i`: the key in the left half for `i ≤ 5`, in the
right one above, the middle key `midOld i` of the old keys going up. -/
theorem ins_full (b : BitVec 64) (ks : List KV) (hk : ks.length = 11) (i : Nat) (hi : i ≤ 11) (k : KV)
    (a : BitVec 64) : ins (.mk b ks []) i k none a =
      if i ≤ 5 then .split (.mk b ((ks.take (midOld i)).insertIdx i k) []) (ks.getD (midOld i) k)
        (.mk a (ks.drop (midOld i + 1)) [])
      else .split (.mk b (ks.take (midOld i)) []) (ks.getD (midOld i) k)
        (.mk a ((ks.drop (midOld i + 1)).insertIdx (i - (midOld i + 1)) k) []) := by
  match ks, hk with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10], _ =>
    interval_cases i <;> rfl

/-- The middle is `4`, `5` or `6`. -/
theorem midOld_bounds (i : Nat) : 4 ≤ midOld i ∧ midOld i ≤ 6 := by
  unfold midOld splitIdx; split <;> split <;> omega

/-- The new leaf's length, `11 + !mid` (its word `trunc16` of it), for the middle `4` to `6`. -/
theorem len_half {x : BitVec 64} (h4 : 4 ≤ x.toNat) (h6 : x.toNat ≤ 6) :
    (BinOp.apply .add .W64 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 11)) (UnOp.apply .not .W64 x)).toNat =
        10 - x.toNat ∧
      UnOp.apply .trunc .W16 (BinOp.apply .add .W64 (UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 11))
        (UnOp.apply .not .W64 x)) = BitVec.ofNat 64 (10 - x.toNat) := by
  obtain ⟨j, hj, rfl⟩ : ∃ j, j < 7 ∧ x = BitVec.ofNat 64 j := ⟨x.toNat, by omega, by simp⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h4 h6 ⊢
  revert h4 h6
  revert j
  decide

/-! ## The full leaf -/

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- The split's ghosts at the full leaf's edge 49: the middle (63), whether the key goes right (64), the
index in the half (62). -/
def SplitG (g' : Nat → BitVec 64) : Prop :=
  (g' 63).toNat = midOld (g' 49).toNat ∧ g' 64 = (if (g' 49).toNat ≤ 5 then 0#64 else 1#64) ∧
    (g' 62).toNat = (if (g' 49).toNat ≤ 5 then (g' 49).toNat else (g' 49).toNat - (midOld (g' 49).toNat + 1))

/-- **The full leaf** `a` (30), its keys `ks`, the key going in at the edge 49 below the parents `cx`
of `self`'s tree `T`: the world with the spare blocks `ys` besides the clone's. -/
def Full (t : Node) (h k : Nat) (kb : Buf) (m : List Nat) (c : E) (T : Node) (cx : Path) (a : BitVec 64)
    (ks : List KV) (ys : List (BitVec 64 × Nat)) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ σ xs, Got m0 g tg t h k kb m c g' ∧ World rt σ0 m0 tf σ (fk f g k) (some T) (ys ++ xs) d ∧
    Clone m xs g' d ∧ Spare σ0 m0 σ (ys ++ xs) d ∧ Around T m cx (.mk a ks []) ∧ PathShape 0 cx ∧
    g' 30 = a ∧ findKey m ks = ((g' 49).toNat, false) ∧ ks.length = 11 ∧ SplitG g'

/-- `ls1`, `ls2`: after `malloc(544)` (65) for the new leaf: null, or (`ls2`: always) a new block, the
world's spare one. -/
def PLs1 (nonNull : Bool) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g' 65 = 0 ∧ nonNull = false) ∨
    (g' 65 ≠ 0 ∧ (g' 65).toNat % 16 = 0 ∧ ∃ t h k kb m c T cx a ks,
      Full rt σ0 m0 f g tf tg t h k kb m c T cx a ks [(g' 65, 544)] g' d)

/-- `ls3`: the new leaf (65) with no parent and the length `10 - mid`; three times the middle (66), the
new leaf's length (67), the middle key's capacity (68) and pointer (69). -/
def PLs3 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  g' 65 ≠ 0 ∧ ∃ t h k kb m c T cx a ks, Full rt σ0 m0 f g tf tg t h k kb m c T cx a ks [(g' 65, 544)] g' d ∧
    UsizeAt d.dmem (g' 65) 0 ∧ WordAt d.dmem (off (g' 65) 538) 2 (10 - (g' 63).toNat) ∧
    (g' 66).toNat = 3 * (g' 63).toNat ∧ (g' 67).toNat = 10 - (g' 63).toNat ∧
    ∃ hmid : (g' 63).toNat < ks.length, g' 68 = BitVec.ofNat 64 ks[(g' 63).toNat].1.cap ∧
      g' 69 = ks[(g' 63).toNat].1.ptr

end

sym_walk wLs0 := run code jt cuts ls0.i ls0.S
sym_walk wLs1 := run code jt cuts ls1.i ls1.S
sym_walk wLs2 := run code jt cuts ls2.i ls2.S

/-- Three times the middle (63). -/
abbrev m3 : Sym := .bin .add .W64 (.var 63) (.bin .mul .W64 (.var 63) (.lit 2))

/-- The ghosts `ls2 → ls3` sets: three times the middle, the new leaf's length, the middle key's
capacity and pointer. -/
abbrev σLs3 : List (Nat × Sym) :=
  [(66, m3), (67, .bin .add .W64 (.un (.zext .W16) .W32 (.load 7 538 2)) (.un .not .W64 (.var 63))),
    (68, .loadx 7 8 (.bin .mul .W64 m3 (.lit 8)) 8), (69, .loadx 7 16 (.bin .mul .W64 m3 (.lit 8)) 8)]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

omit [Host] in
/-- **`Got` with other ghosts** that agree on its own (22 to 27). -/
theorem got_congr {t : Node} {h k : Nat} {kb : Buf} {m : List Nat} {c : E} {g'' : Nat → BitVec 64}
    (hG : Got m0 g tg t h k kb m c g') (hg : ∀ j, 22 ≤ j → j ≤ 27 → g'' j = g' j) :
    Got m0 g tg t h k kb m c g'' := by
  obtain ⟨hO, hkk, hgk, hus, hlim, hfr, h22⟩ := hG
  refine ⟨hO, hkk, hgk, hus, ?_, ?_, ?_⟩
  · rw [hg 25 (by omega) (by omega), hg 26 (by omega) (by omega), hg 27 (by omega) (by omega)]; exact hlim
  · rw [hg 23 (by omega) (by omega), hg 24 (by omega) (by omega)]; exact hfr
  · rw [hg 22 (by omega) (by omega)]; exact h22

/-- **The leaf where the key goes, in memory**: below its parents, in the world's tree. -/
theorem leaf_nodeAt {σ : RtState} {fc : FormRs} {T : Node} {xs : List (BitVec 64 × Nat)} {d : MachineData}
    (hW : World rt σ0 m0 tf σ fc (some T) xs d) {cx : Path} {a : BitVec 64} {ks : List KV}
    (hAr : plug cx (.mk a ks []) = T) (hPS : PathShape 0 cx) (hl : ks.length ≤ 11) :
    NodeAt d.dmem 0 (parOf cx) (.mk a ks []) := by
  obtain ⟨-, -, ⟨H, -, -, -, hT, -⟩, -⟩ := hW
  have hs : Shape (0 + cx.length) T :=
    hAr ▸ plug_shape hPS (shape_mk.mpr ⟨hl, fun _ => rfl, fun h => absurd h (by omega)⟩)
  obtain rfl : H = 0 + cx.length := shape_unique (shape_of_nodeAt hT) hs
  exact nodeAt_sub cx hPS.ok (by rw [hAr]; exact hT)

/-- **The full leaf: `malloc(544)`** for the new leaf, on to `ls1`. -/
theorem ls0_step (hp : Placed code k) {Sr : Nat} (hmal : MallocSpec rt Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls0 (PLs0 rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls1 (PLs1 rt σ0 m0 f g tf tg false) g'' st' (rtRel σ0.own) ∧
        μ (.ls 1) g'' < μ (.ls 0) g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 ls0 = true := by decide +kernel
  obtain ⟨t, h, kk, kb, m, c, T, H, cx, a, ks, ⟨⟨σ, xs, hG, hW, hCl, hSp, -, hAr, -, hPS, -, h30⟩, hf, -, -⟩,
    h11, h63, h64, h62⟩ := hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLs0 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hW1 := world_leaf hpre hS hA hc hm (lim := [(0, 0, 8)]) (by decide +kernel) rfl hW
  have hs1 := leaf_same hpre hS hA hc hm (lim := [(0, 0, 8)]) (by decide +kernel) rfl hW
  have hSp1 : Spare σ0 m0 σ xs st1.data := fun x hx => (hSp x hx).kept hk1
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  have hrdi : reg st1.data .rdi = BitVec.ofNat 64 544 := hm.regs .rdi (.lit 544) (by decide +kernel)
  have hPc := callee_rtPre_rt hC hSr hrsp hk01 hW1.1
  refine Eventually.mono (At2.call hA hm hpc (hmal σ) ⟨hPc, by rw [hrdi]; decide, hW1.2.1⟩ rfl (B := ls1) (σ := [])
    (res := [(.rax, 65)]) (resM := []) (p := 6) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (H' := Hp σ0 m0) (P' := PLs1 rt σ0 m0 f g tf tg false)
    (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩
  intro st2 ⟨⟨σ', hal⟩, hdf2⟩
  have hpost := hal.1
  have hk12 : KeptRel (rtRel σ.own) st1.data.dmem st2.data.dmem := hpost.keep
  set env := ls0.envAt k g' st.data
  set g'' := gC [] [(.rax, 65)] [] env st2.data
  have g65 : g'' 65 = reg st2.data .rax := rfl
  have hg : ∀ j, j ≠ 65 → g'' j = g' j := fun j hj => by
    rw [show g'' j = _ from gC_gok [] [(.rax, 65)] [] env st2.data j (by simp [exOf]; omega)]; rfl
  refine ⟨CallEff.of_rt hpost hk01 hW1.1.2 (fun _ h => .inl (.inl h))
      (fun a h => .inl (callee_out hC hSr hrsp h).1) (fun a h => h.elim)
      (fun r b sz hr j hj => hk1 _ (hA.wf.mapped r b sz hr j hj))
      (call_apart0 hpre hS hA hc hSr hW1.1 hrsp (G := fun _ => False) (fun a h => h.elim) fun r h6 b sz hr => by
        have := regions_lt (B := ls0.toCut) (g' := g') hr
        have : ls0.rs.length = 6 := rfl
        omega),
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 65)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)), ?_⟩
  rw [hrdi, show (BitVec.ofNat 64 544).toNat = 544 from rfl] at hal
  obtain ⟨hs2, hcase⟩ := world_malloc hpre hSr hk01 hW1 hSp1 hrsp hal hdf2
  rcases hcase with h0 | ⟨hp0, hal16, hW2, hSp2⟩
  · exact .inl ⟨by rw [g65]; exact h0, rfl⟩
  refine .inr ⟨by rw [g65]; exact hp0, by rw [g65]; exact hal16 4 (by decide) (by decide), t, h, kk, kb, m, c,
    T, cx, a, ks, σ', xs, got_congr hG fun j h1 h2 => hg j (by omega), by rw [g65]; exact hW2, ?_,
    by rw [g65]; exact hSp2, hAr, hPS, by rw [hg 30 (by decide)]; exact h30,
    by rw [hg 49 (by decide)]; exact hf, h11, ?_⟩
  · have hCl' : Clone m xs g'' st.data := by
      unfold Clone; rw [hg 28 (by decide), hg 29 (by decide)]; exact hCl
    have hR : ∀ a, InRegions xs a → WorldByte m0 (some T) xs a := fun a ⟨b, hb, hr⟩ =>
      .inr ⟨b, List.mem_append_right _ hb, hr⟩
    exact clone_same (clone_same hCl' hs1 fun a ha h => h (hR a ha)) hs2 fun a ha h => h (hR a ha)
  · unfold SplitG
    rw [hg 49 (by decide), hg 62 (by decide), hg 63 (by decide), hg 64 (by decide)]
    exact ⟨h63, h64, h62⟩

/-- **After `malloc(544)` for the new leaf**: null stops at `handle_alloc_error`; else `ls2`, the new
leaf and the leaf regions. -/
theorem ls1_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls1 (PLs1 rt σ0 m0 f g tf tg false) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls2 (PLs1 rt σ0 m0 f g tf tg true) g'' st'
          (rtRel σ0.own) ∧
        μ (.ls 2) g'' < μ (.ls 1) g') st := by
  have hc : Std0 ls1 = true := by decide +kernel
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLs1 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
    fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  have h65 : g' 65 ≠ 0 := fun h0 => by have := (zero_test (.var 65) hcd.1).mpr h0; cases this
  obtain ⟨-, h16, t, h, kk, kb, m, c, T, cx, a, ks, σ, xs, hG, hW, hCl, hSp, hAr, hPS, h30, hf, h11, hsg⟩ :=
    hA.p.resolve_left fun h => h65 h.1
  have hmem := mem_same hm hA.wf (by decide +kernel)
  have hk' : Kept st.data.dmem st'.data.dmem := fun a h => by rw [hmem]; exact h
  have hW' := world_leaf hpre hS hA hc hm (lim := []) (by decide +kernel) rfl hW
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  have hg : gOf [] (ls1.envAt k g' st.data) = g' := funext fun _ => rfl
  -- the new leaf and the leaf: blocks of the world, apart
  have hnew : (g' 65, 544) ∈ formBlocks (some T) ++ ([(g' 65, 544)] ++ xs) := by simp
  have hleaf : (a, 544) ∈ formBlocks (some T) ++ ([(g' 65, 544)] ++ xs) := by
    refine List.mem_append_left _ ?_
    show _ ∈ T.blocks
    rw [← hAr.1]
    exact blocks_plug cx _ hPS.ok _ (by rw [Clone.blocks_mk]; exact List.mem_cons_self)
  have hap : Apart (g' 65) 544 a 544 := by
    have hpw := (List.pairwise_append.mp hW.2.2.2.2.2.2.1).2.2 (a, 544)
      (by show _ ∈ T.blocks; rw [← hAr.1]
          exact blocks_plug cx _ hPS.ok _ (by rw [Clone.blocks_mk]; exact List.mem_cons_self))
      (g' 65, 544) (by simp)
    exact apart_symm hpw
  have e6 : (ls2.regions g')[6]? = some (g' 65, 544) := rfl
  have e7 : (ls2.regions g')[7]? = some (g' 30, 544) := rfl
  refine .done _ (.inr ⟨_, next_as hA hm hpc (B := ls2) (σ := []) (p := 6) (lim := []) (by decide +kernel)
    (by decide +kernel) ?_ (fun q hq => by cases hq) ?_ ?_, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)
  · rw [hg]
    refine fresh_world_rw hpre hS (hA.kept.trans hk') hW' (by decide +kernel) h17 h5 ⟨h18, h19, h20, h21⟩
      (fun r hr b sz hb => ?_) (fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_)
    · have : r < 8 := by have := regions_lt (B := ls2.toCut) hb; have : ls2.rs.length = 8 := rfl; omega
      obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
      · rw [e6, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨by decide, by decide, _, hnew, 0, le_refl _, by simp⟩
      · rw [e7, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact ⟨by decide, by decide, _, hleaf, 0, le_refl _, by simp [h30]⟩
    · have : r < 8 := by have := regions_lt (B := ls2.toCut) hb; have : ls2.rs.length = 8 := rfl; omega
      have : r2 < 8 := by have := regions_lt (B := ls2.toCut) hb2; have : ls2.rs.length = 8 := rfl; omega
      obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
      · obtain rfl : r2 = 7 := by omega
        rw [e6, Option.some.injEq, Prod.mk.injEq] at hb
        rw [e7, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hb2
        rw [h30]; exact hap
      · obtain rfl : r2 = 6 := by omega
        rw [e7, Option.some.injEq, Prod.mk.injEq] at hb
        rw [e6, Option.some.injEq, Prod.mk.injEq] at hb2
        obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hb2
        rw [h30]; exact apart_symm hap
  · intro q hq
    simp only [ls2, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hq, hg]
    show (BinOp.apply .add .W64 (g' 63) (BinOp.apply .mul .W64 (g' 63) (BitVec.ofNat 64 2))).toNat < 19
    have : (g' 63).toNat ≤ 6 := by rw [hsg.1]; unfold midOld; have := splitIdx_lt (g' 49).toNat; split <;> omega
    rw [triple_toNat (by omega)]
    omega
  · rw [hg]
    have hCl' : Clone m xs g' st'.data := by unfold Clone; rw [hmem]; exact hCl
    exact .inr ⟨h65, h16, t, h, kk, kb, m, c, T, cx, a, ks, σ, xs, hG, hW', hCl',
      fun x hx => (hSp x hx).kept hk', hAr, hPS, h30, hf, h11, hsg⟩

/-- **The new leaf's header** (`ls2`): no parent, the length `10 - mid`; the middle key's words read. A
failed length check panics. -/
theorem ls2_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls2 (PLs1 rt σ0 m0 f g tf tg true) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨
      ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls3 (PLs3 rt σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.ls 3) g'' < μ (.ls 2) g') st := by
  have hC := ctx hpre hS
  have hc : Std0 ls2 = true := by decide +kernel
  obtain ⟨h65, -, t, h, kk, kb, m, c, T, cx, a, ks, σ, xs, hG, hW, hCl, hSp, hAr, hPS, h30, hf, h11, hsg⟩ :=
    hA.p.resolve_left fun h => by cases h.2
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLs2 ⟨rfl, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, by simp [stopEntries], h⟩)),
    fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have e6 : (ls2.envAt k g' st.data).regions[6]? = some (g' 65, 544) := rfl
  have e7 : (ls2.envAt k g' st.data).regions[7]? = some (g' 30, 544) := rfl
  have hb7 : (ls2.envAt k g' st.data).base 7 = a := (Env.base_eq e7).trans h30
  have hn := leaf_nodeAt hW hAr.1 hPS (by omega)
  rw [NodeAt.eq_def] at hn
  have hmb := midOld_bounds (g' 49).toNat
  have hmid : 4 ≤ (g' 63).toNat ∧ (g' 63).toNat ≤ 6 := by rw [hsg.1]; exact hmb
  have hmk : (g' 63).toNat < ks.length := by omega
  -- the leaf's length and the middle key's words
  have hl11 : (ls2.envAt k g' st.data).load 7 538 2 = BitVec.ofNat 64 11 := by
    refine ProverAsm.Bus.X64.LayoutOf.DyingNext.load_word (by decide) ?_ (by decide)
    show WordAt st.data.dmem ((ls2.envAt k g' st.data).base 7 + BitVec.ofNat 64 538) 2 11
    rw [hb7, ← h11]
    exact hn.2.1
  obtain ⟨⟨u0, u8, -, -, -, -, -⟩, -⟩ := (hn.2.2.2.1 _ hmk).1
  rw [off_add, show 8 + 24 * (g' 63).toNat + 8 = 16 + 24 * (g' 63).toNat by omega] at u8
  have hg : ∀ j, j < 66 ∨ 69 < j → gOf σLs3 (ls2.envAt k g' st.data) j = g' j := fun j hj => by
    rw [gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  have e24 := triple8_toNat (x := g' 63) (by omega)
  have g66 : (gOf σLs3 (ls2.envAt k g' st.data) 66).toNat = 3 * (g' 63).toNat := by
    show (BinOp.apply .add .W64 (g' 63) (BinOp.apply .mul .W64 (g' 63) (BitVec.ofNat 64 2))).toNat = _
    exact triple_toNat (by omega)
  have hlh := len_half hmid.1 hmid.2
  have g67 : (gOf σLs3 (ls2.envAt k g' st.data) 67).toNat = 10 - (g' 63).toNat := by
    show (BinOp.apply .add .W64 (UnOp.apply (.zext .W16) .W32 ((ls2.envAt k g' st.data).load 7 538 2))
      (UnOp.apply .not .W64 (g' 63))).toNat = _
    rw [hl11]; exact hlh.1
  have g68 : gOf σLs3 (ls2.envAt k g' st.data) 68 = BitVec.ofNat 64 ks[(g' 63).toNat].1.cap := by
    show (ls2.envAt k g' st.data).load 7 (8 + (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 63)
      (BinOp.apply .mul .W64 (g' 63) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [e24]
    exact load_usize (by rw [hb7]; exact u0)
  have g69 : gOf σLs3 (ls2.envAt k g' st.data) 69 = ks[(g' 63).toNat].1.ptr := by
    show (ls2.envAt k g' st.data).load 7 (16 + (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 63)
      (BinOp.apply .mul .W64 (g' 63) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [e24, load_usize (by rw [hb7]; exact u8), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the new leaf's header
  have hu0 : UsizeAt st'.data.dmem (g' 65) 0 := by
    have := usize_wrote hm e6 (o := 0) (by decide) (v := .lit 0) (by decide +kernel)
    rw [show ((Sym.lit 0).eval (ls2.envAt k g' st.data)).toNat = 0 from rfl] at this
    simpa [off] using this
  have hw538 : WordAt st'.data.dmem (off (g' 65) 538) 2 (10 - (g' 63).toNat) :=
    word16_wrote_sym hm e6 (o := 538) (by decide) (by omega) (v := .un .trunc .W16 (.bin .add .W64
      (.un (.zext .W16) .W32 (.load 7 538 2)) (.un .not .W64 (.var 63))))
      (by show UnOp.apply .trunc .W16 (BinOp.apply .add .W64 (UnOp.apply (.zext .W16) .W32
            ((ls2.envAt k g' st.data).load 7 538 2)) (UnOp.apply .not .W64 (g' 63))) = _
          rw [hl11]; exact hlh.2) (by decide +kernel)
  -- memory: the frame and the new leaf written
  have hnew : (g' 65, 544) ∈ [(g' 65, 544)] ++ xs := by simp
  have hnb := hSp _ hnew
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hs := leaf_region hS hC hA hc hm (l1 := [(0, 40, 48), (0, 48, 56)]) (l2 := [(6, 538, 540), (6, 0, 8)])
    (by decide +kernel) (by decide +kernel) (r := 6) rfl hnb.2.1 (by decide +kernel)
  have hW' := world_spare hpre hS hA.kept hW hSp hnew hk
    ((df_leaf hm).trans hW.2.1) hs
  have hpw := (List.pairwise_append.mp hW.2.2.2.2.2.2.1).2.1
  have hCl' : Clone m xs g' st'.data := by
    refine clone_same hCl hs fun p hp hR => ?_
    have hpw' : InRegions (formBlocks (some T) ++ ([(g' 65, 544)] ++ xs)) p := by
      obtain ⟨x, hx, hr⟩ := hp; exact ⟨x, by simp [hx], hr⟩
    rcases hR with hR | hR
    · exact (world_byte hpre hS hA.kept hW (.inr hpw')).2.2 hR
    · obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases hp
      have hap : Apart (g' 65) 544 x.1 x.2 := (List.pairwise_cons.mp hpw).1 x hx
      exact not_inRange_of_apart (world_nowrap hpre hW (by simp [hx])) hnb.2.1 (apart_symm hap) hi hR
  refine .done _ (.inr ⟨_, next_as hA hm hpc (B := ls3) (σ := σLs3) (p := 8)
    (lim := [(0, 40, 48), (0, 48, 56), (6, 538, 540), (6, 0, 8)]) (by decide +kernel) (by decide +kernel)
    (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq) ?_ ?_, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩)
  · intro q hq
    simp only [ls3, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show (gOf σLs3 (ls2.envAt k g' st.data) 66).toNat < 19; omega
    · show (gOf σLs3 (ls2.envAt k g' st.data) 67).toNat < 12; omega
  have hCl'' : Clone m xs (gOf σLs3 (ls2.envAt k g' st.data)) st'.data := by
    unfold Clone; rw [hg 28 (by omega), hg 29 (by omega)]; exact hCl'
  have hsg' : SplitG (gOf σLs3 (ls2.envAt k g' st.data)) := by
    unfold SplitG
    rw [hg 49 (by omega), hg 62 (by omega), hg 63 (by omega), hg 64 (by omega)]
    exact hsg
  have hG' := got_congr hG fun j h1 h2 => hg j (by omega)
  generalize gOf σLs3 (ls2.envAt k g' st.data) = g'' at hg g66 g67 g68 g69 hCl'' hsg' hG' ⊢
  rw [← hg 65 (by omega)] at h65 hu0 hw538 hW'
  have hex : ∃ hmid : (g'' 63).toNat < ks.length, g'' 68 = BitVec.ofNat 64 ks[(g'' 63).toNat].1.cap ∧
      g'' 69 = ks[(g'' 63).toNat].1.ptr := by
    rw [hg 63 (by omega)]; exact ⟨hmk, g68, g69⟩
  rw [← hg 63 (by omega)] at hw538 g66 g67
  rw [← hg 30 (by omega)] at h30
  rw [← hg 49 (by omega)] at hf
  have hSp' : Spare σ0 m0 σ ([(g'' 65, 544)] ++ xs) st'.data := by
    rw [hg 65 (by omega)]; exact fun x hx => (hSp x hx).kept hk
  exact ⟨h65, t, h, kk, kb, m, c, T, cx, a, ks, ⟨σ, xs, hG', hW', hCl'', hSp', hAr, hPS, h30, hf, h11, hsg'⟩,
    hu0, hw538, g66, g67, hex⟩
end

/-! ## The new leaf's copies -/

/-- **A copy kept**: the bytes at `t` the source's at `s` (in `d0` then), both ranges as they were. -/
theorem copy_keep {d0 d d' : DataMem} {t s : BitVec 64} {n : Nat}
    (hc : BytesAt d t (NativeRustcX64.bytesOf d0 s n))
    (ht : ∀ i < n, d'.get? (t + BitVec.ofNat 64 i) = d.get? (t + BitVec.ofNat 64 i))
    (hsrc : ∀ i < n, d'.get? (s + BitVec.ofNat 64 i) = d0.get? (s + BitVec.ofNat 64 i)) :
    BytesAt d' t (NativeRustcX64.bytesOf d' s n) := by
  intro i hi
  have hi' : i < n := by simpa [NativeRustcX64.bytesOf] using hi
  rw [ht i hi', hc i (by simpa [NativeRustcX64.bytesOf] using hi')]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  exact congrArg (fun o => some (Option.getD o 0)) (hsrc i hi').symm

/-- **The new leaf's copy at `o`** (`8` the keys, `272` the values): the leaf's slots past the middle
`mid`. -/
def Copied (d : DataMem) (a b : BitVec 64) (mid o : Nat) : Prop :=
  BytesAt d (off b o) (NativeRustcX64.bytesOf d (off a (o + 24 * (mid + 1))) (24 * (10 - mid)))

/-- `8 · x`. -/
theorem mul8_toNat {x : BitVec 64} (h : x.toNat ≤ 33) :
    (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)).toNat = 8 * x.toNat := by
  rw [mul_eq, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (show x.toNat * 8 < 2 ^ 64 by omega)]
  omega

theorem x24_lt : ∀ j < 12,
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8))
        (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (24 * j) ∧
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 3))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (24 * j) := by
  decide

/-- **`24 · x`** as the code computes it: `8x + 2 · 8x`, or with a shift. -/
theorem x24_eq {x : BitVec 64} (h : x.toNat < 12) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8))
        (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (24 * x.toNat) ∧
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 3))
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (24 * x.toNat) := by
  have := x24_lt x.toNat h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **The frame's 16-byte slots aligned** at a cut whose frame is the entry's. -/
theorem alignB_bd (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {c : Cut2} (hc : Std0 c = true)
    {g' : Nat → BitVec 64} {d : MachineData} (h17 : g' 17 = rspOf m0 - BitVec.ofNat 64 368) :
    ∀ q ∈ alignB, (q.1.eval (c.envAt k g' d)).toNat < q.2 := by
  obtain ⟨hS0, -⟩ := (ctx hpre hS).stack
  have h16 := (pre_parts hpre).2.2.1
  have hb : (c.envAt k g' d).base 0 = rspOf m0 - BitVec.ofNat 64 368 := by
    rw [Env.base_eq (region_get (k := k) (g' := g') (d := d) (c := c) hc (i := 0) (by decide))]
    exact h17
  have hlo := rsp_sub (x := rspOf m0) (n := 368) (by omega)
  have key : ∀ o, o % 16 = 0 → o + 8 ≤ 368 → (BinOp.apply .and .W64 ((c.envAt k g' d).base 0 +
      BitVec.ofInt 64 ((o + 8 : Nat) : Int)) (BitVec.ofNat 64 15)).toNat < 1 := fun o h1 h2 => by
    rw [and15_toNat, hb, BitVec.ofInt_natCast, toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
    omega
  intro q hq
  simp only [alignB, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact key 112 (by decide) (by decide)
  · exact key 176 (by decide) (by decide)
  · exact key 208 (by decide) (by decide)
  · exact key 256 (by decide) (by decide)

/-- **`memcpy` from the node `a` into the new node `b` of `N` bytes, from the frame: its precondition.** -/
theorem memcpy_pre (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {Sr : Nat} (hSr : Sr + 368 ≤ S)
    {d : MachineData} (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 368)
    {a b : BitVec 64} {N : Nat} (hnwa : NoWrap a N) (hnwb : NoWrap b N) (hab : Apart b N a N)
    (hwa : ∀ x < N, (d.dmem.get? (a + BitVec.ofNat 64 x)).isSome ∧ ¬scratchRet m0 S (a + BitVec.ofNat 64 x))
    (hwb : ∀ x < N, (d.dmem.get? (b + BitVec.ofNat 64 x)).isSome ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 x))
    {o o' n : Nat} (ho : o + n ≤ N) (ho' : o' + n ≤ N) (ho1 : o < N) (ho1' : o' < N)
    (hrdi : reg d .rdi = off b o) (hrsi : reg d .rsi = off a o') (hrdx : (reg d .rdx).toNat = n) :
    MemcpyPre d ∧ StackOk d Sr := by
  have hC := ctx hpre hS
  unfold NoWrap at hnwa hnwb
  have hmap : ∀ c : BitVec 64, (∀ x < N, (d.dmem.get? (c + BitVec.ofNat 64 x)).isSome) →
      ∀ o, o + n ≤ N → Mapped d.dmem (off c o) n := fun c hc o h j hj => by
    rw [off, addr_add]; exact hc _ (by omega)
  have hap : Apart b N (rspOf d) 8 :=
    apart_of_sep (Q := fun p => ¬scratchRet m0 S p) (by omega) (by decide) (fun x hx => (hwb x hx).2)
      fun j hj h => h (by
        rw [hrsp]
        have hf := frame_in hC (j := j) (by omega)
        exact frame_stack hC hf.1 hf.2)
  have e : ∀ c : BitVec 64, c.toNat + N ≤ 2 ^ 64 → ∀ o, o < N → (off c o).toNat = c.toNat + o :=
    fun c hc o h => by rw [off, toNat_add_ofNat _ _ (by omega)]
  refine ⟨?_, callee_stackOk_rt hC hSr hrsp hk⟩
  simp only [MemcpyPre, hrdi, hrsi, hrdx]
  refine ⟨callee_stackOk_rt hC (by omega) hrsp hk, hmap b (fun x hx => (hwb x hx).1) o ho,
    hmap a (fun x hx => (hwa x hx).1) o' ho', ?_, ?_, ?_, ?_⟩
  · unfold NoWrap; rw [e b hnwb o ho1]; omega
  · unfold NoWrap; rw [e a hnwa o' ho1']; omega
  · unfold Apart at hab ⊢; rw [e b hnwb o ho1, e a hnwa o' ho1']; omega
  · unfold Apart at hap ⊢; rw [e b hnwb o ho1]; omega

/-- **A `memcpy` into the new leaf `b`, from the frame**: the world, its spare blocks and the clone kept;
of the new leaf only the copy's bytes change, of the leaf `a` none. -/
theorem half_copy (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {Sr : Nat} (hSr : Sr + 368 ≤ S)
    {σ : RtState} {fc : FormRs} {T : Node} {xs : List (BitVec 64 × Nat)} {b a : BitVec 64} {m : List Nat}
    {g' : Nat → BitVec 64} {d1 d2 : MachineData} (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hW : World rt σ0 m0 tf σ fc (some T) ([(b, 544)] ++ xs) d1) (hSp : Spare σ0 m0 σ ([(b, 544)] ++ xs) d1)
    (hCl : Clone m xs g' d1) (ha : (a, 544) ∈ formBlocks (some T))
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 368) {o n : Nat} (ho : o + n ≤ 544) (ho1 : o < 544)
    (hs : SameOutside d1.dmem d2.dmem (fun p => scratch d1 Sr p ∨ InRange (off b o) n p))
    (hk : Kept d1.dmem d2.dmem) (hdf : d2.df = false) :
    World rt σ0 m0 tf σ fc (some T) ([(b, 544)] ++ xs) d2 ∧ Spare σ0 m0 σ ([(b, 544)] ++ xs) d2 ∧
      Clone m xs g' d2 ∧
      (∀ t < 544, (t < o ∨ o + n ≤ t) →
        d2.dmem.get? (b + BitVec.ofNat 64 t) = d1.dmem.get? (b + BitVec.ofNat 64 t)) ∧
      ∀ t < 544, d2.dmem.get? (a + BitVec.ofNat 64 t) = d1.dmem.get? (a + BitVec.ofNat 64 t) := by
  have hC := ctx hpre hS
  have hnew : (b, 544) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) := by simp
  have hnwb : NoWrap b 544 := world_nowrap hpre hW hnew
  have hnwa : NoWrap a 544 := world_nowrap hpre hW (List.mem_append_left _ ha)
  have hap : Apart a 544 b 544 := (List.pairwise_append.mp hW.2.2.2.2.2.2.1).2.2 (a, 544) ha (b, 544) (by simp)
  have hpw := (List.pairwise_append.mp hW.2.2.2.2.2.2.1).2.1
  have hnsc : ∀ p, InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p → ¬scratch d1 Sr p := fun p hp h =>
    (world_byte hpre hS hk0 hW (.inr hp)).2.2 (callee_out hC hSr hrsp h).2.2
  have hdst : ∀ p, InRange (off b o) n p → InRange b 544 p := fun p h => inRange_leaf h ho
  refine ⟨world_spare hpre hS hk0 hW hSp (x := (b, 544)) (by simp) hk hdf (hs.mono fun p hp => hp.elim
      (fun h => .inl (callee_out hC hSr hrsp h).2.2) fun h => .inr (hdst p h)),
    fun x hx => (hSp x hx).kept hk, clone_same hCl hs fun p hp hR => ?_, fun t ht h => ?_, fun t ht => ?_⟩
  · have hin : InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p := by
      obtain ⟨x, hx, hr⟩ := hp
      exact ⟨x, by simp [hx], hr⟩
    rcases hR with hR | hR
    · exact hnsc p hin hR
    · obtain ⟨x, hx, i, hi, rfl⟩ := InRegions.cases hp
      have hbx : Apart b 544 x.1 x.2 := (List.pairwise_cons.mp hpw).1 x hx
      exact not_inRange_of_apart (world_nowrap hpre hW (by simp [hx])) hnwb (apart_symm hbx) hi (hdst _ hR)
  · refine hs _ fun h' => h'.elim (hnsc _ ⟨_, hnew, Clone.inRange_add ht⟩) fun h' => ?_
    have hnw := hnwb
    unfold NoWrap at hnw
    rw [inRange_off_iff hnwb ho1 ho, toNat_add_ofNat _ _ (by omega)] at h'
    omega
  · exact hs _ fun h' => h'.elim (hnsc _ ⟨_, List.mem_append_left _ ha, Clone.inRange_add ht⟩) fun h' =>
      not_inRange_of_apart hnwa hnwb hap ht (hdst _ h')

end

/-- `24 · x`, `8x + 2 · 8x`. -/
abbrev x24 (j : Nat) : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.var j) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var j) (.lit 8)) (.lit 2))

/-- The ghosts `ls3 → ls4` sets: the middle key's length (70), `24 · mid` (71), the copy's size (72). -/
abbrev σCopy : List (Nat × Sym) :=
  [(70, .loadx 7 24 (.bin .mul .W64 (.var 66) (.lit 8)) 8), (71, x24 63),
    (72, .bin .add .W64 (.bin .shl .W64 (.var 67) (.lit 3))
        (.bin .mul .W64 (.bin .shl .W64 (.var 67) (.lit 3)) (.lit 2)))]

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- `ls4`, `ls5`: the new leaf (65) with no parent and the length `10 - mid`, the leaf's keys past the
middle copied, and (`vals`) their values; the middle key's capacity (68), pointer (69) and length (70),
`24 · mid` (71), the copies' size (72). -/
def PLs4 (vals : Bool) (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  g' 65 ≠ 0 ∧ ∃ t h k kb m c T cx a ks, Full rt σ0 m0 f g tf tg t h k kb m c T cx a ks [(g' 65, 544)] g' d ∧
    UsizeAt d.dmem (g' 65) 0 ∧ WordAt d.dmem (off (g' 65) 538) 2 (10 - (g' 63).toNat) ∧
    Copied d.dmem a (g' 65) (g' 63).toNat 8 ∧ (vals = true → Copied d.dmem a (g' 65) (g' 63).toNat 272) ∧
    ∃ hmid : (g' 63).toNat < ks.length, g' 68 = BitVec.ofNat 64 ks[(g' 63).toNat].1.cap ∧
      g' 69 = ks[(g' 63).toNat].1.ptr ∧ g' 70 = BitVec.ofNat 64 ks[(g' 63).toNat].2.1.length ∧
      (g' 71).toNat = 24 * (g' 63).toNat ∧ (g' 72).toNat = 24 * (10 - (g' 63).toNat)

end

sym_walk wLs3 := run code jt cuts ls3.i ls3.S
sym_walk wLs4 := run code jt cuts ls4.i ls4.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The keys' `memcpy`** (`ls3`): the leaf's keys past the middle into the new leaf, on to `ls4`. -/
theorem ls3_step (hp : Placed code k) {Sr : Nat} (hcpy : MemcpySpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls3 (PLs3 rt σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls4 (PLs4 rt σ0 m0 f g tf tg false) g'' st' (rtRel σ0.own) ∧
        μ (.ls 4) g'' < μ (.ls 3) g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 ls3 = true := by decide +kernel
  obtain ⟨h65, t, h, kk, kb, m, c, T, cx, a, ks, ⟨σ, xs, hG, hW, hCl, hSp, hAr, hPS, h30, hf, h11, hsg⟩,
    hu0, hw538, g66, g67, hmk, g68, g69⟩ := hA.p
  have hmid : 4 ≤ (g' 63).toNat ∧ (g' 63).toNat ≤ 6 := by rw [hsg.1]; exact midOld_bounds _
  have hblk := leaf_blk hAr.1 hPS.ok
  have hnew : (g' 65, 544) ∈ formBlocks (some T) ++ ([(g' 65, 544)] ++ xs) := by simp
  have hnwa : NoWrap a 544 := world_nowrap hpre hW (List.mem_append_left _ hblk)
  have hnwb : NoWrap (g' 65) 544 := world_nowrap hpre hW hnew
  have hab : Apart (g' 65) 544 a 544 :=
    apart_symm ((List.pairwise_append.mp hW.2.2.2.2.2.2.1).2.2 (a, 544) hblk (g' 65, 544) (by simp))
  have e6 : (ls3.envAt k g' st.data).regions[6]? = some (g' 65, 544) := rfl
  have e7 : (ls3.envAt k g' st.data).regions[7]? = some (g' 30, 544) := rfl
  have hb7 : (ls3.envAt k g' st.data).base 7 = a := (Env.base_eq e7).trans h30
  -- the middle key's length
  have hn := leaf_nodeAt hW hAr.1 hPS (by omega)
  have hkm := (gap_leaf hn 0 _ hmk).1
  rw [slot_false] at hkm
  unfold KeyAt at hkm
  obtain ⟨⟨-, -, u16, -⟩, -⟩ := hkm
  rw [off_add, show 8 + 24 * (g' 63).toNat + 16 = 24 + 8 * (3 * (g' 63).toNat) by omega] at u16
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLs3 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hW1 := world_leaf hpre hS hA hc hm
    (lim := [(0, 0, 8), (0, 56, 64), (0, 16, 24), (0, 32, 40), (0, 88, 96)]) (by decide +kernel) rfl hW
  have hs1 := leaf_same hpre hS hA hc hm
    (lim := [(0, 0, 8), (0, 56, 64), (0, 16, 24), (0, 32, 40), (0, 88, 96)]) (by decide +kernel) rfl hW
  have hSp1 : Spare σ0 m0 σ ([(g' 65, 544)] ++ xs) st1.data := fun x hx => (hSp x hx).kept hk1
  have hCl1 : Clone m xs g' st1.data := clone_same hCl hs1 fun p ⟨x, hx, hr⟩ h =>
    h (.inr ⟨x, by simp [hx], hr⟩)
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  -- the call's arguments
  have hrdi : reg st1.data .rdi = off (g' 65) 8 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 6 8) (by decide +kernel)]
    show (ls3.envAt k g' st.data).base 6 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq e6]
    rfl
  have hrsi : reg st1.data .rsi = off a (8 + 24 * ((g' 63).toNat + 1)) := by
    rw [show reg st1.data .rsi = _ from
      hm.regs .rsi (.bin .add .W64 (.lit 24) (.bin .add .W64 (.ptr 7 8) (x24 63))) (by decide +kernel)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BinOp.apply .add .W64
      ((ls3.envAt k g' st.data).base 7 + BitVec.ofInt 64 8) (BinOp.apply .add .W64
        (BinOp.apply .mul .W64 (g' 63) (BitVec.ofNat 64 8))
        (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g' 63) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)))) = _
    rw [hb7, (x24_eq (x := g' 63) (by omega)).1, add_eq, add_eq, off,
      show 8 + 24 * ((g' 63).toNat + 1) = 24 + 8 + 24 * (g' 63).toNat by omega, BitVec.ofNat_add,
      BitVec.ofNat_add, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
    ac_rfl
  have hrdx : (reg st1.data .rdx).toNat = 24 * (10 - (g' 63).toNat) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.bin .add .W64 (.bin .shl .W64 (.var 67) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.var 67) (.lit 3)) (.lit 2))) (by decide +kernel)]
    show (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g' 67) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (g' 67) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat = _
    rw [(x24_eq (x := g' 67) (by omega)).2, BitVec.toNat_ofNat, g67, Nat.mod_eq_of_lt (by omega)]
  have hwa1 : ∀ x < 544, (st1.data.dmem.get? (a + BitVec.ofNat 64 x)).isSome ∧
      ¬scratchRet m0 S (a + BitVec.ofNat 64 x) := fun x hx => by
    have := world_byte hpre hS hk01 hW1 (.inr ⟨_, List.mem_append_left _ hblk, Clone.inRange_add hx⟩)
    exact ⟨this.1, this.2.2⟩
  have hwb1 : ∀ x < 544, (st1.data.dmem.get? (g' 65 + BitVec.ofNat 64 x)).isSome ∧
      ¬scratchRet m0 S (g' 65 + BitVec.ofNat 64 x) := fun x hx => by
    have := world_byte hpre hS hk01 hW1 (.inr ⟨_, hnew, Clone.inRange_add hx⟩)
    exact ⟨this.1, this.2.2⟩
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sr ∧ st1.data.df = false := by
    obtain ⟨h1, h2⟩ := memcpy_pre hpre hS hSr hk01 hrsp hnwa hnwb hab hwa1 hwb1 (by omega) (by omega)
      (by omega) (by omega) hrdi hrsi hrdx
    exact ⟨h1, h2, hW1.2.1⟩
  -- the cut's regions from 6 on: the new leaf and the leaf, the world's
  have hrest : ∀ r, 6 ≤ r → ∀ b sz, (ls3.envAt k g' st.data).regions[r]? = some (b, sz) → ∀ i < sz,
      ¬σ.own (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i) ∧ ¬False :=
    fun r h6 b sz hr i hi => by
      have : r < 8 := by
        have := regions_lt (B := ls3.toCut) (g' := g') hr
        have : ls3.rs.length = 8 := rfl
        omega
      have hb : (b, sz) ∈ formBlocks (some T) ++ ([(g' 65, 544)] ++ xs) := by
        obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
        · rw [e6, Option.some.injEq] at hr; rw [← hr]; exact hnew
        · rw [e7, Option.some.injEq, h30] at hr; rw [← hr]; exact List.mem_append_left _ hblk
      obtain ⟨-, h1, h2⟩ := world_byte hpre hS hk01 hW1 (.inr ⟨_, hb, Clone.inRange_add hi⟩)
      exact ⟨h1, h2, id⟩
  refine Eventually.mono (At2.call hA hm hpc hcpy hPc rfl (B := ls4) (σ := σCopy) (res := []) (resM := [])
    (p := 8) (lim := [(0, 0, 8), (0, 56, 64), (0, 16, 24), (0, 32, 40), (0, 88, 96)]) (clim := [(6, 8, 152)])
    (cp := []) (H' := Hp σ0 m0) (P' := PLs4 rt σ0 m0 f g tf tg false) (Rc := scratch st1.data Sr)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩
  intro st2 ⟨hq, hdf2⟩
  obtain ⟨hby, hs12, hk12, hsv⟩ := memmove_post hpre hS hSr hrsp (fun x hx => (hwb1 x hx).2) (o := 8)
    (by omega) hrdi hrsi hrdx hq
  obtain ⟨hW2, hSp2, hCl2, hbk, hak⟩ := half_copy hpre hS hSr hk01 hW1 hSp1 hCl1 hblk hrsp (o := 8)
    (by omega) (by omega) hs12 hk12 hdf2
  set env := ls3.envAt k g' st.data
  set g'' := gC σCopy [] [] env st2.data
  have hg : ∀ j, j < 70 ∨ 72 < j → g'' j = g' j := fun j hj => by
    rw [show g'' j = _ from gC_gok σCopy [] [] env st2.data j (by simp [exOf]), sv_of_not_mem _ (by simp; omega)]
    rfl
  refine ⟨⟨hs12.mono fun p hp => hp.elim (fun h => .inr (.inl h)) fun h => .inl ?_,
      fun p hp => .inl (callee_out hC hSr hrsp hp).1,
      fun r b sz hr j hj hrc => call_apart0 hpre hS hA hc hSr hW1.1 hrsp (G := fun _ => False) (fun _ h => h.elim)
        (D := st.data) hrest r b sz hr j hj (.inr (.inl hrc)), Kept.toRel hk12, hsv⟩,
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun p h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h)), ?_⟩
  · have := (inRange_off_iff hnwb (by omega) (by omega)).mp h
    exact ⟨_, List.mem_singleton_self _, g' 65, 544, e6, show (g' 65).toNat + 8 ≤ p.toNat by omega,
      show p.toNat < (g' 65).toNat + 152 by omega⟩
  -- the ghosts
  have g70 : g'' 70 = BitVec.ofNat 64 ks[(g' 63).toNat].2.1.length := by
    show env.load 7 (24 + (BinOp.apply .mul .W64 (g' 66) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [mul8_toNat (by omega), g66]
    exact load_usize (by rw [hb7]; exact u16)
  have g71 : (g'' 71).toNat = 24 * (g' 63).toNat := by
    show (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g' 63) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g' 63) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2))).toNat = _
    rw [(x24_eq (x := g' 63) (by omega)).1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have g72 : (g'' 72).toNat = 24 * (10 - (g' 63).toNat) := by
    show (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g' 67) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (g' 67) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat = _
    rw [(x24_eq (x := g' 67) (by omega)).2, BitVec.toNat_ofNat, g67, Nat.mod_eq_of_lt (by omega)]
  -- the new leaf's header kept, the keys copied
  have hhdr : ∀ t < 544, (t < 8 ∨ 8 + 24 * (10 - (g' 63).toNat) ≤ t) →
      st2.data.dmem.get? (g' 65 + BitVec.ofNat 64 t) = st.data.dmem.get? (g' 65 + BitVec.ofNat 64 t) :=
    fun t ht h' => (hbk t ht h').trans (hs1 _ fun h => h (.inr ⟨_, hnew, Clone.inRange_add ht⟩))
  have hu0' : UsizeAt st2.data.dmem (g' 65) 0 := UsizeAt.of_eq hu0 fun i hi => hhdr i (by omega) (.inl hi)
  have hw538' : WordAt st2.data.dmem (off (g' 65) 538) 2 (10 - (g' 63).toNat) :=
    WordAt.of_agree hw538 fun i hi => by rw [off, addr_add]; exact hhdr _ (by omega) (.inr (by omega))
  have hcp : Copied st2.data.dmem a (g' 65) (g' 63).toNat 8 :=
    copy_keep hby (fun _ _ => rfl) fun i hi => by rw [off, addr_add]; exact hak _ (by omega)
  have hCl'' : Clone m xs g'' st2.data := by unfold Clone; rw [hg 28 (by omega), hg 29 (by omega)]; exact hCl2
  have hsg' : SplitG g'' := by
    unfold SplitG
    rw [hg 49 (by omega), hg 62 (by omega), hg 63 (by omega), hg 64 (by omega)]
    exact hsg
  have hG' := got_congr hG fun j h1 h2 => hg j (by omega)
  have e65 := hg 65 (by omega)
  have e63 := hg 63 (by omega)
  refine ⟨by rw [e65]; exact h65, t, h, kk, kb, m, c, T, cx, a, ks, ⟨σ, xs, hG', by rw [e65]; exact hW2, hCl'',
    by rw [e65]; exact hSp2, hAr, hPS, by rw [hg 30 (by omega)]; exact h30, by rw [hg 49 (by omega)]; exact hf, h11,
    hsg'⟩, by rw [e65]; exact hu0', by rw [e65, e63]; exact hw538', by rw [e65, e63]; exact hcp,
    fun h => absurd h (by decide), ?_⟩
  rw [e63, hg 68 (by omega), hg 69 (by omega)]
  exact ⟨hmk, g68, g69, g70, g71, g72⟩

/-- **The values' `memcpy`** (`ls4`): the leaf's values past the middle into the new leaf, on to `ls5`. -/
theorem ls4_step (hp : Placed code k) {Sr : Nat} (hcpy : MemcpySpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls4 (PLs4 rt σ0 m0 f g tf tg false) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls5 (PLs4 rt σ0 m0 f g tf tg true) g'' st' (rtRel σ0.own) ∧
        μ (.ls 5) g'' < μ (.ls 4) g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 ls4 = true := by decide +kernel
  obtain ⟨h65, t, h, kk, kb, m, c, T, cx, a, ks, ⟨σ, xs, hG, hW, hCl, hSp, hAr, hPS, h30, hf, h11, hsg⟩,
    hu0, hw538, hcp8, -, hmk, g68, g69, g70, g71, g72⟩ := hA.p
  have hmid : 4 ≤ (g' 63).toNat ∧ (g' 63).toNat ≤ 6 := by rw [hsg.1]; exact midOld_bounds _
  have h17 := (base0 hA hc).1
  have hblk := leaf_blk hAr.1 hPS.ok
  have hnew : (g' 65, 544) ∈ formBlocks (some T) ++ ([(g' 65, 544)] ++ xs) := by simp
  have hnwa : NoWrap a 544 := world_nowrap hpre hW (List.mem_append_left _ hblk)
  have hnwb : NoWrap (g' 65) 544 := world_nowrap hpre hW hnew
  have hab : Apart (g' 65) 544 a 544 :=
    apart_symm ((List.pairwise_append.mp hW.2.2.2.2.2.2.1).2.2 (a, 544) hblk (g' 65, 544) (by simp))
  have e6 : (ls4.envAt k g' st.data).regions[6]? = some (g' 65, 544) := rfl
  have e7 : (ls4.envAt k g' st.data).regions[7]? = some (g' 30, 544) := rfl
  have hb7 : (ls4.envAt k g' st.data).base 7 = a := (Env.base_eq e7).trans h30
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLs4 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hW1 := world_leaf hpre hS hA hc hm (lim := [(0, 0, 8)]) (by decide +kernel) rfl hW
  have hs1 := leaf_same hpre hS hA hc hm (lim := [(0, 0, 8)]) (by decide +kernel) rfl hW
  have hSp1 : Spare σ0 m0 σ ([(g' 65, 544)] ++ xs) st1.data := fun x hx => (hSp x hx).kept hk1
  have hCl1 : Clone m xs g' st1.data := clone_same hCl hs1 fun p ⟨x, hx, hr⟩ h =>
    h (.inr ⟨x, by simp [hx], hr⟩)
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  -- the call's arguments
  have hrdi : reg st1.data .rdi = off (g' 65) 272 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 6 272) (by decide +kernel)]
    show (ls4.envAt k g' st.data).base 6 + BitVec.ofInt 64 272 = _
    rw [Env.base_eq e6]
    rfl
  have hrsi : reg st1.data .rsi = off a (272 + 24 * ((g' 63).toNat + 1)) := by
    rw [show reg st1.data .rsi = _ from
      hm.regs .rsi (.bin .add .W64 (.lit 296) (.bin .add .W64 (.var 71) (.ptr 7 0))) (by decide +kernel)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 296)
      (BinOp.apply .add .W64 (g' 71) ((ls4.envAt k g' st.data).base 7 + BitVec.ofInt 64 0)) = _
    rw [hb7, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, add3_off (by decide), g71,
      show 296 + 24 * (g' 63).toNat = 272 + 24 * ((g' 63).toNat + 1) by omega]
  have hrdx : (reg st1.data .rdx).toNat = 24 * (10 - (g' 63).toNat) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.var 72) (by decide +kernel)]
    exact g72
  have hwa1 : ∀ x < 544, (st1.data.dmem.get? (a + BitVec.ofNat 64 x)).isSome ∧
      ¬scratchRet m0 S (a + BitVec.ofNat 64 x) := fun x hx => by
    have := world_byte hpre hS hk01 hW1 (.inr ⟨_, List.mem_append_left _ hblk, Clone.inRange_add hx⟩)
    exact ⟨this.1, this.2.2⟩
  have hwb1 : ∀ x < 544, (st1.data.dmem.get? (g' 65 + BitVec.ofNat 64 x)).isSome ∧
      ¬scratchRet m0 S (g' 65 + BitVec.ofNat 64 x) := fun x hx => by
    have := world_byte hpre hS hk01 hW1 (.inr ⟨_, hnew, Clone.inRange_add hx⟩)
    exact ⟨this.1, this.2.2⟩
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sr ∧ st1.data.df = false := by
    obtain ⟨h1, h2⟩ := memcpy_pre hpre hS hSr hk01 hrsp hnwa hnwb hab hwa1 hwb1 (by omega) (by omega)
      (by omega) (by omega) hrdi hrsi hrdx
    exact ⟨h1, h2, hW1.2.1⟩
  have hrest : ∀ r, 6 ≤ r → ∀ b sz, (ls4.envAt k g' st.data).regions[r]? = some (b, sz) → ∀ i < sz,
      ¬σ.own (b + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i) ∧ ¬False :=
    fun r h6 b sz hr i hi => by
      have : r < 8 := by
        have := regions_lt (B := ls4.toCut) (g' := g') hr
        have : ls4.rs.length = 8 := rfl
        omega
      have hb : (b, sz) ∈ formBlocks (some T) ++ ([(g' 65, 544)] ++ xs) := by
        obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
        · rw [e6, Option.some.injEq] at hr; rw [← hr]; exact hnew
        · rw [e7, Option.some.injEq, h30] at hr; rw [← hr]; exact List.mem_append_left _ hblk
      obtain ⟨-, h1, h2⟩ := world_byte hpre hS hk01 hW1 (.inr ⟨_, hb, Clone.inRange_add hi⟩)
      exact ⟨h1, h2, id⟩
  refine Eventually.mono (At2.call hA hm hpc hcpy hPc rfl (B := ls5) (σ := []) (res := []) (resM := [])
    (p := 8) (lim := [(0, 0, 8)]) (clim := [(6, 272, 416)]) (cp := []) (H' := Hp σ0 m0)
    (P' := PLs4 rt σ0 m0 f g tf tg true) (Rc := scratch st1.data Sr) (by decide +kernel) ?_) fun st2 h =>
        ⟨_, h, mu_rank rfl (by simp [Pos.Ok]) (by decide)⟩
  intro st2 ⟨hq, hdf2⟩
  obtain ⟨hby, hs12, hk12, hsv⟩ := memmove_post hpre hS hSr hrsp (fun x hx => (hwb1 x hx).2) (o := 272)
    (by omega) hrdi hrsi hrdx hq
  obtain ⟨hW2, hSp2, hCl2, hbk, hak⟩ := half_copy hpre hS hSr hk01 hW1 hSp1 hCl1 hblk hrsp (o := 272)
    (by omega) (by omega) hs12 hk12 hdf2
  set env := ls4.envAt k g' st.data
  set g'' := gC [] [] [] env st2.data
  have hgg : g'' = g' := funext fun j => by
    rw [show g'' j = _ from gC_gok [] [] [] env st2.data j (by simp [exOf])]
    rfl
  refine ⟨⟨hs12.mono fun p hp => hp.elim (fun h => .inr (.inl h)) fun h => .inl ?_,
      fun p hp => .inl (callee_out hC hSr hrsp hp).1,
      fun r b sz hr j hj hrc => call_apart0 hpre hS hA hc hSr hW1.1 hrsp (G := fun _ => False) (fun _ h => h.elim)
        (D := st.data) hrest r b sz hr j hj (.inr (.inl hrc)), Kept.toRel hk12, hsv⟩,
    (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq), ?_,
    fun p h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h)), ?_⟩
  · have := (inRange_off_iff hnwb (by omega) (by omega)).mp h
    exact ⟨_, List.mem_singleton_self _, g' 65, 544, e6, show (g' 65).toNat + 272 ≤ p.toNat by omega,
      show p.toNat < (g' 65).toNat + 416 by omega⟩
  · -- `24 · mid` below 145; the frame's slots aligned
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · rw [List.mem_singleton] at hq
      subst hq
      show (g'' 71).toNat < 145
      rw [hgg, g71]
      omega
    · exact alignB_bd hpre hS (c := ls5) (by decide +kernel) (by rw [hgg]; exact h17) q hq
  rw [hgg]
  -- the new leaf's header and keys kept, the values copied
  have hhdr : ∀ t < 544, (t < 272 ∨ 272 + 24 * (10 - (g' 63).toNat) ≤ t) →
      st2.data.dmem.get? (g' 65 + BitVec.ofNat 64 t) = st.data.dmem.get? (g' 65 + BitVec.ofNat 64 t) :=
    fun t ht h' => (hbk t ht h').trans (hs1 _ fun h => h (.inr ⟨_, hnew, Clone.inRange_add ht⟩))
  have hak' : ∀ t < 544, st2.data.dmem.get? (a + BitVec.ofNat 64 t) = st.data.dmem.get? (a + BitVec.ofNat 64 t) :=
    fun t ht => (hak t ht).trans (hs1 _ fun h => h (.inr ⟨_, List.mem_append_left _ hblk, Clone.inRange_add ht⟩))
  refine ⟨h65, t, h, kk, kb, m, c, T, cx, a, ks, ⟨σ, xs, hG, hW2, hCl2, hSp2, hAr, hPS, h30, hf, h11, hsg⟩,
    UsizeAt.of_eq hu0 fun i hi => hhdr i (by omega) (.inl (by omega)),
    WordAt.of_agree hw538 fun i hi => by rw [off, addr_add]; exact hhdr _ (by omega) (.inr (by omega)), ?_,
    fun _ => ?_, hmk, g68, g69, g70, g71, g72⟩
  · unfold Copied at hcp8 ⊢
    exact copy_keep hcp8 (fun i hi => by rw [off, addr_add]; exact hhdr _ (by omega) (.inl (by omega)))
      fun i hi => by rw [off, addr_add]; exact hak' _ (by omega)
  · exact copy_keep hby (fun _ _ => rfl) fun i hi => by rw [off, addr_add]; exact hak _ (by omega)

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
