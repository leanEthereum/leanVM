module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafHalf
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.LeafWrite
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ClimbInv
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the full leaf's key written, the climb begins

`ls8_step`: the key's slot in its half takes the clone and `E::ZERO`, the half's length and `self`'s
grow. The split leaf is the left half `halfL` (at the leaf's address, below its parents) and the right
one `halfR` (the new leaf, no parent) around the middle key, as `ins` has them (`ins_halves`). The code
then reads the leaf's parent word: none, the root split (`rp0`, `PR`); else the climb (`u`, `PU`), the
parent loaded.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq load_usize cmp_eq usize_wrote nodeBlocks)
open ProverAsm.Bus.X64.LayoutTables.Clone (usizeAt_congr usizesAt_congr esAt_congr wordAt_congr)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

/-! ## The halves -/

/-- The left half of the full leaf `a` with the key `kv` at the edge `i`: its first `midOld i` keys, with
`kv` for `i ≤ 5`. -/
def halfL (a : BitVec 64) (ks : List KV) (i : Nat) (kv : KV) : Node :=
  if i ≤ 5 then .mk a ((ks.take (midOld i)).insertIdx i kv) [] else .mk a (ks.take (midOld i)) []

/-- The right half, the new leaf `b`: the keys past the middle, with `kv` above `5`. -/
def halfR (b : BitVec 64) (ks : List KV) (i : Nat) (kv : KV) : Node :=
  if i ≤ 5 then .mk b (ks.drop (midOld i + 1)) [] else
    .mk b ((ks.drop (midOld i + 1)).insertIdx (i - (midOld i + 1)) kv) []

theorem midOld_idx : ∀ i ≤ 11, (i ≤ 5 → i ≤ midOld i) ∧
    (¬i ≤ 5 → midOld i + 1 ≤ i ∧ i - (midOld i + 1) ≤ 10 - midOld i) := by
  decide

theorem midOld_range :
    ∀ i ≤ 11, (i ≤ 5 → 4 ≤ midOld i ∧ midOld i ≤ 5) ∧ (¬i ≤ 5 → 5 ≤ midOld i ∧ midOld i ≤ 6) := by
  decide

/-- **The full leaf's left half is full**: five or six keys. -/
theorem full_halfL (a : BitVec 64) (ks : List KV) (hk : ks.length = 11) {i : Nat} (hi : i ≤ 11) (kv : KV) :
    (halfL a ks i kv).Full := by
  obtain ⟨hL, -⟩ := midOld_idx i hi
  obtain ⟨hm1, hm2⟩ := midOld_range i hi
  unfold halfL
  split
  · next h =>
    refine Node.full_mk.mpr ⟨?_, fun _ h => absurd h List.not_mem_nil⟩
    rw [List.length_insertIdx_of_le_length (by rw [List.length_take]; omega), List.length_take]
    omega
  · next h =>
    refine Node.full_mk.mpr ⟨?_, fun _ h => absurd h List.not_mem_nil⟩
    rw [List.length_take]
    omega

/-- **The full leaf's right half is full**: six or five keys. -/
theorem full_halfR (b : BitVec 64) (ks : List KV) (hk : ks.length = 11) {i : Nat} (hi : i ≤ 11) (kv : KV) :
    (halfR b ks i kv).Full := by
  obtain ⟨-, hR⟩ := midOld_idx i hi
  obtain ⟨hm1, hm2⟩ := midOld_range i hi
  unfold halfR
  split
  · next h =>
    refine Node.full_mk.mpr ⟨?_, fun _ h => absurd h List.not_mem_nil⟩
    rw [List.length_drop]
    omega
  · next h =>
    refine Node.full_mk.mpr ⟨?_, fun _ h => absurd h List.not_mem_nil⟩
    rw [List.length_insertIdx_of_le_length (by rw [List.length_drop]; omega), List.length_drop]
    omega

/-- **The full leaf's insertion** is the two halves around the middle key. -/
theorem ins_halves (a b : BitVec 64) (ks : List KV) (hk : ks.length = 11) {i : Nat} (hi : i ≤ 11) (kv : KV) :
    ins (.mk a ks []) i kv none b = .split (halfL a ks i kv) (ks.getD (midOld i) kv) (halfR b ks i kv) := by
  have hm := midOld_bounds i
  rw [ins_full a ks hk i hi kv b, halfL, halfR]
  split <;> rfl

/-- The halves' entries around the middle key's: the leaf's with the key inserted. -/
theorem halves_entries (a b : BitVec 64) (ks : List KV) (hk : ks.length = 11) {i : Nat} (hi : i ≤ 11) (kv : KV) :
    (halfL a ks i kv).entries ++ (ks.getD (midOld i) kv).2 :: (halfR b ks i kv).entries =
        (ks.map (·.2)).insertIdx i kv.2 := by
  have := ins_leaf_entries a ks i (by omega) kv b
  rw [ins_halves a b ks hk hi kv] at this
  exact this

/-- The halves' blocks and the middle key's: the leaf's, the new leaf and the key's buffer. -/
theorem halves_blocks (a b : BitVec 64) (ks : List KV) (hk : ks.length = 11) {i : Nat} (hi : i ≤ 11) (kv : KV) :
    ((halfL a ks i kv).blocks ++ (ks.getD (midOld i) kv).1.block 8 ++ (halfR b ks i kv).blocks).Perm
      ((Node.mk a ks []).blocks ++ [(b, 544)] ++ kv.1.block 8) := by
  have hm := midOld_bounds i
  have hmk : midOld i < ks.length := by omega
  obtain ⟨hL, hR⟩ := midOld_idx i hi
  have hsplit : ks.flatMap (fun k : Buf × List Nat × E => k.1.block 8) =
      (ks.take (midOld i)).flatMap (fun k : Buf × List Nat × E => k.1.block 8) ++ ks[midOld i].1.block 8 ++
      (ks.drop (midOld i + 1)).flatMap (fun k : Buf × List Nat × E => k.1.block 8) := by
    have e : ks = ks.take (midOld i) ++ ks[midOld i] :: ks.drop (midOld i + 1) := by
      rw [← List.drop_eq_getElem_cons hmk, List.take_append_drop]
    conv_lhs => rw [e, List.flatMap_append, List.flatMap_cons]
    simp only [List.append_assoc]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmk, Option.getD_some]
  unfold halfL halfR
  split
  · next hl =>
    have hp := (flatMap_insertIdx_perm (fun k : Buf × List Nat × E => k.1.block 8) (l := ks.take (midOld i)) (i := i)
      (by rw [List.length_take]; have := hL hl; omega) kv)
    simp only [Clone.blocks_mk, List.map_nil, List.flatten_nil, List.append_nil, hsplit, Node.size, ite_true,
      List.cons_append]
    refine (((hp.append_right _).append_right _).cons _).trans ?_
    exact List.perm_iff_count.mpr fun x => by simp only [List.count_cons, List.count_append, List.count_nil]; omega
  · next hl =>
    have hp := (flatMap_insertIdx_perm (fun k : Buf × List Nat × E => k.1.block 8) (l := ks.drop (midOld i + 1))
        (i := i - (midOld i + 1))
      (by rw [List.length_drop]; have := hR hl; omega) kv)
    simp only [Clone.blocks_mk, List.map_nil, List.flatten_nil, List.append_nil, hsplit, Node.size, ite_true,
      List.cons_append]
    refine (((hp.cons _).append_left _).cons _).trans ?_
    exact List.perm_iff_count.mpr fun x => by simp only [List.count_cons, List.count_append, List.count_nil]; omega


/-! ## The key's slot in the half -/

/-- The ghosts `ls8 → rp0` sets: the height (170), the key going up (171 to 173), the right half (174), its
value (107 to 109). -/
abbrev σRp0 : List (Nat × Sym) :=
  [(171, .var 69), (172, .var 70), (173, .var 68), (170, .lit 0), (174, .var 65), (107, .var 81), (108, .var 82),
    (109, .var 83)]

/-- The ghosts `ls8 → u` sets: the parent (100), the halves (101, 102), the height (103), the key going up
(104 to 109), the leaf's index word (165). -/
abbrev σU0 : List (Nat × Sym) :=
  [(100, .load 8 0 8), (101, .var 30), (102, .var 65), (103, .lit 0), (104, .var 68), (105, .var 69),
    (106, .var 70), (107, .var 81), (108, .var 82), (109, .var 83), (165, .bin .add .W64 (.var 30) (.lit 536))]

/-- The frame words `ls8 → rp0` writes: the key's value at `112(%rsp)` and `208(%rsp)`. -/
abbrev l785 : List (Nat × Nat × Nat) :=
  [(0, 128, 136), (0, 120, 128), (0, 136, 144), (0, 224, 232), (0, 216, 224), (0, 232, 240)]

/-- The frame words `ls8 → u` writes: also the key's capacity at `88(%rsp)`. -/
abbrev l471 : List (Nat × Nat × Nat) := (0, 96, 104) :: l785

/-- What `ls8`'s leaf writes besides the frame, towards the climb: the half's length word, the key's slot. -/
abbrev limS8 : List (Nat × Nat × Nat) :=
  [(7, 0, 2), (6, 280, 288), (6, 272, 280), (6, 264, 272), (6, 16, 24), (6, 8, 16), (6, 0, 8)]

sym_walk wLs8 := run code jt cuts ls8.i ls8.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- A block of the world is live, so at a nonzero address. -/
theorem world_blk_ne {σ : RtState} {fc : FormRs} {n : Option Node} {xs : List (BitVec 64 × Nat)} {d : MachineData}
    (hW : World rt σ0 m0 tf σ fc n xs d) {b : BitVec 64 × Nat} (hb : b ∈ formBlocks n ++ xs) : b.1 ≠ 0 := by
  obtain ⟨⟨⟨-, ⟨-, -, hmap⟩, -⟩, -⟩, -, -, -, ⟨r, -, hl⟩, -⟩ := hW
  exact (hmap _ (hl.symm.mem_iff.mp (List.mem_append_left _ hb))).2.2.1

/-- **The key's slot in the half** (`ls8`): the halves around the middle key; the leaf's parent word none,
the root split (`rp0`), else the climb (`u`) with the parent loaded. -/
theorem ls8_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) ls8 (PLs8 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) rp0 (PR rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.rp 0) g'' < μ (.ls 8) g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) u (PU rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ .u g'' < μ (.ls 8) g')) st := by
  have hC := ctx hpre hS
  have hc : Std0 ls8 = true := by decide +kernel
  obtain ⟨⟨t, h, kk, kb, m, c, T, cx, a, ks, d0, ha, hks, hpar, oa, oks, opar, hFull, hk0, hk, hdf, hs0, hSd, hH,
    hidx, g73, g78, g74, hmk, g68, g69, g70, hLimbs⟩, g79, g80, g84⟩ := hA.p
  obtain ⟨σ, xs, hG, hW, hCl, hSp, hAr, hPS, h30, hf, h11, hsg⟩ := id hFull
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  set i := (g' 49).toNat with hi_def
  set mid := (g' 63).toNat with hmid_def
  set idx := (g' 62).toNat with hidx_def
  set b := g' 65 with hb_def
  set kv : KV := (⟨m.length, g' 28⟩, m, 0) with hkv
  have hmid : mid = midOld i := hsg.1
  have hmb := midOld_bounds i
  obtain ⟨f1, -⟩ := findKey_spec m ks
  rw [hf] at f1
  have hi11 : i ≤ 11 := by simp at f1; omega
  have hidxE : idx = if i ≤ 5 then i else i - (midOld i + 1) := hsg.2.2
  -- the sides
  have hside : (ha = a ∧ hks = ks.take mid ∧ hpar = parOf cx ∧ oa = b ∧ oks = ks.drop (mid + 1) ∧ opar = none ∧ i ≤ 5) ∨
      (ha = b ∧ hks = ks.drop (mid + 1) ∧ hpar = none ∧ oa = a ∧ oks = ks.take mid ∧ opar = parOf cx ∧ ¬i ≤ 5) := by
    unfold Sides at hSd
    split at hSd
    · next hl => exact .inl ⟨hSd.1, hSd.2.1, hSd.2.2.1, hSd.2.2.2.1, hSd.2.2.2.2.1, hSd.2.2.2.2.2, hl⟩
    · next hl => exact .inr ⟨hSd.1, hSd.2.1, hSd.2.2.1, hSd.2.2.2.1, hSd.2.2.2.2.1, hSd.2.2.2.2.2, hl⟩
  have hlens : hks.length ≤ 6 ∧ oks.length ≤ 6 := by
    rcases hside with ⟨-, rfl, -, -, rfl, -⟩ | ⟨-, rfl, -, -, rfl, -⟩ <;> simp <;> omega
  -- the halves as `ins` has them
  set nd : Node := .mk ha (hks.insertIdx idx kv) [] with hnd
  set on : Node := .mk oa oks [] with hon
  have hLR : halfL a ks i kv = (if i ≤ 5 then nd else on) ∧ halfR b ks i kv = (if i ≤ 5 then on else nd) := by
    rcases hside with ⟨rfl, rfl, -, rfl, rfl, -, hl⟩ | ⟨rfl, rfl, -, rfl, rfl, -, hl⟩
    · simp only [halfL, halfR, hl, ↓reduceIte, hnd, hon, hidxE, hmid]
      exact ⟨trivial, trivial⟩
    · simp only [halfL, halfR, hl, ↓reduceIte, hnd, hon, hidxE, hmid]
      exact ⟨trivial, trivial⟩
  -- the blocks
  have hblk := leaf_blk hAr.1 hPS.ok
  have hpw := hW.2.2.2.2.2.2.1
  have hav : (a, 544) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) := List.mem_append_left _ hblk
  have hbv : (b, 544) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) := by simp
  have hnwa : NoWrap a 544 := world_nowrap hpre hW hav
  have hnwb : NoWrap b 544 := world_nowrap hpre hW hbv
  have hab : Apart a 544 b 544 := (List.pairwise_append.mp hpw).2.2 (a, 544) hblk (b, 544) (by simp)
  have hha : (ha = a ∧ oa = b) ∨ (ha = b ∧ oa = a) := by
    rcases hside with ⟨e1, -, -, e2, -⟩ | ⟨e1, -, -, e2, -⟩
    · exact .inl ⟨e1, e2⟩
    · exact .inr ⟨e1, e2⟩
  have hhv : (ha, 544) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) := by
    rcases hha with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> assumption
  have hov : (oa, 544) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) := by
    rcases hha with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> assumption
  have hnwh : NoWrap ha 544 := world_nowrap hpre hW hhv
  have hnab : ∀ x < 544, ¬InRange b 544 (a + BitVec.ofNat 64 x) := fun x hx => not_inRange_of_apart hnwa hnwb hab hx
  have hnba : ∀ x < 544, ¬InRange a 544 (b + BitVec.ofNat 64 x) := fun x hx =>
    not_inRange_of_apart hnwb hnwa (apart_symm hab) hx
  -- the half's bytes miss the other half's
  have hho : ∀ x < 544, ¬InRange oa 544 (ha + BitVec.ofNat 64 x) := fun x hx => by
    rcases hha with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hnab x hx
    · exact hnba x hx
  have hn0 := leaf_nodeAt hW hAr.1 hPS (by omega)
  have hbufs : ∀ p, InBufs ks p → ¬InRange a 544 p ∧ InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p :=
    fun p hp => leaf_bufs hpre hW hAr.1 hPS.ok hn0 hp
  have hbufb : ∀ p, InBufs ks p → ¬InRange b 544 p := fun p hp =>
    buf_not_spare hpre hW hAr.1 hPS.ok hn0 (y := (b, 544)) (by simp) hp
  have hbufH : ∀ p, InBufs ks p → ¬InRange ha 544 p ∧ ¬InRange oa 544 p := fun p hp => by
    rcases hha with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact ⟨(hbufs p hp).1, hbufb p hp⟩
    · exact ⟨hbufb p hp, (hbufs p hp).1⟩
  have hsb : ∀ p, (InBufs hks p → InBufs ks p) ∧ (InBufs oks p → InBufs ks p) := fun p => sides_bufs hSd
  -- the code's values at `ls8`
  set env := ls8.envAt k g' st.data with henv
  have e5 : env.regions[5]? = some (reg m0 .rdi, 24) := self_region hA hc
  have e6 : env.regions[6]? = some (g' 74, 288) := rfl
  have e7 : env.regions[7]? = some (g' 80, 2) := rfl
  have e8 : env.regions[8]? = some (g' 84, 8) := rfl
  have g74' : g' 74 = off ha (8 + 24 * idx) := g74
  have g80' : g' 80 = off ha 538 := by rw [g80, g73]
  have hidx6 : idx ≤ 6 := by omega
  have ta : ∀ x, x < 544 → (ha + BitVec.ofNat 64 x).toNat = ha.toNat + x := fun x hx =>
    toNat_add_ofNat _ _ (by unfold NoWrap at hnwh; omega)
  have e74 : (g' 74).toNat = ha.toNat + (8 + 24 * idx) := by rw [g74', off, ta _ (by omega)]
  have e80 : (g' 80).toNat = ha.toNat + 538 := by rw [g80', off, ta _ (by omega)]
  -- the world's bytes off the halves, `self` and the stack
  have hwd : ∀ p, InRegions (formBlocks (some T) ++ ([(b, 544)] ++ xs)) p → ¬scratchRet m0 S p ∧
      ¬InRange (reg m0 .rdi) 24 p := fun p hp =>
    ⟨(world_byte hpre hS hk0 hW (.inr hp)).2.2, world_not_self hpre hS hW hp⟩
  -- the leaf's writes
  have hR8 : ∀ {l1 : List (Nat × Nat × Nat)}, l1.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true →
      ∀ p, InLim env (l1 ++ limS8) p →
      (ha.toNat + (8 + 24 * idx) ≤ p.toNat ∧ p.toNat < ha.toNat + (32 + 24 * idx)) ∨
      (ha.toNat + (272 + 24 * idx) ≤ p.toNat ∧ p.toNat < ha.toNat + (296 + 24 * idx)) ∨
      (ha.toNat + 538 ≤ p.toNat ∧ p.toNat < ha.toNat + 540) ∨ scratchRet m0 S p := by
    intro l1 hl1 p hp
    rcases inLim_append.mp hp with h1 | ⟨q, hq, b', sz, hb', h1, h2⟩
    · have hf := frame_of_lim hA (rs0_of_std hc) hS hC hl1 h1
      exact .inr (.inr (.inr (frame_stack hC hf.1 hf.2)))
    simp only [limS8, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (rw [e6, Option.some.injEq, Prod.mk.injEq] at hb'; obtain ⟨rfl, rfl⟩ := hb'; dsimp only at h1 h2; omega)
      | (rw [e7, Option.some.injEq, Prod.mk.injEq] at hb'; obtain ⟨rfl, rfl⟩ := hb'; dsimp only at h1 h2; omega)
  have hapho : Apart ha 544 oa 544 := by
    rcases hha with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    · exact hab
    · exact apart_symm hab
  have hnwo : NoWrap oa 544 := world_nowrap hpre hW hov
  obtain ⟨hgH, hlH, hpH, hgO, hlO, hpO⟩ := hH
  -- `self`'s length
  obtain ⟨-, -, ⟨H0, -, hH0, hlen0, hT0, hTe⟩, hso, -⟩ := id hW
  have hlen1 : UsizeAt st.data.dmem (off (reg m0 .rdi) 16) (fk f g kk).terms.length :=
    usizeAt_congr hs0 hlen0 fun t ht h => by
      have hsr : InRange (reg m0 .rdi) 24 (off (reg m0 .rdi) 16 + BitVec.ofNat 64 t) := by
        rw [off, addr_add]; exact Clone.inRange_add (by omega)
      rcases h with h | h | h
      · exact world_not_self hpre hS hW ⟨_, hav, h⟩ hsr
      · exact world_not_self hpre hS hW ⟨_, hbv, h⟩ hsr
      · exact (hC.xs _ ⟨_, List.mem_cons_self, hsr⟩).2.2 h
  -- the clone
  have hcap : m.length < 2 ^ 63 := Nat.lt_of_le_of_lt hG.2.2.2.1.1.1.2.2.2.1 hG.2.2.2.1.1.1.2.2.2.2.1
  have hxs1 : m.length ≠ 0 → xs = [(g' 28, 8 * m.length)] := fun h0 => by rw [hCl.2.2.1]; simp [Buf.block, h0]
  have hp0 : g' 28 ≠ 0 := by
    by_cases hm0 : m.length = 0
    · rw [hCl.2.2.2.1 (List.eq_nil_of_length_eq_zero hm0)]; decide
    · exact world_blk_ne hW (b := (g' 28, 8 * m.length)) (by rw [hxs1 hm0]; simp)
  -- after the leaf
  have hafter : ∀ {Sy : SState} {st' : MachineState}, Match env Sy st'.data → ∀ {l1 : List (Nat × Nat × Nat)},
      writesWithin Sy (l1 ++ limS8) = true → l1.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 376)) = true →
      (∀ t < 8, findWrite 6 (0 + t) Sy.mem = some (.var 29, t)) →
      (∀ t < 8, findWrite 6 (8 + t) Sy.mem = some (.var 28, t)) →
      (∀ t < 8, findWrite 6 (16 + t) Sy.mem = some (.var 29, t)) →
      (∀ j : Fin 3, ∀ t < 8, findWrite 6 (264 + 8 * j.val + t) Sy.mem = some (.lit 0, t)) →
      (∀ t < 2, findWrite 7 (0 + t) Sy.mem = some (.un .trunc .W16 (.bin .add .W32 (.var 78) (.lit 1)), t)) →
      SameOutside st.data.dmem st'.data.dmem (fun p => InRange ha 544 p ∨ scratchRet m0 S p) ∧
      NodeAt st'.data.dmem 0 hpar nd ∧ NodeAt st'.data.dmem 0 opar on ∧
      UsizeAt st'.data.dmem (off (reg m0 .rdi) 16) (fk f g kk).terms.length := by
    intro Sy st' hm l1 hw hl1 w0 w8 w16 wz wl
    have hs1 := hm.sameOutside_within hA.wf hw
    have hR := hR8 hl1
    have hnl : ∀ x, x < 544 → (x < 8 + 24 * idx ∨ 32 + 24 * idx ≤ x) → (x < 272 + 24 * idx ∨ 296 + 24 * idx ≤ x) →
        (x < 538 ∨ 540 ≤ x) → ¬InLim env (l1 ++ limS8) (ha + BitVec.ofNat 64 x) := fun x hx h1 h2 h3 hin => by
      have := ta x hx
      rcases hR _ hin with h | h | h | h
      · omega
      · omega
      · omega
      · exact (hwd _ ⟨_, hhv, Clone.inRange_add hx⟩).1 h
    have hA1 : ∀ p, InLim env (l1 ++ limS8) p → InRange ha 544 p ∨ scratchRet m0 S p := fun p hp => by
      rcases hR p hp with h | h | h | h
      · exact .inl ((inRange_iff hnwh).mpr ⟨by omega, by omega⟩)
      · exact .inl ((inRange_iff hnwh).mpr ⟨by omega, by omega⟩)
      · exact .inl ((inRange_iff hnwh).mpr ⟨by omega, by omega⟩)
      · exact .inr h
    -- the clone's bytes
    have hcw : ∀ j (hj : j < m.length), UsizeAt st'.data.dmem (off (g' 28) (8 * j)) m[j] := fun j hj => by
      have hxm : (g' 28, 8 * m.length) ∈ xs := by rw [hxs1 (by omega)]; exact List.mem_cons_self
      have hxv : (g' 28, 8 * m.length) ∈ formBlocks (some T) ++ ([(b, 544)] ++ xs) := by simp [hxm]
      have hnwx := world_nowrap hpre hW hxv
      have hapa := (List.pairwise_append.mp hpw).2.2 (a, 544) hblk (g' 28, 8 * m.length) (List.mem_append_right _ hxm)
      have hapb := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 _ hxm
      refine usizeAt_congr (hs0.trans hs1) (hCl.2.1 j hj) fun t ht hr => ?_
      rw [off, addr_add] at hr
      have hin : 8 * j + t < 8 * m.length := by omega
      rcases hr with (h' | h' | h') | h'
      · exact not_inRange_of_apart hnwx hnwa (apart_symm hapa) hin h'
      · exact not_inRange_of_apart hnwx hnwb (apart_symm hapb) hin h'
      · exact (hwd _ ⟨_, hxv, Clone.inRange_add hin⟩).1 h'
      · rcases hA1 _ h' with h'' | h''
        · rcases hha with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h''
          · exact not_inRange_of_apart hnwx hnwa (apart_symm hapa) hin h''
          · exact not_inRange_of_apart hnwx hnwb (apart_symm hapb) hin h''
        · exact (hwd _ ⟨_, hxv, Clone.inRange_add hin⟩).1 h''
    -- the key's slot
    have hw0 := usize_wrote hm e6 (o := 0) (by omega) w0
    have hw8 := usize_wrote hm e6 (o := 8) (by omega) w8
    have hw16 := usize_wrote hm e6 (o := 16) (by omega) w16
    rw [g74', off_add] at hw0 hw8 hw16
    have hkey : KeyAt st'.data.dmem ha idx kv := by
      refine ⟨⟨?_, ?_, ?_, le_refl _, hcap, hp0, hCl.2.2.2.2⟩, hcw⟩
      · have := hw0; rw [Nat.add_zero] at this; show UsizeAt _ _ m.length; rw [← hCl.1]; exact this
      · rw [off_add]; exact hw8
      · rw [off_add]; show UsizeAt _ _ m.length; rw [← hCl.1]; exact hw16
    have hval : ValAt st'.data.dmem ha idx kv := by
      have hnw := hnwh
      unfold NoWrap at hnw
      refine esAt_of_limbs (by unfold NoWrap; rw [off, toNat_add_ofNat _ _ (by omega)]; omega) fun j => ?_
      have := usize_wrote hm e6 (o := 264 + 8 * j.val) (by omega) (v := .lit 0) (wz j)
      rw [g74', off_add, off, show 8 + 24 * idx + (264 + 8 * j.val) = 272 + 24 * idx + 8 * j.val by omega,
        ← addr_add] at this
      have h0 : ∀ j : Fin 3, ((0 : E).limb j).lane.toNat = 0 := by decide
      rw [h0 j]
      exact this
    -- the half's other keys, its length and parent link
    have hgap' : Gap st'.data.dmem ha hks idx true true := gap_frame hgH hs1 fun j hj => by
      have hsj : slot true idx j ≠ idx ∧ slot true idx j ≤ 10 := by
        by_cases h' : idx ≤ j
        · rw [slot_true h']; omega
        · rw [slot_true' (by omega)]; omega
      refine ⟨fun t ht => ?_, fun t ht => ?_, fun u hu hin => ?_⟩
      · rw [off, addr_add]; exact hnl _ (by omega) (by omega) (by omega) (by omega)
      · rw [off, addr_add]; exact hnl _ (by omega) (by omega) (by omega) (by omega)
      · have hb' := (hsb _).1 ⟨j, hj, Clone.inRange_add hu⟩
        rcases hA1 _ hin with h'' | h''
        · exact (hbufH _ hb').1 h''
        · exact (hwd _ (hbufs _ hb').2).1 h''
    have hlenw : WordAt st'.data.dmem (off ha 538) 2 (hks.length + 1) := by
      have h78' : g' 78 = BitVec.ofNat 64 hks.length :=
        BitVec.eq_of_toNat_eq (by rw [g78, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
      have e : (Sym.un .trunc .W16 (.bin .add .W32 (.var 78) (.lit 1))).eval env =
          BitVec.ofNat 64 (hks.length + 1) := by
        show UnOp.apply .trunc .W16 (BinOp.apply .add .W32 (g' 78) (BitVec.ofNat 64 1)) = _
        rw [h78']
        exact trunc_succ _ (by omega)
      rw [← g80']
      simpa [off] using word16_wrote_sym hm e7 (o := 0) (by omega) (by omega) e wl
    have hpar' : ParAt st'.data.dmem ha hpar :=
      parAt_congr hpH hs1 (fun t ht => hnl t (by omega) (by omega) (by omega) (by omega))
        fun t ht => by rw [off, addr_add]; exact hnl _ (by omega) (by omega) (by omega) (by omega)
    have hnd : NodeAt st'.data.dmem 0 hpar nd :=
      nodeAt_leaf_of (by rw [List.length_insertIdx_of_le_length hidx]; omega)
        (by rw [List.length_insertIdx_of_le_length hidx]; exact hlenw) hpar' (gap_insert hidx hgap' hkey hval)
    -- the other half
    have hapo : ∀ p, InRange ha 544 p → ¬InRange oa 544 p := fun p h1 h2 => by
      have := (inRange_iff hnwh).mp h1
      have := (inRange_iff hnwo).mp h2
      unfold Apart at hapho
      omega
    obtain ⟨gO, lO, pO⟩ := side_keep hgO hlO hpO (by omega) hs1 fun p hp => by
      refine ⟨fun ho => ?_, fun hb' => ?_⟩
      · rcases hA1 p hp with h'' | h''
        · exact hapo p h'' ho
        · exact (hwd p ⟨_, hov, ho⟩).1 h''
      · have hb2 := (hsb p).2 hb'
        rcases hA1 p hp with h'' | h''
        · exact (hbufH p hb2).1 h''
        · exact (hwd p (hbufs p hb2).2).1 h''
    have hon : NodeAt st'.data.dmem 0 opar on :=
      nodeAt_leaf_of (by omega) lO pO fun j hj => by simpa only [slot_false] using gO j hj
    -- `self`'s length kept
    have hlenN : UsizeAt st'.data.dmem (off (reg m0 .rdi) 16) (fk f g kk).terms.length :=
      usizeAt_congr hs1 hlen1 fun t ht hin => by
        have hsr : InRange (reg m0 .rdi) 24 (off (reg m0 .rdi) 16 + BitVec.ofNat 64 t) := by
          rw [off, addr_add]; exact Clone.inRange_add (by omega)
        rcases hA1 _ hin with h'' | h''
        · exact world_not_self hpre hS hW ⟨_, hhv, h''⟩ hsr
        · exact (hC.xs _ ⟨_, List.mem_cons_self, hsr⟩).2.2 h''
    exact ⟨hs1.mono hA1, hnd, hon, hlenN⟩
  -- the climb's state, whatever the ghosts from 100 on
  obtain ⟨f1', -, -, -⟩ := findKey_spec m ks
  have hfk : (findKey m ks).2 = false := by rw [hf]
  have hfi : (findKey m ks).1 = i := by rw [hf]
  have hT : TermsSorted T.entries := by rw [hTe]; exact hso
  have hHe : H0 = 0 + cx.length := shape_unique (shape_of_nodeAt hT0)
    (hAr.1 ▸ plug_shape hPS (shape_of_nodeAt hn0))
  have hmidk : ks.getD (midOld i) kv = ks[mid] := by
    rw [List.getD_eq_getElem?_getD, ← hmid, List.getElem?_eq_getElem hmk, Option.getD_some]
  have hkup : KeyBuf d0.dmem (ks.getD (midOld i) kv) := by
    have hk' := (gap_leaf hn0 0 mid hmk).1
    rw [slot_false] at hk'
    obtain ⟨⟨-, -, -, h1, h2, h3, h4⟩, h5⟩ := hk'
    rw [hmidk]
    exact ⟨h1, h2, h3, h4, h5⟩
  have hUpOf : ∀ {st' : MachineState}, Kept st.data.dmem st'.data.dmem → st'.data.df = false →
      SameOutside st.data.dmem st'.data.dmem (fun p => InRange ha 544 p ∨ scratchRet m0 S p) →
      NodeAt st'.data.dmem 0 hpar nd → NodeAt st'.data.dmem 0 opar on →
      UsizeAt st'.data.dmem (off (reg m0 .rdi) 16) (fk f g kk).terms.length →
      ∀ g'' : Nat → BitVec 64, (∀ j, j < 100 → g'' j = g' j) →
      Up rt S σ0 m0 f g tf tg 0 cx (halfL a ks i kv) (ks.getD (midOld i) kv) (halfR b ks i kv) [] g'' st'.data := by
    intro st' hk1 hdf' hs1 hnd hon hlenN g'' hg
    have hR : ∀ p, (InRange a 544 p ∨ InRange b 544 p ∨ scratchRet m0 S p) ∨ (InRange ha 544 p ∨ scratchRet m0 S p) →
        InRegions ((Node.mk a ks []).blocks ++ [(b, 544)] ++ []) p ∨ scratchRet m0 S p ∨ LenByte m0 p := by
      have ma : (a, 544) ∈ (Node.mk a ks []).blocks ++ [(b, 544)] ++ [] :=
        List.mem_append_left _ (List.mem_append_left _ (by rw [Clone.blocks_mk]; exact List.mem_cons_self))
      have mb : (b, 544) ∈ (Node.mk a ks []).blocks ++ [(b, 544)] ++ [] := by simp
      rintro p ((h' | h' | h') | h' | h')
      · exact .inl ⟨_, ma, h'⟩
      · exact .inl ⟨_, mb, h'⟩
      · exact .inr (.inl h')
      · rcases hha with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h'
        · exact .inl ⟨_, ma, h'⟩
        · exact .inl ⟨_, mb, h'⟩
      · exact .inr (.inl h')
    have hs := hs0.trans hs1
    have hWM := worldM_frame hpre hS hk0 (world_m hW) (hk.trans hk1) hdf' hs fun p hp => by
      rcases hR p hp with ⟨y, hy, hr⟩ | h' | h'
      · refine .inl ⟨y, ?_, hr⟩
        simp only [List.append_nil, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact List.mem_append_left _ (by show y ∈ T.blocks; rw [← hAr.1]; exact blocks_plug cx _ hPS.ok y hy)
        · exact hbv
      · exact .inr (.inl h')
      · obtain ⟨j, -, hj, rfl⟩ := h'
        exact .inr (.inr (Clone.inRange_add hj))
    have hkv : kv.1.block 8 = xs := hCl.2.2.1.symm
    -- the key going up, its words kept
    have hkup' : KeyBuf st'.data.dmem (ks.getD (midOld i) kv) := by
      obtain ⟨k1, k2, k3, k4, k5⟩ := hkup
      refine ⟨k1, k2, k3, k4, fun j hj => usizeAt_congr hs (k5 j hj) fun u hu hin => ?_⟩
      have hb : InBufs ks (off (ks.getD (midOld i) kv).1.ptr (8 * j) + BitVec.ofNat 64 u) := by
        rw [hmidk] at hj ⊢
        exact ⟨mid, hmk, by rw [off, addr_add]; exact Clone.inRange_add (by omega)⟩
      rcases hin with (h' | h' | h') | h' | h'
      · exact (hbufs _ hb).1 h'
      · exact hbufb _ hb h'
      · exact (hwd _ (hbufs _ hb).2).1 h'
      · exact (hbufH _ hb).1 h'
      · exact (hwd _ (hbufs _ hb).2).1 h'
    have hT11 : (Node.mk a ks []).entries.length = 11 := by
      simp [Clone.entries_mk, Node.weave, h11]
    refine ⟨t, h, kk, kb, m, c, T, σ, [(b, 544)] ++ xs, d0, .mk a ks [], xs, [(b, 544)], σ, decide (i ≤ 5), [], nd,
      got_congr hG fun j h1 h2 => hg j (by omega), hW, hk0, hAr.1, hPS, shape_of_nodeAt hn0, by rw [← hHe]; exact hH0,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [← List.append_assoc] at hWM; rw [List.append_nil]; exact hWM, hk0.trans
          (hk.trans hk1),
      hs.mono fun p hp => (hR p hp).imp_right (Or.imp_right Or.inl), hlenN, ?_, ?_, hkup',
      fun _ => ⟨full_halfL a ks h11 hi11 kv, full_halfR b ks h11 hi11 kv⟩, ?_, trivial, rfl, rfl,
      by show (hks.insertIdx idx kv).length ≤ 11; rw [List.length_insertIdx_of_le_length hidx]; omega,
      by rw [hg 73 (by omega), g73]; rfl, ?_⟩
    · rw [halves_entries a b ks h11 hi11 kv, ← hfi]
      have := vacant_entries hAr hT hfk 0
      rwa [zero_add] at this
    · obtain ⟨L, R, hLR⟩ := ctxEntries_split cx hPS.ok
      have := vacant_entries hAr hT hfk 0
      rw [← this, ← hAr.1, plug_entries, hLR, hLR, Clone.entries_mk]
      simp [Node.weave, List.length_insertIdx_of_le_length (show (findKey m ks).1 ≤ (ks.map (·.2)).length by
        rw [hfi, List.length_map]; omega)]
      omega
    · intro h0
      rw [← hAr.1, List.eq_nil_of_length_eq_zero (show cx.length = 0 by omega)]
      exact hT11.ge
    · have := halves_blocks a b ks h11 hi11 kv
      rwa [hkv] at this
    · unfold halfL; split <;> rfl
    · rw [hLR.1]; split
      · exact shape_of_nodeAt hnd
      · exact shape_of_nodeAt hon
    · rw [hLR.2]; split
      · exact shape_of_nodeAt hon
      · exact shape_of_nodeAt hnd
    · rw [hLR.1]
      rcases hside with ⟨-, -, rfl, -, -, -, hl⟩ | ⟨-, -, -, -, -, rfl, hl⟩
      · simp only [hl, ↓reduceIte]; exact hnd
      · simp only [hl, ↓reduceIte]; exact hon
    · rw [hLR.2]
      rcases hside with ⟨-, -, -, -, -, rfl, hl⟩ | ⟨-, -, rfl, -, -, -, hl⟩
      · simp only [hl, ↓reduceIte]; exact hon
      · simp only [hl, ↓reduceIte]; exact hnd
    · rw [hLR.1, hLR.2]
      by_cases hl : i ≤ 5 <;> simp [hl, plug]
    · rw [hg 62 (by omega), hg 28 (by omega)]
      have hlt : idx < (hks.insertIdx idx kv).length := by rw [List.length_insertIdx_of_le_length hidx]; omega
      exact ⟨hlt, List.getElem_insertIdx_self hlt⟩
  -- the leaf's parent word
  have hpa : ParAt st.data.dmem a (parOf cx) := by
    rcases hside with ⟨e1, -, e3, -⟩ | ⟨-, -, -, e4, -, e6', -⟩
    · rw [← e1, ← e3]; exact hpH
    · rw [← e4, ← e6']; exact hpO
  have hload : ∀ v, UsizeAt st.data.dmem a v → (Sym.load 8 0 8).eval env = BitVec.ofNat 64 v := fun v hv =>
    load_usize (by rw [Env.base_eq e8, g84, h30, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hv)
  have hparent : ∀ p j cx', cx = (p, j) :: cx' → (p.addr, 640) ∈ formBlocks (some T) ∧ Apart p.addr 640 a 544 := by
    intro p j cx' e
    obtain ⟨R, hR⟩ := plug_parent_perm (e ▸ hPS.ok) (.mk a ks [])
    have hTb : T.blocks.Perm ((p.addr, 640) :: ((Node.mk a ks []).blocks ++ R)) := by rw [← hAr.1, e]; exact hR
    have hpw' := (hTb.pairwise_iff fun h => apart_symm h).mp (List.pairwise_append.mp hpw).1
    have hm' : (a, 544) ∈ (Node.mk a ks []).blocks ++ R := List.mem_append_left _ (by
      rw [Clone.blocks_mk]; exact List.mem_cons_self)
    exact ⟨hTb.mem_iff.mpr List.mem_cons_self, (List.pairwise_cons.mp hpw').1 _ hm'⟩
  -- the bytes written: the frame's, or the half's, outer memory or the heap part
  have hcov67 : ∀ (q : Nat × Nat × Nat) (b' : BitVec 64) (sz : Nat) (p : BitVec 64),
      ((q.1 = 6 ∧ q.2.2 ≤ 288) ∨ (q.1 = 7 ∧ q.2.2 ≤ 2)) → env.regions[q.1]? = some (b', sz) →
      b'.toNat + q.2.1 ≤ p.toNat → p.toNat < b'.toNat + q.2.2 → ∀ G,
      Hp σ0 m0 G p ∨ Out 368 (xs0 m0 tf) σ0 S m0 p ∨ Unm m0 p := by
    intro q b' sz p hq hb' h1 h2 G
    have hin : InRange ha 544 p := by
      have hnw := hnwh
      unfold NoWrap at hnw
      refine (inRange_iff hnwh).mpr ?_
      rcases hq with ⟨h6, hq2⟩ | ⟨h7, hq2⟩
      · rw [h6, e6, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        omega
      · rw [h7, e7, Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        omega
    exact (world_out hW ⟨_, hhv, hin⟩ (g' := G)).elim (fun h => .inr (.inl h)) .inl
  have hk1of : ∀ {Sy : SState} {st' : MachineState}, Match env Sy st'.data → Kept st.data.dmem st'.data.dmem :=
    fun hm => hm.kept_ro hA.wf
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wLs8 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨_, hcd, _⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st' ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the middle key's capacity `2^64 - 1`: more than a capacity can be
    exfalso
    have h1 : CmpOp.apply .eq .W64 (g' 68) (BitVec.ofNat 64 18446744073709551615) = true := hcd.1
    rw [eq64, beq_iff_eq] at h1
    have hc63 := hkup.2.1
    rw [hmidk] at hc63
    have hc : (g' 68).toNat < 2 ^ 63 := by
      rw [g68, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hc63
    rw [h1] at hc
    exact absurd hc (by decide)
  · -- no parent: the root splits
    have hz : (Sym.load 8 0 8).eval env = 0 := (zero_test (.load 8 0 8) hcd.1).mp rfl
    obtain ⟨hs1, hnd', hon', hlenN⟩ := hafter hm (l1 := l785) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    have hcx : cx = [] := by
      rcases hcx : cx with _ | ⟨⟨p, j⟩, cx'⟩
      · rfl
      · exfalso
        have hu : UsizeAt st.data.dmem a p.addr.toNat := by have := hpa; rw [hcx] at this; exact this.1
        have hne := world_blk_ne hW (List.mem_append_left _ (hparent p j cx' hcx).1)
        rw [hload _ hu, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hz
        exact hne hz
    set g'' := gOf σRp0 env with hg''
    have hg : ∀ j, j < 100 → g'' j = g' j := fun j hj => by rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have hUp := hUpOf (hk1of hm) ((df_leaf hm).trans hdf) hs1 hnd' hon' hlenN g'' hg
    rw [hcx] at hUp
    refine .done _ (.inl ⟨g'', At2.nextOut hA hm hpc (B := rp0) (σ := σRp0) (p := 6) (lim := l785 ++ limS8)
      (by decide +kernel) (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by cases hq) (fun q hq => by cases hq) ?_
      ⟨halfL a ks i kv, ks.getD (midOld i) kv, halfR b ks i kv, hUp, ?_, ?_, ?_, ?_, ?_⟩, mu_rank rfl (by simp [Pos.Ok])
          (by decide)⟩)
    · have hsplit : ∀ q ∈ ls8.dirty ++ (l785 ++ limS8), (q.1 = 6 ∧ q.2.2 ≤ 288) ∨ (q.1 = 7 ∧ q.2.2 ≤ 2) ∨
          q ∈ ([(0, 0, 368), (5, 0, 24)] ++ l785 : List (Nat × Nat × Nat)) := by decide +kernel
      rintro p (⟨q, hq, b', sz, hb', h1, h2⟩ | h')
      · rcases hsplit q hq with hq' | hq' | hq'
        · exact .inr (hcov67 q b' sz p (.inl hq') hb' h1 h2 g'')
        · exact .inr (hcov67 q b' sz p (.inr hq') hb' h1 h2 g'')
        · exact .inl (covered_all (σ := σRp0) (ex := []) (fun _ _ => rfl) (by decide +kernel)
              ⟨q, hq', b', sz, hb', h1, h2⟩)
      · exact .inr (.inl h')
    · show g' 65 = _; unfold halfR; split <;> rfl
    · show g' 69 = _; rw [hmidk]; exact g69
    · show g' 70 = _; rw [hmidk]; exact g70
    · show g' 68 = _; rw [hmidk]; exact g68
    · show Limbs _ (g' 81) (g' 82) (g' 83); rw [hmidk]; exact hLimbs
  · -- a parent: the climb
    have hnz : (Sym.load 8 0 8).eval env ≠ 0 := fun h0 => by
      have := (zero_test (.load 8 0 8) hcd.1).mpr h0; cases this
    obtain ⟨hs1, hnd', hon', hlenN⟩ := hafter hm (l1 := l471) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨p, j, cx', hcx⟩ : ∃ p j cx', cx = (p, j) :: cx' := by
      rcases hcx : cx with _ | ⟨⟨p, j⟩, cx'⟩
      · exfalso
        have hu : UsizeAt st.data.dmem a 0 := by have := hpa; rw [hcx] at this; exact this
        exact hnz (hload _ hu)
      · exact ⟨p, j, cx', rfl⟩
    obtain ⟨hpT, hpa'⟩ := hparent p j cx' hcx
    have hu : UsizeAt st.data.dmem a p.addr.toNat := by have := hpa; rw [hcx] at this; exact this.1
    set g'' := gOf σU0 env with hg''
    have hg : ∀ j, j < 100 → g'' j = g' j := fun j hj => by rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    have g100 : g'' 100 = p.addr := by
      show (Sym.load 8 0 8).eval env = _; rw [hload _ hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have g101 : g'' 101 = a := h30
    have g165 : g'' 165 = off a 536 := by
      show BinOp.apply .add .W64 (g' 30) (BitVec.ofNat 64 536) = _; rw [add_eq, h30]
    have hUp := hUpOf (hk1of hm) ((df_leaf hm).trans hdf) hs1 hnd' hon' hlenN g'' hg
    rw [hcx] at hUp
    have e6u : (u.regions g'')[6]? = some (g'' 100, 640) := rfl
    have e7u : (u.regions g'')[7]? = some (g'' 165, 2) := rfl
    have hnwa' := hnwa
    unfold NoWrap at hnwa'
    have hap7 : Apart p.addr 640 (off a 536) 2 := by
      unfold Apart at hpa' ⊢; rw [off, toNat_add_ofNat _ _ (by omega)]; omega
    have key : ∀ r b' sz, 6 ≤ r → (u.regions g'')[r]? = some (b', sz) →
        (r = 6 ∧ b' = p.addr ∧ sz = 640) ∨ (r = 7 ∧ b' = off a 536 ∧ sz = 2) := by
      intro r b' sz hr hb'
      have := regions_lt (B := u.toCut) hb'
      have : u.rs.length = 8 := rfl
      obtain h6 | h7 : r = 6 ∨ r = 7 := by omega
      · rw [h6, e6u, Option.some.injEq, Prod.mk.injEq, g100] at hb'
        exact .inl ⟨h6, hb'.1.symm, hb'.2.symm⟩
      · rw [h7, e7u, Option.some.injEq, Prod.mk.injEq, g165] at hb'
        exact .inr ⟨h7, hb'.1.symm, hb'.2.symm⟩
    have hfr : Fresh2 m0 st'.data (Out 368 (xs0 m0 tf) σ0 S m0) u g'' 6 :=
      fresh2_kept (fresh_world_rw hpre hS hk0 hW (B := u) (by decide +kernel) ((hg 17 (by omega)).trans h17)
        ((hg 5 (by omega)).trans h5)
        ⟨(hg 18 (by omega)).trans h18, (hg 19 (by omega)).trans h19, (hg 20 (by omega)).trans h20,
          (hg 21 (by omega)).trans h21⟩
        (fun r hr b' sz hb' => by
          rcases key r b' sz hr hb' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact ⟨by decide, by decide, _, List.mem_append_left _ hpT, 0, by omega, (BitVec.add_zero _).symm⟩
          · exact ⟨by decide, by decide, _, hav, 536, by omega, rfl⟩)
        (fun r r2 hr hr2 hne b' sz b2 sz2 hb' hb2 => by
          rcases key r b' sz hr hb' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases key r2 b2 sz2 hr2 hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact absurd rfl hne
          · exact hap7
          · exact apart_symm hap7
          · exact absurd rfl hne))
      (hk.trans (hk1of hm))
    refine .done _ (.inr ⟨g'', At2.nextOut hA hm hpc (B := u) (σ := σU0) (p := 6) (lim := l471 ++ limS8)
      (by decide +kernel) hfr ?_ (fun q hq => by cases hq) ?_
      ⟨p, j, cx', halfL a ks i kv, ks.getD (midOld i) kv, halfR b ks i kv, ?_, g100, ?_, ?_, ?_, ?_⟩, mu_rank rfl
          (by simp [Pos.Ok]) (by decide)⟩)
    · intro q hq
      simp only [u, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      show g'' 101 = g'' 165 + BitVec.ofInt 64 (-536)
      rw [g101, g165, off, BitVec.add_assoc,
        show BitVec.ofNat 64 536 + BitVec.ofInt 64 (-536) = 0#64 by decide, BitVec.add_zero]
    · have hsplit : ∀ q ∈ ls8.dirty ++ (l471 ++ limS8), (q.1 = 6 ∧ q.2.2 ≤ 288) ∨ (q.1 = 7 ∧ q.2.2 ≤ 2) ∨
          q ∈ ([(0, 0, 368), (5, 0, 24)] ++ l471 : List (Nat × Nat × Nat)) := by decide +kernel
      rintro p' (⟨q, hq, b', sz, hb', h1, h2⟩ | h')
      · rcases hsplit q hq with hq' | hq' | hq'
        · exact .inr (hcov67 q b' sz p' (.inl hq') hb' h1 h2 g'')
        · exact .inr (hcov67 q b' sz p' (.inr hq') hb' h1 h2 g'')
        · exact .inl (covered_all (σ := σU0) (ex := []) (fun _ _ => rfl) (by decide +kernel)
              ⟨q, hq', b', sz, hb', h1, h2⟩)
      · exact .inr (.inl h')
    · exact (show (g'' 103).toNat = 0 from rfl) ▸ hUp
    · refine g101.trans ?_; unfold halfL; split <;> rfl
    · show g' 65 = _; unfold halfR; split <;> rfl
    · exact g165.trans (by rw [← g101])
    · refine ⟨?_, ?_, ?_, ?_⟩
      · show g' 68 = _; rw [hmidk]; exact g68
      · show g' 69 = _; rw [hmidk]; exact g69
      · show g' 70 = _; rw [hmidk]; exact g70
      · show Limbs _ (g' 81) (g' 82) (g' 83); rw [hmidk]; exact hLimbs

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
