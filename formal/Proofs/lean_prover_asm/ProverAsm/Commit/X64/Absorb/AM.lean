module

public import ProverAsm.Commit.X64.Absorb.AI

/-!
# `MerkleBuilder::absorb`: a chunk's tops into the tree

After chunk `k`'s climb to the cut, `memcpy` copies its `c >> cut` tops from the scratch into their slots of
the tree's level `cut` (`cM_tops`, to `cM`): the builder is the model's after chunk `k` (`cutSt (k + 1)`).
The model's climb writes the levels `1 ..= cut` only, of level `cut` the chunk's tops only
(`climb_nodes_above`, `climb_nodes_top`); the tops' slots are the nodes' buffer plus `32` times their index
(`tops_apply`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open ProverAsm.Statement (BufAt stackOf TableAt tableRegions)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.Keccak (lanesOf)

set_option Elab.async false

@[expose] public section

/-! ## The model -/

/-- A climb from level `0` writes no level above its height. -/
theorem climb_nodes_above (s : Builder) (f n : Nat) :
    ∀ t j i, t < j → (s.climb keccakF1600 0 f n t).nodes j i = s.nodes j i
  | 0, _, _, _ => rfl
  | t + 1, j, i, h => by
    rw [climb_succ, climbLevel_nodes, Nat.zero_add]
    split
    · omega
    · exact climb_nodes_above s f n t j i (by omega)

/-- A climb from level `0` of height `t ≥ 1` writes of level `t` only the parents `f >> t ..` of its nodes. -/
theorem climb_nodes_top (s : Builder) (f n t i : Nat)
    (hi : i < f >>> (t + 1) ∨ f >>> (t + 1) + n >>> (t + 1) ≤ i) :
    (s.climb keccakF1600 0 f n (t + 1)).nodes (t + 1) i = s.nodes (t + 1) i := by
  rw [Nat.shiftRight_add, Nat.shiftRight_add] at hi
  rw [climb_succ, climbLevel_nodes, Nat.zero_add, ← Nat.shiftRight_one, ← Nat.shiftRight_one]
  split
  · omega
  · exact climb_nodes_above s f n t (t + 1) i (by omega)

/-- A climb from level `0` of height `t + 1` writes, from level `t + 1` up, its tops only. -/
theorem climb_nodes_out (s : Builder) (f n t j i : Nat) (hj : t + 1 ≤ j)
    (hi : ¬(j = t + 1 ∧ f >>> (t + 1) ≤ i ∧ i < f >>> (t + 1) + n >>> (t + 1))) :
    (s.climb keccakF1600 0 f n (t + 1)).nodes j i = s.nodes j i := by
  rcases Nat.lt_or_ge (t + 1) j with h | h
  · exact climb_nodes_above s f n (t + 1) j i h
  · obtain rfl : j = t + 1 := by omega
    exact climb_nodes_top s f n t i (by omega)

/-- The builder after chunk `k`: chunk `k`'s climb to the cut of the builder before it. -/
theorem cutSt_succ (st : Builder) (first : Nat) (xs : List K) (c k : Nat) :
    cutSt st first xs c (k + 1) = (cutSt st first xs c k).climb keccakF1600 0 (first + k * c) c st.cut := by
  rw [cutSt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, scratchStep, cutSt_cut]

/-! ## The tops' slots -/

/-- **The tops' slots**: the nodes' buffer `np` plus `32` times the tops' index, `(f >> cut) + m kk`; the flat
start of the cut, from `N`'s count, is the buffer's own. -/
theorem tops_apply {np N f m kk : BitVec 64} {cut : Nat} (hcut : cut ≤ 8)
    (h : 32 * ((f.toNat >>> cut) + m.toNat * kk.toNat) < 2 ^ 64) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 np (BinOp.apply .shl .W64 (BinOp.apply .sub .W64
      (BinOp.apply .shr .W64 (BinOp.apply .add .W64 N N) (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 cut)))
      (BinOp.apply .shr .W64 (BinOp.apply .add .W64 N N)
        (BinOp.apply .and .W32 (BitVec.ofNat 64 cut) (BitVec.ofNat 64 63)))) (BitVec.ofNat 64 5)))
      (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 f
        (BinOp.apply .and .W32 (BitVec.ofNat 64 cut) (BitVec.ofNat 64 63))) (BitVec.ofNat 64 5))
        (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 m kk) (BitVec.ofNat 64 5))) =
      np + BitVec.ofNat 64 (32 * ((f.toNat >>> cut) + m.toNat * kk.toNat)) := by
  have he : UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 cut) =
      BinOp.apply .and .W32 (BitVec.ofNat 64 cut) (BitVec.ofNat 64 63) := by
    interval_cases cut <;> rfl
  have hs : BinOp.apply .and .W32 (BitVec.ofNat 64 cut) (BitVec.ofNat 64 63) = BitVec.ofNat 64 cut := by
    interval_cases cut <;> rfl
  rw [he, hs]
  have h0 : BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 N N)
      (BitVec.ofNat 64 cut)) (BinOp.apply .shr .W64 (BinOp.apply .add .W64 N N) (BitVec.ofNat 64 cut)))
      (BitVec.ofNat 64 5) = 0 := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.sub_self, BitVec.zero_shiftLeft]
    rfl
  rw [h0]
  have hq : (BinOp.apply .shr .W64 f (BitVec.ofNat 64 cut)).toNat = f.toNat >>> cut :=
    shr_apply_toNat _ (by omega)
  have hm : (BinOp.apply .mul .W64 m kk).toNat = m.toNat * kk.toNat := mul_apply_toNat (by omega)
  have h1 := shl5_toNat (BinOp.apply .shr .W64 f (BitVec.ofNat 64 cut)) (by rw [hq]; omega)
  have h2 := shl5_toNat (BinOp.apply .mul .W64 m kk) (by rw [hm]; omega)
  rw [hq] at h1
  rw [hm] at h2
  generalize BinOp.apply .shl .W64 (BinOp.apply .shr .W64 f (BitVec.ofNat 64 cut)) (BitVec.ofNat 64 5) = A at h1 ⊢
  generalize BinOp.apply .shl .W64 (BinOp.apply .mul .W64 m kk) (BitVec.ofNat 64 5) = B at h2 ⊢
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  show (np + (0 : BitVec 64) + (A + B)).toNat = _
  rw [show np + (0 : BitVec 64) = np from BitVec.add_zero np, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, h1, h2,
    Nat.mod_eq_of_lt (show 32 * (f.toNat >>> cut) + 32 * (m.toNat * kk.toNat) < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 32 * (f.toNat >>> cut + m.toNat * kk.toNat) < 2 ^ 64 by omega), Nat.mul_add]

/-- A level copied: its nodes' bytes from `X` at `T`. -/
theorem LevelAt.copy {d d' : DataMem} {s : Builder} {j f m : Nat} {X T : BitVec 64} (h : LevelAt d s j f m X)
    (hc : BytesAt d' T (NativeRustcX64.bytesOf d X (32 * m))) : LevelAt d' s j f m T := by
  intro i hi
  obtain ⟨v, hv, hb⟩ := h i hi
  refine ⟨v, hv, fun u hu => ?_⟩
  rw [length_digestBytes] at hu
  rw [addr_add, hc _ (by rw [length_bytesOf']; omega)]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [← addr_add, hb u (by rw [length_digestBytes]; exact hu)]
  rfl

/-- At `cM`, after chunk `k`'s tops: the builder after chunk `k`, chunk `k + 1`'s index (ghost 46), rows (47)
and bytes left (45). -/
def PM [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat)
    (xs : List K) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB rt S lanes σ0 m0 X Y st np up ups fp done first xs (cutSt st first xs (g 23).toNat (k + 1)) g d ∧
    ChunkG m0 xs g (k + 1) 46 47 45 ∧ k + 1 ≤ (g 20).toNat / (g 23).toNat

/-- **A chunk's tops**: chunk `k`'s first leaf `f = first + k c` and its `c = 2^q` leaves, a multiple of
`2^cut`: its tops at level `cut` are `f >> cut = (first >> cut) + k (c >> cut)` on, inside the level. -/
theorem tops_index {first c k cut q : Nat} (hc : c = 2 ^ q) (hcq : cut ≤ q) :
    (first + k * c) >>> cut = first >>> cut + k * (c >>> cut) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.add_div_of_dvd_left (Nat.dvd_mul_left_of_dvd (hc ▸ Nat.pow_dvd_pow 2 hcq) k),
    Nat.mul_div_assoc _ (hc ▸ Nat.pow_dvd_pow 2 hcq)]


section
variable [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

omit [Kraken.Labels] in
/-- **The slot of a node of the cut tree from the cut up**, by address: `np` plus `32` times its flat index,
which is below `2^(K - cut)` exactly at level `cut`. -/
theorem slot_index {K j i : Nat}
    (hK : st.numLeaves = 2 ^ K) (hcj : st.cut ≤ j) (hjK : j ≤ K) (hi : i < 2 ^ (K - j)) :
    (j = st.cut → flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i = i) ∧
    (st.cut < j → 2 ^ (K - st.cut) ≤ flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i) ∧
    flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i < (2 * st.numLeaves) >>> st.cut - 1 := by
  have hsl := slot_lt (k := K) hcj hjK (by rw [shift_pow hjK]; exact hi)
  rw [← hK] at hsl
  refine ⟨fun hj => by subst hj; omega, fun hj => ?_, hsl⟩
  rw [hK, flatStart_sub hcj (by omega)]
  have h1 : 2 ^ (K + 1 - j) ≤ 2 ^ (K - st.cut) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ (K + 1 - st.cut) = 2 * 2 ^ (K - st.cut) := by
    rw [show K + 1 - st.cut = (K - st.cut) + 1 by omega, Nat.pow_succ]; omega
  omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **Chunk `k`'s tops into the tree**: from `cK` after the climb's last level, `memcpy` of the tops from the
scratch into their slots, to `cM` with the builder after chunk `k`; under any step relation `memcpy`'s contract holds under. -/
theorem cM_topsR {tr : MachineState → (MachineState → Prop) → Prop} (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sm : Nat} (hSm : Sm + fsz ≤ S) (hmc : MemcpyR σ0 S m0 st np first xs tr Sm) {kc t : Nat}
    {g : Nat → BitVec 64} {s0 s1 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cK
      (PK rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc t) g s0)
    (hm : Match (cK.envAt k g s0.data) wK.S1 s1.data)
    (hc : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 43) (.lit 1)) (.lit 0))).eval (cK.envAt k g s0.data) = false)
    (hpc : Stop.Ok (cK.envAt k g s0.data) k s1 (.call "memcpy" 208)) :
    Eventually tr (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cM
      (PM rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc) g' s) s1 := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hPH, htc, h43, h42, h44, hbufs, hclimb⟩ := hA.p
  obtain ⟨hPB, ⟨h33, h34, h35⟩, hkn⟩ := id hPH
  obtain ⟨hd, h24f, hdf, hsh, hbl, ⟨hc0, h32, h30, h31, h36, h37⟩, hon, hkx, hB⟩ := id hPB
  obtain ⟨hlanes, ⟨K, hK, hK62⟩, hcutK, hleaf, -, u248, u256, u264, -, u320, hnwN, hmapN, -⟩ := apre_b h
  have hcut8 : st.cut ≤ 8 := (apre_flags h).1
  -- the last level
  have htc' : t + 1 = st.cut := by
    simp only [SBool.eval, Sym.eval] at hc
    change (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 43) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = false at hc
    rw [eq_apply] at hc
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat, Bool.not_eq_false',
      decide_eq_true_eq] at hc
    rw [h43] at hc
    omega
  -- the chunk's numbers
  obtain ⟨q, hcq, hcutq, hq8, hfq⟩ := chunk_shape hsh hbl hc0 hcut8 kc
  rw [← htc'] at hcutq
  obtain ⟨-, h22, h20, h23, hmul, -⟩ := id hsh
  obtain ⟨hpow, -, hal, hfn, -⟩ := id hbl
  generalize hcdef : (g 23).toNat = c at hcq hfq h42 h44 hclimb h31 h37 hkn h23 hPH hPB
  generalize hndef : (g 20).toNat = n at hkn h23 hpow hal hfn h20 hmul
  have hc0' : 0 < c := by rw [hcq]; exact Nat.two_pow_pos _
  have hkc : (kc + 1) * c ≤ n := by
    have := Nat.div_mul_le_self n c
    have := Nat.mul_le_mul_right c (show kc + 1 ≤ n / c by omega)
    omega
  have hdc : 2 ^ (t + 1) ∣ c := hcq ▸ Nat.pow_dvd_pow 2 hcutq
  have hnN : st.numLeaves = 2 ^ K := hK
  generalize hw : c >>> (t + 1) = w at h42 h44
  have hw0 : 0 < w := by
    rw [← hw, Nat.shiftRight_eq_div_pow]; exact Nat.div_pos (Nat.le_of_dvd hc0' hdc) (Nat.two_pow_pos _)
  have hwc : w ≤ 256 := by
    rw [← hw, Nat.shiftRight_eq_div_pow]
    exact Nat.le_trans (Nat.div_le_self _ _) (hcq ▸ Nat.pow_le_pow_right (by decide) hq8)
  have hF : (first + kc * c) >>> (t + 1) = first >>> (t + 1) + kc * w := by rw [← hw]; exact tops_index hcq hcutq
  generalize hFdef : first >>> (t + 1) + kc * w = F at hF
  -- the tops inside level `cut`
  have hfirstN : first + kc * c + c ≤ st.numLeaves := by rw [Nat.succ_mul] at hkc; omega
  have hFw : F + w ≤ 2 ^ (K - (t + 1)) := by
    have e1 : (first + kc * c + c) >>> (t + 1) = F + w := by
      rw [show first + kc * c + c = first + (kc + 1) * c by rw [Nat.succ_mul]; omega, tops_index hcq hcutq,
        Nat.succ_mul, hw, ← hFdef]; omega
    have e2 : (first + kc * c + c) >>> (t + 1) ≤ st.numLeaves >>> (t + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hfirstN
    rw [e1, hnN, shift_pow (by rw [hnN, Nat.log2_two_pow] at hcutK; omega)] at e2
    exact e2
  have hL2 : (2 * st.numLeaves) >>> st.cut = 2 * 2 ^ (K - (t + 1)) := by
    have hcK : t + 1 ≤ K := by rw [hnN, Nat.log2_two_pow] at hcutK; omega
    rw [← htc', hnN, show 2 * 2 ^ K = 2 ^ (K + 1) by rw [Nat.pow_succ]; omega, shift_pow (by omega),
      show K + 1 - (t + 1) = (K - (t + 1)) + 1 by omega, Nat.pow_succ]; omega
  obtain ⟨hout, hnwO, hO, hapO, hoffO, hapC⟩ := out_facts h (o := F) (n := w) hw0
    (by rw [hL2]; have := Nat.two_pow_pos (K - (t + 1)); omega)
  have h32F : 32 * (F + w) < 2 ^ 64 := by
    unfold NoWrap at hnwN; rw [hL2] at hnwN; have := Nat.two_pow_pos (K - (t + 1)); omega
  generalize htops : np + BitVec.ofNat 64 (32 * F) = tops at hout hnwO hO hapO hoffO hapC
  -- the walk to the call
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb0' : (cK.envAt k g s0.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
    rw [hreg]; rfl
  have hb1 : (cK.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have hDB : DirtyB fsz 328 288 312 cK = true := by decide
  have hnwP : (reg m0 .rdi).toNat + 328 ≤ 2 ^ 64 :=
    (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  have hleafS : SameOutside s0.data.dmem s1.data.dmem (scratchRet m0 S) := same_leaf hrt hS hA rfl hm eM_ww
  have hk1 : Kept s0.data.dmem s1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem s1.data.dmem := hA.kept.trans hk1
  have hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      s1.data.dmem.get? a = m0.dmem.get? a := fun a ha hno =>
    (hleafS a ha.2.2.1).trans (mineB_kept hrt hS hA hDB ha fun hb => hno (once_of_lt hnwP hb))
  have lw : ∀ {o v : Nat}, o + 8 ≤ 328 → (o + 8 ≤ 288 ∨ 312 ≤ o) → UsizeAt m0.dmem (off (reg m0 .rdi) o) v →
      (cK.envAt k g s0.data).load 1 o 8 = BitVec.ofNat 64 v := fun ho ho' hu =>
    load_mineB hrt hS hA hDB hb1 hnwP ho ho' hu (p_mine8 h ho)
  have l264 : (cK.envAt k g s0.data).load 1 264 1 = BitVec.ofNat 64 (t + 1) := by
    apply load_of_wordAt
    rw [Env.base_eq hb1]
    have hw1 := wordAt_of_usizeAt u264 (n := 1) (by omega) (by rw [← htc']; omega)
    rw [← htc'] at hw1
    exact hw1.of_agree fun i hi => by
      simp only [off]; rw [addr_add]
      exact mineB_kept hrt hS hA hDB (p_mine h (show 264 + i < 328 by omega))
        (builder_out hnwP (by omega) (by omega))
  have hrsp : rspOf s1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf s1.data = _ from hm.regs .rsp _ wK_call_regs.2.2.2]
    exact (eval_ptr hb0' 0).trans (BitVec.add_zero _)
  have hrsi : reg s1.data .rsi = g 39 := hm.regs .rsi _ wK_call_regs.2.1
  have hrdx : (reg s1.data .rdx).toNat = 32 * w := by
    rw [show reg s1.data .rdx = _ from hm.regs .rdx _ wK_call_regs.2.2.1]; exact h44
  have hrdi : reg s1.data .rdi = tops := by
    rw [show reg s1.data .rdi = _ from hm.regs .rdi _ wK_call_regs.1]
    simp only [topsSym, Sym.eval]
    rw [lw (o := 248) (by omega) (.inl (by omega)) u248, lw (o := 256) (by omega) (.inl (by omega)) u256,
      lw (o := 320) (by omega) (.inr (by omega)) u320, l264, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← htc']
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 np _) (BinOp.apply .add .W64
      (BinOp.apply .shl .W64 (BinOp.apply .shr .W64 (g 4) _) _) (BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (g 42) (g 33)) _)) = _
    have hf4 : (g 4).toNat = first := by rw [show g 4 = reg m0 .rsi from hA.fixed.regs .rsi]; exact apre_first h
    have hFn : (g 4).toNat >>> (t + 1) + (g 42).toNat * (g 33).toNat = F := by
      rw [hf4, h42, h33, Nat.mul_comm w, hFdef]
    rw [tops_apply (by omega) (by rw [hFn]; omega), hFn, htops]
  -- the scratch's level `cut` and `memcpy`'s entry state
  obtain ⟨hbY, hYT, -, hYr⟩ := bufs_facts hrt (Sc := 0) (by omega) hk0 hrsp hbufs.swap (n := 32 * w) (n' := 32 * w)
    (by omega) (by omega) (by omega) (by omega)
  have hTY : Apart tops (32 * w) (g 39) (32 * w) :=
    apart_symm ((bufs_facts hrt (Sc := 0) (by omega) hk0 hrsp hbufs.swap (n := 32 * w) (n' := 32 * w)
      (by omega) (by omega) (by omega) (by omega)).2.2.1 hoffO)
  have hPc : MemcpyPre s1.data ∧ StackOk s1.data Sm ∧ s1.data.df = false := by
    refine ⟨?_, stackOk_callee hrt hSm hk0 hrsp, (df_leaf hm).trans hdf⟩
    simp only [MemcpyPre, hrdi, hrsi, hrdx]
    refine ⟨stackOk_callee hrt (by omega) hk0 hrsp, fun i hi => hk0 _ (hO _ (Runtime.inRange_add hi)).2.2.2.1,
      hbY.1, hnwO, hbY.2.1, hTY, ?_⟩
    have := hoffO.2
    unfold Apart at this ⊢
    rw [hrsp, toNat_sub_ofNat (by omega)]
    rw [toNat_sub_ofNat hS0] at this
    omega
  -- the runtime at the call
  have hX : ∀ a, Xa m0 st np up ups fp a → ¬scratchRet m0 S a := fun a => xa_off h
  have hregOk : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cK.envAt k g s0.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xa m0 st np up ups fp) fsz b n := fun r b n hr => by
    rw [hreg] at hr
    exact aregs_ok h (List.mem_of_getElem? hr)
  obtain ⟨σ, fl, hσ, -, hol0, -, -, hnone, hsome, -⟩ := id hon
  have hσ1 : RtIn rt σ0 m0 (Xa m0 st np up ups fp) σ s1.data :=
    rtIn_leaf hrt hS hX hA hregOk hm eM_ww (by decide) (got_not_frame hrt hS hA rfl (by decide))
      ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun a ho => (hσ.2.2.2 a ho).imp_right (Or.imp_right False.elim)⟩
  -- the call's accesses, within `absorb`'s: the scratch, the block's band of the nodes
  have h16 : 16480 ≤ fsz + 8 := Nat.le_of_ble_eq_true rfl
  have hband : ∀ q, InRange tops (32 * w) q → bandAt st np first xs q := by
    intro q hq
    have hwn : (kc + 1) * w ≤ n >>> (t + 1) := by
      rw [← hw, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← Nat.mul_div_assoc _ hdc]
      exact Nat.div_le_div_right hkc
    rw [Nat.succ_mul] at hwn
    have htl := tops.isLt
    have hb : (np + BitVec.ofNat 64 (32 * (first >>> (t + 1)))).toNat = np.toNat + 32 * (first >>> (t + 1)) :=
      toNat_add_ofNat _ _ (by omega)
    show InRange (np + BitVec.ofNat 64 (32 * (first >>> st.cut)))
      (32 * ((8 * xs.length / st.leaves.rowBytes) >>> st.cut)) q
    rw [← htc', ← h20]
    exact inRange_sub hq (by rw [hb, hout]; omega) (by rw [hb, hout]; omega)
  have hacc : (∀ q, InRange (reg s1.data .rsi) (reg s1.data .rdx).toNat q ∨ scratchRet s1.data Sm q →
        absorbRd σ0 S m0 st np first xs q) ∧
      ∀ q, InRange (reg s1.data .rdi) (reg s1.data .rdx).toNat q ∨ scratch s1.data Sm q →
        absorbWr σ0 S m0 st np first xs q := by
    refine ⟨fun q hq => .inl ?_, fun q hq => ?_⟩
    · rcases hq with hq | hq
      · rw [hrsi, hrdx] at hq
        exact .inl (frame_scratch_of hrt hS (by have := (hYr q hq).1; omega) (by have := (hYr q hq).2; omega))
      · exact .inl (callee_stack hrt hSm hrsp hq).1
    · rcases hq with hq | hq
      · rw [hrdi, hrdx] at hq
        exact .inr (.inr (.inl (hband q hq)))
      · exact .inl (callee_stack hrt hSm hrsp (scratchRet_of_scratch hq)).1
  refine Eventually.monoR (At2.callR hA hm hpc hmc ⟨hPc.1, hPc.2.1, hPc.2.2, hacc⟩ rfl (B := cM) (σ := σM) (res := []) (resM := []) (p := 3)
    (lim := limF) (clim := []) (cp := []) (H' := fun _ _ => False)
    (P' := PM rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc)
    (Rc := fun a => scratch s1.data Sm a ∨ InRange tops (32 * w) a) eM_ok ?_) fun s hs => ⟨_, hs⟩
  intro st2 hq
  obtain ⟨⟨⟨dd, ⟨-, hby, hsa, hsv⟩, hsd⟩, hkept⟩, hdf2⟩ := hq
  dsimp only at hby hsa
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hsa
  have hfr : SameOutside s1.data.dmem st2.data.dmem (fun a => scratch s1.data Sm a ∨ InRange tops (32 * w) a) :=
    fun a ha => (hsd a fun hs => ha (.inl hs)).trans (hsa a fun ht => ha (.inr ht))
  refine ⟨⟨hfr.mono fun a ha => .inr (.inl ha), fun a ha => ha.elim
      (fun hs => .inl (callee_out hrt hSm hrsp hs).1) (fun ht => .inl (.inr (.inr (hO a ht).1))),
      fun r b nr hr i hi hrc => (hregOk r b nr hr).call_apart hrt hSm hX hσ1 hrsp
        (G := InRange tops (32 * w)) (fun a h => (hO a h).1) hi
        (hrc.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h))), hkept, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) eM_cov h))
      (fun h => .inr (.inl h)), ?_⟩
  -- the ghosts at `cM`
  have e : ∀ j, j ≤ 37 → gC σM [] [] (cK.envAt k g s0.data) st2.data j = g j := fun j hj => by
    show (sv σM j).eval _ = _
    unfold sv
    rw [show σM.lookup j = none by
      simp only [σM, List.lookup]
      repeat' (rw [show (j == _) = false by simp; omega])]
    rfl
  have e45 : gC σM [] [] (cK.envAt k g s0.data) st2.data 45 = BinOp.apply .sub .W64 (g 35) (g 31) := rfl
  have e46 : gC σM [] [] (cK.envAt k g s0.data) st2.data 46 = BinOp.apply .add .W64 (g 33) (BitVec.ofNat 64 1) :=
    rfl
  have e47 : gC σM [] [] (cK.envAt k g s0.data) st2.data 47 = BinOp.apply .add .W64 (g 31) (g 34) := rfl
  generalize gC σM [] [] (cK.envAt k g s0.data) st2.data = G at e e45 e46 e47 ⊢
  -- the model after chunk `kc`
  rw [hcdef] at hkx hB
  have hcK : t + 1 ≤ K := by rw [hnN, Nat.log2_two_pow] at hcutK; omega
  have hcut1 : cutSt st first xs c (kc + 1) =
      (cutSt st first xs c kc).climb keccakF1600 0 (first + kc * c) c (t + 1) := by
    rw [cutSt_succ, ← htc']
  have hout' : ∀ j i, t + 1 ≤ j → ¬(j = t + 1 ∧ F ≤ i ∧ i < F + w) →
      (cutSt st first xs c (kc + 1)).nodes j i = (cutSt st first xs c kc).nodes j i := fun j i hj hi => by
    rw [hcut1]; exact climb_nodes_out _ _ _ _ _ _ hj (by rw [hF, hw]; exact hi)
  -- the tops in memory: in the scratch at the call, copied into their slots
  have hso := hm.sameOutside_within hA.wf eM_ww96
  have hL1 : LevelAt s1.data.dmem (cutSt st first xs c (kc + 1)) (t + 1) F w (g 39) := by
    have hL0 := hclimb
    unfold ClimbAt at hL0
    rw [hF, hw, ← hcut1] at hL0
    refine hL0.of_agree fun i hi u hu => hso _ fun ha => ?_
    have h1 := inLim_frame (n := 96) hrt hS hb0' ha
    have h2 := hYr _ (Runtime.inRange_add (a := g 39) (show 32 * i + u < 32 * w by omega))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h1
    omega
  have hLt : LevelAt st2.data.dmem (cutSt st first xs c (kc + 1)) (t + 1) F w tops :=
    (hL1.copy hby).of_agree fun i hi u hu => hsd _ fun hs => (hO (tops + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 u) (by
      rw [addr_add]; exact Runtime.inRange_add (show 32 * i + u < 32 * w by omega))).2.2.2.2
      (callee_stack hrt hSm hrsp (scratchRet_of_scratch hs)).1
  -- memory off the stack and the tops as before the call
  have hst2 : ∀ a, ¬scratchRet m0 S a → ¬InRange tops (32 * w) a → st2.data.dmem.get? a = s0.data.dmem.get? a :=
    fun a hs ho => (hfr a fun h' => h'.elim (fun h' => hs (callee_stack hrt hSm hrsp (scratchRet_of_scratch h')).1)
      ho).trans (hleafS a hs)
  have hnotB : ∀ i < 328, ¬InRange tops (32 * w) (reg m0 .rdi + BitVec.ofNat 64 i) :=
    fun i hi => not_inRange_of_apart (show NoWrap (reg m0 .rdi) builderBytes from hnwP) hnwO (apart_symm hapO) hi
  -- the slots by address
  have hnwN' := hnwN
  unfold NoWrap at hnwN'
  rw [hL2] at hnwN'
  have hsa : ∀ sl u, 32 * sl + u < 32 * (2 * 2 ^ (K - (t + 1)) - 1) →
      (off np (32 * sl) + BitVec.ofNat 64 u).toNat = np.toNat + 32 * sl + u := fun sl u h => by
    unfold off; rw [addr_add, toNat_add_ofNat _ _ (by omega)]; omega
  have hnot : ∀ sl u, u < 32 → sl < 2 * 2 ^ (K - (t + 1)) - 1 → (sl < F ∨ F + w ≤ sl) →
      ¬InRange tops (32 * w) (off np (32 * sl) + BitVec.ofNat 64 u) := fun sl u hu hsl hF' => by
    rw [inRange_iff hnwO, hsa sl u (by omega), hout]; omega
  have htopsW : ∀ a, InRange tops (32 * w) a → NodeSlots np (cutSt st first xs c (kc + 1)) a := fun a ha => by
    rw [inRange_iff hnwO, hout] at ha
    obtain ⟨v, hv, -⟩ := hLt ((a.toNat - np.toNat - 32 * F) / 32) (by omega)
    refine ⟨t + 1, F + (a.toNat - np.toNat - 32 * F) / 32, by rw [cutSt_cut]; omega,
      by rw [cutSt_numLeaves, hnN, Nat.log2_two_pow]; exact hcK,
      by simp only [Builder.width, cutSt_numLeaves]; rw [hnN, shift_pow hcK]; omega, by rw [hv]; rfl, ?_⟩
    simp only [cutSt_cut, cutSt_numLeaves, ← htc', Nat.sub_self, Nat.zero_add]
    have h0 := hsa (F + (a.toNat - np.toNat - 32 * F) / 32) 0 (by omega)
    rw [BitVec.add_zero] at h0
    rw [inRange_iff (by rw [h0]; omega), h0]
    omega
  have hmono : ∀ a, BuilderWrites (reg m0 .rdi) np up ups (cutSt st first xs c kc) a →
      BuilderWrites (reg m0 .rdi) np up ups (cutSt st first xs c (kc + 1)) a := by
    rintro a (⟨j, i, hcj, hjl, hi, hs, hin⟩ | hr)
    · simp only [cutSt_cut, cutSt_numLeaves, Builder.width] at hcj hjl hi hin
      refine Or.inl ⟨j, i, by rw [cutSt_cut]; exact hcj, by rw [cutSt_numLeaves]; exact hjl,
        by simp only [Builder.width, cutSt_numLeaves]; exact hi, ?_, by simp only [cutSt_cut, cutSt_numLeaves]; exact hin⟩
      by_cases hin' : j = t + 1 ∧ F ≤ i ∧ i < F + w
      · obtain ⟨rfl, h1, h2⟩ := hin'
        obtain ⟨v, hv, -⟩ := hLt (i - F) (by omega)
        rw [Nat.add_sub_cancel' h1] at hv
        rw [hv]; rfl
      · rw [hout' j i (by omega) hin']; exact hs
    · refine Or.inr ?_
      rw [builderRegions_congr _ _ _ _ _ (cutSt_numLeaves st first xs c kc) (cutSt_cut st first xs c kc)] at hr
      rw [builderRegions_congr _ _ _ _ _ (cutSt_numLeaves st first xs c (kc + 1)) (cutSt_cut st first xs c (kc + 1))]
      exact hr
  -- the chunk's numbers
  have hN62 : st.numLeaves ≤ 2 ^ 62 := by rw [hnN]; exact Nat.pow_le_pow_right (by decide) hK62
  have hkn' : kc + 1 ≤ n := Nat.le_trans hkn (Nat.div_le_self _ _)
  have hrows : (kc + 1) * (g 31).toNat ≤ 8 * xs.length := by
    rw [h31, ← hmul]
    calc (kc + 1) * (st.leaves.rowBytes * c) = ((kc + 1) * c) * st.leaves.rowBytes := by
          rw [Nat.mul_comm st.leaves.rowBytes, ← Nat.mul_assoc]
      _ ≤ n * st.leaves.rowBytes := Nat.mul_le_mul_right _ hkc
  unfold PM ChunkG
  refine ⟨?_, ⟨?_, ?_, ?_⟩, by rw [e 20 (by omega), e 23 (by omega), hndef, hcdef]; exact hkn⟩
  · -- the builder after chunk `kc`
    rw [e 23 (by omega), hcdef]
    refine PB.of_eq ?_ fun j hj => e j (by omega)
    refine ⟨hd, h24f, hdf2, hsh, hbl, ⟨hc0, h32, h30, by rw [hcdef]; exact h31, h36, by rw [hcdef]; exact h37⟩,
      ?_, fun a ha hm0 hno => ?_, fun fp' hol' => ?_⟩
    · -- the flags
      exact (hon.of_same hrt hleafS hk1 (once_off h) rfl).of_sameR hrt (R := InRange tops (32 * w))
        (hfr.mono fun a ha => ha.elim (fun h' => .inl (callee_stack hrt hSm hrsp (scratchRet_of_scratch h')).1) .inr)
        hkept (fun i hi => ⟨once_off h i hi, by simp only [off]; rw [addr_add]; exact hnotB _ (by omega)⟩)
        (fun a ha => ⟨(hO a ha).2.2.1, (hO a ha).2.2.2.1⟩)
        (fun l hl i hi hr => xn_not_got h hl hi (hO _ hr).2.1)
        (fun σ' fl hn hs i hi hr => xn_not_flag h hn hs (hO _ hr).2.1 (hO _ hr).2.2.2.1 hi rfl) rfl
    · -- the nodes and the counters but what the builder after chunk `kc` wrote
      exact (hst2 a (xa_off h (xn_xa ha)) fun ht => hno (Or.inl (htopsW a ht))).trans
        (hkx a ha hm0 fun hw' => hno (hmono a hw'))
    · -- the builder after chunk `kc`
      refine builderAt_transport (hB fl hol0) (by simp) (by simp) (by simp) (by simp) (by simp)
        (fun i hi _ => hst2 _ (p_mine h hi).2.2.1 (hnotB i hi)) (fun a ha _ => ?_) (hk1.trans hkept) ?_ hol'
      · rw [builderRegions_congr _ _ _ _ _ (cutSt_numLeaves st first xs c kc) (cutSt_cut st first xs c kc)] at ha
        obtain ⟨r, hr, hin⟩ := ha
        have hxn : Xn m0 st np up ups a := ⟨r, List.mem_of_mem_tail hr, hin⟩
        refine hst2 a (xa_off h (xn_xa hxn)) fun ho => ?_
        have hnr := (aRs_off h (mem_aRs_of_tail (xs := xs)
          (mem_tail_of_none (fp := fp) (List.mem_of_mem_tail hr)))).1.1
        obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hnr).mp hin).1 ((inRange_iff hnr).mp hin).2
        exact not_inRange_of_apart hnr hnwO (apart_symm (hapC r hr)) hi ho
      · intro j i v hcj hjl hiw hv
        simp only [cutSt_cut, cutSt_numLeaves, Builder.width] at hcj hjl hiw ⊢
        have hjK : j ≤ K := by rw [hnN, Nat.log2_two_pow] at hjl; exact hjl
        have hiw' : i < 2 ^ (K - j) := by rw [hnN, shift_pow hjK] at hiw; exact hiw
        obtain ⟨hs1, hs2, hs3⟩ := slot_index (st := st) hnN hcj hjK hiw'
        rw [hL2] at hs3
        by_cases hin : j = t + 1 ∧ F ≤ i ∧ i < F + w
        · obtain ⟨rfl, hFi, hiF⟩ := hin
          rw [hs1 htc']
          obtain ⟨v', hv', hb⟩ := hLt (i - F) (by omega)
          rw [Nat.add_sub_cancel' hFi, hv] at hv'
          obtain rfl := Option.some.inj hv'
          rwa [show off np (32 * i) = tops + BitVec.ofNat 64 (32 * (i - F)) by
            rw [← htops]; unfold off; rw [addr_add]; congr 2; omega]
        · rw [hout' j i (by omega) hin] at hv
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hn0, -⟩ := hB fl hol0
          have hb := hn0 j i v (by rw [cutSt_cut]; exact hcj) (by rw [cutSt_numLeaves]; exact hjl)
            (by simp only [Builder.width, cutSt_numLeaves]; exact hiw) hv
          simp only [cutSt_cut, cutSt_numLeaves] at hb
          intro u hu
          rw [length_digestBytes] at hu
          rw [← hb u (by rw [length_digestBytes]; exact hu)]
          refine hst2 _ (xa_off h (xn_xa (slot_xn h (st1 := st) rfl rfl hcj
            (by rw [hnN, Nat.log2_two_pow]; exact hjK) (by simp only [Builder.width]; exact hiw) hu)))
            (hnot _ u hu hs3 ?_)
          rcases Nat.lt_or_ge (t + 1) j with hlt | hge
          · have := hs2 (by omega); rw [← htc'] at this ⊢; omega
          · rw [hs1 (by omega)]; omega
  · -- the next chunk's index
    rw [e46]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [h33]; omega
  · -- its rows
    rw [e47, e 31 (by omega), h34, Nat.succ_mul kc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm (g 31), BitVec.add_assoc]
  · -- the bytes left
    rw [e45, e 31 (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub]
    rw [h35]
    have := (g 21).isLt
    rw [h22] at this
    generalize (g 31).toNat = x at hrows ⊢
    rw [Nat.succ_mul kc x] at hrows ⊢
    generalize kc * x = P at hrows ⊢
    omega


/-- **Chunk `k`'s tops into the tree** (`cM_topsR`). -/
theorem cM_tops (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    (hS : fsz ≤ S) {Sm : Nat} (hSm : Sm + fsz ≤ S) (hmc : MemcpySpec Sm) {kc t : Nat}
    {g : Nat → BitVec 64} {s0 s1 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cK
      (PK rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc t) g s0)
    (hm : Match (cK.envAt k g s0.data) wK.S1 s1.data)
    (hc : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.var 43) (.lit 1)) (.lit 0))).eval (cK.envAt k g s0.data) = false)
    (hpc : Stop.Ok (cK.envAt k g s0.data) k s1 (.call "memcpy" 208)) :
    Eventually (step1 Host.exe) (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cM
      (PM rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs kc) g' s) s1 :=
  cM_topsR h hS hSm hmc.toR hA hm hc hpc
end

end

end ProverAsm.Commit.X64.Absorb
