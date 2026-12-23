module

public import ProverAsm.Commit.X64.Keep.SegComplete
public import ProverAsm.Runtime.MerkleInst.Model

/-!
# `complete`'s climb bands, node by node

The bytes a group's climb writes (`climbBand`) and reads (its nodes of level `L`) are the bytes of the instance's
nodes (`MerkleInst.climbNodes`, `MerkleInst.levelNodes`) at `nodeAddr` (`band_node`, `nodes_node`), in the nodes'
buffer (`band_np`, `nodes_np`); a byte is one node's (`site_inj`). A band node has one writer: two groups of a
level with apart nodes have apart bands, and neither's band holds a node the other reads (`band_apart`).

A group's climb is given by its first node and height (`c.climbOf L F n = (F₀, H)`), its count a power of two
`2^k` (`H ≤ k`) dividing `F₀`, inside its level (`F₀ + n ≤ 2^(h - L)`, the leaves `2^h`): a group below the
whole level (`Call.Group`) or the whole level (`Call.Whole`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Commit.X64.Complete
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Statement.Commit

@[expose] public section

/-- `s ≤ k` levels up an aligned group of `2^k` nodes inside `2^w`: `2^(k - s)` nodes, the group's first node a
multiple of `2^s`, inside `2^(w - s)`. -/
theorem shr_fit {F n k s w : Nat} (hk : n = 2 ^ k) (haln : F % n = 0) (hin : F + n ≤ 2 ^ w) (hs : s ≤ k) :
    n >>> s = 2 ^ (k - s) ∧ 2 ^ s ∣ F ∧ (F + n) >>> s = F >>> s + n >>> s ∧
      F >>> s + n >>> s ≤ 2 ^ (w - s) := by
  subst hk
  obtain ⟨r, rfl⟩ : 2 ^ k ∣ F := Nat.dvd_of_mod_eq_zero haln
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  have e : 2 ^ k = 2 ^ (k - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  have hkw : k ≤ w := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
    (Nat.le_trans (Nat.le_add_left _ _) hin)
  have ew : 2 ^ w = 2 ^ (w - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  have h1 : 2 ^ k >>> s = 2 ^ (k - s) := by rw [Nat.shiftRight_eq_div_pow, e, Nat.mul_div_cancel _ hp]
  have h2 : (2 ^ k * r) >>> s = 2 ^ (k - s) * r := by
    rw [Nat.shiftRight_eq_div_pow, e, Nat.mul_right_comm, Nat.mul_div_cancel _ hp]
  have h3 : (2 ^ k * r + 2 ^ k) >>> s = 2 ^ (k - s) * r + 2 ^ (k - s) := by
    rw [Nat.shiftRight_eq_div_pow, e, Nat.mul_right_comm, ← Nat.add_mul, Nat.mul_div_cancel _ hp]
  have h4 : (2 ^ (k - s) * r + 2 ^ (k - s)) * 2 ^ s ≤ 2 ^ (w - s) * 2 ^ s := by
    rw [← ew, Nat.add_mul, Nat.mul_right_comm, ← e]; exact hin
  refine ⟨h1, ⟨2 ^ (k - s) * r, by rw [e]; ac_rfl⟩, by rw [h3, h1, h2], ?_⟩
  rw [h1, h2]
  exact Nat.le_of_mul_le_mul_right h4 hp

/-- Level `L + d` of two aligned groups of level `L`, `d` at most each one's height, apart. -/
theorem up_apart {F n k F' n' k' d i : Nat} (hk : n = 2 ^ k) (haln : F % n = 0) (hk' : n' = 2 ^ k')
    (haln' : F' % n' = 0) (hd : d ≤ k) (hd' : d ≤ k')
    (hap : ∀ x, F ≤ x → x < F + n → ¬(F' ≤ x ∧ x < F' + n'))
    (h1 : F / 2 ^ d ≤ i) (h2 : i < (F + n) / 2 ^ d) (h1' : F' / 2 ^ d ≤ i) (h2' : i < (F' + n') / 2 ^ d) :
    False := by
  have hdv : ∀ {F0 n0 k0 : Nat}, n0 = 2 ^ k0 → F0 % n0 = 0 → d ≤ k0 → 2 ^ d ∣ F0 ∧ 2 ^ d ∣ n0 := by
    intro F0 n0 k0 hk0 haln0 hd0
    subst hk0
    have hdk : 2 ^ d ∣ 2 ^ k0 := Nat.pow_dvd_pow 2 hd0
    exact ⟨Nat.dvd_trans hdk (Nat.dvd_of_mod_eq_zero haln0), hdk⟩
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hdv hk haln hd
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hdv hk' haln' hd'
  have hp : 0 < 2 ^ d := Nat.two_pow_pos d
  rw [← Nat.mul_add, Nat.mul_div_cancel_left _ hp] at h2 h2'
  rw [Nat.mul_div_cancel_left _ hp] at h1 h1'
  refine hap (2 ^ d * i) (Nat.mul_le_mul_left _ h1) ?_ ⟨Nat.mul_le_mul_left _ h1', ?_⟩
  · rw [← Nat.mul_add]; exact Nat.mul_lt_mul_of_pos_left h2 hp
  · rw [← Nat.mul_add]; exact Nat.mul_lt_mul_of_pos_left h2' hp

/-- The call's slot of node `(j, i)` is the instance's. -/
theorem _root_.ProverAsm.Commit.X64.Complete.Call.nodeAddr_site (c : Call) {j i : Nat} (hc : c.cut ≤ j) :
    c.nodeAddr j i = nodeAddr c.np c.N c.cut j i := by
  have h1 : (2 * c.N) >>> j ≤ (2 * c.N) >>> c.cut := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hc) (Nat.two_pow_pos _)
  have h2 : (2 * c.N) >>> c.cut ≤ 2 * c.N := Nat.shiftRight_le _ _
  show c.np + BitVec.ofNat 64 (32 * (flatStart c.N j - flatStart c.N c.cut + i)) =
    c.np + BitVec.ofNat 64 (32 * ((2 * c.N) >>> c.cut - (2 * c.N) >>> j + i))
  rw [show flatStart c.N j - flatStart c.N c.cut = (2 * c.N) >>> c.cut - (2 * c.N) >>> j by
    unfold flatStart; omega]

/-- A group's climb's bands depend on the call only through its nodes' buffer, leaf count and cut. -/
theorem climbBand_congr {c c' : Call} (hnp : c'.np = c.np) (hN : c'.N = c.N) (hcut : c'.cut = c.cut)
    (L F n : Nat) : climbBand c' L F n = climbBand c L F n := by
  unfold climbBand Call.climbOf Call.nodeAddr
  rw [hnp, hN, hcut]

section
variable {c : Call} {h : Nat}

/-- **A byte of `m` slots of level `j` from `i`** is a byte of one of them. -/
theorem byte_node (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len)) {j i m : Nat} (hc : c.cut ≤ j)
    (hj : j ≤ h) (him : i + m ≤ 2 ^ (h - j)) {q : BitVec 64} (hq : InRange (c.nodeAddr j i) (32 * m) q) :
    ∃ x < m, InRange (c.nodeAddr j (i + x)) 32 q := by
  have hm : 0 < m := by unfold InRange at hq; omega
  have hA := Call.nodeAddr_toNat hN hnw hc hj (show i < 2 ^ (h - j) by omega)
  have hL := idx_lt_len hN hc hj (show i + m - 1 < 2 ^ (h - j) by omega)
  have hl : c.len = (2 * c.N) >>> c.cut - 1 := rfl
  unfold NoWrap at hnw
  unfold idx at hA hL
  rw [inRange_iff (by rw [hA]; omega), hA] at hq
  refine ⟨(q.toNat - (c.np.toNat + 32 * (flatStart c.N j - flatStart c.N c.cut + i))) / 32, by omega, ?_⟩
  have hB := Call.nodeAddr_toNat hN hnw hc hj
    (i := i + (q.toNat - (c.np.toNat + 32 * (flatStart c.N j - flatStart c.N c.cut + i))) / 32) (by omega)
  unfold idx at hB
  rw [inRange_iff (by rw [hB]; omega), hB]
  omega

/-- A node's byte is in the nodes' buffer. -/
theorem node_np (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len)) {j i : Nat} (hc : c.cut ≤ j) (hj : j ≤ h)
    (hi : i < 2 ^ (h - j)) {q : BitVec 64} (hq : InRange (c.nodeAddr j i) 32 q) : InRange c.np (32 * c.len) q := by
  have hA := Call.nodeAddr_toNat hN hnw hc hj hi
  have hL := idx_lt_len hN hc hj hi
  have hl : c.len = (2 * c.N) >>> c.cut - 1 := rfl
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [hA]; omega), hA] at hq
  rw [inRange_iff hnw]
  omega

/-- **A byte is one node's**. -/
theorem node_inj (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len)) {j i j' i' : Nat} (hc : c.cut ≤ j)
    (hj : j ≤ h) (hi : i < 2 ^ (h - j)) (hc' : c.cut ≤ j') (hj' : j' ≤ h) (hi' : i' < 2 ^ (h - j'))
    {q : BitVec 64} (h1 : InRange (c.nodeAddr j i) 32 q) (h2 : InRange (c.nodeAddr j' i') 32 q) :
    j = j' ∧ i = i' := by
  have hA := Call.nodeAddr_toNat hN hnw hc hj hi
  have hB := Call.nodeAddr_toNat hN hnw hc' hj' hi'
  have hL := idx_lt_len hN hc hj hi
  have hL' := idx_lt_len hN hc' hj' hi'
  have hl : c.len = (2 * c.N) >>> c.cut - 1 := rfl
  unfold NoWrap at hnw
  rw [inRange_iff (by rw [hA]; omega), hA] at h1
  rw [inRange_iff (by rw [hB]; omega), hB] at h2
  have he : idx c.N c.cut j i = idx c.N c.cut j' i' := by omega
  rcases Nat.lt_trichotomy j j' with hlt | rfl | hlt
  · exact absurd he (Nat.ne_of_lt (idx_lt_of_lt hN hc hlt hj' hi))
  · exact ⟨rfl, by unfold idx at he; omega⟩
  · exact absurd he.symm (Nat.ne_of_lt (idx_lt_of_lt hN hc' hlt hj hi'))

/-- A node of the tree: from the cut up, inside its level. -/
theorem inTree_iff (hN : c.N = 2 ^ h) {j i : Nat} :
    InTree c.N c.cut j i ↔ c.cut ≤ j ∧ j ≤ h ∧ i < 2 ^ (h - j) := by
  unfold InTree
  rw [hN, Nat.log2_two_pow]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rwa [← shiftRight_two_pow rfl h2]⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rwa [shiftRight_two_pow rfl h2]⟩

/-- **A byte is one node's**, at the instance's slots. -/
theorem site_inj (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len)) {j i j' i' : Nat}
    (hT : InTree c.N c.cut j i) (hT' : InTree c.N c.cut j' i') {q : BitVec 64}
    (h1 : InRange (nodeAddr c.np c.N c.cut j i) 32 q) (h2 : InRange (nodeAddr c.np c.N c.cut j' i') 32 q) :
    j = j' ∧ i = i' := by
  obtain ⟨hc, hj, hi⟩ := (inTree_iff hN).mp hT
  obtain ⟨hc', hj', hi'⟩ := (inTree_iff hN).mp hT'
  rw [← c.nodeAddr_site hc] at h1
  rw [← c.nodeAddr_site hc'] at h2
  exact node_inj hN hnw hc hj hi hc' hj' hi' h1 h2

/-- A byte of a group's climb's band is a byte of a node of its levels `L + e + 1`, `e < H`, over the group. -/
theorem band_node_call (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len)) {L F n F₀ H k : Nat}
    (hcl : c.climbOf L F n = (F₀, H)) (hcL : c.cut ≤ L) (hk : n = 2 ^ k) (haln : F₀ % n = 0)
    (hin : F₀ + n ≤ 2 ^ (h - L)) (hH : H ≤ k) {q : BitVec 64} (hq : climbBand c L F n q) :
    ∃ e < H, ∃ i, F₀ >>> (e + 1) ≤ i ∧ i < (F₀ + n) >>> (e + 1) ∧ L + e + 1 ≤ h ∧
      i < 2 ^ (h - (L + e + 1)) ∧ InRange (c.nodeAddr (L + e + 1) i) 32 q := by
  obtain ⟨e, he, hq⟩ := hq
  rw [hcl] at he hq
  obtain ⟨-, -, hsum, hfit⟩ := shr_fit hk haln hin (show e + 1 ≤ k by simp only at he; omega)
  have hkL : k ≤ h - L := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
    (by rw [← hk]; exact Nat.le_trans (Nat.le_add_left _ _) hin)
  simp only at he hq
  have hj : L + e + 1 ≤ h := by omega
  rw [show h - L - (e + 1) = h - (L + e + 1) by omega] at hfit
  obtain ⟨x, hx, hq⟩ := byte_node hN hnw (by omega) hj hfit hq
  exact ⟨e, he, _, by omega, by rw [hsum]; omega, hj, by omega, hq⟩

/-- **A byte of a group's climb's band** is a byte of a node of `MerkleInst.climbNodes` at its slot. -/
theorem band_node (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len)) {L F n F₀ H k : Nat}
    (hcl : c.climbOf L F n = (F₀, H)) (hcL : c.cut ≤ L) (hk : n = 2 ^ k) (haln : F₀ % n = 0)
    (hin : F₀ + n ≤ 2 ^ (h - L)) (hH : H ≤ k) {q : BitVec 64} (hq : climbBand c L F n q) :
    ∃ ji ∈ climbNodes L F₀ n H, InTree c.N c.cut ji.1 ji.2 ∧ InRange (nodeAddr c.np c.N c.cut ji.1 ji.2) 32 q := by
  obtain ⟨e, he, i, h1, h2, hj, hi, hq⟩ := band_node_call hN hnw hcl hcL hk haln hin hH hq
  refine ⟨(L + e + 1, i), mem_climbNodes.mpr ⟨e + 1, by omega, by omega, by omega, ?_, ?_⟩,
    (inTree_iff hN).mpr ⟨show c.cut ≤ L + e + 1 by omega, hj, hi⟩, by rw [← c.nodeAddr_site (by omega)]; exact hq⟩
  · rw [← Nat.shiftRight_eq_div_pow]; exact h1
  · rw [← Nat.shiftRight_eq_div_pow]; exact h2

/-- A byte of a group's climb's band is in the nodes' buffer. -/
theorem band_np (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len)) {L F n F₀ H k : Nat}
    (hcl : c.climbOf L F n = (F₀, H)) (hcL : c.cut ≤ L) (hk : n = 2 ^ k) (haln : F₀ % n = 0)
    (hin : F₀ + n ≤ 2 ^ (h - L)) (hH : H ≤ k) {q : BitVec 64} (hq : climbBand c L F n q) :
    InRange c.np (32 * c.len) q := by
  obtain ⟨e, -, i, -, -, hj, hi, hq⟩ := band_node_call hN hnw hcl hcL hk haln hin hH hq
  exact node_np hN hnw (by omega) hj hi hq

/-- **A byte of a group's nodes** (`n` of level `L` from `F₀`) is a byte of a node of `MerkleInst.levelNodes`
at its slot. -/
theorem nodes_node (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len)) {L F₀ n : Nat} (hcL : c.cut ≤ L)
    (hL : L ≤ h) (hin : F₀ + n ≤ 2 ^ (h - L)) {q : BitVec 64} (hq : InRange (c.nodeAddr L F₀) (32 * n) q) :
    ∃ ji ∈ levelNodes L F₀ (F₀ + n), InTree c.N c.cut ji.1 ji.2 ∧
      InRange (nodeAddr c.np c.N c.cut ji.1 ji.2) 32 q := by
  obtain ⟨x, hx, hq⟩ := byte_node hN hnw hcL hL hin hq
  exact ⟨(L, F₀ + x), mem_levelNodes.mpr ⟨rfl, by omega, by omega⟩, (inTree_iff hN).mpr ⟨hcL, hL, show F₀ + x < 2 ^ (h - L) by omega⟩,
    by rw [← c.nodeAddr_site hcL]; exact hq⟩

/-- A byte of a group's nodes is in the nodes' buffer. -/
theorem nodes_np (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len)) {L F₀ n : Nat} (hcL : c.cut ≤ L)
    (hL : L ≤ h) (hin : F₀ + n ≤ 2 ^ (h - L)) {q : BitVec 64} (hq : InRange (c.nodeAddr L F₀) (32 * n) q) :
    InRange c.np (32 * c.len) q := by
  obtain ⟨x, hx, hq⟩ := byte_node hN hnw hcL hL hin hq
  exact node_np hN hnw hcL hL (by omega) hq

end

/-- **Two groups' climbs of a level, their nodes apart, write apart bands.** -/
theorem climbNodes_apart {L F n k F' n' k' H H' : Nat} (hk : n = 2 ^ k) (haln : F % n = 0) (hk' : n' = 2 ^ k')
    (haln' : F' % n' = 0) (hH : H ≤ k) (hH' : H' ≤ k')
    (hap : ∀ x, F ≤ x → x < F + n → ¬(F' ≤ x ∧ x < F' + n')) {ji : Nat × Nat}
    (h1 : ji ∈ climbNodes L F n H) (h2 : ji ∈ climbNodes L F' n' H') : False := by
  obtain ⟨j, i⟩ := ji
  obtain ⟨d, -, hd, rfl, a1, a2⟩ := mem_climbNodes.mp h1
  obtain ⟨d', -, hd', hdd, b1, b2⟩ := mem_climbNodes.mp h2
  obtain rfl : d' = d := by omega
  exact up_apart hk haln hk' haln' (by omega) (by omega) hap a1 a2 b1 b2

/-- A climb's band is above its level's nodes. -/
theorem climbNodes_not_level {L F n H lo hi : Nat} {ji : Nat × Nat} (h1 : ji ∈ climbNodes L F n H)
    (h2 : ji ∈ levelNodes L lo hi) : False := by
  obtain ⟨j, i⟩ := ji
  obtain ⟨d, hd1, -, rfl, -⟩ := mem_climbNodes.mp h1
  obtain ⟨hj, -⟩ := mem_levelNodes.mp h2
  omega

section
variable {c : Call} {h : Nat}

/-- **A band node has one writer**: of two groups of level `L` with apart nodes, a byte the first's climb writes
the second's neither writes nor reads. -/
theorem band_apart (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len)) {L F n F₀ H k F' n' F₀' H' k' : Nat}
    (hcL : c.cut ≤ L) (hL : L ≤ h)
    (hcl : c.climbOf L F n = (F₀, H)) (hk : n = 2 ^ k) (haln : F₀ % n = 0) (hin : F₀ + n ≤ 2 ^ (h - L))
    (hH : H ≤ k)
    (hcl' : c.climbOf L F' n' = (F₀', H')) (hk' : n' = 2 ^ k') (haln' : F₀' % n' = 0)
    (hin' : F₀' + n' ≤ 2 ^ (h - L)) (hH' : H' ≤ k')
    (hap : ∀ x, F₀ ≤ x → x < F₀ + n → ¬(F₀' ≤ x ∧ x < F₀' + n')) {q : BitVec 64} (hq : climbBand c L F n q) :
    ¬climbBand c L F' n' q ∧ ¬InRange (c.nodeAddr L F₀') (32 * n') q := by
  obtain ⟨⟨j, i⟩, hm, hT, hR⟩ := band_node hN hnw hcl hcL hk haln hin hH hq
  refine ⟨fun hq' => ?_, fun hq' => ?_⟩
  · obtain ⟨⟨j', i'⟩, hm', hT', hR'⟩ := band_node hN hnw hcl' hcL hk' haln' hin' hH' hq'
    obtain ⟨rfl, rfl⟩ := site_inj hN hnw hT hT' hR hR'
    exact climbNodes_apart hk haln hk' haln' hH hH' hap hm hm'
  · obtain ⟨⟨j', i'⟩, hm', hT', hR'⟩ := nodes_node hN hnw hcL hL hin' hq'
    obtain ⟨rfl, rfl⟩ := site_inj hN hnw hT hT' hR hR'
    exact climbNodes_not_level hm hm'

end

end

end ProverAsm.Commit.X64.Keep
