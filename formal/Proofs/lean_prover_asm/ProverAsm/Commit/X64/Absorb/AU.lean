module

public import ProverAsm.Commit.X64.Absorb.AS
public import ProverAsm.Commit.X64.Absorb.ABuilder
public import ProverAsm.Model.Merkle.Ood.Commit

/-!
# `MerkleBuilder::absorb`: the uncut tree's leaves

From `cS` to `cU` (`cU_leaf`): an uncut tree hashes the block's rows into its level `0`, through
`LeafHasher::hash` at the nodes' buffer plus `32 * first` (`leafPre`, its entry state). At `cU` the
builder holds the model's `hashLeaves` (`PU`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open ProverAsm.Statement (TablesAt TableAt BufAt tableRegions stackOf)
open ProverAsm.Statement.Keccak (LeafHashPre LeafHashPost LeafHashSpec leafHashStack hashManyTables)
open LeanVM.Parameters
open ProverAsm.Contract.Commit (length_flatMap_toBytes)

set_option Elab.async false

@[expose] public section

/-- The leaves' slots of an uncut tree: the nodes' buffer plus `32 * first`, the flat start of the cut `0`
nothing. -/
theorem rcx_cut0 (np N f : BitVec 64) (hf : 32 * f.toNat < 2 ^ 64) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 np (BinOp.apply .shl .W64 (BinOp.apply .sub .W64
      (BinOp.apply .shr .W64 (BinOp.apply .add .W64 N N) (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 0)))
      (BinOp.apply .add .W64 N N)) (BitVec.ofNat 64 5))) (BinOp.apply .shl .W64 f (BitVec.ofNat 64 5)) =
      np + BitVec.ofNat 64 (32 * f.toNat) := by
  have h0 : shiftCount .W64 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 0)) = 0 := rfl
  have h5 : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := rfl
  simp only [BinOp.apply, low_W64, ext_W64, h0, h5]
  rw [show BitVec.ushiftRight (N + N) 0 = N + N from BitVec.ushiftRight_zero _, BitVec.sub_self,
    BitVec.zero_shiftLeft, BitVec.add_zero]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hf]
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- A byte of a region of the entry state apart from the builder's buffers is the function's to read. -/
theorem rmine (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {r : BitVec 64 × Nat}
    (hr : r ∈ aRs m0 st np up ups fp xs ++ tableRegions absorbTables) (hmap : Mapped m0.dmem r.1 r.2)
    (hap : ∀ x ∈ (builderRegions (reg m0 .rdi) np up ups fp st).tail, Apart r.1 r.2 x.1 x.2) {i : Nat}
    (hi : i < r.2) : MineF σ0 S m0 (Xa m0 st np up ups fp) (r.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hoff, hown, -⟩ := (apre_regions h).1 r hr
  exact mineF_of_region (apre_rt h) hmap hoff hown (fun j hj ⟨x, hx, hin⟩ =>
    not_inRange_of_apart hoff.1 (aRs_off h (mem_aRs_of_tail hx)).1.1 (hap x hx) hj hin) hi

/-- A byte of a range apart from the builder is not its `OnceLock`'s. -/
theorem not_once (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {b : BitVec 64} {n : Nat}
    (hnw : NoWrap b n) (hap : Apart b n (reg m0 .rdi) builderBytes) {i : Nat} (hi : i < n) :
    ¬InRange (off (reg m0 .rdi) 288) 24 (b + BitVec.ofNat 64 i) := by
  have hp : NoWrap (reg m0 .rdi) 328 := (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  unfold NoWrap at hp
  simp only [builderBytes] at hap
  have ho : (off (reg m0 .rdi) 288).toNat = (reg m0 .rdi).toNat + 288 := toNat_add_ofNat _ _ (by omega)
  refine not_inRange_of_apart hnw (by unfold NoWrap; rw [ho]; omega) ?_ hi
  unfold Apart at hap ⊢; rw [ho]; omega

/-- A buffer off the entry's stack is apart from a callee's stack of `n` bytes `fsz` below the entry's RSP. -/
theorem bufAt_callee (hrt : RtPre rt S σ0 m0) {n : Nat} (hn : n + fsz ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} {len : Nat}
    (hmap : Mapped m0.dmem a len) (hoff : OffStack m0 S a len) : BufAt d n a len := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hnw, hap⟩ := hoff
  refine ⟨fun i hi => hk _ (hmap i hi), hnw, ?_⟩
  unfold Apart at hap ⊢
  unfold stackOf
  rw [hrsp, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  rw [toNat_sub_ofNat (by omega)] at hap
  omega

/-- **The rows' bytes**, in memory that keeps the function's bytes but the `OnceLock`'s. -/
theorem rows_bytesOf (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {d : DataMem}
    (hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      d.get? a = m0.dmem.get? a) :
    NativeRustcX64.bytesOf d (reg m0 .rdx) (8 * xs.length) = xs.flatMap LeanVM.Parameters.K.toBytes := by
  rw [← length_flatMap_toBytes]
  apply bytesOf_of_bytesAt
  intro t ht
  have hks := apre_xs h
  have hmap : Mapped m0.dmem (reg m0 .rdx) (8 * xs.length) := fun t ht => by
    rw [hks.2 t (by rw [length_flatMap_toBytes]; exact ht)]; rfl
  have hap := (aRs_pw h).1
  rw [length_flatMap_toBytes] at ht
  rw [hmine _ (amine h (r := (reg m0 .rdx, 8 * xs.length)) List.mem_cons_self hmap
      (fun x hx => hap x (List.mem_of_mem_tail hx)) ht)
    (not_once h hks.1 (hap _ List.mem_cons_self) ht)]
  exact hks.2 t (by rw [length_flatMap_toBytes]; exact ht)

omit [Kraken.Labels] in
/-- A buffer's bytes from `o` on. -/
theorem bufAt_sub {d : MachineData} {n : Nat} {a : BitVec 64} {len o len' : Nat} (h : BufAt d n a len)
    (ho : o + len' ≤ len) (h0 : 0 < len') : BufAt d n (a + BitVec.ofNat 64 o) len' := by
  obtain ⟨hm, hnw, hap⟩ := h
  unfold NoWrap at hnw
  have ha : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun i hi => ?_, by unfold NoWrap; omega, apart_sub hap (by omega) (by omega)⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)

/-- A range apart from the entry's stack is apart from a callee's, `fsz` below the entry's RSP. -/
theorem apart_callee (hrt : RtPre rt S σ0 m0) {Sc : Nat} (hSc : Sc + fsz ≤ S) {d : MachineData}
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {a : BitVec 64} {n : Nat}
    (h : Apart a n (rspOf m0 - BitVec.ofNat 64 S) (S + 8)) :
    Apart a n (rspOf d - BitVec.ofNat 64 Sc) (Sc + 8) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  unfold Apart at h ⊢
  rw [hrsp, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  rw [toNat_sub_ofNat hS0] at h
  omega

/-- **A callee's stack**, `fsz` below the entry's RSP, inside the entry's. -/
theorem stackOk_callee (hrt : RtPre rt S σ0 m0) {Sc : Nat} (hSc : Sc + fsz ≤ S) {d1 : MachineData}
    (hk : Kept m0.dmem d1.dmem) (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz) : StackOk d1 Sc := by
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hr1 : (rspOf d1).toNat = (rspOf m0).toNat - fsz := by rw [hrsp]; exact toNat_sub_ofNat (by omega)
  have hst0 : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := toNat_sub_ofNat hS0
  refine ⟨by rw [hr1]; omega, by rw [hr1]; omega, fun i hi => ?_⟩
  have e : rspOf d1 - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz - Sc + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega), hr1]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_sub_ofNat (by omega), hr1, hst0]
    omega
  rw [e]
  exact hk _ (hrt.1.2.2 _ (by omega))

/-- **A table `absorb` reads, at a callee's entry**: in place, read as at the entry, off its stack. -/
theorem tableAt_callee (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {Sc : Nat}
    (hSc : Sc + fsz ≤ S) {d1 : MachineData} (hk : Kept m0.dmem d1.dmem)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    (hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      d1.dmem.get? a = m0.dmem.get? a)
    {t : Label × List UInt8} (ht : t ∈ absorbTables) : TableAt d1 Sc t := by
  have hPmem : (reg m0 .rdi, builderBytes) ∈ aRs m0 st np up ups fp xs := by simp [aRs, builderRegions]
  have hBR : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ tableRegions absorbTables := List.mem_map.mpr ⟨t, ht, rfl⟩
  obtain ⟨⟨hb, hal⟩, hm, hnw, hap⟩ := apre_tables h t ht
  have hr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ aRs m0 st np up ups fp xs ++ tableRegions absorbTables :=
    List.mem_append_right _ hBR
  have hapB : ∀ x ∈ aRs m0 st np up ups fp xs, Apart x.1 x.2 (Kraken.label! t.1).toBitVec t.2.length :=
    fun x hx => (List.pairwise_append.mp (apre_regions h).2).2.2 x hx _ hBR
  refine ⟨⟨fun i hi => ?_, hal⟩, bufAt_callee (apre_rt h) (by omega) hk hrsp hm ⟨hnw, hap⟩⟩
  rw [hmine _ (rmine h hr hm (fun x hx => apart_symm (hapB x (mem_aRs_of_tail hx))) hi)
    (not_once h hnw (apart_symm (hapB _ hPmem)) hi)]
  exact hb i hi

/-- **`absorb`'s GOT slots at a callee's entry**: in place, read as at the entry, off its stack, apart from
the callee's `areas`. -/
theorem gotAt_callee (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {Sc : Nat}
    (hSc : Sc + fsz ≤ S) {d1 : MachineData} (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    (hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      d1.dmem.get? a = m0.dmem.get? a)
    {areas : List (BitVec 64 × Nat)} {ls : List Label} (hls : ∀ l ∈ ls, l ∈ absorbGot)
    (hpw : ls.Pairwise fun l l' => Apart (gotAddr l) 8 (gotAddr l') 8)
    (har : ∀ l ∈ ls, ∀ a ∈ areas, Apart (gotAddr l) 8 a.1 a.2) : GotAt d1 Sc areas ls := by
  have hPmem : (reg m0 .rdi, builderBytes) ∈ aRs m0 st np up ups fp xs := by simp [aRs, builderRegions]
  obtain ⟨hgot, -⟩ := apre_got h
  refine ⟨fun l hl' => ?_, hpw⟩
  obtain ⟨hb, hnw, hap, har0⟩ := hgot.1 l (hls l hl')
  refine ⟨fun i hi => ?_, hnw, apart_callee (apre_rt h) hSc hrsp hap, har l hl'⟩
  rw [Int.toBytes_length] at hi
  rw [hmine _ (got_mine h (absorbGot_runtime l (hls l hl')) hi)
    (not_once h hnw (har0 _ (mem_aRsP hPmem (by dsimp only [builderBytes]; omega))) hi)]
  exact hb i (by rw [Int.toBytes_length]; exact hi)

/-- **`LeafHasher::hash`'s entry state** at a call of `absorb`: the builder's hasher, `len` bytes of the rows
from `o`, `cnt` rows, their leaves' slots at `out`, apart from the hasher, the rows, the tables and the GOT
slots, which are in place. -/
theorem leafPre (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {Sl : Nat}
    (hSl : leafHashStack Sl + fsz ≤ S) {d1 : MachineData} (hdf : d1.df = false) (hk : Kept m0.dmem d1.dmem)
    (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    (hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      d1.dmem.get? a = m0.dmem.get? a)
    {o len cnt : Nat} {out : BitVec 64} (hrdi : reg d1 .rdi = reg m0 .rdi)
    (hrsi : reg d1 .rsi = reg m0 .rdx + BitVec.ofNat 64 o) (hrdx : (reg d1 .rdx).toNat = len)
    (hol : o + len ≤ 8 * xs.length) (hlen : len = cnt * st.leaves.rowBytes)
    (hrcx : reg d1 .rcx = out) (hr8 : (reg d1 .r8).toNat = cnt) (hc0 : 0 < cnt) (hc63 : 32 * cnt < 2 ^ 63)
    (hbufO : BufAt d1 (leafHashStack Sl) out (32 * cnt))
    (hapB : Apart out (32 * cnt) (reg m0 .rdi) builderBytes)
    (hapR : Apart out (32 * cnt) (reg m0 .rdx) (8 * xs.length))
    (hapT : ProverAsm.Statement.ApartTables out (32 * cnt) hashManyTables)
    (hapG : ∀ l ∈ absorbGot, Apart (gotAddr l) 8 out (32 * cnt)) :
    LeafHashPre Sl d1 := by
  have hrt := apre_rt h
  obtain ⟨-, -, -, hleaf, -⟩ := apre_b h
  have hPmem : (reg m0 .rdi, builderBytes) ∈ aRs m0 st np up ups fp xs := by simp [aRs, builderRegions]
  have hPoff := (aRs_off h hPmem).1
  have hRoff := (aRs_off h (r := (reg m0 .rdx, 8 * xs.length)) List.mem_cons_self).1
  dsimp only at hPoff hRoff
  have hBT : ∀ t ∈ hashManyTables, t ∈ absorbTables := fun t ht => by
    unfold absorbTables; exact List.mem_cons_of_mem _ ht
  -- the builder's bytes outside its `OnceLock`
  have hpb : ∀ i < 328, (i < 288 ∨ 312 ≤ i) →
      d1.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := by
    intro i hi hi'
    refine hmine _ (p_mine h hi) ?_
    have := hPoff.1
    unfold NoWrap at this
    simp only [builderBytes] at this
    rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
      toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨hstmt, -⟩ := leafHasherAt_stmt (leafHasherAt_tr hpb hleaf)
  have hlo := apre_leaf h
  have hbuf : ∀ {a : BitVec 64} {len : Nat}, Mapped m0.dmem a len → OffStack m0 S a len →
      BufAt d1 (leafHashStack Sl) a len := fun hm ho => bufAt_callee hrt (by omega) hk hrsp hm ho
  have hRnw := hRoff.1
  unfold NoWrap at hRnw
  have hl0 : 0 < len := by rw [hlen]; exact Nat.mul_pos hc0 hlo.1
  have hro : (reg m0 .rdx + BitVec.ofNat 64 o).toNat = (reg m0 .rdx).toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨hdf, stackOk_callee hrt hSl hk hrsp, fun t ht => tableAt_callee h hSl hk hrsp hmine (hBT t ht),
    ⟨_, _, _, by rw [hrdi]; exact hstmt, fun hs => ?_,
    by rw [hrdx, hr8, hlen]⟩, by rw [hrdx]; have := apre_lenB h; omega, by rw [hr8]; exact hc63, ?_, ?_,
    by rw [hrcx, hr8]; exact hbufO, ?_, ?_, by rw [hrcx, hr8]; exact hapT, ?_⟩
  · -- a staged hasher's bounds
    have hne : st.leaves.image ≠ st.leaves.rowBytes := of_decide_eq_true hs
    obtain ⟨h1, h2, h3⟩ := hlo
    obtain ⟨h4, h5⟩ := h3 hne
    exact ⟨h2, h4, h1, h5⟩
  · rw [hrdi]
    refine hbuf (fun i hi => apre_pmap h i (by simp only [builderBytes]; omega))
      ⟨by have := hPoff.1; unfold NoWrap at this ⊢; simp only [builderBytes] at this; omega,
        apart_sub hPoff.2 le_rfl (by simp only [builderBytes]; omega)⟩
  · rw [hrsi, hrdx]
    exact bufAt_sub (hbuf (fun i hi => by
      have hb := (apre_xs h).2 i (by rw [length_flatMap_toBytes]; exact hi)
      rw [hb]; rfl) hRoff) hol hl0
  · rw [hrcx, hr8, hrdi]
    exact apart_symm (apart_sub (apart_symm hapB) le_rfl (by simp only [builderBytes]; omega))
  · rw [hrcx, hr8, hrsi, hrdx]
    exact apart_symm (apart_sub (apart_symm hapR) (by omega) (by omega))
  · -- the GOT slots of `memset` and `memcpy`
    rw [hrcx, hr8]
    have hl : ∀ l ∈ ["memset", "memcpy"], l ∈ absorbGot := by simp [absorbGot]
    refine gotAt_callee h hSl hrsp hmine hl ?_ fun l hl' a ha => ?_
    · have hpw2 := (apre_got h).1.2
      simp only [absorbGot, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil] at hpw2 ⊢
      exact ⟨apart_symm hpw2.1, by simp⟩
    · simp only [List.mem_singleton] at ha
      subst ha
      exact hapG l (hl l hl')

/-- **A call of `LeafHasher::hash` accesses only `absorb`'s bytes**: entered from the frame's base, on the
builder's hasher and `len` of the rows' bytes from `o`, its digests within `absorb`'s writes. -/
theorem leaf_acc (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {Sl : Nat}
    (hSl : leafHashStack Sl + fsz ≤ S) {d1 : MachineData} (hrsp : rspOf d1 = rspOf m0 - BitVec.ofNat 64 fsz)
    {o len : Nat} (hrdi : reg d1 .rdi = reg m0 .rdi) (hrsi : reg d1 .rsi = reg m0 .rdx + BitVec.ofNat 64 o)
    (hrdx : (reg d1 .rdx).toNat = len) (hol : o + len ≤ 8 * xs.length)
    (hout : ∀ q, InRange (reg d1 .rcx) (32 * (reg d1 .r8).toNat) q → absorbWr σ0 S m0 st np first xs q) :
    (∀ q, LeafHash.leafHashRd Sl d1 q → absorbRd σ0 S m0 st np first xs q) ∧
      ∀ q, LeafHash.leafHashWr Sl d1 q → absorbWr σ0 S m0 st np first xs q := by
  have hwr : ∀ q, LeafHash.leafHashWr Sl d1 q → absorbWr σ0 S m0 st np first xs q := fun q hq =>
    hq.elim (fun hq => .inl (callee_stack (apre_rt h) hSl hrsp hq).1) (hout q)
  refine ⟨fun q hq => ?_, hwr⟩
  rcases hq with hq | hq | hq | hq | hq | hq
  · exact .inl (hwr q hq)
  · rw [hrdi] at hq
    exact .inr (.inl (by unfold InRange at hq ⊢; simp only [builderBytes]; omega))
  · rw [hrsi, hrdx] at hq
    have hnw := (aRs_off h (r := (reg m0 .rdx, 8 * xs.length)) List.mem_cons_self).1.1
    exact .inr (.inr (.inl (InRange.of_off hnw hol hq)))
  · obtain ⟨t, ht, hq⟩ := hq
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ht
    exact .inr (.inr (.inr (.inl ⟨_, List.mem_map.mpr ⟨t', List.mem_cons_of_mem _ ht', rfl⟩, hq⟩)))
  · exact .inr (.inr (.inr (.inr (.inr ⟨"memset", by decide, hq⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨"memcpy", by decide, hq⟩))))

end

/-- The builder after the uncut tree's leaves: the model's `hashLeaves` of the block's rows. -/
abbrev leavesSt (st : Builder) (first : Nat) (xs : List K) : Builder :=
  st.hashLeaves LeanVM.Semantics.keccakF1600 first (rowsOf st.leaves.rowBytes xs)

/-- At `cU`: an uncut tree, the block's flag was clear and is set, the shape, the block; the nodes and the
counters `Y` as at the entry but the leaves' slots (the nodes' buffer plus `32 * first`, `32 n` bytes); the
builder of `leavesSt` with whatever flags its `OnceLock` holds. -/
def PU [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (m0 : MachineData) (X Y : BitVec 64 → Prop) (st : Builder)
    (np up : BitVec 64) (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat)
    (xs : List K) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  st.cut = 0 ∧ done (first >>> (g 25).toNat) = false ∧ (∀ f, fp = some f → f.2 = (g 24).toNat) ∧
    d.df = false ∧ Shape st xs g ∧ Block st first g ∧
    OnceAt rt S σ0 m0 X fp (fun i => done i || i == first >>> (g 25).toNat) g d ∧
    (∀ a, Y a → (m0.dmem.get? a).isSome → ¬InRange (np + BitVec.ofNat 64 (32 * first)) (32 * (g 20).toNat) a →
      d.dmem.get? a = m0.dmem.get? a) ∧
    ∀ fp', OnceLockAt d.dmem (off (reg m0 .rdi) 288) (some fp') →
      BuilderAt d.dmem (reg m0 .rdi) lanes (leavesSt st first xs) np up ups (some fp')


/-- A byte of the builder's `OnceLock`, by address. -/
theorem once_of_lt {p a : BitVec 64} (hnw : p.toNat + 328 ≤ 2 ^ 64)
    (h : p.toNat + 288 ≤ a.toNat ∧ a.toNat < p.toNat + 312) : InRange (off p 288) 24 a := by
  unfold off
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **Slots of the nodes' buffer**, `n` nodes from node `o`: in the buffer, so among the builder's buffers,
apart from the builder, off the stack, data memory at the entry and none of the runtime's. -/
theorem out_facts (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {o n : Nat}
    (hn0 : 0 < n) (hon : o + n ≤ (2 * st.numLeaves) >>> st.cut - 1) :
    let out := np + BitVec.ofNat 64 (32 * o)
    out.toNat = np.toNat + 32 * o ∧ NoWrap out (32 * n) ∧
    (∀ a, InRange out (32 * n) a → Xa m0 st np up ups fp a ∧ Xn m0 st np up ups a ∧ ¬σ0.own a ∧
      (m0.dmem.get? a).isSome ∧ ¬scratchRet m0 S a) ∧
    Apart out (32 * n) (reg m0 .rdi) builderBytes ∧ OffStack m0 S out (32 * n) ∧
    ∀ r ∈ (builderRegions (reg m0 .rdi) np up ups none st).tail.tail, Apart out (32 * n) r.1 r.2 := by
  intro out
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hnwN, hmapN, -⟩ := apre_b h
  have hNmem0 : (np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)) ∈
      (builderRegions (reg m0 .rdi) np up ups none st).tail := by simp [builderRegions]
  have hNmem := mem_tail_of_none (fp := fp) hNmem0
  obtain ⟨hNoff, hNown⟩ := aRs_off h (mem_aRs_of_tail (xs := xs) hNmem)
  dsimp only at hNoff hNown
  generalize hL : (2 * st.numLeaves) >>> st.cut - 1 = L at hnwN hmapN hNmem hNmem0 hNoff hNown hon
  unfold NoWrap at hnwN
  have hout : out.toNat = np.toNat + 32 * o := toNat_add_ofNat _ _ (by omega)
  have hin : ∀ a, InRange out (32 * n) a → InRange np (32 * L) a :=
    fun a ha => InRange.of_off hnwN (by omega) ha
  refine ⟨hout, by unfold NoWrap; omega, fun a ha => ?_, ?_, ⟨by unfold NoWrap; omega, ?_⟩, fun r hr => ?_⟩
  · have hi := hin a ha
    obtain ⟨i, hi', rfl⟩ := addr_of_range (b := np) (a := a) (n := 32 * L)
      ((inRange_iff hnwN).mp hi).1 ((inRange_iff hnwN).mp hi).2
    have hx : Xa m0 st np up ups fp (np + BitVec.ofNat 64 i) := ⟨_, hNmem, hi⟩
    exact ⟨hx, ⟨_, hNmem0, hi⟩, hNown i hi', hmapN i hi', xa_off h hx⟩
  · have hap := (aRs_pw h).2 _ hNmem
    dsimp only at hap
    exact apart_sub (apart_symm hap) (by omega) (by rw [hout]; omega)
  · exact apart_sub hNoff.2 (by omega) (by rw [hout]; omega)
  · have hpw := (List.pairwise_append.mp (apre_regions h).2).1
    simp only [aRs, builderRegions, List.cons_append, List.pairwise_cons] at hpw
    simp only [builderRegions, List.tail_cons, Option.toList_none, List.append_nil] at hr
    have hap := hpw.2.2.1 r (by
      simp only [List.mem_cons, List.mem_append] at hr ⊢
      rcases hr with hr | hr
      · exact .inl hr
      · exact .inr (.inl hr))
    rw [hL] at hap
    exact apart_sub hap (by omega) (by rw [hout]; omega)

/-- An uncut tree's block's leaves fit its nodes' buffer. -/
theorem leaves_fit (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hcut : st.cut = 0) {n : Nat}
    (hfn : first + n ≤ st.numLeaves) : first + n ≤ (2 * st.numLeaves) >>> st.cut - 1 := by
  obtain ⟨-, ⟨K, hK, -⟩, -⟩ := apre_b h
  have : 1 ≤ st.numLeaves := hK ▸ Nat.one_le_two_pow
  rw [hcut, Nat.shiftRight_zero]; omega

end

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **The uncut tree's leaves**: from `cS`, `LeafHasher::hash` of the block's rows into its leaves' slots, to
`cU`; under any step relation `tr` `LeafHasher::hash`'s contract holds under. -/
theorem cU_leafR {tr : MachineState → (MachineState → Prop) → Prop} (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {Sl : Nat}
    (hSl : leafHashStack Sl + fsz ≤ S) (hspec : LeafR σ0 S m0 st np first xs tr Sl) {g : Nat → BitVec 64} {s0 s1 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0)
    (hm : Match (cS.envAt k g s0.data) wS.S0 s1.data)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 320 8) (.load 1 320 8)) (.lit 0)).eval
      (cS.envAt k g s0.data) = true)
    (hpc : Stop.Ok (cS.envAt k g s0.data) k s1
      (.call "_RNvMs2_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB5_10LeafHasher4hash" 136)) :
    Eventually tr (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cU
      (PU rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s) s1 := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hd, h24f, hdf, hsh, hbl, hon, hkx⟩ := hA.p
  obtain ⟨h22, h21, h20, h23, hmul, -⟩ := id hsh
  obtain ⟨hpow, h25, hal, hfn, h24⟩ := id hbl
  obtain ⟨-, ⟨K, hK, hK62⟩, -, hleaf, -, u248, u256, u264, -, u320, -, -, -⟩ := apre_b h
  have hN62 : st.numLeaves ≤ 2 ^ 62 := by rw [hK]; exact Nat.pow_le_pow_right (by decide) hK62
  have h4 : g 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hf4 : (g 4).toNat = first := by rw [h4]; exact apre_first h
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb0' : (cS.envAt k g s0.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
    rw [hreg]; rfl
  have hb1 : (cS.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have hDB : DirtyB fsz 328 288 312 cS = true := by decide
  have hnwP : (reg m0 .rdi).toNat + 328 ≤ 2 ^ 64 :=
    (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  -- the cut
  have hcut : st.cut = 0 := by
    have l320 := load_mineB hrt hS hA hDB hb1 hnwP (o := 320) (by omega) (.inr (by omega)) u320
      (p_mine8 h (by omega))
    simp only [SBool.eval, Sym.eval] at hc
    rw [l320, and_self_apply, eq_apply, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc
    have := (apre_flags h).1
    omega
  have hn0 : 0 < (g 20).toNat := by rw [hpow]; exact Nat.two_pow_pos _
  obtain ⟨hout, hnwO, hO, hapO, hoffO, hapC⟩ := out_facts h hn0 (leaves_fit h hcut hfn)
  generalize hout' : np + BitVec.ofNat 64 (32 * first) = out at hout hnwO hO hapO hoffO hapC
  -- memory after the walk to the call
  have hleafS : SameOutside s0.data.dmem s1.data.dmem (scratchRet m0 S) := same_leaf hrt hS hA rfl hm eU_ww
  have hk1 : Kept s0.data.dmem s1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem s1.data.dmem := hA.kept.trans hk1
  have hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      s1.data.dmem.get? a = m0.dmem.get? a := fun a ha hno =>
    (hleafS a ha.2.2.1).trans (mineB_kept hrt hS hA hDB ha fun hb => hno (once_of_lt hnwP hb))
  -- the call's arguments
  have hrsp : rspOf s1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf s1.data = _ from hm.regs .rsp _ wS_call_regs.2.2.2.2.1]
    exact (eval_ptr hb0' 0).trans (BitVec.add_zero _)
  have hrdi : reg s1.data .rdi = reg m0 .rdi := by
    rw [show reg s1.data .rdi = _ from hm.regs .rdi _ wS_call_regs.1]
    exact (eval_ptr hb1 0).trans (BitVec.add_zero _)
  have hrsi : reg s1.data .rsi = reg m0 .rdx := by
    rw [show reg s1.data .rsi = _ from hm.regs .rsi _ wS_call_regs.2.1]
    exact hA.fixed.regs .rdx
  have hrdx : (reg s1.data .rdx).toNat = 8 * xs.length := by
    rw [show reg s1.data .rdx = _ from hm.regs .rdx _ wS_call_regs.2.2.1]
    exact h21
  have hr8 : (reg s1.data .r8).toNat = (g 20).toNat := by
    rw [show reg s1.data .r8 = _ from hm.regs .r8 _ wS_call_regs.2.2.2.1]
    rfl
  have hrcx : reg s1.data .rcx = out := by
    have l248 := load_mineB hrt hS hA hDB hb1 hnwP (o := 248) (by omega) (.inl (by omega)) u248
      (p_mine8 h (by omega))
    have l256 := load_mineB hrt hS hA hDB hb1 hnwP (o := 256) (by omega) (.inl (by omega)) u256
      (p_mine8 h (by omega))
    have l264 : (cS.envAt k g s0.data).load 1 264 1 = BitVec.ofNat 64 0 := by
      apply load_of_wordAt
      rw [Env.base_eq hb1]
      have hw := wordAt_of_usizeAt u264 (n := 1) (by omega) (by rw [hcut]; decide)
      rw [hcut] at hw
      exact hw.of_agree fun i hi => by
        simp only [off]; rw [addr_add]
        exact mineB_kept hrt hS hA hDB (p_mine h (show 264 + i < 328 by omega))
          (builder_out hnwP (by omega) (by omega))
    rw [show reg s1.data .rcx = _ from hm.regs .rcx _ wS_call_regs.2.2.2.2.2]
    simp only [Sym.eval]
    rw [l248, l256, l264, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 np _) (BinOp.apply .shl .W64 (g 4) _) = _
    rw [rcx_cut0 _ _ _ (by rw [hf4]; have := apre_firstN h; omega), hf4, ← hout']
  have hPc : LeafHashPre Sl s1.data := by
    have hNmem : (np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)) ∈
        (builderRegions (reg m0 .rdi) np up ups fp st).tail := by simp [builderRegions]
    have hNB := apre_nodes h
    unfold NodesBound at hNB
    have hnwN := (aRs_off h (mem_aRs_of_tail (xs := xs) hNmem)).1.1
    unfold NoWrap at hnwN hnwO
    have hN1 : 1 ≤ st.numLeaves := by
      obtain ⟨-, ⟨K, hK, -⟩, -⟩ := apre_b h; rw [hK]; exact Nat.one_le_two_pow
    have hlenN : 32 * first + 32 * (g 20).toNat ≤ 32 * ((2 * st.numLeaves) >>> st.cut - 1) := by
      rw [hcut, Nat.shiftRight_zero]; omega
    have hsubN : ∀ {b : BitVec 64} {m : Nat}, Apart np (32 * ((2 * st.numLeaves) >>> st.cut - 1)) b m →
        Apart out (32 * (g 20).toNat) b m := fun hap => apart_sub hap (by rw [hout]; omega) (by rw [hout]; omega)
    have hBR : ∀ t ∈ hashManyTables, ((Kraken.label! t.1).toBitVec, t.2.length) ∈ tableRegions absorbTables :=
      fun t ht => List.mem_map.mpr ⟨t, by unfold absorbTables; exact List.mem_cons_of_mem _ ht, rfl⟩
    exact leafPre h hSl ((df_leaf hm).trans hdf) hk0 hrsp hmine (o := 0) hrdi
      (by rw [hrsi, BitVec.add_zero]) hrdx (by omega) hmul.symm hrcx hr8 hn0 (by omega)
      (bufAt_callee hrt (by omega) hk0 hrsp (fun i hi => by
        exact (hO _ (Runtime.inRange_add (a := out) hi)).2.2.2.1) hoffO) hapO
      (hsubN (apart_symm ((aRs_pw h).1 _ (List.mem_of_mem_tail hNmem))))
      (fun t ht => hsubN ((List.pairwise_append.mp (apre_regions h).2).2.2 _ (mem_aRs_of_tail hNmem) _ (hBR t ht)))
      (fun l hl => apart_symm (hsubN (apart_symm (((apre_got h).1.1 l hl).2.2.2 _
        (mem_aRsP (mem_aRs_of_tail hNmem) (by dsimp only; rw [hcut, Nat.shiftRight_zero]; omega))))))
  -- the runtime at the call
  have hX : ∀ a, Xa m0 st np up ups fp a → ¬scratchRet m0 S a := fun a => xa_off h
  have hregOk : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cS.envAt k g s0.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xa m0 st np up ups fp) fsz b n := fun r b n hr => by
    rw [hreg] at hr
    exact aregs_ok h (List.mem_of_getElem? hr)
  obtain ⟨σ, fpp, hσ, hkl, hol, hnwf, hfl, hnone, hsome, -⟩ := id hon
  have hσ1 : RtIn rt σ0 m0 (Xa m0 st np up ups fp) σ s1.data :=
    rtIn_leaf hrt hS hX hA hregOk hm eU_ww (by decide) (got_not_frame hrt hS hA rfl (by decide))
      ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun a ho => (hσ.2.2.2 a ho).imp_right (Or.imp_right False.elim)⟩
  have hacc := leaf_acc h hSl hrsp hrdi (o := 0) (by rw [hrsi, BitVec.add_zero]) hrdx (by omega) fun q hq => by
    rw [hrcx, hr8] at hq
    refine .inr (.inr (.inl ?_))
    show InRange (np + BitVec.ofNat 64 (32 * (first >>> st.cut)))
      (32 * ((8 * xs.length / st.leaves.rowBytes) >>> st.cut)) q
    rw [hcut, Nat.shiftRight_zero, Nat.shiftRight_zero, ← h20, hout']
    exact hq
  refine Eventually.monoR (At2.callR hA hm hpc hspec ⟨hPc, hacc⟩ rfl (B := cU) (σ := []) (res := []) (resM := []) (p := 3)
    (lim := limF) (clim := []) (cp := []) (H' := fun _ _ => False)
    (P' := PU rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs)
    (Rc := fun a => scratch s1.data (leafHashStack Sl) a ∨ InRange out (32 * (g 20).toNat) a) eU_ok ?_)
    fun s hs => ⟨_, hs⟩
  intro st2 hpost
  obtain ⟨hdig, ⟨hfr, hsv⟩, hdf2⟩ := hpost
  rw [hrdi, hrsi, hrcx, hr8, hrdx] at hdig
  rw [hrcx, hr8] at hfr
  refine ⟨⟨hfr.mono fun a ha => .inr (.inl (ha.elim .inr .inl)), fun a ha => ha.elim
      (fun hs => .inl (callee_out hrt hSl hrsp hs).1) (fun ho => .inl (.inr (.inr (hO a ho).1))),
      fun r b n hr i hi hrc => (hregOk r b n hr).call_apart hrt hSl hX hσ1 hrsp
        (G := InRange out (32 * (g 20).toNat)) (fun a h => (hO a h).1) hi
        (hrc.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr h))), hsv.2, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) eU_cov h))
      (fun h => .inr (.inl h)), ?_⟩
  -- at `cU`
  rw [show gC [] [] [] (cS.envAt k g s0.data) st2.data = g from funext fun _ => rfl]
  have hst2 : ∀ a, ¬scratchRet m0 S a → ¬InRange out (32 * (g 20).toNat) a →
      st2.data.dmem.get? a = s1.data.dmem.get? a := fun a hs ho =>
    hfr a fun h' => h'.elim ho fun h' => hs (callee_stack hrt hSl hrsp (scratchRet_of_scratch h')).1
  have hnwB : NoWrap (reg m0 .rdi) builderBytes := hnwP
  have hnotB : ∀ i < 328, ¬InRange out (32 * (g 20).toNat) (reg m0 .rdi + BitVec.ofNat 64 i) :=
    fun i hi => not_inRange_of_apart hnwB hnwO (apart_symm hapO) hi
  refine ⟨hcut, hd, h24f, hdf2, hsh, hbl, ?_, fun a ha hm0 hno => ?_, fun fp' hol' => ?_⟩
  · -- the flags
    refine (hon.of_same hrt hleafS hk1 (once_off h) rfl).of_sameR hrt (R := InRange out (32 * (g 20).toNat))
      (hfr.mono fun a ha => ha.elim .inr fun h' => .inl (callee_stack hrt hSl hrsp (scratchRet_of_scratch h')).1)
      hsv.2 (fun i hi => ⟨once_off h i hi, by
        simp only [off]; rw [addr_add]; exact hnotB _ (by omega)⟩)
      (fun a ha => ⟨(hO a ha).2.2.1, (hO a ha).2.2.2.1⟩)
      (fun l hl i hi hr => xn_not_got h hl hi (hO _ hr).2.1)
      (fun σ' fl hn hs i hi hr => xn_not_flag h hn hs (hO _ hr).2.1 (hO _ hr).2.2.2.1 hi rfl) rfl
  · -- the nodes and the counters but the leaves' slots
    rw [hout'] at hno
    exact (hst2 a (xa_off h (xn_xa ha)) hno).trans ((hleafS a (xa_off h (xn_xa ha))).trans (hkx a ha hm0))
  · -- the builder of `leavesSt`
    refine builderAt_transport (apre_b h) (by simp [leavesSt]) (by simp [leavesSt]) (by simp [leavesSt])
      (by simp [leavesSt]) (by simp [leavesSt]) (fun i hi hi' => ?_) (fun a ha hm0 => ?_) (hk0.trans hsv.2) ?_ hol'
    · refine (hst2 _ (p_mine h hi).2.2.1 (hnotB i hi)).trans (hmine _ (p_mine h hi) ?_)
      unfold off
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)]
      omega
    · have hxn : Xn m0 st np up ups a := by
        obtain ⟨r, hr, hin⟩ := ha
        exact ⟨r, List.mem_of_mem_tail hr, hin⟩
      obtain ⟨r, hr, hin⟩ := ha
      refine (hst2 a (xa_off h (xn_xa hxn)) fun ho => ?_).trans ((hleafS a (xa_off h (xn_xa hxn))).trans
        (hkx a hxn hm0))
      have hr' : r ∈ aRs m0 st np up ups fp xs :=
        mem_aRs_of_tail (mem_tail_of_none (List.mem_of_mem_tail hr))
      have hnr := (aRs_off h hr').1.1
      obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hnr).mp hin).1 ((inRange_iff hnr).mp hin).2
      exact not_inRange_of_apart hnr hnwO (apart_symm (hapC r hr)) hi ho
    · -- the nodes: the block's leaves from the hasher's digests, the others as at the entry
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hmapN, hnodes, -⟩ := apre_b h
      rw [hcut, Nat.shiftRight_zero] at hmapN
      have hNmem0 : (np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)) ∈
          (builderRegions (reg m0 .rdi) np up ups none st).tail := by simp [builderRegions]
      rw [hcut, Nat.shiftRight_zero] at hNmem0
      have hlen : (rowsOf st.leaves.rowBytes xs).length = (g 20).toNat := by
        simp only [rowsOf, List.length_map, List.length_range, length_flatMap_toBytes, h20]
      intro j i v hcj hjl hiw hv
      simp only [leavesSt, Builder.width, Builder.hashLeaves_numLeaves, Builder.hashLeaves_cut, hcut] at hcj hjl hiw ⊢
      rw [leavesSt, hashLeaves_nodes] at hv
      have hiN : i < st.numLeaves >>> j := hiw
      have hjK : j ≤ K := by rw [hK, Nat.log2_two_pow] at hjl; exact hjl
      have hsl := slot_lt (k := K) (c := 0) (Nat.zero_le j) hjK (by rw [← hK]; exact hiN)
      rw [← hK] at hsl
      split at hv
      · rename_i hb
        obtain ⟨rfl, hfi, hil⟩ := hb
        rw [hlen] at hil
        obtain rfl := Option.some.inj hv
        -- the hasher and the rows the call read
        have hnotO : ∀ i < 328, (i < 288 ∨ 312 ≤ i) →
            ¬InRange (off (reg m0 .rdi) 288) 24 (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi hi' => by
          unfold off
          rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
            toNat_add_ofNat _ _ (by omega)]
          omega
        obtain ⟨hst, hstate⟩ := leafHasherAt_stmt (leafHasherAt_tr (d' := s1.data.dmem)
          (fun i hi hi' => hmine _ (p_mine h hi) (hnotO i hi hi')) hleaf)
        have hrows := rows_bytesOf h hmine
        have hd1 := hdig _ _ _ hst
        rw [hstate, lanesOf_stateBytes, hrows] at hd1
        have hd2 := bytesAt_flatMap_range (w := 32) (fun _ => length_digestBytes _) hd1 (i := i - first) (by omega)
        rw [leafDigest_row _ _ (by rw [hlen]; omega)] at hd2
        rw [Nat.sub_self, Nat.zero_add]
        rw [show off np (32 * i) = out + BitVec.ofNat 64 (32 * (i - first)) by
          rw [← hout']; unfold off; rw [addr_add]; congr 2; omega]
        exact hd2
      · rename_i hb
        have hB := hnodes j i v (by rw [hcut]; exact hcj) hjl hiw hv
        rw [hcut] at hB
        intro t ht
        rw [length_digestBytes] at ht
        rw [← hB t (by rw [length_digestBytes]; exact ht)]
        generalize hs : flatStart st.numLeaves j - flatStart st.numLeaves 0 + i = sl at hsl hB
        have ha : off np (32 * sl) + BitVec.ofNat 64 t = np + BitVec.ofNat 64 (32 * sl + t) := by
          unfold off; rw [addr_add]
        have hL : 32 * sl + t < 32 * (2 * st.numLeaves - 1) := by omega
        have hxn : Xn m0 st np up ups (off np (32 * sl) + BitVec.ofNat 64 t) := by
          rw [ha]; exact ⟨_, hNmem0, Runtime.inRange_add hL⟩
        have hm0 : (m0.dmem.get? (off np (32 * sl) + BitVec.ofNat 64 t)).isSome := by
          rw [ha]; exact hmapN _ hL
        refine (hst2 _ (xa_off h (xn_xa hxn)) fun ho => ?_).trans
          ((hleafS _ (xa_off h (xn_xa hxn))).trans (hkx _ hxn hm0))
        -- the slot is not one of the block's leaves
        have hout_sl : sl < first ∨ first + (g 20).toNat ≤ sl := by
          by_cases hj0 : j = 0
          · subst hj0
            simp only [Nat.sub_self, Nat.zero_add] at hs
            subst hs
            rw [hlen] at hb
            omega
          · have : st.numLeaves ≤ flatStart st.numLeaves j := by
              unfold flatStart
              have : (2 * st.numLeaves) >>> j ≤ st.numLeaves := by
                rw [Nat.shiftRight_eq_div_pow]
                calc 2 * st.numLeaves / 2 ^ j ≤ 2 * st.numLeaves / 2 ^ 1 :=
                      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)
                  _ = st.numLeaves := by omega
              omega
            simp only [flatStart, Nat.shiftRight_zero, Nat.sub_self, Nat.sub_zero] at hs this ⊢
            omega
        rw [ha] at ho
        have hnwN := (apre_b h).2.2.2.2.2.2.2.2.2.2.1
        unfold NoWrap at hnwN
        rw [hcut, Nat.shiftRight_zero] at hnwN
        rw [inRange_iff hnwO, toNat_add_ofNat _ _ (by omega), hout] at ho
        omega


/-- **The uncut tree's leaves** (`cU_leafR`). -/
theorem cU_leaf (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {Sl : Nat}
    (hSl : leafHashStack Sl + fsz ≤ S) (hspec : LeafHashSpec Sl) {g : Nat → BitVec 64} {s0 s1 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0)
    (hm : Match (cS.envAt k g s0.data) wS.S0 s1.data)
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 320 8) (.load 1 320 8)) (.lit 0)).eval
      (cS.envAt k g s0.data) = true)
    (hpc : Stop.Ok (cS.envAt k g s0.data) k s1
      (.call "_RNvMs2_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB5_10LeafHasher4hash" 136)) :
    Eventually (step1 Host.exe) (fun s => ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cU
      (PU rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s) s1 :=
  cU_leafR h hS hSl hspec.toR hA hm hc hpc
end

end

end ProverAsm.Commit.X64.Absorb
