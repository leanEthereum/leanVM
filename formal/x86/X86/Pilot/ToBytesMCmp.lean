module

public import X86.Pilot.ToBytesMKit
public import X86.Pilot.ToBytesLScan
public import X86.Pilot.ToBytesWalksM2
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`: the dedup's compaction

`cmp`: from `A485 r`, `w485` compares node `r`'s key with the last kept node's (slot `w - 1`). Equal: node `r` is
dropped; else it is copied to slot `w` (`mnb_snoc`). Either way the kept nodes are the dedup of the first `r + 1`
(`mdedup_snoc`): the next node (`A485 (r + 1)`), or past the last the level's nodes (`A430 0`). The leaves to the
level's end need a zero count and are refuted.
-/

namespace X86.Pilot.ToBytes

open X86.Sym X86.Code.F.To_bytes X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Cfg
open X86.Pilot.ToBytesWalksA X86.Pilot.ToBytesSort X86.Pilot.ToBytesSearch

@[expose] public section

section
variable [AllocModel]

/-- **A node copied to slot `w`**: the kept nodes and the next one. -/
theorem mnb_snoc {m : MachineData} {nb : BitVec 64} {n : Nat} {D rest : List LN} {r : Nat} {d d' : DataMem}
    (hnb : NB m nb n D r rest d) (hwr : D.length < r) (hr : r < n)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ x, X x → nb.toNat + 40 * D.length ≤ x.toNat ∧ x.toNat < nb.toNat + 40 * D.length + 40)
    (hb' : Buf m d' nb (40 * n))
    (hcp : ∀ o, o ∈ [0, 8, 16, 24, 32] →
      word d' (nb + BitVec.ofNat 64 (40 * D.length + o)) = word d (nb + BitVec.ofNat 64 (40 * r + o))) :
    NB m nb n (D ++ [rest.getD r (0, [])]) (r + 1) rest d' := by
  have hnw := hnb.buf.nw
  unfold NoWrap at hnw
  have hfar : ∀ t, t < n → t ≠ D.length → ∀ i < 40, ¬X (nb + BitVec.ofNat 64 (40 * t) + BitVec.ofNat 64 i) :=
    fun t ht hne i hi hx => by
      have := hX _ hx
      rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at this
      omega
  refine ⟨hb', by simp only [List.length_append, List.length_singleton]; omega, by omega, fun t ht => ?_,
    fun t h1 h2 => (hnb.tl t (by omega) h2).mkeep hf (hfar t h2 (by omega))⟩
  rw [List.length_append, List.length_singleton] at ht
  rcases Nat.lt_or_ge t D.length with h | h
  · rw [mgetD_snoc_lt h]
    exact (hnb.el t h).mkeep hf (hfar t (by omega) (by omega))
  · obtain rfl : t = D.length := by omega
    rw [mgetD_snoc_eq]
    have hn := hnb.tl r (Nat.le_refl _) hr
    obtain ⟨m1, -, -⟩ := hb'.slot (o := 40 * D.length) (l := 40) (by omega) (by decide)
    obtain ⟨m2, -, -⟩ := hnb.buf.slot (o := 40 * r) (l := 40) (by omega) (by decide)
    refine ⟨?_, ?_⟩
    · have := hcp 0 (by simp)
      rw [Nat.add_zero, Nat.add_zero] at this
      rw [this]
      exact hn.key
    · rw [← hn.sib, bytes32 (m1.shift (o := 8) (by decide)), bytes32 (m2.shift (o := 8) (by decide))]
      have e : ∀ o, o ∈ [0, 8, 16, 24] →
          word d' (nb + BitVec.ofNat 64 (40 * D.length) + BitVec.ofNat 64 8 + BitVec.ofNat 64 o) =
            word d (nb + BitVec.ofNat 64 (40 * r) + BitVec.ofNat 64 8 + BitVec.ofNat 64 o) := fun o ho => by
        have := hcp (8 + o) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢; omega)
        simp only [← add_ofNat_add]
        rw [Nat.add_assoc, Nat.add_assoc]
        exact this
      have e0 := e 0 (by simp)
      simp only [BitVec.add_zero] at e0
      rw [e0, e 8 (by simp), e 16 (by simp), e 24 (by simp)]

theorem mkey_mem {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < phasesN m) (l : Nat) {x : LN}
    (hx : x ∈ esOf m p l) : x.1 < 2 ^ 32 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  have := les_key_lt hpre hp l t
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some] at this

variable [XHost]

/-- **The dedup's compaction.** -/
theorem cmp {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (p : Nat) (c q : BitVec 64) (l : Nat)
    (nb : BitVec 64) (r : Nat) (st : MachineState) (hA : A485 k m p c q l nb r st) : Eventually (stepX)
    (fun st' => A485 k m p c q l nb (r + 1) st' ∨ A430 k m p c q l nb 0 st') st := by
  have hwin := hpre.win
  obtain ⟨hB, -, hE, hal, hV⟩ := gT hwin
  have hM := hA.mid
  have hk := hM.cf.kept
  obtain ⟨fM, fN, fG⟩ := frameT hwin hk
  obtain ⟨fM0, -, -⟩ := frameT hwin (Kept.refl m.dmem)
  have hr := hA.hr
  have hes := les_len m p l
  have hph := hpre.phase p hA.lt
  have hdNle := ldN_le m p
  have hN := hph.le
  have hnb := hA.nbuf
  have hrbx := hA.rbx
  have hw0 := hA.w0
  have hwr := hA.wr
  have hsn := mdedup_snoc Prod.fst ((esOf m p l).take r) ((esOf m p l).getD r (0, []))
  rw [← mtake_succ (by omega)] at hsn
  generalize hD : dedupByKey Prod.fst ((esOf m p l).take r) = D at hnb hrbx hw0 hwr hsn
  rw [mlast_getD hw0] at hsn
  have hDm : ∀ x ∈ D, x ∈ esOf m p l := fun x hx => by
    rw [← hD] at hx
    exact List.mem_of_mem_take ((ldedup_sub _ _).subset hx)
  have hbf := hnb.buf
  have hnw := hbf.nw
  unfold NoWrap at hnw
  obtain ⟨rM, rN, -⟩ := hbf.slot (o := 40 * r) (l := 40) (by omega) (by decide)
  obtain ⟨sM, sN, -⟩ := hbf.slot (o := 40 * (D.length - 1)) (l := 80) (by omega) (by decide)
  have p1 := hbf.apart (o := 40 * r) (l := 40) (by omega) (by decide) fM0 (by decide)
  have p2 := hbf.apart (o := 40 * (D.length - 1)) (l := 80) (by omega) (by decide) fM0 (by decide)
  have p12 : Apart (nb + BitVec.ofNat 64 (40 * r)) 40 (nb + BitVec.ofNat 64 (40 * (D.length - 1))) 80 := by
    unfold Apart
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  unfold Apart at p1 p2 p12
  let E := Env.ofMachine st.data [(B G m, 288), (nb + BitVec.ofNat 64 (40 * r), 40),
    (nb + BitVec.ofNat 64 (40 * (D.length - 1)), 80)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨rM, rN⟩, ⟨sM, sN⟩] [p1, p2, p12]
  have hm : Match E S485 st.data := by
    match_with using [S485] [hA.rsp, hA.regs.r13, hA.regs.r14] [hal]
    · show st.data.regs.get64 .rcx = _
      rw [hA.rcx, Env.base_eq (b := nb + BitVec.ofNat 64 (40 * r)) (n := 40) rfl, BitVec.ofInt_ofNat,
        BitVec.add_zero]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (st.data.regs.get64 .rbx) (BinOp.apply .mul .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hA.r12, hrbx, mrow, Env.base_eq (b := nb + BitVec.ofNat 64 (40 * (D.length - 1))) (n := 80) rfl,
        BitVec.ofInt_ofNat, ← add_ofNat_add, show 40 * (D.length - 1) + 40 = 40 * D.length by omega]
  have k1 : E.load 1 0 8 = BitVec.ofNat 64 ((esOf m p l).getD r (0, [])).1 := by
    rw [load_eq (r := 1) rfl rM (by decide), BitVec.add_zero]
    exact (hnb.tl r (Nat.le_refl _) hr).key
  have k2 : E.load 2 0 8 = BitVec.ofNat 64 (D.getD (D.length - 1) (0, [])).1 := by
    rw [load_eq (r := 2) rfl sM (by decide), BitVec.add_zero]
    exact (hnb.el _ (by omega)).key
  have hx1 := les_key_lt hpre hA.lt l r
  have hx2 : (D.getD (D.length - 1) (0, [])).1 < 2 ^ 32 := by
    refine mkey_mem hpre hA.lt l (hDm _ ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact List.getElem_mem _
  have heq : ∀ v, CmpOp.apply .eq .W64 (E.load 1 0 8) (E.load 2 0 8) = v →
      (((esOf m p l).getD r (0, [])).1 = (D.getD (D.length - 1) (0, [])).1 ↔ v = true) := fun v hv => by
    rw [← hv, ceq, k1, k2, lofNat_eq (by omega) (by omega)]
  have hrax := hA.rax
  have hend : ∀ v, (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0)) = v → (r + 1 = dN m p ↔ v = false) := fun v hv => by
    rw [hrax, subN (by omega)] at hv
    subst hv
    rw [Bool.not_eq_false', ceq, lofNat_eq (by omega) (by decide)]
    omega
  have hsame : ((esOf m p l).getD r (0, [])).1 = (D.getD (D.length - 1) (0, [])).1 →
      dedupByKey Prod.fst ((esOf m p l).take (r + 1)) = D := fun he => by
    rw [hsn, he]
    simp
  have hnew : ((esOf m p l).getD r (0, [])).1 ≠ (D.getD (D.length - 1) (0, [])).1 →
      dedupByKey Prod.fst ((esOf m p l).take (r + 1)) = D ++ [(esOf m p l).getD r (0, [])] := fun hne => by
    have h' : ¬(some (D.getD (D.length - 1) (0, [])).1 = some ((esOf m p l).getD r (0, [])).1) :=
      fun h => hne (Option.some.inj h).symm
    rw [hsn]
    simp only [h', ↓reduceIte]
  -- the copy to slot `w`
  have hcopy : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → writesWithin S [(2, 40, 80)] = true →
      S.regions = [288, 40, 80] → loadSym S.mem 2 40 8 = .load 1 0 8 → loadSym S.mem 2 48 8 = .load 1 8 8 →
      loadSym S.mem 2 56 8 = .load 1 16 8 → loadSym S.mem 2 64 8 = .load 1 24 8 →
      loadSym S.mem 2 72 8 = .load 1 32 8 →
      Mid G (ws411 m p c q nb l) m (b351 m p l) st1.data ∧ DV m p c q (dIdx m p) st1.data.dmem ∧
        NB m nb (dN m p) (D ++ [(esOf m p l).getD r (0, [])]) (r + 1) (esOf m p l) st1.data.dmem := by
    intro S st1 hm1 hww hrg l40 l48 l56 l64 l72
    have hf : SameOutside st.data.dmem st1.data.dmem _ := hm1.sameOutside_within hwf hww
    have hX : ∀ x : BitVec 64, (∃ p ∈ [(2, 40, 80)], ∃ b sz, E.regions[p.1]? = some (b, sz) ∧
        b.toNat + p.2.1 ≤ x.toNat ∧ x.toNat < b.toNat + p.2.2) →
        nb.toNat + 40 * D.length ≤ x.toNat ∧ x.toNat < nb.toNat + 40 * D.length + 40 := by
      rintro x ⟨p, hp, b, sz, hb, h1, h2⟩
      rw [List.mem_singleton] at hp
      subst hp
      change [(B G m, 288), (nb + BitVec.ofNat 64 (40 * r), 40),
        (nb + BitVec.ofNat 64 (40 * (D.length - 1)), 80)][2]? = some (b, sz) at hb
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      change (nb + BitVec.ofNat 64 (40 * (D.length - 1))).toNat + 40 ≤ x.toNat at h1
      change x.toNat < (nb + BitVec.ofNat 64 (40 * (D.length - 1))).toNat + 80 at h2
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      omega
    obtain ⟨hM1, hb1, hdv1⟩ := mslot (lim := []) hwin hM rfl rfl hbf hf
      (fun x hx => .inr ((inRange_iff hnw).mpr (by have := hX x hx; omega))) (hm1.kept hwf) hm1.df hA.dv hA.apQ
    have hcp : ∀ o, o ∈ [0, 8, 16, 24, 32] → word st1.data.dmem (nb + BitVec.ofNat 64 (40 * D.length + o)) =
        word st.data.dmem (nb + BitVec.ofNat 64 (40 * r + o)) := by
      intro o ho
      have ho' : o + 8 ≤ 40 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      have hlo : (loadSym S.mem 2 (40 + o) 8).eval E = E.load 1 o 8 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl | rfl
        · show (loadSym S.mem 2 40 8).eval E = _
          rw [l40]; rfl
        · show (loadSym S.mem 2 48 8).eval E = _
          rw [l48]; rfl
        · show (loadSym S.mem 2 56 8).eval E = _
          rw [l56]; rfl
        · show (loadSym S.mem 2 64 8).eval E = _
          rw [l64]; rfl
        · show (loadSym S.mem 2 72 8).eval E = _
          rw [l72]; rfl
      have h1 := hm1.word hwf (r := 2) (sz := 80) (b := nb + BitVec.ofNat 64 (40 * (D.length - 1))) (o := 40 + o)
        (by rw [hrg]; rfl) rfl (by omega)
      rw [hlo, load_eq (r := 1) rfl rM ho', ← add_ofNat_add, ← add_ofNat_add,
        show 40 * (D.length - 1) + (40 + o) = 40 * D.length + o by omega] at h1
      exact h1
    exact ⟨hM1, hdv1, mnb_snoc hnb hwr hr hf hX hb1 hcp⟩
  ok_split w485_ok with a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14
  have hraxE : E.regs .rax = BitVec.ofNat 64 (dN m p - r) := hrax
  have hrbxE : E.regs .rbx = BitVec.ofNat 64 D.length := hrbx
  have hN' : dN m p ≤ 256 := by omega
  walk_open hp w485 hwf hA.ip hm [hraxE, hrbxE] [hr, hN', hw0, hwr] as st1 hm1 hc1 hpc1
  · -- a repeat, more nodes
    have he := (heq true hc1.2.1).mpr rfl
    have hne : r + 1 ≠ dN m p := fun h => absurd ((hend _ hc1.1).mp h) (by decide)
    have hs := hsame he
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a7
    have hww : writesWithin w485.S0 [] = true := by simp only [writesWithin, a7, List.all_nil]
    refine .done _ (.inl ⟨hpc1, hA.lt, hA.hl, by omega, by rw [hs]; exact hw0, by rw [hs]; omega,
      (reg_of hm1 a4).trans (eval_ptr rfl 16), ?_, ?_, ?_, (keepR hm1 a1 (by simp)).trans hA.r12,
      ⟨(reg_of hm1 a5).trans (eval_ptr rfl 64), (reg_of hm1 a6).trans (eval_ptr rfl 120)⟩,
      Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv, ?_, hA.apQ⟩)
    · rw [reg_of hm1 a3]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st.data.regs.get64 .rcx) = _
      rw [hA.rcx, ladd40, show 40 * r + 40 = 40 * (r + 1) by omega]
    · rw [hs]
      exact (keepR hm1 a1 (by simp)).trans hrbx
    · rw [reg_of hm1 a2]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
      rw [hrax, subN (by omega), show dN m p - r - 1 = dN m p - (r + 1) by omega]
    · rw [hs, hd]
      exact ⟨hbf, by omega, by omega, hnb.el, fun t h1 h2 => hnb.tl t (by omega) h2⟩
  · -- a repeat, the last node
    have he := (heq true hc1.2.2.1).mpr rfl
    have hlast : r + 1 = dN m p := (hend _ hc1.2.1).mpr rfl
    have hs := hsame he
    have hnd : nodesOf m p l = D := by
      rw [nodesOf_eq, ← hs, List.take_of_length_le (show (esOf m p l).length ≤ r + 1 by omega)]
    have hlen : (nodesOf m p l).length = D.length := by rw [hnd]
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf b7
    have hww : writesWithin w485.S2 [] = true := by simp only [writesWithin, b7, List.all_nil]
    refine .done _ (.inr ⟨hpc1, hA.lt, hA.hl, by omega, (reg_of hm1 b3).trans (eval_ptr rfl 16),
      ⟨(reg_of hm1 b2).trans (hA.r12.trans (BitVec.add_zero nb).symm), ?_,
        (keepR hm1 b1 (by simp)).trans (hrbx.trans (by rw [hlen])), (keepR hm1 b1 (by simp)).trans hA.r12⟩,
      ⟨(reg_of hm1 b4).trans (eval_ptr rfl 64), (reg_of hm1 b5).trans (eval_ptr rfl 120)⟩,
      by rw [lb430_zero]; exact Mid.walk0 hwin hM hm1 hwf hww rfl rfl rfl, hd ▸ hA.dv, ?_, hA.apQ⟩)
    · rw [reg_of hm1 b6]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (st.data.regs.get64 .rbx) (BinOp.apply .mul .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hA.r12, hrbx, mrow, hlen]
    · rw [hnd, hd]
      exact ⟨hbf, by omega, Nat.le_refl _, hnb.el, fun t h1 h2 => absurd h2 (by omega)⟩
  · -- a new key, more nodes
    have hne : ((esOf m p l).getD r (0, [])).1 ≠ (D.getD (D.length - 1) (0, [])).1 := fun h =>
      absurd ((heq _ hc1.2.1).mp h) (by decide)
    have hmore : r + 1 ≠ dN m p := fun h => absurd ((hend _ hc1.1).mp h) (by decide)
    have hs := hnew hne
    obtain ⟨hM1, hdv1, hnb1⟩ := hcopy _ st1 hm1 c13 c14 c11 c10 c9 c8 c12
    refine .done _ (.inl ⟨hpc1, hA.lt, hA.hl, by omega, by rw [hs]; simp, by rw [hs]; simp; omega,
      (reg_of hm1 c5).trans (eval_ptr rfl 16), ?_, ?_, ?_, (keepR hm1 c1 (by simp)).trans hA.r12,
      ⟨(reg_of hm1 c6).trans (eval_ptr rfl 64), (reg_of hm1 c7).trans (eval_ptr rfl 120)⟩,
      hM1, hdv1, by rw [hs]; exact hnb1, hA.apQ⟩)
    · rw [reg_of hm1 c4]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 40) (st.data.regs.get64 .rcx) = _
      rw [hA.rcx, ladd40, show 40 * r + 40 = 40 * (r + 1) by omega]
    · rw [reg_of hm1 c3, hs]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
      rw [hrbx, addN, List.length_append, List.length_singleton]
    · rw [reg_of hm1 c2]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
      rw [hrax, subN (by omega), show dN m p - r - 1 = dN m p - (r + 1) by omega]
  · -- a new key, the last node
    have hne : ((esOf m p l).getD r (0, [])).1 ≠ (D.getD (D.length - 1) (0, [])).1 := fun h =>
      absurd ((heq _ hc1.2.2.1).mp h) (by decide)
    have hlast : r + 1 = dN m p := (hend _ hc1.2.1).mpr rfl
    have hs := hnew hne
    obtain ⟨hM1, hdv1, hnb1⟩ := hcopy _ st1 hm1 d13 d14 d11 d10 d9 d8 d12
    have hnd : nodesOf m p l = D ++ [(esOf m p l).getD r (0, [])] := by
      rw [nodesOf_eq, ← hs, List.take_of_length_le (show (esOf m p l).length ≤ r + 1 by omega)]
    have hlen : (nodesOf m p l).length = D.length + 1 := by rw [hnd, List.length_append, List.length_singleton]
    refine .done _ (.inr ⟨hpc1, hA.lt, hA.hl, by omega, (reg_of hm1 d4).trans (eval_ptr rfl 16),
      ⟨(reg_of hm1 d3).trans (hA.r12.trans (BitVec.add_zero nb).symm), ?_, ?_,
        (keepR hm1 d1 (by simp)).trans hA.r12⟩,
      ⟨(reg_of hm1 d5).trans (eval_ptr rfl 64), (reg_of hm1 d6).trans (eval_ptr rfl 120)⟩,
      by rw [lb430_zero]; exact hM1, hdv1, ?_, hA.apQ⟩)
    · rw [reg_of hm1 d7]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1)) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 4)))
        (BitVec.ofNat 64 8)) = _
      rw [hA.r12, hrbx, addN, mrow, hlen]
    · rw [reg_of hm1 d2]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
      rw [hrbx, addN, hlen]
    · rw [hnd]
      exact ⟨hnb1.buf, by simp only [List.length_append, List.length_singleton]; omega, Nat.le_refl _, hnb1.el,
        fun t h1 h2 => absurd h2 (by omega)⟩

end

end

end X86.Pilot.ToBytes
