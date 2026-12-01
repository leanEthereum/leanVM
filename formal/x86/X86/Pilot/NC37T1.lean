module

public import X86.Pilot.NC37CKit
public import X86.Pilot.TensorDefs
public import X86.Code.F.Whir_induce_tensor_7ea3d1ab
public import X86.Cfg.Tac2Kit

/-!
# `induce_basis`' tables task: `low = tensor(&what[..lo])`

`QS`: what every point after `what`'s loop keeps (query `i`, its blocks `bl`, the frame's table `tb`). `A125`: back
from the first `tensor`, `low` at the frame's 216 over a block born in it. `tensor1`: the call, from the loop's exit.
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel

@[expose] public section

def tensorL : Label := X86.Code.F.Whir_induce_tensor_7ea3d1ab.sym

section
variable [XHostV] [AllocModel]

/-- What every point after `what`'s loop keeps: query `i`, its blocks `bl`, the frame's table `tb`. -/
structure QS (m : MachineData) (i : Nat) (bl : List (BitVec 64 × Nat)) (tb : List (Nat × BitVec 64))
    (d : MachineData) : Prop where
  si : sOf m ≤ i
  ie : i < eOf m
  bs : Bs m i d
  rsp : rspOf d = B m + BitVec.ofNat 64 16
  r12 : reg d .r12 = B m + BitVec.ofNat 64 288
  fb : FB m i bl d.dmem
  tw : WordsAt d.dmem (B m) tb

/-- A `Vec { cap, ptr, len }` at the frame's offset `o`. -/
def vecT (o cap : Nat) (ptr : BitVec 64) (ln : Nat) : List (Nat × BitVec 64) :=
  [(o, BitVec.ofNat 64 cap), (o + 8, ptr), (o + 16, BitVec.ofNat 64 ln)]

/-- Back from the first `tensor`: `low = Vec { cL, pL, 2^lo }` at 216, `what` still live. -/
structure A125 (k : Nat) (m : MachineData) (i : Nat) (p : BitVec 64) (cL : Nat) (pL : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 125)
  q : QS m i [(p, 8 * (mu m + 1)), (pL, cL * 8)] (iw m i p ++ vecT 216 cL pL (2 ^ lo m)) st.data
  rbx : reg st.data .rbx = BitVec.ofNat 64 (mu m + 1)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mu m + 1)
  rbp : reg st.data .rbp = p
  r14 : reg st.data .r14 = B m + BitVec.ofNat 64 216
  c63 : cL * 8 < 2 ^ 63
  le : 2 ^ lo m ≤ cL
  wh : ∀ j < mu m + 1, word st.data.dmem (p + BitVec.ofNat 64 (8 * j)) = whatV m i j
  lv : vals st.data.dmem pL (2 ^ lo m) = tens (whatL m i (lo m))

omit [XHostV] in
/-- `tensor` keeps the registry's entries at its entry's data. -/
theorem tensor_live {c : MachineData} {d : DataMem} {P : BitVec 64} {C : Nat} (hb : Tensor.Blk c d P C)
    (hC : 0 < C) : ∀ q, (c.dmem.get? q).isSome → live d q = live c.dmem q := by
  intro q hq
  have hne : q ≠ P := by
    rintro rfl
    have := hb.born 0 (by omega)
    rw [BitVec.add_zero] at this
    rw [this] at hq
    exact absurd hq (by decide)
  rcases hb.regs q hne with h | ⟨-, h⟩
  · exact h
  · rw [h] at hq
    exact absurd hq (by decide)

/-- `tensor`'s writes as `Wr`, its output `Vec` at the frame's `o` (missing the closure's fields). -/
theorem tensor_wr {m c : MachineData} (hpre : Pre m) (hk : Kept m.dmem c.dmem)
    (hsp : rspOf c = B m + BitVec.ofNat 64 8) {o : Nat} (hl : frOk [(0, o, o + 24)] = true)
    (hdi : Tensor.outOf c = B m + BitVec.ofNat 64 o) {b : Nat} {a : BitVec 64}
    (h : InRange (Tensor.outOf c) 24 a ∨ Tensor.Fr c a) : Wr m c.dmem b a := by
  rcases h with h | h | h | h
  · rw [hdi] at h
    exact (wr_range hpre hl h).1
  · exact .inl h
  · exact .inr (.inl h)
  · rw [(callW hpre hsp).1] at h
    exact wr_callee hpre hk (.inr (.inr h))

/-- The callee's `out`, a frame part, as `Tensor.Pre` needs it. -/
theorem out_pre {m c : MachineData} (hpre : Pre m) (hk : Kept m.dmem c.dmem)
    (hsp : rspOf c = B m + BitVec.ofNat 64 8) {o : Nat} (ho1 : 16 ≤ o) (ho2 : o + 24 ≤ 376) :
    Mapped c.dmem (B m + BitVec.ofNat 64 o) 24 ∧ NoWrap (B m + BitVec.ofNat 64 o) 24 ∧
      Apart (B m + BitVec.ofNat 64 o) 24 (W 296 c) (stack + 304) ∧ Apart (B m + BitVec.ofNat 64 o) 24 base size := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e := fr_nat hpre (o := o) (by omega)
  obtain ⟨hm, hn⟩ := win_part hpre hk (b := B m + BitVec.ofNat 64 o) (n := 24) (by rw [e]; omega_only [g0, g2])
    (by rw [e]; omega_only [g0, g2, ho2])
  have hg := apartRG hpre
  unfold Apart at hg
  refine ⟨hm, hn, ?_, ?_⟩
  · unfold Apart
    rw [(callW hpre hsp).1, e, g1, g2]
    omega_only [g0, ho1]
  · unfold Apart
    rw [e]
    omega_only [hg, ho2]

/-- A frame byte from offset 8 on is no byte a callee writes outside its output. -/
theorem fr_notCall {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o j : Nat} (ho : 8 ≤ o)
    (ho2 : o + 8 ≤ 384) (hj : j < 8) :
    ¬(d.get? (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) = none ∨
      InRange base size (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (Wn m) (stack + 296) (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := by
  obtain ⟨-, h2, h3⟩ := frame_byte hpre hk (o := o) (j := j) (by omega)
  rintro (h | h | h)
  · rw [h] at h2
    exact absurd h2 (by decide)
  · exact h3 h
  · obtain ⟨g0, g1, g2, g3⟩ := geo hpre
    have hw := hpre.stk.wNw
    rw [show W 664 m = Wn m from rfl] at hw
    unfold NoWrap at hw
    have e2 : (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (B m).toNat + (o + j) := by
      rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, ho2, hj])]
    rw [inRange_iff (show (Wn m).toNat + (stack + 296) ≤ 2 ^ 64 by omega_only [hw]), e2, g1, g2] at h
    omega_only [h, g0, ho]

/-- A byte of a frame range `o..o + n` is not a byte of another one `o'..o' + 8`. -/
theorem fr_disj {m : MachineData} (hpre : Pre m) {o n o' j : Nat} (h1 : o + n < 384) (h2 : o' + 8 ≤ 384) (hj : j < 8)
    (h : o + n ≤ o' ∨ o' + 8 ≤ o) :
    ¬InRange (B m + BitVec.ofNat 64 o) n (B m + BitVec.ofNat 64 o' + BitVec.ofNat 64 j) := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have e := fr_nat hpre (o := o) (by omega)
  have e2 : (B m + BitVec.ofNat 64 o' + BitVec.ofNat 64 j).toNat = (B m).toNat + (o' + j) := by
    rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, h2, hj])]
  intro hx
  rw [inRange_iff (by rw [e]; omega_only [g0, g2, g3, h1]), e, e2] at hx
  omega_only [hx, h, hj]

/-- A slot block's base is data memory. -/
theorem bk_base {m : MachineData} {d : DataMem} {b : Nat} (hd : Done m d b) {i : Nat} (h1 : sOf m ≤ i) (h2 : i < b)
    {x : BitVec 64 × Nat} (hx : x ∈ bk m d i) : (d.get? x.1).isSome ∧ Blk m d x.1 x.2 ∧ 0 < x.2 := by
  have hs := hd.slot i h1 h2
  simp only [bk, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · have hp : 0 < capL m d i * 8 := by have := hs.lcap; have := L8_ge m; omega
    have := hs.lblk.map 0 hp
    rw [BitVec.add_zero] at this
    exact ⟨this, hs.lblk, hp⟩
  · have hp : 0 < nH m * 16 := by have := nH_pos m; omega
    have := hs.hblk.map 0 hp
    rw [BitVec.add_zero] at this
    exact ⟨this, hs.hblk, hp⟩

/-- A query block's bytes are no bytes a callee writes: no data memory, the registry, the window, a frame part. -/
theorem blk_notCall {m : MachineData} (hpre : Pre m) {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n)
    {a : BitVec 64} (ha : InRange p n a) {o n' : Nat} (hon : o + n' ≤ 376) :
    ¬(d.get? a = none ∨ InRange base size a ∨ InRange (Wn m) (stack + 296) a ∨
      InRange (B m + BitVec.ofNat 64 o) n' a) := by
  rintro (h | h | h | h)
  · have := mapped_at hb.map ha
    rw [h] at this
    exact absurd this (by decide)
  · exact not_both hb.rg hb.nw base_nw ha h
  · have := win_some hpre (by omega) h
    rw [blk_none hb ha] at this
    exact absurd this (by decide)
  · have := win_some hpre (by omega) (fr_win hpre hon h)
    rw [blk_none hb ha] at this
    exact absurd this (by decide)

omit [AllocModel] in
theorem vals_whatL {m : MachineData} {d : DataMem} {i : Nat} {p : BitVec 64} {n : Nat}
    (h : ∀ j < n, word d (p + BitVec.ofNat 64 (8 * j)) = whatV m i j) : vals d p n = whatL m i n := by
  unfold vals whatL
  exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

/-- **The first `tensor`**: from the loop's exit, `low` at 216 over a block born in the call. -/
theorem tensor1 {k : Nat} (htn : Spec (Labels.label tensorL) Tensor.Pre Tensor.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {p : BitVec 64} {env : Env} {st1 : MachineState}
    (hpc1 : Stop.Ok env k st1 (.call tensorL 125)) (hsi : sOf m ≤ i) (hie : i < eOf m) (hbs : Bs m i st1.data)
    (hwb : Blk m st1.data.dmem p (8 * (mu m + 1)))
    (hwap : ∀ i', sOf m ≤ i' → i' < i → ∀ x ∈ bk m st1.data.dmem i', Apart x.1 x.2 p (8 * (mu m + 1)))
    (hiw : WordsAt st1.data.dmem (B m) (iw m i p)) (hsp : rspOf st1.data = B m + BitVec.ofNat 64 8)
    (hdi : reg st1.data .rdi = B m + BitVec.ofNat 64 216) (hsi1 : reg st1.data .rsi = p)
    (hdx : reg st1.data .rdx = BitVec.ofNat 64 (lo m)) (hbx : reg st1.data .rbx = BitVec.ofNat 64 (mu m + 1))
    (h15 : reg st1.data .r15 = BitVec.ofNat 64 (mu m + 1)) (hbp : reg st1.data .rbp = p)
    (h14 : reg st1.data .r14 = B m + BitVec.ofNat 64 216) (h12 : reg st1.data .r12 = B m + BitVec.ofNat 64 288)
    (hwh : ∀ j < mu m + 1, word st1.data.dmem (p + BitVec.ofNat 64 (8 * j)) = whatV m i j) :
    Eventually (stepX) (fun s => ∃ cL pL, A125 k m i p cL pL s) st1 := by
  have hk := hbs.cf.kept
  have hdf : st1.data.df = false := hbs.cf.df.trans hpre.stk.df
  have hlo := hpre.lo59
  have hlm := hpre.lm
  have hm64 := hpre.mu64
  have hpos : 0 < 8 * (mu m + 1) := by omega
  have hwW := blk_win hpre hwb hpos
  have hw := (callW hpre hsp).1
  have hnO : Tensor.nOf st1.data = lo m := by
    unfold Tensor.nOf
    rw [hdx, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_only [hlo])
  have hO : Tensor.outOf st1.data = B m + BitVec.ofNat 64 216 := hdi
  have hS : Tensor.sOf st1.data = p := hsi1
  obtain ⟨om, on, ow, og⟩ := out_pre hpre hk hsp (o := 216) (by decide) (by decide)
  have hP : Tensor.Pre st1.data := by
    refine ⟨callStk hpre hk hsp hdf, call_al hpre hsp, by rw [hnO]; exact hlo, ?_, ?_, ?_, ?_,
      by rw [hO]; exact om, by rw [hO]; exact on, by rw [hO]; exact ow, by rw [hO]; exact og⟩
    · rw [hS, hnO]
      exact fun j hj => hwb.map j (by omega)
    · rw [hS, hnO]
      have := hwb.nw
      unfold NoWrap at this ⊢
      omega
    · rw [hS, hnO, hw]
      exact apart_sub hwW (by omega) (by omega)
    · rw [hS, hnO]
      exact apart_sub hwb.rg (by omega) (Nat.le_refl _)
  refine CallFrame.step hbs.cf hpc1 htn hP
    (X := fun q => InRange (Tensor.outOf st1.data) 24 q ∨ Tensor.Fr st1.data q)
    (fun d' hq => ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩) (fun q hq j hj hx => ?_)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have hql := ws_le q hq
    rcases hx with hx | hx
    · rw [hO] at hx
      exact fr_disj hpre (o := 216) (n := 24) (by decide) hql.2 hj (by omega) hx
    · refine fr_notCall hpre hk (o := q.1) (by omega) hql.2 hj ?_
      rcases hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · rw [hw] at hx
        exact .inr (.inr (win_wide (by omega) hx))
  obtain ⟨hlen, hblk, hle, hval, hfr, hsv⟩ := hq
  rw [hnO] at hlen hle hval
  have hCpos : 0 < Tensor.capO st1.data st2.data * 8 := by have := Nat.one_le_two_pow (n := lo m); omega
  have hlv := tensor_live hblk (by have := Nat.one_le_two_pow (n := lo m); omega)
  have hX : ∀ a, (InRange (Tensor.outOf st1.data) 24 a ∨ Tensor.Fr st1.data a) → Wr m st1.data.dmem i a :=
    fun a h => tensor_wr hpre hk hsp (by decide) hO h
  have hkd : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hpX : ∀ a, InRange p (8 * (mu m + 1)) a →
      ¬(InRange (Tensor.outOf st1.data) 24 a ∨ Tensor.Fr st1.data a) := fun a ha hx => by
    refine blk_notCall hpre hwb ha (o := 216) (n' := 24) (by decide) ?_
    rcases hx with hx | hx | hx | hx
    · rw [hO] at hx
      exact .inr (.inr (.inr hx))
    · exact .inl hx
    · exact .inr (.inl hx)
    · rw [hw] at hx
      exact .inr (.inr (.inl (win_wide (by omega) hx)))
  have hbk : ∀ i', sOf m ≤ i' → i' < i → bk m st2.data.dmem i' = bk m st1.data.dmem i' := fun i' h1 h2 =>
    bk_gen hpre hfr (Nat.le_of_lt hie) (fun a ha hx => out_not hpre (Nat.le_of_lt hie) hk ha (hX a hx)) h1 h2
  have hwA : Apart p (8 * (mu m + 1)) (Tensor.ptrO st1.data st2.data) (Tensor.capO st1.data st2.data * 8) :=
    apart_none hwb.map hwb.nw hpos hCpos hblk.born
  refine ⟨Tensor.capO st1.data st2.data, Tensor.ptrO st1.data st2.data, hpc2,
    ⟨hsi, hie, hbs.gen hpre (Nat.le_of_lt hie) hcf2 (keptX_of hkd) hfr hX (fun a ha => hlv a (hk a ha))
      (fun i' h1 h2 x hx => hlv x.1 (bk_base hbs.done h1 h2 hx).1),
      by rw [hsp2, hsp, BitVec.add_assoc]; rfl, (hcs2 .r12 rfl).trans h12, ⟨fun x hx => ?_, fun x hx => ?_,
      List.pairwise_pair.mpr hwA, fun i' h1 h2 x hx y hy => ?_⟩, ?_⟩,
    (hcs2 .rbx rfl).trans hbx, (hcs2 .r15 rfl).trans h15, (hcs2 .rbp rfl).trans hbp, (hcs2 .r14 rfl).trans h14,
    hblk.c63, hle, fun j hj => (blk_word hfr hwb.nw hpX (by omega)).trans (hwh j hj), ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hwb.keep' (hwb.map.of_kept hkd) (hlv p (by have := hwb.map 0 hpos; rwa [BitVec.add_zero] at this))
    · exact ⟨hblk.p0, hblk.nw, hblk.map, hblk.g, fun j hj => none_back hk (hblk.born j hj), hblk.lv⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hpos
    · exact hCpos
  · rw [hbk i' h1 h2] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact hwap i' h1 h2 x hx
    · obtain ⟨-, hB, hp⟩ := bk_base hbs.done h1 h2 hx
      exact apart_none hB.map hB.nw hp hCpos hblk.born
  · refine X86.Cfg.WordsAt.append (tw_call hpre hk hiw ?_ hfr (Y := InRange (Tensor.outOf st1.data) 24)
      (X := fun q => InRange (Tensor.outOf st1.data) 24 q ∨ Tensor.Fr st1.data q) (fun a h => ?_)
      fun q hq j hj hx => ?_) fun q hq => ?_
    · intro q hq
      simp only [iw, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · rcases h with h | h | h | h
      · exact .inr (.inr (.inr h))
      · exact .inl h
      · exact .inr (.inl h)
      · rw [hw] at h
        exact .inr (.inr (.inl h))
    · rw [hO] at hx
      simp only [iw, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;>
        exact fr_disj hpre (o := 216) (n := 24) (by decide) (by dsimp only; omega) hj (by dsimp only; omega) hx
    · simp only [vecT, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show word st2.data.dmem (B m + BitVec.ofNat 64 216) = BitVec.ofNat 64 (Tensor.capO st1.data st2.data)
        unfold Tensor.capO
        rw [hO, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show word st2.data.dmem (B m + BitVec.ofNat 64 (216 + 8)) = Tensor.ptrO st1.data st2.data
        unfold Tensor.ptrO
        rw [hO, BitVec.add_assoc, ← BitVec.ofNat_add]
      · show word st2.data.dmem (B m + BitVec.ofNat 64 (216 + 16)) = BitVec.ofNat 64 (2 ^ lo m)
        rw [← hlen, hO, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [hval]
    unfold Tensor.xs
    rw [hS, hnO, vals_whatL fun j hj => hwh j (by omega)]

end

end

end X86.Pilot.NC37Model
