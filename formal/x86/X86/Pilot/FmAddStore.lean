module

public import X86.Pilot.FmAddMid3

/-!
# `leaf::Formula::add`: the store (135)

`AtP k m t u j`: at 129 (the capacity test) or 135 (the store), the term `t` and its weight `u` to append (no merge),
the length in RBP and `5 len` in R13, the block in RAX. `storeOk`: from 135 with room, `wS` writes the term at the
next slot and the length, and returns with the term appended (`mid_push`).
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

variable [XHostV] [AllocModel]

/-- **At 129 or 135**: term `t`, weight `u` appended without a merge. -/
structure AtP (k : Nat) (m : MachineData) (t : Tm) (u : V) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + j)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  rbx : reg st.data .rbx = vOf m
  rbp : reg st.data .rbp = BitVec.ofNat 64 (lenAt st.data.dmem (vOf m))
  r13 : reg st.data .r13 = BitVec.ofNat 64 (5 * lenAt st.data.dmem (vOf m))
  r12 : reg st.data .r12 = FieldPowers.lo u
  r15 : reg st.data .r15 = FieldPowers.hi u
  rax : reg st.data .rax = ptrAt st.data.dmem (vOf m)
  words : WordsAt st.data.dmem (B m) (ws m)
  df : st.data.df = m.df
  kind : (word st.data.dmem (B m + BitVec.ofNat 64 32)).toNat < 3
  tm : tmOf (word st.data.dmem (B m + BitVec.ofNat 64 32)) (reg st.data .r14)
    (word st.data.dmem (B m + BitVec.ofNat 64 40)) = t
  app : pushT t u (ts0 m) = ts0 m ++ [(t, u)]
  mid : Mid m st.data.dmem 1 (ts0 m) (kv0 m)

/-- The frame, data memory at a point. -/
theorem frame_mapped {m : MachineData} (hpre : Pre m) {d : DataMem} {n : Nat} {ts : List (Tm × V)} {kv : V}
    (hM : Mid m d n ts kv) : Mapped d (B m) 224 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  refine mapped_mid hpre hM.ko (bMap hpre (Kept.refl _)) (bNw hpre) fun hc => ?_
  have := hpre.bW hc
  unfold Apart at this ⊢
  omega

/-- The header, data memory at a point. -/
theorem hdr_mapped {m : MachineData} (hpre : Pre m) {d : DataMem} {n : Nat} {ts : List (Tm × V)} {kv : V}
    (hM : Mid m d n ts kv) : Mapped d (vOf m) 24 :=
  mapped_mid hpre hM.ko hpre.vM hpre.vN fun hc => (hpre.vec.own hc).2.2.2.2.2

omit [XHostV] [AllocModel] in
theorem slot_eq (p : BitVec 64) (L : Nat) : p + BitVec.ofNat 64 (5 * L) * BitVec.ofNat 64 8 = eA p L := by
  unfold eA
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **The store**: the term at the next slot, the length plus one, the return. -/
theorem storeOk {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Tm} {u : V} {st : MachineState}
    (hA : AtP k m t u 135 st) (hr : lenAt st.data.dmem (vOf m) < capAt st.data.dmem (vOf m)) :
    Eventually stepX (RetR m (pushT t u (ts0 m), kv0 m)) st := by
  have hM := hA.mid
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hc : capAt st.data.dmem (vOf m) ≠ 0 := by omega
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hM.vec.own hc
  have hbm := frame_mapped hpre hM
  have hvm := hdr_mapped hpre hM
  have hsm : Mapped st.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m))) 40 :=
    o3.shift (by omega)
  have hbn := bNw hpre
  have hvN := hpre.vN
  have hvW := hpre.vW
  have hbW := hM.bW hc
  have o4' := o4
  have o6' := o6
  unfold NoWrap at hbn hvN o4'
  unfold Apart at hvW hbW o6'
  have hsl : (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m))).toNat =
      (ptrAt st.data.dmem (vOf m)).toNat + 40 * lenAt st.data.dmem (vOf m) := by
    unfold eA; exact toNat_add_ofNat _ _ (by omega)
  let E := Env.ofMachine st.data [(B m, 224), (vOf m, 24),
    (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m)), 40)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SS st.data := by
    have h0 : Match E (init [224, 24, 40] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := vOf m) (n := 24) rfl, ofInt_natLit, add_ofNat_zero]
      exact hA.rbx
    · rw [Env.base_eq (b := eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m))) (n := 40) rfl,
        ofInt_natLit, add_ofNat_zero, ← slot_eq, ← hA.rax, ← hA.r13]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rfl
  ok_split wS_ok with ssp spo s16 s0 s8 s16' s24 s32 sww sr
  walk_leaves hp wS hwf hA.pc hm [] as st1 hm1 hc1 hpc1
  refine .done _ ?_
  obtain ⟨e1, e2, e3⟩ := exitR hA.words hbm hm1 ssp spo hpc1
  have hL : ∀ o, o + 8 ≤ 224 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hbm ho
  have hS : ∀ o, o + 8 ≤ 40 → word st1.data.dmem
      (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m)) + BitVec.ofNat 64 o) =
      (loadSym wS.S0.mem 2 o 8).eval E := fun o ho => hm1.word hwf (r := 2) (sz := 40) (by rw [sr]; rfl) rfl ho
  have hl16 : word st1.data.dmem (vOf m + BitVec.ofNat 64 16) = (loadSym wS.S0.mem 1 16 8).eval E :=
    hm1.word hwf (r := 1) (sz := 24) (by rw [sr]; rfl) rfl (by decide)
  have hlen : lenAt st1.data.dmem (vOf m) = lenAt st.data.dmem (vOf m) + 1 := by
    have hfit := hM.fit
    unfold lenAt at hl16 ⊢
    rw [hl16, s16]
    show (BinOp.apply .add .W64 (reg st.data .rbp) (BitVec.ofNat 64 1)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [hA.rbp]
    unfold lenAt at hfit ⊢
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hf : SameOutside st.data.dmem st1.data.dmem fun q => InRange (vOf m + BitVec.ofNat 64 16) 8 q ∨
      InRange (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m))) 40 q := by
    refine (hm1.sameOutside_within hwf sww).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      left
      rw [inRange_add_iff (by omega)]
      exact ⟨h1, h2⟩
    · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      right
      rw [inRange_iff (by omega)]
      simp only at h1 h2
      omega
  have w0 := hS 0 (by decide)
  rw [BitVec.add_zero, s0] at w0
  have hkd : (word st1.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m)))).toNat < 3 := by
    rw [w0]; show (E.load 0 32 8).toNat < 3; rw [hL 32 (by decide)]; exact hA.kind
  have he : entAt st1.data.dmem (eA (ptrAt st.data.dmem (vOf m)) (lenAt st.data.dmem (vOf m))) = (t, u) := by
    unfold entAt
    rw [w0, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
      hS 8 (by decide), hS 16 (by decide), hS 24 (by decide), hS 32 (by decide), s8, s16', s24, s32]
    show (tmOf (E.load 0 32 8) (E.regs .r14) (E.load 0 40 8), pair (E.regs .r15) (E.regs .r12)) = (t, u)
    rw [hL 32 (by decide), hL 40 (by decide)]
    show (tmOf _ (reg st.data .r14) _, pair (reg st.data .r15) (reg st.data .r12)) = (t, u)
    rw [hA.tm, hA.r15, hA.r12, FieldPowers.pair_split]
  have hmid := mid_push hpre hM hr hf (hm1.kept hwf) hlen he hkd
  rw [hA.app]
  exact ⟨e1, e2, hmid, e3, hmid.ko, hm1.df.trans hA.df⟩

end

end X86.Pilot.FmAdd
