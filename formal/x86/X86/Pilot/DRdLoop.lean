module

public import X86.Pilot.DRdGeo
public import X86.Pilot.DRdMul
public import X86.Pilot.ADEqT
import all X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round
public meta import X86.Sym

/-!
# `round`: the entry and the loop's head

The entry (`w0`) spills the arguments and the saves into the frame and reaches the loop's head (31) with no pair
summed (`entry`); `u`'s two elements exclude the empty loop's leaf. At the head (`L31 i`), pairs `0..i` of `u` and `m`
are summed (`accM`) in R15:RBX (`g1`) and R14:R12 (`g_inf`).
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round
open X86.Pilot.LayerMulAdd (tV tVal tV_val)
open X86.Pilot.VecLanes (G0 G1)

@[expose] public section

/-- Pairs `0..i` of `roundMsg`'s sums. -/
def accM (g : V) (u mm : List V) (i : Nat) : V × V :=
  (List.range i).foldl (fun (acc : V × V) i =>
    let (u0, u1) := (u.getD (2 * i) 0, u.getD (2 * i + 1) 0)
    let (m0, m1) := (mm.getD (2 * i) 0, mm.getD (2 * i + 1) 0)
    (acc.1 ^^^ mulF128 g u1 m1, acc.2 ^^^ mulF128 g (u0 ^^^ u1) (m0 ^^^ m1))) (0, 0)

theorem roundMsg_eq (g : V) (u mm : List V) : roundMsg g u mm = accM g u mm (u.length / 2) := rfl

theorem accM_succ (g : V) (u mm : List V) (i : Nat) : accM g u mm (i + 1) =
    ((accM g u mm i).1 ^^^ mulF128 g (u.getD (2 * i + 1) 0) (mm.getD (2 * i + 1) 0),
      (accM g u mm i).2 ^^^ mulF128 g (u.getD (2 * i) 0 ^^^ u.getD (2 * i + 1) 0)
        (mm.getD (2 * i) 0 ^^^ mm.getD (2 * i + 1) 0)) := by
  unfold accM
  rw [List.range_succ, List.foldl_append]
  rfl

/-- Element `j` of a vector. -/
theorem vecV_getD (d : DataMem) (v : BitVec 64) {j : Nat} (hj : j < lenAt d v) :
    (vecV d v).getD j 0 = word128 d (ptrAt d v + BitVec.ofNat 64 (16 * j)) := by
  simp only [vecV, elV, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some]

theorem lcpi26 : ((X86.Code.image.find ".LCPI26_0").map fun p => usizes p.1) = some 16 := by decide +kernel
theorem lcpi298 : ((X86.Code.image.find ".LCPI298_0").map fun p => usizes p.1) = some 16 := by decide +kernel
theorem rcSize : ((X86.Code.image.find KeccakF.rcL).map fun p => usizes p.1) = some 192 := by decide +kernel

/-- Two ranges of a layout, as numbers. -/
macro "lay_ap " h:term:max i:num j:num " as " x:ident : tactic => `(tactic| (
  have $x := Lay.ap $h (i := $i) (j := $j) (by decide) (by simp [blks, hdrs])
  simp only [Fx, blks, hdrs, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem_cons_succ,
    List.getElem_cons_zero, SepR] at $x:ident))

section
variable [XHost] [AllocModel]

/-- `G_SPILL` at `.LCPI26_0`. -/
def T26 : BitVec 64 := (Labels.label ".LCPI26_0").toBitVec

/-- The loop's head with pairs `0..i` summed. -/
structure L31 (k K : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 31)
  lt : i < lenAt m.dmem (uOf m) / 2
  rsp : rspOf st.data = B m + BitVec.ofNat 64 16
  cf : CallFrame m (B m) (ws m) st.data
  ut : SameOutside m.dmem st.data.dmem (InRange (B m) 152)
  rcx : reg st.data .rcx = ptrAt m.dmem (uOf m)
  rdx : reg st.data .rdx = ptrAt m.dmem (mOf m)
  rsi : reg st.data .rsi = word m.dmem (mOf m + BitVec.ofNat 64 16)
  rdi : (reg st.data .rdi).toNat = 2 * ((lenAt m.dmem (uOf m) + 1) / 2)
  rax : (reg st.data .rax).toNat = 2 * (lenAt m.dmem (uOf m) / 2)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (2 * i)
  r9 : reg st.data .r9 = BitVec.ofNat 64 (12 + 16 * i)
  mm0 : st.data.zmms.get512 .mm0 = tVal
  r15 : reg st.data .r15 = ADModel.lo (accM gS (vecV m.dmem (uOf m)) (vecV m.dmem (mOf m)) i).1
  rbx : reg st.data .rbx = ADModel.hi (accM gS (vecV m.dmem (uOf m)) (vecV m.dmem (mOf m)) i).1
  r14 : reg st.data .r14 = ADModel.lo (accM gS (vecV m.dmem (uOf m)) (vecV m.dmem (mOf m)) i).2
  r12 : reg st.data .r12 = ADModel.hi (accM gS (vecV m.dmem (uOf m)) (vecV m.dmem (mOf m)) i).2

variable {K : Nat} {m : MachineData}

/-- The entry's environment. -/
abbrev E0 (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(B m, 160), (T26, 16), (uOf m, 24), (mOf m, 24)] (fun _ => 0) (Host.addrOf (k + 124)).toBitVec

theorem t26_bytes (hpre : Pre K m) : BytesAt m.dmem T26 ImageFacts.gSpill :=
  Loaded.bytesAt (l := ".LCPI26_0") hpre.rd.img (by decide +kernel)

theorem t26_tbl (hpre : Pre K m) : NoWrap T26 16 ∧ T26.toNat % 16 = 0 :=
  hpre.rd.tbl ".LCPI26_0" (by simp)

/-- `u`'s length word is at least two. -/
theorem nu2 (hpre : Pre K m) : 2 ≤ (nuW m).toNat := hpre.u2

/-- **The entry**: to the loop's head with nothing summed. -/
theorem entry {k : Nat} (hp : Placed code k) (hpre : Pre K m) :
    Eventually stepX (L31 k K m 0) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨hBm, hBn⟩ := frameB hpre
  have hL := lay0 hpre
  lay_ap hL 3 5 as a35
  lay_ap hL 4 5 as a45
  lay_ap hL 3 4 as a34
  have a35' := a35 (by decide) (by omega)
  have a45' := a45 (by decide) (by omega)
  have a34' := a34 (by decide) (by decide)
  obtain ⟨huM, huN⟩ := hpre.rd.hMap (uOf m) (by simp [hdrs])
  obtain ⟨hmM, hmN⟩ := hpre.rd.hMap (mOf m) (by simp [hdrs])
  obtain ⟨tN, tA⟩ := t26_tbl hpre
  have hW := hpre.rd.stk.wNw
  have tW : Apart T26 16 (W K m) (stack + K + 8) := ADEqT.apart_img lcpi26 (by decide) (by decide)
    hpre.rd.imgSep (r := (W K m, stack + K + 8)) (by simp) hW (by show 0 < stack + K + 8; omega)
  have tU : Apart T26 16 (uOf m) 24 := ADEqT.apart_img lcpi26 (by decide) (by decide) hpre.rd.imgSep
    (r := (uOf m, 24)) (by simp [hdrs]) huN (by show 0 < 24; decide)
  have tM : Apart T26 16 (mOf m) 24 := ADEqT.apart_img lcpi26 (by decide) (by decide) hpre.rd.imgSep
    (r := (mOf m, 24)) (by simp [hdrs]) hmN (by show 0 < 24; decide)
  have hT := t26_bytes hpre
  obtain ⟨hT0, hT1⟩ := ImageFacts.gSpill_words hT
  have hTm : Mapped m.dmem T26 16 := Mapped.of_bytesAt hT
  unfold Apart at a35' a45' a34' tW tU tM
  unfold NoWrap at huN hmN tN hW hBn
  have hwf : (E0 k m).WF := by env_auto
  have hm : Match (E0 k m) S0 m := by
    have h0 : Match (E0 k m) (init [160, 16, 24, 24] [(.rsp, .ptr 0 152)] [(".LCPI26_0", 1)]) m :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨(eval_ptr rfl 152).trans ?_ |>.symm, trivial⟩
        ⟨rfl, trivial⟩
        trivial trivial
    · refine ((((h0.withAlign ?_).withAlign ?_).withKnownWords ?_).withAlias ?_).withAlias ?_
      · rw [Env.base_eq (b := B m) (n := 160) rfl]
        have := hpre.rd.al
        omega
      · rw [Env.base_eq (b := T26) (n := 16) rfl]; exact tA
      · intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact ⟨rfl, T26, 16, rfl, hTm.shift (by decide), by rw [BitVec.add_zero]; exact hT0⟩
        · exact ⟨rfl, T26, 16, rfl, hTm.shift (by decide), hT1⟩
      · show reg m .rcx = (E0 k m).base 2 + BitVec.ofInt 64 0
        rw [Env.base_eq (b := uOf m) (n := 24) rfl]; simp [uOf]
      · show reg m .r8 = (E0 k m).base 3 + BitVec.ofInt 64 0
        rw [Env.base_eq (b := mOf m) (n := 24) rfl]; simp [mOf]
    · show B m + BitVec.ofNat 64 152 = rspOf m
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  have hl16 : (E0 k m).load 2 16 8 = nuW m := load_eq rfl huM (by decide)
  have hsh : ((nuW m).ushiftRight (shiftCount Width.W64 1#64)).toNat = (nuW m).toNat / 2 := by
    rw [show shiftCount Width.W64 1#64 = 1 from rfl]
    exact (BitVec.toNat_ushiftRight _ _).trans (Nat.shiftRight_eq_div_pow _ _)
  have h2 := nu2 hpre
  have hnu : (nuW m).toNat * 16 < 2 ^ 63 := by
    have := (hpre.rd.vec (uOf m) (by simp [hdrs])).le
    have := (hpre.rd.vec (uOf m) (by simp [hdrs])).capOk
    unfold lenAt capAt at *
    unfold nuW
    omega
  ok_split w0_ok with h0ax h0sp hk1 h1ax h1cx h1dx h1si h1di h1sp h1r8 h1r9 h1bx h1r12 h1r14 h1r15 h1v hfr hww hrg
  walk_leaves hp w0 hwf rfl hm [hl16, hsh]
  refine .done _ ?_
  have hw : ∀ o, o + 8 ≤ 160 → word st'.data.dmem (B m + BitVec.ofNat 64 o) =
      (loadSym w0.S1.mem 0 o 8).eval (E0 k m) := fun o ho => hm'.word hwf (by rw [hrg]; rfl) rfl ho
  have hfr' := hfr
  unfold frameOk at hfr'
  ok_split hfr' with f56 f64 f72 f32 f40 f48 f104 f112 f120 f128 f136 f144
  have hf1 := frR hm' hwf hww (r := 0) rfl (by decide)
  have hut : SameOutside m.dmem st'.data.dmem (InRange (B m) 152) := hf1.mono fun q h => by
    have := inLim (lo := 0) (hi := 152) (by decide) h
    rw [inRange_iff (by omega)]
    omega
  have hz : ∀ x : V, x = 0 → ADModel.lo x = 0 ∧ ADModel.hi x = 0 := by
    rintro x rfl; exact ⟨rfl, rfl⟩
  have hacc : accM gS (vecV m.dmem (uOf m)) (vecV m.dmem (mOf m)) 0 = (0, 0) := rfl
  refine ⟨hpc', by unfold lenAt; show 0 < (nuW m).toNat / 2; omega, by reg_auto [], ⟨?_, hm'.df, hm'.kept hwf⟩,
    hut, ?_, ?_, ?_, ?_, ?_, (reg_of hm' h1r8).trans rfl, (reg_of hm' h1r9).trans rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hw 32 (by decide), f32]; rfl
    · rw [hw 40 (by decide), f40]; rfl
    · rw [hw 48 (by decide), f48]; rfl
    · rw [hw 56 (by decide), f56]; exact hl16
    · rw [hw 64 (by decide), f64]; rfl
    · rw [hw 72 (by decide), f72]; rfl
    · rw [hw 104 (by decide), f104]; rfl
    · rw [hw 112 (by decide), f112]; rfl
    · rw [hw 120 (by decide), f120]; rfl
    · rw [hw 128 (by decide), f128]; rfl
    · rw [hw 136 (by decide), f136]; rfl
    · rw [hw 144 (by decide), f144]; rfl
    · show word st'.data.dmem (B m + BitVec.ofNat 64 152) = word m.dmem (rspOf m)
      have e152 : B m + BitVec.ofNat 64 152 = rspOf m := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      rw [e152]
      exact keepW hut (by omega) fun q hq => by rw [inRange_iff (by omega)] at hq; omega
  · refine (reg_of hm' h1cx).trans ?_; exact load_eq rfl huM (by decide)
  · refine (reg_of hm' h1dx).trans ?_; exact load_eq rfl hmM (by decide)
  · refine (reg_of hm' h1si).trans ?_; exact load_eq rfl hmM (by decide)
  · rw [show reg st'.data _ = _ from reg_of hm' h1di]
    show (BinOp.apply .and .W64 (BinOp.apply .add .W64 ((E0 k m).load 2 16 8) 1#64)
      (BitVec.ofNat 64 18446744073709551614)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, hl16]
    rw [and_mask _ (k := 1) (by decide) (by decide), BitVec.toNat_add]
    unfold lenAt
    show 2 ^ 1 * ((((nuW m).toNat + (1#64).toNat) % 2 ^ 64) / 2 ^ 1) = 2 * (((nuW m).toNat + 1) / 2)
    simp only [BitVec.toNat_ofNat]
    omega
  · rw [show reg st'.data _ = _ from reg_of hm' h1ax]
    show (BinOp.apply .add .W64 (BinOp.apply .shr .W64 ((E0 k m).load 2 16 8) 1#64)
      (BinOp.apply .shr .W64 ((E0 k m).load 2 16 8) 1#64)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64, hl16]
    rw [BitVec.toNat_add, hsh]
    unfold lenAt
    show ((nuW m).toNat / 2 + (nuW m).toNat / 2) % 2 ^ 64 = 2 * ((nuW m).toNat / 2)
    omega
  · rw [hm'.vregs .mm0 tV h1v]; exact tV_val _
  · refine (reg_of hm' h1r15).trans ?_; rw [hacc]; rfl
  · refine (reg_of hm' h1bx).trans ?_; rw [hacc]; rfl
  · refine (reg_of hm' h1r14).trans ?_; rw [hacc]; rfl
  · refine (reg_of hm' h1r12).trans ?_; rw [hacc]; rfl

end

end

end X86.Pilot.DRd
