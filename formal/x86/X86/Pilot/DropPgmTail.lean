module

public import X86.Pilot.DropPgmSteps

/-!
# The drop glue of `Program`: the tag

The return (`Ret`, `exitRet` from a point whose blocks are all of them), the prefixes in the tag 0 loops (`L75 i`,
`L82 i j`) and their splits, and the tag's dispatch (`s52`, one walk per tag, tag 0 saving the `Program`'s pointer at
8 in the frame: `pt16`).
-/

namespace X86.Pilot.DropPgm

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit X86.Pilot.DropCall X86.Code.F.Ptr_drop_glue_5d7b6841
open X86.Pilot.DropCoord (capOf ptrOf lenOf szOf bufB SameB same_off mem_buf)
open X86.Pilot.DropSeq (F F_ret F_ret8 saves savesOk saves_off exit_cs6 nw ld ptr_eval az_eval)
open X86.Pilot.DropSeq2 (K pM W Core Com Pt nums F_eq fmap eff_walk pt_mid)
open X86.Pilot.Drop4 (buf_ne buf_zero tag_bytes)

@[expose] public section

theorem off16 {a : BitVec 64} {o i : Nat} (hw : a.toNat + 72 ≤ 2 ^ 64) (ho : 16 ≤ o) (hi : o + i < 72) :
    ¬InRange a 16 (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [inRange_iff (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega

section
variable [AllocModel] {m : MachineData}

/-- The return. -/
def Ret [XHostV] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

def len160 (m : MachineData) : Nat := lenOf m.dmem (fa (pM m) 160)
def p160 (m : MachineData) : BitVec 64 := ptrOf m.dmem (fa (pM m) 160)
/-- Vector `i` of the vector at 160. -/
def oe (m : MachineData) (i : Nat) : BitVec 64 := elt m.dmem (fa (pM m) 160) 24 i
def ilen (m : MachineData) (i : Nat) : Nat := lenOf m.dmem (oe m i)
/-- Its element `j`. -/
def ie (m : MachineData) (i j : Nat) : BitVec 64 := elt m.dmem (oe m i) 32 j
def L75 (m : MachineData) (i : Nat) : List (BitVec 64 × Nat) := L52 m ++ outer m.dmem (pM m) i
def L82 (m : MachineData) (i j : Nat) : List (BitVec 64 × Nat) := L75 m i ++ inner m.dmem (oe m i) j

/-- The registers at the outer head: the index in R12, the vector's pointer and length in R14 and R15. -/
def rs75 (m : MachineData) (i : Nat) : List (Reg64 × BitVec 64) :=
  [(.r12, BitVec.ofNat 64 i), (.r14, p160 m), (.r15, BitVec.ofNat 64 (len160 m))]
/-- ... with `3 i` in R13. -/
def rs91 (m : MachineData) (i : Nat) : List (Reg64 × BitVec 64) :=
  [(.r12, BitVec.ofNat 64 i), (.r13, BitVec.ofNat 64 (3 * i)), (.r14, p160 m), (.r15, BitVec.ofNat 64 (len160 m))]
/-- ... in the inner loop: element `j`'s pointer field in RBX, the count left in RBP. -/
def rs82 (m : MachineData) (i j : Nat) : List (Reg64 × BitVec 64) :=
  [(.r12, BitVec.ofNat 64 i), (.r13, BitVec.ofNat 64 (3 * i)), (.r14, p160 m), (.r15, BitVec.ofNat 64 (len160 m)),
    (.rbx, ie m i j + BitVec.ofNat 64 16), (.rbp, BitVec.ofNat 64 (ilen m i - j))]

/-! ## Splits -/

theorem blk_nz (m : MachineData) (h : tagOf m.dmem (pM m) ≠ 0) : blkM m = L52 m := by
  rw [blk52]; unfold tailB; simp only [h, ↓reduceIte, List.append_nil]

theorem tail0 (m : MachineData) (h : tagOf m.dmem (pM m) = 0) :
    blkM m = L52 m ++ (outer m.dmem (pM m) (len160 m) ++ bufB m.dmem (fa (pM m) 160)) := by
  rw [blk52]; unfold tailB; rw [h]; rfl

theorem sp91 (m : MachineData) (ht : tagOf m.dmem (pM m) = 0) {i : Nat} (hi : i < len160 m) :
    ∃ q, blkM m = (L75 m i ++ inner m.dmem (oe m i) (ilen m i)) ++ (bufB m.dmem (oe m i) ++ q) ∧
      ∀ b ∈ bufB m.dmem (fa (pM m) 160), b ∈ q := by
  obtain ⟨r, hr⟩ := cat_split (fun i => oblk m.dmem (elt m.dmem (fa (pM m) 160) 24 i)) hi
  refine ⟨r ++ bufB m.dmem (fa (pM m) 160), ?_, fun b hb => List.mem_append_right _ hb⟩
  rw [tail0 m ht]; unfold L75 outer ilen oe; rw [hr]; simp only [oblk, List.append_assoc]

theorem sp82 (m : MachineData) (ht : tagOf m.dmem (pM m) = 0) {i j : Nat} (hi : i < len160 m) (hj : j < ilen m i) :
    ∃ q, blkM m = L82 m i j ++ (bufB m.dmem (ie m i j + BitVec.ofNat 64 8) ++ q) ∧
      (∀ b ∈ bufB m.dmem (oe m i), b ∈ q) ∧ ∀ b ∈ bufB m.dmem (fa (pM m) 160), b ∈ q := by
  obtain ⟨q, hq, hb⟩ := sp91 m ht hi
  obtain ⟨r, hr⟩ := cat_split (fun j => bufB m.dmem (elt m.dmem (oe m i) 32 j + BitVec.ofNat 64 8)) hj
  refine ⟨r ++ (bufB m.dmem (oe m i) ++ q), ?_, fun b h => List.mem_append_right _ (List.mem_append_left _ h),
    fun b h => List.mem_append_right _ (List.mem_append_right _ (hb b h))⟩
  rw [hq]; unfold L82 inner; rw [hr]; simp only [List.append_assoc]; rfl

theorem L75_succ (m : MachineData) (i : Nat) :
    L75 m i ++ inner m.dmem (oe m i) (ilen m i) ++ bufB m.dmem (oe m i) = L75 m (i + 1) := by
  unfold L75 outer; rw [cat_succ]; simp only [oblk, List.append_assoc]; rfl

/-! ## The return and the saved pointer -/

/-- **The return** from a point whose blocks are all of them, the pops decided. -/
theorem exitRet [XHostV] (hpre : Pre m) {d : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt N blkM m d L)
    (hL : blkM m = L) {R' : List (BitVec 64 × Nat)} {ret : BitVec 64} {S : SState} {st' : MachineState}
    (hwf : (Env.ofMachine d ((F m, 72) :: R') (fun _ => 0) ret).WF)
    (hm' : Match (Env.ofMachine d ((F m, 72) :: R') (fun _ => 0) ret) S st'.data)
    (sp : S.reg .rsp = some (.ptr 0 72)) (mem : S.mem = []) (pop : popsOk S 0 saves = true)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval (Env.ofMachine d ((F m, 72) :: R') (fun _ => 0) ret))) :
    Ret m st' := by
  have c := hpre.core
  obtain ⟨r0, hL0⟩ := hp.pfx
  have hF := fmap c hL0 hp.eff
  have hd : st'.data.dmem = d.dmem := hm'.dmem_eq hwf mem
  have hret : word d.dmem (F m + BitVec.ofNat 64 64) = word m.dmem (rspOf m) := by
    rw [F_ret]; exact word_congr hp.com.ret
  refine ⟨exit_ret (r := 0) rfl hF (o := 64) (by decide) hret hpc', exit_rsp hm' rfl sp (k := 72) (F_ret8 m), ?_,
    exit_saved hm' (r := 0) rfl hF pop (fun p hp' => ⟨by have := saves_off p hp'; omega, hp.com.sv p hp'⟩)
      fun q hq hn => absurd (exit_cs6 hq) hn⟩
  show Eff m st'.data (blkM m) (W m) K
  rw [hL]
  exact eff_walk c hL0 hp.eff (SameOutside.of_eq hd _) (fun p hp' => by rw [hd]; exact hp') hm'.df

/-- A walk writing the pushes' slot at 8 with the `Program`'s pointer. -/
theorem pt16 [Labels] (hpre : Pre m) {d d' : MachineData} {L : List (BitVec 64 × Nat)} (hp : Pt N blkM m d L)
    {ret : BitVec 64} {S : SState} (hwf : (Env.ofMachine d [(F m, 72), (pM m, 232)] (fun _ => 0) ret).WF)
    (hm : Match (Env.ofMachine d [(F m, 72), (pM m, 232)] (fun _ => 0) ret) S d')
    (hsp : S.reg .rsp = some (.ptr 0 8)) (hww : writesWithin S [(0, 0, 16)] = true)
    (hrg : S.regions[0]? = some 72) (hsl : loadSym S.mem 0 8 8 = .ptr 1 0) :
    Pt N blkM m d' L ∧ word d'.dmem (F m + BitVec.ofNat 64 8) = pM m := by
  have c := hpre.core
  obtain ⟨hFn, hW, hr, hK⟩ := nums c
  have t0 := c.tNw; have tW := c.tW; have hsp0 := c.sp
  have hN : N m = 232 := rfl
  unfold NoWrap at t0; unfold Apart at tW
  have hs : SameOutside d.dmem d'.dmem (InRange (F m) 16) := (hm.sameOutside_range hwf hww (r := 0) (sz := 72)
    (lo := 0) (hi := 16) rfl (by unfold NoWrap; omega) (by decide)).mono fun q h => by revert h; range_omega
  obtain ⟨r, hL⟩ := hp.pfx
  refine ⟨⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 8), ⟨fun q hq => ?_, fun i hi => ?_, fun i hi => ?_⟩, ⟨r, hL⟩,
    eff_walk c hL hp.eff (hs.mono fun q h => ?_) (hm.kept hwf) hm.df⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := saves_off q hq
    rw [hs.word fun i hi => off16 (by omega) h1 (by omega)]; exact hp.com.sv q hq
  · rw [hs _ (by range_omega)]; exact hp.com.ret i hi
  · rw [hs _ (by range_omega)]; exact hp.com.elems i hi
  · revert h; range_omega
  · rw [hm.word hwf (r := 0) (sz := 72) hrg rfl (by omega), hsl]; exact ptr_eval rfl

/-! ## The tag -/

/-- **The tag**: the return (tags 2 and 3), or for tag 0 the pointer saved and the outer head or its end. -/
theorem s52 [XHostV] {k : Nat} (hp : Placed code k) (hpre : Pre m) {st : MachineState} {v : BitVec 64}
    (h : At k 52 m (L52 m) (rsA m v) false st) :
    Eventually (stepX) (fun st' => Ret m st' ∨
      (tagOf m.dmem (pM m) = 0 ∧ 0 < len160 m ∧ At k 75 m (L75 m 0) (rs75 m 0) true st') ∨
      (tagOf m.dmem (pM m) = 0 ∧ At k 101 m (L75 m (len160 m)) [(.r14, p160 m)] true st')) st := by
  obtain ⟨hwf, hem, hes⟩ := envS hpre h.pt (vars := fun _ => 0) (ret := 0)
  have hm0 := matchS (ret := 0) h.pt.rsp h.regs.1
  have hmm : Mapped m.dmem (fa (pM m) 224) 4 := fun q hq => by
    have := hes (224 + q) (by omega)
    rw [fa_add, ← this]; exact hem _ (by omega)
  have htb := tag_bytes hmm
  have hmT : ∀ t, tagOf m.dmem (pM m) = t →
      Match (Env.ofMachine st.data [(F m, 72), (pM m, 232)] (fun _ => 0) 0) (tS t) st.data := by
    intro t ht
    refine hm0.withKnownBytes fun q hq => ?_
    rw [Env.base_eq (b := pM m) (n := 232) rfl]
    show st.data.dmem.get? _ = some (byteOf (BitVec.ofNat 64 t) q)
    rw [hes (224 + q) (by omega), ← fa_add, ← ht]; exact htb q hq
  have hneq : ∀ t, tagOf m.dmem (pM m) = t → t ≠ 0 → blkM m = L52 m := fun t ht h0 => blk_nz m (ht ▸ h0)
  rcases hpre.tag with h0 | h2 | h3
  · ok_split w52a_ok with sp0 sp1 ww0 ww1 sl0 sl1 r140 r141 r151 r121 rg0 rg1
    have hlen := az_eval (Env.ofMachine st.data [(F m, 72), (pM m, 232)] (fun _ => 0) 0) (.load 1 176 8)
    rw [ldS hem hes 176 (by omega)] at hlen
    have hln : len160 m = (word m.dmem (fa (pM m) 176)).toNat := len_fa _ _ _
    have h14 : ∀ {d}, reg d .r14 = (Sym.load 1 168 8).eval (Env.ofMachine st.data [(F m, 72), (pM m, 232)]
        (fun _ => 0) 0) → reg d .r14 = p160 m :=
      fun h => h.trans ((ldS hem hes 168 (by omega)).trans (ptr_fa _ _ _).symm)
    have hL0 : L75 m 0 = L52 m := by unfold L75; rw [show outer m.dmem (pM m) 0 = [] from rfl, List.append_nil]
    refine walk_then hp w52a hwf (by walk_ret) h.pc (hmT 0 h0) ⟨fun st' ⟨hm', hcd, hpc'⟩ =>
      .done _ (.inr (.inr ?_)), fun st' ⟨hm', hcd, hpc'⟩ => .done _ (.inr (.inl ?_)), trivial⟩
    · have hl0 : len160 m = 0 := by
        have := hcd.1; dsimp only at this; rw [hlen] at this; rw [hln]; exact of_decide_eq_true this
      obtain ⟨hpt, hsl⟩ := pt16 hpre h.pt hwf hm' sp0 ww0 (by rw [rg0]; rfl) sl0
      refine ⟨h0, hpc', ?_, ⟨h14 (hm'.regs .r14 _ r140), trivial⟩, fun _ => hsl⟩
      rw [hl0, hL0]; exact hpt
    · have hl0 : len160 m ≠ 0 := by
        have := hcd.1; dsimp only at this; rw [hlen] at this; rw [hln]; exact of_decide_eq_false this
      obtain ⟨hpt, hsl⟩ := pt16 hpre h.pt hwf hm' sp1 ww1 (by rw [rg1]; rfl) sl1
      refine ⟨h0, by omega, hpc', hL0 ▸ hpt, ⟨(hm'.regs .r12 _ r121), h14 (hm'.regs .r14 _ r141), ?_, trivial⟩,
        fun _ => hsl⟩
      refine (hm'.regs .r15 _ r151).trans ?_
      rw [show (Sym.load 1 176 8).eval (Env.ofMachine st.data [(F m, 72), (pM m, 232)] (fun _ => 0) 0) = _ from
        ldS hem hes 176 (by omega), hln, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · ok_split w52b_ok with sp0 mem0 pop0 rg0
    exact walk_then hp w52b hwf (by walk_ret) h.pc (hmT 2 h2) ⟨fun st' ⟨hm', _, hpc'⟩ =>
      .done _ (.inl (exitRet hpre h.pt (hneq 2 h2 (by decide)) hwf hm' sp0 mem0 pop0 hpc')), trivial⟩
  · ok_split w52c_ok with sp0 mem0 pop0 rg0
    exact walk_then hp w52c hwf (by walk_ret) h.pc (hmT 3 h3) ⟨fun st' ⟨hm', _, hpc'⟩ =>
      .done _ (.inl (exitRet hpre h.pt (hneq 3 h3 (by decide)) hwf hm' sp0 mem0 pop0 hpc')), trivial⟩

end

end

end X86.Pilot.DropPgm
