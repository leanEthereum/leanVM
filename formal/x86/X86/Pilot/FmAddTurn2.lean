module

public import X86.Pilot.FmAddTurn

/-!
# `leaf::Formula::add`: `TurnOk`

`turnStep`: `wL` calls `add` on element `j` (`pre_elem`, the contract at a smaller depth); back at 175 the vector is
`Mid` against the entry (`mid_trans`) with element `j` added, and `wC` reaches the next head or, after the last element,
returns with `res`.
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm pushT)
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

variable [XHostV] [AllocModel]

omit [AllocModel] in
theorem accJ_succ (m : MachineData) (cs : List Coord) (j : Nat) (h : j < cs.length) :
    accJ m cs (j + 1) = fA (gpw m) (pubOf m).toNat (wOf m) cs[j] (accJ m cs j) :=
  fAL_take _ _ _ _ cs j h

/-- **`Sum`'s turn**. -/
theorem turnStep {k : Nat} : TurnOk k := by
  intro hp hc m hpre hself q cs j st hsa hH
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre
  have hal := hpre.al
  have hM := hH.mid
  have hj := hH.lt
  have hbm := frame_mapped hpre hM
  have hbn := bNw hpre
  unfold NoWrap at hbn
  have hwf : (EF st.data m (Host.addrOf (k + 175)).toBitVec).WF := by env_auto
  have hm : Match (EF st.data m (Host.addrOf (k + 175)).toBitVec) SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hH.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  ok_split wL_ok with ldi lsi ldx lcx l8 l9 l12 l13 l14 lsp lk l24 lww lr
  walk_leaves hp wL hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  have hsp1 : rspOf st1.data = B m + BitVec.ofNat 64 8 := (reg_of hm1 lsp).trans (eval_ptr rfl 8)
  have hb8 : (B m + BitVec.ofNat 64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hf1 : SameOutside st.data.dmem st1.data.dmem
      (fun a => InRange (B m + BitVec.ofNat 64 8) 8 a ∨ InRange (B m + BitVec.ofNat 64 24) 8 a) :=
    (frR hm1 hwf lww (r := 0) rfl rfl).mono fun a ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · left; rw [inRange_add_iff (by omega)]; exact ⟨h1, h2⟩
      · right; rw [inRange_add_iff (by omega)]; exact ⟨h1, h2⟩
  have hM1 := mid_stack hpre hM (hf1.mono fun a h => by
    rcases h with h | h <;> (rw [inRange_add_iff (by omega)] at h; rw [inRange_iff (by omega)]; omega))
    (hm1.kept hwf)
  have kr1 : ∀ r ∈ [Reg64.rbx, .rbp, .r15], reg st1.data r = reg st.data r := fun r hr => reg_all hm1 lk hr
  have hdn := cntL_drop cs j hj
  obtain ⟨hP1, hdep, hc1', hs⟩ := pre_elem hpre hsa hj hM1 (by omega)
    ((reg_of hm1 ldi).trans hH.rdi) ((reg_of hm1 lcx).trans hH.r15) ((reg_of hm1 l8).trans hH.rbx)
    ((reg_of hm1 l9).trans hH.r9) hsp1 (hm1.df.trans (hH.df.trans hpre.stk.df))
  refine call_leaf (env := EF st.data m (Host.addrOf (k + 175)).toBitVec) hpc1 hself ⟨hP1, hdep⟩
    fun st2 hpc2 hsp2 hq2 => ?_
  obtain ⟨hMc, hSv⟩ := hq2
  have hgp : gpw st1.data = gpw m := funext fun e => tables_keep hpre hM1.fr (fun a h => ro_out h) e
  have hres1 : res st1.data = accJ m cs (j + 1) := by
    rw [accJ_succ m cs j hj, res, hc1', hgp,
      show pubOf st1.data = pubOf m from (reg_of hm1 lcx).trans hH.r15,
      show wOf st1.data = wOf m by
        unfold wOf
        rw [show hiOf st1.data = hiOf m from (reg_of hm1 ldx).trans hH.rax,
          show loOf st1.data = loOf m from (reg_of hm1 lsi).trans hH.rcx],
      show ptrM st1.data = ptrAt st1.data.dmem (vOf m) by unfold ptrM; rw [hs.v],
      show lenM st1.data = lenAt st1.data.dmem (vOf m) by unfold lenM; rw [hs.v], hM1.ents, hs.k, hM1.k]
  rw [hres1] at hMc
  have hlen2 : lenAt st2.data.dmem (vOf m) ≤ lenAt st1.data.dmem (vOf m) + cnt cs[j] := by
    have e2 := hMc.ents
    rw [hs.v] at e2
    have hl := fA_len (gpw m) (pubOf m).toNat (wOf m) cs[j] (accJ m cs j)
    rw [← accJ_succ m cs j hj, ← e2, ents_length, ← hM1.ents, ents_length] at hl
    exact hl
  have hM2 := mid_trans hpre hs hM1 hMc (n' := cntL (cs.drop (j + 1))) (by have := hM1.fit; omega)
  have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 16 := by rw [hsp2, hsp1, BitVec.add_assoc]; rfl
  have hbm2 := frame_mapped hpre hM2
  have kc : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r := hSv.1
  have hwf2 : (EF st2.data m 0).WF := by env_auto
  have hm2 : Match (EF st2.data m 0) SL st2.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp2'.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  have hrbp : reg st2.data .rbp = BitVec.ofNat 64 (32 * (cs.length - j)) :=
    (kc .rbp rfl).trans ((kr1 .rbp (by simp)).trans hH.rbp)
  have hfc : ∀ o, 8 ≤ o → o + 8 ≤ 224 → word st2.data.dmem (B m + BitVec.ofNat 64 o) =
      word st1.data.dmem (B m + BitVec.ofNat 64 o) := fun o h1 h2 => frame_call hpre hs hM1 hMc h1 h2
  have hws1 : WordsAt st1.data.dmem (B m) (ws m) := hH.words.keep hf1 fun p hp i hi h => by
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [← add_ofNat_add] at h
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rcases h with h | h <;>
        (simp only at h; rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h; omega))
  have hoff : ∀ p ∈ ws m, 8 ≤ p.1 ∧ p.1 + 8 ≤ 224 := by
    intro p hp
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  have hws2 : WordsAt st2.data.dmem (B m) (ws m) := fun p hp => by
    rw [hfc p.1 (hoff p hp).1 (hoff p hp).2]
    exact hws1 p hp
  have hx : 32 * (cs.length - j) < 2 ^ 64 := by have := hsa.lt; omega
  have hcond : (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (reg st2.data .rbp)) =
      BitVec.ofNat 64 (32 * (cs.length - j - 1)) := by
    rw [hrbp, sub32 (by omega) hx]
  ok_split wC_ok with cdi ccx c9 cax cbp ck csp cmem csp1 cpo cmem1 cr1
  walk_leaves hp wC hwf2 hpc2 hm2 [] as st3 hm3 hc3 hpc3
  · have h := hc3.1
    simp only at h
    rw [neT] at h
    have h' : (Sym.bin .add .W64 (.lit 18446744073709551584) (.reg .rbp)).eval (EF st2.data m 0) =
        BitVec.ofNat 64 (32 * (cs.length - j - 1)) := hcond
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    have h2 : ¬BitVec.ofNat 64 (32 * (cs.length - j - 1)) = BitVec.ofNat 64 0 := by rw [← h']; exact h
    rw [ofNat_eq0 (by omega)] at h2
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 cmem
    have kr3 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg st3.data r = reg st2.data r :=
      fun r hr => reg_all hm3 ck hr
    refine .done _ (.inl ⟨hpc3, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (reg_of hm3 csp).trans (eval_ptr rfl 16),
      by rw [hd3]; exact hws2, hm3.df.trans (hSv.2.2.trans (hm1.df.trans hH.df)), by rw [hd3]; exact hM2⟩)
    · rw [show reg st3.data .rdi = _ from reg_of hm3 cdi]
      show (EF st2.data m 0).load 0 24 8 = _
      rw [load_eq (r := 0) rfl hbm2 (by decide), hfc 24 (by decide) (by decide)]
      have := hm1.word hwf (r := 0) (sz := 224) (by rw [lr]; rfl) rfl (o := 24) (by decide)
      rw [this, l24]
      show BinOp.apply .add .W64 (reg st.data .rdi) (BitVec.ofNat 64 32) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rdi, BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * j + 32 = 32 * (j + 1) by omega]
    · rw [show reg st3.data .rbp = _ from reg_of hm3 cbp]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (reg st2.data .rbp) = _
      rw [hcond, show cs.length - j - 1 = cs.length - (j + 1) by omega]
    · rw [show reg st3.data .rax = _ from reg_of hm3 cax]
      exact (kc .r12 rfl).trans ((reg_of hm1 l12).trans hH.rax)
    · rw [show reg st3.data .rcx = _ from reg_of hm3 ccx]
      exact (kc .r13 rfl).trans ((reg_of hm1 l13).trans hH.rcx)
    · rw [show reg st3.data .r9 = _ from reg_of hm3 c9]
      exact (kc .r14 rfl).trans ((reg_of hm1 l14).trans hH.r9)
    · rw [kr3 _ (by simp), kc .r15 rfl, kr1 _ (by simp)]; exact hH.r15
    · rw [kr3 _ (by simp), kc .rbx rfl, kr1 _ (by simp)]; exact hH.rbx
  · have h := hc3.1
    simp only at h
    rw [neT] at h
    have h' : (Sym.bin .add .W64 (.lit 18446744073709551584) (.reg .rbp)).eval (EF st2.data m 0) =
        BitVec.ofNat 64 (32 * (cs.length - j - 1)) := hcond
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h
    have h2 : BitVec.ofNat 64 (32 * (cs.length - j - 1)) = BitVec.ofNat 64 0 := by rw [← h']; exact h
    rw [ofNat_eq0 (by omega)] at h2
    have hlen : cs.length = j + 1 := by omega
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 cmem1
    obtain ⟨e1, e2, e3⟩ := exitR hws2 hbm2 hm3 csp1 cpo hpc3
    have hres : res m = accJ m cs (j + 1) := by
      rw [res, hsa.c, accJ, ← hlen, List.take_length]
      rfl
    have hz : cntL (cs.drop (j + 1)) = 0 := by rw [← hlen, List.drop_length]; rfl
    rw [hz] at hM2
    rw [hres]
    refine .done _ (.inr ⟨e1, e2, by rw [hd3]; exact hM2, e3, by rw [hd3]; exact hM2.ko,
      hm3.df.trans (hSv.2.2.trans (hm1.df.trans hH.df))⟩)

end

end X86.Pilot.FmAdd
