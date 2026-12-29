module

public import ProverAsm.Bus.X64.Sort.QsL.Next
public import ProverAsm.Bus.X64.Sort.Qs.Rec

/-!
# A Lomuto `quicksort`: the call on the left part

`fs_step`: after the partition by `is_less`, the pivot back to the count (`bk_mem`), then `quicksort` on the left
part with the ancestor pivot and the limit decremented (`rec_pre`), back at `rq` with the left part sorted
(`rec_mem`) and the pivot joining the done prefix (`bk_loop`).
-/

namespace ProverAsm.Bus.X64.Sort.QsL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs

set_option Elab.async false

@[expose] public section

section
variable [Host] {Stp : MachineState → Prop} {s : Shape} {α : Type} [Inhabited α] {E : Elem α s.sz s.ko} {rt : Runtime}
  {S S' L k : Nat}
  {σ : RtState} {xs : List α} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **After the partition by `is_less`**: the pivot back to the count and the call of `quicksort` on the left part,
back at `rq` with a right part shorter than `cur`; or `Stp`. -/
theorem fs_step (C : Code s) (hs : ShapeOk s) (hpre : Pre s E rt S L σ xs m0) (hS' : S' + 96 ≤ S)
    (hp : Placed C.code k) {L' : Nat} (hL' : L - 1 ≤ L')
    (hq : 0 < L → QuicksortS Stp C.selfL rt S' E.At s.sz E.Le L') {zero : Bool}
    (hA : AtP s k S σ xs m0 (fs s zero) (PFs s E rt S L σ xs m0 false zero) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', AtP s k S σ xs m0 (rq s) (PRq s E rt S L σ xs m0) g' st' ∧
      (g' 43).toNat < (g 21).toNat) ∨ Stp st') st := by
  have hS : 96 ≤ S := by omega
  have hA' : AtP s k S σ xs m0 (bcut s false zero) (PFs s E rt S L σ xs m0 false zero) g st := hA
  obtain ⟨σc, pre, p, ys, M, kk, hP, hMp, hsp, hkM, hz, h30⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := C.wFs zero
  set A := fs s zero with hAdef
  set E0 := A.envAt k g st.data with hE0
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have hsz8 := hs.sz8
  have hx8 := Nat.mul_le_mul_right xs.length hsz8
  have mle : ∀ a b, a ≤ b → s.sz * a ≤ s.sz * b := fun a b h => Nat.mul_le_mul_left _ h
  have hlen := part_len hP
  have hML : M.length = ys.length := hMp.length_eq
  have hk60 : kk < 2 ^ 60 := by omega
  have hn : ys.length + 1 < 2 ^ 64 := by omega
  have e20 := hP.v
  have e21 := hP.n
  have e40 := bk_e40 hs hA' h30 hk60
  have hl : LimOk s.sz 96 xs m0 A g (limOf A) :=
    bk_lim (xs := xs) (M := M) (eq := false) (zero := zero) (by rw [hML]; exact hlen) hkM e20 e40
  have hA0 : A.rs[0]? = some (17, 104) := rfl
  have hAd : ∀ q ∈ A.dirty, q = (0, 0, 96) := fun q hq => List.mem_singleton.mp hq
  -- the model: the pivot swapped to the count
  obtain ⟨he, hc, hL, hR⟩ := bk_split (E := E) hMp hsp hkM
  set V := swapL (p :: M) 0 kk with hV
  set Lp := V.take kk with hLp
  set R := V.drop (kk + 1) with hRd
  have hVl : V.length = M.length + 1 := by rw [hV, swapL_length]; rfl
  have hLl : Lp.length = kk := by rw [hLp, List.length_take]; omega
  have hRl : R.length = ys.length - kk := by rw [hRd, List.length_drop, hVl]; omega
  -- the regions
  have r1 : (A.regions g)[1]? = some (g 20, s.sz) := by
    show ((bcut s false zero).regions g)[1]? = _; rw [Cut.regions_get, bcut_rs]; rfl
  have r2 : zero = false → (A.regions g)[2]? = some (g 40, s.sz) := fun hz' => by
    show ((bcut s false zero).regions g)[2]? = _; rw [Cut.regions_get, bcut_rs, hz']; rfl
  have hin1 : InSl s.sz xs m0 (g 20) s.sz := ⟨s.sz * pre.length, by
    have := mle (pre.length + 1) xs.length (by omega); rw [Nat.mul_succ] at this; omega, by rw [e20]⟩
  have hin2 : zero = false → InSl s.sz xs m0 (g 40) s.sz := fun hz' => ⟨s.sz * pre.length + s.sz * kk, by
    have := mle (pre.length + kk + 1) xs.length (by omega); rw [Nat.mul_succ, Nat.mul_add] at this; omega, by
    rw [e40 hz', e20, off, addr_add]⟩
  have hregs : ∀ r, 1 ≤ r → ∀ b n, (A.regions g)[r]? = some (b, n) → RegOk s.sz 96 S σ xs m0 A r b n := by
    intro r hr b n hb
    match r, hr with
    | 1, _ =>
      rw [r1] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
      exact regOk_of_sl hpre hin1 (by omega) (by
        rw [show A.born = (bcut s false zero).born from rfl, bcut_born]; cases zero <;> simp)
    | 2, _ =>
      cases hz' : zero
      · rw [r2 hz'] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb).symm
        exact regOk_of_sl hpre (hin2 hz') (by omega) (by
          rw [show A.born = (bcut s false zero).born from rfl, bcut_born, hz']; simp)
      · rw [hAdef, hz', show ((fs s true).regions g)[2]? = ((bcut s false true).regions g)[2]? from rfl,
          Cut.regions_get, bcut_rs] at hb
        simp [rs0] at hb
    | r + 3, _ =>
      rw [show (A.regions g)[r + 3]? = ((bcut s false zero).regions g)[r + 3]? from rfl, Cut.regions_get,
        bcut_rs] at hb
      cases zero <;> simp [rs0] at hb
  refine At2.walk hp hA (cuts := cuts s) (jt := C.jt) hw (allOf_of_forall fun lf hlf => ?_)
    (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold fsOk at h
    cases hst : lf.stop with
    | call l i =>
      rw [hst] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      show _ = _
      rw [h.1.1.1.1.1.1.1.1.1.1.1.2]
      rfl
    | _ => first | trivial | (rw [hst] at h; exact absurd h (by simp))
  intro st1 ⟨hm, hc', hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold fsOk at h
  cases hst : lf.stop with
  | stuck _ =>
    rw [hst] at h
    have hu : (SBool.cmp .ult .W64 (.var 30) (.var 21)).eval E0 = true := by
      show CmpOp.apply .ult .W64 (g 30) (g 21) = true
      rw [Coarsen.ult64, h30, e21, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hn]
      simp only [decide_eq_true_eq]; omega
    have := condB_eval hc' h
    rw [ev_not, hu] at this
    simp at this
  | call l i =>
    rw [hst] at hpc h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl', hi⟩, hok⟩, s22⟩, s41⟩, s42⟩, s43⟩, rsp⟩, rdi⟩, rsi⟩, rdx⟩, rcx⟩, hW⟩ := h
    subst hl' hi
    have hw' := ww_of_callOk2 hok
    obtain ⟨-, hk1, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw' hl
    have hk01 : KeptRel (rtRel σ.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have b17 := base_fr hA
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 96 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ rsp]
      show E0.base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (show E0.regions[0]? = some (g 17, 104) from rfl), show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero, b17]
    have hrt1 := hrtf hP.now
    have hdf1 : st1.data.df = false := (Coarsen.df_leaf hm).trans hP.df
    have hmem := bk_mem hs hpre hS hA' hP.mem (by rw [hML]; exact hlen) hkM hz e20 e40 hm hw' hW
    have hmem' : ElemsAt E.At s.sz st1.data.dmem (reg m0 .rdi) (pre ++ (Lp ++ p :: R)) := by
      rw [← he]; exact hmem
    -- the loop's state at the call
    have hloop : Loop E.At s.sz E.Le xs m0 g st1.data pre (Lp ++ p :: R) := by
      refine ⟨hmem', (List.Perm.append_left pre hc.symm).trans hP.perm, Done.perm hP.done hc.symm, e20, ?_,
        AncOk.perm hP.anc hc.symm⟩
      rw [e21]; congr 1; simp only [List.length_append, List.length_cons]; omega
    have hrcx : (reg st1.data .rcx).toNat % 2 ^ 32 ≤ L' := by
      obtain ⟨hL0, hL1, hL2⟩ := hP.lim
      rw [show reg st1.data .rcx = _ from hm.regs .rcx _ rcx, ev_trunc32, Nat.mod_mod]
      show (g 22).toNat % 2 ^ 32 ≤ L'
      rw [Nat.mod_eq_of_lt hL1]; omega
    have hrsi : (reg st1.data .rsi).toNat = Lp.length := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rsi, hLl]
      show (g 30).toNat = kk
      rw [h30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hPc : QuicksortPre rt S' σc E.At s.sz E.Le L' Lp st1.data :=
      rec_pre E.moves.local E.mapped hpre hS' (by decide) hrt1 hk01 hrsp hloop (hm.regs .rdi _ rdi) hrsi
        (hm.regs .rdx _ rdx) hrcx hdf1
    have hb0 : ∀ env : Env, env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 96, 96 + 8) →
        ∀ q ∈ (rq s).bounds, (q.1.eval env).toNat < q.2 := fun env h0 => by
      have hal := frame_al hpre hS hA
      rw [b17] at hal
      exact hs.hbd env _ h0 hal.1 hal.2
    have hPL : s.sz * pre.length + s.sz * kk + s.sz ≤ s.sz * xs.length := by
      have := mle (pre.length + kk + 1) xs.length (by omega); rw [Nat.mul_succ, Nat.mul_add] at this; omega
    have hLk : s.sz * Lp.length = s.sz * kk := by rw [hLl]
    have tv : (off (reg m0 .rdi) (s.sz * pre.length)).toNat = (reg m0 .rdi).toNat + s.sz * pre.length := by
      rw [off, toNat_add_ofNat _ _ (by omega)]
    have t20 : (g 20).toNat = (reg m0 .rdi).toNat + s.sz * pre.length := by rw [e20, tv]
    set G := InRange (off (reg m0 .rdi) (s.sz * pre.length)) (s.sz * Lp.length) with hGd
    have hG : ∀ a, G a → Sl s.sz xs m0 a := fun a ha => by
      rw [hGd, inRange_iff (by rw [tv]; omega), tv, hLl] at ha
      unfold Sl; rw [inRange_iff (by omega)]; omega
    have hv20 : reg st1.data .rdi = off (reg m0 .rdi) (s.sz * pre.length) := (hm.regs .rdi _ rdi).trans e20
    refine Eventually.mono (call_at (B := rq s)
      (P' := fun g' d => PRq s E rt S L σ xs m0 g' d ∧ (g' 43).toNat < (g 21).toNat) hpre hS hS' hA hA0 hAd hregs
      hP.now rfl rfl hb0 rfl hm hrsp hpc (hq hP.lim.1 σc Lp) hPc rfl hok hl (G := G) hG
      (fun r b n hr hb i hi hGi => ?_) (fun a ha => ?_) (fun d2 hq2 => ?_)
      (fun d2 σc' hq2 hrt2 hpost hdf2 => ?_)) fun st2 h => h.imp (fun ⟨g', hA2⟩ => ⟨g', AtQ.withP hA2 hA2.p.1,
        hA2.p.2⟩) id
    · -- a region the call writes: `v[0]`, in its written ranges
      rw [hGd, inRange_iff (by rw [tv]; omega), tv, hLl] at hGi
      have hk0 : kk ≠ 0 := fun h0 => by rw [h0] at hGi; omega
      have hz' : zero = false := by cases zero; rfl; exact absurd (hz.mp rfl) hk0
      match r, hr with
      | 1, hr =>
        rw [r1] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr).symm
        exact ⟨(1, 0, s.sz), by rw [hz']; simp, g 20, s.sz, r1, by simp; omega, by simp; omega⟩
      | 2, hr =>
        rw [r2 hz'] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr).symm
        rw [e40 hz', toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
          toNat_add_ofNat _ _ (by omega), t20] at hGi
        omega
      | 0, _ =>
        have : (0 : Nat) ∉ A.born := by
          rw [show A.born = (bcut s false zero).born from rfl, bcut_born]; cases zero <;> simp
        exact absurd hb this
      | r + 3, hr =>
        rw [show (A.regions g)[r + 3]? = ((bcut s false zero).regions g)[r + 3]? from rfl, Cut.regions_get,
          bcut_rs] at hr
        cases zero <;> simp [rs0] at hr
    · -- the written ranges: in the slice
      obtain ⟨q, hq', b, n, hb, h1, h2⟩ := ha
      have hz' : zero = false := by
        cases zero
        · rfl
        · simp at hq'
      rw [hz'] at hq'
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq'
      subst hq'
      have hb' : (A.regions g)[1]? = some (b, n) := hb
      rw [r1] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      simp only at h1 h2
      exact InSl.sl hpre hin1 (by omega) (by omega)
    · -- the callee's return
      obtain ⟨σ'', ys2, hpost, hlive, hno, -, -, -, hdf2⟩ := hq2
      rw [hv20] at hpost hno
      exact ⟨σ'', hpost, hlive, hno, hdf2⟩
    · -- after the call: the left part sorted, the pivot in place
      obtain ⟨-, ys2, -, -, -, hys2, hp2, hs2, -⟩ := hq2
      set σ' := σOf (rq s) lf.S with hσ'
      have gc : ∀ j, gC σ' [] [] E0 d2 j = (sv σ' j).eval E0 := fun _ => rfl
      have hyl : ys2.length = Lp.length := hp2.length_eq
      rw [hv20] at hys2
      have hmem2 := rec_mem E.moves.local hpre hrt1 hrsp hS' hk01 (pre := pre) (Lft := Lp) (rest := p :: R)
        (ys := ys2) (by rw [← hloop.2.1.length_eq]; simp) (by simpa using hmem') hpost hys2 hyl
      obtain ⟨hdone', hperm'⟩ := bk_loop hP.done hP.perm hc hL hR hp2 hs2
      have e43 : gC σ' [] [] E0 d2 43 = BitVec.ofNat 64 R.length := by
        rw [gc, s43, ev_restN h30 e21 (by omega) hn, hRl]; congr 1; omega
      refine ⟨⟨hdf2, ⟨hP.lim.1, ?_⟩, σc', pre ++ ys2 ++ [p], R, hrt2, by simpa using hmem2, hperm', hdone', by simp,
        ?_, ?_, e43⟩, ?_⟩
      · show (gC σ' [] [] E0 d2 22).toNat < 2 ^ 32 ∧ (gC σ' [] [] E0 d2 22).toNat ≤ L - 1
        rw [gc, s22]; exact hP.lim.2
      · rw [gc, s41, hs.hcnt E0 kk h30 hk60, show E0.vars 20 = g 20 from rfl, e20, off, off, addr_add,
          show (pre ++ ys2 ++ [p]).length - 1 = pre.length + kk by simp [hyl, hLl], Nat.mul_add]
      · rw [gc, s42, ev_nextV hs h30 hk60 e20, show (pre ++ ys2 ++ [p]).length = pre.length + kk + 1 by
          simp [hyl, hLl]; omega]
      · rw [e43, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, hRl]
        omega
  | _ => rw [hst] at h; exact absurd h (by simp)

end

end

end ProverAsm.Bus.X64.Sort.QsL
