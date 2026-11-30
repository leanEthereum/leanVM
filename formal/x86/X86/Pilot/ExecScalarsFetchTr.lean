module

public import X86.Pilot.ExecScalarsFetchMatch
public import X86.Pilot.ExecScalarsVecKeep3

/-!
# `cpu::execute::execute_scalars`: the trace after the bytecode count

`tr_bump`: a change confined to the scratch bytes and the count of `pc` (`bcA`), that count now one more, decodes to
`trCounted s`: the rows and the other counts are kept.
-/

namespace X86.Pilot.ExecScalarsFetch

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsLiveKit
open X86.Pilot.ExecScalarsVecKeep

@[expose] public section

theorem trW_eq {a b : TrW} (h1 : a.rows = b.rows) (h2 : a.bc = b.bc) : a = b := by
  cases a; cases b; simp_all

variable [AllocModel]

theorem tr_bump {S : Sem} {GR : GRep S} {m : MachineData} {st st1 : MachineState} {s : StW S.G}
    (bd : Body GR m st) (hd : trOf st.data.dmem (at' (Fr m) 736) = s.tr) (hlt : s.pc < (ctx m).nops)
    (hf : SameOutside st.data.dmem st1.data.dmem (fun q => Scr m q ∨ InRange (bcA st.data.dmem m s.pc) 4 q))
    (hv : u32 st1.data.dmem (bcA st.data.dmem m s.pc) = s.tr.bc s.pc + 1) :
    trOf st1.data.dmem (at' (Fr m) 736) = trCounted s := by
  have hs := bd.stk
  have hr := bd.rep
  have hbB : vblk st.data.dmem (at' (Fr m) 880) 4 ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops :=
    mem_O GR _ _ _ (by simp)
  have hle := hr.bc.le
  have hbl := hr.bcLen
  have hcap : capAt st.data.dmem (at' (Fr m) 880) ≠ 0 := by omega
  have hblk : (vblk st.data.dmem (at' (Fr m) 880) 4).2 = capAt st.data.dmem (at' (Fr m) 880) * 4 := by
    show blkAt _ _ _ = _
    unfold blkAt
    simp only [hcap, ↓reduceIte]
  obtain ⟨-, -, bM, bN, -, -⟩ := hr.bc.own hcap
  have bN' := bN
  unfold NoWrap at bN'
  have eA : (bcA st.data.dmem m s.pc).toNat = (ptrAt st.data.dmem (at' (Fr m) 880)).toNat + 4 * s.pc :=
    X86.Sym.toNat_add_ofNat _ _ (by omega)
  have hAnw : (bcA st.data.dmem m s.pc).toNat + 4 ≤ 2 ^ 64 := by omega
  have nA : ∀ q, (m.dmem.get? q).isSome → ¬InRange (bcA st.data.dmem m s.pc) 4 q := fun q hm0 hin => by
    rw [X86.Sym.inRange_iff hAnw] at hin
    have hq : q = ptrAt st.data.dmem (at' (Fr m) 880) + BitVec.ofNat 64 (4 * s.pc + (q.toNat -
        (bcA st.data.dmem m s.pc).toNat)) := by
      apply BitVec.eq_of_toNat_eq
      rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]
      omega
    have h2 : m.dmem.get? (ptrAt st.data.dmem (at' (Fr m) 880) + BitVec.ofNat 64 (4 * s.pc + (q.toNat -
        (bcA st.data.dmem m s.pc).toNat))) = none := hr.fresh _ hbB _ (by rw [hblk]; omega)
    rw [hq, h2] at hm0
    exact absurd hm0 (by decide)
  have inBlk : ∀ q, InRange (bcA st.data.dmem m s.pc) 4 q →
      InRange (vblk st.data.dmem (at' (Fr m) 880) 4).1 (vblk st.data.dmem (at' (Fr m) 880) 4).2 q := fun q h => by
    rw [X86.Sym.inRange_iff hAnw] at h
    rw [hblk]
    show InRange (ptrAt st.data.dmem (at' (Fr m) 880)) _ q
    rw [X86.Sym.inRange_iff bN']
    omega
  have hfr : ∀ o n, o + n ≤ 1744 → avoid o n = true → Agree st.data.dmem st1.data.dmem (at' (Fr m) o) n :=
    fun o n hon hav i hi => hf _ fun h => h.elim (fr_out hs hon hav hi) (nA _ (win_some bd (fr_win hs hon hi)))
  have hrow : ∀ u < 6, Agree st.data.dmem st1.data.dmem (vblk st.data.dmem (at' (Fr m) (736 + 24 * u)) 4).1
      (vblk st.data.dmem (at' (Fr m) (736 + 24 * u)) 4).2 := fun u hu i hi => by
    have hrB := mem_row GR st.data.dmem (Fr m) (ctx m).nops hu
    refine hf _ fun h => h.elim (blk_out hs hr hrB hi) fun hin => ?_
    have h0 : (vblk st.data.dmem (at' (Fr m) (736 + 24 * u)) 4).2 ≠ 0 := by omega
    have h1 : (tgt st.data.dmem (Fr m) 6).2 ≠ 0 := by
      show (vblk st.data.dmem (at' (Fr m) 880) 4).2 ≠ 0
      rw [hblk]; omega
    have hap := tgt_apart (t := 6) (by decide) hr.apart (Other.row hu (by omega)) h0 h1
    exact not_inRange_of_apart hap (hr.own _ hrB h0).2 (hr.own _ hbB (by rw [hblk]; omega)).2 hi (inBlk _ hin)
  have hT : ∀ o, o + 24 ≤ 168 → Agree st.data.dmem st1.data.dmem (at' (at' (Fr m) 736) o) 24 := fun o ho => by
    rw [at_add]
    exact hfr _ _ (by omega) (by
      unfold avoid scrR
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      omega)
  have e880 : at' (at' (Fr m) 736) 144 = at' (Fr m) 880 := at_add _ 736 144
  obtain ⟨-, hp880, hl880⟩ := vec_hdr (hT 144 (by decide))
  rw [e880] at hp880 hl880
  unfold trCounted
  rw [← hd]
  refine trW_eq (funext fun u => ?_) (funext fun i => ?_)
  · show (if u < 6 then _ else _) = (if u < 6 then _ else _)
    by_cases hu : u < 6
    · simp only [hu, ↓reduceIte]
      obtain ⟨-, hp, hl⟩ := vec_hdr (hT (24 * u) (by omega))
      rw [hp, hl]
      have hv : VecAt st.data.dmem (at' (at' (Fr m) 736) (24 * u)) 4 := by rw [at_add]; exact hr.rows u hu
      have hA := hrow u hu
      rw [← at_add] at hA
      exact u32s_congr (agree_mono hA (vec_part hv))
    · simp only [hu, ↓reduceIte]
  · show (trOf st1.data.dmem (at' (Fr m) 736)).bc i = upd (trOf st.data.dmem (at' (Fr m) 736)).bc s.pc
      ((trOf st.data.dmem (at' (Fr m) 736)).bc s.pc + 1) i
    unfold upd
    simp only [trOf]
    rw [e880, hl880, hp880]
    by_cases hi : i < lenAt st.data.dmem (at' (Fr m) 880)
    · simp only [hi, ↓reduceIte]
      by_cases hip : i = s.pc
      · subst hip
        simp only [↓reduceIte]
        rw [← hd] at hv
        show u32 st1.data.dmem (bcA st.data.dmem m s.pc) = _
        rw [hv]
        simp only [trOf, e880, hi, ↓reduceIte]
      · simp only [hip, ↓reduceIte]
        unfold u32
        refine congrArg BitVec.toNat (wordN_congr fun j hj => hf _ fun h => h.elim (fun hS => ?_) fun hin => ?_)
        · refine blk_out hs hr hbB (i := 4 * i + j) (by rw [hblk]; omega) ?_
          unfold at' at hS
          rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hS
        · have ej : at' (ptrAt st.data.dmem (at' (Fr m) 880)) (4 * i) + BitVec.ofNat 64 j =
              ptrAt st.data.dmem (at' (Fr m) 880) + BitVec.ofNat 64 (4 * i + j) := by
            show ptrAt st.data.dmem (at' (Fr m) 880) + BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 j = _
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          rw [X86.Sym.inRange_iff hAnw, ej, X86.Sym.toNat_add_ofNat _ _ (by omega)] at hin
          omega
    · simp only [hi, ↓reduceIte]
      by_cases hip : i = s.pc
      · subst hip; omega
      · simp only [hip, ↓reduceIte]

end

end X86.Pilot.ExecScalarsFetch
