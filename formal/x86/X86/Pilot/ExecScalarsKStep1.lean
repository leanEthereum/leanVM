module

public import X86.Pilot.ExecScalarsKKit2
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm's reads

`kr_step`: from read `i`'s return (`KR i`), `wR i` stores its word and calls `Mem::read` of cell `i + 1`, to `KR (i +
1)`. `kr_all`: `KR 0` to `KR 12`.
-/

namespace X86.Pilot.ExecScalarsK

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsRead X86.Pilot.ExecScalarsKW
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem getD_app_lt {l l' : List W2} {j : Nat} (h : j < l.length) : (l ++ l').getD j (0, 0) = l.getD j (0, 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_eq {l : List W2} {x : W2} {j : Nat} (h : j = l.length) : (l ++ [x]).getD j (0, 0) = x := by
  subst h
  simp [List.getD_eq_getElem?_getD]

theorem rlim_ok : ∀ j < 13, inScr8 [(0, 0, 8), (0, 1488 + 16 * j, 1504 + 16 * j)] = true ∧
    kkR.all (fun p => offL [(0, 0, 8), (0, 1488 + 16 * j, 1504 + 16 * j)] p.1 p.2) = true := by
  decide

theorem rlim_val {i j : Nat} (h : j ≠ i) :
    offL [(0, 0, 8), (0, 1488 + 16 * i, 1504 + 16 * i)] (1480 + 16 * j) 16 = true := by
  simp only [offL, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  omega

variable [AllocModel] [XHost] {S : Sem}

theorem kr_step (GR : GRep S) {kk : Nat} (hp : Placed code kk) (hrd : ReadSpec) {m : MachineData} {s : StW S.G}
    {k : KOp} {i : Nat} {st : MachineState} (hi : i + 1 < 13) (hR : KR GR kk m s k i st) {c : List (SBool × Bool)}
    {S' : SState} (hw : run code jumps [] 583 (SR i) = some [⟨c, S', .call readL 583⟩]) (hf : rLeaf i S' = true) :
    Eventually stepX (KR GR kk m s k (i + 1)) st := by
  have bd := hR.bd
  have hs := bd.stk
  have kp := hR.kp
  have hW := written_ge k
  obtain ⟨hl8, hlk⟩ := rlim_ok i (by omega)
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (kk + 583)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E (SR i) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp8.trans (eval_ptr rfl 8).symm, hR.rbp, trivial⟩ trivial trivial trivial
  walk_open hp hw hwf hR.pc hm [] [] as st1 hm1 hc1 hpc1
  unfold rLeaf at hf
  ok_split hf with g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by simp)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs hl8 hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd hR.dec hscr hk1 hm1.df rfl
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272 := (reg_of hm1 g7).trans hR.r12
  have hc28 : k.cell s.fp (i + 1) < 268435456 := (kp.okc (i + 1) (by omega)).2
  have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (k.cell s.fp (i + 1)) := by
    rw [reg_of hm1 g6]
    show E.load 0 (972 + 4 * i) 4 = _
    rw [load_eqN (r := 0) rfl hF8.1 (by omega), show 972 + 4 * i = 8 + (960 + 4 * (i + 1)) by omega, f8_at hs,
      ← ofNat_u32, kp.cells (i + 1) (by omega)]
  have hsi : (st1.data.regs.get64 .rsi).toNat = k.cell s.fp (i + 1) := by
    rw [hrsi, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show k.cell s.fp (i + 1) < 2 ^ 64 by omega)
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = (readsW ((k.cells s.fp).take (i + 1)) s.mem).2 := dF.1
  have hu := reads_pre kp.rok (i := i + 1) (by rw [List.length_take, cells_length]; omega)
  rw [List.take_take, Nat.min_eq_left (by omega)] at hu
  have hPre : ReadPre st1.data := by
    refine ⟨by rw [reg, hrdi]; exact hMC, by rw [reg, hsi]; omega, ?_⟩
    rw [reg, hrdi]
    exact ufit_of hmem hu
  refine call_leaf hpc1 hrd hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hrax2, hrdx2, he, hcs, hdf2⟩ := hq
  simp only [reg] at hrax2 hrdx2 he
  rw [hrdi, hsi, hmem] at hrax2 hrdx2 he
  rw [win_eq hs hrsp1] at he
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := ret_body bF dF he (fun _ h => .inr h) hdf2 hrsp2
  have both : ∀ o' n', o' + n' ≤ 1744 → (o' + n' ≤ 272 ∨ 416 ≤ o') →
      offL [(0, 0, 8), (0, 1488 + 16 * i, 1504 + 16 * i)] o' n' = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o') n' := fun o' n' h0 h1 h2 =>
    agree_trans (walk_agree hs hf1 h0 h2) (fr_call bF he h0 h1 fun i hi => winM_fr hs h0 hi)
  have cw : ∀ o', o' + 8 ≤ 1744 → 416 ≤ o' →
      word st2.data.dmem (at' (Fr m) o') = (loadSym S'.mem 0 (8 + o') 8).eval E := fun o' h0 h1 => by
    refine ((fr_call bF he (o := o') (n := 8) h0 (.inr h1) fun i hi => winM_fr hs h0 hi).wd (Nat.le_refl 8)).trans ?_
    show word st1.data.dmem _ = _
    rw [← f8_at hs o', Match.word hm1 hwf (r := 0) (sz := 1752) (by rw [g2]; rfl) rfl (by omega)]
  have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g9 q hq))
  have hlen : (readsW ((k.cells s.fp).take (i + 1)) s.mem).1.length = i + 1 := by
    rw [readsW_length, List.length_take, cells_length]
    omega
  have hsucc := reads_succ (l := k.cells s.fp) (i := i + 1) (by rw [cells_length]; omega) s.mem
  rw [cells_getD k s.fp (by omega)] at hsucc
  refine ⟨hpc2, b2, ?_, hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · refine kp.mv (fun p hp => ?_) ?_
    · exact both p.1 p.2 (by simp [kkR] at hp; rcases hp with h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
        (by simp [kkR] at hp; rcases hp with h | h | h | h | h | h | h | h <;> rw [h] <;> decide)
        (List.all_eq_true.mp hlk p hp)
    · rw [reg, hcs .r14 rfl, hkp .r14 (by simp)]
  · rw [hsucc]
    exact d2
  · rw [reg, hrax2, hsucc]
    exact (congrArg Prod.fst (getD_app_eq hlen.symm)).symm
  · rw [reg, hrdx2, hsucc]
    exact (congrArg Prod.snd (getD_app_eq hlen.symm)).symm
  · rw [reg, hcs .rbp rfl, reg_of hm1 g8]
    rfl
  · rw [reg, hcs .r12 rfl, hkp .r12 (by simp)]
    exact hR.r12
  · rw [reg, hcs .rbx rfl, hkp .rbx (by simp)]
    exact hR.rbx
  · rw [reg, hcs .r15 rfl, hkp .r15 (by simp)]
    exact hR.r15
  · rw [hsucc, getD_app_lt (by omega)]
    by_cases hji : j = i
    · subst hji
      refine ⟨?_, ?_⟩
      · rw [cw _ (by omega) (by omega), show 8 + (1480 + 16 * j) = 1488 + 16 * j by omega, g4]
        exact hR.rax
      · rw [cw _ (by omega) (by omega), show 8 + (1488 + 16 * j) = 1496 + 16 * j by omega, g5]
        exact hR.rdx
    · have ag := both (1480 + 16 * j) 16 (by omega) (.inr (by omega)) (rlim_val hji)
      obtain ⟨v1, v2⟩ := hR.vals j (by omega)
      refine ⟨(ag.wd (by decide)).trans v1, ?_⟩
      have := (ag.sub (o := 8) (k := 8) (by decide)).wd (Nat.le_refl 8)
      rw [at_at, show 1480 + 16 * j + 8 = 1488 + 16 * j by omega] at this
      exact this.trans v2

end

end X86.Pilot.ExecScalarsK
