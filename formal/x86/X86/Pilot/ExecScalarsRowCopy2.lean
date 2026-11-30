module

public import X86.Pilot.ExecScalarsRowCopy
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the call to `memcpy`

`r3_call`: from `wR3 t`'s call leaf, `memcpy(ptr + 4 len, Fr + 512, 12 + 4 n)` (the destination inside the block by
the room, apart from the frame and the callees' stack), to `McAt`. `r3`: from `CpAt`, by the table.
-/

namespace X86.Pilot.ExecScalarsRowCopy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsRow
open X86.Pilot.ExecScalarsRowDefs X86.Pilot.ExecScalarsRowStep1 X86.Pilot.ExecScalarsMvKeep
open X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMvKeep X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

theorem r3_call {S : Sem} {GR : GRep S} {k : Nat} (hmc : MemcpySpec) {m : MachineData} {s : StW S.G} {r : ArmR S}
    {st : MachineState} (hC : CpAt GR k m s r st) {S' : SState} {st1 : MachineState}
    (hm1 : Match (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 893)).toBitVec) S' st1.data)
    (hl : r3Call r.1 S' = true)
    (hpc1 : Stop.Ok (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 893)).toBitVec) k st1
      (.call "memcpy" 893)) :
    Eventually stepX (McAt GR k m s r st) st1 := by
  have bd := hC.bd
  have hs := bd.stk
  have hr := bd.rep
  have hF8 := f8_map hs bd
  have hwf : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 893)).toBitVec).WF := by
    env_with [hF8] []
  simp only [r3Call, Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩ := hl
  have ht := hC.wid.1
  have hn := rowW_le r.1
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g2).trans (ptr0 rfl)
  -- the numbers
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have e3 := f8_nat hs
  have hF := fr_nw hs
  have hsp := hs.sp
  have hcs : cStk = 4096 := rfl
  obtain ⟨hWn, hWg⟩ := win_facts hs
  unfold NoWrap nWn at hWn
  unfold Apart nWn at hWg
  have hLen : lenAt st.data.dmem (tv (Fr m) r.1) = (s.tr.rows r.1).length := len_dec hC.dec.2.2.2 ht
  have hroom := hC.room
  have hc0 : capAt st.data.dmem (tv (Fr m) r.1) ≠ 0 := by omega
  have hv : VecAt st.data.dmem (tv (Fr m) r.1) 4 := hr.rows r.1 ht
  obtain ⟨-, -, bM, bN, -, -⟩ := hv.own hc0
  have hb : (tgt st.data.dmem (Fr m) r.1).2 = capAt st.data.dmem (tv (Fr m) r.1) * 4 := by
    show blkAt _ _ _ = _
    unfold blkAt; simp only [hc0, ↓reduceIte]
  have hwin : Apart (tgt st.data.dmem (Fr m) r.1).1 (tgt st.data.dmem (Fr m) r.1).2 (Wn m) nWn :=
    hr.win _ (tgtB' ht) (by rw [hb]; omega)
  rw [hb] at hwin
  unfold Apart nWn at hwin
  have bN' := bN
  unfold NoWrap at bN'
  generalize hL : (s.tr.rows r.1).length = L at hLen hroom
  generalize hP : ptrAt st.data.dmem (tv (Fr m) r.1) = P at bM bN bN' hwin
  have hwin' : P.toNat + capAt st.data.dmem (tv (Fr m) r.1) * 4 ≤ (Wn m).toNat ∨
      (Wn m).toNat + (stack + cStk + 1744) ≤ P.toNat := by rw [← hP]; exact hwin
  have eD : (dstA st.data.dmem m r.1 L).toNat = P.toNat + 4 * L := by
    unfold dstA at'; rw [hP, X86.Sym.toNat_add_ofNat _ _ (by omega)]
  have eS : (at' (Fr m) 512).toNat = (Fr m).toNat + 512 := X86.Sym.toNat_add_ofNat _ _ (by omega)
  have eZ : (rspOf st1.data - BitVec.ofNat 64 40).toNat = (F8 m).toNat - 40 := by
    rw [hrsp1, toNat_below (by omega)]
  obtain ⟨-, -, eL⟩ := hdrE bd ht (Host.addrOf (k + 893)).toBitVec
  have hdst : reg st1.data .rdi = dstA st.data.dmem m r.1 L := by
    rw [reg, reg_of hm1 g4]
    obtain ⟨-, eP, -⟩ := hdrE bd ht (Host.addrOf (k + 893)).toBitVec
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [eP, hP]
    have h13 : (Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 893)).toBitVec).regs .r13 =
        BitVec.ofNat 64 L := by rw [← hL]; exact hC.r13
    rw [h13]
    unfold dstA at'
    rw [hP, show BitVec.ofNat 64 L * BitVec.ofNat 64 4 = BitVec.ofNat 64 (4 * L) from
      BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]; omega)]
  have hsrc : reg st1.data .rsi = at' (Fr m) 512 := (reg_of hm1 g5).trans ((eval_ptr rfl 520).trans (f8_at hs 512))
  have hlen : (reg st1.data .rdx).toNat = 12 + 4 * rowW r.1 := by
    rw [reg, reg_of hm1 g6]
    show (BitVec.ofNat 64 (12 + 4 * rW r.1)).toNat = _
    rw [BitVec.toNat_ofNat, rW_eq]
    omega
  have hkm : Kept m.dmem st1.data.dmem := fun q h => hk1 q (bd.cf.kept q h)
  have hfm1 : Mapped st1.data.dmem (Fr m) 1744 := (fr_map hs).1.of_kept hkm
  have hdf1 : st1.data.df = false := hm1.df.trans (bd.cf.df.trans hs.df)
  have hal16 : (rspOf st1.data).toNat % 16 = 8 := by
    rw [hrsp1, e3]
    have := bd.al
    omega_only [this, hsp, hcs]
  have hd' : Memcpy.dst st1.data = dstA st.data.dmem m r.1 L := hdst
  have hs' : Memcpy.src st1.data = at' (Fr m) 512 := hsrc
  have hl' : Memcpy.len st1.data = 12 + 4 * rowW r.1 := hlen
  have hz' : Memcpy.zone st1.data = rspOf st1.data - BitVec.ofNat 64 40 := rfl
  have hPre : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hal16, hdf1⟩ <;> simp only [hd', hs', hl', hz']
    · exact (part_ok bM bN hk1 (by omega) (by omega)).1
    · unfold NoWrap; omega
    · exact hfm1.shift (by omega)
    · unfold NoWrap; omega
    · unfold Apart; omega_only [eD, eS, hwin', e1, e2, hsp, hcs, hroom, hn]
    · exact (part_ok hs.wMap hs.wNw hkm (by show (Wn m).toNat ≤ _; rw [eZ]; omega_only [e2, e3, hsp, hcs])
        (by show _ ≤ (Wn m).toNat + _; rw [eZ]; omega_only [e2, e3, hsp, hcs])).1
    · unfold NoWrap; rw [eZ]; omega_only [e3, hsp, hcs, hF, e1]
    · unfold Apart; rw [eZ]; omega_only [eD, hwin', e2, e3, hsp, hcs, hroom, hn]
    · unfold Apart; rw [eZ]; omega_only [eS, e1, e3, hsp, hcs]
  refine call_leaf hpc1 hmc hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hby, -, hso, hsv⟩ := hq
  rw [hd', hs', hl'] at hby
  rw [hd', hl', hz', hrsp1] at hso
  have hW : ∀ q, (F8 m).toNat ≤ q.toNat → q.toNat < (F8 m).toNat + 8 → WinM m q := fun q h1 h2 => by
    unfold WinM
    rw [X86.Sym.inRange_iff (by omega_only [hWn, hcs])]
    omega_only [h1, h2, e2, e3, hsp, hcs]
  have hZ : ∀ q, InRange (F8 m - BitVec.ofNat 64 40) 40 q → WinM m q := fun q h => by
    have eZ' : (F8 m - BitVec.ofNat 64 40).toNat = (F8 m).toNat - 40 := toNat_below (by omega)
    rw [X86.Sym.inRange_iff (by rw [eZ']; omega), eZ'] at h
    unfold WinM
    rw [X86.Sym.inRange_iff (by omega_only [hWn, hcs])]
    omega_only [h, e2, e3, hsp, hcs]
  have hsame : SameOutside st.data.dmem st2.data.dmem fun q =>
      WinM m q ∨ InRange (dstA st.data.dmem m r.1 L) (12 + 4 * rowW r.1) q := fun q hq => by
    rw [hso q fun h => hq (h.elim .inr fun h => .inl (hZ q h))]
    exact hf1 q fun ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact hq (.inl (hW q h1 h2))
  have hmS : Mapped st1.data.dmem (at' (Fr m) 512) (12 + 4 * rowW r.1) := hfm1.shift (by omega)
  have hmD : Mapped st2.data.dmem (dstA st.data.dmem m r.1 L) (12 + 4 * rowW r.1) := by
    have h := (part_ok bM bN (fun q h => hsv.2.1 q (hk1 q h)) (b := dstA st.data.dmem m r.1 L)
      (n := 12 + 4 * rowW r.1) (by omega) (by omega)).1
    exact h
  have hfA := fun (o n : Nat) (h1 : o + n ≤ 1744) (h2 : offL [(0, 0, 8)] o n = true) => walk_agree hs hf1 h1 h2
  have hcs2 := hsv.1
  refine ⟨hC, hpc2, by rw [← hL] at hsame; exact hsame, fun q h => hsv.2.1 q (hk1 q h), hsv.2.2.trans hm1.df,
    by rw [hsp2, hrsp1, f8_add hs], ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · rw [reg, hcs2 .rbp rfl]; exact (reg_of hm1 g7).trans hC.rbp
  · rw [reg, hcs2 .r12 rfl]; exact (reg_of hm1 g8).trans (by rw [rW_eq]; rfl)
  · rw [reg, hcs2 .r13 rfl]; exact (reg_of hm1 g9).trans hC.r13
  · rw [reg, hcs2 .r14 rfl]
    refine (reg_of hm1 g10).trans ((eval_ptr rfl _).trans ?_)
    rw [show 744 + 24 * r.1 = 8 + (736 + 24 * r.1) by omega]
    exact f8_at hs _
  · rw [hL]
    have e := u32_moved (N := 12 + 4 * rowW r.1) (fun j hj => get_of_bytesOf hby hmS hmD hj) hmS (o := 4 * i)
      (by omega)
    rw [e, at_add, ← hC.row i hi]
    unfold u32
    rw [(hfA (512 + 4 * i) 4 (by omega) (offL_of fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; dsimp only; omega)).wdN (Nat.le_refl 4)]

end

end X86.Pilot.ExecScalarsRowCopy
