module

public import X86.Pilot.RV2Fin4
public import X86.Pilot.WdcLvKit
public import X86.Code.F.Whir_derive_config_72b21fcd
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: the entry, to `derive_config`'s return

`entryA`: the pushes, `log_n` saved, `derive_config(out = B + 64, log_n, log_inv_rate)` (`WdcAp`: its contract, every
registry entry at a data byte kept, the two blocks apart), back at 13 (`D13`: its result in the slot).
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr len_pending)
open X86.Pilot.ReplaySc (nin0 nin_sub apart_in)
open X86.Pilot.PushLoopKit (in_split)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

def dcL : Label := X86.Code.F.Whir_derive_config_72b21fcd.sym

variable [AllocModel] [XHostV]

/-- `derive_config`'s contract with the registry kept and its two blocks apart. -/
def WdcAp (m m' : MachineData) : Prop :=
  WdcLv.PostLv m m' ∧ (WdcModel.Shape m → (WdcModel.ql m).toNat = WdcModel.rounds (WdcModel.nOf m) + 1 →
    Apart (X86.word m'.dmem (WdcModel.outOf m + BitVec.ofNat 64 8))
      ((X86.word m'.dmem (WdcModel.outOf m)).toNat * 8)
      (X86.word m'.dmem (WdcModel.outOf m + BitVec.ofNat 64 32))
      ((X86.word m'.dmem (WdcModel.outOf m + BitVec.ofNat 64 24)).toNat * 8))

/-- The configuration as the slot holds it after `derive_config`. -/
def cfgOf (m : MachineData) (d : DataMem) : Cfg :=
  ⟨X86.word d (B m + BitVec.ofNat 64 72), X86.word d (B m + BitVec.ofNat 64 96),
    (X86.word d (B m + BitVec.ofNat 64 64)).toNat, (X86.word d (B m + BitVec.ofNat 64 88)).toNat⟩

/-- **Back at 13 from `derive_config`.** -/
structure D13 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 13)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = B m + BitVec.ofNat 64 64
  r14 : reg st.data .r14 = selfOf m
  words : WordsAt st.data.dmem (B m) ((8, reg m .rsi) :: ws0 m)
  df : st.data.df = m.df
  fr : SameOutside m.dmem st.data.dmem (Fr m)
  ko : Kept m.dmem st.data.dmem
  lv : Lv m st.data.dmem
  mem : Mem m (x0 m).1 (x0 m).2.1 (x0 m).2.2 st.data.dmem
  gnd : X86.word st.data.dmem (selfOf m) = 0
  e16 : ¬Shp m → X86.word st.data.dmem (B m + BitVec.ofNat 64 64) = BitVec.allOnes 64 ∧
    X86.word st.data.dmem (B m + BitVec.ofNat 64 72) = 16
  e17 : Shp m → qlOf m ≠ LOf m → X86.word st.data.dmem (B m + BitVec.ofNat 64 64) = BitVec.allOnes 64 ∧
    X86.word st.data.dmem (B m + BitVec.ofNat 64 72) = 17
  ok : Shp m → qlOf m = LOf m → X86.word st.data.dmem (B m + BitVec.ofNat 64 80) = BitVec.ofNat 64 (LOf m) ∧
    X86.word st.data.dmem (B m + BitVec.ofNat 64 104) = BitVec.ofNat 64 (LOf m) ∧
    X86.word st.data.dmem (B m + BitVec.ofNat 64 112) = qpOf m ∧
    X86.word st.data.dmem (B m + BitVec.ofNat 64 120) = qlW m ∧ CfgB m (cfgOf m st.data.dmem) st.data.dmem

theorem dcPre {m d1 : MachineData} (hpre : Pre m) (hk : Kept m.dmem d1.dmem) (hsp : rspOf d1 = B m)
    (hdi : reg d1 .rdi = B m + BitVec.ofNat 64 64) (hdf : d1.df = false) : WdcModel.Pre d1 := by
  have ho : WdcModel.outOf d1 = B m + BitVec.ofNat 64 64 := hdi
  have hW : MallocKit.W 408 d1 = rspOf d1 - BitVec.ofNat 64 (stack + 408) := rfl
  obtain ⟨gM, gN⟩ := win_map hpre hk hsp (k := stack + 408) (n := stack + 416) (by omega) (by omega)
  have h1128 := sp_B hpre hsp
  have hwin : ∀ {a : BitVec 64} {N : Nat}, Apart a N (W m) (stack + 1408) →
      Apart a N (MallocKit.W 408 d1) (stack + 416) :=
    fun h => by rw [hW]; exact win_apart hpre hsp (by omega) (by omega) h
  have e := win_e hpre hsp (k := stack + 408) (by omega)
  refine { stk := ⟨by omega, gM.mono (by omega), gN.mono (by omega), ((hwin (wG hpre.stk).symm).symm).mono
             (by omega) (Nat.le_refl _), hdf⟩
           al := al_B hpre hsp
           oMap := by rw [ho]; exact (out_ok hpre hk (n := 64) (by decide) (by decide)).1
           oNw := by rw [ho]; exact (out_ok hpre hk (n := 64) (by decide) (by decide)).2
           oW := by
             rw [ho, hW]
             unfold Apart
             rw [out_nat hpre, e]
             have := (geo hpre).2.2.1
             omega
           oG := by rw [ho]; exact out_apart hpre (wG hpre.stk).symm (by decide)
           tMap := hpre.tab.mapped hk
           tNw := hpre.tab.N
           t0 := hpre.t0
           tW := hwin hpre.tab.W
           tG := hpre.tab.G
           tO := by rw [ho]; exact (out_apart hpre hpre.tab.W (by decide)).symm }

omit [AllocModel] in
/-- The entry's run at a bad shape. -/
theorem run16 {m : MachineData} (h : ¬Shp m) : runOf m = .error 16 := by
  unfold runOf replayWhir
  simp only [show ¬(1 ≤ (wpOf m).r ∧ (wpOf m).r ≤ 4 ∧ 16 ≤ (wpOf m).n ∧ (wpOf m).n ≤ 30) from h,
    not_false_eq_true,
    ite_true]

omit [AllocModel] in
theorem run17 {m : MachineData} (h : Shp m) (hq : qlOf m ≠ LOf m) : runOf m = .error 17 := by
  unfold runOf replayWhir
  simp only [show ¬¬(1 ≤ (wpOf m).r ∧ (wpOf m).r ≤ 4 ∧ 16 ≤ (wpOf m).n ∧ (wpOf m).n ≤ 30) from
      fun hn => hn h,
    ↓reduceIte]
  exact ite_eq_left_of_eq_true _ _ (eq_true (show (wpOf m).ql ≠ (wpOf m).R + 1 from hq))

omit [AllocModel] in
theorem runOk {m : MachineData} (h : Shp m) (hq : qlOf m = LOf m) :
    runOf m = levels (wpOf m) (LOf m - 0) 0 (x0 m) := by
  unfold runOf replayWhir
  simp only [show ¬¬(1 ≤ (wpOf m).r ∧ (wpOf m).r ≤ 4 ∧ 16 ≤ (wpOf m).n ∧ (wpOf m).n ≤ 30) from
      fun hn => hn h,
    show ¬((wpOf m).ql ≠ (wpOf m).R + 1) from fun hn => hn hq, ↓reduceIte]
  rfl

end

end X86.Pilot.RV2
