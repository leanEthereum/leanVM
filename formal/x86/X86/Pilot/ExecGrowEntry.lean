module

public import X86.Pilot.ExecGrowDefs
public meta import X86.Code.F.Grow_f4b3744c
public meta import X86.Sym

/-!
# `cpu::execute::Mem::grow`: the entry

The pushes and `used = idx + 1`, then the return when page `idx >> 16` exists, else the loop's head (`entry`). The
memory at the head is the entry's but for `used` (`keepEntry`).
-/

namespace X86.Pilot.ExecGrow

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecGrowWalks X86.Code.F.Grow_f4b3744c

@[expose] public section

theorem shr16 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 16) = BitVec.ofNat 64 (x.toNat / 65536) := by
  simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 16) = 16 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [show x.ushiftRight 16 = x >>> 16 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat]
  have := x.isLt
  simp only [Width.bits]
  omega

theorem add1 {x : BitVec 64} (h : x.toNat < 2 ^ 32) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 1)).toNat = x.toNat + 1 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section
variable [AllocModel]

/-- The loop's invariant memory: the head's facts, grown from the entry, data memory outside `Fr` kept. -/
def Acc (m : MachineData) (d : DataMem) : Prop := HdM m d ∧ Grown m.dmem d (MOf m) ∧ Ext m.dmem d (Fr m)

/-- **The memory after the entry's writes**: the pushes and `used` changed, nothing else. -/
theorem keepEntry {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hs : SameOutside m.dmem d fun q => ((F m).toNat + 64 ≤ q.toNat ∧ q.toNat < (F m).toNat + 88) ∨
      ((MOf m).toNat + 128 ≤ q.toNat ∧ q.toNat < (MOf m).toNat + 136))
    (hk : Kept m.dmem d) (hu : usedAt d (MOf m) = idxOf m + 1) :
    Acc m d ∧ lenAt d (MOf m) = lenAt m.dmem (MOf m) := by
  obtain ⟨hF, hW, h0, w0, mN, mW, wG, mG, b0, al⟩ := geo hpre
  have hpg := hpre.pg
  have hO : Outside m.dmem (MOf m) fun q => ((F m).toNat + 64 ≤ q.toNat ∧ q.toNat < (F m).toNat + 88) ∨
      ((MOf m).toNat + 128 ≤ q.toNat ∧ q.toNat < (MOf m).toNat + 136) := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun j hj i hi => ?_⟩
    · range_omega
    · have hc : capAt m.dmem (MOf m) ≠ 0 := by intro hc; unfold blkAt at hi; simp [hc] at hi
      rw [blk_eq hc] at hi
      obtain ⟨-, -, -, o4, -, -⟩ := hpg.vec.own hc
      have a1 := hpg.am hc
      have a2 := hpre.aW hc
      unfold NoWrap at o4
      unfold Apart at a1 a2
      range_omega
    · obtain ⟨-, -, -, o4, -, o6, -⟩ := hpg.own j hj
      have a2 := hpre.pW j hj
      unfold NoWrap at o4
      unfold Apart at o6 a2
      range_omega
  have hl : ∀ q, live d q = live m.dmem q := live_eq hs fun i hi => by range_omega
  have hG := Grown.of_keep hpg hs hO hl hk
  obtain ⟨hpg', h0', hp', hlen', hpp'⟩ := hpg.keep hs hO hl hk
  have hcap : capAt d (MOf m) = capAt m.dmem (MOf m) := by unfold capAt; rw [h0']
  refine ⟨⟨⟨hpg', hu, hpre.stk.wMap.of_kept hk, hpre.mM.of_kept hk, fun hc => ?_, fun j hj => ?_⟩,
    hG, ?_⟩, hlen'⟩
  · rw [hcap] at hc ⊢
    rw [hp']
    exact hpre.aW hc
  · rw [hlen'] at hj
    rw [hpp' j hj]
    exact hpre.pW j hj
  · refine (Ext.of_same hs).mono fun q h _ => ?_
    rcases h with h | h
    · refine .inr (.inr (.inr (.inr ?_)))
      rw [inRange_iff (hpre.stk.wNw.mono (by omega))]
      omega
    · refine .inr (.inl ?_)
      revert h
      range_omega

variable [XHostV]

/-- **The entry**: the return when page `idx >> 16` exists, else the loop's head with its pages. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => Ret m st ∨ (st.pc = Host.addrOf (k + 13) ∧ Fx m st.data ∧
      reg st.data .r15 = BitVec.ofNat 64 (lenAt st.data.dmem (MOf m)) ∧
      lenAt st.data.dmem (MOf m) ≤ idxOf m / 65536 ∧ Acc m st.data.dmem)) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hF, hW, h0, w0, mN, mW, wG, mG, b0, al⟩ := geo hpre
  obtain ⟨hFm, hFn⟩ := frame_ok hpre
  have hMm : Mapped m.dmem (MOf m) 136 := hpre.mM.mono (by decide)
  have hrsp : rspOf m = F m + BitVec.ofNat 64 88 := (f88 m).symm
  have hdi : reg m .rdi = MOf m := rfl
  have hal : (F m).toNat % 16 = 0 := by omega
  have hidx := hpre.idx
  let E := Env.ofMachine m [(F m, 96), (MOf m, 136)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SA m := by match_auto using [SA] [hrsp, hdi]
  ok_split wA_ok with hcs0 hsp0 hu0 hww0 hr0 hk1 hbx1 hsp1 h141 h151 hu1 hw64 hw72 hw80 hww1 hr1
  have hret := wA_ret
  have hL : E.load 1 16 8 = BitVec.ofNat 64 (lenAt m.dmem (MOf m)) := by
    rw [load_eq (r := 1) rfl hMm (by decide)]
    unfold lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsi : m.regs.get64 .rsi = BitVec.ofNat 64 (idxOf m) := by
    unfold idxOf reg
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsh : BinOp.apply .shr .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (idxOf m / 65536) := by
    rw [shr16]; rfl
  have hlenB := hpre.pg.len
  have hfr : ∀ {S : SState} {d : MachineData}, Match E S d → writesWithin S [(0, 64, 88), (1, 128, 136)] = true →
      SameOutside m.dmem d.dmem fun q => ((F m).toNat + 64 ≤ q.toNat ∧ q.toNat < (F m).toNat + 88) ∨
        ((MOf m).toNat + 128 ≤ q.toNat ∧ q.toNat < (MOf m).toNat + 136) := fun hm' hww =>
    (hm'.sameOutside_within hwf hww).mono fun a ⟨p, hp, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inl ⟨h1, h2⟩
      · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inr ⟨h1, h2⟩
  have hU : ∀ {S : SState} {d : MachineData}, Match E S d → S.regions[1]? = some 136 →
      loadSym S.mem 1 128 8 = .bin .add .W64 (.reg .rsi) (.lit 1) → usedAt d.dmem (MOf m) = idxOf m + 1 :=
    fun hm' hr hu => by
      unfold usedAt
      rw [hm'.word hwf (r := 1) (sz := 136) hr rfl (by decide), hu]
      exact add1 hpre.idx
  walk_leaves hp wA hwf rfl hm []
  · -- page `idx >> 16` exists: the return
    have hgt : idxOf m / 65536 < lenAt m.dmem (MOf m) := by leaf_nat hc [hL, hsh, ofInt_natLit]
    have hk := hm'.kept hwf
    obtain ⟨⟨hH, hG, hX⟩, hlen⟩ := keepEntry hpre (hfr hm' hww0) hk (hU hm' (by rw [hr0]; rfl) hu0)
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl hFm (by decide) (by rw [f88]) hpc',
      (reg_of hm' hsp0).trans ((eval_ptr rfl 96).trans (f96 m)), hG, hH.used, ?_, hX,
      fun q hq => reg_cs hm' hcs0 hq, KeptOut.of_kept hk _, hm'.df⟩)
    rw [hlen]
    unfold tgt
    omega
  · -- the loop's head
    have hle : lenAt m.dmem (MOf m) ≤ idxOf m / 65536 := by
      leaf_nat hc [hL, hsh, ofInt_natLit, Bool.and_eq_false_iff]
    have hk := hm'.kept hwf
    obtain ⟨hA, hlen⟩ := keepEntry hpre (hfr hm' hww1) hk (hU hm' (by rw [hr1]; rfl) hu1)
    have hW8 : ∀ o, o + 8 ≤ 96 → word st'.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym wA.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 96) (by rw [hr1]; rfl) rfl ho
    refine .done _ (.inr ⟨hpc', ⟨(reg_of hm' hbx1).trans hsh, reg_of hm' h141, reg_all hm' hk1 (by simp),
      reg_all hm' hk1 (by simp), reg_all hm' hk1 (by simp), (reg_of hm' hsp1).trans (eval_ptr rfl 16),
      fun p hp => ?_, hm'.df⟩, ?_, by rw [hlen]; exact hle, hA⟩)
    · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact (hW8 64 (by decide)).trans (by rw [hw64]; rfl)
      · exact (hW8 72 (by decide)).trans (by rw [hw72]; rfl)
      · exact (hW8 80 (by decide)).trans (by rw [hw80]; rfl)
      · refine (hW8 88 (by decide)).trans ?_
        rw [beq_iff_eq.mp hret]
        show E.load 0 88 8 = word m.dmem (rspOf m)
        rw [load_eq (r := 0) rfl hFm (by decide), f88]
    · refine (reg_of hm' h151).trans ?_
      show E.load 1 16 8 = _
      rw [hL, hlen]

end

end

end X86.Pilot.ExecGrow
