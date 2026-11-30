module

public import X86.Pilot.GPowNoteTail
public import X86.Pilot.GPowNoteW
public meta import X86.Code.F.Note
public meta import X86.Sym

/-!
# `GPow::note`: the entry walk and the short path

`entry`: `wA` to the tail block (`k < len`) or `extend`'s call. `ET_wf`, `ET_match`: the tail's environment, the
frame, the header and `pow[k]`. `short`: from the tail block with `k < len`, `wT` and `tail`, the postcondition.
-/

namespace X86.Pilot.GPowN

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Pilot.GPowX X86.Cfg
  X86.Code.F.Note X86.Pilot.GPowNoteWalks

@[expose] public section

def extL : Label := "_RNvMs_NtNtCs4nM0eZA0bsD_19stable_lean_vm_core3cpu5hintsNtB4_4GPow6extend"

theorem trunc_ofNat {k : Nat} (hk : k < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 k) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

/-- The freed blocks of a `GPow` whose headers are another's. -/
theorem frN_congr {d d' : DataMem} {s q : BitVec 64} (e8 : ptrW d' s = ptrW d s) (ec : capW d' s = capW d s)
    (hiP : mP d' (s + BitVec.ofNat 64 24) = mP d (s + BitVec.ofNat 64 24))
    (hiN : mN d' (s + BitVec.ofNat 64 24) = mN d (s + BitVec.ofNat 64 24))
    (hcP : mP d' (s + BitVec.ofNat 64 56) = mP d (s + BitVec.ofNat 64 56))
    (hcN : mN d' (s + BitVec.ofNat 64 56) = mN d (s + BitVec.ofNat 64 56)) (h : FrN d' s q) : FrN d s q := by
  unfold FrN Fr FrI at h ⊢
  rwa [e8, ec, hiP, hiN, hcP, hcN] at h

/-- `Away` for a `GPow` whose headers are another's. -/
theorem awayCongr {d d' : DataMem} {s W : BitVec 64} {nW : Nat} (aw : Away d s W nW) (e8 : ptrW d' s = ptrW d s)
    (ec : capW d' s = capW d s) (hiP : mP d' (s + BitVec.ofNat 64 24) = mP d (s + BitVec.ofNat 64 24))
    (hiN : mN d' (s + BitVec.ofNat 64 24) = mN d (s + BitVec.ofNat 64 24))
    (hcP : mP d' (s + BitVec.ofNat 64 56) = mP d (s + BitVec.ofNat 64 56))
    (hcN : mN d' (s + BitVec.ofNat 64 56) = mN d (s + BitVec.ofNat 64 56)) : Away d' s W nW :=
  ⟨aw.hs, by rw [e8, ec]; exact aw.hp, fun hn => by rw [hiN] at hn ⊢; rw [hiP]; exact aw.hi hn,
    fun hn => by rw [hcN] at hn ⊢; rw [hcP]; exact aw.hc hn⟩

section
variable [AllocModel] [Host]

/-- The entry walk's environment: the frame, the powers' header. -/
abbrev EA (k : Nat) (m : MachineData) : Env :=
  Env.ofMachine m [(B m, 40), (selfOf m, 24)] (fun _ => 0) (Host.addrOf (k + 11)).toBitVec

/-- The tail's environment: the frame, the powers' header, `pow[k]`. -/
abbrev ET (m d : MachineData) : Env :=
  Env.ofMachine d [(B m, 40), (selfOf m, 24), (ptrW d.dmem (selfOf m) + BitVec.ofNat 64 (8 * upOf m), 8)]
    (fun _ => 0) 0

theorem EA_wf {k : Nat} {m : MachineData} (hpre : Pre m) : (EA k m).WF := by
  have g := hpre.geo
  have gb := g.b
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have sW := hpre.aw.hs
  unfold Apart at sW
  obtain ⟨fM, fN⟩ := win_part hpre hpre.wMap (x := B m) (n := 40) (by omega_only [gb, gw, glo])
    (by omega_only [gb, gw, glo, gtop])
  env_with [⟨fM, fN⟩, ⟨hpre.gp.sMap, hpre.gp.sNw.mono (by omega)⟩] [sW, gb, gw, glo, gtop]

omit [Host] in
theorem ET_wf {m d : MachineData} (hpre : Pre m) (gp : GPowOk d.dmem (selfOf m))
    (aw : Away d.dmem (selfOf m) (WN m) (stack + 320)) (wM : Mapped d.dmem (WN m) (stack + 320))
    (hk : upOf m < lenW d.dmem (selfOf m)) : (ET m d).WF := by
  have g := hpre.geo
  have gb := g.b
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨fM, fN⟩ := win_part hpre wM (x := B m) (n := 40) (by omega_only [gb, gw, glo])
    (by omega_only [gb, gw, glo, gtop])
  have pn := gp.pNw
  unfold NoWrap at pn
  have hle := gp.lenle
  have e2 : (ptrW d.dmem (selfOf m) + BitVec.ofNat 64 (8 * upOf m)).toNat =
      (ptrW d.dmem (selfOf m)).toNat + 8 * upOf m := toNat_add_ofNat _ _ (by omega)
  have m2 : Mapped d.dmem (ptrW d.dmem (selfOf m) + BitVec.ofNat 64 (8 * upOf m)) 8 := gp.pMap.shift (by omega)
  have n2 : NoWrap (ptrW d.dmem (selfOf m) + BitVec.ofNat 64 (8 * upOf m)) 8 := by unfold NoWrap; rw [e2]; omega
  have sW := aw.hs
  have pW := aw.hp
  have pS := gp.pS
  have sn := gp.sNw
  unfold Apart at sW pW pS
  unfold NoWrap at sn
  env_with [⟨fM, fN⟩, ⟨gp.sMap, gp.sNw.mono (by decide)⟩, ⟨m2, n2⟩]
    [e2, sW, pW, pS, sn, gb, gw, glo, gtop, hle, hk]

theorem ET_match {m d : MachineData} (gp : GPowOk d.dmem (selfOf m)) (hsp : rspOf d = B m + BitVec.ofNat 64 8)
    (hr14 : d.regs.get64 .r14 = selfOf m) (hbx : d.regs.get64 .rbx = BitVec.ofNat 64 (upOf m)) :
    Match (ET m d) GPowNoteWalks.ST d := by
  have hP : (ET m d).load 1 8 8 = ptrW d.dmem (selfOf m) := load_eq (r := 1) rfl gp.sMap (by decide)
  match_with using [GPowNoteWalks.ST] [hsp] []
  show BinOp.apply .add .W64 ((ET m d).load 1 8 8) (BinOp.apply .mul .W64 (d.regs.get64 .rbx)
    (BitVec.ofNat 64 8)) = (ET m d).base 2 + BitVec.ofInt 64 0
  rw [Env.base_eq (show (ET m d).regions[2]? =
    some (ptrW d.dmem (selfOf m) + BitVec.ofNat 64 (8 * upOf m), 8) from rfl), hP, hbx]
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, show (BitVec.ofInt 64 0).toNat = 0 from rfl,
    Width.bits]
  omega

/-- **The entry**: the tail block when `k < len`, `extend`'s call otherwise. -/
theorem entry {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {R : MachineState → Prop}
    (hA : ∀ st1, Match (EA k m) wA.S0 st1.data → st1.pc = Host.addrOf (k + 13) →
      upOf m < lenW m.dmem (selfOf m) → Eventually (step1 Host.exe) R st1)
    (hB : ∀ st1, Match (EA k m) wA.S1 st1.data → Stop.Ok (EA k m) k st1 (.call extL 11) →
      lenW m.dmem (selfOf m) ≤ upOf m → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf k⟩ := by
  have hwf := EA_wf (k := k) hpre
  have g := hpre.geo
  have gb := g.b
  have glo := g.lo
  have hrsp : rspOf m = B m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hm : Match (EA k m) SA m := by
    match_with using [SA] [hrsp] [gb, glo]
    show m.regs.get64 .rdi = (EA k m).base 1 + BitVec.ofInt 64 0
    rw [Env.base_eq (show (EA k m).regions[1]? = some (selfOf m, 24) from rfl), show BitVec.ofInt 64 0 = 0 from rfl]
    exact (BitVec.add_zero _).symm
  have hsi := hsi_of m
  have hl : (EA k m).load 1 16 8 = BitVec.ofNat 64 (lenW m.dmem (selfOf m)) := by
    rw [load_eq (r := 1) rfl hpre.gp.sMap (by decide)]
    unfold lenW
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hup := hpre.up
  have hal : lenW m.dmem (selfOf m) < 2 ^ 64 := (word m.dmem (selfOf m + BitVec.ofNat 64 16)).isLt
  walk_open hp wA hwf rfl hm [hsi, hl] [hup, hal] as st1 hm1 hc1 hpc1
  · exact hA st1 hm1 hpc1 (by leaf_only hc1 [hsi, hl] [hup, hal])
  · exact hB st1 hm1 hpc1 (by leaf_only hc1 [hsi, hl] [hup, hal])

end

end

end X86.Pilot.GPowN
