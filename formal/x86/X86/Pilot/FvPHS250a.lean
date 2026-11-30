module

public import X86.Pilot.FvPHSCut
public import X86.Pilot.FvPHKit
public import X86.Pilot.FvPGOpStore

/-!
# `leanvm_fv_prove`'s guest: the store's kit

`word_halves`: a word from its two `u32` halves. `ap_sub`: part of a range apart. `frD`: a frame byte is data memory
at the entry. `ops_apart`: the instructions' block apart from the groups' and the last group's buffer. `ldW`/`ldN`:
a frame load in an environment whose region 0 is the frame.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf)
open X86.Pilot.Drop4 (eAt vv rAt)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

/-- **A word from its halves.** -/
theorem word_halves {d : DataMem} {a : BitVec 64} {x y : Nat} (hx : Mem.loadInt d a 4 = some (x : Int))
    (hy : Mem.loadInt d (a + BitVec.ofNat 64 4) 4 = some (y : Int)) (hx' : x < 2 ^ 32) (hy' : y < 2 ^ 32) :
    (word d a).toNat = x + 2 ^ 32 * y := by
  have h := X86.Sym.loadInt_add d a 4 4 hx hy
  unfold word
  rw [show (8 : Nat) = 4 + 4 from rfl, h, Option.getD_some]
  have e : (x : Int) + 256 ^ 4 * (y : Int) = ((x + 4294967296 * y : Nat) : Int) := by
    rw [Int.natCast_add, Int.natCast_mul]
    rfl
  rw [e, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  omega

/-- Part of a range apart from another: apart. -/
theorem ap_sub {a b : BitVec 64} {n k o w : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hw : o + w ≤ n)
    (hw0 : 0 < w) :
    Apart (a + BitVec.ofNat 64 o) w b k := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

section
variable [XHost] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- A frame byte: data memory at the entry. -/
theorem frD (hpre : Pre K Kn M m) {o : Nat} (ho : o < 19608) : (m.dmem.get? (fa m o)).isSome :=
  (FvPG.fr_data hpre (FvPG.fr_in hpre (o := o) (w := 1) (by omega) (by unfold InRange; simp))).1

/-- A frame word in an environment whose region 0 is the frame. -/
theorem ldW (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) (rs : List (BitVec 64 × Nat))
    (ret : BitVec 64) {o : Nat} (ho : o + 24 ≤ 19680) :
    (Sym.load 0 (o + 16) 8).eval (Sym.Env.ofMachine d ((G m - 16#64, 19680) :: rs) (fun _ => 0) ret) =
      word d.dmem (fa m o) := by
  show (Sym.Env.ofMachine d _ _ ret).load 0 (o + 16) 8 = _
  rw [load_eq rfl (reg0 hpre hk).1 (by omega), ← FvPG.fa_r]

/-- A narrow frame load in an environment whose region 0 is the frame. -/
theorem ldN (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) (rs : List (BitVec 64 × Nat))
    (ret : BitVec 64) {o w : Nat} (ho : o + 16 + w ≤ 19680) :
    (Sym.load 0 (o + 16) w).eval (Sym.Env.ofMachine d ((G m - 16#64, 19680) :: rs) (fun _ => 0) ret) =
      wordN d.dmem (fa m o) w := by
  show (Sym.Env.ofMachine d _ _ ret).load 0 (o + 16) w = _
  rw [load_eqN rfl (reg0 hpre hk).1 (by omega), ← FvPG.fa_r]

omit [XHost] in
/-- **The instructions' block**, if any: owned, apart from the groups' and the last group's buffer. -/
theorem ops_apart {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    {ops : List (List Nat)} (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (ho : OpsAt d (fa m 480) ops)
    (hn : hs.length = n' + 1) (hc : capAt d (fa m 480) ≠ 0) :
    OwnF m d (ptrAt d (fa m 480), capAt d (fa m 480) * 40) ∧
      FvPPg.DistR (ptrAt d (fa m 6384), capAt d (fa m 6384) * 32) (ptrAt d (fa m 480), capAt d (fa m 480) * 40) ∧
      (capAt d (lastV m d n') ≠ 0 → FvPPg.DistR (ptrAt d (lastV m d n'), capAt d (lastV m d n') * 40)
        (ptrAt d (fa m 480), capAt d (fa m 480) * 40)) := by
  have hle := hh.vec.le
  rw [hh.len, hn] at hle
  have hcap0 : capAt d (fa m 6384) ≠ 0 := by omega
  obtain ⟨hHb, -⟩ := hints_own hS hh hcap0
  have hw : word d (fa m 480) ≠ 0 := fun e => hc (by unfold capAt; rw [e]; rfl)
  have hv := (ho.vec.own hc).2.1
  have hOb : bufB d (fa m 480) = [(ptrAt d (fa m 480), capAt d (fa m 480) * 40)] := by
    unfold bufB szOf
    rw [show capOf d (fa m 480) = word d (fa m 480) from rfl, ite_eq_right_of_eq_false _ _ (eq_false hw)]
    show [(ptrAt d (fa m 480), (live d (ptrAt d (fa m 480))).getD 0)] = _
    rw [hv]; rfl
  have hbl_d : hbl m d = Drop4.blks d (ptrAt d (fa m 6384)) (n' + 1) ++ bufB d (fa m 6384) ++ bufB d (fa m 480) := by
    unfold hbl; rw [← hn, ← hh.len, len_fa, ptr_fa]
  have hown := hS.own
  have hdist := hS.dist
  rw [hbl_d, hHb, hOb] at hown hdist
  have hX := (List.pairwise_append.mp (List.pairwise_append.mp hdist).1).2.2
  refine ⟨hown _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))),
    hX _ (List.mem_append_right _ (List.mem_singleton_self _)) _ (List.mem_singleton_self _), fun hc' => ?_⟩
  have hlv := ((hh.inner n' (by omega)).1.own hc').2.1
  have hc'' : capOf d (lastV m d n') ≠ 0 := fun e => hc' (by unfold capAt; rw [show word d _ = 0 from e]; rfl)
  have hsz : szOf d (ptrOf d (lastV m d n')) = capAt d (lastV m d n') * 40 := by
    show (live d (ptrAt d (vv (eAt (ptrAt d (fa m 6384)) n')))).getD 0 = _
    rw [hlv]; rfl
  have hmem : (ptrAt d (lastV m d n'), szOf d (ptrOf d (lastV m d n'))) ∈
      Drop4.blks d (ptrAt d (fa m 6384)) (n' + 1) :=
    Drop4.mem_blks (d := d) (p := ptrAt d (fa m 6384)) (Nat.lt_succ_self n') (List.mem_append_right _ (mem_buf hc''))
  rw [hsz] at hmem
  exact hX _ (List.mem_append_left _ hmem) _ (List.mem_singleton_self _)

end

end

end X86.Pilot.FvPH
