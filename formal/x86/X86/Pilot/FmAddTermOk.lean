module

public import X86.Pilot.FmAddTerm

/-!
# `leaf::Formula::add`: `TermOk`

Each term arm's entry walk (`wE1` to `wE5`), its kind, flag, `i` and `j` words and `g_pow`'s exponent, then
`entryTail`.
-/

namespace X86.Pilot.FmAdd

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Code.F.Add_cbd8d89a (code)

@[expose] public section

variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
theorem wordN4_lt' {d : DataMem} {a : BitVec 64} (hm : Mapped d a 4) : (wordN d a 4).toNat < 2 ^ 32 := by
  have h := loadInt_of_get? d a 4 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 4 = [0, 1, 2, 3] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  have l1 := ((d.get? (a + BitVec.ofNat 64 1)).getD 0).toNat_lt
  have l2 := ((d.get? (a + BitVec.ofNat 64 2)).getD 0).toNat_lt
  have l3 := ((d.get? (a + BitVec.ofNat 64 3)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

theorem termOk {k : Nat} : TermOk k := by
  intro hp hcl m hpre ht
  have hfit := hpre.fit
  have hpub := hpre.pub
  have hd := hpre.dec
  generalize cOf m = c at hd ht hfit hpub ⊢
  have hwf : (EE m (Host.addrOf (k + 80)).toBitVec).WF := ee_wf hpre
  cases hd with
  | const => exact absurd ht id
  | sum => exact absurd ht id
  | col htag hmap hval =>
    have hm := ee_match (r := (Host.addrOf (k + 80)).toBitVec) hpre (t := 1) (by decide) htag
    have hl8 : (EE m (Host.addrOf (k + 80)).toBitVec).load 1 8 8 = _ := load_eq (r := 1) rfl hmap (by decide)
    walk_leaves hp wE1 hwf rfl hm []
    refine entryTail hp hcl hpre hm' hpc' wE1_ok (by decide) (by decide) ?_ (by simpa [cnt] using hfit)
    show tmOf _ ((EE m (Host.addrOf (k + 80)).toBitVec).load 1 8 8) _ = _
    rw [hl8, hval]; rfl
  | gcol htag hmap hval hk =>
    have hm := ee_match (r := (Host.addrOf (k + 80)).toBitVec) hpre (t := 2) (by decide) htag
    have hl8 : (EE m (Host.addrOf (k + 80)).toBitVec).load 1 8 8 = _ := load_eq (r := 1) rfl hmap (by decide)
    have hl4 : (EE m (Host.addrOf (k + 80)).toBitVec).load 1 4 4 = _ := load_eqN (r := 1) rfl hmap (by decide)
    walk_leaves hp wE2 hwf rfl hm []
    have h := entryTail hp hcl hpre hm' hpc' wE2_ok (by decide) (by decide) (t := .col _) (by
      show tmOf _ ((EE m (Host.addrOf (k + 80)).toBitVec).load 1 8 8) _ = _
      rw [hl8, hval]; rfl) (by simpa [cnt] using hfit)
    rw [show (Sym.load 1 4 4).eval (EE m (Host.addrOf (k + 80)).toBitVec) = _ from hl4, hk] at h
    exact h
  | prod htag hmap hval hj hk =>
    have hm := ee_match (r := (Host.addrOf (k + 80)).toBitVec) hpre (t := 3) (by decide) htag
    have hl8 : (EE m (Host.addrOf (k + 80)).toBitVec).load 1 8 8 = _ := load_eq (r := 1) rfl hmap (by decide)
    have hl16 : (EE m (Host.addrOf (k + 80)).toBitVec).load 1 16 8 = _ := load_eq (r := 1) rfl hmap (by decide)
    have hl4 : (EE m (Host.addrOf (k + 80)).toBitVec).load 1 4 4 = _ := load_eqN (r := 1) rfl hmap (by decide)
    walk_leaves hp wE3 hwf rfl hm []
    have hk3 := wE3_ok
    simp only [Bool.and_eq_true, beq_iff_eq] at hk3
    obtain ⟨hk3, h40⟩ := hk3
    have hwf' := ee_wf hpre (r := (Host.addrOf (k + 80)).toBitVec)
    have w40 : word _ (B m + BitVec.ofNat 64 40) = _ :=
      hm'.word hwf' (r := 0) (sz := 224) (by rw [show wE3.S0.regions = [224, 32, 56] by
        simp only [kOk, Bool.and_eq_true, beq_iff_eq] at hk3; exact hk3.2]; rfl) rfl (o := 40) (by decide)
    have h := entryTail hp hcl hpre hm' hpc' hk3 (by decide) (by decide) (t := .prod _ _) (by
      rw [w40, h40]
      show tmOf _ ((EE m (Host.addrOf (k + 80)).toBitVec).load 1 8 8)
        ((EE m (Host.addrOf (k + 80)).toBitVec).load 1 16 8) = _
      rw [hl8, hval, hl16, hj]; rfl) (by simpa [cnt] using hfit)
    rw [show (Sym.load 1 4 4).eval (EE m (Host.addrOf (k + 80)).toBitVec) = _ from hl4, hk] at h
    exact h
  | index htag hmap =>
    have hm := ee_match (r := (Host.addrOf (k + 80)).toBitVec) hpre (t := 4) (by decide) htag
    walk_leaves hp wE4 hwf rfl hm []
    exact entryTail hp hcl hpre hm' hpc' wE4_ok (by decide) (by decide) rfl (by simpa [cnt] using hfit)
  | pub htag hmap hval =>
    have hm := ee_match (r := (Host.addrOf (k + 80)).toBitVec) hpre (t := 5) (by decide) htag
    have hl8 : (EE m (Host.addrOf (k + 80)).toBitVec).load 1 8 8 = _ := load_eq (r := 1) rfl hmap (by decide)
    walk_leaves hp wE5 hwf rfl hm []
    refine entryTail hp hcl hpre hm' hpc' wE5_ok (by decide) (by decide) ?_ (by simpa [cnt] using hfit)
    show tmOf _ (BinOp.apply .add .W64 ((EE m (Host.addrOf (k + 80)).toBitVec).load 1 8 8) (reg m .rcx)) _ = _
    rw [hl8, hval]
    cases hpub with
    | pub hs =>
      simp only [BinOp.apply, low_W64, ext_W64]
      have e : (BitVec.ofNat 64 0 : BitVec 64) = 0 := rfl
      simp only [tmOf, e, ↓reduceIte, termOf]
      congr 1
      unfold pubOf at hs ⊢
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
