module

public import X86.Auto.DedupByKit
public import X86.Auto.DedupByInv
public import X86.Auto.ViewEntry
public meta import X86.Sym

/-!
# `dedup_by_key`: the entry cut with the block and the claims as heap ranges
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
  X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

section
variable [XHost] [AllocModel] {k : Nat} {m : MachineData}

omit [XHost] in
theorem vlen_lt (hpre : PreV m) : 8 * vlen m < 2 ^ 64 := by
  have h := hpre.sep.nw (vp m, 8 * vcap m) (by simp [own])
  have := hpre.le
  unfold NoWrap at h
  have hz : (vp m).toNat ≠ 0 := fun e => hpre.nz (BitVec.eq_of_toNat_eq e)
  dsimp only at h
  omega

omit [XHost] in
theorem hdr_map (hpre : PreV m) : Mapped m.dmem (hdrOf m) 24 := hpre.sep.map (hdrOf m, 24) (by simp [own])

theorem ev_ptr (hpre : PreV m) :
    (Sym.load 1 8 8).eval ((cE : Cut2H).envAt k (entryG m 24 []) m) = vp m := by
  rw [ev_load (b := m.regs.get64 .rdi) rfl (hdr_map hpre) (by decide)]
  rfl

theorem ev_len (hpre : PreV m) :
    (Sym.load 1 16 8).eval ((cE : Cut2H).envAt k (entryG m 24 []) m) = BitVec.ofNat 64 (vlen m) := by
  rw [ev_load (b := m.regs.get64 .rdi) rfl (hdr_map hpre) (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · rfl
  · have := vlen_lt hpre
    omega

omit [XHost] [AllocModel] in
theorem ev_shl [Labels] (env : Env) (x : Sym) {c : Nat} (hc : c < 64) (h : (x.eval env).toNat * 2 ^ c < 2 ^ 64) :
    ((Sym.bin .shl .W64 x (.lit c)).eval env).toNat = (x.eval env).toNat * 2 ^ c := by
  rw [ev_bin, ev_lit, EqTableSerial.shlB _ hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

omit [XHost] in
theorem ap_blk (hpre : PreV m) {i : Nat} {c : Rng} (hi : (own m)[i]? = some c) (hne : i ≠ 2) :
    Ap c (vp m, 8 * vlen m) :=
  ap_wi (wi_refl c) (X := c) (Y := (vp m, 8 * vcap m)) ⟨Nat.le_refl _, by
    show _ + 8 * vlen m ≤ _ + 8 * vcap m
    have := hpre.le
    dsimp only
    omega⟩ (hpre.sep.ap_own hi (j := 2) rfl hne)

/-- **The entry** with the vector's items and the claims as heap ranges. -/
theorem entryA (hpre : PreV m) :
    At2H k m 24 [] cE (fun _ _ => True) (entryG m 24 []) ⟨m, Host.addrOf k⟩ := by
  have hS : Sep m.dmem (entryCells m 24 [(5, 24)]) [(vp m, 8 * vcap m), (clOf m, 64 * nOf m)] := by
    rw [show entryCells m 24 [(5, 24)] = [(W m, 32), (hdrOf m, 24)] from rfl]
    exact sepEntry hpre.sep
  have h0 := V.At2H.entryV (k := k) (rest := [(5, 24)]) (ret := 0) hS (by decide) (O := []) (fun _ _ o ho => nomatch ho)
    (fun _ ho => nomatch ho)
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (({ toCut2 := Cut2.entry 24 [(5, 24)] [] [] } : Cut2H).regions
      (entryG m 24 []))[r]? = some (b, n) → (b, n) = (W m, 32) ∨ (b, n) = (hdrOf m, 24) := by
    intro r b n hb
    rw [Cut.regions_get, show (Cut2.entry 24 [(5, 24)] [] []).rs = [(17, 32), (5, 24)] from rfl] at hb
    rcases r with _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hb
      exact .inl hb.symm
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hb
      exact .inr hb.symm
    · simp at hb
  have hlen := vlen_lt hpre
  have hLN : ((Sym.load 1 16 8).eval ((cE : Cut2H).envAt k (entryG m 24 []) m)).toNat = vlen m := by
    rw [ev_len hpre, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hblk : (vp m, 8 * vcap m) ∈ own m := by simp [own]
  have hcl : (clOf m, 64 * nOf m) ∈ ro m := by simp [ro]
  have hz : (vp m).toNat ≠ 0 := fun e => hpre.nz (BitVec.eq_of_toNat_eq e)
  have hvw : Wi (vp m, 8 * vlen m) (vp m, 8 * vcap m) := ⟨Nat.le_refl _, by
    show _ + 8 * vlen m ≤ _ + 8 * vcap m
    have := hpre.le
    dsimp only
    omega⟩
  have he1 : ((Sym.load 1 8 8).eval ((cE : Cut2H).envAt k (entryG m 24 []) m),
      ((Sym.bin .shl .W64 (.load 1 16 8) (.lit 3)).eval ((cE : Cut2H).envAt k (entryG m 24 []) m)).toNat) =
      (vp m, 8 * vlen m) :=
    Prod.ext (ev_ptr hpre) (by rw [ev_shl _ _ (by decide) (by rw [hLN]; omega), hLN]; omega)
  have h1 := At2H.addHeap h0 rfl (P' := fun _ _ => True) (e := (Sym.load 1 8 8, .bin .shl .W64 (.load 1 16 8) (.lit 3)))
    (x := vp m) (l := 8 * vlen m) he1 (by
      have h : (vp m).toNat + 8 * vcap m ≤ 2 ^ 64 := hpre.sep.nw _ (List.mem_append_left _ hblk)
      show (vp m).toNat + 8 * vlen m ≤ 2 ^ 64
      have := hpre.le
      omega)
    ((hpre.sep.map _ (List.mem_append_left _ hblk)).mono (by dsimp only; have := hpre.le; omega))
    (fun _ _ h => nomatch h) (fun y hy => absurd hy (by simp [Cut2H.H, heapOf]))
    (fun r b n hb => by
      rcases hreg r b n hb with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact ap_blk hpre (i := 0) rfl (by decide)
      · exact ap_blk hpre (i := 1) rfl (by decide)) trivial
  have hn6 : 64 * nOf m < 2 ^ 64 := by have := hpre.n58; omega
  have he2 : ((Sym.var 4).eval ((cE : Cut2H).envAt k (entryG m 24 []) m),
      ((Sym.bin .shl .W64 (.var 3) (.lit 6)).eval ((cE : Cut2H).envAt k (entryG m 24 []) m)).toNat) =
      (clOf m, 64 * nOf m) :=
    Prod.ext (by rw [ev_var, vars_envAt]; rfl) (by
      rw [ev_shl _ _ (by decide) (by rw [ev_var, vars_envAt]; show (reg m .rdx).toNat * 2 ^ 6 < 2 ^ 64
                                     have := hpre.n58; unfold nOf at this; omega)]
      rw [ev_var, vars_envAt]
      show (reg m .rdx).toNat * 2 ^ 6 = 64 * nOf m
      unfold nOf; omega)
  have h2 := At2H.addHeap h1 rfl (P' := fun _ _ => True) (e := (.var 4, .bin .shl .W64 (.var 3) (.lit 6)))
    (x := clOf m) (l := 64 * nOf m) he2 (hpre.sep.nw _ (List.mem_append_right _ hcl))
    (hpre.sep.map _ (List.mem_append_right _ hcl)) (fun _ _ h => nomatch h)
    (fun y hy => by
      simp only [Cut2H.H, heapOf, List.nil_append, List.map_cons, List.map_nil, List.mem_singleton] at hy
      have hy' : y = (vp m, 8 * vlen m) := hy.trans he1
      subst hy'
      exact ap_wi hvw (wi_refl _) (hpre.sep.ro _ hblk _ hcl))
    (fun r b n hb => by
      rcases hreg r b n hb with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact hpre.sep.ro (W m, 32) (by simp [own]) _ hcl
      · exact hpre.sep.ro (hdrOf m, 24) (by simp [own]) _ hcl) trivial
  exact at2H_cut rfl h2

end

end

end X86.Auto.DedupBy
