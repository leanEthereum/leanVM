module

public import X86.Pilot.NC35TurnBlkXat

/-!
# `Terms::project`'s task semantics from `New_call_35`: two task entries reading alike

`Cg c c0`: the same closure pointer, the closure's words 0 to 40 and the cells they point to equal, every far object's
bytes equal (`far`: not the closure and its cells), and `c0`'s bounds that keep the model's reads inside the objects.
Then every word the model reads is `c0`'s (`e_*`) and the objects are `c0`'s (`e_oAt`, `e_ok`).
-/

namespace X86.Pilot.ProjX

open X86 X86.Sym X86.Pilot.NC35Model X86.Pilot.NC35Body

@[expose] public section

/-- The objects outside the closure and its cells. -/
def far : Ob → Bool
  | .clo | .cNr | .cPer | .cNb | .cS => false
  | _ => true

/-! ## Extensionality over the reads -/

theorem xs_ext : ∀ {n : Nat} {f g : Nat → BitVec 64}, (∀ x < n, f x = g x) → FieldDot.xs n f = FieldDot.xs n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [FieldDot.xs]
    rw [xs_ext fun x hx => h x (by omega), h n (by omega)]

theorem xs128_ext : ∀ {n : Nat} {f g : Nat → BitVec 128}, (∀ x < n, f x = g x) → xs128 n f = xs128 n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [xs128]
    rw [xs128_ext fun x hx => h x (by omega), h n (by omega)]

theorem bsum_ext : ∀ {n : Nat} {f g : Nat → Bool}, (∀ x < n, f x = g x) → bsum f n = bsum g n
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [bsum]
    rw [bsum_ext fun x hx => h x (by omega), h n (by omega)]

theorem bsum_lt (f : Nat → Bool) : ∀ n, bsum f n < 2 ^ n
  | 0 => by simp [bsum]
  | n + 1 => by
    have := bsum_lt f n
    simp only [bsum, Nat.pow_succ]
    split <;> omega

theorem foldl_ext {β : Type} : ∀ {l : List Nat} {f g : β → Nat → β}, (∀ b, ∀ x ∈ l, f b x = g b x) →
    ∀ init, l.foldl f init = l.foldl g init
  | [], _, _, _, _ => rfl
  | a :: l, f, g, h, init => by
    simp only [List.foldl_cons]
    rw [h init a (by simp)]
    exact foldl_ext (fun b x hx => h b x (by simp [hx])) _

theorem any_ext : ∀ {l : List Nat} {f g : Nat → Bool}, (∀ x ∈ l, f x = g x) → l.any f = l.any g
  | [], _, _, _ => rfl
  | a :: l, f, g, h => by
    simp only [List.any_cons]
    rw [h a (by simp), any_ext fun x hx => h x (by simp [hx])]

theorem all_ext : ∀ {l : List Nat} {f g : Nat → Bool}, (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _, _, _ => rfl
  | a :: l, f, g, h => by
    simp only [List.all_cons]
    rw [h a (by simp), all_ext fun x hx => h x (by simp [hx])]

theorem upd2_ext {q : Nat → BitVec 64} {i : Nat} {v v' : Nat → BitVec 64} (h0 : v 0 = v' 0) (h1 : v 1 = v' 1) :
    upd2 q i v = upd2 q i v' := by
  funext a
  unfold upd2
  rw [h0, h1]

/-! ## Two entries reading alike -/

section
variable [XHost]

/-- **`c` reads as `c0`.** -/
structure Cg (c c0 : MachineData) : Prop where
  rdi : clOf c = clOf c0
  hcw : ∀ o ∈ [0, 8, 16, 24, 32, 40], cw c o = cw c0 o
  hcell : ∀ o ∈ [0, 8, 16, 40], word c.dmem (cw c0 o) = word c0.dmem (cw c0 o)
  ob : ∀ o, Ob.ok c0 o → far o = true → ∀ k < (oAt c0 o).2,
    c.dmem.get? ((oAt c0 o).1 + BitVec.ofNat 64 k) = c0.dmem.get? ((oAt c0 o).1 + BitVec.ofNat 64 k)
  tg : sqT c0 = 0 ∨ sqT c0 = 1 ∨ sqT c0 = 2
  hp : ∀ p < paN c0, ∀ i < pcN c0 p, pcl c0 p i < clN c0
  hg : ∀ cl < clN c0, cE c0 cl ≤ gamN c0 cl
  he : ∀ b < rgN c0, (nbW c0).toNat ≤ ehN c0 b
  xr : (sqT c0 = 1 → sqA c0 24 = 0 → sqA c0 8 ≠ 0) ∧ (sqT c0 = 2 → ew c0 (fdP c0) 16 = 0 → ew c0 (fdP c0) 32 ≠ 0)

variable {c c0 : MachineData} (h : Cg c c0)
include h

theorem Cg.wd {o : Ob} (ho : Ob.ok c0 o) (hf : far o = true) {k : Nat} (hk : k + 8 ≤ (oAt c0 o).2) :
    word c.dmem ((oAt c0 o).1 + BitVec.ofNat 64 k) = word c0.dmem ((oAt c0 o).1 + BitVec.ofNat 64 k) :=
  word_congr fun j hj => by
    rw [← add_ofNat_add]
    exact h.ob o ho hf (k + j) (by omega)

/-! ## The closure and `Terms` -/

theorem e_tmP : tmP c = tmP c0 := h.hcw 24 (by simp)
theorem e_sqP : sqP c = sqP c0 := h.hcw 32 (by simp)

theorem e_nrW : nrW c = nrW c0 := by
  unfold nrW
  rw [h.hcw 0 (by simp)]
  exact h.hcell 0 (by simp)

theorem e_perW : perW c = perW c0 := by
  unfold perW
  rw [h.hcw 8 (by simp)]
  exact h.hcell 8 (by simp)

theorem e_nbW : nbW c = nbW c0 := by
  unfold nbW
  rw [h.hcw 16 (by simp)]
  exact h.hcell 16 (by simp)

theorem e_sW : sW c = sW c0 := by
  unfold sW
  rw [h.hcw 40 (by simp)]
  exact h.hcell 40 (by simp)

theorem e_tm {o : Nat} (ho : o + 8 ≤ 72) : ew c (tmP c) o = ew c0 (tmP c0) o := by
  unfold ew
  rw [e_tmP h]
  exact h.wd (o := .terms) trivial rfl ho

theorem e_clP : clP c = clP c0 := e_tm h (o := 8) (by omega)
theorem e_clN : clN c = clN c0 := congrArg BitVec.toNat (e_tm h (o := 16) (by omega))
theorem e_paP : paP c = paP c0 := e_tm h (o := 32) (by omega)
theorem e_paN : paN c = paN c0 := congrArg BitVec.toNat (e_tm h (o := 40) (by omega))
theorem e_rgP : rgP c = rgP c0 := e_tm h (o := 56) (by omega)
theorem e_rgN : rgN c = rgN c0 := congrArg BitVec.toNat (e_tm h (o := 64) (by omega))

theorem e_nTW : nTW c = nTW c0 := by
  show ew c (tmP c) 16 + ew c (tmP c) 64 * BitVec.ofNat 64 128 =
    ew c0 (tmP c0) 16 + ew c0 (tmP c0) 64 * BitVec.ofNat 64 128
  rw [e_tm h (o := 16) (by omega), e_tm h (o := 64) (by omega)]

theorem e_nT : nT c = nT c0 := congrArg BitVec.toNat (e_nTW h)

/-! ## Claims, patterns, rings -/

theorem e_cl {cl o : Nat} (hc : cl < clN c0) (ho : o + 8 ≤ 40) : ew c (cla c cl) o = ew c0 (cla c0 cl) o := by
  unfold ew cla
  rw [e_clP h, ← add_ofNat_add]
  exact h.wd (o := .claims) trivial rfl (by show 40 * cl + o + 8 ≤ 40 * clN c0; omega)

theorem e_gamP {cl : Nat} (hc : cl < clN c0) : gamP c cl = gamP c0 cl := e_cl h hc (by omega)
theorem e_gamN {cl : Nat} (hc : cl < clN c0) : gamN c cl = gamN c0 cl := congrArg BitVec.toNat (e_cl h hc (by omega))
theorem e_cS {cl : Nat} (hc : cl < clN c0) : cS c cl = cS c0 cl := congrArg BitVec.toNat (e_cl h hc (by omega))
theorem e_cE {cl : Nat} (hc : cl < clN c0) : cE c cl = cE c0 cl := congrArg BitVec.toNat (e_cl h hc (by omega))

theorem e_pt {p o : Nat} (hp : p < paN c0) (ho : o + 8 ≤ 1048) : ew c (pat c p) o = ew c0 (pat c0 p) o := by
  unfold ew pat
  rw [e_paP h, ← add_ofNat_add]
  exact h.wd (o := .pats) trivial rfl (by show 1048 * p + o + 8 ≤ 1048 * paN c0; omega)

theorem e_pcP {p : Nat} (hp : p < paN c0) : pcP c p = pcP c0 p := e_pt h hp (by omega)
theorem e_pcN {p : Nat} (hp : p < paN c0) : pcN c p = pcN c0 p := congrArg BitVec.toNat (e_pt h hp (by omega))
theorem e_piW {p x : Nat} (hp : p < paN c0) (hx : x < 128) : piW c p x = piW c0 p x := e_pt h hp (by omega)

theorem e_pcl {p i : Nat} (hp : p < paN c0) (hi : i < pcN c0 p) : pcl c p i = pcl c0 p i := by
  unfold pcl ew
  rw [e_pcP h hp]
  exact congrArg BitVec.toNat (h.wd (o := .pcl p) hp rfl (by show 8 * i + 8 ≤ 8 * pcN c0 p; omega))

theorem e_rg {b o : Nat} (hb : b < rgN c0) (ho : o + 8 ≤ 88) : ew c (rng c b) o = ew c0 (rng c0 b) o := by
  unfold ew rng
  rw [e_rgP h, ← add_ofNat_add]
  exact h.wd (o := .rings) trivial rfl (by show 88 * b + o + 8 ≤ 88 * rgN c0; omega)

theorem e_tbP {b : Nat} (hb : b < rgN c0) : tbP c b = tbP c0 b := e_rg h hb (by omega)
theorem e_tbN {b : Nat} (hb : b < rgN c0) : tbN c b = tbN c0 b := congrArg BitVec.toNat (e_rg h hb (by omega))
theorem e_ehP {b : Nat} (hb : b < rgN c0) : ehP c b = ehP c0 b := e_rg h hb (by omega)
theorem e_ehN {b : Nat} (hb : b < rgN c0) : ehN c b = ehN c0 b := congrArg BitVec.toNat (e_rg h hb (by omega))
theorem e_fst {b : Nat} (hb : b < rgN c0) : fst c b = fst c0 b := congrArg BitVec.toNat (e_rg h hb (by omega))

theorem e_ehW {b hh cc : Nat} (hb : b < rgN c0) (hh' : hh < ehN c0 b) (hc : cc < 2) :
    ehW c b hh cc = ehW c0 b hh cc := by
  unfold ehW ew
  rw [e_ehP h hb]
  exact h.wd (o := .ehi b) hb rfl (by show 16 * hh + 8 * cc + 8 ≤ 16 * ehN c0 b; omega)

/-! ## `Sequences` -/

theorem e_sqT : sqT c = sqT c0 := by
  unfold sqT
  rw [e_sqP h]
  have := h.wd (o := .seqs) trivial rfl (k := 0) (by show 0 + 8 ≤ 32; omega)
  rwa [BitVec.add_zero] at this

theorem e_sqA {o : Nat} (ho : o + 8 ≤ 32) : sqA c o = sqA c0 o := by
  unfold sqA ew
  rw [e_sqP h]
  exact h.wd (o := .seqs) trivial rfl ho

theorem e_fdP : fdP c = fdP c0 := e_sqA h (by omega)

theorem e_fd {o : Nat} (h2 : sqT c0 = 2) (ho : o + 8 ≤ 40) : ew c (fdP c) o = ew c0 (fdP c0) o := by
  unfold ew
  rw [e_fdP h]
  exact h.wd (o := .fold) h2 rfl ho

/-! ## The objects -/

theorem e_ok (o : Ob) : Ob.ok c o ↔ Ob.ok c0 o := by
  cases o <;> simp only [Ob.ok, e_clN h, e_paN h, e_rgN h, e_sqT h]

theorem e_oAt {o : Ob} (ho : Ob.ok c0 o) : oAt c o = oAt c0 o := by
  cases o with
  | clo => show (clOf c, 56) = (clOf c0, 56); rw [h.rdi]
  | cNr => show (cw c 0, 8) = (cw c0 0, 8); rw [h.hcw 0 (by simp)]
  | cPer => show (cw c 8, 8) = (cw c0 8, 8); rw [h.hcw 8 (by simp)]
  | cNb => show (cw c 16, 8) = (cw c0 16, 8); rw [h.hcw 16 (by simp)]
  | cS => show (cw c 40, 8) = (cw c0 40, 8); rw [h.hcw 40 (by simp)]
  | terms => show (tmP c, 72) = (tmP c0, 72); rw [e_tmP h]
  | claims => show (clP c, 40 * clN c) = (clP c0, 40 * clN c0); rw [e_clP h, e_clN h]
  | gamma cl => show (gamP c cl, 16 * gamN c cl) = (gamP c0 cl, 16 * gamN c0 cl); rw [e_gamP h ho, e_gamN h ho]
  | pats => show (paP c, 1048 * paN c) = (paP c0, 1048 * paN c0); rw [e_paP h, e_paN h]
  | pcl p => show (pcP c p, 8 * pcN c p) = (pcP c0 p, 8 * pcN c0 p); rw [e_pcP h ho, e_pcN h ho]
  | rings => show (rgP c, 88 * rgN c) = (rgP c0, 88 * rgN c0); rw [e_rgP h, e_rgN h]
  | tbl b => show (tbP c b, 32768) = (tbP c0 b, 32768); rw [e_tbP h ho]
  | ehi b => show (ehP c b, 16 * ehN c b) = (ehP c0 b, 16 * ehN c0 b); rw [e_ehP h ho, e_ehN h ho]
  | seqs => show (sqP c, 32) = (sqP c0, 32); rw [e_sqP h]
  | sdat =>
    show (sqA c 16, 8 * (sqA c 24).toNat) = (sqA c0 16, 8 * (sqA c0 24).toNat)
    rw [e_sqA h (o := 16) (by omega), e_sqA h (o := 24) (by omega)]
  | fold => show (fdP c, 40) = (fdP c0, 40); rw [e_fdP h]
  | coefs =>
    show (ew c (fdP c) 8, 16 * (ew c (fdP c) 16).toNat) = (ew c0 (fdP c0) 8, 16 * (ew c0 (fdP c0) 16).toNat)
    rw [e_fd h ho (o := 8) (by omega), e_fd h ho (o := 16) (by omega)]
  | xc => rfl
  | gs => rfl
  | ft => rfl
  | k4 => rfl
  | k5 => rfl
  | k6 => rfl
  | k7 => rfl

/-! ## A task's blocks -/

theorem e_seqOf (t : Nat) : seqOf c t = seqOf c0 t := by unfold seqOf nr; rw [e_nrW h]
theorem e_kOf (t : Nat) : kOf c t = kOf c0 t := by unfold kOf nr; rw [e_nrW h]
theorem e_bS (t : Nat) : bS c t = bS c0 t := by unfold bS; rw [e_kOf h, e_perW h]
theorem e_bE (t : Nat) : bE c t = bE c0 t := by unfold bE; rw [e_kOf h, e_perW h, e_nbW h]
theorem e_bL (t : Nat) : bL c t = bL c0 t := by unfold bL; rw [e_bS h, e_bE h]

end

end

end X86.Pilot.ProjX
