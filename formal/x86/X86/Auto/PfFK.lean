module

public import X86.Auto.PfFS
public import X86.Auto.HintsVFresh

/-!
# `Keccak256_path_fold_ec9af614`: the turn's rules on the views

`HintsV.leafM`, `HintsV.freshM`: a leaf, `malloc`, as a step on the views and on the move since the entry (both
meant for X86/Auto: any loop of a function owning hints). `frameSplit`: the frame's writes in the two stack cells.
-/

namespace X86.Auto.PfF

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.ADCallees (Strm)
open X86.Pilot.MallocKit (W)
open X86.Auto.Pfx (Dg dgAt)

@[expose] public section

section
variable [AllocModel] {d d' d0 : DataMem} {own ro F Fm : List Rng} {v : BitVec 64} {hs hs0 : List Strm}

/-- **A leaf** (writes inside owned cells `I`, not the header's) on the views and the move since the entry. -/
theorem HintsV.leafM (hV : HintsV d own ro v hs) (hM : HintsMov d0 d v hs0 (base, 0) Fm hs) {I : List Nat}
    (hF : All2 (WIn own) I F) (hso : SameOutside d d' fun a => ∃ c ∈ F, In c a) (hk : Kept d d') {iH : Nat}
    (hH : own[iH]? = some (v, 24)) (hiH : iH ∉ I)
    (hFm : ∀ a, (∃ c ∈ F, In c a) → (∃ c ∈ Fm, In c a) ∨ InHints d0 v hs0 a ∨ d0.get? a = none) :
    HintsV d' own ro v hs ∧ HintsMov d0 d' v hs0 (base, 0) Fm hs ∧
      (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧ (∀ c ∈ ro, SameOn d d' c) ∧
      ∀ a, AllocModel.live d' a = AllocModel.live d a := by
  obtain ⟨hV', hc, hown, hr⟩ := hV.leafC hF hso hk hH hiH
  have hfoot := hV.sep.foot (All2.wInApp hF)
  have hl := MallocKit.live_eq hso fun i hi ⟨c, hc, h⟩ =>
    not_in_apart (hfoot c hc).1 base_nw (hfoot c hc).2 h (DispatchKit.inRange_self base_nw hi)
  have hM' := (hM.eff ⟨hso.mono fun _ h => .inl h, hk⟩ hc fun a _ => hl a).mono' (F := Fm ++ F) (F' := Fm)
    fun a ⟨c, hc', h⟩ => by
      rcases List.mem_append.mp hc' with hc' | hc'
      · exact .inl ⟨c, hc', h⟩
      · exact hFm a ⟨c, hc', h⟩
  exact ⟨hV', hM', hown, hr, hl⟩

/-- **A `malloc`** (its effect `he` inside owned cells `I`, a fresh block of `n > 0` bytes joining the owned
cells) on the views and the move since the entry. -/
theorem HintsV.freshM (hV : HintsV d own ro v hs) (hM : HintsMov d0 d v hs0 (base, 0) Fm hs) {I : List Nat}
    (he : Eff d d' F) (hF : All2 (WIn own) I F) {iH : Nat} (hH : own[iH]? = some (v, 24)) (hiH : iH ∉ I)
    {p : BitVec 64} {n : Nat} (hf : Fresh d d' p n) (hn : 0 < n) (ha : Adds d d' p n)
    (hFm : ∀ a, (∃ c ∈ F, In c a) → (∃ c ∈ Fm, In c a) ∨ InHints d0 v hs0 a ∨ d0.get? a = none) :
    HintsV d' (own ++ [(p, n)]) ro v hs ∧ HintsMov d0 d' v hs0 (base, 0) Fm hs ∧
      (∀ i c, own[i]? = some c → i ∉ I → SameOn d d' c) ∧ ∀ c ∈ ro, SameOn d d' c := by
  obtain ⟨hV', hc, -, -⟩ := hV.leaf he hF hH hiH fun q hq => ha.keep q fun e => hq (by rw [e]; exact ha.was)
  obtain ⟨hV1, hown, hr⟩ := hV.fresh he hF hH hiH hf ha
  exact ⟨hV1, (hM.eff he hc (live_of_adds hf hn ha)).mono' (F := Fm ++ F) (F' := Fm) fun a ⟨c, hc', h⟩ => by
    rcases List.mem_append.mp hc' with hc' | hc'
    · exact .inl ⟨c, hc', h⟩
    · exact hFm a ⟨c, hc', h⟩, hown, hr⟩

omit [AllocModel] in
/-- A cell kept through two changes. -/
theorem SameOn.trans' {d1 d2 d3 : DataMem} {c : Rng} (h1 : SameOn d1 d2 c) (h2 : SameOn d2 d3 c) : SameOn d1 d3 c :=
  fun a ha => (h2 a ha).trans (h1 a ha)

end

section
variable [XHostV] [AllocModel] {hs : List Strm} {m : MachineData}

/-- The callees' window's end: the frame's first 16 bytes. -/
def fw0 (m : MachineData) : Rng := (rspOf m - BitVec.ofNat 64 232, 16)

/-- The frame above the return slot. -/
def fw1 (m : MachineData) : Rng := (rspOf m - BitVec.ofNat 64 216, 216)

theorem fw0_wi (hp : PreV hs m) : Wi (fw0 m) (wnd m) := by
  have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
  have hW : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
  have e1 := toNat_below (x := rspOf m) (c := 232) (by omega_only [h'])
  show (W FR m).toNat ≤ (rspOf m - BitVec.ofNat 64 232).toNat ∧
    (rspOf m - BitVec.ofNat 64 232).toNat + 16 ≤ (W FR m).toNat + (stack + 1096)
  omega_only [h', hW, e1]

omit [XHostV] [AllocModel] in
theorem fw1_wi : Wi (fw1 m) (frm m) := by
  unfold fw1 frm
  exact ⟨Nat.le_refl _, by dsimp only; omega⟩

theorem fwAll (hp : PreV hs m) : All2 (WIn (ownS m)) [0, 1] [fw0 m, fw1 m] :=
  .cons ⟨_, rfl, fw0_wi hp⟩ (.cons ⟨_, rfl, fw1_wi⟩ .nil)

/-- A byte of the frame below the return address is in one of the two pieces. -/
theorem fb_in (hp : PreV hs m) {a : BitVec 64} (hin : In (rspOf m - BitVec.ofNat 64 232, 232) a) :
    In (fw0 m) a ∨ In (fw1 m) a := by
  have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
  have n1 : NoWrap (rspOf m - BitVec.ofNat 64 232) 232 := by
    unfold NoWrap; rw [toNat_below (by omega_only [h'])]; omega_only [h']
  have n2 : NoWrap (rspOf m - BitVec.ofNat 64 232) 16 := by
    unfold NoWrap; rw [toNat_below (by omega_only [h'])]; omega_only [h']
  have n3 : NoWrap (rspOf m - BitVec.ofNat 64 216) 216 := by
    unfold NoWrap; rw [toNat_below (by omega_only [h'])]; omega_only [h']
  have e1 := toNat_below (x := rspOf m) (c := 232) (by omega_only [h'])
  have e2 := toNat_below (x := rspOf m) (c := 216) (by omega_only [h'])
  have hin : InRange (rspOf m - BitVec.ofNat 64 232) 232 a := hin
  rw [inRange_iff n1] at hin
  by_cases hlt : a.toNat < (rspOf m - BitVec.ofNat 64 232).toNat + 16
  · left
    show InRange (rspOf m - BitVec.ofNat 64 232) 16 a
    rw [inRange_iff n2]
    omega_only [hin, hlt]
  · right
    show InRange (rspOf m - BitVec.ofNat 64 216) 216 a
    rw [inRange_iff n3]
    omega_only [hin, hlt, e1, e2, h']

/-- The frame's writes below the return address in the two stack cells. -/
theorem frameSplit (hp : PreV hs m) {d d' : DataMem}
    (h : SameOutside d d' fun a => ∃ c ∈ [(rspOf m - BitVec.ofNat 64 232, 232)], In c a) :
    SameOutside d d' fun a => ∃ c ∈ [fw0 m, fw1 m], In c a := by
  intro a ha
  refine h a fun ⟨c, hc, hin⟩ => ha ?_
  rw [List.mem_singleton] at hc
  subst hc
  rcases fb_in hp hin with h | h
  · exact ⟨fw0 m, by simp, h⟩
  · exact ⟨fw1 m, by simp, h⟩

/-- `frameSplit` with other written cells besides the frame. -/
theorem frameSplitT (hp : PreV hs m) {T : List Rng} {d d' : DataMem}
    (h : SameOutside d d' fun a => ∃ c ∈ (rspOf m - BitVec.ofNat 64 232, 232) :: T, In c a) :
    SameOutside d d' fun a => ∃ c ∈ fw0 m :: fw1 m :: T, In c a := by
  intro a ha
  refine h a fun ⟨c, hc, hin⟩ => ha ?_
  rcases List.mem_cons.mp hc with rfl | hc
  · rcases fb_in hp hin with h | h
    · exact ⟨fw0 m, by simp, h⟩
    · exact ⟨fw1 m, by simp, h⟩
  · exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc), hin⟩

theorem wndFm (hp : PreV hs m) {c : Rng} (h : Wi c (wnd m)) : ∀ a, In c a → ∃ c' ∈ Fw m, In c' a := by
  have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
  intro a ha
  have hn := hp.hv.sep.nw (W FR m, stack + FR + 8) (by simp [own])
  refine ⟨(W FR m, stack + FR), by simp [Fw], in_wi ?_ ?_ ha⟩
  · obtain ⟨h1, h2⟩ := h
    have h1' : (W FR m).toNat ≤ c.1.toNat := h1
    have h2' : c.1.toNat + c.2 ≤ (W FR m).toNat + (stack + 1096) := h2
    exact ⟨h1', by show c.1.toNat + c.2 ≤ (W FR m).toNat + (stack + 1312); omega_only [h2']⟩
  · have hn' : (W FR m).toNat + (stack + 1312 + 8) ≤ 2 ^ 64 := hn
    show (W FR m).toNat + (stack + 1312) ≤ 2 ^ 64
    omega_only [hn']

theorem winWi (hp : PreV hs m) {d : MachineData} (hr : rspOf d = rspOf m - BitVec.ofNat 64 232 + BitVec.ofNat 64 8) :
    Wi (rspOf d - BitVec.ofNat 64 stack, stack) (wnd m) := by
  have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
  have hW : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
  have e1 : (rspOf d).toNat = (rspOf m).toNat - 232 + 8 := by
    rw [hr]; exact toNat_below_add (by omega_only [h']) (by omega)
  have e2 := toNat_below (x := rspOf d) (c := stack) (by omega_only [e1, h'])
  show (W FR m).toNat ≤ (rspOf d - BitVec.ofNat 64 stack).toNat ∧
    (rspOf d - BitVec.ofNat 64 stack).toNat + stack ≤ (W FR m).toNat + (stack + 1096)
  omega_only [e1, e2, hW, h']

theorem fwFm (hp : PreV hs m) : ∀ a, (∃ c ∈ [fw0 m, fw1 m], In c a) → ∃ c ∈ Fw m, In c a := by
  have h' : stack + 1312 ≤ (rspOf m).toNat := hp.sp
  intro a ⟨c, hc, ha⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · exact wndFm hp (fw0_wi hp) a ha
  · rw [List.mem_singleton.mp hc] at ha
    have hn := hp.hv.sep.nw (W FR m, stack + FR + 8) (by simp [own])
    refine ⟨(W FR m, stack + FR), by simp [Fw], in_wi ?_ ?_ ha⟩
    · have hW : (W FR m).toNat = (rspOf m).toNat - (stack + 1312) := toNat_below h'
      have e := toNat_below (x := rspOf m) (c := 216) (by omega_only [h'])
      show (W FR m).toNat ≤ (rspOf m - BitVec.ofNat 64 216).toNat ∧
        (rspOf m - BitVec.ofNat 64 216).toNat + 216 ≤ (W FR m).toNat + (stack + 1312)
      omega_only [hW, e, h']
    · have hn' : (W FR m).toNat + (stack + 1312 + 8) ≤ 2 ^ 64 := hn
      show (W FR m).toNat + (stack + 1312) ≤ 2 ^ 64
      omega_only [hn']

/-- The cells the loop keeps through a step that writes only inside owned cells `I` (the stack, the leaf's block, the
header). -/
theorem Kp.mono {d d' : DataMem} {I : List Nat} (hK : Kp m d) (hown : ∀ i c, (ownS m)[i]? = some c → i ∉ I →
    SameOn d d' c) (hro : ∀ c ∈ ro m, SameOn d d' c) (hI : ∀ i ∈ I, i ≤ 2 ∨ i = 4) : Kp m d' := by
  obtain ⟨k1, k2, k3⟩ := hK
  refine ⟨SameOn.trans' k1 (hown 3 (outOf m, 16) rfl (fun h => by have := hI 3 h; omega)), fun i c hc hi => ?_,
    fun c hc => SameOn.trans' (k3 c hc) (hro c hc)⟩
  exact SameOn.trans' (k2 i c hc hi) (hown (i + 1) c (by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simpa [ownS] using hc) fun h => by have := hI _ h; omega)

end

section
variable [AllocModel]

/-- **`malloc`'s success as an effect** on the window below the call's RSP: its fresh block is bytes that were not
data memory. -/
theorem mallocEff {m m' : MachineData} (hq : Success MallocPost m m') :
    Fresh m.dmem m'.dmem (reg m' .rax) (reg m .rdi).toNat ∧ Adds m.dmem m'.dmem (reg m' .rax) (reg m .rdi).toNat ∧
      Eff m.dmem m'.dmem [(rspOf m - BitVec.ofNat 64 stack, stack)] := by
  obtain ⟨hfr, -, had, hfa⟩ := hq.1.2.1 hq.2
  refine ⟨hfr, had, fun a ha => ?_, hq.1.2.2.2.1⟩
  have hfa' : SameOutside m.dmem m'.dmem fun q => InRange (reg m' .rax) (reg m .rdi).toNat q ∨
      InRange base size q ∨ InRange (win m) stack q := hfa
  refine hfa' a fun h => ha ?_
  rcases h with h | h | h
  · obtain ⟨i, hi, rfl⟩ := in_off_eq (show In (reg m' .rax, (reg m .rdi).toNat) a from h)
    exact .inr (.inr (hfr.2.1 i hi))
  · exact .inr (.inl h)
  · exact .inl ⟨_, List.mem_singleton_self _, h⟩

end

end

end X86.Auto.PfF
