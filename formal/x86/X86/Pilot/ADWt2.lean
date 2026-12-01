module

public import X86.Pilot.ADWt1

/-!
# `aggregate_deferred_claims`'s weights: the low weight a claim reads, after `eq_table_serial` (`A485`)
-/

namespace X86.Pilot.ADWt

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- The weights' loop's frame words (`C5.ws`). -/
def ws5 (m : MachineData) (d : DataMem) : List (Nat × BitVec 64) :=
  (0, ptrAt d (fa m 80)) :: (8, BitVec.ofNat 64 (lenAt d (fa m 80))) :: (16, ptrAt d (fa m 104)) ::
    (24, BitVec.ofNat 64 (lenAt d (fa m 128))) :: (32, ptrAt d (fa m 208)) :: (160, BitVec.ofNat 64 (vars m)) :: wsU m

omit [XHostV] [AllocModel] in
theorem ws5_le {d : DataMem} {p : Nat × BitVec 64} (hp : p ∈ ws5 m d) : p.1 ≤ 168 ∧ (p.1 + 8 ≤ 256) := by
  simp only [ws5, wsU, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The low weights left by the low rounds: one per claim. -/
theorem lw10_len (hpre : Pre K Kc m) (n : Nat) : (rlo gS (inOf m) n 10).2.2.2.2.length = nc m := by
  obtain ⟨-, -, -, h4⟩ := ADHigh.rounds_len gS 10 (gl (inOf m) n).1 (inOf m).sums (lowW gS (inOf m) (gl (inOf m) n).2)
  show (roundsM gS 10 _ _ _).2.2.2.2.length = _
  rw [h4]
  have : (lowW gS (inOf m) (gl (inOf m) n).2).length = 1024 * nc m := by
    simp only [lowW, List.length_map, List.length_range]
    rw [inOf_sums, vecV_len, hpre.s1024]
  rw [this]
  omega

/-- **After `eq_table_serial`** (485) at claim `i`: the table of the point's high coordinates at frame offset 256, its
block the extra block; R15 and R14 the claim's low weight's limbs. -/
structure A485 (k K : Nat) (m : MachineData) (n i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 485)
  bd : Body K m st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  lt : i < nc m
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (40 * i)
  r12 : st.data.regs.get64 .r12 = ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (8 + 16 * i)
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (40 * nc m)
  pv : pair (st.data.regs.get64 .r15) (st.data.regs.get64 .r14) = (rlo gS (inOf m) n 10).2.2.2.2.getD i 0
  ws : WordsAt st.data.dmem (G m) (ws5 m st.data.dmem)
  fs : FsAt m st.data.dmem (rlo gS (inOf m) n 10).2.2.1
  hp : Heap K m st.data.dmem (hs5 m) [blkR st.data.dmem (fa m 256) 16]
  ms : vecV st.data.dmem (fa m 232) = ofW (BitVec.ofNat 64 n) :: (rlo gS (inOf m) n 10).1
  cs : vecV st.data.dmem (fa m 56) = (rlo gS (inOf m) n 10).2.1
  lo : Lo m n st.data.dmem
  rw : vecV st.data.dmem (fa m 128) = rows0 gS (inOf m) n
  wt : vecV st.data.dmem (fa m 80) = wtsTo gS (inOf m) (rlo gS (inOf m) n 10).2.2.2.2 i
  ev : VecAt st.data.dmem (fa m 256) 16
  el : lenAt st.data.dmem (fa m 256) = 2 ^ (vars m - 10)
  evv : vecV st.data.dmem (fa m 256) = eqT gS (((inOf m).pt i).drop 10)

/-- **A vector's elements `[o, o + n)`**: data memory, not wrapping, outside the window and the stack arguments, each
byte `sums`' entry block's or not data memory at the entry. -/
theorem el_part (hpre : Pre K Kc m) {d : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d hs ex) {v : BitVec 64} (hv : v ∈ hs) {o n : Nat} (hn : 0 < n)
    (hon : o + n ≤ 16 * lenAt d v) :
    Mapped d (ptrAt d v + BitVec.ofNat 64 o) n ∧ NoWrap (ptrAt d v + BitVec.ofNat 64 o) n ∧
      (ptrAt d v + BitVec.ofNat 64 o).toNat = (ptrAt d v).toNat + o ∧
      ((ptrAt d v).toNat + o + n ≤ (W K m).toNat ∨ (rspOf m).toNat + 24 ≤ (ptrAt d v).toNat) ∧
      ∀ j < n, InAny [sBlk m] (ptrAt d v + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
        m.dmem.get? (ptrAt d v + BitVec.ofNat 64 o + BitVec.ofNat 64 j) = none := by
  obtain ⟨h1, h2, h3, hw, -, -, -, h8⟩ := geo hpre
  have hV := hH.vec v hv
  have hle := hV.le
  have hc : capAt d v ≠ 0 := by omega
  obtain ⟨-, -, hM, hN, -, -⟩ := hV.own hc
  have eb : blkR d v 16 = (ptrAt d v, capAt d v * 16) := by unfold blkR blkAt; rw [ite_eq_right hc]
  have aW := heap_fix hH hv (r := (W K m, stack + K + 8)) (by simp [fixL])
  have aA := heap_fix hH hv (r := (rspOf m + 8#64, 16)) (by simp [fixL])
  rw [eb] at aW aA
  have aW' := aW (by dsimp only; omega) (by show stack + K + 8 ≠ 0; omega)
  have aA' := aA (by dsimp only; omega) (by simp)
  dsimp only at aW' aA'
  unfold Apart at aW' aA'
  have hN' := hN
  unfold NoWrap at hN'
  have e : (ptrAt d v + BitVec.ofNat 64 o).toNat = (ptrAt d v).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hnew := hH.new _ (List.mem_append_left _ (List.mem_map_of_mem hv))
  rw [eb] at hnew
  refine ⟨fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hM _ (by omega), by unfold NoWrap; omega,
    e, by omega, fun j hj => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  by_cases hs : InRange (sBlk m).1 (sBlk m).2 (ptrAt d v + BitVec.ofNat 64 (o + j))
  · exact .inl ⟨sBlk m, List.mem_singleton_self _, hs⟩
  · exact .inr (hnew (o + j) (by dsimp only; omega) hs)

/-- **A range whose bytes are `sums`' entry block's or not data memory at the entry is apart from a read-only part.**
-/
theorem nb_ro (hpre : Pre K Kc m) {p : BitVec 64} {n : Nat}
    (hb : ∀ j < n, InAny [sBlk m] (p + BitVec.ofNat 64 j) ∨ m.dmem.get? (p + BitVec.ofNat 64 j) = none)
    (hnw : NoWrap p n) {r : BitVec 64 × Nat} (hr : r ∈ roL m) {b : BitVec 64} {c : Nat}
    (h1 : r.1.toNat ≤ b.toNat) (h2 : b.toNat + c ≤ r.1.toNat + r.2) : n ≠ 0 → c ≠ 0 → Apart p n b c := by
  have hrM := (hpre.roMap r hr).1
  have hrN := (hpre.roMap r hr).2
  unfold NoWrap at hrN
  have e : ∀ j, j < c → b + BitVec.ofNat 64 j = r.1 + BitVec.ofNat 64 (b.toNat - r.1.toNat + j) := fun j hj => by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    omega
  refine ADHigh.apart_newb (d := m.dmem) (Bs := [sBlk m]) (n := (p, n)) (o := (b, c)) hb hnw
    (by unfold NoWrap; dsimp only; omega) (fun j hj => by rw [e j hj]; exact hrM _ (by omega)) (fun s hs hs0 hc0 => ?_)
    (fun s hs => by rw [List.mem_singleton] at hs; subst hs; exact wr_nw hpre (sBlk m) (by simp [wrL]))
  rw [List.mem_singleton] at hs
  subst hs
  have a := hpre.roSep r hr (sBlk m) (by simp [wrL]) (by omega) hs0
  unfold Apart at a ⊢
  dsimp only at a ⊢
  omega

end

end

end X86.Pilot.ADWt
