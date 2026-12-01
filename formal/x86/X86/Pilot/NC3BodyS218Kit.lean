module

public import X86.Pilot.NC3BodyS218A

/-!
# `New_call_3`'s pack turn: the bits' facts

`bitsT_step`: the store's six words give the pack to `BitsT`; `bitsT_next`: a run's last pack is the next run's
start; `chunk_word`: a stored word from `pB`'s decided bytes (`okB`) and `chi`'s lanes at 241; `bits_apart`: the bits
apart from the stack.
-/

namespace X86.Pilot.NC3BodyS218Kit

open X86.Sym X86.Cfg X86.Pilot.NC3Walks X86.Pilot.NC3Model X86.Pilot.NC3Kit X86.Pilot.NC3Entry
open X86.Pilot.NC3Item X86.Pilot.NC3BodyModel X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyS218Defs
open X86.Pilot.NC3BodyS218Ln X86.Pilot.NC3BodyS218A X86.Pilot.Gf2Affine X86.Pilot.NC3BodyS218NF

@[expose] public section

/-- Run `t = 40 r + 5 z + x`'s bits index. -/
theorem chunkOf_t {r z x : Nat} (hz : z < 8) (hx : x < 5) : chunkOf (40 * r + 5 * z + x) = 40 * r + 8 * x + z := by
  unfold chunkOf
  omega

/-- **A pack's store** in `BitsT`. -/
theorem bitsT_step {m : MachineData} {j : Nat} {d d' : DataMem} {bp : BitVec 64} {t q : Nat}
    (h : BitsT m j d bp t q) (ht : t < 200) (hq : q < 32) (hnw : NoWrap bp 307200) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X)
    (hX : ∀ p, X p → InRange (bp + BitVec.ofNat 64 (1536 * chunkOf t + 48 * q)) 48 p ∨ ¬InRange bp 307200 p)
    (hw : ∀ k < 6, word d' (bp + BitVec.ofNat 64 (1536 * chunkOf t + 48 * q) + BitVec.ofNat 64 (8 * k)) =
      bitW m j (chunkOf t) (6 * q + k)) : BitsT m j d' bp t (q + 1) := by
  intro t' w h1 h2 h3
  have ht' : t' < 200 := by omega
  have hc := chunkOf_lt t' ht'
  have hc0 := chunkOf_lt t ht
  have hne : t' ≠ t → chunkOf t' ≠ chunkOf t := fun hn he => hn (chunkOf_inj t' ht' t ht he)
  by_cases hn : t' = t ∧ 6 * q ≤ w
  · obtain ⟨rfl, hw6⟩ := hn
    have := hw (w - 6 * q) (by omega)
    rw [← add_ofNat_add, show 1536 * chunkOf t' + 48 * q + 8 * (w - 6 * q) = 1536 * chunkOf t' + 8 * w by omega,
      show 6 * q + (w - 6 * q) = w by omega] at this
    exact this
  · rw [hf.word fun b hb hx => ?_]
    · exact h t' w h1 h2 (by omega)
    unfold NoWrap at hnw
    rcases hX _ hx with hi | hi
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hi
      by_cases htt : t' = t
      · subst htt
        omega
      · have := hne htt
        rcases Nat.lt_or_gt_of_ne this with c1 | c1 <;> omega
    · exact hi (in_word hnw (by omega) hb)

/-- A run's last pack is the next run's start. -/
theorem bitsT_next {m : MachineData} {j : Nat} {d : DataMem} {bp : BitVec 64} {t : Nat} (h : BitsT m j d bp t 32) :
    BitsT m j d bp (t + 1) 0 :=
  fun t' w h1 h2 h3 => h t' w (by omega) h2 (by omega)

/-- **A stored word**: bit `b` of word `k` is bit `8 k + b / 8` of `chi`'s lane `b % 8`, its transpose's. -/
theorem chunk_word [Labels] {m : MachineData} {j r z x q : Nat} (hz : z < 8) (hx : x < 5)
    {d1 : MachineData} {R : List (BitVec 64 × Nat)} {cA : BitVec 64} (hR : R[2]? = some (cA, 48))
    {S : SState} {d2 : MachineData} (hm : Match (Env.ofMachine d1 R (fun _ => 0) 0) S d2)
    (hwf : (Env.ofMachine d1 R (fun _ => 0) 0).WF) (hrg : S.regions[2]? = some 48) (hb : okB S 0 48 = true)
    (hchi : ∀ l < 8, (d1.zmms.get512 (if l < 4 then .mm0 else .mm1)).extractLsb' (64 * (l % 4)) 64 =
      chiL m j r z x q l)
    (hmap : Mapped d2.dmem cA 48) {k : Nat} (hk : k < 6) :
    word d2.dmem (cA + BitVec.ofNat 64 (8 * k)) = bitW m j (chunkOf (40 * r + 5 * z + x)) (6 * q + k) := by
  have hb0 : Env.base (Env.ofMachine d1 R (fun _ => 0) 0) 2 = cA := Env.base_eq hR
  have hmw : Mapped d2.dmem (cA + BitVec.ofNat 64 (8 * k)) 8 := fun i hi => by
    rw [← add_ofNat_add]; exact hmap _ (by omega)
  apply BitVec.eq_of_getLsbD_eq
  intro b hb64
  rw [EmbedRun.word_bit hmw hb64, ← add_ofNat_add, ← hb0]
  have hok : ∀ t < 8, symBitR 30 (loadSym S.mem 2 (8 * k + b / 8) 1) t =
      some ⟨false, [.vreg (if t < 4 then .mm0 else .mm1) (64 * (t % 4) + (8 * k + b / 8))]⟩ := by
    intro t ht
    have h1 := List.all_eq_true.mp hb (8 * k + b / 8) (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 t (List.mem_range.mpr ht)
    rw [beq_iff_eq, Nat.zero_add] at h2
    exact h2
  rw [region_vbits hm hwf hrg (by omega) hok (b % 8) (Nat.mod_lt _ (by decide))]
  show (d1.zmms.get512 _).getLsbD _ = _
  rw [← lane_getLsbD _ _ _ (by omega), hchi _ (Nat.mod_lt _ (by decide)), bitW, tw_bit _ _ (by omega),
    chunkOf_t hz hx, show (6 * q + k) / 6 = q by omega, show (6 * q + k) % 6 = k by omega,
    show (40 * r + 8 * x + z) / 40 = r by omega, show (40 * r + 8 * x + z) % 8 = z by omega,
    show (40 * r + 8 * x + z) % 40 / 8 = x by omega]

variable [AllocModel] [XHostV]

/-- **The bits apart from the stack**. -/
theorem bits_apart {c : Cf} {m : MachineData} (hpre : Pre m) {i j : Nat} {d0 : DataMem} {sp bp : BitVec 64}
    {st : MachineState} (hB : Bk c m i j d0 sp bp st) : Apart bp 307200 (T0 m) (KN + 8) :=
  fresh_apart hB.bnb.fresh hB.bnb.nw (hpre.kMap.of_kept hB.it.k0) (by decide) (by unfold KN; omega)

end

end X86.Pilot.NC3BodyS218Kit
