module

public import X86.Pilot.DRdS139d
import all X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round
public meta import X86.Sym

/-!
# `round`: the sample's tail and `messages.reserve(2)` (139 to 154)

After `keccak_f` the challenge is the permuted lanes 0 and 1 (R13 and the frame's 24), the rate and the pending count
are zeroed (the state sampled, `smp_eq`), then `messages.reserve(2)` (`rs1_pre`, `rs1_post`).
-/

namespace X86.Pilot.DRd.F1

open X86 X86.Sym X86.Cfg X86.Model X86.Model.Keccak X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round

@[expose] public section

theorem loP (a b : BitVec 64) : ADModel.lo (pair a b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ADModel.lo, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem hiP (a b : BitVec 64) : ADModel.hi (pair a b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ADModel.hi, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

section
variable [XHost] [AllocModel] {K : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
theorem gr_obs (f : Fs) (x : V) : (obs f x).ground = f.ground := by unfold obs ADModel.fsAbsorb; split <;> rfl

/-- **The sample**: no challenge held, the permuted state with the rate zeroed and its lanes 0, 1. -/
theorem smp_eq (hpre : Pre K m) :
    smp m = (⟨zeroRate (keccakF1600 (fs2 m).state), none, 0⟩,
      pair (lane (keccakF1600 (fs2 m).state) 1).toBitVec (lane (keccakF1600 (fs2 m).state) 0).toBitVec) := by
  have hg : (fs2 m).ground = none := by unfold fs2; rw [gr_obs, gr_obs]; exact hpre.rd.ground
  have key : ∀ f : Fs, f.ground = none → sampleV f = (⟨zeroRate (keccakF1600 f.state), none, 0⟩,
      pair (lane (keccakF1600 f.state) 1).toBitVec (lane (keccakF1600 f.state) 0).toBitVec) := by
    rintro ⟨s, g, p⟩ hg
    simp only at hg
    subst hg
    simp only [sampleV, SampleVecModel.sample]
  exact key _ hg

omit [XHost] [AllocModel] in
/-- The words the walk leaves in the state: lanes and the count. -/
theorem lanes_zero {d d0 : DataMem} {p : BitVec 64} {S : KeccakState} (hz : ∀ j < 16, word d (p + BitVec.ofNat 64
    (24 + 8 * j)) = 0) (hk : ∀ j < 25, 16 ≤ j → word d (p + BitVec.ofNat 64 (24 + 8 * j)) =
      word d0 (p + BitVec.ofNat 64 (24 + 8 * j)))
    (hl : ∀ j < 25, word d0 (p + BitVec.ofNat 64 (24 + 8 * j)) = (lane S j).toBitVec) :
    ∀ j < 25, word d (p + BitVec.ofNat 64 (24 + 8 * j)) = (lane (zeroRate S) j).toBitVec := by
  intro j hj
  rw [lane_zeroRate S hj]
  by_cases h16 : j < 16
  · simp only [h16, ↓reduceIte]; rw [hz j h16]; rfl
  · simp only [h16, ↓reduceIte]; rw [hk j hj (by omega), hl j hj]

end

end

end X86.Pilot.DRd.F1

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Model.Keccak X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRdWalks X86.Code.F.Deferred_round
open X86.Pilot.DRd.F1

@[expose] public section

section
variable [XHost] [AllocModel] {K : Nat}

/-- **139 to 154**: the challenge's words, the rate and count zeroed, `messages.reserve(2)`. -/
theorem s139 {k : Nat} (hp : Placed code k) (hcl : Calls) : S139 k K := by
  intro m st hpre hA
  have hG : HdrG K := fun m h => h.hG
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨s0, w0, r0, sw, rs, rw⟩ := p1_geo hpre
  obtain ⟨hBm, hBn⟩ := frameB hpre
  have hk := hA.cf.kept
  have hBm' := hBm.of_kept hk
  have hSm : Mapped st.data.dmem (selfOf m) 232 := hpre.rd.sMap.of_kept hk
  unfold NoWrap at hBn
  let E := Env.ofMachine st.data [(B m, 160), (selfOf m, 232)] (fun _ => 0) (Host.addrOf (k + 154)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E DRdWalks.S139 st.data := by
    have h0 : Match E (init [160, 232] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign ?_).withAlias ?_
    · rw [Env.base_eq (b := B m) (n := 160) rfl]
      have := hpre.rd.al
      omega
    · show reg st.data .rbp = E.base 1 + BitVec.ofInt 64 0
      rw [Env.base_eq (b := selfOf m) (n := 232) rfl, hA.rbp]; simp
  ok_split w139_ok with k1 ax1 si1 di1 bp1 sp1 r13b ra1 z224 z48 z40 z32 z24 z144 z136 z128 z120 z112 z104 z96 z88
    z80 z72 z64 z56 w24b ww1 rg1
  walk_leaves hp w139 hwf hA.pc hm []
  have hfw := hm'.sameOutside_within hwf ww1
  have hX : ∀ q, (∃ p ∈ [(0, 8, 16), (0, 24, 32), (1, 24, 152), (1, 224, 232)], ∃ b sz, E.regions[p.1]? =
      some (b, sz) ∧ b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) →
      InRange (selfOf m) 232 q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 32) := by
    rintro q ⟨p, hp, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at hb
    all_goals obtain ⟨rfl, rfl⟩ := hb
    all_goals dsimp only at h1 h2
    · right; omega
    · right; omega
    · left; rw [inRange_iff (by omega)]; omega
    · left; rw [inRange_iff (by omega)]; omega
  -- The state's words after the walk.
  have hz : ∀ o, o + 8 ≤ 232 → loadSym w139.S0.mem 1 o 8 = .lit 0 →
      word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) = 0 := fun o ho e => by
    have := hm'.word hwf (r := 1) (o := o) (by rw [rg1]; rfl) rfl ho
    rw [e] at this
    exact this
  have hkeep : ∀ o, o + 8 ≤ 232 → (o + 8 ≤ 24 ∨ (152 ≤ o ∧ o + 8 ≤ 224)) →
      word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) = word st.data.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho ho' => keepW hfw (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => by
      rw [toNat_add_ofNat _ _ (by omega)]
      obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      all_goals simp only [E, Env.ofMachine_regions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at hb
      all_goals obtain ⟨rfl, rfl⟩ := hb
      all_goals dsimp only at h1 h2
      all_goals omega
  have hl0 : E.load 1 24 8 = word st.data.dmem (selfOf m + BitVec.ofNat 64 24) := load_eq rfl hSm (by decide)
  have hl1 : E.load 1 32 8 = word st.data.dmem (selfOf m + BitVec.ofNat 64 32) := load_eq rfl hSm (by decide)
  have hl40 : E.load 0 40 8 = msOf m :=
    (load_eq rfl hBm' (by decide)).trans (hA.cf.words (40, reg m .rsi) (by simp [ws]))
  have hK0 := hA.lanes 0 (by decide)
  have hK1 := hA.lanes 1 (by decide)
  have hsm := smp_eq hpre
  have hfs : fsOf st'.data.dmem (selfOf m) = (smp m).1 := by
    rw [hsm]
    refine fsOf_mk (lanes_zero (d0 := st.data.dmem) (fun j hj => ?_) (fun j hj h16 => hkeep _ (by omega)
      (by omega)) hA.lanes) ?_ (hz 224 (by decide) z224)
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨
        j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact hz _ (by decide) z24
      · exact hz _ (by decide) z32
      · exact hz _ (by decide) z40
      · exact hz _ (by decide) z48
      · exact hz _ (by decide) z56
      · exact hz _ (by decide) z64
      · exact hz _ (by decide) z72
      · exact hz _ (by decide) z80
      · exact hz _ (by decide) z88
      · exact hz _ (by decide) z96
      · exact hz _ (by decide) z104
      · exact hz _ (by decide) z112
      · exact hz _ (by decide) z120
      · exact hz _ (by decide) z128
      · exact hz _ (by decide) z136
      · exact hz _ (by decide) z144
    · have h0 := hkeep 0 (by decide) (by decide)
      rw [BitVec.add_zero] at h0
      exact SpongeModel.byte_even_of_word ((hSm.mono (by decide)).of_kept (hm'.kept hwf)) (h0.trans hA.g0)
  have hR : R1 K m st'.data := by
    refine ⟨(reg_of hm' sp1).trans (eval_ptr rfl 8), (reg_of hm' di1).trans hl40, reg_of hm' si1,
      hA.cf.keep hfw (p1_words hpre hX) hm'.df (hm'.kept hwf), p1_step hpre hA.p1 hfw hX, hfs, ?_, ?_,
      (reg_of hm' bp1).trans hl40, ⟨(reg_all hm' k1 (by simp)).trans hA.msgr.r15,
        (reg_all hm' k1 (by simp)).trans hA.msgr.rbx, (reg_all hm' k1 (by simp)).trans hA.msgr.r14,
        (reg_all hm' k1 (by simp)).trans hA.msgr.r12⟩, ?_⟩
    · rw [show reg st'.data .r13 = _ from reg_of hm' r13b]
      show E.load 1 24 8 = _
      rw [hl0, hsm, loP]
      exact hK0
    · have := hm'.word hwf (r := 0) (o := 24) (by rw [rg1]; rfl) rfl (by decide)
      rw [w24b] at this
      rw [this]
      show E.load 1 32 8 = _
      rw [hl1, hsm, hiP]
      exact hK1
    · have h0 := hkeep 0 (by decide) (by decide)
      rw [BitVec.add_zero] at h0
      exact h0.trans hA.g0
  exact call_leaf (env := E) hpc' hcl.rs (rs1_pre hG hpre hR) fun st2 hpc2 hsp2 hq =>
    .done _ (rs1_post hG hpre hR hq hpc2 hsp2)

end

end

end X86.Pilot.DRd
