module

public import X86.Pilot.PairValuesChunk2

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): a chunk's step (93 to 93 or 135)

`s93`: chunk `kq`'s walk (`w93a` to `w93d`, the counter a literal): the next chunk's `transpose_bytes` (`chunk_tb`),
or past the last the first half's `map_sums` (`chunk_ms`), its two slice checks' traps refuted from
`rows.len >= 2 BITS`.
-/

namespace X86.Pilot.PairValuesChunkStep

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesStore X86.Pilot.PairValuesEntryDefs
open X86.Pilot.PairValuesChunk X86.Pilot.PairValuesChunk2

@[expose] public section

variable [XHost]

theorem s93 {k : Nat} (hp : Placed code k)
    (htb : Spec (Labels.label MapSums.tbL) TransposeBytes.Pre TransposeBytes.Post)
    (hms : Spec (Labels.label msL) MapSums.Pre MapSums.Post) : S93 k := by
  intro m hpre jj kq st hB
  have hb := hB.base
  have wr := hB.wr
  have hk := hb.fix.kept
  have hw := wr.ww.ww
  have hR := (hpre.wr hw.1 hw.2.1 hw.2.2).rows
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  have hq := hB.klt
  have hwf : ∀ ret, (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) ret).WF := fun _ =>
    Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  have mk : ∀ ret, Match (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) ret) (S93 kq) st.data := by
    intro ret
    obtain ⟨hr0, hal⟩ := match0 (R := [(F0 m, 5664)]) (ret := ret) hpre hb.rsp rfl
    have e15 : (Sym.ptr 0 (1544 + 16 * kq)).eval (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) ret) =
        FB m + BitVec.ofNat 64 (1512 + 16 * kq) := by
      rw [show ((1544 + 16 * kq : Int)) = ((1544 + 16 * kq : Nat) : Int) by omega, eval_ptr rfl, ← f0_ptr,
        show 32 + (1512 + 16 * kq) = 1544 + 16 * kq by omega]
    have hm0 : Match (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) ret) (init [5664] [(.rbx, .ptr 0 480),
        (.rsp, .ptr 0 32), (.r13, .lit (1024 * kq)), (.r15, .ptr 0 (1544 + 16 * kq))]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨wr.rbx.trans ((f0_ptr m 448).symm.trans (eval_ptr rfl 480).symm), hr0, hB.r13,
        hB.r15.trans e15.symm, trivial⟩ trivial trivial trivial
    exact hm0.withAlign hal
  have h64 : ∀ ret, (Sym.load 0 64 8).eval (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) ret) =
      m.regs.get64 .r9 := fun _ => (ld0 rfl m0 (o := 32) (by decide)).trans hb.c32
  have h12 : ∀ ret, (Sym.reg .r12).eval (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) ret) =
      BitVec.ofNat 64 (64 * jj) := fun _ => wr.r12
  have hj := wr.lt
  have hjn : (BitVec.ofNat 64 (64 * jj)).toNat = 64 * jj := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 64 * jj < 2 ^ 64 by omega)]
  unfold rowsN at hR
  obtain rfl | rfl | rfl | rfl : kq = 0 ∨ kq = 1 ∨ kq = 2 ∨ kq = 3 := by omega
  · exact walk_then hp w93a (hwf _) (by walk_ret) hB.pc (mk (Host.addrOf (k + 93)).toBitVec)
      ⟨fun st' ⟨hm', _, hpc'⟩ => Eventually.mono (chunk_tb htb hpre (by decide) hB hm' (hwf _) hpc' w93a_ok)
        fun _ h => .inl h,
        trivial⟩
  · exact walk_then hp w93b (hwf _) (by walk_ret) hB.pc (mk (Host.addrOf (k + 93)).toBitVec)
      ⟨fun st' ⟨hm', _, hpc'⟩ => Eventually.mono (chunk_tb htb hpre (by decide) hB hm' (hwf _) hpc' w93b_ok)
        fun _ h => .inl h,
        trivial⟩
  · exact walk_then hp w93c (hwf _) (by walk_ret) hB.pc (mk (Host.addrOf (k + 93)).toBitVec)
      ⟨fun st' ⟨hm', _, hpc'⟩ => Eventually.mono (chunk_tb htb hpre (by decide) hB hm' (hwf _) hpc' w93c_ok)
        fun _ h => .inl h,
        trivial⟩
  · refine walk_then hp w93d (hwf _) (by walk_ret) hB.pc (mk (Host.addrOf (k + 135)).toBitVec)
      ⟨fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨_, hc, _⟩ => ?_,
        fun st' ⟨hm', _, hpc'⟩ => Eventually.mono (chunk_ms hms hpre hB hm' (hwf _) hpc') fun _ h => .inr h,
        trivial⟩
    · exfalso
      have h := hc.1
      dsimp only at h
      rw [ult_eval, h64, h12, hjn] at h
      simp only [decide_eq_true_eq] at h
      omega
    · exfalso
      have h1 := le63_of (by have h := hc.1; dsimp only at h; exact h)
      have h2 := hc.2.1
      dsimp only at h2
      rw [ult_eval, h64, h12, hjn] at h2
      simp only [decide_eq_false_iff_not, Nat.not_lt] at h2
      rw [sub_eval, h64, h12, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hjn]; omega)), hjn] at h1
      omega

end

end X86.Pilot.PairValuesChunkStep
