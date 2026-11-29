module

public import X86.Pilot.EmbedRunLoop
public import X86.Pilot.EmbedRunTurns0
public import X86.Pilot.EmbedRunTurns1
public import X86.Pilot.EmbedRunTurns2
public import X86.Pilot.EmbedRunTurns3

/-!
# Pilot: `stable_keccak_gkr::kernels::embed_run`

`embed_run(block, j, out)` (`crates/stable_prover/keccak_gkr/src/kernels.rs`): the eight positions from `j`
transposed (`transpose_words`), then `out[4 q..4 q + 4] = map_fields(&EMBEDDING, words[q])` for each `q`. The binary
copies the positions into its frame (`memcpy`), transposes them there, copies the transposed words (`memcpy`), and runs
eight turns of `map_fields`, each a byte kernel (nibble lookups into `EMBEDDING`'s tables, blends, byte shuffles,
unpacks) decided byte by byte against the Rust's lookups (`EmbedRunTurns*`, `out_words`). The frame is aligned down to
32 bytes after the pushes; the contract and its precondition are in `EmbedRunFrame`.
-/

namespace X86.Pilot.EmbedRun

open X86.Sym X86.Code.F.Kernels_embed_run X86.Pilot.VecBytes X86.Pilot.EmbedRunModel X86.Pilot.EmbedRunWalks

@[expose] public section

/-- Every turn's output bytes, against the model. -/
theorem outs : ∀ c < 8, ∀ j < 4, outOk c (64 * j) = true := by
  intro c hc j hj
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact out_0_0
  · exact out_0_64
  · exact out_0_128
  · exact out_0_192
  · exact out_1_0
  · exact out_1_64
  · exact out_1_128
  · exact out_1_192
  · exact out_2_0
  · exact out_2_64
  · exact out_2_128
  · exact out_2_192
  · exact out_3_0
  · exact out_3_64
  · exact out_3_128
  · exact out_3_192
  · exact out_4_0
  · exact out_4_64
  · exact out_4_128
  · exact out_4_192
  · exact out_5_0
  · exact out_5_64
  · exact out_5_128
  · exact out_5_192
  · exact out_6_0
  · exact out_6_64
  · exact out_6_128
  · exact out_6_192
  · exact out_7_0
  · exact out_7_64
  · exact out_7_128
  · exact out_7_192

section
variable [Host]

/-- A turn's output bytes' bits, from the decisions. -/
theorem bits_of {m d : MachineData} {lf : Leaf} {c : Nat} (hc : c < 8) (hlf : wT c = some [lf]) {d' : MachineData}
    (hm : Match (EC m d) lf.S d') (hwf : (EC m d).WF) (hr : lf.S.regions = sizesC) :
    ∀ x < 256, ∀ t < 8, (VecBytes.memByte d'.dmem (outA m + BitVec.ofNat 64 (256 * c + x))).getLsbD t =
      (mNF c x t).eval (EC m d) := by
  intro x hx t ht
  have ho := outs c hc (x / 64) (by omega)
  unfold outOk at ho
  rw [hlf] at ho
  dsimp only at ho
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp ho (x % 64) (List.mem_range.mpr (by omega))) t
    (List.mem_range.mpr ht)
  rw [show 256 * c + 64 * (x / 64) + x % 64 = 256 * c + x by omega, show 64 * (x / 64) + x % 64 = x by omega] at h1
  split at h1
  · rename_i n hn
    exact (region_bitF hm hwf (r := 1) (by rw [hr]; rfl) (by omega) hn ht).trans (NF.equiv_ok _ h1)
  · cases h1

/-- A turn's frame: the frame's scratch and its output. -/
theorem turn_frame {m d d' : MachineData} {c : Nat} {S : SState} (hm : Match (EC m d) S d') (hwf : (EC m d).WF)
    (hww : writesWithin S (limT c) = true) :
    SameOutside d.dmem d'.dmem (fun a => ((Fb m).toNat + 96 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + 416) ∨
      ((Fb m).toNat + 672 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + 928) ∨
      ((outA m).toNat + 256 * c ≤ a.toNat ∧ a.toNat < (outA m).toNat + 256 * c + 256)) :=
  (hm.sameOutside_within hwf hww).mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => by
    simp only [limT, List.mem_cons, List.not_mem_nil, or_false] at hq
    change (RC m)[q.1]? = some (b, sz) at hb
    rcases hq with rfl | rfl | rfl <;> dsimp only at hb h1 h2
    · rw [rc0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inl ⟨h1, h2⟩
    · rw [rc0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (.inl ⟨h1, h2⟩)
    · rw [rc1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact .inr (.inr ⟨h1, by rw [Nat.add_assoc]; exact h2⟩)

/-- **The loop's setup**: the vector registers loaded, the head of turn 0. -/
theorem setup {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : At108 k m st) : Eventually (step1 Host.exe) (TH k m 0) st := by
  have hwf := wf_EC hpre hA.cf.kept hA.fr
  have hm : Match (EC m st.data) SC st.data := match_base hpre hA.fr ⟨hA.rsp.trans (eval_ptr rfl 64).symm,
    hA.r15.trans (eval_ptr rfl 192).symm, hA.r12.trans (eval_ptr rfl 96).symm, hA.r14.trans (eval_ptr rfl 160).symm,
    hA.rbx.trans (ptr0 rfl).symm, hA.rbp.trans (eval_ptr rfl 32).symm, trivial⟩
  ok_split wS_ok with hhead hmem
  refine walk_then hp wS hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  obtain ⟨hsp, h15, h12, h14, hbx, hbp, hax, hcx, h13, hvr, -⟩ := head_of hm' hhead
  have hsame : SameOutside st.data.dmem st'.data.dmem (fun _ => False) :=
    (hm'.sameOutside_within hwf (lim := [])
      (by show writesWithin wS.S0 [] = true; unfold writesWithin; rw [hmem]; rfl)).mono fun a ⟨q, hq, _⟩ => by
        simp at hq
  refine ⟨hpc', by decide, hsp, h15, h12, h14, hbx, hbp, hax, hcx, h13.trans hA.r13, hvr,
    hA.cf.keep hsame (fun _ _ _ _ h => h) hm'.df (hm'.kept hwf), (hA.fr.trans hsame).mono fun a h => h.elim id
      False.elim, fun n hn => ?_, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
  rw [← hA.tr n hn]
  unfold VecBytes.memByte
  rw [hsame _ id]

omit [Host] in
/-- The words the function keeps lie below its frame's top, the return address at 40. -/
theorem ws_off {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : p.1 ≤ 40 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- **A turn**: its four outputs; the next turn's head, or, after the last, the return. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {c : Nat} (st : MachineState)
    (hH : TH k m c st) : Eventually (step1 Host.exe) (fun st' => Ret m st' ∨ TH k m (c + 1) st') st := by
  obtain ⟨hsa, ht, hg, hfb, hr8⟩ := geo hpre
  have hl := hpre.kLo
  have hon := hpre.oNw
  have hok := hpre.ok
  unfold NoWrap at hon
  unfold Apart at hok
  have hc := hH.lt
  have hwf := wf_EC hpre hH.cf.kept hH.fr
  have hm := match_T hpre hH
  have htok := t_ok c hc
  unfold tOk at htok
  split at htok
  next lf hlf =>
    simp only [Bool.and_eq_true] at htok
    obtain ⟨hww, htok⟩ := htok
    -- what every leaf of the turn gives: its frame, the outputs before and its own
    have post : ∀ st' : MachineState, Match (EC m st.data) lf.S st'.data → lf.S.regions = sizesC →
        CallFrame m (SA m) (ws m) st'.data ∧ SameOutside m.dmem st'.data.dmem (Wr m) ∧
        (∀ n < 512, VecBytes.memByte st'.data.dmem (Fb m + BitVec.ofNat 64 (1184 + n)) =
          VecBytes.memByte m.dmem (slice m + BitVec.ofNat 64 (srcB n - 672))) ∧
        (∀ q < c + 1, ∀ f < 4, ∀ i < 8, word st'.data.dmem (outA m + BitVec.ofNat 64 (64 * (4 * q + f) + 8 * i)) =
          mapField (posW m i q) f) := by
      intro st' hm' hr
      have hfT := turn_frame hm' hwf hww
      have hk' : Kept m.dmem st'.data.dmem := hH.cf.kept.trans (hm'.kept hwf)
      refine ⟨hH.cf.keep hfT (fun p hp j hj h => ?_) hm'.df (hm'.kept hwf), (hH.fr.trans hfT).mono fun a h => ?_,
        fun n hn => ?_, fun q hq f hf i hi => ?_⟩
      · have := ws_off hp
        revert h
        range_omega
      · rcases h with h | h | h | h
        · exact h
        · exact wr_T hpre (by omega) (by omega)
        · exact wr_T hpre (by omega) (by omega)
        · exact wr_O hpre (by omega) (by omega)
      · rw [← hH.tr n hn]
        unfold VecBytes.memByte
        rw [hfT _ (by range_omega)]
      · rcases Nat.lt_or_ge q c with hq' | hq'
        · rw [hfT.word fun j hj => by range_omega]
          exact hH.done q hq' f hf i hi
        · obtain rfl : q = c := by omega
          exact out_words hpre rfl rfl hH.tr (hpre.oMap.of_kept hk') hc (bits_of hc hlf hm' hwf hr) f hf i hi
    split at htok
    next h7 =>
      simp only [Bool.and_eq_true, beq_iff_eq] at htok
      obtain ⟨hstop, hhead⟩ := htok
      refine walk_then hp hlf hwf ⟨show Stop.RetOk _ k lf.stop by rw [hstop]; trivial, trivial⟩ hH.pc hm
        ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inr ?_), trivial⟩
      rw [hstop] at hpc'
      obtain ⟨hsp, h15, h12, h14, hbx, hbp, hax, hcx, h13, hvr, hr⟩ := head_of hm' hhead
      obtain ⟨hcf, hfr, htr, hdone⟩ := post st' hm' hr
      exact ⟨hpc', by omega, hsp, h15, h12, h14, hbx, hbp, hax, hcx, h13.trans hH.r13, hvr, hcf, hfr, htr, hdone⟩
    next h7 =>
      obtain rfl : c = 7 := by omega
      simp only [Bool.and_eq_true, beq_iff_eq] at htok
      obtain ⟨⟨⟨hstop, hsp⟩, hpops⟩, hr⟩ := htok
      refine walk_then hp hlf hwf ⟨show Stop.RetOk _ k lf.stop by rw [hstop]; trivial, trivial⟩ hH.pc hm
        ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ (.inl ?_), trivial⟩
      rw [hstop] at hpc'
      obtain ⟨hcf, hfr, -, hdone⟩ := post st' hm' hr
      obtain ⟨hmS, -⟩ := stk hpre hH.cf.kept (b := SA m) (n := 48) (by omega) (by omega)
      refine ⟨exit_ret (rc2 m) hmS (o := 40) (by decide) (hH.cf.word_at (by simp [ws])) hpc',
        exit_rsp hm' (rc2 m) hsp ?_, hdone, hfr, exit_saved hm' (rc2 m) hmS hpops (fun p hp => ?_) (fun q hq hn => ?_),
        hcf.kept, hcf.df⟩
      · rw [SA, show BitVec.ofNat 64 48 = BitVec.ofNat 64 40 + 8#64 from rfl, ← BitVec.add_assoc, below_add]
      · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
      · have : q = .r13 := by cases q <;> simp_all [calleeSaved, pops]
        subst this
        exact hH.r13
  next => exact absurd htok Bool.false_ne_true

/-- **The contract**: placed anywhere, with `memcpy`'s contract, `embed_run` writes `out[4 q + f]` lane `i` as
`map_fields(&EMBEDDING, words[q])[f]` lane `i`, `words` the transposed positions. -/
theorem spec {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hmc hpre) fun st1 h1 => Eventually.bind (toLoop hp hmc hpre st1 h1) fun st2 h2 =>
    Eventually.bind (setup hp hpre st2 h2) fun st3 h3 => ?_
  exact Sym.loop (Q := Ret m) (fun n st => ∃ c, n = 8 - c ∧ TH k m c st)
    (fun _ st ⟨c, hn, hH⟩ => Eventually.mono (turn hp hpre st hH) fun st' h =>
      h.elim .inl fun hH' => .inr ⟨8 - (c + 1), by have := hH.lt; omega, c + 1, rfl, hH'⟩)
    ⟨0, rfl, h3⟩

end

end

end X86.Pilot.EmbedRun
