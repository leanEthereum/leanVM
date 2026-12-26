module

public import ProverAsm.Commit.X64.Merkle.CCall
public meta import ProverAsm.Commit.X64.Merkle.CCall
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `MerkleBuilder::new` from `cC1`

After `calloc` of the top level's counters: its failure (`handle_error`, 195); else the top level's slot
written, the builder stored at the result, and the return (`new`'s end). The `realloc` and `free` of the
levels' vector (220, 233) the run never reaches: the vector has exactly the levels.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverAsm.Model.Merkle ProverX64V3Clmul.Commit.MerkleBuilderNew

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

sym_walk wC1 := run code (jumpTable code) cuts cC1.i cC1.S

@[expose] public section

/-- The exit's ranges: the frame's, the result, the top level's slot. -/
def limX : List (Nat × Nat × Nat) := [(0, 0, 608), (1, 0, 328), (6, 0, 16)]

end

public section

theorem cut_eq (nl rw dw lw lanes : Nat) : (Builder.new nl rw dw lw lanes).cut = cutOf nl := rfl

theorem unitCount_eq (nl rw dw lw lanes j : Nat) :
    unitCount (Builder.new nl rw dw lw lanes) j = unitsOf nl j := by
  show (nl >>> j + 2 ^ 10 - 1) / 2 ^ 10 = (nl >>> j + 1023) / 1024
  generalize nl >>> j = x
  rfl

/-- A zero word of zero bytes. -/
theorem usize_zero {d : DataMem} {b : BitVec 64} {n w : Nat} (h : BytesAt d b (List.replicate n 0))
    (hw : 8 * w + 8 ≤ n) : UsizeAt d (b + BitVec.ofNat 64 (8 * w)) 0 := by
  refine ⟨by decide, fun i hi => ?_⟩
  have hi' : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
  rw [addr_add, h (8 * w + i) (by simp; omega)]
  simp only [List.getElem_replicate, Option.some.injEq]
  revert i
  decide

theorem lenOf_lt {kk : Nat} (h62 : kk ≤ 62) : lenOf (2 ^ kk) < 2 ^ 63 := by
  have h1 : 2 * 2 ^ kk ≤ 2 ^ 63 := by
    rw [← Nat.pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (2 * 2 ^ kk) >>> cutOf (2 ^ kk) ≤ 2 * 2 ^ kk := Nat.shiftRight_le _ _
  unfold lenOf
  omega

theorem cut_le_log {kk : Nat} : cutOf (2 ^ kk) ≤ Nat.log2 (2 ^ kk) := by
  rw [Nat.log2_two_pow]
  unfold cutOf
  split
  · rename_i h
    by_contra hc
    have : 2 ^ kk < 2 ^ 12 := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  · exact Nat.zero_le _

/-- A list `f 0, …, f (n - 1)` is pairwise `R` when each earlier one is `R` to each later one. -/
theorem pairwise_map_range {α : Type} {R : α → α → Prop} {f : Nat → α} :
    ∀ {n : Nat}, (∀ i i', i < i' → i' < n → R (f i) (f i')) → ((List.range n).map f).Pairwise R
  | 0, _ => by simp
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.pairwise_append]
    refine ⟨pairwise_map_range fun i i' hii hi' => h i i' hii (by omega), by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton, List.mem_map, List.mem_range]
    rintro _ ⟨i, hi, rfl⟩ _ rfl
    exact h i n hi (by omega)

variable [Host] {k : Nat} {rt : Runtime} {S Srt lanes : Nat} {σ0 : RtState} {m0 : MachineData}
  {nl rw dw lw : Nat}

/-- The callees' stack below the frame is in `new`'s scratch stack. -/
theorem out_scratch (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S) {a : BitVec 64}
    (h : Out Srt σ0 m0 a) : σ0.own a ∨ scratch m0 S a := by
  refine h.imp_right fun h => ?_
  obtain ⟨⟨⟨hS1, hS2, -⟩, -⟩, -⟩ := hpre
  have hx : (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)).toNat = (rspOf m0).toNat - (608 + Sc Srt) := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  have hy : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
    rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
  rw [inRange_iff (by omega), hx] at h
  unfold scratch
  rw [inRange_iff (by omega), hy]
  omega

/-- **From `cC1`**: a stop entry or `new`'s end. -/
theorem stepC1 (hp : Placed code k) (hpre : NewPre rt S σ0 nl rw dw lw m0) (hS : 608 + Sc Srt ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 608 (Out Srt σ0 m0) (Hp Srt σ0 m0) cC1 (fact rt σ0 m0 nl rw dw lw 7) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done rt S lanes nl rw dw lw σ0 m0) st := by
  obtain ⟨σr, hbase, hbox, h40, h42, hsl, hun, hcal0, hmf⟩ := hA.p
  have h0 : (cC1.envAt k g st.data).regions[0]? = some (g 17, 616) := region0_of rfl
  have h1r : (cC1.envAt k g st.data).regions[1]? = some (g 5, 328) := by
    show (cC1.regions _)[1]? = _
    rw [Cut.regions_get]
    rfl
  have h6 : (cC1.envAt k g st.data).regions[6]? = some (g 30 + BitVec.ofNat 64 (16 * kOf nl), 16) := by
    rw [← h40, ← h42]
    show (cC1.regions _)[6]? = _
    rw [Cut.regions_get]
    rfl
  have hb : g 17 = rspOf m0 - BitVec.ofNat 64 608 := hA.fixed.base_eq
  have hg5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hgot := gotG_of hA rfl rfl
  obtain ⟨kk, hnl, h62⟩ := hbase.cm.pow
  have hkk : kOf nl = kk := by rw [hnl]; exact kOf_pow
  have hreg := regs_rsL hpre hS hA.fixed hgot (c := cC1) rfl hbox (j := kOf nl) (by omega)
    (by rw [← h40]; exact h42)
  have hnext : ((Sym.bin .add .W64 (.var 40) (.lit 1)).eval (cC1.envAt k g st.data)).toNat = kk + 1 := by
    show (ext .W64 (low .W64 (g 40) + low .W64 (BitVec.ofNat 64 1))).toNat = _
    rw [low_W64, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat, h40, hkk]
    omega
  have h32 : (g 32).toNat = kk + 1 := hkk ▸ hmf.2.1
  -- the vector of the levels holds exactly the levels
  have hfull : ((SBool.cmp .ult .W64 (.var 32) (.bin .add .W64 (.var 40) (.lit 1))).or
      (.cmp .eq .W64 (.var 32) (.bin .add .W64 (.var 40) (.lit 1)))).eval (cC1.envAt k g st.data) = true := by
    have e : (Sym.var 32).eval (cC1.envAt k g st.data) = (Sym.bin .add .W64 (.var 40) (.lit 1)).eval
        (cC1.envAt k g st.data) := BitVec.eq_of_toNat_eq (by rw [hnext]; exact h32)
    simp only [SBool.eval, CmpOp.apply, low_W64, e, beq_self_eq_true, Bool.or_true]
  have h4 : ((Sym.var 4).eval (cC1.envAt k g st.data)).toNat = nl :=
    (congrArg BitVec.toNat (hA.fixed.regs .rsi)).trans (NewPre.args hpre).1
  have hbn := toNat_base (m := m0) (by obtain ⟨⟨⟨hS1, -⟩, -⟩, -⟩ := hpre; omega)
  obtain ⟨⟨hnw1, -⟩, -⟩ := (NewPre.regions hpre).1 _ List.mem_cons_self
  -- the ranges of the exit: the frame's and the result's are `Ent`
  have hent : ∀ q ∈ limX, (q.1 = 6 ∧ q.2.2 ≤ 16) ∨ ∀ (b : BitVec 64) (sz : Nat),
      (cC1.envAt k g st.data).regions[q.1]? = some (b, sz) →
      q.2.2 ≤ sz ∧ ∀ i < sz, Ent Srt σ0 m0 (b + BitVec.ofNat 64 i) := by
    intro q hq
    simp only [limX, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact entL hpre hS h0 hb _ List.mem_cons_self
    · refine .inr fun b sz hbq => ?_
      rw [h1r] at hbq
      simp only [Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact ⟨by decide, fun i hi => hg5 ▸ result_ent hpre hS hi⟩
    · exact .inl ⟨rfl, Nat.le_refl _⟩
  refine At2.walk hp hA wC1 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- the return
    rintro st' ⟨hm, hc, hpc⟩
    have hne : g 43 ≠ 0 := by
      have h : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.var 43) (.var 43)) (.lit 0))).eval
          (cC1.envAt k g st.data) = true := hc.2.1
      rw [not_eval, andSelf_eval] at h
      have h' : ¬(Sym.var 43).eval (cC1.envAt k g st.data) = 0 := by simpa using h
      exact h'
    obtain ⟨hblk43, hz43, hap43, hnp43, hpr43⟩ := hcal0.resolve_left hne
    obtain ⟨hr1, hr2, hsaved, hso⟩ := hA.exit hm hpc (lim := limX) (by decide +kernel)
    have hrtf' : RtF rt σ0 m0 σr st'.data.dmem :=
      rtf_walk hbase.cm.rtf hA.wf hm (lim := limX) (by decide +kernel) (fun q hq b sz hbq => by
        rcases hent q hq with ⟨h6q, hq16⟩ | h
        · rw [h6q, h6] at hbq
          simp only [Option.some.injEq, Prod.mk.injEq] at hbq
          rw [← hbq.2]
          exact hq16
        · exact (h b sz hbq).1) hreg
        fun q hq _ _ hr _ hi => notGot_rsL hpre (by omega) hA.fixed rfl hbase.cm.rtf hbox (j := kOf nl)
          (by omega) (by rw [← h40]; exact h42) (idx_of (P := fun r => r < 2 ∨ r = 6) (by decide) hq) hr hi
    obtain ⟨u, hu, hpw⟩ := Slots.step hm hA.wf (by decide +kernel) hent h6 hbox.blk (by omega) rfl hsl
      (by decide +kernel) (by decide +kernel) hun.1 hblk43 hz43 hap43 hnp43 hpr43
    have hlh' : LeafHasherAt st'.data.dmem (g 5) (hasher rw dw lw) := lh_move (p := g 17 + BitVec.ofNat 64 336)
      hbase.lh fun i hi => by
        have := copy_get2 hm h1r (o := 0) (n := 224) (by decide) h0 (src := 336) (by decide +kernel) hi
          (hA.wf.mapped 0 _ _ h0 (336 + i) (by omega))
        rw [Nat.zero_add] at this
        rw [this, addr_add]
        rfl
    -- what the exit wrote: the frame, the result, the top level's slot
    have hcl : ∀ a, InLim (cC1.envAt k g st.data) (cC1.dirty ++ limX) a →
        scratch m0 S a ∨ InRange (reg m0 .rdi) 328 a ∨ σ0.own a ∨ (m0.dmem.get? a).isNone := by
      rintro a ⟨q, hq, b, sz, hbq, h1, h2⟩
      have hq' : (q.1 = 0 ∧ q.2.2 ≤ 608) ∨ (q.1 = 1 ∧ q.2.2 ≤ 328) ∨ (q.1 = 6 ∧ q.2.2 ≤ 16) := by
        simp only [cC1, limX, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
      rcases hq' with ⟨hq0, hq6⟩ | ⟨hq1, hq3⟩ | ⟨hq6, hq16⟩
      · rw [hq0, h0] at hbq
        simp only [Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨hbe, rfl⟩ := hbq
        subst hbe
        refine .inl ?_
        obtain ⟨⟨⟨hS1, hS2, -⟩, -⟩, -⟩ := hpre
        have hx : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := by
          rw [toNat_sub_of_le _ _ (by rw [toNat_ofNat_lt (by omega)]; omega), toNat_ofNat_lt (by omega)]
        rw [hb, hbn] at h1 h2
        unfold scratch
        rw [inRange_iff (by omega), hx]
        omega
      · rw [hq1, h1r] at hbq
        simp only [Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨hbe, rfl⟩ := hbq
        subst hbe
        refine .inr (.inl ?_)
        unfold NoWrap at hnw1
        rw [← hg5, inRange_iff (by rw [hg5]; exact hnw1)]
        omega
      · rw [hq6, h6] at hbq
        simp only [Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨hbe, rfl⟩ := hbq
        have hw := hbox.blk.noWrap
        unfold NoWrap at hw
        have h6v : (g 30 + BitVec.ofNat 64 (16 * kOf nl)).toNat = (g 30).toNat + 16 * kOf nl :=
          toNat_add_ofNat _ _ (by omega)
        rw [← hbe, h6v] at h1 h2
        have ha : a = g 30 + BitVec.ofNat 64 (a.toNat - (g 30).toNat) :=
          BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
        rcases hbox.blk.bytes (a.toNat - (g 30).toNat) (by omega) with h | h
        · exact .inr (.inr (.inl (ha ▸ h)))
        · exact .inr (.inr (.inr (ha ▸ h)))
    have hlen : ((List.range (kOf nl + 1)).map u).length = kOf nl + 1 := by simp
    refine .done _ (.inl ⟨hr1, hr2, σr, g 25, g 30, (List.range (kOf nl + 1)).map u,
      ⟨rtPost_saved hsaved fun _ h => h, hrtf'.inv, hrtf'.apart, hso.mono fun a h => ?_, fun p hp => ?_, hrtf'.got,
        hrtf'.threads⟩,
      fun p hp => hrtf'.own p hp, hrtf'.keeps, fun b hb hn => fresh_of_blk hpre.1 (hrtf'.blks b hb hn) hrtf',
      hm.df.trans hbase.cm.df, ?_, ?_, ?_, fun p hp hu => hrtf'.hole p hp hu⟩)
    · rcases h with h | h | h | h
      · rcases hcl a h with h | h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inl h
        · exact .inr (.inr (.inr h))
      · rcases h with h | h
        · rcases out_scratch hpre hS h with h | h
          · exact .inl h
          · exact .inr (.inl h)
        · exact .inr (.inr (.inr h))
      · rcases out_scratch hpre hS h with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · exact .inr (.inr (.inr h))
    · rcases hrtf'.own p hp with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · rw [← hg5]
      dsimp only [BuilderAt]
      refine ⟨rfl, ⟨kk, hnl, h62⟩, hnl ▸ cut_le_log, hlh', ⟨lenOf nl, ?_, ?_, ?_, Nat.le_refl _, hnl ▸ lenOf_lt h62,
        hbase.nodes.ne, by have := hbase.nodes.al; omega⟩,
        usize_write hm h1r (o := 248) (by decide) (v := .var 25) (by decide +kernel) rfl,
        usize_write hm h1r (o := 256) (by decide) (v := .var 4) (by decide +kernel) h4,
        usize_write hm h1r (o := 264) (by decide) (v := .var 22) (by decide +kernel) hbase.cm.cut,
        usize_write hm h1r (o := 312) (by decide) (v := .var 4) (by decide +kernel) h4,
        usize_write hm h1r (o := 320) (by decide) (v := .var 22) (by decide +kernel) hbase.cm.cut,
        hbase.nodes.blk.noWrap, hrtf'.mapped _ hbase.nodes.blk.live, (fun _ _ _ _ _ _ h => by cases h),
        usize_write hm h1r (o := 272) (by decide) (v := .var 30) (by decide +kernel) rfl,
        usize_write hm h1r (o := 280) (by decide) (v := .bin .add .W64 (.var 40) (.lit 1)) (by decide +kernel)
          (by rw [hnext, hlen, hkk]),
        hlen, fun j hj => ?_, word3_write hm h1r (o := 304) (by decide) (by decide +kernel)⟩
      · exact usize_write hm h1r (o := 224) (by decide) (v := .var 23) (by decide +kernel) hbase.cm.len
      · show UsizeAt _ (g 5 + BitVec.ofNat 64 224 + BitVec.ofNat 64 8) _
        rw [addr_add]
        exact usize_write hm h1r (o := 232) (by decide) (v := .var 25) (by decide +kernel) rfl
      · show UsizeAt _ (g 5 + BitVec.ofNat 64 224 + BitVec.ofNat 64 16) _
        rw [addr_add]
        exact usize_write hm h1r (o := 240) (by decide) (v := .var 23) (by decide +kernel) hbase.cm.len
      · rw [hlen] at hj
        have hs := hu j hj
        simp only [List.getElem_map, List.getElem_range, unitCount_eq]
        exact ⟨hs.ptr, hs.units, fun w hw => usize_zero hs.zero (by omega)⟩
    · intro r hr hpos
      simp only [builderRegions, List.tail_cons, Option.toList, List.append_nil, List.mem_cons, List.mem_map,
        List.mem_range, hlen] at hr
      rcases hr with rfl | rfl | ⟨j, hj, rfl⟩
      · exact fresh_of_blk hpre.1 hbase.nodes.blk hrtf'
      · exact fresh_of_blk hpre.1 hbox.blk hrtf'
      · rw [unitCount_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
        exact fresh_of_blk hpre.1 (hu j hj).blk hrtf'
    · -- the builder and its buffers pairwise apart: the result is none of the run's blocks, and each block
      -- the run allocated is apart from those allocated before it
      rw [← hg5]
      have hres : ∀ b n, Blk σ0 m0 σr b n → 0 < n → Apart (g 5) 328 b n := fun b n hb hn => by
        by_contra hna
        obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn hna
        have hw5 := hnw1
        have hwb := hb.noWrap
        rw [← hg5] at hw5
        unfold NoWrap at hw5 hwb
        have ea : g 5 + BitVec.ofNat 64 (a.toNat - (g 5).toNat) = a :=
          BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
        have eb : b + BitVec.ofNat 64 (a.toNat - b.toNat) = a :=
          BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
        have he := result_ent (Srt := Srt) hpre hS (i := a.toNat - (g 5).toNat) (by omega)
        rw [← hg5, ea, ← eb] at he
        exact ent_not_blk hb (by omega) he
      have hnp : 0 < 32 * lenOf nl := lenOf_pos32 ⟨kk, hnl, h62⟩
      have hupos : ∀ j < kOf nl + 1, 0 < 8 * unitsOf nl j := fun j hj => by
        have := units_pos_of (nl := nl) ⟨kk, hnl, h62⟩ (i := j) (by omega)
        omega
      have hslot : ∀ j < kOf nl + 1,
          (((List.range (kOf nl + 1)).map u).getD j 0, 8 * unitCount (Builder.new nl rw dw lw lanes) j) =
            (u j, 8 * unitsOf nl j) := fun j hj => by
        rw [unitCount_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
        rfl
      simp only [builderRegions, Option.toList, List.append_nil, hlen]
      refine List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun r hr => ?_,
        List.pairwise_cons.mpr ⟨fun r hr => ?_, pairwise_map_range fun i i' hii hi' => ?_⟩⟩⟩
      · simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
        rcases hr with rfl | rfl | ⟨j, hj, rfl⟩
        · exact hres _ _ hbase.nodes.blk hnp
        · exact hres _ _ hbox.blk (by omega)
        · rw [hslot j hj]
          exact hres _ _ (hu j hj).blk (hupos j hj)
      · simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
        rcases hr with rfl | ⟨j, hj, rfl⟩
        · exact apart_comm hbox.nodes
        · rw [hslot j hj]
          exact apart_comm (hu j hj).nodes
      · simp only [List.mem_map, List.mem_range] at hr
        obtain ⟨j, hj, rfl⟩ := hr
        rw [hslot j hj]
        exact apart_comm (hu j hj).apart
      · rw [hslot i (by omega), hslot i' hi']
        exact apart_comm (hpw i' hi' i hii)
  · rintro st' ⟨-, hc, -⟩
    have h1 : ((SBool.cmp .ult .W64 (.var 32) (.bin .add .W64 (.var 40) (.lit 1))).or
        (.cmp .eq .W64 (.var 32) (.bin .add .W64 (.var 40) (.lit 1)))).eval (cC1.envAt k g st.data) = false := hc.2.1
    rw [hfull] at h1
    exact absurd h1 (by decide)
  · rintro st' ⟨-, hc, -⟩
    have h1 : ((SBool.cmp .ult .W64 (.var 32) (.bin .add .W64 (.var 40) (.lit 1))).or
        (.cmp .eq .W64 (.var 32) (.bin .add .W64 (.var 40) (.lit 1)))).eval (cC1.envAt k g st.data) = false := hc.2.1
    rw [hfull] at h1
    exact absurd h1 (by decide)
  · rintro st' ⟨hm, -, hpc⟩
    exact (stop_leaf hp hA hm (by decide +kernel) rfl hpc wS195 (by simp [stopEntries])).mono fun _ h => .inr h

end

end ProverAsm.Commit.X64.Merkle
