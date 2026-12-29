module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Model
public import ProverAsm.Bus.X64.LayoutOf.Tail.Open
import ProverAsm.Heavy

/-!
# `layout_of`, the loop over the tables: a call of `extend_trusted`

`ext_call`: the same proof serves the pushes and the pulls. The iterator, the closure's references and the `Vec` are in
the frame.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open LeanVM.Protocol.Verifier (globalColumnBases)
open ProverAsm.Model.Layout
open ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks BlkAt Same Al8 leafWord inRegions_one inRegions_nil inRegions_append
  inRegions_perm off_off Taus)
open ProverAsm.Bus.X64.LayoutOf.Fn

set_option linter.unusedSectionVars false

@[expose] public section

/-- A `Vec<Block>` whose header is the ghosts from `j` on. -/
def VgB (j : Nat) (bs : List Block) (hb : List Blk) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  (g j).toNat ≤ blkCap ∧ BufAt BlkAt 40 d (g j).toNat (g (j + 1)) bs hb ∧ (g (j + 2)).toNat = bs.length

/-- The words of the frame at the call: the `Vec` in the slot `o`, its ghosts from `j` on, and the iterator over the
`Vec` whose capacity, buffer and length are the ghosts `cp`, `pp` and `np`. -/
def xW (o j cp pp np t : Nat) : List Write := [⟨0, o, 8, .var j⟩, ⟨0, o + 8, 8, .var (j + 1)⟩,
  ⟨0, o + 16, 8, .var (j + 2)⟩, ⟨0, 248, 8, .var pp⟩, ⟨0, 256, 8, .var pp⟩, ⟨0, 264, 8, .var cp⟩,
  ⟨0, 272, 8, endE pp np⟩, ⟨0, 280, 8, .ptr 0 776⟩, ⟨0, 288, 8, .ptr 0 512⟩, ⟨0, 296, 8, .ptr 2 0⟩,
  ⟨0, 304, 8, .ptr 0 656⟩, ⟨0, 776 + 8 * t, 8, .var (70 + t)⟩, ⟨0, 512, 8, .lit t⟩, ⟨0, 656, 8, .lit (baseT t)⟩]

theorem xA : ∀ t < 6, (xW 136 43 100 101 102 t).all (wordOk [] [] (p442 t).toCut (p442 t).toCut (leafS (rA t) 2)) =
    true := by decide +kernel
theorem xB : ∀ t < 6, (xW 160 46 103 104 105 t).all (wordOk [] [] (c481 t).toCut (c481 t).toCut (leafS (rB t) 0)) =
    true := by decide +kernel

end

public section

variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sc k : Nat} {σ0 : RtState} {m0 : MachineData}
  {rows : Vector Nat 6} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- A range of the row counts keeps the entry's bytes, and no block has a byte of it. -/
theorem rows_off (e : TailEnv Stp rt S Sc σ0 m0 k) {bl op : List Blk} {Q : DataMem → Prop} {σ : RtState}
    {d : MachineData} (H : HeldO (lz rt S σ0 m0) bl op Q σ d) (hsp : rspOf d = (lz rt S σ0 m0).base) {a : BitVec 64}
    (ha : InRange (reg m0 .rcx) 48 a) : d.dmem.get? a = m0.dmem.get? a ∧ (d.dmem.get? a).isSome ∧ ¬ σ.own a ∧
      ¬ scratchRet d Sc a ∧ ¬ (lz rt S σ0 m0).Mine a ∧ ¬ InRegions bl a := by
  obtain ⟨h1, h2, h3⟩ := e.obj.each (reg m0 .rcx, 48) (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨h4, h5, h6, -⟩ := h3 a ha
  have hap : Apart (reg m0 .rdi) 208 (reg m0 .rcx) 48 :=
    (List.pairwise_cons.mp e.obj.apart).1 _ (List.mem_singleton_self _)
  have hrdi : ¬ InRange (reg m0 .rdi) 208 a := fun h ↦ ProverAsm.Bus.X64.LayoutOf.Body.apart_no_byte
    (b := (reg m0 .rdi, 208)) (b' := (reg m0 .rcx, 48)) (e.obj.each _ List.mem_cons_self).2.1 h2 hap h ha
  have hwr : ¬ (lz rt S σ0 m0).Wr a := by
    rintro (h | h)
    · exact h6 (ProverAsm.Bus.X64.LayoutOf.Body.scratchRet_of_scratch h)
    · exact hrdi (inRegions_one.mp h)
  have hm := H.same h5 hwr
  refine ⟨hm, by rw [hm]; exact h4, fun h ↦ h5 (H.own h), fun h ↦ h6 (e.ok.callee_stack hsp e.hS h), ?_,
    fun h ↦ h5 (H.block_byte h).2.2.2⟩
  exact fun h ↦ hwr (e.ok.mine h).2.2.2

/-- **A call of `extend_trusted`** at a cut `A` with the constants of part D. -/
theorem ext_call (e : TailEnv Stp rt S Sc σ0 m0 k) (hrows : Words6At m0.dmem (reg m0 .rcx) rows) (hE : ExtTo Stp rt Sc)
    {A B : Cut2} {BL hv hi R op : List Blk} {PA : (Nat → BitVec 64) → DataMem → Prop} {Sy : SState}
    {o j cp pp np t : Nat} {bs : List Block} {css : Css}
    (hA : AtO (lz rt S σ0 m0) k 9 [1] A (fun _ ↦ BL) PA g st) (hop : blks 9 A g = op)
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call extLabel B.i))
    (hr : rsOk 912 9 A = true) (hr2 : A.rs[2]? = some (2, 48))
    (hck : kN 9 [] [] [(0, o, j), (0, o + 8, j + 1), (0, o + 16, j + 2)] A B Sy limF
      [(0, o, o + 24), (0, 248, 312)] = true)
    (ho : 8 ≤ o) (ho' : o + 24 ≤ 248) (ht : t < 6)
    (hrg : regsAre Sy [(.rdi, .ptr 0 (o : Int)), (.rsi, .ptr 0 (248 : Nat))] = true)
    (hw : (xW o j cp pp np t).all (wordOk [] [] A.toCut A.toCut Sy) = true)
    (htau : (g (70 + t)).toNat = kaT rows t) (hv0 : VgB j bs hv g st.data.dmem)
    (hi0 : BufAt TupE 24 st.data.dmem (g cp).toNat (g pp) css hi) (hn : (g np).toNat = css.length)
    (hcs : css = (flushesRs.getD t ([], [])).1 ∨ css = (flushesRs.getD t ([], [])).2)
    (hroom : bs.length + css.length ≤ 512) (hp : BL.Perm (hv ++ hi ++ R)) (hR : ∀ x, InRegions op x → InRegions R x) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ came g', AtO (lz rt S σ0 m0) k 9 [1] B (fun _ ↦ came ++ R)
      (fun G d ↦ (∀ i, i ≠ j → i ≠ j + 1 → i ≠ j + 2 → G i = g i) ∧ AgrO R op st.data.dmem d ∧
        VgB j (bs ++ tabBlocks t (kaT rows t) (roT rows t) css) came G d) g' st2) ∨ Stp st2) st1 := by
  have hb0 := hA.b0 hr
  have hR0 : (A.regions g)[0]? = some ((lz rt S σ0 m0).base, 920) := hA.reg0 hr
  have hk := bAnd hck
  have rdi : reg st1.data .rdi = off (lz rt S σ0 m0).base o := reg_ptr hm o (regs_get hrg List.mem_cons_self) hb0
  have rsi : reg st1.data .rsi = off (lz rt S σ0 m0).base 248 :=
    reg_ptr hm 248 (regs_get hrg (List.mem_cons_of_mem _ List.mem_cons_self)) hb0
  have hb2 : (A.envAt k g st.data).base 2 = reg m0 .rcx := by
    refine (Env.base_eq (env := A.envAt k g st.data) (n := 48) ?_).trans (hA.fixed.regs .rcx)
    show (A.regions g)[2]? = _
    rw [Cut.regions_get, hr2]
    rfl
  -- the frame's words
  have w : ∀ {q : Nat} {v : Sym}, (⟨0, q, 8, v⟩ : Write) ∈ xW o j cp pp np t →
      UsizeAt st1.data.dmem (off (lz rt S σ0 m0).base q) (v.eval (A.envAt k g st.data)).toNat := fun h ↦
    leafWord (A := A) (g := g) (st := st) hm (List.all_eq_true.mp hw _ h) hR0
  have pt : ∀ q : Nat, (Sym.ptr 0 (q : Int)).eval (A.envAt k g st.data) = off (lz rt S σ0 m0).base q := fun q ↦ by
    simp only [Sym.eval, hb0, BitVec.ofInt_natCast]
  have lt : ∀ n : Nat, n < 2 ^ 64 → ((Sym.lit n).eval (A.envAt k g st.data)).toNat = n := fun n hn ↦ Nat.mod_eq_of_lt hn
  have hlim : ∀ {a}, InLim (A.envAt k g st.data) [(0, o, o + 24), (0, 248, 312)] a ↔
      InRange (off (lz rt S σ0 m0).base o) 24 a ∨ InRange (off (lz rt S σ0 m0).base 248) 64 a := fun {a} ↦ by
    rw [show [(0, o, o + 24), (0, 248, 312)] = [(0, o, o + 24)] ++ [(0, 248, 248 + 64)] from rfl, inLim_append,
      e.lim (o := o) (n := 24) hA hr (by omega) (Nat.succ_pos 23), e.lim (o := 248) (n := 64) hA hr (by decide)
      (Nat.succ_pos 63)]
  have n1 := slot_num e.ok (o := o) (n := 24) (by show o + 24 ≤ 912; omega) (Nat.succ_pos 23)
  have n2 := slot_num e.ok (o := 248) (n := 64) (by show 248 + 64 ≤ 912; decide) (Nat.succ_pos 63)
  have hcl : ∀ a, InLim (A.envAt k g st.data) [(0, o, o + 24), (0, 248, 312)] a → (lz rt S σ0 m0).Mine a := fun a h ↦
    (hlim.mp h).elim (e.mine (by omega) (Nat.succ_pos 23)) (e.mine (by decide) (Nat.succ_pos 63))
  have hpR : BL.Perm ((hv ++ hi) ++ R) := hp
  refine AtO.callH (B := B) (P' := fun came G d ↦ (∀ i, i ≠ j → i ≠ j + 1 → i ≠ j + 2 → G i = g i) ∧
      AgrO R op st.data.dmem d ∧ VgB j (bs ++ tabBlocks t (kaT rows t) (roT rows t) css) came G d) e.ok hA.snap hm hpc
    (hE t (kaT rows t) (roT rows t) bs css hv hi ⟨off (lz rt S σ0 m0).base 776, off (lz rt S σ0 m0).base 512,
      reg m0 .rcx, off (lz rt S σ0 m0).base 656⟩) hk.1 hk.2 e.hS hpR (fun a h ↦ ?_) (fun σ H hsp b hb ↦ ?_)
    ?_ (fun a ha ↦ ?_) hcl (fun σ H hsp ↦ ?_) fun σ came d2 H hq hs hn' d' hd' ↦ ?_
  · rw [hop] at h
    exact hR a h
  · simp only [objAt, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact e.ob hsp (o := o) ho (by omega) (Nat.succ_pos 23) rdi
    · exact e.ob hsp (o := 248) (by decide) (by decide) (Nat.succ_pos 63) rsi
  · refine List.pairwise_pair.mpr ?_
    show Apart (reg st1.data .rdi) 24 (reg st1.data .rsi) 64
    rw [rdi, rsi]
    refine apart_of_disjoint n1.1 n2.1 (Nat.succ_pos 23) (Nat.succ_pos 63) fun a h1 h2 ↦ ?_
    have h1 := (n1.2 a).mp h1
    have h2 := (n2.2 a).mp h2
    omega
  · refine hlim.mpr ?_
    rcases (inRegions_append (l := [(reg st1.data .rdi, 24)])).mp ha with h | h
    · exact .inl ((congrArg (InRange · 24 a) rdi).mp (inRegions_one.mp h))
    · exact .inr ((congrArg (InRange · 64 a) rsi).mp (inRegions_one.mp h))
  · -- what the callee reads
    obtain ⟨-, hag⟩ := H.box _ fun _ _ _ ↦ rfl
    rw [hop] at hag
    have hin : ∀ {x}, InRegions (hv ++ hi) x → st1.data.dmem.get? x = st.data.dmem.get? x := fun {x} hx ↦
      hag x ((inRegions_perm hpR).mpr (inRegions_append.mpr (.inl hx))) fun h ↦ H.off_other hpR hx (hR x h)
    have mv : BufAt BlkAt 40 st1.data.dmem (g j).toNat (g (j + 1)) bs hv := hv0.2.1.move blkE_movable fun y hy ↦
      hin (inRegions_append.mpr (.inl hy))
    have mi : BufAt TupE 24 st1.data.dmem (g cp).toNat (g pp) css hi := hi0.move tupE_movable fun y hy ↦
      hin (inRegions_append.mpr (.inr hy))
    -- the read ranges
    have harM : ∀ a, InRegions ((reg st1.data .rdi, 24) :: (reg st1.data .rsi, 64) :: (hv ++ hi)) a →
        (InRange (off (lz rt S σ0 m0).base o) 24 a ∨ InRange (off (lz rt S σ0 m0).base 248) 64 a) ∨
          InRegions BL a := fun a ha ↦ by
      rcases (inRegions_append (l := [(reg st1.data .rdi, 24)] ++ [(reg st1.data .rsi, 64)])).mp ha with h | h
      · rcases inRegions_append.mp h with h | h
        · exact .inl (.inl ((congrArg (InRange · 24 a) rdi).mp (inRegions_one.mp h)))
        · exact .inl (.inr ((congrArg (InRange · 64 a) rsi).mp (inRegions_one.mp h)))
      · exact .inr ((inRegions_perm hpR).mpr (inRegions_append.mpr (.inl h)))
    have ro : ∀ q n, 312 ≤ q → q + n ≤ 912 → 0 < n → RoAt σ Sc ((reg st1.data .rdi, 24) :: (reg st1.data .rsi, 64) ::
        (hv ++ hi)) st1.data (off (lz rt S σ0 m0).base q) n := fun q n h1 h2 h3 ↦ by
      obtain ⟨nw, h4⟩ := e.ok.slot_off hsp e.hS (o := q) (n := n) (by omega) h2 h3
      refine ⟨h3, nw, fun a ha ↦ ?_⟩
      obtain ⟨h5, h6⟩ := h4 a ha
      obtain ⟨-, h7, -⟩ := e.ok.mine h5
      refine ⟨H.kept h7, fun h ↦ h7 (H.own h), h6, fun h ↦ ?_⟩
      rcases harM a h with (h | h) | h
      · have := (n1.2 a).mp h
        have := ((slot_num e.ok (o := q) (n := n) h2 h3).2 a).mp ha
        omega
      · have := (n2.2 a).mp h
        have := ((slot_num e.ok (o := q) (n := n) h2 h3).2 a).mp ha
        omega
      · exact H.mine_off e.ok h h5
    have h5 : ∀ (q : Nat) (v : Sym), (⟨0, q, 8, v⟩ : Write) ∈ xW o j cp pp np t → ∀ x : BitVec 64,
        v.eval (A.envAt k g st.data) = x → UsizeAt st1.data.dmem (off (lz rt S σ0 m0).base q) x.toNat :=
      fun q v h x hx ↦ hx ▸ w h
    have h9 : ∀ (q : Nat) (v : Sym), (⟨0, q, 8, v⟩ : Write) ∈ xW o j cp pp np t → ∀ x : Nat,
        (v.eval (A.envAt k g st.data)).toNat = x → UsizeAt st1.data.dmem (off (lz rt S σ0 m0).base q) x :=
      fun q v h x hx ↦ hx ▸ w h
    have hbt : baseT t < 200 := (cnt_image t ht).2.2.2
    refine ⟨(congrArg (·.toNat % 16) hsp).trans e.base_al.1, ht, hcs, hroom, ?_, ?_, ?_⟩
    · refine ⟨(g j).toNat, g (j + 1), hv0.1, ⟨?_, ?_, ?_⟩, mv⟩
      · rw [rdi]
        exact h9 o (.var j) (by simp [xW]) _ rfl
      · rw [rdi, off_off]
        exact h9 (o + 8) (.var (j + 1)) (by simp [xW]) _ rfl
      · rw [rdi, off_off]
        exact h9 (o + 16) (.var (j + 2)) (by simp [xW]) _ hv0.2.2
    · refine ⟨(g cp).toNat, g pp, ?_, ?_, ?_, ?_, mi⟩
      · rw [rsi]
        exact h9 248 (.var pp) (by simp [xW]) _ rfl
      · rw [rsi, off_off]
        exact h9 256 (.var pp) (by simp [xW]) _ rfl
      · rw [rsi, off_off]
        exact h9 264 (.var cp) (by simp [xW]) _ rfl
      · rw [rsi, off_off]
        exact h5 272 (endE pp np) (by simp [xW]) _ (end_eval (env := A.envAt k g st.data) hn)
    · rw [rsi]
      simp only [off_off]
      refine ⟨h5 280 (.ptr 0 (776 : Nat)) (by simp [xW]) _ (pt 776), h5 288 (.ptr 0 (512 : Nat)) (by simp [xW]) _
          (pt 512),
        h5 296 (.ptr 2 0) (by simp [xW]) _ ?_, h5 304 (.ptr 0 (656 : Nat)) (by simp [xW]) _ (pt 656),
        h9 (776 + 8 * t) (.var (70 + t)) (by simp [xW]) _ htau, h9 512 (.lit t) (by simp [xW]) _ (lt t (by omega)), ?_,
        h9 656 (.lit (baseT t)) (by simp [xW]) _ (lt _ (by omega)), fun r hr' ↦ ?_, ?_⟩
      · show (A.envAt k g st.data).base 2 + BitVec.ofInt 64 0 = _
        rw [hb2]
        exact BitVec.add_zero _
      · have hw6 := hrows t ht
        have : roT rows t = rows[t] := by
          unfold roT
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using ht)]
          simp
        rw [this]
        refine ⟨hw6.1, fun i hi ↦ (rows_off e H hsp ?_).1.trans (hw6.2 i hi)⟩
        have hi8 : i < 8 := hi
        show InRange _ _ (off (off _ _) i)
        rw [off_off]
        exact inRange_base (by omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
        rw [← rsi]
        rcases hr' with rfl | rfl | rfl | rfl
        · exact ro 776 48 (by decide) (by decide) (by decide)
        · exact ro 512 8 (by decide) (by decide) (by decide)
        · obtain ⟨r1, r2, -⟩ := e.obj.each (reg m0 .rcx, 48) (List.mem_cons_of_mem _ List.mem_cons_self)
          refine ⟨r1, r2, fun x hx ↦ ?_⟩
          obtain ⟨-, r3, r4, r5, r6, r7⟩ := rows_off e H hsp hx
          refine ⟨r3, r4, r5, fun h ↦ ?_⟩
          rcases harM x h with (h | h) | h
          · exact r6 (e.mine (by omega) (Nat.succ_pos 23) h)
          · exact r6 (e.mine (by decide) (Nat.succ_pos 63) h)
          · exact r7 h
        · exact ro 656 8 (by decide) (by decide) (by decide)
      · refine e.image e.img H hsp fun a ha ↦ ?_
        rw [← rsi] at ha
        exact (harM a ha).imp_left fun h ↦ h.elim (e.mine (by omega) (Nat.succ_pos 23)) (e.mine (by decide)
          (Nat.succ_pos 63))
  · -- the result
    obtain ⟨-, hag⟩ := H.box _ fun _ _ _ ↦ rfl
    obtain ⟨cap, p, hcap, hh, hbuf⟩ := hq
    rw [rdi] at hh
    rw [hop] at hag hd'
    have e0 : (gC [] [] [(0, o, j), (0, o + 8, j + 1), (0, o + 16, j + 2)] (A.envAt k g st.data) d2 j).toNat = cap := by
      unfold gC
      rw [List.find?_nil, List.find?_cons_of_pos (by simp)]
      simp only [hb0]
      exact word_of hh.1
    have e1 : gC [] [] [(0, o, j), (0, o + 8, j + 1), (0, o + 16, j + 2)] (A.envAt k g st.data) d2 (j + 1) = p := by
      unfold gC
      rw [List.find?_nil, List.find?_cons_of_neg (by simp), List.find?_cons_of_pos (by simp)]
      simp only [hb0]
      have := hh.2.1
      rw [off_off] at this
      exact BitVec.eq_of_toNat_eq (word_of this)
    have e2 : (gC [] [] [(0, o, j), (0, o + 8, j + 1), (0, o + 16, j + 2)] (A.envAt k g st.data) d2 (j + 2)).toNat =
        (bs ++ tabBlocks t (kaT rows t) (roT rows t) css).length := by
      unfold gC
      rw [List.find?_nil, List.find?_cons_of_neg (by simp), List.find?_cons_of_neg (by simp),
        List.find?_cons_of_pos (by simp)]
      simp only [hb0]
      have := hh.2.2
      rw [off_off] at this
      exact word_of this
    refine ⟨fun i h1 h2 h3 ↦ ?_, fun a ha hn ↦ ?_, ?_, ?_, e2⟩
    · unfold gC
      rw [List.find?_nil, List.find?_cons_of_neg (by simp; omega), List.find?_cons_of_neg (by simp; omega),
        List.find?_cons_of_neg (by simp; omega), List.find?_nil]
      rfl
    · exact (hd' a (inRegions_append.mpr (.inr ha)) hn).trans ((hs a ha).trans (hag a ((inRegions_perm hpR).mpr
        (inRegions_append.mpr (.inr ha))) hn))
    · rw [e0]
      exact hcap
    · rw [e0, e1]
      exact hbuf.move blkE_movable fun y hy ↦ hd' y (inRegions_append.mpr (.inl hy)) fun h ↦ hn' y hy (hR y h)

end

#guard_axioms ext_call

end ProverAsm.Bus.X64.LayoutOf.Tail
