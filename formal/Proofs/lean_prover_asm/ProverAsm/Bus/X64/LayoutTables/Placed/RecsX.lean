module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Free
public import ProverAsm.Bus.X64.LayoutTables.Placed.Occ
import Elf.X64.Sym.Cfg.RtPost

/-!
# A frame's records, with one more fact past a call

`held_mallocX`, `held_freeX` and `held_callX` are `held_malloc`, `held_free` and `held_call` with one more fact `X`
of the memory at the cut the call returns to. For `malloc` and `free`, `X` follows from the records' memory before
and after the call, with one shape. For a call into the runtime, `X` follows also from the callee's contract.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term ProverAsm.Bus.X64.LayoutTables.Recs
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape PadOk coveredP live_pairwise apart_ne safe_live Safe)

set_option Elab.async false

@[expose] public section

/-! ## A record's form and the carried fact `RecOK` -/

/-- **Record `i`'s form** at its offset, its tree's blocks among the records'. -/
theorem gat_rec {r : GRecs} {d : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s) {i : Nat}
    (hi : i < r.fs.length) : ∃ hi' : i < s.forms.length, FormAt d (off fr r.fs[i].1) r.fs[i].2 s.forms[i] ∧
      ∀ x ∈ formBlocks s.forms[i], x ∈ s.blocks r := by
  have hi' : i < s.forms.length := h.2.2.2.1 ▸ hi
  refine ⟨hi', (h.2.2.2.2 i hi hi').1, fun x hx => ?_⟩
  simp only [GShape.blocks, List.mem_append, List.mem_flatMap]
  exact .inr ⟨_, List.getElem_mem hi', hx⟩

/-- **`RecOK` kept** by a call that keeps the records' shape: a nonempty form's tree occupied before and after. -/
theorem recok_keep {r : GRecs} {d d' : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s)
    (h' : GAt r d' fr s) {i : Nat} (hi : i < r.fs.length) (hne : r.fs[i].2.terms ≠ [])
    (hr : RecOK d (off fr r.fs[i].1)) : RecOK d' (off fr r.fs[i].1) := by
  obtain ⟨_, hf, -⟩ := gat_rec h hi
  obtain ⟨_, hf', -⟩ := gat_rec h' hi
  exact RecOK.of_post hf' (hr.occ hf) hne

/-- **`RecOK` across a leaf** that keeps the records' blocks and copies the record's 24 bytes to `a'`. -/
theorem recok_leaf {r : GRecs} {d d' : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s) {i : Nat}
    (hi : i < r.fs.length) (hr : RecOK d (off fr r.fs[i].1)) (hag : Agree d d' (s.blocks r)) {a' : BitVec 64}
    (hs : Same d d' (off fr r.fs[i].1) a' 24) : RecOK d' a' := by
  obtain ⟨_, hf, hb⟩ := gat_rec h hi
  exact hr.move hf hs (hag.mono hb)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`Held.leafWithW` with one more fact `X` after the leaf**, which `hT` gives with the records (`hT`): a leaf that
writes the frame, the regions `W` below `N`
(the function's own, none born, apart from the GOT slots: the result) and the regions from `N` on (the blocks `pad`)
leaves the records' blocks alone; from the records `r` at the cut and that agreement, `hT` gives the records `r'`
after it and the blocks being filled `pad'`, the same blocks in all. -/
theorem Held.leafWithWX (hC : Ctx F S [] σ0 m0) {c : Cut2} {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P0 g st (rtRel σ0.own))
    {P : (Nat → BitVec 64) → Prop} {X : MachineData → Prop} {r r' : GRecs} {pad pad' : List (BitVec 64 × Nat)}
    (hF : Held rt σ0 m0 F P r pad g st.data) (hstd : RegsOk F N σ0 S m0 c g) (hbl : BlkIn N c g pad)
    {W : List Nat} (hWm : ∀ i ∈ W, 0 < i ∧ i < N ∧ i ∉ c.born)
    (hWg : ∀ i ∈ W, ∀ b n, (c.regions g)[i]? = some (b, n) → GotApart b n)
    {Sy : SState} {d1 : MachineData} (hm : Match (c.envAt k g st.data) Sy d1) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : WriteOk N W c lim = true) (hpad : PadOk pad')
    (hT : ∀ s, GAt r st.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s → Agree st.data.dmem d1.dmem (s.blocks r) →
      ∃ s', GAt r' d1.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s' ∧ (pad ++ s.blocks r).Perm (pad' ++ s'.blocks r') ∧
        X d1) :
    Held rt σ0 m0 F P r' pad' g d1 ∧ X d1 := by
  obtain ⟨hdf, hP, -, σ, s, hrt, hperm, hnb, hat⟩ := hF
  have hk1 : Kept st.data.dmem d1.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hw
  have hpw := live_pairwise hrt hperm
  have hnw : ∀ x ∈ pad ++ s.blocks r, NoWrap x.1 x.2 := fun x hx => (hnb x hx).2.1
  have hlive : ∀ x ∈ pad ++ s.blocks r, x ∈ σ.live := fun x hx => hperm.mem_iff.mpr (List.mem_append_left _ hx)
  -- a byte the leaf writes: a frame byte, a byte of `W` (the function's, apart from the GOT slots), or of `pad`
  have hW : ∀ {a}, InLim (c.envAt k g st.data) lim a →
      (∃ j < F + 8, a = (rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 j) ∨
      (Mine [] σ0 S m0 a ∧ ∀ l ∈ runtimeSyms, ∀ t < 8, a ≠ gotAddr l + BitVec.ofNat 64 t) ∨ InRegions pad a := by
    intro a ⟨q, hq, b, sz, hb, h1, h2⟩
    have hle := List.all_eq_true.mp hl q hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
      decide_eq_true_eq] at hle
    have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
    rw [sizeAt_of hb'] at hle
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := sz) (by omega) (by omega)
    rcases hle.1 with (h0 | hWq) | hN
    · rw [h0, hstd.frame, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact .inl ⟨i, hi, rfl⟩
    · obtain ⟨h0, hN, hnb0⟩ := hWm q.1 hWq
      refine .inr (.inl ⟨hstd.mine q.1 b sz h0 hN hnb0 hb' i hi, fun l hl t ht he => ?_⟩)
      exact hWg q.1 hWq b sz hb' l hl t ht (he ▸ inRange_add hi)
    · exact .inr (.inr ((hbl q.1 (.inl hN) b sz hb').2 i hi))
  -- which misses the records' blocks
  have hmiss : ∀ {a}, InLim (c.envAt k g st.data) lim a → ¬InRegions (s.blocks r) a := by
    intro a h hin
    rcases hW h with ⟨j, hj, rfl⟩ | ⟨hmn, -⟩ | ⟨x, hx, hxa⟩
    · exact frame_not_new hC (L := s.blocks r) (fun x hx => hnb x (List.mem_append_right _ hx)) hj hin
    · exact mine_not_new (fun x hx => hnb x (List.mem_append_right _ hx)) hmn hin
    · obtain ⟨y, hy, hya⟩ := hin
      have hp := List.pairwise_append.mp hpw
      exact apart_ne (hp.2.2 x hx y hy) (hnw x (List.mem_append_left _ hx))
        (hnw y (List.mem_append_right _ hy)) hxa hya
  obtain ⟨s', hat', hp, hX⟩ := hT s hat fun p hp => hs1 p fun h => hmiss h hp
  have hall : (pad' ++ s'.blocks r').Perm (pad ++ s.blocks r) := hp.symm
  refine ⟨⟨hm.df.trans hdf, hP, hpad, σ, s',
    Tables.RtOk.write hrt hs1 hk1 (holeKept_of_match hm hA.wf rfl) fun a ha => ?_,
    hperm.trans (hall.append_right σ0.live).symm, fun x hx => (hnb x (hall.mem_iff.mp hx)).kept hk1, hat'⟩, hX⟩
  rcases hW ha with ⟨j, hj, rfl⟩ | ⟨hmn, hgot⟩ | ⟨x, hx, hxa⟩
  · exact ⟨frame_not_own hC hrt (frame_in hC hj).1 (frame_in hC hj).2, (frame_byte hC hj).2.2.2.2⟩
  · exact ⟨mine_not_own hrt hmn, hgot⟩
  · exact safe_live hrt (hlive x (List.mem_append_left _ hx)) hxa

/-- **A call into the runtime from a cut `A` to `B`**, the callee entered at the frame's base. For the records `s`
before (`r`), the instance names those the call keeps (`rk`, their memory `sk`) and the blocks of the others, which
the call takes (`gone`). The contract (`Pc`, `Qc`, for each runtime state) writes the caller's bytes `G`: the frame's
ranges `ws` and bytes of `gone`; it owns none of them but `gone`'s, swaps `gone` for the blocks `bs` it hands out
(`SwapLive`, up to blocks `X` it keeps in both), and leaves the records `r'` (the instance's `hQ` builds them from
`rk` and the blocks `Y` of the other records, which the call neither takes nor writes). `B` keeps `A`'s first `p`
regions; those of `A` from `N` on are blocks the code is filling, kept or not. The call's results may be ghosts: in
registers (`res`) or words of `A`'s regions (`resM`). -/
theorem held_callX {l : Label} {Pc : RtState → GShape → MachineData → Prop}
    {Qc : RtState → GShape → MachineData → MachineData → Prop}
    (hspec : ∀ σ s, SpecOrStop (Kraken.label! l) (Pc σ s) (Qc σ s)) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S)
    {A B : Cut2} {p : Nat} (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop} {r rk r' : GRecs}
    {pad : List (BitVec 64 × Nat)} {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own))
    (hstd : RegsOk F N σ0 S m0 A g) {Sy : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    (hF : Held rt σ0 m0 F P r pad g st1.data)
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {ws : List (Nat × Nat)}
    (hws : ∀ w ∈ ws, w.1 + w.2 ≤ F + 8) {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs res resM A B p Sy lim (ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true)
    (hcv : (A.dirty ++ lim ++ ws.map fun w : Nat × Nat => (0, w.1, w.1 + w.2)).all
      (coveredP σs (exOf res resM) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0))
    (hrec : ∀ q ∈ rk.recs, ∀ w ∈ ws, q.1 + q.2 ≤ w.1 ∨ w.1 + w.2 ≤ q.1) (hrec2 : RecsIn F rk)
    (hbd : ∀ d2, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σs res resM (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hpad : ∀ d2, padF (gC σs res resM (A.envAt k g st.data) d2) = pad)
    (hPc : ∀ σ s, RtOk rt σ0 m0 σ st1.data → σ.live.Perm (pad ++ s.blocks r ++ σ0.live) →
      (∀ x ∈ pad ++ s.blocks r, NewBlk σ0 m0 σ st1.data x.1 x.2) →
      GAt r st1.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s → rspOf st1.data = (rspOf m0 - BitVec.ofNat 64 F) →
      KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem →
      st1.data.df = false → Pc σ s st1.data)
    (hQ : ∀ s, GAt r st1.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s → ∃ sk gone Y,
      GAt rk st1.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) sk ∧
      (s.blocks r).Perm (gone ++ (Y ++ sk.blocks rk)) ∧ BlkIn N A g (pad ++ (Y ++ sk.blocks rk)) ∧
      ∀ σ d2, Qc σ s st1.data d2 → ∃ σ' bs G,
        RtPostGive rt Sr σ σ' G (InRegions gone) st1.data d2 ∧
        (∀ a, G a → (∃ w ∈ ws, InRange ((rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 w.1) w.2 a) ∨
          InRegions gone a) ∧
        (∀ a, G a → ¬InRegions gone a → ¬σ'.own a) ∧
        (∃ old new X, SwapLive σ σ' old new ∧ gone.Perm (old ++ X) ∧ bs.Perm (new ++ X)) ∧
        (∀ b ∈ bs, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
          (st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions gone (b.1 + BitVec.ofNat 64 i)) ∧
        d2.df = false ∧ HoleKept st1.data d2 ∧
        (Agree st1.data.dmem d2.dmem Y → GAt rk d2.dmem ((rspOf m0 - BitVec.ofNat 64 F)) sk →
          ∃ s', GAt r' d2.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s' ∧ (s'.blocks r').Perm (bs ++ (Y ++ sk.blocks rk))))
    {Q : (Nat → BitVec 64) → Prop} (hQg : ∀ d2, Q (gC σs res resM (A.envAt k g st.data) d2))
    {X : MachineData → Prop} (hX : ∀ σ s sk (d2 : MachineData), GAt r st1.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s →
      GAt rk st1.data.dmem (rspOf m0 - BitVec.ofNat 64 F) sk →
      Qc σ s st1.data d2 → GAt rk d2.dmem (rspOf m0 - BitVec.ofNat 64 F) sk → X d2) :
    Eventually (step1 Host.exe)
      (fun st2 => AtStop st2 ∨ ∃ g', At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B
        (fun g' d => Held rt σ0 m0 F Q r' (padF g') g' d ∧ X d) g' st2 (rtRel σ0.own)) st1 := by
  obtain ⟨hdf, -, hpk, σ, s, hrt, hperm, hnb, hat⟩ := hF
  obtain ⟨sk, gone, Y, hsk, hsplit, hbK, hQ'⟩ := hQ s hat
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = (rspOf m0 - BitVec.ofNat 64 F) := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  -- the blocks: `gone`, and the others `K`
  let K := pad ++ (Y ++ sk.blocks rk)
  have hLK : (pad ++ s.blocks r).Perm (gone ++ K) := List.perm_iff_count.mpr fun a => by
    have := hsplit.count_eq a
    simp only [K, List.count_append] at this ⊢
    omega
  have hpermK : σ.live.Perm ((gone ++ K) ++ σ0.live) := hperm.trans (hLK.append_right _)
  have hnbK : ∀ x ∈ gone ++ K, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => hnb x (hLK.mem_iff.mpr hx)
  have hliveK : ∀ x ∈ gone ++ K, x ∈ σ.live := fun x hx => hpermK.mem_iff.mpr (List.mem_append_left _ hx)
  have hpw : (gone ++ K).Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2 := live_pairwise hrt hpermK
  have hnw : ∀ x ∈ gone ++ K, NoWrap x.1 x.2 := fun x hx => (hnbK x hx).2.1
  have hnbK' : ∀ x ∈ K, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => hnbK x (List.mem_append_right _ hx)
  have hnbG : ∀ x ∈ gone, NewBlk σ0 m0 σ st1.data x.1 x.2 := fun x hx => hnbK x (List.mem_append_left _ hx)
  -- a byte of `gone`: in no block of `K`, the runtime's at the entry or not data memory then
  have hgoneK : ∀ {a}, InRegions gone a → ¬InRegions K a := fun ⟨x, hx, hxa⟩ ⟨y, hy, hya⟩ =>
    apart_ne ((List.pairwise_append.mp hpw).2.2 x hx y hy) (hnw x (List.mem_append_left _ hx))
      (hnw y (List.mem_append_right _ hy)) hxa hya
  -- the frame's ranges `ws`
  have hWr : ∀ {a} {w : Nat × Nat}, w ∈ ws → InRange ((rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 w.1) w.2 a →
      ∃ j, w.1 ≤ j ∧ j < w.1 + w.2 ∧ a = (rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 j := fun hw h =>
    frame_index hC (hws _ hw) h
  have hb0 := hstd.frame' (k := k) (d := st.data)
  have hfb0 : (rspOf m0 - BitVec.ofNat 64 F).toNat = (rspOf m0).toNat - F :=
    rsp_sub (by have := hC.stack.1; have := hC.hS; omega)
  have hcl : ∀ a, (∃ w ∈ ws, InRange ((rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 w.1) w.2 a) →
      InLim (A.envAt k g st.data) (ws.map fun w => (0, w.1, w.1 + w.2)) a := fun a ⟨w, hw, h⟩ => by
    obtain ⟨j, h1, h2, rfl⟩ := hWr hw h
    have := hws _ hw
    have ht := frame_toNat hC (j := j) (by omega)
    exact ⟨(0, w.1, w.1 + w.2), List.mem_map.mpr ⟨w, hw, rfl⟩, (rspOf m0 - BitVec.ofNat 64 F), F + 8, hb0,
      by simp only; rw [ht, hfb0]; omega, by simp only; rw [ht, hfb0]; omega⟩
  refine Eventually.mono (At2.callS hA hm hpc (hspec σ s) (hPc σ s hrt hperm hnb hat hrsp1 hk0 hdf) rfl
    (σ := σs) (res := res) (resM := resM)
    (cp := []) (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ InRegions gone a ∨ (st1.data.dmem.get? a).isNone)
    (H' := Hp σ0 m0) (P' := fun g' d => Held rt σ0 m0 F Q r' (padF g') g' d ∧ X d) hok ?_)
    fun st2 h => h.elim (fun h => .inr ⟨_, h⟩) .inl
  intro st2 hq
  obtain ⟨σ', bs, G, hpost, hGw, hGo, hsw, hH, hdf2, hhk, hext⟩ := hQ' σ st2.data hq
  -- what the runtime owns after: what it owned, what was not data memory, or `gone`
  have hrt2 : RtOk rt σ0 m0 σ' st2.data := by
    refine ⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hhk,
    hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩
    rcases hpost.2.2.2.2.1 a h with h' | h' | h'
    · exact hrt.2 a h'
    · exact (hk0.isNoneRt h')
    · by_cases hg : InRegions gone a
      · exact (newBlk_byte hC hnbG hg).1
      · exact absurd h (hGo a h' hg)
  -- the kept records' blocks and frame bytes are not written
  have hKG : ∀ {a}, InRegions K a → ¬G a := fun hK hG => by
    rcases hGw _ hG with ⟨w, hw, h⟩ | h
    · obtain ⟨j, -, hj, rfl⟩ := hWr hw h
      exact frame_not_new hC hnbK' (by have := hws _ hw; omega) hK
    · exact hgoneK h hK
  have hagK : Agree st1.data.dmem st2.data.dmem (Y ++ sk.blocks rk) := fun a ha => hpost.2.2.2.1 a fun h => by
      obtain ⟨y, hy, hya⟩ := ha
      have hyK : y ∈ K := List.mem_append_right _ hy
      have hyl := hliveK y (List.mem_append_right _ hyK)
      have hyb := newBlk_byte hC hnbK' ⟨y, hyK, hya⟩
      rcases h with h | h | h | h
      · exact hyb.2.1 h
      · exact hyb.2.2.1 (callee_out hC hSr hrsp1 h).2.2
      · exact hKG ⟨y, hyK, hya⟩ h
      · rw [Option.isNone_iff_eq_none.mp h] at hyb
        exact absurd hyb.2.2.2 (by simp)
  have hat2 : GAt rk st2.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) sk := by
    refine hsk.move (hagK.mono fun _ h => List.mem_append_right _ h) fun q hq i hi => hpost.2.2.2.1 _ fun h => ?_
    have hq2 := hrec2 q hq
    have hj : q.1 + i < F + 8 := by omega
    have ha : off ((rspOf m0 - BitVec.ofNat 64 F)) q.1 + BitVec.ofNat 64 i =
          (rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 (q.1 + i) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha] at h
    have hfb := frame_byte hC hj
    rcases h with h | h | h | h
    · exact frame_not_own hC hrt (frame_in hC hj).1 (frame_in hC hj).2 h
    · exact frame_scratch hC hSr hrsp1 hj h
    · rcases hGw _ h with ⟨w, hw, h⟩ | h
      · obtain ⟨j, h1, h2, he⟩ := hWr hw h
        have hj' : j < F + 8 := by have := hws _ hw; omega
        have := congrArg BitVec.toNat he
        rw [frame_toNat hC hj, frame_toNat hC hj'] at this
        rcases hrec q hq w hw with h' | h' <;> omega
      · exact frame_not_new hC hnbG hj h
    · have := hk0.getRt hfb.2.1 hfb.1
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  obtain ⟨s', hat', hs'⟩ := hext (hagK.mono fun _ h => List.mem_append_left _ h) hat2
  -- the live blocks after: `bs` in `gone`'s place
  obtain ⟨old, new, X, hs0, hgo, hbs⟩ := hsw
  have hsw : SwapLive σ σ' gone bs := SwapLive.of_count (fun b => by
      have := (hs0.count b).1
      rw [hgo.count_eq, hbs.count_eq, List.count_append, List.count_append]
      omega) fun b => by
    rw [hpermK.count_eq, List.count_append, List.count_append]
    omega
  obtain ⟨rest, hr1, hr2⟩ := hsw
  have hrest : rest.Perm (K ++ σ0.live) :=
    (List.perm_append_left_iff gone).mp (hr1.symm.trans (hpermK.trans (List.Perm.of_eq (List.append_assoc _ _ _))))
  have hperm2 : σ'.live.Perm (pad ++ s'.blocks r' ++ σ0.live) := by
    refine (hr2.trans ((List.Perm.refl bs).append hrest)).trans (List.perm_iff_count.mpr fun a => ?_)
    have := hs'.count_eq a
    simp only [K, List.count_append] at this ⊢
    omega
  -- a region's byte is not `gone`'s: one from `N` on by `hQ`, another the frame or the caller's
  have hXr : ∀ (r0 : Nat) (b : BitVec 64) (sz : Nat), (A.envAt k g st.data).regions[r0]? = some (b, sz) →
      ∀ i < sz, ¬InRegions gone (b + BitVec.ofNat 64 i) := fun r0 b sz hb i hi hX => by
    rcases region_cases hstd hbK hb hi with ⟨-, rfl, hj⟩ | hmn | hL
    · exact frame_not_new hC hnbG hj hX
    · exact mine_not_new hnbG hmn hX
    · exact hgoneK hX hL
  obtain ⟨hce, hfr2, hal, hbd', hcov⟩ := held_after hC hSr hBl hBal hA hstd hk1 hrsp1 hrt hpost
    (L := gone ++ K) hnbK (fun j hj b sz hb => ⟨(hbK j hj b sz hb).1, fun i hi => by
      obtain ⟨x, hx, hxa⟩ := (hbK j hj b sz hb).2 i hi
      exact ⟨x, List.mem_append_right _ hx, hxa⟩⟩)
    (X := InRegions gone) (fun a h => (newBlk_byte hC hnbG h).1) hXr
    (fun a h => (hGw a h).imp (hcl a) id) hcv (hbd st2.data)
  refine ⟨hce, (fun c hc => by cases hc), hfr2, hal, hbd', hcov, ?_⟩
  refine ⟨?_, hX σ s sk _ hat hsk hq hat2⟩
  show Held rt σ0 m0 F Q r' (padF _) _ st2.data
  rw [hpad st2.data]
  refine ⟨hdf2, hQg st2.data, hpk, σ', s', hrt2, hperm2, fun x hx => ?_, hat'⟩
  have hxl := hperm2.mem_iff.mpr (List.mem_append_left _ hx)
  refine ⟨(hrt2.1.2.1.2.2 x hxl).1, (hrt2.1.2.1.2.2 x hxl).2.1, fun i hi => ⟨?_, hrt2.1.2.1.1 x hxl i hi⟩⟩
  -- each block: one of `K`, or handed out of the runtime's memory, unmapped memory or `gone`
  have hx' : x ∈ K ∨ x ∈ bs := by
    rcases List.mem_append.mp hx with hx | hx
    · exact .inl (List.mem_append_left _ hx)
    have := hs'.mem_iff.mp hx
    simp only [List.mem_append] at this
    rcases this with h | h | h
    · exact .inr h
    · exact .inl (List.mem_append_right _ (List.mem_append_left _ h))
    · exact .inl (List.mem_append_right _ (List.mem_append_right _ h))
  rcases hx' with hx' | hx'
  · exact ((hnbK' x hx').2.2 i hi).1
  · rcases hH x hx' i hi with h | h | h
    · exact hrt.2 _ h
    · exact hk0.isNoneRt h
    · exact (newBlk_byte hC hnbG h).1

/-- **`malloc(sz)` from a cut `A` to `B`**, its result the ghost `j` at `B`: `HMal`. The size is RDI's value at the
call; `B` keeps `A`'s first `p` regions, those of `A` from `N` on blocks the code is filling or the records'. The
blocks the code is filling are named by ghosts the call keeps (`padF`, `hpad`). -/
theorem held_mallocX (hmal : MallocSpec rt Sr) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {A B : Cut2} {p : Nat}
    (hBl : B.rs.length ≤ p) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop} {r : GRecs}
    {pad : List (BitVec 64 × Nat)} {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own))
        (hstd : RegsOk F N σ0 S m0 A g)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" B.i)) (hF : Held rt σ0 m0 F P r pad g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s → BlkIn N A g (pad ++ s.blocks r))
    {σs : List (Nat × Sym)} {j : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [(.rax, j)] [] A B p Sy lim [] [] = true)
    (hcv : (A.dirty ++ lim ++ []).all (coveredP σs (exOf [(.rax, j)] []) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {sz : Nat} (hrdi : (reg st1.data .rdi).toNat = sz) (h8 : 8 ≤ sz)
    (hrec2 : RecsIn F r)
    (hbd : ∀ d2, ∀ q ∈ B.bounds,
      (q.1.eval (B.envAt k (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) d2)).toNat < q.2)
    (hj : ∀ d2, gC σs [(.rax, j)] [] (A.envAt k g st.data) d2 j = reg d2 .rax)
    (hpad : ∀ d2, padF (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2) = pad)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Q (gC σs [(.rax, j)] [] (A.envAt k g st.data) d2))
    {X : MachineData → Prop}
    (hX : ∀ s (d2 : MachineData), GAt r st1.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s →
      (∀ q ∈ r.recs, Same st1.data.dmem d2.dmem (off (rspOf m0 - BitVec.ofNat 64 F) q.1)
        (off (rspOf m0 - BitVec.ofNat 64 F) q.1) q.2) → Agree st1.data.dmem d2.dmem (s.blocks r) → X d2) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B
        (fun g' d => (HMal rt σ0 m0 F Q r (padF g') j sz g' d ∧ X d)) g' st2 (rtRel σ0.own)) st1 := by
  obtain ⟨hdf, -, hpk, σ, s, hrt, hperm, hnb, hat⟩ := hF
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = (rspOf m0 - BitVec.ofNat 64 F) := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  refine Eventually.mono (At2.call hA hm hpc (hmal σ)
    ⟨callee_rtPre_rt hC hSr hrsp1 hk0 hrt, by rw [hrdi]; omega, hdf⟩ rfl
    (σ := σs) (res := [(.rax, j)]) (resM := []) (p := p) (lim := lim) (clim := [])
    (cp := []) (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (H' := Hp σ0 m0) (P' := fun g' d => (HMal rt σ0 m0 F Q r (padF g') j sz g' d ∧ X d)) hok ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ', hal⟩, hdf2⟩
  rw [hrdi] at hal
  have hpost := hal.1
  have hown2 : ∀ a, σ'.own a → σ.own a ∨ (st1.data.dmem.get? a).isNone := fun a h => by
    rcases hpost.2.2.2.2.1 a h with h | h | h
    · exact .inl h
    · exact .inr h
    · exact h.elim
  have hrt2 : RtOk rt σ0 m0 σ' st2.data := ⟨hpost.rtAt, fun a h =>
    (hown2 a h).elim (hrt.2 a) (fun h => hk0.isNoneRt h), hrt.hole.trans hal.2.2,
    hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩
  have hnb2 : ∀ x ∈ pad ++ s.blocks r, NewBlk σ0 m0 σ' st2.data x.1 x.2 := fun x hx =>
    (hnb x hx).step_rt hpost.keep hown2 fun i hi => ((hnb x hx).2.2 i hi).2
  have hag : Agree st1.data.dmem st2.data.dmem (pad ++ s.blocks r) := fun p hp => hpost.2.2.2.1 p fun h => by
    have hb := newBlk_byte hC hnb hp
    rcases h with h | h | h | h
    · exact hb.2.1 h
    · exact hb.2.2.1 (callee_out hC hSr hrsp1 h).2.2
    · exact h
    · rw [Option.isNone_iff_eq_none.mp h] at hb
      exact absurd hb.2.2.2 (by simp)
  have hrs : ∀ q ∈ r.recs, Same st1.data.dmem st2.data.dmem (off (rspOf m0 - BitVec.ofNat 64 F) q.1)
      (off (rspOf m0 - BitVec.ofNat 64 F) q.1) q.2 := fun q hq i hi => hpost.2.2.2.1 _ fun h => by
      have hj' : q.1 + i < F + 8 := by have := hrec2 q hq; omega
      have ha : off ((rspOf m0 - BitVec.ofNat 64 F)) q.1 + BitVec.ofNat 64 i =
          (rspOf m0 - BitVec.ofNat 64 F) + BitVec.ofNat 64 (q.1 + i) := by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [ha] at h
      have hfb := frame_byte hC hj'
      rcases h with h | h | h | h
      · exact frame_not_own hC hrt (frame_in hC hj').1 (frame_in hC hj').2 h
      · exact frame_scratch hC hSr hrsp1 hj' h
      · exact h
      · have := hk0.getRt hfb.2.1 hfb.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  have hat2 : GAt r st2.data.dmem ((rspOf m0 - BitVec.ofNat 64 F)) s :=
    hat.move (hag.mono fun x hx => List.mem_append_right _ hx) hrs
  obtain ⟨hce, hfr, hal', hbd', hcov⟩ := held_after hC hSr hBl hBal hA hstd hk1 hrsp1 hrt hpost
    (L := pad ++ s.blocks r) hnb (hbl s hat)
    (X := fun _ => False) (fun _ h => h.elim) (fun _ _ _ _ _ _ h => h) (clim := []) (fun a h => h.elim) hcv
    (hbd st2.data)
  refine ⟨hce, (fun c hc => by cases hc), hfr, hal', hbd', hcov, ?_⟩
  refine ⟨?_, hX s _ hat hrs (hag.mono fun x hx => List.mem_append_right _ hx)⟩
  show HMal rt σ0 m0 F Q r (padF _) j sz _ st2.data
  unfold HMal
  rw [hj st2.data, hpad st2.data]
  rcases hal.2 with ⟨h0, hl2⟩ | ⟨h0, hH, hal8, hl2⟩
  · exact .inl ⟨h0, hdf2, hQ st2.data, hpk, σ', s, hrt2, by rw [hl2]; exact hperm, hnb2, hat2⟩
  · have h8' : (reg st2.data .rax).toNat % 8 = 0 := hal8 3 (by decide) h8
    refine .inr ⟨h0, hdf2, hQ st2.data, fun x hx => ?_, σ', s, hrt2, ?_, fun x hx => ?_, hat2⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hpk x hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨h0, h8'⟩
    · rw [hl2]
      simp only [List.append_assoc, List.cons_append] at hperm ⊢
      exact (hperm.cons _).trans List.perm_middle.symm
    · simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hnb2 x (List.mem_append_left _ hx)
      · exact newBlk_of_handed_rt hk0 hrt.2 hH
      · exact hnb2 x (List.mem_append_right _ hx)

end

end

end ProverAsm.Bus.X64.LayoutTables.Placed
