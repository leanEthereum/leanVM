module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentFit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.AddScaled.InsCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.FormAddScaled

/-!
# `Form::add_scaled`: the key going up written into the parent with room

At `uf3` the parent's keys and values from the child's index `i` are a slot on: the code writes the key going
up at slot `i` (its header and value), then moves the edges from `i + 1` on an edge on (`memmove`, on to `uf4`)
unless `i` is the last edge (on to `uf5`). `uf4` goes on to `uf5`, where the new edge and the length are
written.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq usize_wrote)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (f g : FormRs)
  (tf tg : Option Node)

/-- `uf4`: the key going up written, the edges from `i + 1` on an edge on. -/
def PUf4 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  PFit rt S σ0 m0 f g tf tg true true true true g' d ∧ FitG g'

/-- `uf5`: as `uf4`; the new edge's slot (117), the length word (118). -/
def PUf5 (g' : Nat → BitVec 64) (d : MachineData) : Prop :=
  PFit rt S σ0 m0 f g tf tg true true true true g' d ∧ FitG g' ∧
    g' 117 = off (g' 100) (552 + 8 * (g' 110).toNat) ∧ g' 118 = off (g' 100) 538

end

/-! ## The edges -/

/-- No edge past the last to move. -/
theorem egap_end {d : DataMem} {a : BitVec 64} {es : List Node} {s : Nat} (h : EGap d a es s false)
    (hs : es.length ≤ s) : EGap d a es s true := fun j hj => by
  have := h j hj
  rw [slot_false] at this
  rwa [slot_true' (by omega)]

/-- **A `memmove` of the edges from `s` on an edge on.** -/
theorem egap_move {d d' : DataMem} {a : BitVec 64} {es : List Node} {s : Nat} (hL : es.length ≤ 11)
    (hs : s ≤ es.length) (hg : EGap d a es s false)
    (hc : BytesAt d' (off a (552 + 8 * s)) (NativeRustcX64.bytesOf d (off a (544 + 8 * s)) (8 * (es.length - s))))
    {R : BitVec 64 → Prop} (hsame : SameOutside d d' R)
    (hR : ∀ q, R q → InRange (off a (552 + 8 * s)) (8 * (es.length - s)) q ∨ ¬InRange a 640 q) :
    EGap d' a es s true := by
  intro j hj
  have hgj := hg j hj
  rw [slot_false] at hgj
  by_cases hsj : s ≤ j
  · rw [slot_true hsj]
    have hb : UsizeAt d (off (off a (544 + 8 * s)) (8 * (j - s))) es[j].addr.toNat := by
      rw [off_add, show 544 + 8 * s + 8 * (j - s) = 544 + 8 * j by omega]; exact hgj
    have := usizeAt_copied hc hb (by omega)
    rwa [off_add, show 552 + 8 * s + 8 * (j - s) = 544 + 8 * (j + 1) by omega] at this
  · rw [slot_true' (by omega)]
    refine Clone.usizeAt_congr hsame hgj fun t ht hr => ?_
    rcases hR _ hr with h | h
    · rw [off, off, addr_add] at h
      exact Clone.not_inRange_off (by omega) (by omega) (by omega) h
    · exact h (by rw [off, addr_add]; exact Clone.inRange_add (by omega))

/-- `8 · (L - i)` as the code computes it. -/
theorem edges_len : ∀ i < 12, ∀ L < 12, i ≤ L →
    BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 L) (BitVec.ofNat 64 i)) (BitVec.ofNat 64 3) =
      BitVec.ofNat 64 (8 * (L - i)) := by
  decide +kernel

/-- The key going up's slot, written: the frame word and the slot's header and value. -/
abbrev limK : List (Nat × Nat × Nat) :=
  [(6, 272, 280), (6, 264, 272), (6, 280, 288), (6, 16, 24), (6, 8, 16), (6, 0, 8)]

/-- The ghosts `uf3`, `uf4 → uf5` set: the new edge's slot, the length word. -/
abbrev σUf5 : List (Nat × Sym) :=
  [(117, .bin .add .W64 (.bin .add .W64 (.var 100) (.bin .mul .W64 (.var 110) (.lit 8))) (.lit 552)),
    (118, .bin .add .W64 (.var 100) (.lit 538))]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- **`uf5`'s regions, new**: the new edge's slot and the length word, in the parent's block. -/
theorem uf5_fresh (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {gB : Nat → BitVec 64}
    {d : MachineData} {σ : RtState} {bl : List (BitVec 64 × Nat)} (hWM : WorldM rt σ0 m0 tf σ bl d)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {a : BitVec 64} (hpb : (a, 640) ∈ bl)
    (h17 : gB 17 = rspOf m0 - BitVec.ofNat 64 368) (h5 : gB 5 = reg m0 .rdi)
    (hgot : gB 18 = gotAddr "malloc" ∧ gB 19 = gotAddr "memcpy" ∧ gB 20 = gotAddr "free" ∧
      gB 21 = gotAddr "memmove") {i : Nat} (hi : i ≤ 10) (h117 : gB 117 = off a (552 + 8 * i))
    (h118 : gB 118 = off a 538) :
    Fresh2 m0 d (Out 368 (xs0 m0 tf) σ0 S m0) uf5 gB 6 := by
  have hnw : NoWrap a 640 := worldM_nowrap hpre hWM hpb
  unfold NoWrap at hnw
  have e6 : (uf5.regions gB)[6]? = some (gB 117, 8) := rfl
  have e7 : (uf5.regions gB)[7]? = some (gB 118, 2) := rfl
  refine fresh_worldM_rw hpre hS hk0 hWM (by decide +kernel) h17 h5 hgot (fun r hr b sz hb => ?_)
    fun r r2 hr hr2 hne b sz b2 sz2 hb hb2 => ?_
  · have : r < 8 := by have := regions_lt (B := uf5.toCut) hb; have : uf5.rs.length = 8 := rfl; omega
    obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
    · rw [e6, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by decide, by decide, _, hpb, 552 + 8 * i, by omega, by rw [h117]⟩
    · rw [e7, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by decide, by decide, _, hpb, 538, by omega, by rw [h118]⟩
  · have : r < 8 := by have := regions_lt (B := uf5.toCut) hb; have : uf5.rs.length = 8 := rfl; omega
    have : r2 < 8 := by have := regions_lt (B := uf5.toCut) hb2; have : uf5.rs.length = 8 := rfl; omega
    have t117 : (gB 117).toNat = a.toNat + (552 + 8 * i) := by rw [h117, off, toNat_add_ofNat _ _ (by omega)]
    have t118 : (gB 118).toNat = a.toNat + 538 := by rw [h118, off, toNat_add_ofNat _ _ (by omega)]
    obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
    · obtain rfl : r2 = 7 := by omega
      rw [e6, Option.some.injEq, Prod.mk.injEq] at hb
      rw [e7, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart; omega
    · obtain rfl : r2 = 6 := by omega
      rw [e7, Option.some.injEq, Prod.mk.injEq] at hb
      rw [e6, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb; obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart; omega

/-- **`uf5`'s aliases**: the new edge's slot from the parent and the index, the length word. -/
theorem al_uf5 {k : Nat} {gB : Nat → BitVec 64} {D : MachineData}
    (h117 : gB 117 = off (gB 100) (552 + 8 * (gB 110).toNat)) (h118 : gB 118 = off (gB 100) 538) :
    ∀ q ∈ uf5.aliases, q.1.eval (uf5.envAt k gB D) = (uf5.envAt k gB D).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [uf5, mk, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (gB 100) (BinOp.apply .mul .W64 (gB 110) (BitVec.ofNat 64 8)) =
      gB 117 + BitVec.ofInt 64 (-552)
    rw [add_eq, mul_eq, h117, off, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show BitVec.ofInt 64 (-552) = -552 from rfl, show BitVec.ofNat 64 8 = 8 from rfl,
      show BitVec.ofNat 64 552 = 552 from rfl]
    ring
  · show gB 100 = gB 118 + BitVec.ofInt 64 (-538)
    rw [h118, off, show BitVec.ofInt 64 (-538) = -538 from rfl, show BitVec.ofNat 64 538 = 538 from rfl]
    ring

omit [Host] in
/-- `σUf5`'s ghosts: the new edge's slot and the length word, from the parent (100) and the index (110). -/
theorem σUf5_eval [Kraken.Labels] {env : Env} :
    (sv σUf5 117).eval env = off (env.vars 100) (552 + 8 * (env.vars 110).toNat) ∧
      (sv σUf5 118).eval env = off (env.vars 100) 538 := by
  refine ⟨?_, rfl⟩
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.vars 100) (BinOp.apply .mul .W64 (env.vars 110)
    (BitVec.ofNat 64 8))) (BitVec.ofNat 64 552) = _
  rw [add_eq, add_eq, mul_eq, off, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  ac_rfl

end

sym_walk wUf3 := run code jt cuts uf3.i uf3.S
sym_walk wUf4 := run code jt cuts uf4.i uf4.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The edges moved** (`uf4`): on to the new edge (`uf5`). -/
theorem uf4_step (hp : Placed code k) (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf4 (PUf4 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf5 (PUf5 rt S σ0 m0 f g tf tg) g'' st' (rtRel σ0.own) ∧
        μ (.uf 5) g'' < μ (.uf 4) g') st := by
  have hc : Std0 uf4 = true := by decide +kernel
  obtain ⟨⟨p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, g110, g111, hroom, hk, hdf, hs0, hgap, hegap, hlen,
    hpar, hkw⟩, hFG⟩ := hA.p
  obtain ⟨hie, hel, -⟩ := up_head hU
  obtain ⟨σ, bl, hWM, hk0, hpb, -, -⟩ := up_pmem hpre hS hU
  obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUf4 ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => .done _
      ⟨gOf σUf5 (uf4.envAt k g' st.data), ?_, mu_cl (x := 0) (y := 0) rfl rfl rfl rfl rfl (by decide)
          (by simp only [QB]; omega)⟩, trivial⟩
  have hmem := mem_same hm hA.wf (by decide +kernel)
  set g'' := gOf σUf5 (uf4.envAt k g' st.data) with hg''
  have hg : ∀ j, j ≠ 117 → j ≠ 118 → g'' j = g' j := fun j h1 h2 => by
    rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
  obtain ⟨e117, e118⟩ := σUf5_eval (env := uf4.envAt k g' st.data)
  have h117 : g'' 117 = off (g'' 100) (552 + 8 * (g'' 110).toNat) := by
    rw [hg 100 (by decide) (by decide), hg 110 (by decide) (by decide)]; exact e117
  have h118 : g'' 118 = off (g'' 100) 538 := by rw [hg 100 (by decide) (by decide)]; exact e118
  have h100 : g'' 100 = p.addr := (hg 100 (by decide) (by decide)).trans g100
  have h110 : (g'' 110).toNat = i := by rw [hg 110 (by decide) (by decide), g110]
  refine next_as hA hm hpc (B := uf5) (σ := σUf5) (p := 6) (lim := []) (by decide +kernel) (by decide +kernel)
    (fresh2_kept (uf5_fresh hpre hS hWM hk0 hpb ((hg 17 (by decide) (by decide)).trans h17)
      ((hg 5 (by decide) (by decide)).trans h5)
      ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
        (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩ (i := i) (by omega)
      (by rw [← hg'', h117, h100, h110]) (by rw [← hg'', h118, h100])) (hk.trans (hm.kept_ro hA.wf)))
    (al_uf5 h117 h118) (fun q hq => by cases hq) ⟨?_, ?_, h117, h118⟩
  · refine pfit_of hpre hS hU (fun j hj => hg j (by unfold UpG at hj; omega) (by unfold UpG at hj; omega))
      ⟨g100, g101, g102, hK, g110, g111, hroom⟩ (hk.trans (hm.kept_ro hA.wf)) ((df_leaf hm).trans hdf) ?_ ?_ ?_ ?_
      ?_ ?_ <;> rw [hmem]
    exacts [hs0, hgap, hegap, hlen, hpar, hkw]
  · obtain ⟨g112, g113, g116⟩ := hFG
    rw [← hg'']
    refine ⟨?_, ?_, ?_⟩ <;>
      rw [hg 110 (by decide) (by decide)] <;>
      first
        | (rw [hg 112 (by decide) (by decide)]; exact g112)
        | (rw [hg 113 (by decide) (by decide)]; exact g113)
        | (rw [hg 116 (by decide) (by decide), hg 100 (by decide) (by decide)]; exact g116)

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {hl : Nat} {ctx : Path} {l r : Node} {kup : KV} {ws : List (BitVec 64 × Nat)}
  {g' : Nat → BitVec 64} {d : MachineData}

/-- The key going up in its buffer, in the climb. -/
theorem up_keyBuf (hU : Up rt S σ0 m0 f g tf tg hl ctx l kup r ws g' d) : KeyBuf d.dmem kup := by
  obtain ⟨t, h, k, kb, m, c, T, σr, zs, d0, o, xs, ys, σ, side, pH, nd, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, hkb, -⟩ := hU
  exact hkb

end

/-- `(var 110) · 8 + 16 + (p + 544)`: the edges' `memmove`'s destination. -/
theorem edge_dst (p : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 (BinOp.apply .add .W64 p (BitVec.ofNat 64 544))
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8))) = off p (552 + 8 * (i + 1)) := by
  rw [add_eq, add_eq, add_eq, mul_eq, off, show BitVec.ofNat 64 (552 + 8 * (i + 1)) =
    BitVec.ofNat 64 16 + BitVec.ofNat 64 544 + BitVec.ofNat 64 i * BitVec.ofNat 64 8 by
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega]
  ac_rfl

/-- `(p + 544) + (var 113) · 8`: the edges' `memmove`'s source. -/
theorem edge_src (p : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .add .W64 p (BitVec.ofNat 64 544))
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 8)) = off p (544 + 8 * (i + 1)) := by
  rw [add_eq, add_eq, mul_eq, off]
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul]
  ring

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The key going up written into the parent** (`uf3`): at the last edge on to the new edge (`uf5`); else the
edges from the child's on an edge on (`memmove`), on to `uf4`. -/
theorem uf3_step (hp : Placed code k) {Sr : Nat} (hmm : MemmoveSpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf3 (PUf2 rt S σ0 m0 f g tf tg) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf5 (PUf5 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.uf 5) g'' < μ (.uf 3) g') ∨
      (∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) uf4 (PUf4 rt S σ0 m0 f g tf tg) g'' st'
          (rtRel σ0.own) ∧
        μ (.uf 4) g'' < μ (.uf 3) g'))
      st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 uf3 = true := by decide +kernel
  obtain ⟨⟨p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, g110, g111, hroom, hk, hdf, hs0, hgap, hegap, hlen,
    hpar, -⟩, hFG⟩ := hA.p
  have hP : g' 100 = p.addr ∧ g' 101 = l.addr ∧ g' 102 = r.addr ∧ UpKey kup g' ∧ (g' 110).toNat = i ∧
      (g' 111).toNat = p.keys.length ∧ p.keys.length < 11 := ⟨g100, g101, g102, hK, g110, g111, hroom⟩
  obtain ⟨g112, g113, g116⟩ := id hFG
  obtain ⟨hie, hel, -⟩ := up_head hU
  obtain ⟨σ, bl, hWM, hk0, hpb, hbufs, hhalves⟩ := up_pmem hpre hS hU
  obtain ⟨kb1, kb2, kb3, kb4, kb5⟩ := up_keyBuf hU
  have hk0' : KeptRel (rtRel σ0.own) m0.dmem st.data.dmem := hk0.trans hk
  have hnw : NoWrap p.addr 640 := worldM_nowrap hpre hWM hpb
  have hnw' := hnw
  unfold NoWrap at hnw'
  have hiL : i ≤ p.keys.length := by omega
  set L := p.keys.length with hLdef
  -- the key going up's buffer: of the world's blocks, off the parent's block
  have hkin : ∀ q, InRange kup.1.ptr (8 * kup.2.1.length) q → InRegions bl q ∧ ¬InRange p.addr 640 q := by
    intro q hq
    obtain ⟨b, hb, hin⟩ := keyBuf_in kb1 hq
    obtain ⟨hbl, hap⟩ := hhalves b (by simp [hb])
    exact ⟨⟨b, hbl, hin⟩, fun h => not_apart_of h hin hnw (worldM_nowrap hpre hWM hbl) hap⟩
  have hsr : ∀ q, InRegions bl q → ¬scratchRet m0 S q := fun q hq => (worldM_byte hpre hS hk0 hWM (.inr hq)).2.2
  have hpq : ∀ q, InRange p.addr 640 q → InRegions bl q := fun q h => ⟨_, hpb, h⟩
  -- the key's words, now
  have hkw : ∀ j (hj : j < kup.2.1.length), UsizeAt st.data.dmem (off kup.1.ptr (8 * j)) kup.2.1[j] :=
    fun j hj => Clone.usizeAt_congr hs0 (kb5 j hj) fun t ht hr => by
      have hq : InRange kup.1.ptr (8 * kup.2.1.length) (off kup.1.ptr (8 * j) + BitVec.ofNat 64 t) := by
        rw [off, addr_add]; exact Clone.inRange_add (by omega)
      rcases hr with h | h
      · exact (hkin _ hq).2 h
      · exact hsr _ (hkin _ hq).1 h
  have e110 : g' 110 = BitVec.ofNat 64 i := by rw [← g110, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e111 : g' 111 = BitVec.ofNat 64 L := by rw [← g111, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e116 : g' 116 = off p.addr (8 + 24 * i) := by rw [g116, g100, g110]
  have t116 : (g' 116).toNat = p.addr.toNat + (8 + 24 * i) := by rw [e116, off, toNat_add_ofNat _ _ (by omega)]
  set env := uf3.envAt k g' st.data with henv
  have e6 : env.regions[6]? = some (g' 116, 288) := rfl
  -- the key's slot's bytes
  let Slot : BitVec 64 → Prop := fun q =>
    (p.addr.toNat + 8 + 24 * i ≤ q.toNat ∧ q.toNat < p.addr.toNat + 32 + 24 * i) ∨
      (p.addr.toNat + 272 + 24 * i ≤ q.toNat ∧ q.toNat < p.addr.toNat + 296 + 24 * i)
  have hclsK : ∀ q, InLim env limK q → Slot q := by
    intro q ⟨qq, hq, b', sz, hb', h1, h2⟩
    simp only [limK, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [e6, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      dsimp only at h1 h2
      rw [t116] at h1 h2
      dsimp only [Slot]
      omega
  have hslotP : ∀ q, Slot q → InRange p.addr 640 q := fun q h =>
    (inRange_iff hnw).mpr (by dsimp only [Slot] at h; omega)
  -- the bytes the key's writes keep
  have hraw : ∀ y, y < 640 → (y < 8 + 24 * i ∨ 32 + 24 * i ≤ y) → (y < 272 + 24 * i ∨ 296 + 24 * i ≤ y) →
      ¬(scratchRet m0 S (p.addr + BitVec.ofNat 64 y) ∨ Slot (p.addr + BitVec.ofNat 64 y)) := by
    intro y hy h1 h2 hr
    rcases hr with h | h
    · exact hsr _ (hpq _ (Clone.inRange_add hy)) h
    · dsimp only [Slot] at h
      rw [toNat_add_ofNat _ _ (by omega)] at h
      omega
  have hout : ∀ q, ¬InRange p.addr 640 q → InRegions bl q →
      ¬(scratchRet m0 S q ∨ Slot q) := fun q h1 h2 hr => hr.elim (hsr q h2) fun h => h1 (hslotP q h)
  -- the parent's facts across the key's writes
  have hkeep : ∀ {d' : DataMem}, SameOutside st.data.dmem d' (fun q => scratchRet m0 S q ∨ Slot q) →
      Gap d' p.addr p.keys i true true ∧ EGap d' p.addr (p.edges.set i l) (i + 1) false ∧
        WordAt d' (off p.addr 538) 2 L ∧ ParAt d' p.addr (parOf cx) ∧
        ∀ j (hj : j < kup.2.1.length), UsizeAt d' (off kup.1.ptr (8 * j)) kup.2.1[j] := by
    intro d' hs
    refine ⟨gap_frame hgap hs fun j hj => ?_, fun j hj => Clone.usizeAt_congr hs (hegap j hj) fun t ht => ?_,
      Clone.wordAt_congr hs hlen fun t ht => ?_, parAt_congr hpar hs (fun t ht => hraw t (by omega) (by omega)
        (by omega)) fun t ht => ?_, fun j hj => Clone.usizeAt_congr hs (hkw j hj) fun t ht => ?_⟩
    · have hsl : slot true i j ≠ i ∧ slot true i j ≤ 10 := by unfold slot; split <;> simp_all <;> omega
      refine ⟨fun t ht => ?_, fun t ht => ?_, fun u hu => ?_⟩
      · rw [off, addr_add]; exact hraw _ (by omega) (by omega) (by omega)
      · rw [off, addr_add]; exact hraw _ (by omega) (by omega) (by omega)
      · have hb : InBufs p.keys (p.keys[j].1.ptr + BitVec.ofNat 64 u) := ⟨j, hj, Clone.inRange_add hu⟩
        exact hout _ (hbufs _ hb).2 (hbufs _ hb).1
    · have hj' : j < L + 1 := by simp at hj; omega
      rw [slot_false, off, addr_add]; exact hraw _ (by omega) (by omega) (by omega)
    · rw [off, addr_add]; exact hraw _ (by omega) (by omega) (by omega)
    · rw [off, addr_add]; exact hraw _ (by omega) (by omega) (by omega)
    · have hq : InRange kup.1.ptr (8 * kup.2.1.length) (off kup.1.ptr (8 * j) + BitVec.ofNat 64 t) := by
        rw [off, addr_add]; exact Clone.inRange_add (by omega)
      exact hout _ (hkin _ hq).2 (hkin _ hq).1
  -- the key written at its slot
  have hkeyAt : ∀ {Sy : SState} {d' : MachineData}, Match env Sy d' →
      SameOutside st.data.dmem d'.dmem (fun q => scratchRet m0 S q ∨ Slot q) →
      (∀ t < 8, findWrite 6 (0 + t) Sy.mem = some (.var 104, t)) →
      (∀ t < 8, findWrite 6 (8 + t) Sy.mem = some (.var 105, t)) →
      (∀ t < 8, findWrite 6 (16 + t) Sy.mem = some (.var 106, t)) →
      (∀ t < 8, findWrite 6 (264 + t) Sy.mem = some (.var 107, t)) →
      (∀ t < 8, findWrite 6 (272 + t) Sy.mem = some (.var 108, t)) →
      (∀ t < 8, findWrite 6 (280 + t) Sy.mem = some (.var 109, t)) →
      KeyAt d'.dmem p.addr i kup ∧ ValAt d'.dmem p.addr i kup := by
    intro Sy d' hm hs w0 w8 w16 w264 w272 w280
    obtain ⟨k1, k2, k3, k4⟩ := hK
    have u0 := usize_wrote hm e6 (o := 0) (by omega) w0
    have u8 := usize_wrote hm e6 (o := 8) (by omega) w8
    have u16 := usize_wrote hm e6 (o := 16) (by omega) w16
    rw [e116] at u0 u8 u16
    rw [off, BitVec.add_zero] at u0
    have c104 : ((Sym.var 104).eval env).toNat = kup.1.cap := by
      show (g' 104).toNat = _; rw [k1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have c105 : ((Sym.var 105).eval env).toNat = kup.1.ptr.toNat := by show (g' 105).toNat = _; rw [k2]
    have c106 : ((Sym.var 106).eval env).toNat = kup.2.1.length := by
      show (g' 106).toNat = _; rw [k3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [c104] at u0
    rw [c105] at u8
    rw [c106] at u16
    refine ⟨⟨⟨u0, u8, u16, kb1, kb2, kb3, kb4⟩, (hkeep hs).2.2.2.2⟩, ?_⟩
    have hnw24 : NoWrap (off p.addr (272 + 24 * i)) 24 := by
      unfold NoWrap; rw [off, toNat_add_ofNat _ _ (by omega)]; omega
    refine esAt_of_limbs hnw24 fun j => ?_
    have hval : ∀ (o : Nat) (v : Nat), o = 264 + 8 * v → v < 3 →
        off (g' 116) o = off p.addr (272 + 24 * i) + BitVec.ofNat 64 (8 * v) := fun o v ho hv => by
      rw [e116, off_add, ho, show 8 + 24 * i + (264 + 8 * v) = 272 + 24 * i + 8 * v by omega, ← off_add]
    match j with
    | ⟨0, _⟩ =>
      have := usize_wrote hm e6 (o := 264) (by omega) w264
      rw [hval 264 0 rfl (by decide)] at this
      rw [k4]; exact this
    | ⟨1, _⟩ =>
      have := usize_wrote hm e6 (o := 272) (by omega) w272
      rw [hval 272 1 rfl (by decide)] at this
      rw [k4]; exact this
    | ⟨2, _⟩ =>
      have := usize_wrote hm e6 (o := 280) (by omega) w280
      rw [hval 280 2 rfl (by decide)] at this
      rw [k4]; exact this
  -- the slot's dirty bytes at a cut without it: the parent's block, outer memory or the heap part
  have hdirty : ∀ {B : Cut2} {gB : Nat → BitVec 64} {D : MachineData} (q : BitVec 64) (qq : Nat × Nat × Nat)
      (b' : BitVec 64) (sz : Nat), qq.1 = 6 ∧ qq.2.2 ≤ 288 → env.regions[qq.1]? = some (b', sz) →
      b'.toNat + qq.2.1 ≤ q.toNat → q.toNat < b'.toNat + qq.2.2 →
      InLim (B.envAt k gB D) B.dirty q ∨ Hp σ0 m0 gB q ∨ Out 368 (xs0 m0 tf) σ0 S m0 q ∨ Unm m0 q := by
    intro B gB D q qq b' sz ⟨h6, hq2⟩ hb' h1 h2
    rw [h6, e6, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [t116] at h1 h2
    have hin : InRange p.addr 640 q := (inRange_iff hnw).mpr ⟨by omega, by omega⟩
    exact .inr ((worldM_out hWM (hpq q hin) (g' := gB)).elim (fun h => .inr (.inl h)) .inl)
  have hdf0 : st.data.df = false := hdf
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUf3 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcd, hpc⟩ => ?_, fun st1 ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  · -- the last edge: on to the new edge
    have c0 : (!CmpOp.apply .ult .W16 (g' 110) (g' 111)) = true := hcd.1
    rw [e110, e111, ProverAsm.Bus.X64.LayoutOf.DyingNext.cmp_ult16 (by omega) (by omega)] at c0
    have hiL' : i = L := by simp at c0; omega
    have hs : SameOutside st.data.dmem st'.data.dmem (fun q => scratchRet m0 S q ∨ Slot q) :=
      (hm.sameOutside_within hA.wf (lim := limK) (by decide +kernel)).mono fun q h => .inr (hclsK q h)
    obtain ⟨hgap1, hegap1, hlen1, hpar1, -⟩ := hkeep hs
    have hKV := hkeyAt hm hs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    have hk1 : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    set g'' := gOf σUf5 env with hg''
    have hg : ∀ j, j ≠ 117 → j ≠ 118 → g'' j = g' j := fun j h1 h2 => by
      rw [hg'', gOf, sv_of_not_mem _ (by simp; omega)]; rfl
    obtain ⟨e117, e118⟩ := σUf5_eval (env := env)
    have h117 : g'' 117 = off (g'' 100) (552 + 8 * (g'' 110).toNat) := by
      rw [hg 100 (by decide) (by decide), hg 110 (by decide) (by decide)]; exact e117
    have h118 : g'' 118 = off (g'' 100) 538 := by rw [hg 100 (by decide) (by decide)]; exact e118
    have h100 : g'' 100 = p.addr := (hg 100 (by decide) (by decide)).trans g100
    have h110 : (g'' 110).toNat = i := by rw [hg 110 (by decide) (by decide), g110]
    obtain ⟨h17, h5, h18, h19, h20, h21⟩ := base0 hA hc
    have hsplit : ∀ qq ∈ uf3.dirty ++ limK, (qq.1 = 6 ∧ qq.2.2 ≤ 288) ∨
        qq ∈ (uf3.dirty ++ limK).filter (fun qq : Nat × Nat × Nat => qq.1 != 6) := by decide +kernel
    refine .done _ (.inl ⟨g'', At2.nextOut hA hm hpc (B := uf5) (σ := σUf5) (p := 6) (lim := limK)
      (by decide +kernel)
      (fresh2_kept (uf5_fresh hpre hS hWM hk0 hpb ((hg 17 (by decide) (by decide)).trans h17)
        ((hg 5 (by decide) (by decide)).trans h5)
        ⟨(hg 18 (by decide) (by decide)).trans h18, (hg 19 (by decide) (by decide)).trans h19,
          (hg 20 (by decide) (by decide)).trans h20, (hg 21 (by decide) (by decide)).trans h21⟩ (i := i) (by omega)
        (by rw [← hg'', h117, h100, h110]) (by rw [← hg'', h118, h100])) (hk.trans hk1))
      (al_uf5 h117 h118) (fun q hq => by cases hq) ?_ ⟨?_, ?_, h117, h118⟩, mu_cl (x := 0) (y := 0) rfl rfl rfl rfl rfl
          (by decide) (by simp only [QB]; omega)⟩)
    · rintro q (⟨qq, hq, b', sz, hb', h1, h2⟩ | h')
      · rcases hsplit qq hq with hq' | hq'
        · exact hdirty q qq b' sz hq' hb' h1 h2
        · exact .inl (covered_all (σ := σUf5) (ex := []) (fun _ _ => rfl) (by decide +kernel)
              ⟨qq, hq', b', sz, hb', h1, h2⟩)
      · exact .inr (.inl h')
    · rw [← hg'']
      exact pfit_of hpre hS hU (fun j hj => hg j (by unfold UpG at hj; omega) (by unfold UpG at hj; omega)) hP
        (hk.trans hk1) ((df_leaf hm).trans hdf0) ((hs0.trans hs).mono fun q h => h.elim id fun h =>
          h.elim .inr fun h => .inl (hslotP q h)) hgap1 (egap_end hegap1 (by simp; omega)) hlen1 hpar1
        fun _ => hKV
    · obtain ⟨g112, g113, g116⟩ := hFG
      rw [← hg'']
      refine ⟨?_, ?_, ?_⟩ <;>
        rw [hg 110 (by decide) (by decide)] <;>
        first
          | (rw [hg 112 (by decide) (by decide)]; exact g112)
          | (rw [hg 113 (by decide) (by decide)]; exact g113)
          | (rw [hg 116 (by decide) (by decide), hg 100 (by decide) (by decide)]; exact g116)
  · -- the edges from the child's on, an edge on
    have c0 : (!CmpOp.apply .ult .W16 (g' 110) (g' 111)) = false := hcd.1
    rw [e110, e111, ProverAsm.Bus.X64.LayoutOf.DyingNext.cmp_ult16 (by omega) (by omega)] at c0
    have hlt : i < L := by simpa using c0
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hk0'.trans hk1
    have hrsp := rsp_leaf hA hc hm (by decide +kernel)
    have hs : SameOutside st.data.dmem st1.data.dmem (fun q => scratchRet m0 S q ∨ Slot q) :=
      (hm.sameOutside_within hA.wf (lim := (0, 0, 8) :: limK) (by decide +kernel)).mono fun q h => by
        rcases (inLim_append (l1 := [(0, 0, 8)]) (l2 := limK)).mp h with h | h
        · have hf := frame_of_lim hA (rs0_of_std hc) hS hC (lim := [(0, 0, 8)]) (by decide) h
          exact .inl (frame_stack hC hf.1 hf.2)
        · exact .inr (hclsK q h)
    obtain ⟨hgap1, hegap1, hlen1, hpar1, hkw1⟩ := hkeep hs
    have hKV := hkeyAt hm hs (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
    set E := p.edges.set i l with hE
    have hEl : E.length = L + 1 := by rw [hE, List.length_set]; omega
    -- the call's arguments
    have hrdi : reg st1.data .rdi = off p.addr (552 + 8 * (i + 1)) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .add .W64 (.lit 16) (.bin .add .W64
        (.bin .add .W64 (.var 100) (.lit 544)) (.bin .mul .W64 (.var 110) (.lit 8)))) (by decide +kernel)]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 100)
        (BitVec.ofNat 64 544)) (BinOp.apply .mul .W64 (g' 110) (BitVec.ofNat 64 8))) = _
      rw [g100, e110, edge_dst]
    have hrsi : reg st1.data .rsi = off p.addr (544 + 8 * (i + 1)) := by
      rw [show reg st1.data .rsi = _ from hm.regs .rsi (.bin .add .W64 (.bin .add .W64 (.var 100) (.lit 544))
        (.bin .mul .W64 (.var 113) (.lit 8))) (by decide +kernel)]
      show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g' 100) (BitVec.ofNat 64 544))
        (BinOp.apply .mul .W64 (g' 113) (BitVec.ofNat 64 8)) = _
      rw [g100, g113, g110, edge_src]
    have hrdx : (reg st1.data .rdx).toNat = 8 * (E.length - (i + 1)) := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx (.bin .shl .W64 (.bin .sub .W64 (.var 111) (.var 110))
        (.lit 3)) (by decide +kernel)]
      show (BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (g' 111) (g' 110)) (BitVec.ofNat 64 3)).toNat = _
      rw [e110, e111, edges_len i (by omega) L (by omega) hiL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hEl]
      omega
    have hwb1 : ∀ x < 640, (st1.data.dmem.get? (p.addr + BitVec.ofNat 64 x)).isSome ∧
        ¬scratchRet m0 S (p.addr + BitVec.ofNat 64 x) := fun x hx =>
      ⟨(hk.trans hk1) _ (worldM_byte hpre hS hk0 hWM (.inr (hpq _ (Clone.inRange_add hx)))).1,
        hsr _ (hpq _ (Clone.inRange_add hx))⟩
    have hPc : MemmovePre Sr st1.data ∧ st1.data.df = false :=
      ⟨memmove_pre hpre hS hSr hk01 hrsp hnw hwb1 (by omega) (by omega) (by omega) (by omega) hrdi hrsi hrdx,
        (df_leaf hm).trans hdf0⟩
    have hdst : ∀ q, InRange (off p.addr (552 + 8 * (i + 1))) (8 * (E.length - (i + 1))) q → InRange p.addr 640 q :=
      fun q h => Clone.inRange_sub h (by omega) (by omega)
    have hsplit : ∀ qq ∈ uf3.dirty ++ (0, 0, 8) :: limK ++ [], (qq.1 = 6 ∧ qq.2.2 ≤ 288) ∨
        qq ∈ (uf3.dirty ++ (0, 0, 8) :: limK ++ []).filter (fun qq : Nat × Nat × Nat => qq.1 != 6) := by decide +kernel
    refine Eventually.mono (At2.call hA hm hpc hmm hPc rfl (B := uf4) (σ := []) (res := []) (resM := []) (p := 6)
      (lim := (0, 0, 8) :: limK) (clim := []) (cp := [])
      (Rc := fun q => scratch st1.data Sr q ∨ InRange (off p.addr (552 + 8 * (i + 1))) (8 * (E.length - (i + 1))) q)
      (by decide +kernel) ?_) fun st2 h => .inr
          ⟨_, h, mu_cl (x := 0) (y := 0) rfl rfl rfl rfl rfl (by decide) (by simp only [QB]; omega)⟩
    intro st2 ⟨hq, hdf2⟩
    obtain ⟨hby, hs12, hk12, hsv⟩ :=
      memmove_post hpre hS hSr hrsp (fun x hx => (hwb1 x hx).2) (by omega) hrdi hrsi hrdx hq
    set g'' := gC [] [] [] env st2.data
    have hg : ∀ j, g'' j = g' j := fun j => by
      rw [show g'' j = _ from gC_gok [] [] [] env st2.data j (by simp [exOf])]; rfl
    -- what the `memmove` keeps: the parent's bytes below the edges moved, the buffers
    have hR12 : ∀ y, y < 552 + 8 * (i + 1) → ¬(scratch st1.data Sr (p.addr + BitVec.ofNat 64 y) ∨
        InRange (off p.addr (552 + 8 * (i + 1))) (8 * (E.length - (i + 1))) (p.addr + BitVec.ofNat 64 y)) := by
      intro y hy h
      rcases h with h | h
      · exact hsr _ (hpq _ (Clone.inRange_add (by omega))) (callee_out hC hSr hrsp h).2.2
      · rw [off] at h
        exact Clone.not_inRange_off (by omega) (by omega) (by omega) h
    have hR12o : ∀ q, ¬InRange p.addr 640 q → InRegions bl q → ¬(scratch st1.data Sr q ∨
        InRange (off p.addr (552 + 8 * (i + 1))) (8 * (E.length - (i + 1))) q) := fun q h1 h2 h =>
      h.elim (fun h => hsr q h2 (callee_out hC hSr hrsp h).2.2) fun h => h1 (hdst q h)
    refine ⟨⟨hs12.mono fun q hq => .inr (.inl hq),
        fun q hq => hq.elim (fun h => .inl (callee_out hC hSr hrsp h).1) fun h =>
          (worldM_out hWM (hpq q (hdst q h)) (g' := g')).elim .inl fun h => h.elim (fun h => .inl (.inl h)) .inr,
        fun r' b sz hr j hj hrc => ?_, Kept.toRel hk12, hsv⟩,
      (fun c hc => by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq => by cases hq),
      (fun q hq => by cases hq), ?_, ?_⟩
    · have hr7 : r' < 7 := by
        have := regions_lt (B := uf3.toCut) (g' := g') hr
        have : uf3.rs.length = 7 := rfl
        omega
      rcases Nat.lt_or_ge r' 6 with hr6 | hr6
      · rcases hrc with h | h
        · exact std_not_scratch hpre hS hA hc hSr hrsp hr6 hr hj h
        · exact worldM_not_std hpre hS hA hc hk0 hWM hr6 hr hj (hpq _ (hdst _ h))
      · obtain rfl : r' = 6 := by omega
        rw [show (uf3.envAt k g' st.data).regions[6]? = some (g' 116, 288) from rfl, Option.some.injEq,
          Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        rw [e116, off, addr_add] at hrc
        exact hR12 _ (by omega) hrc
    · rintro q (⟨qq, hq, b', sz, hb', h1, h2⟩ | h')
      · rcases hsplit qq hq with hq' | hq'
        · exact hdirty q qq b' sz hq' hb' h1 h2
        · exact .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel)
              ⟨qq, hq', b', sz, hb', h1, h2⟩)
      · exact .inr (.inl h')
    -- the edges moved, the rest kept
    have hegap2 := egap_move (by omega) (by omega) hegap1 hby hs12 fun q hq =>
      hq.elim (fun h => .inr fun h' => hsr q (hpq q h') (callee_out hC hSr hrsp h).2.2) .inl
    have hkeep2 : ∀ x t, x + t < 552 → ¬(scratch st1.data Sr (off p.addr x + BitVec.ofNat 64 t) ∨
        InRange (off p.addr (552 + 8 * (i + 1))) (8 * (E.length - (i + 1))) (off p.addr x + BitVec.ofNat 64 t)) :=
      fun x t h => by rw [off, addr_add]; exact hR12 _ (by omega)
    have hgap2 : Gap st2.data.dmem p.addr p.keys i true true := gap_frame hgap1 hs12 fun j hj => by
      have hsl : slot true i j ≤ 10 := by unfold slot; split <;> simp_all <;> omega
      refine ⟨fun t ht => hkeep2 _ _ (by omega), fun t ht => hkeep2 _ _ (by omega), fun u hu => ?_⟩
      have hb : InBufs p.keys (p.keys[j].1.ptr + BitVec.ofNat 64 u) := ⟨j, hj, Clone.inRange_add hu⟩
      exact hR12o _ (hbufs _ hb).2 (hbufs _ hb).1
    have hlen2 := Clone.wordAt_congr hs12 hlen1 fun t ht => hkeep2 _ _ (by omega)
    have hpar2 := parAt_congr hpar1 hs12 (fun t ht => hR12 t (by omega)) fun t ht => hkeep2 _ _ (by omega)
    have hKV2 : KeyAt st2.data.dmem p.addr i kup ∧ ValAt st2.data.dmem p.addr i kup := by
      obtain ⟨⟨hh, -⟩, hv⟩ := hKV
      refine ⟨⟨?_, fun j hj => Clone.usizeAt_congr hs12 (hkw1 j hj) fun t ht => ?_⟩,
        Clone.esAt_congr hs12 hv fun t ht => hkeep2 _ _ (by omega)⟩
      · obtain ⟨w0, w8, w16, r1, r2, r3, r4⟩ := hh
        refine ⟨Clone.usizeAt_congr hs12 w0 fun t ht => hkeep2 _ _ (by omega), ?_, ?_, r1, r2, r3, r4⟩
        · rw [off_add] at w8 ⊢; exact Clone.usizeAt_congr hs12 w8 fun t ht => hkeep2 _ _ (by omega)
        · rw [off_add] at w16 ⊢; exact Clone.usizeAt_congr hs12 w16 fun t ht => hkeep2 _ _ (by omega)
      · have hq : InRange kup.1.ptr (8 * kup.2.1.length) (off kup.1.ptr (8 * j) + BitVec.ofNat 64 t) := by
          rw [off, addr_add]; exact Clone.inRange_add (by omega)
        exact hR12o _ (hkin _ hq).2 (hkin _ hq).1
    have hs02 : SameOutside d1.dmem st2.data.dmem (fun q => InRange p.addr 640 q ∨ scratchRet m0 S q) :=
      ((hs0.trans hs).trans hs12).mono fun q hq => by
        rcases hq with ((h | h) | (h | h)) | (h | h)
        · exact .inl h
        · exact .inr h
        · exact .inr h
        · exact .inl (hslotP q h)
        · exact .inr (callee_out hC hSr hrsp h).2.2
        · exact .inl (hdst q h)
    refine ⟨pfit_of hpre hS hU (fun j _ => hg j) hP ((hk.trans hk1).trans hk12) hdf2 hs02 hgap2 hegap2 hlen2 hpar2
      fun _ => hKV2, ?_, ?_, ?_⟩
    · rw [hg, hg]; exact g112
    · rw [hg, hg]; exact g113
    · rw [hg, hg, hg]; exact g116

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
