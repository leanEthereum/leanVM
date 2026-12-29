module

public import ProverAsm.Bus.X64.LayoutTables.AddScaled.ParentSplit

/-!
# `Form::add_scaled`: the full parent's copies into its new node

The full parent `p` (region 6) copies its keys, values and edges past the middle into the new node `b`
(region 7) with `memcpy` (`us3`, `us4`, `us7`). `copy_call` is such a call from the frame: memory changes on the
stack and at the copy's bytes in `b`, the source in `p` kept.
-/

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq load_usize)
open ProverX64V3Clmul.Verifier.FormAddScaled

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **A `memcpy` of `n` bytes from `p` (region 6) into the new node `b` (region 7)**, from the frame: at `B`, with
memory changed on the stack and at the copy's bytes, the source kept, `B`'s facts `P'`. -/
theorem copy_call {Sr : Nat} (hcpy : MemcpySpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0) {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) A P g' st (rtRel σ0.own)) (hc : Std0 A = true)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g' st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g' st.data) k st1 (.call "memcpy" B.i))
    (hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 368)
    (hs1 : SameOutside st.data.dmem st1.data.dmem (scratchRet m0 S)) (hdf1 : st1.data.df = false)
    {σ : RtState} {bl : List (BitVec 64 × Nat)} (hWM : WorldM rt σ0 m0 tf σ bl st.data)
    (hk0 : KeptRel (rtRel σ0.own) m0.dmem st.data.dmem) {pa b : BitVec 64} (hpb : (pa, 640) ∈ bl) (hbb : (b, 640) ∈ bl)
    (hab : Apart b 640 pa 640) (e6 : (A.envAt k g' st.data).regions[6]? = some (pa, 640))
    (e7 : (A.envAt k g' st.data).regions[7]? = some (b, 640)) (hAr : A.rs.length = 8)
    {o o' n N : Nat} (hoN : o + N ≤ 640) (hnN : n ≤ N) (ho' : o' + n ≤ 640) (ho1 : o < 640) (ho1' : o' < 640)
    (hrdi : reg st1.data .rdi = off b o) (hrsi : reg st1.data .rsi = off pa o') (hrdx : (reg st1.data .rdx).toNat = n)
    {σc : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σc [] [] A B 8 Sy lim [(7, o, o + N)] [] = true)
    (hcov : (A.dirty ++ lim ++ [(7, o, o + N)]).all (covered σc (exOf [] []) A B) = true) (hBr : B.rs.length ≤ 8)
    (hK : ∀ st2 : MachineState,
      BytesAt st2.data.dmem (off b o) (NativeRustcX64.bytesOf st.data.dmem (off pa o') n) →
      SameOutside st.data.dmem st2.data.dmem (fun q => scratchRet m0 S q ∨ InRange (off b o) n q) →
      Kept st.data.dmem st2.data.dmem → st2.data.df = false →
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σc [] [] (A.envAt k g' st.data) st2.data) st2.data) =
        (B.envAt k (gC σc [] [] (A.envAt k g' st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds,
        (q.1.eval (B.envAt k (gC σc [] [] (A.envAt k g' st.data) st2.data) st2.data)).toNat < q.2) ∧
      P' (gC σc [] [] (A.envAt k g' st.data) st2.data) st2.data)
    {pA pB : Pos} (hμ : ∀ g'' : Nat → BitVec 64, g'' 22 = g' 22 → g'' 103 = g' 103 → μ pB g'' < μ pA g')
    (h22 : sv σc 22 = .var 22) (h103 : sv σc 103 = .var 103) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'',
      At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) B P' g'' st' (rtRel σ0.own) ∧ μ pB g'' < μ pA g') st1 := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hk0.trans hk1
  have hWM1 := worldM_frame hpre hS hk0 hWM hk1 hdf1 hs1 fun q h => .inr (.inl h)
  have hnwp := worldM_nowrap hpre hWM hpb
  have hnwb := worldM_nowrap hpre hWM hbb
  have hwx : ∀ {c : BitVec 64}, (c, 640) ∈ bl → ∀ x < 640, (st1.data.dmem.get? (c + BitVec.ofNat 64 x)).isSome ∧
      ¬scratchRet m0 S (c + BitVec.ofNat 64 x) := fun hc x hx => by
    have := worldM_byte hpre hS hk01 hWM1 (.inr ⟨_, hc, Clone.inRange_add hx⟩)
    exact ⟨this.1, this.2.2⟩
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sr ∧ st1.data.df = false := by
    obtain ⟨h1, h2⟩ := memcpy_pre hpre hS hSr hk01 hrsp hnwp hnwb hab (hwx hpb) (hwx hbb) (by omega) ho'
      ho1 ho1' hrdi hrsi hrdx
    exact ⟨h1, h2, hdf1⟩
  have hrest : ∀ r, 6 ≤ r → ∀ b' sz, (A.envAt k g' st.data).regions[r]? = some (b', sz) → ∀ i < sz,
      ¬σ.own (b' + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b' + BitVec.ofNat 64 i) ∧ ¬False := by
    intro r h6 b' sz hr i hi
    have : r < 8 := by have := regions_lt (B := A.toCut) (g' := g') hr; omega
    have hb : (b', sz) ∈ bl := by
      obtain rfl | rfl : r = 6 ∨ r = 7 := by omega
      · rw [e6, Option.some.injEq] at hr; rw [← hr]; exact hpb
      · rw [e7, Option.some.injEq] at hr; rw [← hr]; exact hbb
    obtain ⟨-, h1, h2⟩ := worldM_byte hpre hS hk01 hWM1 (.inr ⟨_, hb, Clone.inRange_add hi⟩)
    exact ⟨h1, h2, id⟩
  refine Eventually.mono (At2.call hA hm hpc hcpy hPc rfl (B := B) (σ := σc) (res := []) (resM := [])
    (p := 8) (lim := lim) (clim := [(7, o, o + N)]) (cp := []) (H' := Hp σ0 m0) (P' := P')
    (Rc := scratch st1.data Sr) hok ?_) fun st2 h => ⟨_, h,
      hμ _ ((gC_gok σc [] [] _ st2.data 22 (by simp [exOf])).trans (by rw [h22]; rfl))
        ((gC_gok σc [] [] _ st2.data 103 (by simp [exOf])).trans (by rw [h103]; rfl))⟩
  intro st2 ⟨hq, hdf2⟩
  obtain ⟨hby, hs12, hk12, hsv⟩ := memmove_post hpre hS hSr hrsp (fun x hx => (hwx hbb x hx).2) (o := o)
    (by omega) hrdi hrsi hrdx hq
  -- the source, in `p`, kept since `st`
  have hsrc : ∀ t < n, st2.data.dmem.get? (off pa o' + BitVec.ofNat 64 t) =
      st.data.dmem.get? (off pa o' + BitVec.ofNat 64 t) := fun t ht => by
    rw [off, addr_add]
    have hsr := (hwx hpb (o' + t) (by omega)).2
    refine (hs12 _ fun h => h.elim (fun h => hsr (callee_out hC hSr hrsp h).2.2) fun h => ?_).trans
      (hs1 _ hsr)
    exact not_inRange_of_apart hnwp hnwb (apart_symm hab) (show o' + t < 640 by omega)
      (Clone.inRange_sub (o := o) (n := 640) h (by omega) (by decide))
  have hby' : BytesAt st2.data.dmem (off b o) (NativeRustcX64.bytesOf st.data.dmem (off pa o') n) := by
    intro j hj
    have hj' : j < n := by simpa [NativeRustcX64.bytesOf] using hj
    rw [hby j (by simpa [NativeRustcX64.bytesOf] using hj')]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    have e := hs1 (off pa o' + BitVec.ofNat 64 j) fun h =>
      (hwx hpb (o' + j) (by omega)).2 (by rw [off, addr_add] at h; exact h)
    rw [e]
  have hs02 : SameOutside st.data.dmem st2.data.dmem (fun q => scratchRet m0 S q ∨ InRange (off b o) n q) :=
    (hs1.trans hs12).mono fun q hq => by
      rcases hq with h | h | h
      · exact .inl h
      · exact .inl (callee_out hC hSr hrsp h).2.2
      · exact .inr h
  obtain ⟨hal, hbd, hP⟩ := hK st2 hby' hs02 (hk1.trans hk12) hdf2
  have hdst : ∀ q, InRange (off b o) n q → InLim (A.envAt k g' st.data) [(7, o, o + N)] q := fun q hq => by
    obtain ⟨h1, h2⟩ := (inRange_off_iff hnwb ho1 (by omega)).mp hq
    dsimp only at h1 h2
    exact ⟨_, List.mem_singleton_self _, b, 640, e7, show b.toNat + o ≤ q.toNat by omega,
      show q.toNat < b.toNat + (o + N) by omega⟩
  refine ⟨⟨hs12.mono fun q hq => hq.elim (fun h => .inr (.inl h)) fun hq' => .inl (hdst q hq'),
      fun q hq => .inl (callee_out hC hSr hrsp hq).1,
      fun r b' sz hr j hj hrc => call_apart0 hpre hS hA hc hSr hWM1.1 hrsp (G := fun _ => False)
        (fun _ h => h.elim) (D := st.data) hrest r b' sz hr j hj (.inr (.inl hrc)), Kept.toRel hk12, hsv⟩,
    (fun c hc => by cases hc), fresh2_none hBr, hal, hbd,
    fun q h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) hcov h))
      (fun h => .inr (.inl h)), hP⟩

/-- **The split's world now**: memory since the climb's state `d1` changed on the stack, in the new node and in
the blocks of `p` with `l` and of `r`, all the world's. -/
theorem psp_world (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {hl : Nat} {p : Node} {i : Nat}
    {cx : Path} {l : Node} {kup : KV} {r : Node} {b : BitVec 64} {d1 d : MachineData}
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [(b, 640)] g' d1) (hk : Kept d1.dmem d.dmem)
    (hdf : d.df = false) {half : Bool}
    (hs : SameOutside d1.dmem d.dmem (fun q => scratchRet m0 S q ∨ InRange b 640 q ∨
      OwnKids (p.setEdge i l) q ∨ (half = true ∧ InRegions r.blocks q))) :
    ∃ σ bl, WorldM rt σ0 m0 tf σ bl d ∧ KeptRel (rtRel σ0.own) m0.dmem d.dmem ∧ (p.addr, 640) ∈ bl ∧ (b, 640) ∈ bl ∧
      Apart p.addr 640 b 640 ∧ NoWrap p.addr 640 ∧ NoWrap b 640 ∧ (∀ x ∈ (insP p i l kup r).blocks, x ∈ bl) ∧
      Clone.BlocksOk ((insP p i l kup r).blocks ++ [(b, 640)]) := by
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, hbl⟩ := split_pb hpre hU
  obtain ⟨_, _, -, -, hbo, -, -⟩ := up_insP_ws hpre hU
  obtain ⟨hie, hel, -⟩ := up_head hU
  have hP := insP_parts hel hie l kup r
  have hsz : Node.size (p.setEdge i l).edges = 640 := by
    obtain ⟨a, ks, es⟩ := p
    exact size_ne fun h0 => by
      have : i < es.length := hie
      have := congrArg List.length h0
      simp only [Node.setEdge, Node.edges, List.length_set, List.length_nil] at this
      omega
  have hin : ∀ q, OwnKids (p.setEdge i l) q ∨ InRegions r.blocks q → InRegions bl q := by
    rintro q (h | ⟨x, hx, hr⟩)
    · obtain ⟨x, hx, hr⟩ := ownKids_in hsz h
      exact ⟨x, hbl x (hP.mem_iff.mpr (List.mem_append_left _ hx)), hr⟩
    · exact ⟨x, hbl x (hP.mem_iff.mpr (List.mem_append_right _ (List.mem_append_right _ hx))), hr⟩
  refine ⟨σ, bl, worldM_frame hpre hS hk0 hWM hk hdf hs fun q hq => ?_, hk0.trans hk, hpb, hbb, hap, hnwp, hnwb, hbl,
    hbo⟩
  rcases hq with h | h | h | ⟨-, h⟩
  · exact .inr (.inl h)
  · exact .inl ⟨_, hbb, h⟩
  · exact .inl (hin q (.inl h))
  · exact .inl (hin q (.inr h))

end

/-! ## The keys and values copied -/

/-- `24 · x` as the code computes it, `8x` cut to 32 bits. -/
theorem x24t : ∀ j < 12,
    BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)))
      (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8)))
        (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * j) := by
  decide +kernel

/-- The middle key going up: its capacity (137), pointer (134) and length (140). -/
abbrev MidKey (p : Node) (i : Nat) (g' : Nat → BitVec 64) : Prop :=
  ∃ h : midOld i < p.keys.length, g' 137 = BitVec.ofNat 64 p.keys[midOld i].1.cap ∧ g' 134 = p.keys[midOld i].1.ptr ∧
    g' 140 = BitVec.ofNat 64 p.keys[midOld i].2.1.length

/-- `us4`, `us5`: the parent intact, the new node's header, its keys (and `vals`, values) copied past the middle;
`24 · mid` (138), the copies' size (139). -/
abbrev CCopy (vals : Bool) : SpC := fun p i cx l _ _ g' d =>
  NodeAt d ((g' 103).toNat + 1) (parOf cx) (p.setEdge i l) ∧ UsizeAt d (g' 130) 0 ∧
    WordAt d (off (g' 130) 538) 2 (10 - midOld i) ∧ Copied d p.addr (g' 130) (midOld i) 8 ∧
    (vals = true → Copied d p.addr (g' 130) (midOld i) 272) ∧ (g' 138).toNat = 24 * midOld i ∧
    (g' 139).toNat = 24 * (10 - midOld i) ∧ MidKey p i g'

/-- `24 · mid` (138) from the middle (133). -/
abbrev s138 : Sym :=
  .bin .add .W64 (.un .trunc .W32 (.bin .mul .W64 (.var 133) (.lit 8)))
    (.bin .mul .W64 (.un .trunc .W32 (.bin .mul .W64 (.var 133) (.lit 8))) (.lit 2))

/-- The ghosts `us3 → us4` sets: the middle key's length (140), `24 · mid` (138), the copies' size (139). -/
abbrev σUs4 : List (Nat × Sym) :=
  [(140, .loadx 6 24 (.bin .mul .W64 (.var 135) (.lit 8)) 8), (138, s138),
    (139, .bin .add .W64 (.bin .shl .W64 (.var 136) (.lit 3))
        (.bin .mul .W64 (.bin .shl .W64 (.var 136) (.lit 3)) (.lit 2)))]

sym_walk wUs3 := run code jt cuts us3.i us3.S
sym_walk wUs4 := run code jt cuts us4.i us4.S

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData} {g' : Nat → BitVec 64} {st : MachineState}

/-- **The new node's header and a copy kept**: memory changed on the stack and in the copy's bytes of `b` past its
first word, below its length word; the parent with `l` intact. -/
theorem head_keep (hpre : AddScaledPre rt S σ0 f g tf tg m0) (hS : 368 ≤ S) {hl : Nat} {p : Node} {i : Nat}
    {cx : Path} {l : Node} {kup : KV} {r : Node} {b : BitVec 64} {d1 : MachineData} {d d' : DataMem}
    (hU : Up rt S σ0 m0 f g tf tg hl ((p, i) :: cx) l kup r [(b, 640)] g' d1) {o n : Nat} (ho : 8 ≤ o)
    (hon : o + n ≤ 538) (hs : SameOutside d d' (fun q => scratchRet m0 S q ∨ InRange (off b o) n q))
    {par : Option (BitVec 64 × Nat)} {h L : Nat} (hn : NodeAt d (h + 1) par (p.setEdge i l))
    (hu0 : UsizeAt d b 0) (hw : WordAt d (off b 538) 2 L) :
    NodeAt d' (h + 1) par (p.setEdge i l) ∧ UsizeAt d' b 0 ∧ WordAt d' (off b 538) 2 L := by
  obtain ⟨σ, bl, hWM, hk0, -, hbb, -, -, hnwb, -⟩ := split_pb hpre hU
  have hoff := split_off hpre hS hU
  have hb : ∀ t, t < 640 → (t < o ∨ o + n ≤ t) → d'.get? (b + BitVec.ofNat 64 t) = d.get? (b + BitVec.ofNat 64 t) :=
    fun t ht ht' => hs _ fun h => h.elim (fun h => (worldM_byte hpre hS hk0 hWM (.inr ⟨_, hbb,
      Clone.inRange_add ht⟩)).2.2 h) fun h => by
        rw [inRange_off_iff hnwb (by omega) (by omega), toNat_add_ofNat _ _ (by unfold NoWrap at hnwb; omega)] at h
        omega
  refine ⟨Clone.nodeAt_congr _ hn fun q hq => hs q fun h => ?_, UsizeAt.of_eq hu0 fun t ht => hb t (by omega)
    (.inl (by omega)), WordAt.of_agree hw fun t ht => by rw [off, addr_add]; exact hb _ (by omega) (.inr (by omega))⟩
  have := hoff q (.inl (not_not.mp hq))
  exact h.elim this.1 fun h => this.2 (Clone.inRange_sub (o := o) (n := 640) h (by omega) (by decide))

/-- **The parent's keys past the middle copied** (`us3`): the keys' `memcpy` into the new node, on to `us4`. -/
theorem us3_step (hp : Placed code k) {Sr : Nat} (hcpy : MemcpySpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us3 (PSp rt S σ0 m0 f g tf tg false CHead) g' st
        (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us4
      (PSp rt S σ0 m0 f g tf tg false (CCopy false)) g'' st' (rtRel σ0.own) ∧ μ (.us 4) g'' < μ (.us 3) g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 us3 = true := by decide +kernel
  obtain ⟨h130, ⟨a, ks, es⟩, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, hlen, g111, hSI, hk, hdf, hs, hn, hu0,
    hw538, g135, g136, hmk, g137, g134⟩ := hA.p
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, -, -⟩ := psp_world hpre hS hU hk hdf hs
  set mid := midOld i with hmid
  have hmb := midOld_bounds i
  have g133 : (g' 133).toNat = mid := hSI.1
  set env := us3.envAt k g' st.data with henv
  have e6 : env.regions[6]? = some (g' 100, 640) := rfl
  have e7 : env.regions[7]? = some (g' 130, 640) := rfl
  have hb6 : env.base 6 = a := (Env.base_eq e6).trans g100
  have hb7 : env.base 7 = g' 130 := Env.base_eq e7
  -- the middle key's length
  have hn' : NodeAt st.data.dmem ((g' 103).toNat + 1) (parOf cx) (.mk a ks (es.set i l)) := hn
  rw [NodeAt.eq_def] at hn'
  obtain ⟨⟨-, -, u16, -⟩, -⟩ := (hn'.2.2.2.1 _ hmk).1
  rw [off_add, show 8 + 24 * mid + 16 = 24 + 8 * (3 * mid) by omega] at u16
  replace hlen : ks.length = 11 := hlen
  have e133 : g' 133 = BitVec.ofNat 64 mid := by rw [← g133, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUs3 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  have hs1 := frame_same hS hC hA hc hm (lim := [(0, 0, 8), (0, 160, 168), (0, 56, 64), (0, 88, 96), (0, 40, 48)])
    (by decide +kernel) (by decide +kernel)
  have hrdi : reg st1.data .rdi = off (g' 130) 8 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 7 8) (by decide +kernel)]
    show env.base 7 + BitVec.ofInt 64 8 = _
    rw [hb7]; rfl
  have hrsi : reg st1.data .rsi = off a (8 + 24 * (mid + 1)) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.bin .add .W64 (.lit 24) (.bin .add .W64 (.ptr 6 8) s138))
      (by decide +kernel)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BinOp.apply .add .W64 (env.base 6 + BitVec.ofInt 64 8)
      (s138.eval env)) = _
    have : s138.eval env = BitVec.ofNat 64 (24 * mid) := by
      show BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (g' 133) (BitVec.ofNat 64 8)))
        (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (g' 133) (BitVec.ofNat 64 8)))
          (BitVec.ofNat 64 2)) = _
      rw [e133, x24t mid (by omega)]
    rw [this, hb6, add_eq, add_eq, off, show 8 + 24 * (mid + 1) = 24 + 8 + 24 * mid by omega, BitVec.ofNat_add,
      BitVec.ofNat_add, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl]
    ac_rfl
  have hrdx : (reg st1.data .rdx).toNat = 24 * (10 - mid) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.bin .add .W64 (.bin .shl .W64 (.var 136) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.var 136) (.lit 3)) (.lit 2))) (by decide +kernel)]
    show (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g' 136) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (g' 136) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat = _
    rw [(x24_eq (x := g' 136) (by omega)).2, BitVec.toNat_ofNat, g136, Nat.mod_eq_of_lt (by omega)]
  refine copy_call hcpy hSr hpre hA hc hm hpc hrsp hs1 ((df_leaf hm).trans hdf) hWM hk0
    (B := us4) (P' := PSp rt S σ0 m0 f g tf tg false (CCopy false)) (pA := .us 3) (pB := .us 4)
    (hμ := fun _ h22 h103 => mu_cl h22 h103 rfl rfl rfl (by decide) (by decide)) (h22 := rfl) (h103 := rfl)
    (pa := a) (b := g' 130) hpb hbb (apart_symm hap) (by rw [e6, g100]; rfl) e7 rfl (o := 8) (N := 144)
    (by omega) (by omega) (by omega) (by omega) (by omega) hrdi hrsi hrdx (σc := σUs4)
    (lim := [(0, 0, 8), (0, 160, 168), (0, 56, 64), (0, 88, 96), (0, 40, 48)]) (by decide +kernel)
    (by decide +kernel) (le_refl _) fun st2 hby hs2 hk2 hdf2 =>
      ⟨fun q hq => by simp [us4, mk] at hq, fun q hq => by simp [us4, mk] at hq, ?_⟩
  set g'' := gC σUs4 [] [] env st2.data with hg''
  have hgs : ∀ j, g'' j = (sv σUs4 j).eval env := fun j => gC_gok σUs4 [] [] env st2.data j (by simp [exOf])
  have hg : ∀ j, j ∉ [140, 138, 139] → g'' j = g' j := fun j hj => by
    rw [hgs, sv_of_not_mem _ (by simp at hj ⊢; omega)]; rfl
  obtain ⟨hn2, hu2, hw2⟩ := head_keep hpre hS hU (le_refl _) (by omega) hs2 hn hu0 hw538
  have hsrc : ∀ t < 24 * (10 - mid), st2.data.dmem.get? (off a (8 + 24 * (mid + 1)) + BitVec.ofNat 64 t) =
      st.data.dmem.get? (off a (8 + 24 * (mid + 1)) + BitVec.ofNat 64 t) := fun t ht => by
    rw [off, addr_add]
    refine hs2 _ fun h => h.elim (fun h => (worldM_byte hpre hS hk0 hWM (.inr ⟨_, hpb,
      Clone.inRange_add (show 8 + 24 * (mid + 1) + t < 640 by omega)⟩)).2.2 h) fun h => ?_
    exact not_inRange_of_apart hnwp hnwb hap (show 8 + 24 * (mid + 1) + t < 640 by omega)
      (Clone.inRange_sub (o := 8) (n := 640) h (by omega) (by decide))
  have hcp : Copied st2.data.dmem a (g' 130) mid 8 := copy_keep hby (fun _ _ => rfl) hsrc
  refine psp_of hpre hS hU (fun j hj => hg j (by unfold SpG UpG at hj; simp; omega)) (by rw [hg 131 (by decide)])
    h130 ⟨g100, g101, g102, hK, hlen, g111, hSI⟩ (hk.trans hk2) hdf2 ((hs.trans hs2).mono fun q hq => ?_)
    ⟨?_, ?_, ?_, ?_, fun h => absurd h (by decide), ?_, ?_, hmk, ?_, ?_, ?_⟩
  · rcases hq with h | h | h
    · exact h
    · exact .inl h
    · exact .inr (.inl (Clone.inRange_sub (o := 8) (n := 640) h (by omega) (by decide)))
  · rw [hg 103 (by decide)]; exact hn2
  · rw [hg 130 (by decide)]; exact hu2
  · rw [hg 130 (by decide)]; exact hw2
  · rw [hg 130 (by decide)]; exact hcp
  · rw [hgs]
    show (BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (g' 133) (BitVec.ofNat 64 8)))
      (BinOp.apply .mul .W64 (UnOp.apply .trunc .W32 (BinOp.apply .mul .W64 (g' 133) (BitVec.ofNat 64 8)))
        (BitVec.ofNat 64 2))).toNat = _
    rw [e133, x24t mid (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rw [hgs]
    show (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g' 136) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (g' 136) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2))).toNat = _
    rw [(x24_eq (x := g' 136) (by omega)).2, BitVec.toNat_ofNat, g136, Nat.mod_eq_of_lt (by omega)]
  · rw [hg 137 (by decide)]; exact g137
  · rw [hg 134 (by decide)]; exact g134
  · rw [hgs]
    show env.load 6 (24 + (BinOp.apply .mul .W64 (g' 135) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [mul8_toNat (by omega), g135]
    exact load_usize (by rw [hb6]; exact u16)

/-- **The parent's values past the middle copied** (`us4`): the values' `memcpy` into the new node, on to `us5`. -/
theorem us4_step (hp : Placed code k) {Sr : Nat} (hcpy : MemcpySpec Sr) (hSr : Sr + 368 ≤ S)
    (hpre : AddScaledPre rt S σ0 f g tf tg m0)
    (hA : At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us4
      (PSp rt S σ0 m0 f g tf tg false (CCopy false)) g' st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g'', At2 k m0 368 (Out 368 (xs0 m0 tf) σ0 S m0) (Hp σ0 m0) us5
      (PSp rt S σ0 m0 f g tf tg false (CCopy true)) g'' st' (rtRel σ0.own) ∧ μ (.us 5) g'' < μ (.us 4) g') st := by
  have hS : 368 ≤ S := by omega
  have hC := ctx hpre hS
  have hc : Std0 us4 = true := by decide +kernel
  obtain ⟨h130, p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, hlen, g111, hSI, hk, hdf, hs, hn, hu0, hw538, hcp8,
    -, g138, g139, hmk⟩ := hA.p
  obtain ⟨σ, bl, hWM, hk0, hpb, hbb, hap, hnwp, hnwb, -, -⟩ := psp_world hpre hS hU hk hdf hs
  set mid := midOld i with hmid
  have hmb := midOld_bounds i
  set env := us4.envAt k g' st.data with henv
  have e6 : env.regions[6]? = some (g' 100, 640) := rfl
  have e7 : env.regions[7]? = some (g' 130, 640) := rfl
  have hb6 : env.base 6 = p.addr := (Env.base_eq e6).trans g100
  obtain ⟨h17, -⟩ := base0 hA hc
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wUs4 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hrsp := rsp_leaf hA hc hm (by decide +kernel)
  have hs1 := frame_same hS hC hA hc hm (lim := [(0, 0, 8), (0, 16, 24)]) (by decide +kernel) (by decide +kernel)
  have hrdi : reg st1.data .rdi = off (g' 130) 272 := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.ptr 7 272) (by decide +kernel)]
    show env.base 7 + BitVec.ofInt 64 272 = _
    rw [Env.base_eq e7]; rfl
  have hrsi : reg st1.data .rsi = off p.addr (272 + 24 * (mid + 1)) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.bin .add .W64 (.lit 296) (.bin .add .W64 (.var 138) (.ptr 6 0)))
      (by decide +kernel)]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 296)
        (BinOp.apply .add .W64 (g' 138) (env.base 6 + BitVec.ofInt 64 0)) = _
    rw [add3_off (by decide), hb6, g138, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      show 296 + 24 * mid = 272 + 24 * (mid + 1) by omega]
  have hrdx : (reg st1.data .rdx).toNat = 24 * (10 - mid) := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.var 139) (by decide +kernel)]
    exact g139
  refine copy_call hcpy hSr hpre hA hc hm hpc hrsp hs1 ((df_leaf hm).trans hdf) hWM hk0
    (B := us5) (P' := PSp rt S σ0 m0 f g tf tg false (CCopy true)) (pA := .us 4) (pB := .us 5)
    (hμ := fun _ h22 h103 => mu_cl h22 h103 rfl rfl rfl (by decide) (by decide)) (h22 := rfl) (h103 := rfl)
    (pa := p.addr) (b := g' 130) hpb hbb (apart_symm hap) (by rw [e6, g100]) e7 rfl (o := 272) (N := 144)
    (by omega) (by omega) (by omega) (by omega) (by omega) hrdi hrsi hrdx (σc := [])
    (lim := [(0, 0, 8), (0, 16, 24)]) (by decide +kernel) (by decide +kernel) (le_refl _)
    fun st2 hby hs2 hk2 hdf2 => ⟨fun q hq => by simp [us5, mkA, mk] at hq, ?_, ?_⟩
  all_goals have hg : gC [] [] [] env st2.data = g' := funext fun j => gC_gok [] [] [] env st2.data j (by simp [exOf])
  · intro q hq
    rw [hg]
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.mem_singleton] at hq
      subst hq
      show (g' 138).toNat < 145
      omega
    · exact alignB_bd hpre hS (c := us5) (by decide +kernel) h17 q hq
  rw [hg]
  obtain ⟨hn2, hu2, hw2⟩ := head_keep hpre hS hU (by omega) (by omega) hs2 hn hu0 hw538
  have hsrc : ∀ {o' n' : Nat}, o' + n' ≤ 640 → ∀ t < n', st2.data.dmem.get? (off p.addr o' + BitVec.ofNat 64 t) =
      st.data.dmem.get? (off p.addr o' + BitVec.ofNat 64 t) := fun ho t ht => by
    rw [off, addr_add]
    refine hs2 _ fun h => h.elim (fun h => (worldM_byte hpre hS hk0 hWM (.inr ⟨_, hpb,
      Clone.inRange_add (by omega)⟩)).2.2 h) fun h => ?_
    exact not_inRange_of_apart hnwp hnwb hap (by omega)
        (Clone.inRange_sub (o := 272) (n := 640) h (by omega) (by decide))
  have hdst8 : ∀ t < 24 * (10 - mid), st2.data.dmem.get? (off (g' 130) 8 + BitVec.ofNat 64 t) =
      st.data.dmem.get? (off (g' 130) 8 + BitVec.ofNat 64 t) := fun t ht => by
    rw [off, addr_add]
    refine hs2 _ fun h => h.elim (fun h => (worldM_byte hpre hS hk0 hWM (.inr ⟨_, hbb,
      Clone.inRange_add (show 8 + t < 640 by omega)⟩)).2.2 h) fun h => ?_
    rw [inRange_off_iff hnwb (by omega) (by omega), toNat_add_ofNat _ _ (by unfold NoWrap at hnwb; omega)] at h
    omega
  refine ⟨h130, p, i, cx, l, kup, r, d1, hU, g100, g101, g102, hK, hlen, g111, hSI, hk.trans hk2, hdf2,
    (hs.trans hs2).mono fun q hq => ?_, hn2, hu2, hw2, copy_keep hcp8 hdst8 (hsrc (by omega)),
    fun _ => copy_keep hby (fun _ _ => rfl) (hsrc (by omega)), g138, g139, hmk⟩
  rcases hq with h | h | h
  · exact h
  · exact .inl h
  · exact .inr (.inl (Clone.inRange_sub (o := 272) (n := 640) h (by omega) (by decide)))

end

end

end ProverAsm.Bus.X64.LayoutTables.AddScaled
