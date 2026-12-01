module

public import X86.Pilot.GPowNoteCall
public import X86.Pilot.GPowNoteShortRet
public meta import X86.Code.F.Note_4e443e88
public meta import X86.Sym

/-!
# `GPow::note`: the long path's return

`long`: back from `extend` (`At11`), `w11` (its bounds check passes: `len = k + 1`), `tail`, then the postcondition
from `MemB` and `TailOut`.
-/

namespace X86.Pilot.GPowN

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.RustAllocKit X86.Pilot.GPowX X86.Cfg
  X86.Code.F.Note_4e443e88 X86.Pilot.GPowNoteWalks

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The long path**: `k ≥ len`, after `extend`, the index map's step at the new power. -/
theorem long {k : Nat} (hp : Placed code k) (hgoi : Spec (Labels.label goiL) GetOrInsert.Pre GetOrInsert.PostNz)
    {m : MachineData} (hpre : Pre m) (hle : lenW m.dmem (selfOf m) ≤ upOf m) {st2 : MachineState}
    (hA : At11 k m st2) : Eventually (stepX) (Ret m) st2 := by
  have M := hA.mem
  have g := hpre.geo
  have gb := g.b
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have gp := hpre.gp
  have hup := hpre.up
  have hlen := M.len
  have hlt2 : upOf m < lenW st2.data.dmem (selfOf m) := by omega
  have hwf2 := ET_wf hpre M.gp M.aw M.wM hlt2
  have hm2 : Match (ET m st2.data) S11 st2.data := ET_match M.gp hA.rsp hA.r14 hA.rbx
  have hbx := hA.rbx
  have hl2 : (ET m st2.data).load 1 16 8 = BitVec.ofNat 64 (lenW st2.data.dmem (selfOf m)) := by
    rw [load_eq (r := 1) rfl M.gp.sMap (by decide)]
    unfold lenW
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  ok_split w11_ok with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
  walk_open hp w11 hwf2 hA.pc hm2 [hbx, hl2] [hlen, hup] as st3 hm3 hc3 hpc3
  have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 hwf2 c14
  obtain ⟨fM2, -⟩ := win_part hpre M.wM (x := B m) (n := 40) (by omega_only [gb, gw, glo])
    (by omega_only [gb, gw, glo, gtop])
  have hwd : ∀ p ∈ ws m, word st2.data.dmem (B m + BitVec.ofNat 64 p.1) = p.2 := hA.words
  have hrbx : reg st3.data .rbx = reg m .rbx := by
    rw [show reg st3.data .rbx = _ from hm3.regs .rbx _ c8]
    show (ET m st2.data).load 0 16 8 = _
    rw [load_eq (r := 0) rfl fM2 (by decide)]
    exact hwd (16, reg m .rbx) (by simp [ws])
  have hr14 : reg st3.data .r14 = reg m .r14 := by
    rw [show reg st3.data .r14 = _ from hm3.regs .r14 _ c13]
    show (ET m st2.data).load 0 24 8 = _
    rw [load_eq (r := 0) rfl fM2 (by decide)]
    exact hwd (24, reg m .r14) (by simp [ws])
  have hret : word st2.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
    have h := hwd (32, word m.dmem (rspOf m)) (by simp [ws])
    unfold B at h
    rwa [below_add] at h
  have hcap := M.gp.lenle
  have m2 : Mapped st2.data.dmem (ptrW st2.data.dmem (selfOf m) + BitVec.ofNat 64 (8 * upOf m)) 8 :=
    M.gp.pMap.shift (by omega)
  have hsi3 : reg st3.data .rsi = pw st2.data.dmem (selfOf m) (upOf m) := by
    rw [show reg st3.data .rsi = _ from hm3.regs .rsi _ c10]
    show (ET m st2.data).load 2 0 8 = _
    rw [load_eq (r := 2) rfl m2 (by decide), BitVec.add_zero]
    rfl
  have hdi3 : reg st3.data .rdi = selfOf m + BitVec.ofNat 64 24 := by
    rw [show reg st3.data .rdi = _ from hm3.regs .rdi _ c11]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (st2.data.regs.get64 .r14) = _
    rw [hA.r14]
    exact BitVec.add_comm _ _
  have hdx3 : UnOp.apply .trunc .W32 (reg st3.data .rdx) = BitVec.ofNat 64 (upOf m) := by
    rw [show reg st3.data .rdx = _ from hm3.regs .rdx _ c9]
    show UnOp.apply .trunc .W32 (UnOp.apply .trunc .W32 (st2.data.regs.get64 .rbx)) = _
    rw [GetOrInsert.trunc_trunc, hbx, trunc_ofNat (by omega)]
  have hcs3 : ∀ r, calleeSaved r = true → reg st3.data r = reg m r := by
    intro r hr
    have hmem : r ∈ ([.rbx, .rbp, .r12, .r13, .r14, .r15] : List Reg64) := by
      cases r <;> simp [X86.calleeSaved] at hr ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hrbx
    · exact (reg_all hm3 c6 (q := .rbp) (by simp)).trans hA.rbp
    · exact (reg_all hm3 c6 (q := .r12) (by simp)).trans hA.r12
    · exact (reg_all hm3 c6 (q := .r13) (by simp)).trans hA.r13
    · exact hr14
    · exact (reg_all hm3 c6 (q := .r15) (by simp)).trans hA.r15
  have hdf3 : st3.data.df = false := hm3.df.trans (hA.df.trans hpre.df)
  have hsp3 : rspOf st3.data = rspOf m := (hm3.regs .rsp _ c12).trans
    ((eval_ptr (env := ET m st2.data) (sz := 40) rfl 32).trans (by unfold B; exact below_add _ _))
  refine X86.Eventually.mono (tail hgoi hpre M.gp M.aw M.wM (by rw [M.idx.2.1]; exact hpre.il) hpc3 hd3 hsp3 hdi3
    hsi3 hdx3 hcs3 hdf3 hret) fun st4 ⟨h1, h2, hT⟩ => ⟨h1, h2, ?_⟩
  obtain ⟨gp', hIs, hgl, hnew, e8', ec', e16', hpw', hcIs', hcP', hcs', hdf'⟩ := hT
  have hmax : max (lenW m.dmem (selfOf m)) (upOf m + 1) = upOf m + 1 := Nat.max_eq_right (by omega)
  have hcN' : mN st4.data.dmem (selfOf m + BitVec.ofNat 64 56) = mN st2.data.dmem (selfOf m + BitVec.ofNat 64 56) :=
    hcIs'.1
  refine ⟨gp', by rw [hmax, e16', hlen], fun j hj => ?_, MapIs.of_st hcIs' M.crs, ?_, by rw [e8', ec']; exact M.pNew,
    by rw [hcP', hcN']; exact M.cNew, NewInN.trans hnew M.gl M.fr, M.gl.trans hgl M.fr fun _ h => h, hcs', hdf'⟩
  · rw [hmax] at hj
    rw [hpw' j (by omega), M.pv j (by omega)]
  · have hst := MapIs.step M.idx (fun hn => gp.idx.pow hn)
      (by have := gp.idx.big; show mN m.dmem _ < 2 ^ 64; omega) hIs
    rwa [M.pv _ (Nat.le_refl _)] at hst

/-- **The contract**: placed anywhere, `note(k)` grows the powers to cover `k` and puts `g^k ↦ k` in the index. -/
theorem spec {k : Nat} (hp : Placed code k) (hext : Spec (Labels.label extL) GPowX.Pre GPowX.Post)
    (hgoi : Spec (Labels.label goiL) GetOrInsert.Pre GetOrInsert.PostNz) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  exact entry hp hpre (fun st1 hm1 hpc1 hlt => short hp hgoi hpre hm1 hpc1 hlt) fun st1 hm1 hpc1 hle =>
    X86.Eventually.bind (extCall hext hpre hm1 hpc1) fun st2 hA => long hp hgoi hpre hle hA

end

end

end X86.Pilot.GPowN
