import Zodiac.Prefix.Opening

namespace Zodiac.Prefix

open Turns Clues Precedence Rotation

theorem lastFirst {w : Schedule} (ha : CoversAll w) (ke : w.key 'E' = 'I') (hk : w.key '[' = 'I')
    (perfect : skips w 'I' z32 = 0) (turn : jump (wheel w 'I') 'E' '[' = 0) :
    ∀ c ∈ z32.take 7, w.key c ≠ 'I' := by
  have shape : z32 = (z32.take 7 ++ ['[']) ++ z32.drop 8 := by decide +kernel
  let s := z32.take 7 ++ ['[']
  have sub : project w.key 'I' s ⊆ wheel w 'I' := by
    intro c hc
    obtain ⟨mem,letter⟩ := List.mem_filter.mp hc
    have h : c ∈ z32 := (congrArg (c ∈ ·) shape).mpr (List.mem_append_left _ mem)
    exact enter ha (List.mem_append_right _ h) (of_decide_eq_true letter)
  have off : 'E' ∉ project w.key 'I' s :=
    fun h => (by decide +kernel : 'E' ∉ z32.take 7 ++ ['[']) (List.mem_filter.mp h).1
  have ok : (gaps (wheel w 'I') (project w.key 'I' s)).sum = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.le_trans (monotone _ _ (project w.key 'I' (z32.drop 8)))
    have h : (gaps (wheel w 'I') (project w.key 'I' ((z32.take 7 ++ ['[']) ++ z32.drop 8))).sum = 0 :=
      (congrArg (fun s => skips w 'I' s = 0) shape).mp perfect
    unfold project at h
    rw [List.filter_append] at h
    exact Nat.le_of_eq h
  have ordered := increasing (enter ha (by decide +kernel) ke) _ sub off ok
  unfold project s at ordered
  rw [List.filter_append,List.pairwise_append] at ordered
  intro c hc key
  have lt := ordered.2.2 c (List.mem_filter.mpr ⟨hc,decide_eq_true key⟩)
    '[' (List.mem_filter.mpr ⟨by simp,decide_eq_true hk⟩)
  omega

theorem tight (w : Schedule) :
    skips w 'A' z13 + skips w 'N' z13 + skips w 'I' z13 + skips w 'I' z32 ≤ both skips w := by
  have order : Partial.alphabet = ['A','B','C','D','E','F','G','H','I','J','K','L','M',
    'N','O','P','Q','R','S','T','U','V','W','X','Y','Z'] := by decide +kernel
  simp only [both,order,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem rule {w : Schedule} {a b : List String} {r i : Nat}
    (h : anchored w a b r i) (l : both skips w ≤ 3) : w.key 'E' ≠ 'I' := by
  intro eq
  obtain ⟨p,hook,_⟩ := early h (by omega)
  have cap := tight w
  obtain ⟨av,n,_⟩ := limits _ _ _ _ p
  obtain ⟨c,hc,hit⟩ := previous h (by omega)
  obtain ⟨ak,_,nk,zk,ok,tk,mk,_⟩ := known p
  have charge : skips w 'I' z13 = 0 := by omega
  have printed : z13 = ['A','E','N','z','0','K','0','M','0','[','N','A','M'] := by decide +kernel
  simp [skips,project,printed,ak,eq,nk,zk,ok,tk,mk,hook,gaps] at charge
  exact lastFirst h.1 eq hook (by omega) charge c hc hit

theorem forced : Forced := by
  intro w a b r i h l
  obtain ⟨p,hook,off,_,start,lo,hi⟩ := early h l
  refine ⟨opening h l,start,lo,hi,hook,off,?_⟩
  intro m
  have rest := (avoid p m).2.1
  have ban := rule h m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rest ⊢
  exact fun v => v.elim (fun t => rest (.inl t))
    (fun t => t.elim ban (fun j => rest (.inr j)))

end Zodiac.Prefix
