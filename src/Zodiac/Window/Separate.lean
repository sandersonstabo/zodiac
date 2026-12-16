import Zodiac.Window.Realize

namespace Zodiac.Window

open Rotation Runs Counting

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {x v : Word}

def lonely (p : SizeProfile) := Partial.alphabet.filter fun a => p a == 1

theorem enough (pad : Bool) :
    7 ≤ (lonely (small pad)).length ∧ 6 ≤ (lonely (large pad)).length ∧
    ∀ a ∈ multiple, 3 ≤ large pad a := by
  cases pad <;> decide +kernel

theorem availableSingle (bp : between pad p) (b : basic pad extend (signs.map k)) (skip : Word)
    (count : 5 + skip.length < (lonely p).length) :
    ∃ o, o ∈ Partial.alphabet ∧ p o = 1 ∧ o ∉ signs.map k ∧ o ∉ skip := by
  have nd : (lonely p).Nodup := (by decide +kernel : Partial.alphabet.Nodup).sublist List.filter_sublist
  have eligible : ∀ a ∈ ((signs.map k).take 3), 2 ≤ p a := by
    intro a ha
    have third : 3 ≤ leadingCount extend := by cases extend <;> decide +kernel
    have full := List.take_subset 3 ((signs.map k).take (leadingCount extend))
    rw [List.take_take,Nat.min_eq_left third] at full
    have hit := b.2.2.2 (full ha)
    have sub : multiple ⊆ Partial.alphabet := by decide +kernel
    have sizes := (allowed pad a (sub hit)).2.1.mp hit
    have le := bp.1 a
    unfold sharedSize at le
    omega
  apply Classical.byContradiction
  intro bad
  have sub : lonely p ⊆ (signs.map k).drop 3 ++ skip := by
    intro a ha
    obtain ⟨m,one⟩ := List.mem_filter.mp ha
    have size := eq_of_beq one
    by_cases there : a ∈ signs.map k
    · rw [← List.take_append_drop 3 (signs.map k)] at there
      rcases List.mem_append.mp there with h|h
      · have hi := eligible _ h
        omega
      exact List.mem_append_left _ h
    exact List.mem_append_right _ (Classical.byContradiction fun off => bad ⟨a,m,size,there,off⟩)
  have high := nd.length_le_of_subset sub
  rw [List.length_append,List.length_drop,b.1] at high
  omega

theorem alone {a : Char} (mem : a ∈ Partial.alphabet) (eq : p a = 1)
    (off : a ∉ signs.map k) (r : Bool) : option p k r a :=
  ⟨mem,fun h => off (List.take_subset _ _ h),.inl ⟨eq,off⟩⟩

theorem oneKey (bp : between pad p) (b : basic pad extend (signs.map k))
    (n : 6 ≤ (lonely p).length) (reserve : 3 ≤ p (k 'A') ∨ 7 ≤ (lonely p).length) :
    ∃ u, witness u extend (z13.map k) ∧ fits u p := by
  obtain ⟨o,ao,so,no,-⟩ := availableSingle bp b [] n
  have opt := alone ao so no true
  have s := simpleOf b.2.1
  have sub : multiple ⊆ Partial.alphabet := by decide +kernel
  have mem : k 'A' ∈ multiple := b.2.2.2 (by cases extend <;> exact .head _)
  have a := sub mem
  have lo : 2 ≤ p (k 'A') := by
    have tab := (allowed pad _ a).2.1.mp mem
    have le := bp.1 (k 'A')
    unfold sharedSize at le
    omega
  have result : ∃ t, arrangements extend k p o t ∧ t ∈ Partial.alphabet := by
    by_cases lots : 3 ≤ p (k 'A')
    · exact ⟨_,joined s opt lots (bp.2 _),a⟩
    obtain ⟨t,at',st,nt,ot⟩ := availableSingle bp b [o] (reserve.resolve_left lots)
    exact ⟨t,unjoined s opt (alone at' st nt false) (fun e => ot (List.mem_singleton.mpr e.symm)) lo
      (by omega),at'⟩
  obtain ⟨t,⟨g,cover,c,h,j⟩,al⟩ := result
  obtain ⟨u,w,fit,_⟩ := deliver (o := o) (n := t) bp bp bp (fun _ => Nat.le_refl _)
    (fun _ => Nat.le_refl _) b cover (by simp [a,ao,al]) (fun _ _ => ⟨rfl,rfl⟩) c h j
  exact ⟨u,w,fit⟩

theorem variableKey : Variable := by
  intro pad extend x
  refine ⟨variableUpper,?_⟩
  rintro ⟨k,b,rfl⟩
  obtain ⟨a,e,q⟩ := enough pad
  have mem : k 'A' ∈ multiple := b.2.2.2 (by cases extend <;> exact .head _)
  exact ⟨oneKey monotone.1 b (by omega) (.inr a),oneKey monotone.2.1 b e (.inl (q _ mem))⟩

end Zodiac.Window
