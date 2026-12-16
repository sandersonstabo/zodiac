import Zodiac.Free.Deck

namespace Zodiac.Free

open Rotation Clues Partial Covering Turns

theorem ordinaryForms {k : Key Char} {r : Nat} (h : conforms k r)
    {a : Char} (ha : a ∉ restricted) :
    let p := project k a
    wheel (schedule k) a = p ['C'] ++ p ['9'] ++ p core ++ p ending ++ p ['K'] ∧
    p z32 = p ['C'] ++ p ['9'] ++ p core ++ p ['C'] ++ p ending ++ p ['9'] := by
  have shape : z32 = ['C'] ++ ['9'] ++ front ++ ['O'] ++ back ++ ['C'] ++ ending ++ ['9'] :=
    by decide +kernel
  have ns : 'S' ≠ a := fun eq => ha (by rw [←eq]; decide +kernel)
  have oo := signO h
  obtain ⟨_,_,n,_,o,_,_,_⟩ := Only.keys (fixed h).1
  have nv : 'M' ≠ a := fun eq => ha (by rw [←eq]; decide +kernel)
  have ov : 'O' ≠ a := fun eq => ha (by rw [←eq]; decide +kernel)
  have seq : pack = ['C'] ++ ['9'] ++ core ++ ending ++ ['K'] ++ ['N'] ++ ['0'] := by decide +kernel
  rw [ordinaryWheel _ ha]
  simp only [project,seq,shape,core,List.filter_append]
  simp [oo,ns,n,o,nv,ov]

theorem endEmpty {k : Key Char} {r : Nat} (h : conforms k r)
    {a : Char} (ha : a ∉ restricted) (eq : k 'C' = a) : project k a ending = [] := by
  obtain ⟨_,e,_,z,_⟩ := Only.keys (fixed h).1
  obtain ⟨_,_,_,_,c,_,_,later⟩ := h
  have l := later 'L' (by decide +kernel)
  have p := later 'P' (by decide +kernel)
  have w := later 'W' (by decide +kernel)
  have nv : 'N' ≠ a := fun ne => ha (by rw [←ne]; decide +kernel)
  have seq : ending = ['E','L','z','P','W'] := by decide +kernel
  subst a
  simp [project,seq,e,z,l,p,w,nv,Ne.symm c]

theorem regular {k : Key Char} {r : Nat} (h : conforms k r)
    {a : Char} (ha : a ∉ restricted) : skips (schedule k) a z32 = 0 := by
  obtain ⟨we,se⟩ := ordinaryForms h ha
  have nd : (wheel (schedule k) a).Nodup := (covers h).1.filter _
  change (gaps (wheel (schedule k) a) (project k a z32)).sum = 0
  obtain ⟨_,_,_,_,_,t,_,_⟩ := Only.keys (fixed h).1
  have c := h.2.2.2.2.2.1
  have j := h.2.2.2.2.2.2.1
  by_cases ca : k 'C' = a
  · have empty := endEmpty h ha ca
    have off : project k a ['K'] = [] := by simp [project,t,←ca,Ne.symm c]
    rw [off,empty] at we
    rw [empty] at se
    apply partialLap (ys := project k a core) nd
    rw [we,se]
    simp only [List.append_nil,List.append_assoc]
  have off : project k a ['C'] = [] := by simp [project,ca]
  rw [off] at we se
  by_cases nine : k '9' = a
  · have ex : project k a ['K'] = [] := by simp [project,t,←nine,Ne.symm j]
    rw [ex] at we
    apply partialLap (ys := project k a core ++ project k a ending) nd
    rw [we,se]
    simp only [List.append_nil,List.nil_append,List.append_assoc]
  have none : project k a ['9'] = [] := by simp [project,nine]
  rw [none] at we se
  apply partialLap (ys := project k a ['K'] ++ wheel (schedule k) a) nd
  rw [we,se]
  simp only [List.append_nil,List.nil_append,List.append_assoc]

end Zodiac.Free
