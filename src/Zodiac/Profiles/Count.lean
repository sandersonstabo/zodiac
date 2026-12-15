import Zodiac.Profiles.Pairing

namespace Zodiac.Profiles

open Counting

theorem general : General := by
  intro cells nd t p
  let F := fun a (s : Cells × Edges) => a = s.1 ∧
    ∃ xs, Pick (rest cells a) (2*p) xs ∧ Matching p xs s.2
  have parts : ∀ a, Pick cells t a →
      Size (F a) (combinations (cells.length-t) (2*p) * ways p) := by
    intro a h
    have d : (rest cells a).Nodup := List.filter_sublist.nodup nd
    have part := submatching (rest cells a) d p
    rw [leftover h.1 nd,h.2] at part
    have img := part.image (Prod.mk a) (fun _ _ _ _ eq => (Prod.mk.inj eq).2)
    apply img.transport
    rintro ⟨x,e⟩
    constructor
    · rintro ⟨z,h,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨rfl,h⟩
    rintro ⟨rfl,h⟩
    exact ⟨e,h,rfl⟩
  have all := fiber (choose cells nd t) F parts
    (fun _ _ _ _ _ h k => h.1.trans k.1.symm)
  apply all.transport
  intro s
  constructor
  · rintro ⟨a,h,rfl,sub⟩
    exact ⟨h,sub⟩
  rintro ⟨h,sub⟩
  exact ⟨s.1,h,rfl,sub⟩

theorem thirteen : Thirteen := by
  have h := general (List.range 13) List.nodup_range 3 3
  rw [show combinations (List.range 13).length 3 *
    (combinations ((List.range 13).length-3) (2*3)*ways 3) = 900900 by decide +kernel] at h
  exact h

end Zodiac.Profiles
