import Zodiac.Misprint.Circle
import Zodiac.Misprint.Certificates

namespace Zodiac.Misprint

theorem completePatterns : CompletePatterns :=
  ⟨fun _ hp _ _ h count => ⟨necessary h hp count,(alternatives h hp count).1⟩,attainable⟩

theorem classification : Classification := by
  refine ⟨fun _ hp _ _ h =>
    ⟨minimum h hp,fun n => ⟨necessary h hp n,forced h hp n⟩⟩,?_⟩
  intro p ok
  have use : options p 1 3 8 (eSite p) := ⟨by decide,by decide,by decide,.inl rfl⟩
  obtain ⟨f,k,h,restricted,perms⟩ := attainable p ok _ _ _ _ use
  exact ⟨permitted ok,f,k,h,perms.length_eq,restricted⟩

end Zodiac.Misprint
