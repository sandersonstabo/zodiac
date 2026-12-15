import Zodiac.Catalog.Restriction
import Zodiac.Rotation.Groups

namespace Zodiac.Catalog

open Rotation

def insideEdges := internal ++ ["[NM".toList,"[Nz".toList]

def clean (s : Word) : Prop := ∀ e ∈ insideEdges, ¬e ⊆ s

def remaining (s e : Word) := e.filter fun i => !s.contains i

def lastSign (s e : Word) :=
  match remaining s e with
  | [i] => some i
  | _ => none

def blocked (s : Word) := forbidden.filterMap (lastSign s)

def completion (s : Word) := s ++ outside.filter (fun i => !(blocked s).contains i)

instance (s : Word) : Decidable (clean s) := by unfold clean; infer_instance
instance (s : Word) : Decidable (Inside s) := by unfold Inside; infer_instance

set_option maxRecDepth 8192
set_option maxHeartbeats 40000000

theorem checkInside : insideEdges ⊆ forbidden := by decide +kernel

theorem coverage : ∀ s ∈ subsets frame, clean s → Inside (completion s) := by decide +kernel

theorem absent {i : Char} {s e : Word} (h : lastSign s e = some i) : e ⊆ i :: s := by
  intro j hj
  by_cases seen : j ∈ s
  · exact List.mem_cons_of_mem _ seen
  have hr : j ∈ remaining s e := by simp [remaining,hj,seen]
  unfold lastSign at h
  split at h <;> simp_all

theorem Clear.inside {s : Word} (h : Clear s) (hs : s ⊆ glyphs) : Inside s := by
  let core := retain s frame
  have subset : core ⊆ s := fun _ hi => (keep.mp hi).2
  have clear : clean core := fun e he sub => h e (checkInside he) (sub.trans subset)
  obtain ⟨c,hc,room⟩ := coverage core (filter_in_subsets _ _) clear
  refine ⟨c,hc,fun i hi => room ?_⟩
  rcases List.mem_append.mp (hs hi) with u | v
  · exact List.mem_append_left _ (keep.mpr ⟨u,hi⟩)
  apply List.mem_append_right
  have safe : i ∉ blocked core := by
    intro bad
    obtain ⟨e,he,condition⟩ := List.mem_filterMap.mp bad
    apply h e he
    intro j hj
    rcases List.mem_cons.mp (absent condition hj) with rfl | mem
    · exact hi
    exact subset mem
  exact List.mem_filter.mpr ⟨v,by simp [safe]⟩

theorem classification : Classification := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  intro s hs
  exact ⟨⟨Allowed.clear,fun h => (h.inside hs).allowed⟩,
    ⟨fun h => h.clear.inside hs,Inside.allowed⟩⟩

end Zodiac.Catalog
