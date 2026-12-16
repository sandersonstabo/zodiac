import Zodiac.Terms.Filter

namespace Zodiac.Terms

open Rotation Runs Counting Window Inverse
open Clues (angle distance)

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 2048

variable {k : Key Char} {p : SizeProfile} {pad extend : Bool} {u v w x y : Word} {r t : Nat} {a : Char} {i j n : Nat}

open Numbers (names)
open Clues (Mark Mask Matches)

theorem markIn {a : Mark} (h : a ∈ printAt w i) : a.1 ∈ z32 :=
  List.mem_of_mem_drop (List.of_mem_zip h).1

theorem allowedPoint (s : simultaneous false extend x y) (h : position y w i) :
    allowedAt w i := by
  obtain ⟨k,hw,rfl,f,g⟩ := s
  refine ⟨h.1,?_⟩
  intro a mem
  have visible := markIn mem
  have both : a.1 ∈ z13 ++ z32 := List.mem_append_right _ visible
  have sub : ∀ c ∈ z32, band extend c ⊆ band false c := by cases extend <;> decide +kernel
  unfold simpleMark
  rw [← Clues.placed k w i h.2 a mem]
  exact ⟨sub _ visible (bands hw f g _ visible),
    (allowed false _ (hw.1 _ both)).1.mpr ⟨available f _ both,available g _ both⟩⟩

theorem pointMem (s : simultaneous false extend x y) (h : position y w i) : i ∈ places w := by
  have next := allowedPoint s h
  have bound := next.1
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true next⟩

theorem legalPair (hw : witness k extend x) (f : fits k (small false)) (g : fits k (large false))
    (p q : Mark) (hp : p.1 ∈ z32) (hq : q.1 ∈ z32) (a : k p.1 = p.2) (b : k q.1 = q.2) :
    pairMark p q := by
  have seen : p.1 ∈ z13 ++ z32 := List.mem_append_right _ hp
  have also : q.1 ∈ z13 ++ z32 := List.mem_append_right _ hq
  unfold pairMark
  rw [← a,← b]
  refine ⟨?_,?_,?_⟩
  · intro left right
    rw [left,right,marked hw]
  · intro left right
    have bar : ∀ b ∈ ['C','H'], blocked 'O' b := by decide +kernel
    rw [left]
    exact longSeparation (asReduced hw.2.1 f) also (bar _ right)
  intro h ne eq
  have cannot : ∀ b ∈ ['W','H'], b ∉ multiple := by decide +kernel
  exact cannot _ h ((allowed false _ (hw.1 _ seen)).2.1.mpr
    ⟨double f seen also ne eq,double g seen also ne eq⟩)

theorem railsOk {b c : Word} (s : simultaneous false extend x y)
    (one : position y b (r-b.length)) (two : position y u r)
    (three : position y c (t-c.length)) (four : position y v t) :
    rails (blocksMask b u c v r t) := by
  obtain ⟨k,hw,rfl,f,g⟩ := s
  have facts (a : Mark) (ha : a ∈ blocksMask b u c v r t) :
      a.1 ∈ z32 ∧ k a.1 = a.2 := by
    simp only [blocksMask,List.mem_append] at ha
    rcases ha with ((h|h)|h)|h
    · exact ⟨markIn h,Clues.placed _ _ _ one.2 _ h⟩
    · exact ⟨markIn h,Clues.placed _ _ _ two.2 _ h⟩
    · exact ⟨markIn h,Clues.placed _ _ _ three.2 _ h⟩
    exact ⟨markIn h,Clues.placed _ _ _ four.2 _ h⟩
  intro a ha d hd
  exact legalPair hw f g _ _ (facts _ ha).1 (facts _ hd).1 (facts _ ha).2 (facts _ hd).2

theorem inNumbers {d : String} (s : simultaneous false extend x y)
    (h : d ∈ names) (len : d.toList.length ≤ t) (p : position y d.toList (t-d.toList.length)) :
    d ∈ numbersAt t := by
  rw [String.length_toList] at len p
  exact List.mem_filter.mpr ⟨h,decide_eq_true ⟨len,allowedPoint s p⟩⟩

theorem trioOnly {l d : String} {b c : Word} (h : spelling extend l d b u c v r t x y) :
    trio l d b u c v r t := by
  obtain ⟨hl,hd,changed,order,s,one,two,three,four⟩ := h
  rcases changed with ⟨rfl,rfl,change⟩|⟨rfl,rfl,other⟩
  · have screen : testedNames u v := by
      rcases change with ⟨rfl,h⟩|⟨h,rfl⟩
      · exact survivingTable.1 _ h
      exact survivingTable.2 _ h
    have len := (lengths _ hl).1
    have len' := (lengths _ hd).1
    have room := order.2.2
    rw [String.length_toList,String.length_toList] at room
    exact screen _ (pointMem s two) _ (pointMem s four) (by omega)
      _ (inNumbers s hl order.1 one) _ (inNumbers s hd order.2.1 three)
      order (railsOk s one two three four)
  have swapLen : ∀ d ∈ names, ∀ c ∈ swaps d.toList, c.length = d.length := by decide +kernel
  have lens : b.length = l.length ∧ c.length = d.length ∧ c ∈ d.toList :: swaps d.toList := by
    rcases other with ⟨adj,rfl⟩ | ⟨rfl,adj⟩
    · exact ⟨swapLen _ hl _ adj,String.length_toList,.head _⟩
    exact ⟨String.length_toList,swapLen _ hd _ adj,List.mem_cons_of_mem _ adj⟩
  unfold ordered at order
  rw [lens.1,lens.2.1] at order
  have setup : block false extend x y r t l d :=
    ⟨s,two,four,hl,hd,order.1,order.2.1,order.2.2⟩
  obtain ⟨ht,len,_⟩ := forcedStart setup
  have cant : ∀ d ∈ thirds, ∀ c ∈ d.toList :: swaps d.toList, ¬ allowedAt c 0 :=
    by decide +kernel
  rw [ht,lens.2.1,len,Nat.sub_self] at three
  exact False.elim (cant d ((lengths d hd).2 len) _ lens.2.2 (allowedPoint s three))

end Zodiac.Terms
