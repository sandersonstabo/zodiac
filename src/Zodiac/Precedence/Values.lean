import Zodiac.Precedence.Census

namespace Zodiac.Precedence

open Numbers

set_option maxRecDepth 8192
set_option maxHeartbeats 97000000

theorem countsZero : rowCount false "ZERO" = 1634 ∧ rowCount true "ZERO" = 1631 :=
  by decide +kernel

theorem countsOne : rowCount false "ONE" = 2250 ∧ rowCount true "ONE" = 2278 :=
  by decide +kernel

theorem countsTwo : rowCount false "TWO" = 2243 ∧ rowCount true "TWO" = 2239 :=
  by decide +kernel

theorem countsThree : rowCount false "THREE" = 1095 ∧ rowCount true "THREE" = 1116 :=
  by decide +kernel

theorem countsFour : rowCount false "FOUR" = 1630 ∧ rowCount true "FOUR" = 1628 :=
  by decide +kernel

theorem countsFive : rowCount false "FIVE" = 1646 ∧ rowCount true "FIVE" = 1673 :=
  by decide +kernel

theorem countsSix : rowCount false "SIX" = 2296 ∧ rowCount true "SIX" = 2249 :=
  by decide +kernel

theorem countsSeven : rowCount false "SEVEN" = 1139 ∧ rowCount true "SEVEN" = 1124 :=
  by decide +kernel

theorem countsEight : rowCount false "EIGHT" = 1139 ∧ rowCount true "EIGHT" = 1092 :=
  by decide +kernel

theorem countsNine : rowCount false "NINE" = 1696 ∧ rowCount true "NINE" = 1886 :=
  by decide +kernel

theorem countsTen : rowCount false "TEN" = 2258 ∧ rowCount true "TEN" = 2464 :=
  by decide +kernel

theorem countsEleven : rowCount false "ELEVEN" = 678 ∧ rowCount true "ELEVEN" = 685 :=
  by decide +kernel

theorem countsTwelve : rowCount false "TWELVE" = 654 ∧ rowCount true "TWELVE" = 671 :=
  by decide +kernel

theorem countsThirteen : rowCount false "THIRTEEN" = 292 ∧ rowCount true "THIRTEEN" = 277 :=
  by decide +kernel

theorem countsFourteen : rowCount false "FOURTEEN" = 276 ∧ rowCount true "FOURTEEN" = 277 :=
  by decide +kernel

theorem countsFifteen : rowCount false "FIFTEEN" = 430 ∧ rowCount true "FIFTEEN" = 423 :=
  by decide +kernel

theorem countsSixteen : rowCount false "SIXTEEN" = 430 ∧ rowCount true "SIXTEEN" = 423 :=
  by decide +kernel

theorem countsSeventeen : rowCount false "SEVENTEEN" = 172 ∧ rowCount true "SEVENTEEN" = 171 :=
  by decide +kernel

theorem countsEighteen : rowCount false "EIGHTEEN" = 290 ∧ rowCount true "EIGHTEEN" = 277 :=
  by decide +kernel

theorem countsNineteen : rowCount false "NINETEEN" = 294 ∧ rowCount true "NINETEEN" = 318 :=
  by decide +kernel

theorem countsTwenty : rowCount false "TWENTY" = 844 ∧ rowCount true "TWENTY" = 657 :=
  by decide +kernel

theorem countsThirty : rowCount false "THIRTY" = 665 ∧ rowCount true "THIRTY" = 649 :=
  by decide +kernel

theorem countsForty : rowCount false "FORTY" = 1084 ∧ rowCount true "FORTY" = 1087 :=
  by decide +kernel

theorem countsFifty : rowCount false "FIFTY" = 1096 ∧ rowCount true "FIFTY" = 1087 :=
  by decide +kernel

theorem countsSixty : rowCount false "SIXTY" = 1145 ∧ rowCount true "SIXTY" = 1087 :=
  by decide +kernel

theorem countsSeventy : rowCount false "SEVENTY" = 609 ∧ rowCount true "SEVENTY" = 427 :=
  by decide +kernel

theorem countsEighty : rowCount false "EIGHTY" = 816 ∧ rowCount true "EIGHTY" = 653 :=
  by decide +kernel

theorem countsNinety : rowCount false "NINETY" = 828 ∧ rowCount true "NINETY" = 844 :=
  by decide +kernel

theorem countsHundred : rowCount false "HUNDRED" = 429 ∧ rowCount true "HUNDRED" = 573 :=
  by decide +kernel

theorem forward : (names.map (rowCount false)).sum = 30058 := by
  simp only [names,List.map_cons,List.map_nil,
    countsZero.1,countsOne.1,countsTwo.1,countsThree.1,countsFour.1,
    countsFive.1,countsSix.1,countsSeven.1,countsEight.1,countsNine.1,
    countsTen.1,countsEleven.1,countsTwelve.1,countsThirteen.1,countsFourteen.1,
    countsFifteen.1,countsSixteen.1,countsSeventeen.1,countsEighteen.1,countsNineteen.1,
    countsTwenty.1,countsThirty.1,countsForty.1,countsFifty.1,countsSixty.1,
    countsSeventy.1,countsEighty.1,countsNinety.1,countsHundred.1]
  rfl

theorem backward : (names.map (rowCount true)).sum = 29966 := by
  simp only [names,List.map_cons,List.map_nil,
    countsZero.2,countsOne.2,countsTwo.2,countsThree.2,countsFour.2,
    countsFive.2,countsSix.2,countsSeven.2,countsEight.2,countsNine.2,
    countsTen.2,countsEleven.2,countsTwelve.2,countsThirteen.2,countsFourteen.2,
    countsFifteen.2,countsSixteen.2,countsSeventeen.2,countsEighteen.2,countsNineteen.2,
    countsTwenty.2,countsThirty.2,countsForty.2,countsFifty.2,countsSixty.2,
    countsSeventy.2,countsEighty.2,countsNinety.2,countsHundred.2]
  rfl

end Zodiac.Precedence
