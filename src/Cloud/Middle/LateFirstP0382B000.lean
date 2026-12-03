import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0382B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(8253277377366513,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(2719696793371278,4079545190056917),(4170896204898500,4305441243766194),(0,1359848396685639),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(623052472032407,2152720621883097)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (382,74,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,5305678314021329),(120262041784483484,123799160660497704),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4639039801700125,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (382,123,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(5305678314021329,5895198126690366),(130873398412526144,134410517288540364),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5341424802464530,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,1) (.branch (2,0) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done))

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (382,128,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,5305678314021329),(130873398412526144,134410517288540364),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5452116796121833,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (382,128,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(5305678314021329,5895198126690366),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5253761695285808,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (2,1) (.branch (2,0) .done (.branch (1,3) (.branch (0,3) .done (.branch (0,1) .done .done)) .done)) .done))

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (382,128,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,5305678314021329),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5365672903434233,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (382,128,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4702794199177063,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR06L : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,7074237752028440),(8839014578456653,9178976677628063),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4702794199177063,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR06LL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8839014578456653,9178976677628063),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4702794199177063,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR06LLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8839014578456653,9008995628042358),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4702794199177063,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR06LLLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8839014578456653,9008995628042358),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4702794199177063,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LLLL : EfficientHigh.check ruleR06LLLL boxR06LLLL = true := by decide +kernel

theorem areaR06LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLL boxR06LLLL).symm.trans geometryR06LLLL) hit

def boxR06LLLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8839014578456653,9008995628042358),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4702794199177063,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LLLR : EfficientHigh.check ruleR06LLLR boxR06LLLR = true := by decide +kernel

theorem areaR06LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLLR boxR06LLLR).symm.trans geometryR06LLLR) hit

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLL 5 hit with left | right
  · exact areaR06LLLL p w left
  · exact areaR06LLLR p w right

def boxR06LLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(9008995628042358,9178976677628063),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4702794199177063,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR06LLRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(9008995628042358,9178976677628063),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4702794199177063,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LLRL : EfficientHigh.check ruleR06LLRL boxR06LLRL = true := by decide +kernel

theorem areaR06LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLRL boxR06LLRL).symm.trans geometryR06LLRL) hit

def boxR06LLRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(9008995628042358,9178976677628063),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4702794199177063,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LLRR : EfficientHigh.check ruleR06LLRR boxR06LLRR = true := by decide +kernel

theorem areaR06LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLRR boxR06LLRR).symm.trans geometryR06LLRR) hit

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLR 5 hit with left | right
  · exact areaR06LLRL p w left
  · exact areaR06LLRR p w right

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 3 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8839014578456653,9178976677628063),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4702794199177063,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,7074237752028440),(9178976677628063,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4702794199177063,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (382,128,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,5305678314021329),(127336279536511924,130873398412526144),(0,7074237752028440),(8839014578456653,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4815195398964946,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR07L : Box := [(4716158501352293,5305678314021329),(127336279536511924,130873398412526144),(0,7074237752028440),(8839014578456653,9178976677628063),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4815195398964946,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(4716158501352293,5305678314021329),(127336279536511924,130873398412526144),(0,7074237752028440),(9178976677628063,9518938776799473),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4815195398964946,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (382,128,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08L : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08LL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08LLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08LLLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR08LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLLL : EfficientHigh.check ruleR08LLLL boxR08LLLL = true := by decide +kernel

theorem areaR08LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLL boxR08LLLL).symm.trans geometryR08LLLL) hit

def boxR08LLLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR08LLLR : FullHigh.Rule := .corner [⟨⟨25637955446326784,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨2877885933029376,[2, 10, 1, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨43541752658571776,[8, 10, 1, 6, 4, 7, 12, 0]⟩,.terminal⟩] .done

theorem geometryR08LLLR : EfficientHigh.check ruleR08LLLR boxR08LLLR = true := by decide +kernel

theorem areaR08LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLR boxR08LLLR).symm.trans geometryR08LLLR) hit

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLL 7 hit with left | right
  · exact areaR08LLLL p w left
  · exact areaR08LLLR p w right

def boxR08LLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08LLRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR08LLRLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8499052479285243),(4036351166030806,4170896204898500),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR08LLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLRLL : EfficientHigh.check ruleR08LLRLL boxR08LLRLL = true := by decide +kernel

theorem areaR08LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLL boxR08LLRLL).symm.trans geometryR08LLRLL) hit

def boxR08LLRLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR08LLRLRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR08LLRLRLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR08LLRLRLLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,5536914893361607),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LLRLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLRLRLLL : EfficientHigh.check ruleR08LLRLRLLL boxR08LLRLRLLL = true := by decide +kernel

theorem areaR08LLRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLRLLL boxR08LLRLRLLL).symm.trans geometryR08LLRLRLLL) hit

def boxR08LLRLRLLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(5536914893361607,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LLRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLRLRLLR : EfficientHigh.check ruleR08LLRLRLLR boxR08LLRLRLLR = true := by decide +kernel

theorem areaR08LLRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLRLLR boxR08LLRLRLLR).symm.trans geometryR08LLRLRLLR) hit

theorem areaR08LLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRLRLL 6 hit with left | right
  · exact areaR08LLRLRLLL p w left
  · exact areaR08LLRLRLLR p w right

def boxR08LLRLRLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08LLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRLRLR : EfficientHigh.check ruleR08LLRLRLR boxR08LLRLRLR = true := by decide +kernel

theorem areaR08LLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLRLR boxR08LLRLRLR).symm.trans geometryR08LLRLRLR) hit

theorem areaR08LLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRLRL 8 hit with left | right
  · exact areaR08LLRLRLL p w left
  · exact areaR08LLRLRLR p w right

def boxR08LLRLRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR08LLRLRRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR08LLRLRRLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,5536914893361607),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LLRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLRLRRLL : EfficientHigh.check ruleR08LLRLRRLL boxR08LLRLRRLL = true := by decide +kernel

theorem areaR08LLRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLRRLL boxR08LLRLRRLL).symm.trans geometryR08LLRLRRLL) hit

def boxR08LLRLRRLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(5536914893361607,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LLRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLRLRRLR : EfficientHigh.check ruleR08LLRLRRLR boxR08LLRLRRLR = true := by decide +kernel

theorem areaR08LLRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLRRLR boxR08LLRLRRLR).symm.trans geometryR08LLRLRRLR) hit

theorem areaR08LLRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRLRRL 6 hit with left | right
  · exact areaR08LLRLRRLL p w left
  · exact areaR08LLRLRRLR p w right

def boxR08LLRLRRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08LLRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRLRRR : EfficientHigh.check ruleR08LLRLRRR boxR08LLRLRRR = true := by decide +kernel

theorem areaR08LLRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRLRRR boxR08LLRLRRR).symm.trans geometryR08LLRLRRR) hit

theorem areaR08LLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRLRR 8 hit with left | right
  · exact areaR08LLRLRRL p w left
  · exact areaR08LLRLRRR p w right

theorem areaR08LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRLR 3 hit with left | right
  · exact areaR08LLRLRL p w left
  · exact areaR08LLRLRR p w right

theorem areaR08LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRL 4 hit with left | right
  · exact areaR08LLRLL p w left
  · exact areaR08LLRLR p w right

def boxR08LLRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08LLRRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8499052479285243),(4036351166030806,4170896204898500),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR08LLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLRRL : EfficientHigh.check ruleR08LLRRL boxR08LLRRL = true := by decide +kernel

theorem areaR08LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRRL boxR08LLRRL).symm.trans geometryR08LLRRL) hit

def boxR08LLRRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08LLRRRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08LLRRRLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,1076360310941548)]

def boxR08LLRRRLLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,5536914893361607),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR08LLRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLRRRLLL : EfficientHigh.check ruleR08LLRRRLLL boxR08LLRRRLLL = true := by decide +kernel

theorem areaR08LLRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRRRLLL boxR08LLRRRLLL).symm.trans geometryR08LLRRRLLL) hit

def boxR08LLRRRLLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(5536914893361607,6458161865649291),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR08LLRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLRRRLLR : EfficientHigh.check ruleR08LLRRRLLR boxR08LLRRRLLR = true := by decide +kernel

theorem areaR08LLRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRRRLLR boxR08LLRRRLLR).symm.trans geometryR08LLRRRLLR) hit

theorem areaR08LLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRRRLL 6 hit with left | right
  · exact areaR08LLRRRLLL p w left
  · exact areaR08LLRRRLLR p w right

def boxR08LLRRRLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR08LLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LLRRRLR : EfficientHigh.check ruleR08LLRRRLR boxR08LLRRRLR = true := by decide +kernel

theorem areaR08LLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRRRLR boxR08LLRRRLR).symm.trans geometryR08LLRRRLR) hit

theorem areaR08LLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRRRL 8 hit with left | right
  · exact areaR08LLRRRLL p w left
  · exact areaR08LLRRRLR p w right

def boxR08LLRRRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08LLRRRRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,1076360310941548)]

def boxR08LLRRRRLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,5536914893361607),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR08LLRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLRRRRLL : EfficientHigh.check ruleR08LLRRRRLL boxR08LLRRRRLL = true := by decide +kernel

theorem areaR08LLRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRRRRLL boxR08LLRRRRLL).symm.trans geometryR08LLRRRRLL) hit

def boxR08LLRRRRLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(5536914893361607,6458161865649291),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR08LLRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLRRRRLR : EfficientHigh.check ruleR08LLRRRRLR boxR08LLRRRRLR = true := by decide +kernel

theorem areaR08LLRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRRRRLR boxR08LLRRRRLR).symm.trans geometryR08LLRRRRLR) hit

theorem areaR08LLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRRRRL 6 hit with left | right
  · exact areaR08LLRRRRLL p w left
  · exact areaR08LLRRRRLR p w right

def boxR08LLRRRRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR08LLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LLRRRRR : EfficientHigh.check ruleR08LLRRRRR boxR08LLRRRRR = true := by decide +kernel

theorem areaR08LLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRRRRR boxR08LLRRRRR).symm.trans geometryR08LLRRRRR) hit

theorem areaR08LLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRRRR 8 hit with left | right
  · exact areaR08LLRRRRL p w left
  · exact areaR08LLRRRRR p w right

theorem areaR08LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRRR 3 hit with left | right
  · exact areaR08LLRRRL p w left
  · exact areaR08LLRRRR p w right

theorem areaR08LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRR 4 hit with left | right
  · exact areaR08LLRRL p w left
  · exact areaR08LLRRR p w right

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLR 7 hit with left | right
  · exact areaR08LLRL p w left
  · exact areaR08LLRR p w right

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08LRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit

def boxR08LRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08LRRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR08LRRLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4170896204898500),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR08LRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LRRLL : EfficientHigh.check ruleR08LRRLL boxR08LRRLL = true := by decide +kernel

theorem areaR08LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLL boxR08LRRLL).symm.trans geometryR08LRRLL) hit

def boxR08LRRLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR08LRRLRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR08LRRLRLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LRRLRLL : EfficientHigh.check ruleR08LRRLRLL boxR08LRRLRLL = true := by decide +kernel

theorem areaR08LRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRLL boxR08LRRLRLL).symm.trans geometryR08LRRLRLL) hit

def boxR08LRRLRLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR08LRRLRLRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,5536914893361607),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08LRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LRRLRLRL : EfficientHigh.check ruleR08LRRLRLRL boxR08LRRLRLRL = true := by decide +kernel

theorem areaR08LRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRLRL boxR08LRRLRLRL).symm.trans geometryR08LRRLRLRL) hit

def boxR08LRRLRLRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,8329071429699538),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(5536914893361607,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08LRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LRRLRLRR : EfficientHigh.check ruleR08LRRLRLRR boxR08LRRLRLRR = true := by decide +kernel

theorem areaR08LRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRLRR boxR08LRRLRLRR).symm.trans geometryR08LRRLRLRR) hit

theorem areaR08LRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLRLR 6 hit with left | right
  · exact areaR08LRRLRLRL p w left
  · exact areaR08LRRLRLRR p w right

theorem areaR08LRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLRL 8 hit with left | right
  · exact areaR08LRRLRLL p w left
  · exact areaR08LRRLRLR p w right

def boxR08LRRLRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR08LRRLRRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR08LRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LRRLRRL : EfficientHigh.check ruleR08LRRLRRL boxR08LRRLRRL = true := by decide +kernel

theorem areaR08LRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRRL boxR08LRRLRRL).symm.trans geometryR08LRRLRRL) hit

def boxR08LRRLRRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR08LRRLRRRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,5536914893361607),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08LRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LRRLRRRL : EfficientHigh.check ruleR08LRRLRRRL boxR08LRRLRRRL = true := by decide +kernel

theorem areaR08LRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRRRL boxR08LRRLRRRL).symm.trans geometryR08LRRLRRRL) hit

def boxR08LRRLRRRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8329071429699538,8499052479285243),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(5536914893361607,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08LRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LRRLRRRR : EfficientHigh.check ruleR08LRRLRRRR boxR08LRRLRRRR = true := by decide +kernel

theorem areaR08LRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRRRR boxR08LRRLRRRR).symm.trans geometryR08LRRLRRRR) hit

theorem areaR08LRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLRRR 6 hit with left | right
  · exact areaR08LRRLRRRL p w left
  · exact areaR08LRRLRRRR p w right

theorem areaR08LRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLRR 8 hit with left | right
  · exact areaR08LRRLRRL p w left
  · exact areaR08LRRLRRR p w right

theorem areaR08LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLR 3 hit with left | right
  · exact areaR08LRRLRL p w left
  · exact areaR08LRRLRR p w right

theorem areaR08LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRL 4 hit with left | right
  · exact areaR08LRRLL p w left
  · exact areaR08LRRLR p w right

def boxR08LRRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR08LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LRRR : EfficientHigh.check ruleR08LRRR boxR08LRRR = true := by decide +kernel

theorem areaR08LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRR boxR08LRRR).symm.trans geometryR08LRRR) hit

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRR 7 hit with left | right
  · exact areaR08LRRL p w left
  · exact areaR08LRRR p w right

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 2 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08RL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08RLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08RLLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR08RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done .done))

theorem geometryR08RLLL : EfficientHigh.check ruleR08RLLL boxR08RLLL = true := by decide +kernel

theorem areaR08RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLL boxR08RLLL).symm.trans geometryR08RLLL) hit

def boxR08RLLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08RLLRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR08RLLRLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4036351166030806,4170896204898500),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR08RLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLLRLL : EfficientHigh.check ruleR08RLLRLL boxR08RLLRLL = true := by decide +kernel

theorem areaR08RLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLRLL boxR08RLLRLL).symm.trans geometryR08RLLRLL) hit

def boxR08RLLRLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR08RLLRLRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR08RLLRLRLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,5536914893361607),(0,1359848396685639),(0,1076360310941548)]

def ruleR08RLLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RLLRLRLL : EfficientHigh.check ruleR08RLLRLRLL boxR08RLLRLRLL = true := by decide +kernel

theorem areaR08RLLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLRLRLL boxR08RLLRLRLL).symm.trans geometryR08RLLRLRLL) hit

def boxR08RLLRLRLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(5536914893361607,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR08RLLRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RLLRLRLR : EfficientHigh.check ruleR08RLLRLRLR boxR08RLLRLRLR = true := by decide +kernel

theorem areaR08RLLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLRLRLR boxR08RLLRLRLR).symm.trans geometryR08RLLRLRLR) hit

theorem areaR08RLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLLRLRL 6 hit with left | right
  · exact areaR08RLLRLRLL p w left
  · exact areaR08RLLRLRLR p w right

def boxR08RLLRLRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08RLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RLLRLRR : EfficientHigh.check ruleR08RLLRLRR boxR08RLLRLRR = true := by decide +kernel

theorem areaR08RLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLRLRR boxR08RLLRLRR).symm.trans geometryR08RLLRLRR) hit

theorem areaR08RLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLLRLR 8 hit with left | right
  · exact areaR08RLLRLRL p w left
  · exact areaR08RLLRLRR p w right

theorem areaR08RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLLRL 4 hit with left | right
  · exact areaR08RLLRLL p w left
  · exact areaR08RLLRLR p w right

def boxR08RLLRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08RLLRRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4036351166030806,4170896204898500),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR08RLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLLRRL : EfficientHigh.check ruleR08RLLRRL boxR08RLLRRL = true := by decide +kernel

theorem areaR08RLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLRRL boxR08RLLRRL).symm.trans geometryR08RLLRRL) hit

def boxR08RLLRRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08RLLRRRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,1076360310941548)]

def boxR08RLLRRRLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,5536914893361607),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR08RLLRRRLL : FullHigh.Rule := .corner [⟨⟨10016745167868160,[8, 10, 1, 6, 4, 12, 0]⟩,.terminal⟩,⟨⟨41328108198154496,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨20712740671905280,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08RLLRRRLL : EfficientHigh.check ruleR08RLLRRRLL boxR08RLLRRRLL = true := by decide +kernel

theorem areaR08RLLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLRRRLL boxR08RLLRRRLL).symm.trans geometryR08RLLRRRLL) hit

def boxR08RLLRRRLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(5536914893361607,6458161865649291),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR08RLLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RLLRRRLR : EfficientHigh.check ruleR08RLLRRRLR boxR08RLLRRRLR = true := by decide +kernel

theorem areaR08RLLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLRRRLR boxR08RLLRRRLR).symm.trans geometryR08RLLRRRLR) hit

theorem areaR08RLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLLRRRL 6 hit with left | right
  · exact areaR08RLLRRRLL p w left
  · exact areaR08RLLRRRLR p w right

def boxR08RLLRRRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR08RLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) .done .done)

theorem geometryR08RLLRRRR : EfficientHigh.check ruleR08RLLRRRR boxR08RLLRRRR = true := by decide +kernel

theorem areaR08RLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLLRRRR boxR08RLLRRRR).symm.trans geometryR08RLLRRRR) hit

theorem areaR08RLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLLRRR 8 hit with left | right
  · exact areaR08RLLRRRL p w left
  · exact areaR08RLLRRRR p w right

theorem areaR08RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLLRR 4 hit with left | right
  · exact areaR08RLLRRL p w left
  · exact areaR08RLLRRR p w right

theorem areaR08RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLLR 7 hit with left | right
  · exact areaR08RLLRL p w left
  · exact areaR08RLLRR p w right

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLL 5 hit with left | right
  · exact areaR08RLLL p w left
  · exact areaR08RLLR p w right

def boxR08RLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08RLRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR08RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRL : EfficientHigh.check ruleR08RLRL boxR08RLRL = true := by decide +kernel

theorem areaR08RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRL boxR08RLRL).symm.trans geometryR08RLRL) hit

def boxR08RLRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08RLRRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR08RLRRLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4036351166030806,4170896204898500),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR08RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLRRLL : EfficientHigh.check ruleR08RLRRLL boxR08RLRRLL = true := by decide +kernel

theorem areaR08RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLL boxR08RLRRLL).symm.trans geometryR08RLRRLL) hit

def boxR08RLRRLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def boxR08RLRRLRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def boxR08RLRRLRLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,5536914893361607),(0,1359848396685639),(0,1076360310941548)]

def ruleR08RLRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RLRRLRLL : EfficientHigh.check ruleR08RLRRLRLL boxR08RLRRLRLL = true := by decide +kernel

theorem areaR08RLRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLRLL boxR08RLRRLRLL).symm.trans geometryR08RLRRLRLL) hit

def boxR08RLRRLRLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(5536914893361607,6458161865649291),(0,1359848396685639),(0,1076360310941548)]

def ruleR08RLRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RLRRLRLR : EfficientHigh.check ruleR08RLRRLRLR boxR08RLRRLRLR = true := by decide +kernel

theorem areaR08RLRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLRLR boxR08RLRRLRLR).symm.trans geometryR08RLRRLRLR) hit

theorem areaR08RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRLRL 6 hit with left | right
  · exact areaR08RLRRLRLL p w left
  · exact areaR08RLRRLRLR p w right

def boxR08RLRRLRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08RLRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRLRR : EfficientHigh.check ruleR08RLRRLRR boxR08RLRRLRR = true := by decide +kernel

theorem areaR08RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRLRR boxR08RLRRLRR).symm.trans geometryR08RLRRLRR) hit

theorem areaR08RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRLR 8 hit with left | right
  · exact areaR08RLRRLRL p w left
  · exact areaR08RLRRLRR p w right

theorem areaR08RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRL 4 hit with left | right
  · exact areaR08RLRRLL p w left
  · exact areaR08RLRRLR p w right

def boxR08RLRRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08RLRRRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4036351166030806,4170896204898500),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR08RLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLRRRL : EfficientHigh.check ruleR08RLRRRL boxR08RLRRRL = true := by decide +kernel

theorem areaR08RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRL boxR08RLRRRL).symm.trans geometryR08RLRRRL) hit

def boxR08RLRRRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def boxR08RLRRRRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(0,1076360310941548)]

def ruleR08RLRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08RLRRRRL : EfficientHigh.check ruleR08RLRRRRL boxR08RLRRRRL = true := by decide +kernel

theorem areaR08RLRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRRL boxR08RLRRRRL).symm.trans geometryR08RLRRRRL) hit

def boxR08RLRRRRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4170896204898500,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(1359848396685639,2719696793371278),(1076360310941548,2152720621883097)]

def ruleR08RLRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done))

theorem geometryR08RLRRRRR : EfficientHigh.check ruleR08RLRRRRR boxR08RLRRRRR = true := by decide +kernel

theorem areaR08RLRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRRR boxR08RLRRRRR).symm.trans geometryR08RLRRRRR) hit

theorem areaR08RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRRR 8 hit with left | right
  · exact areaR08RLRRRRL p w left
  · exact areaR08RLRRRRR p w right

theorem areaR08RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRR 4 hit with left | right
  · exact areaR08RLRRRL p w left
  · exact areaR08RLRRRR p w right

theorem areaR08RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRR 7 hit with left | right
  · exact areaR08RLRRL p w left
  · exact areaR08RLRRR p w right

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLR 5 hit with left | right
  · exact areaR08RLRL p w left
  · exact areaR08RLRR p w right

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08RRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08RRLL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR08RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RRLL : EfficientHigh.check ruleR08RRLL boxR08RRLL = true := by decide +kernel

theorem areaR08RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLL boxR08RRLL).symm.trans geometryR08RRLL) hit

def boxR08RRLR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR08RRLR : FullHigh.Rule := .corner [⟨⟨35362825058691584,[8, 3, 1, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨4051893908476160,[8, 3, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩,⟨⟨32642875070760192,[8, 3, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR08RRLR : EfficientHigh.check ruleR08RRLR boxR08RRLR = true := by decide +kernel

theorem areaR08RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRLR boxR08RRLR).symm.trans geometryR08RRLR) hit

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRL 5 hit with left | right
  · exact areaR08RRLL p w left
  · exact areaR08RRLR p w right

def boxR08RRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR08RRRL : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR08RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRL : EfficientHigh.check ruleR08RRRL boxR08RRRL = true := by decide +kernel

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRL boxR08RRRL).symm.trans geometryR08RRRL) hit

def boxR08RRRR : Box := [(5305678314021329,5895198126690366),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4615667921073923,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR08RRRR : FullHigh.Rule := .corner [⟨⟨35601862772536320,[8, 3, 1, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨3718060139305984,[8, 3, 1, 11, 6, 4, 12, 0]⟩,.terminal⟩,⟨⟨32737671126085632,[8, 3, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR08RRRR : EfficientHigh.check ruleR08RRRR boxR08RRRR = true := by decide +kernel

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRR boxR08RRRR).symm.trans geometryR08RRRR) hit

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 5 hit with left | right
  · exact areaR08RRRL p w left
  · exact areaR08RRRR p w right

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (382,128,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,5305678314021329),(127336279536511924,130873398412526144),(0,7074237752028440),(8159090380113834,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4729309232055199,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (382,128,7,0) = some boxR09 := by native_decide

def boxR10 : Box := [(5895198126690366,7074237752028440),(130873398412526144,134410517288540364),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5125946655557271,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (382,129,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(5895198126690366,7074237752028440),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5079383038289962,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR11L : Box := [(5895198126690366,6484717939359403),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5079383038289962,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(6484717939359403,7074237752028440),(130873398412526144,134410517288540364),(0,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5079383038289962,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR11RL : Box := [(6484717939359403,7074237752028440),(130873398412526144,134410517288540364),(0,3537118876014220),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5079383038289962,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR11RLL : Box := [(6484717939359403,7074237752028440),(130873398412526144,134410517288540364),(0,3537118876014220),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(5079383038289962,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit

def boxR11RLR : Box := [(6484717939359403,7074237752028440),(130873398412526144,134410517288540364),(0,3537118876014220),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(5079383038289962,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(6484717939359403,7074237752028440),(130873398412526144,134410517288540364),(3537118876014220,7074237752028440),(8159090380113834,8499052479285243),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5079383038289962,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (382,129,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(5895198126690366,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR12L : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR12LL : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR12LLL : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR12LLLL : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LLLL : EfficientHigh.check ruleR12LLLL boxR12LLLL = true := by decide +kernel

theorem areaR12LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLL boxR12LLLL).symm.trans geometryR12LLLL) hit

def boxR12LLLR : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(0,3537118876014220),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LLLR : EfficientHigh.check ruleR12LLLR boxR12LLLR = true := by decide +kernel

theorem areaR12LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLLR boxR12LLLR).symm.trans geometryR12LLLR) hit

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLL 5 hit with left | right
  · exact areaR12LLLL p w left
  · exact areaR12LLLR p w right

def boxR12LLR : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR12LLRL : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LLRL : EfficientHigh.check ruleR12LLRL boxR12LLRL = true := by decide +kernel

theorem areaR12LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRL boxR12LLRL).symm.trans geometryR12LLRL) hit

def boxR12LLRR : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(0,3537118876014220),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LLRR : EfficientHigh.check ruleR12LLRR boxR12LLRR = true := by decide +kernel

theorem areaR12LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLRR boxR12LLRR).symm.trans geometryR12LLRR) hit

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LLR 5 hit with left | right
  · exact areaR12LLRL p w left
  · exact areaR12LLRR p w right

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR12LRL : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR12LRLL : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLL : EfficientHigh.check ruleR12LRLL boxR12LRLL = true := by decide +kernel

theorem areaR12LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLL boxR12LRLL).symm.trans geometryR12LRLL) hit

def boxR12LRLR : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR12LRLRL : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4484198120175783,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR12LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLRL : EfficientHigh.check ruleR12LRLRL boxR12LRLRL = true := by decide +kernel

theorem areaR12LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRL boxR12LRLRL).symm.trans geometryR12LRLRL) hit

def boxR12LRLRR : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8499052479285243,8669033528870948),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4484198120175783,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR12LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (1,3) .done .done) .done)

theorem geometryR12LRLRR : EfficientHigh.check ruleR12LRLRR boxR12LRLRR = true := by decide +kernel

theorem areaR12LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRR boxR12LRLRR).symm.trans geometryR12LRLRR) hit

theorem areaR12LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLR 7 hit with left | right
  · exact areaR12LRLRL p w left
  · exact areaR12LRLRR p w right

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRL 5 hit with left | right
  · exact areaR12LRLL p w left
  · exact areaR12LRLR p w right

def boxR12LRR : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR12LRRL : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,4079545190056917),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR12LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LRRL : EfficientHigh.check ruleR12LRRL boxR12LRRL = true := by decide +kernel

theorem areaR12LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRL boxR12LRRL).symm.trans geometryR12LRRL) hit

def boxR12LRRR : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def boxR12LRRRL : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4484198120175783,6458161865649291),(0,1359848396685639),(0,2152720621883097)]

def ruleR12LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12LRRRL : EfficientHigh.check ruleR12LRRRL boxR12LRRRL = true := by decide +kernel

theorem areaR12LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRRL boxR12LRRRL).symm.trans geometryR12LRRRL) hit

def boxR12LRRRR : Box := [(5895198126690366,6484717939359403),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(8669033528870948,8839014578456653),(4036351166030806,4305441243766194),(4079545190056917,5439393586742556),(4484198120175783,6458161865649291),(1359848396685639,2719696793371278),(0,2152720621883097)]

def ruleR12LRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] (.branch (2,0) (.branch (2,1) .done .done) .done)

theorem geometryR12LRRRR : EfficientHigh.check ruleR12LRRRR boxR12LRRRR = true := by decide +kernel

theorem areaR12LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRRR boxR12LRRRR).symm.trans geometryR12LRRRR) hit

theorem areaR12LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRRR 7 hit with left | right
  · exact areaR12LRRRL p w left
  · exact areaR12LRRRR p w right

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRR 5 hit with left | right
  · exact areaR12LRRL p w left
  · exact areaR12LRRR p w right

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 3 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(6484717939359403,7074237752028440),(127336279536511924,130873398412526144),(0,7074237752028440),(8499052479285243,8839014578456653),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4484198120175783,6458161865649291),(0,2719696793371278),(0,2152720621883097)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (382,129,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10198862975142293),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR13LL : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,9858900875970883),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,4305441243766194)]

def boxR13LLL : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,9858900875970883),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13LLLL : Box := [(4716158501352293,5895198126690366),(120262041784483484,123799160660497704),(0,7074237752028440),(9518938776799473,9858900875970883),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LLLL : EfficientHigh.check ruleR13LLLL boxR13LLLL = true := by decide +kernel

theorem areaR13LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLL boxR13LLLL).symm.trans geometryR13LLLL) hit

def boxR13LLLR : Box := [(4716158501352293,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(9518938776799473,9858900875970883),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13LLLRL : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,7074237752028440),(9518938776799473,9858900875970883),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13LLLRLL : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,3537118876014220),(9518938776799473,9858900875970883),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,2152720621883097)]

def boxR13LLLRLLL : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,3537118876014220),(9518938776799473,9858900875970883),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,5705284667590630),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13LLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LLLRLLL : EfficientHigh.check ruleR13LLLRLLL boxR13LLLRLLL = true := by decide +kernel

theorem areaR13LLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLRLLL boxR13LLLRLLL).symm.trans geometryR13LLLRLLL) hit

def boxR13LLLRLLR : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(0,3537118876014220),(9518938776799473,9858900875970883),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(5705284667590630,7105128091415066),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13LLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LLLRLLR : EfficientHigh.check ruleR13LLLRLLR boxR13LLLRLLR = true := by decide +kernel

theorem areaR13LLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLRLLR boxR13LLLRLLR).symm.trans geometryR13LLLRLLR) hit

theorem areaR13LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLLRLL 6 hit with left | right
  · exact areaR13LLLRLLL p w left
  · exact areaR13LLLRLLR p w right

def boxR13LLLRLR : Box := [(4716158501352293,5305678314021329),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(9518938776799473,9858900875970883),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13LLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 3, 10, 1, 11, 4, 7]⟩,(.cut 3 8 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR13LLLRLR : EfficientHigh.check ruleR13LLLRLR boxR13LLLRLR = true := by decide +kernel

theorem areaR13LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLRLR boxR13LLLRLR).symm.trans geometryR13LLLRLR) hit

theorem areaR13LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLLRL 2 hit with left | right
  · exact areaR13LLLRLL p w left
  · exact areaR13LLLRLR p w right

def boxR13LLLRR : Box := [(5305678314021329,5895198126690366),(123799160660497704,127336279536511924),(0,7074237752028440),(9518938776799473,9858900875970883),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,2152720621883097)]

def ruleR13LLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LLLRR : EfficientHigh.check ruleR13LLLRR boxR13LLLRR = true := by decide +kernel

theorem areaR13LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLLRR boxR13LLLRR).symm.trans geometryR13LLLRR) hit

theorem areaR13LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLLR 0 hit with left | right
  · exact areaR13LLLRL p w left
  · exact areaR13LLLRR p w right

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LLL 1 hit with left | right
  · exact areaR13LLLL p w left
  · exact areaR13LLLR p w right

def boxR13LLR : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,9858900875970883),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9858900875970883,10198862975142293),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(10198862975142293,10878787173485113),(4036351166030806,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,7105128091415066),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (382,132,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8518216421599614),(0,5439393586742556),(0,4305441243766194)]

def boxR14L : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(3229080932824645,3767261088295419),(8159090380113834,10878787173485113),(4305441243766194,8518216421599614),(0,5439393586742556),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(4716158501352293,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8518216421599614),(0,5439393586742556),(0,4305441243766194)]

def boxR14RL : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8518216421599614),(0,5439393586742556),(0,4305441243766194)]

def boxR14RLL : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10198862975142293),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8518216421599614),(0,5439393586742556),(0,4305441243766194)]

def boxR14RLLL : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10198862975142293),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8518216421599614),(0,2719696793371278),(0,4305441243766194)]

def ruleR14RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14RLLL : EfficientHigh.check ruleR14RLLL boxR14RLLL = true := by decide +kernel

theorem areaR14RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLLL boxR14RLLL).symm.trans geometryR14RLLL) hit

def boxR14RLLR : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10198862975142293),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8518216421599614),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR14RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14RLLR : EfficientHigh.check ruleR14RLLR boxR14RLLR = true := by decide +kernel

theorem areaR14RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLLR boxR14RLLR).symm.trans geometryR14RLLR) hit

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RLL 7 hit with left | right
  · exact areaR14RLLL p w left
  · exact areaR14RLLR p w right

def boxR14RLR : Box := [(4716158501352293,5895198126690366),(120262041784483484,127336279536511924),(0,7074237752028440),(10198862975142293,10878787173485113),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8518216421599614),(0,5439393586742556),(0,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(5895198126690366,7074237752028440),(120262041784483484,127336279536511924),(0,7074237752028440),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8518216421599614),(0,5439393586742556),(0,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (382,132,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(9518938776799473,10878787173485113),(3229080932824645,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8447234647440672),(0,5439393586742556),(0,4305441243766194)]

def boxR15L : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(9518938776799473,10878787173485113),(3229080932824645,3767261088295419),(8159090380113834,10878787173485113),(4305441243766194,8447234647440672),(0,5439393586742556),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit

def boxR15R : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8447234647440672),(0,5439393586742556),(0,4305441243766194)]

def boxR15RL : Box := [(4716158501352293,5895198126690366),(127336279536511924,134410517288540364),(0,7074237752028440),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8447234647440672),(0,5439393586742556),(0,4305441243766194)]

def boxR15RLL : Box := [(4716158501352293,5895198126690366),(127336279536511924,134410517288540364),(0,7074237752028440),(9518938776799473,10198862975142293),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8447234647440672),(0,5439393586742556),(0,4305441243766194)]

def boxR15RLLL : Box := [(4716158501352293,5895198126690366),(127336279536511924,134410517288540364),(0,7074237752028440),(9518938776799473,10198862975142293),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8447234647440672),(0,2719696793371278),(0,4305441243766194)]

def ruleR15RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15RLLL : EfficientHigh.check ruleR15RLLL boxR15RLLL = true := by decide +kernel

theorem areaR15RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLL boxR15RLLL).symm.trans geometryR15RLLL) hit

def boxR15RLLR : Box := [(4716158501352293,5895198126690366),(127336279536511924,134410517288540364),(0,7074237752028440),(9518938776799473,10198862975142293),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8447234647440672),(2719696793371278,5439393586742556),(0,4305441243766194)]

def ruleR15RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15RLLR : EfficientHigh.check ruleR15RLLR boxR15RLLR = true := by decide +kernel

theorem areaR15RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLLR boxR15RLLR).symm.trans geometryR15RLLR) hit

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RLL 7 hit with left | right
  · exact areaR15RLLL p w left
  · exact areaR15RLLR p w right

def boxR15RLR : Box := [(4716158501352293,5895198126690366),(127336279536511924,134410517288540364),(0,7074237752028440),(10198862975142293,10878787173485113),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8447234647440672),(0,5439393586742556),(0,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 3 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(5895198126690366,7074237752028440),(127336279536511924,134410517288540364),(0,7074237752028440),(9518938776799473,10878787173485113),(3767261088295419,4305441243766194),(8159090380113834,10878787173485113),(4305441243766194,8447234647440672),(0,5439393586742556),(0,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 0 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (382,132,7,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0382B000
