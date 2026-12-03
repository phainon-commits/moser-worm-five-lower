import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0655B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR00L : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR00LL : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 1, 8, 5, 4, 10, 11, 0]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨36880469088433664,[0, 7, 1, 5, 11]⟩,.terminal⟩,⟨⟨456434144808704,[2, 1, 4, 5]⟩,.terminal⟩,⟨⟨33133703098375680,[0, 7, 12, 1, 9, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1586987706309888,[7, 1, 9, 5, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR00RL : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR00RLL : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 5, 10, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

theorem exactR00RLR : native3View.lookup (655,2913,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,2913,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 4 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨36880469088433664,[0, 7, 1, 5, 11]⟩,.terminal⟩,⟨⟨456434144808704,[2, 1, 4, 5]⟩,.terminal⟩,⟨⟨33133703098375680,[0, 7, 12, 1, 9, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1586987706309888,[7, 1, 9, 5, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (655,2913,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR01L : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 8, 5, 4, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) (.branch (0,1) .done .done) .done) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR01RL : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def boxR01RLL : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 4, 10, 11]⟩,(.cut 2 6 true (.side 12 true) .terminal (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩] (.branch (2,0) .done (.branch (1,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done))

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨36880469088433664,[0, 7, 1, 5, 11]⟩,.terminal⟩,⟨⟨456434144808704,[2, 1, 4, 5]⟩,.terminal⟩,⟨⟨33133703098375680,[0, 7, 12, 1, 9, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1586987706309888,[7, 1, 9, 5, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 6 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(4305441243766194,6458161865649291)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 12, 1, 8, 4, 10, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (655,2913,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 4, 5, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (655,3037,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 5, 10, 11]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 10, 11]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (655,3037,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,0),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 12, 1, 8, 4, 5, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,0),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 8, 5, 10, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (655,3037,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR05L : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR05LL : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR05LLL : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 9, 4, 5, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨730012178323968,[7, 1, 9, 4, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8469873515340032,[11, 0, 12, 1, 9, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1634843850483712,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨54187971021456896,[7, 1, 9, 5, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4412942515386368,[2, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨2621950956936960,[2, 1, 4, 5, 6]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR05LRL : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨730012178323968,[7, 1, 9, 4, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8469873515340032,[11, 0, 12, 1, 9, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1634843850483712,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨54187971021456896,[7, 1, 9, 5, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4412942515386368,[2, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨2621950956936960,[2, 1, 4, 5, 6]⟩,.terminal⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR05RL : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 1, 9, 5, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR05RRL : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-21757574346970227,-19037877553598949),(12916323731298582,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 2, 7, 12, 1, 9, 4, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(0,9432317002704587),(307729342213237151,311266461089251372),(219301370312881648,222838489188895868),(-19037877553598949,-16318180760227671),(8610882487532388,12916323731298582),(-19037877553598949,-16318180760227671),(12916323731298582,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨730012178323968,[7, 1, 9, 4, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8469873515340032,[11, 0, 12, 1, 9, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1634843850483712,[2, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨54187971021456896,[7, 1, 9, 5, 11, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4412942515386368,[2, 7, 1, 5, 6]⟩,.terminal⟩,⟨⟨2621950956936960,[2, 1, 4, 5, 6]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (655,3089,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def boxR06L : Box := [(0,4716158501352293),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 4, 5, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,4716158501352293),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (655,3133,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(282969510081137611,311266461089251372),(222838489188895868,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR07L : Box := [(4716158501352293,9432317002704587),(282969510081137611,311266461089251372),(222838489188895868,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(4716158501352293,9432317002704587),(282969510081137611,311266461089251372),(222838489188895868,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR07RL : Box := [(4716158501352293,9432317002704587),(282969510081137611,297117985585194491),(222838489188895868,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR07RLL : Box := [(4716158501352293,9432317002704587),(282969510081137611,297117985585194491),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR07RLL : native3View.lookup (655,3141,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(4716158501352293,9432317002704587),(282969510081137611,297117985585194491),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR07RLR : native3View.lookup (655,3141,1,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,1,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 3 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(4716158501352293,9432317002704587),(297117985585194491,311266461089251372),(222838489188895868,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 4, 5, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (0,1) .done (.branch (1,0) .done (.branch (1,1) (.branch (2,1) (.branch (1,3) .done .done) .done) .done))) .done)

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (655,3141,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(311266461089251372,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR08L : Box := [(4716158501352293,9432317002704587),(311266461089251372,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 4, 5, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) (.branch (0,0) (.branch (1,3) .done (.branch (2,3) .done .done)) .done) .done) .done))

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(4716158501352293,9432317002704587),(311266461089251372,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR08RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR08RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR08RLL : native3View.lookup (655,3141,2,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,2,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR08RLR : native3View.lookup (655,3141,3,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,3,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 3 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR08RRL : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR08RRL : native3View.lookup (655,3141,4,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,4,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR08RRR : native3View.lookup (655,3141,5,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,5,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 3 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (655,3141,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(311266461089251372,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(311266461089251372,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR09LL : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR09LRL : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR09LRL : native3View.lookup (655,3141,6,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,6,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 4, 10, 11]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 5 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(4716158501352293,9432317002704587),(311266461089251372,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR09RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR09RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR09RLL : native3View.lookup (655,3141,7,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,7,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR09RLR : native3View.lookup (655,3141,8,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,8,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR09RRL : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR09RRL : native3View.lookup (655,3141,9,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,9,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR09RRR : native3View.lookup (655,3141,10,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,10,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 5 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (655,3141,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(311266461089251372,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(311266461089251372,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 4, 5, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(4716158501352293,9432317002704587),(311266461089251372,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 4, 5, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (655,3141,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(311266461089251372,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR11L : Box := [(4716158501352293,9432317002704587),(311266461089251372,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(4716158501352293,9432317002704587),(311266461089251372,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR11RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR11RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR11RLL : native3View.lookup (655,3141,11,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,11,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR11RLR : native3View.lookup (655,3141,12,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,12,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 3 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR11RRL : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR11RRL : native3View.lookup (655,3141,13,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3141,13,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 8, 4, 5, 10, 11]⟩,(.cut 2 7 true (.side 9 true) (.cut 1 5 true (.side 8 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,1) .done (.branch (1,0) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)) .done)

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 3 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (655,3141,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR12L : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR12LL : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 4, 5, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR12LRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR12LRL : native3View.lookup (655,3187,0,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3187,0,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR12LRR : native3View.lookup (655,3187,1,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3187,1,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR12RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 4, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (2,3) .done .done)) .done))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR12RRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR12RRL : native3View.lookup (655,3187,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3187,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(318340698841279812,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR12RRR : native3View.lookup (655,3187,3,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3187,3,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 1 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (655,3187,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR13LLL : Box := [(4716158501352293,9432317002704587),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 4, 5, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(4716158501352293,9432317002704587),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,0),(6458161865649291,8610882487532388)]

theorem exactR13LLR : native3View.lookup (655,3187,4,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3187,4,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 1 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 4, 5, 11]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (655,3187,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-32636361520455340,-21757574346970227),(0,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14L : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-32636361520455340,-21757574346970227),(0,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 7, 12, 1, 4, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(9432317002704587,18864634005409174),(311266461089251372,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-32636361520455340,-21757574346970227),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14RL : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-32636361520455340,-21757574346970227),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 0, 7, 12, 1, 4, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(12916323731298582,15069044353181679),(-32636361520455340,-21757574346970227),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (655,3340,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,0),(0,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def boxR15L : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def boxR15LL : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def boxR15LLL : Box := [(0,9432317002704587),(282969510081137611,297117985585194491),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 10]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(0,9432317002704587),(297117985585194491,311266461089251372),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

theorem exactR15LLR : native3View.lookup (655,3486,0,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3486,0,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 1 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def boxR15LRL : Box := [(0,9432317002704587),(282969510081137611,297117985585194491),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

theorem exactR15LRL : native3View.lookup (655,3486,1,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(655,3486,1,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,9432317002704587),(297117985585194491,311266461089251372),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 4, 5, 10, 11]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩] (.branch (0,0) (.branch (2,1) (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done)) .done) .done)

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,9432317002704587),(282969510081137611,311266461089251372),(212227132560853208,219301370312881648),(-10878787173485114,0),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5, 11]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (655,3486,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0655B003
