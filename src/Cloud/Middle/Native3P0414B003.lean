import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0414B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 12, 1, 9, 4, 7]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 1 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (2,0) (.branch (2,1) (.branch (2,3) (.branch (0,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done) .done) .done) .done) .done)))

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR00RLR : native3View.lookup (414,559,0,0) = some boxR00RLR := by native_decide

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,559,0,0),boxR00RLR,exactR00RLR,hit⟩

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 5 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR00RRL : native3View.lookup (414,559,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,559,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR00RRR : native3View.lookup (414,559,2,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,559,2,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 5 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (414,559,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 12, 1, 9, 6, 4]⟩,(.cut 3 7 true (.side 12 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (414,559,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR02LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR02LLR : native3View.lookup (414,559,4,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,559,4,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 5 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (414,559,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR03LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR03LLL : native3View.lookup (414,559,5,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,559,5,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 1 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (414,559,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR04LRL : native3View.lookup (414,562,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,562,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 5 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (414,562,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05LLL : native3View.lookup (414,562,1,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,562,1,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (414,562,2,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,562,2,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (414,562,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 9, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR06RLR : native3View.lookup (414,575,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,575,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 12, 1, 9, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (414,575,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07LLL : native3View.lookup (414,577,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,577,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4]⟩,.terminal⟩] (.branch (1,1) (.branch (2,1) .done (.branch (1,0) (.branch (0,3) (.branch (0,1) .done (.branch (2,3) .done (.branch (0,0) .done (.branch (2,0) .done .done)))) .done) .done)) .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

theorem exactR07RLL : native3View.lookup (414,577,1,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,577,1,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (414,577,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-2719696793371279,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 9, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 12, 1, 9, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-2719696793371279,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 12, 1, 9, 6, 4, 10]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (414,584,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR09L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR09LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR09LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR09LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR09LLL : EfficientHigh.check ruleR09LLL boxR09LLL = true := by decide +kernel

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLL boxR09LLL).symm.trans geometryR09LLL) hit)

def boxR09LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR09LLR : native3View.lookup (414,585,0,0) = some boxR09LLR := by native_decide

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,585,0,0),boxR09LLR,exactR09LLR,hit⟩

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR09RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def boxR09RLL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

theorem exactR09RLR : native3View.lookup (414,585,1,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,585,1,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 6 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,8610882487532388),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 5 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 1 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (414,585,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10LL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10LLL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨7102646437749760,[12, 1, 9, 6, 4, 7, 10, 0, 2]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨41245993497912832,[2, 12, 1, 9, 4, 10, 0]⟩,.terminal⟩,⟨⟨21911723854351872,[0, 2, 12, 1, 9, 4]⟩,.terminal⟩,⟨⟨1797230247913472,[2, 12, 1, 9, 4, 7, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def boxR10LRL : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 9, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨7102646437749760,[12, 1, 9, 6, 4, 7, 10, 0, 2]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨41245993497912832,[2, 12, 1, 9, 4, 10, 0]⟩,.terminal⟩,⟨⟨21911723854351872,[0, 2, 12, 1, 9, 4]⟩,.terminal⟩,⟨⟨1797230247913472,[2, 12, 1, 9, 4, 7, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 5 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(224607048626902978,226375608064910089),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨7102646437749760,[12, 1, 9, 6, 4, 7, 10, 0, 2]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨41245993497912832,[2, 12, 1, 9, 4, 10, 0]⟩,.terminal⟩,⟨⟨21911723854351872,[0, 2, 12, 1, 9, 4]⟩,.terminal⟩,⟨⟨1797230247913472,[2, 12, 1, 9, 4, 7, 0]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done) .done)

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (414,590,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 9, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (414,593,0,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,593,0,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (414,593,1,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,593,1,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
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

theorem source_R11 : hybridView.lookup (414,593,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 9, 6, 4, 7, 10]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 5 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (414,593,2,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,593,2,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 5 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (414,593,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 9, 4, 10]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR13RLL : native3View.lookup (414,593,3,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,593,3,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR13RLR : native3View.lookup (414,593,4,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,593,4,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 5 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 9, 4, 7]⟩,.terminal⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 1, 9, 4, 7, 10]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) .done .done) .done))

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 5 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (414,593,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 9, 4, 10]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (414,593,5,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,593,5,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 5 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 1, 6, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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

theorem source_R14 : hybridView.lookup (414,593,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 4, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,2358079250676146),(113187804032455044,120262041784483484),(222838489188895868,224607048626902978),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(0,1359848396685639),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 4, 7, 10]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (414,608,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0414B003
