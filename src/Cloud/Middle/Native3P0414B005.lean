import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0414B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR00L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR00LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR00LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR00LRL : native3View.lookup (414,852,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,852,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

theorem exactR00LRR : native3View.lookup (414,852,1,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,852,1,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 5 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 1 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (414,852,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def boxR01L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 9, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-17678029156913310,-16318180760227671),(6458161865649291,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(1359848396685639,2719696793371278),(6458161865649291,8610882487532388)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (414,852,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR02L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR02LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 12, 1, 9, 6, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR02LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

theorem exactR02LRL : native3View.lookup (414,862,0,0) = some boxR02LRL := by native_decide

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,862,0,0),boxR02LRL,exactR02LRL,hit⟩

def boxR02LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 12, 1, 9, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := by decide +kernel

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit)

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 5 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 1 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-19037877553598949),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 12, 1, 9, 6, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (414,862,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR03L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 12, 1, 9, 6, 4, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR03RL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def boxR03RLL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(0,1359848396685639),(6458161865649291,7534522176590839)]

theorem exactR03RLL : native3View.lookup (414,866,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,866,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(219301370312881648,222838489188895868),(-19037877553598949,-17678029156913310),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,7534522176590839)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 6, 4, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 5 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (414,866,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR04L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 9, 4, 10, 11]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR04RL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR04RLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388)]

theorem exactR04RLL : native3View.lookup (414,879,1,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,879,1,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 9, 4, 10, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (414,879,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR05L : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR05LL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR05LLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 9, 6, 4, 7, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR05LRL : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

theorem exactR05LRL : native3View.lookup (414,879,2,0) = some boxR05LRL := by native_decide

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,879,2,0),boxR05LRL,exactR05LRL,hit⟩

def boxR05LRR : Box := [(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

theorem exactR05LRR : native3View.lookup (414,879,3,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,879,3,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,4716158501352293),(113187804032455044,127336279536511924),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (414,879,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR06L : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR06LL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def boxR06LLL : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

theorem exactR06LLL : native3View.lookup (414,879,4,0) = some boxR06LLL := by native_decide

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,879,4,0),boxR06LLL,exactR06LLL,hit⟩

def boxR06LLR : Box := [(0,4716158501352293),(127336279536511924,134410517288540364),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (0,1) .done (.branch (2,1) (.branch (1,0) (.branch (0,3) .done (.branch (2,3) .done .done)) .done) .done)) .done)

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 9, 6, 4, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(222838489188895868,226375608064910089),(-16318180760227671,-13598483966856393),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(0,1359848396685639),(6458161865649291,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (414,879,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR07L : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR07LL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR07LLL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

theorem exactR07LLR : native3View.lookup (414,963,0,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,963,0,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 4 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR07LRL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

theorem exactR07LRR : native3View.lookup (414,963,1,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,963,1,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 4 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (414,963,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR08L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR08LL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR08LLL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

theorem exactR08LLR : native3View.lookup (414,963,2,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,963,2,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 4 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR08LRL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

theorem exactR08LRR : native3View.lookup (414,963,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,963,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 4 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (414,963,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR09L : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR09LL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR09LLL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

theorem exactR09LLL : native3View.lookup (414,963,4,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,963,4,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 9, 6, 7, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) (.branch (2,3) (.branch (2,0) .done .done) .done) .done) .done))

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 6 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR09LRL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

theorem exactR09LRL : native3View.lookup (414,963,5,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,963,5,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 9, 6, 7, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (0,3) (.branch (2,0) (.branch (2,3) (.branch (2,1) .done .done) .done) .done) .done) .done))

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 6 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 5 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (414,963,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR10L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR10LL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR10LLL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

theorem exactR10LLL : native3View.lookup (414,963,6,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,963,6,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 6, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 6 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR10LRL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

theorem exactR10LRL : native3View.lookup (414,963,7,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,963,7,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 7, 0]⟩,.terminal⟩] .done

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

def boxR10R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (414,963,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR11L : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR11LL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR11LLL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

theorem exactR11LLL : native3View.lookup (414,963,8,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,963,8,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 6, 7, 11, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 6 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR11RL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR11RLL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 9, 6, 4, 10, 11, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 6, 4, 10]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 6 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (414,963,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR12L : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR12LL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 9, 4, 7, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) (.branch (0,1) .done .done) .done))

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR12LRL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 9, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

theorem exactR12LRR : native3View.lookup (414,967,0,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,967,0,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 5 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨39600528487823104,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13092899729945856,[1, 9, 4, 11, 0, 2]⟩,.terminal⟩,⟨⟨3051131421261568,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨16313034398897408,[2, 1, 9, 4, 11]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (414,967,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR13L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR13LL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR13LLL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 9, 4, 7, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

theorem exactR13LLR : native3View.lookup (414,967,1,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,967,1,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR13LRL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 5, 1, 9, 4, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

theorem exactR13LRR : native3View.lookup (414,967,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,967,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨39600528487823104,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13092899729945856,[1, 9, 4, 11, 0, 2]⟩,.terminal⟩,⟨⟨3051131421261568,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨16313034398897408,[2, 1, 9, 4, 11]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (414,967,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR14L : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR14LL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR14LLL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,10763603109415485)]

theorem exactR14LLL : native3View.lookup (414,967,3,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,967,3,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 6, 4, 7, 0]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR14LRL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,10763603109415485)]

theorem exactR14LRL : native3View.lookup (414,967,4,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,967,4,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 6, 4, 7, 0]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨39600528487823104,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13092899729945856,[1, 9, 4, 11, 0, 2]⟩,.terminal⟩,⟨⟨3051131421261568,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨16313034398897408,[2, 1, 9, 4, 11]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (414,967,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR15L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR15LL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 9, 4, 7]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def boxR15LRL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(8610882487532388,10763603109415485)]

theorem exactR15LRL : native3View.lookup (414,967,5,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(414,967,5,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 6, 4, 7, 0]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(219301370312881648,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(0,5439393586742556),(8610882487532388,10763603109415485)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨39600528487823104,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨13092899729945856,[1, 9, 4, 11, 0, 2]⟩,.terminal⟩,⟨⟨3051131421261568,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨16313034398897408,[2, 1, 9, 4, 11]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (414,967,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0414B005
