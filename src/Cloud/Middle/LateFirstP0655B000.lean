import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0655B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(311266461089251372,318340698841279812),(222838489188895868,226375608064910089),(-22097536446141637,-21757574346970227),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,16743520164586930),(-2719696793371279,-2039772595028460),(4305441243766194,8610882487532388)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 1, 9, 8, 5, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (655,1764,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,5895198126690366),(325414936593308252,332489174345336692),(224607048626902978,226375608064910089),(-21757574346970227,-19037877553598949),(4305441243766194,6886796463783906),(-13598483966856393,-10878787173485114),(5783988854102616,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 12, 1, 8, 4, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (655,2245,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(282969510081137611,297117985585194491),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13876611508036016),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR02L : Box := [(4716158501352293,7074237752028440),(282969510081137611,297117985585194491),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13876611508036016),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR02LL : Box := [(4716158501352293,7074237752028440),(282969510081137611,297117985585194491),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13876611508036016),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit

def boxR02LR : Box := [(4716158501352293,7074237752028440),(282969510081137611,297117985585194491),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13876611508036016),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR02LRL : Box := [(4716158501352293,7074237752028440),(282969510081137611,297117985585194491),(222838489188895868,224607048626902978),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13876611508036016),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := by decide +kernel

theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit

def boxR02LRR : Box := [(4716158501352293,7074237752028440),(282969510081137611,297117985585194491),(224607048626902978,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13876611508036016),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR02LRRL : Box := [(4716158501352293,7074237752028440),(282969510081137611,297117985585194491),(224607048626902978,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,13876611508036016),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR02LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 4, 5, 6]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR02LRRL : EfficientHigh.check ruleR02LRRL boxR02LRRL = true := by decide +kernel

theorem areaR02LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRL boxR02LRRL).symm.trans geometryR02LRRL) hit

def boxR02LRRR : Box := [(4716158501352293,7074237752028440),(282969510081137611,297117985585194491),(224607048626902978,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,13876611508036016),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR02LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 4, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR02LRRR : EfficientHigh.check ruleR02LRRR boxR02LRRR = true := by decide +kernel

theorem areaR02LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRRR boxR02LRRR).symm.trans geometryR02LRRR) hit

theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LRR 5 hit with left | right
  · exact areaR02LRRL p w left
  · exact areaR02LRRR p w right

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 2 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(7074237752028440,9432317002704587),(282969510081137611,297117985585194491),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,13876611508036016),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (655,3141,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488579676304801),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR03L : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488579676304801),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR03LL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488579676304801),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit

def boxR03LR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488579676304801),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR03LRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488579676304801),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit

def boxR03LRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488579676304801),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR03LRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16488579676304801),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR03LRRLL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16488579676304801),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR03LRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LRRLL : EfficientHigh.check ruleR03LRRLL boxR03LRRLL = true := by decide +kernel

theorem areaR03LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRLL boxR03LRRLL).symm.trans geometryR03LRRLL) hit

def boxR03LRRLR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16488579676304801),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR03LRRLRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16488579676304801),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR03LRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LRRLRL : EfficientHigh.check ruleR03LRRLRL boxR03LRRLRL = true := by decide +kernel

theorem areaR03LRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRLRL boxR03LRRLRL).symm.trans geometryR03LRRLRL) hit

def boxR03LRRLRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16488579676304801),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR03LRRLRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16488579676304801),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR03LRRLRRLL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(8610882487532388,16488579676304801),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR03LRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 9, 5, 0]⟩,.terminal⟩] .done

theorem geometryR03LRRLRRLL : EfficientHigh.check ruleR03LRRLRRLL boxR03LRRLRRLL = true := by decide +kernel

theorem areaR03LRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRLRRLL boxR03LRRLRRLL).symm.trans geometryR03LRRLRRLL) hit

def boxR03LRRLRRLR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16488579676304801),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR03LRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 9, 4, 5]⟩,.terminal⟩] .done

theorem geometryR03LRRLRRLR : EfficientHigh.check ruleR03LRRLRRLR boxR03LRRLRRLR = true := by decide +kernel

theorem areaR03LRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRLRRLR boxR03LRRLRRLR).symm.trans geometryR03LRRLRRLR) hit

theorem areaR03LRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRRLRRL 4 hit with left | right
  · exact areaR03LRRLRRLL p w left
  · exact areaR03LRRLRRLR p w right

def boxR03LRRLRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16488579676304801),(-679924198342820,0),(7534522176590839,8610882487532388)]

def ruleR03LRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LRRLRRR : EfficientHigh.check ruleR03LRRLRRR boxR03LRRLRRR = true := by decide +kernel

theorem areaR03LRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRLRRR boxR03LRRLRRR).symm.trans geometryR03LRRLRRR) hit

theorem areaR03LRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRRLRR 8 hit with left | right
  · exact areaR03LRRLRRL p w left
  · exact areaR03LRRLRRR p w right

theorem areaR03LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRRLR 7 hit with left | right
  · exact areaR03LRRLRL p w left
  · exact areaR03LRRLRR p w right

theorem areaR03LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRRL 7 hit with left | right
  · exact areaR03LRRLL p w left
  · exact areaR03LRRLR p w right

def boxR03LRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488579676304801),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR03LRRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488579676304801),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR03LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LRRRL : EfficientHigh.check ruleR03LRRRL boxR03LRRRL = true := by decide +kernel

theorem areaR03LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRRL boxR03LRRRL).symm.trans geometryR03LRRRL) hit

def boxR03LRRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488579676304801),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR03LRRRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488579676304801),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR03LRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LRRRRL : EfficientHigh.check ruleR03LRRRRL boxR03LRRRRL = true := by decide +kernel

theorem areaR03LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRRRL boxR03LRRRRL).symm.trans geometryR03LRRRRL) hit

def boxR03LRRRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488579676304801),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR03LRRRRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488579676304801),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR03LRRRRRLL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,16488579676304801),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR03LRRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 5, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LRRRRRLL : EfficientHigh.check ruleR03LRRRRRLL boxR03LRRRRRLL = true := by decide +kernel

theorem areaR03LRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRRRRLL boxR03LRRRRRLL).symm.trans geometryR03LRRRRRLL) hit

def boxR03LRRRRRLR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488579676304801),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR03LRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 9, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (0,1) .done (.branch (2,1) .done .done)))

theorem geometryR03LRRRRRLR : EfficientHigh.check ruleR03LRRRRRLR boxR03LRRRRRLR = true := by decide +kernel

theorem areaR03LRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRRRRLR boxR03LRRRRRLR).symm.trans geometryR03LRRRRRLR) hit

theorem areaR03LRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRRRRRL 4 hit with left | right
  · exact areaR03LRRRRRLL p w left
  · exact areaR03LRRRRRLR p w right

def boxR03LRRRRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488579676304801),(-679924198342820,0),(7534522176590839,8610882487532388)]

def ruleR03LRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LRRRRRR : EfficientHigh.check ruleR03LRRRRRR boxR03LRRRRRR = true := by decide +kernel

theorem areaR03LRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRRRRRR boxR03LRRRRRR).symm.trans geometryR03LRRRRRR) hit

theorem areaR03LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRRRRR 8 hit with left | right
  · exact areaR03LRRRRRL p w left
  · exact areaR03LRRRRRR p w right

theorem areaR03LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRRRR 7 hit with left | right
  · exact areaR03LRRRRL p w left
  · exact areaR03LRRRRR p w right

theorem areaR03LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRRR 7 hit with left | right
  · exact areaR03LRRRL p w left
  · exact areaR03LRRRR p w right

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRR 5 hit with left | right
  · exact areaR03LRRL p w left
  · exact areaR03LRRR p w right

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(7074237752028440,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488579676304801),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (655,3141,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488564544210053),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488564544210053),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR04LL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488564544210053),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit

def boxR04LR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488564544210053),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR04LRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488564544210053),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit

def boxR04LRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488564544210053),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR04LRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,16488564544210053),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR04LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 4, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (1,1) (.branch (0,1) .done .done) .done))

theorem geometryR04LRRL : EfficientHigh.check ruleR04LRRL boxR04LRRL = true := by decide +kernel

theorem areaR04LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRRL boxR04LRRL).symm.trans geometryR04LRRL) hit

def boxR04LRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488564544210053),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR04LRRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488564544210053),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR04LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04LRRRL : EfficientHigh.check ruleR04LRRRL boxR04LRRRL = true := by decide +kernel

theorem areaR04LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRRRL boxR04LRRRL).symm.trans geometryR04LRRRL) hit

def boxR04LRRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488564544210053),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR04LRRRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488564544210053),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR04LRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04LRRRRL : EfficientHigh.check ruleR04LRRRRL boxR04LRRRRL = true := by decide +kernel

theorem areaR04LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRRRRL boxR04LRRRRL).symm.trans geometryR04LRRRRL) hit

def boxR04LRRRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488564544210053),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR04LRRRRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488564544210053),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR04LRRRRRLL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,16488564544210053),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR04LRRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 5]⟩,.terminal⟩] .done

theorem geometryR04LRRRRRLL : EfficientHigh.check ruleR04LRRRRRLL boxR04LRRRRRLL = true := by decide +kernel

theorem areaR04LRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRRRRRLL boxR04LRRRRRLL).symm.trans geometryR04LRRRRRLL) hit

def boxR04LRRRRRLR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488564544210053),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR04LRRRRRLR : FullHigh.Rule := .corner [⟨⟨58100297589231616,[9, 4, 10, 11, 2, 12, 1]⟩,.terminal⟩,⟨⟨13957296448696320,[0, 2, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR04LRRRRRLR : EfficientHigh.check ruleR04LRRRRRLR boxR04LRRRRRLR = true := by decide +kernel

theorem areaR04LRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRRRRRLR boxR04LRRRRRLR).symm.trans geometryR04LRRRRRLR) hit

theorem areaR04LRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRRRRRL 4 hit with left | right
  · exact areaR04LRRRRRLL p w left
  · exact areaR04LRRRRRLR p w right

def boxR04LRRRRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,16488564544210053),(-679924198342820,0),(7534522176590839,8610882487532388)]

def ruleR04LRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04LRRRRRR : EfficientHigh.check ruleR04LRRRRRR boxR04LRRRRRR = true := by decide +kernel

theorem areaR04LRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRRRRRR boxR04LRRRRRR).symm.trans geometryR04LRRRRRR) hit

theorem areaR04LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRRRRR 8 hit with left | right
  · exact areaR04LRRRRRL p w left
  · exact areaR04LRRRRRR p w right

theorem areaR04LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRRRR 7 hit with left | right
  · exact areaR04LRRRRL p w left
  · exact areaR04LRRRRR p w right

theorem areaR04LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRRR 7 hit with left | right
  · exact areaR04LRRRL p w left
  · exact areaR04LRRRR p w right

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRR 5 hit with left | right
  · exact areaR04LRRL p w left
  · exact areaR04LRRR p w right

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(7074237752028440,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,16488564544210053),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (655,3141,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit

def boxR05LR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR05LRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit

def boxR05LRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR05LRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR05LRRLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR05LRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRLL : EfficientHigh.check ruleR05LRRLL boxR05LRRLL = true := by decide +kernel

theorem areaR05LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRLL boxR05LRRLL).symm.trans geometryR05LRRLL) hit

def boxR05LRRLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR05LRRLRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR05LRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRLRL : EfficientHigh.check ruleR05LRRLRL boxR05LRRLRL = true := by decide +kernel

theorem areaR05LRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRLRL boxR05LRRLRL).symm.trans geometryR05LRRLRL) hit

def boxR05LRRLRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR05LRRLRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR05LRRLRRLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR05LRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 9, 4, 5]⟩,.terminal⟩] .done

theorem geometryR05LRRLRRLL : EfficientHigh.check ruleR05LRRLRRLL boxR05LRRLRRLL = true := by decide +kernel

theorem areaR05LRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRLRRLL boxR05LRRLRRLL).symm.trans geometryR05LRRLRRLL) hit

def boxR05LRRLRRLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR05LRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 8, 5, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRLRRLR : EfficientHigh.check ruleR05LRRLRRLR boxR05LRRLRRLR = true := by decide +kernel

theorem areaR05LRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRLRRLR boxR05LRRLRRLR).symm.trans geometryR05LRRLRRLR) hit

theorem areaR05LRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRLRRL 6 hit with left | right
  · exact areaR05LRRLRRLL p w left
  · exact areaR05LRRLRRLR p w right

def boxR05LRRLRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-679924198342820,0),(7534522176590839,8610882487532388)]

def ruleR05LRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRLRRR : EfficientHigh.check ruleR05LRRLRRR boxR05LRRLRRR = true := by decide +kernel

theorem areaR05LRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRLRRR boxR05LRRLRRR).symm.trans geometryR05LRRLRRR) hit

theorem areaR05LRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRLRR 8 hit with left | right
  · exact areaR05LRRLRRL p w left
  · exact areaR05LRRLRRR p w right

theorem areaR05LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRLR 7 hit with left | right
  · exact areaR05LRRLRL p w left
  · exact areaR05LRRLRR p w right

theorem areaR05LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRL 7 hit with left | right
  · exact areaR05LRRLL p w left
  · exact areaR05LRRLR p w right

def boxR05LRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR05LRRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR05LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRL : EfficientHigh.check ruleR05LRRRL boxR05LRRRL = true := by decide +kernel

theorem areaR05LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRL boxR05LRRRL).symm.trans geometryR05LRRRL) hit

def boxR05LRRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR05LRRRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR05LRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRRL : EfficientHigh.check ruleR05LRRRRL boxR05LRRRRL = true := by decide +kernel

theorem areaR05LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRL boxR05LRRRRL).symm.trans geometryR05LRRRRL) hit

def boxR05LRRRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR05LRRRRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR05LRRRRRLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR05LRRRRRLLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR05LRRRRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 8, 5, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LRRRRRLLL : EfficientHigh.check ruleR05LRRRRRLLL boxR05LRRRRRLLL = true := by decide +kernel

theorem areaR05LRRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRRLLL boxR05LRRRRRLLL).symm.trans geometryR05LRRRRRLLL) hit

def boxR05LRRRRRLLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR05LRRRRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 9, 8, 4, 5, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRRRLLR : EfficientHigh.check ruleR05LRRRRRLLR boxR05LRRRRRLLR = true := by decide +kernel

theorem areaR05LRRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRRLLR boxR05LRRRRRLLR).symm.trans geometryR05LRRRRRLLR) hit

theorem areaR05LRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRRRLL 4 hit with left | right
  · exact areaR05LRRRRRLLL p w left
  · exact areaR05LRRRRRLLR p w right

def boxR05LRRRRRLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR05LRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 8, 5, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05LRRRRRLR : EfficientHigh.check ruleR05LRRRRRLR boxR05LRRRRRLR = true := by decide +kernel

theorem areaR05LRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRRLR boxR05LRRRRRLR).symm.trans geometryR05LRRRRRLR) hit

theorem areaR05LRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRRRL 6 hit with left | right
  · exact areaR05LRRRRRLL p w left
  · exact areaR05LRRRRRLR p w right

def boxR05LRRRRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-679924198342820,0),(7534522176590839,8610882487532388)]

def ruleR05LRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LRRRRRR : EfficientHigh.check ruleR05LRRRRRR boxR05LRRRRRR = true := by decide +kernel

theorem areaR05LRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRRRRRR boxR05LRRRRRR).symm.trans geometryR05LRRRRRR) hit

theorem areaR05LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRRR 8 hit with left | right
  · exact areaR05LRRRRRL p w left
  · exact areaR05LRRRRRR p w right

theorem areaR05LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRRR 7 hit with left | right
  · exact areaR05LRRRRL p w left
  · exact areaR05LRRRRR p w right

theorem areaR05LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRRR 7 hit with left | right
  · exact areaR05LRRRL p w left
  · exact areaR05LRRRR p w right

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRR 5 hit with left | right
  · exact areaR05LRRL p w left
  · exact areaR05LRRR p w right

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 2 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(7074237752028440,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 0 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (655,3141,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR06LL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit

def boxR06LR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR06LRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit

def boxR06LRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR06LRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR06LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06LRRL : EfficientHigh.check ruleR06LRRL boxR06LRRL = true := by decide +kernel

theorem areaR06LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRL boxR06LRRL).symm.trans geometryR06LRRL) hit

def boxR06LRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR06LRRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR06LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06LRRRL : EfficientHigh.check ruleR06LRRRL boxR06LRRRL = true := by decide +kernel

theorem areaR06LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRL boxR06LRRRL).symm.trans geometryR06LRRRL) hit

def boxR06LRRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR06LRRRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR06LRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06LRRRRL : EfficientHigh.check ruleR06LRRRRL boxR06LRRRRL = true := by decide +kernel

theorem areaR06LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRRL boxR06LRRRRL).symm.trans geometryR06LRRRRL) hit

def boxR06LRRRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR06LRRRRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR06LRRRRRLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR06LRRRRRLLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR06LRRRRRLLLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR06LRRRRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR06LRRRRRLLLL : EfficientHigh.check ruleR06LRRRRRLLLL boxR06LRRRRRLLLL = true := by decide +kernel

theorem areaR06LRRRRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRRRLLLL boxR06LRRRRRLLLL).symm.trans geometryR06LRRRRRLLLL) hit

def boxR06LRRRRRLLLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR06LRRRRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06LRRRRRLLLR : EfficientHigh.check ruleR06LRRRRRLLLR boxR06LRRRRRLLLR = true := by decide +kernel

theorem areaR06LRRRRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRRRLLLR boxR06LRRRRRLLLR).symm.trans geometryR06LRRRRRLLLR) hit

theorem areaR06LRRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRRRRRLLL 4 hit with left | right
  · exact areaR06LRRRRRLLLL p w left
  · exact areaR06LRRRRRLLLR p w right

def boxR06LRRRRRLLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR06LRRRRRLLRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR06LRRRRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 5]⟩,.terminal⟩] .done

theorem geometryR06LRRRRRLLRL : EfficientHigh.check ruleR06LRRRRRLLRL boxR06LRRRRRLLRL = true := by decide +kernel

theorem areaR06LRRRRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRRRLLRL boxR06LRRRRRLLRL).symm.trans geometryR06LRRRRRLLRL) hit

def boxR06LRRRRRLLRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR06LRRRRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06LRRRRRLLRR : EfficientHigh.check ruleR06LRRRRRLLRR boxR06LRRRRRLLRR = true := by decide +kernel

theorem areaR06LRRRRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRRRLLRR boxR06LRRRRRLLRR).symm.trans geometryR06LRRRRRLLRR) hit

theorem areaR06LRRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRRRRRLLR 4 hit with left | right
  · exact areaR06LRRRRRLLRL p w left
  · exact areaR06LRRRRRLLRR p w right

theorem areaR06LRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRRRRRLL 3 hit with left | right
  · exact areaR06LRRRRRLLL p w left
  · exact areaR06LRRRRRLLR p w right

def boxR06LRRRRRLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR06LRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06LRRRRRLR : EfficientHigh.check ruleR06LRRRRRLR boxR06LRRRRRLR = true := by decide +kernel

theorem areaR06LRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRRRLR boxR06LRRRRRLR).symm.trans geometryR06LRRRRRLR) hit

theorem areaR06LRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRRRRRL 6 hit with left | right
  · exact areaR06LRRRRRLL p w left
  · exact areaR06LRRRRRLR p w right

def boxR06LRRRRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,17221764975064777),(-679924198342820,0),(7534522176590839,8610882487532388)]

def ruleR06LRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06LRRRRRR : EfficientHigh.check ruleR06LRRRRRR boxR06LRRRRRR = true := by decide +kernel

theorem areaR06LRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRRRRR boxR06LRRRRRR).symm.trans geometryR06LRRRRRR) hit

theorem areaR06LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRRRRR 8 hit with left | right
  · exact areaR06LRRRRRL p w left
  · exact areaR06LRRRRRR p w right

theorem areaR06LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRRRR 7 hit with left | right
  · exact areaR06LRRRRL p w left
  · exact areaR06LRRRRR p w right

theorem areaR06LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRRR 7 hit with left | right
  · exact areaR06LRRRL p w left
  · exact areaR06LRRRR p w right

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRR 5 hit with left | right
  · exact areaR06LRRL p w left
  · exact areaR06LRRR p w right

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 7 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(7074237752028440,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (655,3141,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR07L : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR07LL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨49894161321190400,[9, 4, 10, 11, 2, 12, 1]⟩,.terminal⟩,⟨⟨4040369337022208,[7, 1, 9, 4, 10, 11, 0]⟩,.terminal⟩,⟨⟨18123063379715328,[1, 9, 4, 10, 11, 0, 2]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(7074237752028440,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 0 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (655,3141,7,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR08L : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR08LL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit

def boxR08LR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR08LRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,224607048626902978),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit

def boxR08LRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR08LRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR08LRRLL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR08LRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LRRLL : EfficientHigh.check ruleR08LRRLL boxR08LRRLL = true := by decide +kernel

theorem areaR08LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLL boxR08LRRLL).symm.trans geometryR08LRRLL) hit

def boxR08LRRLR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR08LRRLRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR08LRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LRRLRL : EfficientHigh.check ruleR08LRRLRL boxR08LRRLRL = true := by decide +kernel

theorem areaR08LRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRL boxR08LRRLRL).symm.trans geometryR08LRRLRL) hit

def boxR08LRRLRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR08LRRLRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR08LRRLRRLL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR08LRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 8, 5, 10, 11, 0]⟩,(.rotate 1 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR08LRRLRRLL : EfficientHigh.check ruleR08LRRLRRLL boxR08LRRLRRLL = true := by decide +kernel

theorem areaR08LRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRRLL boxR08LRRLRRLL).symm.trans geometryR08LRRLRRLL) hit

def boxR08LRRLRRLR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR08LRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 9, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08LRRLRRLR : EfficientHigh.check ruleR08LRRLRRLR boxR08LRRLRRLR = true := by decide +kernel

theorem areaR08LRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRRLR boxR08LRRLRRLR).symm.trans geometryR08LRRLRRLR) hit

theorem areaR08LRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLRRL 4 hit with left | right
  · exact areaR08LRRLRRLL p w left
  · exact areaR08LRRLRRLR p w right

def boxR08LRRLRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(7534522176590839,8610882487532388)]

def ruleR08LRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LRRLRRR : EfficientHigh.check ruleR08LRRLRRR boxR08LRRLRRR = true := by decide +kernel

theorem areaR08LRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRLRRR boxR08LRRLRRR).symm.trans geometryR08LRRLRRR) hit

theorem areaR08LRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLRR 8 hit with left | right
  · exact areaR08LRRLRRL p w left
  · exact areaR08LRRLRRR p w right

theorem areaR08LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRLR 7 hit with left | right
  · exact areaR08LRRLRL p w left
  · exact areaR08LRRLRR p w right

theorem areaR08LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRL 7 hit with left | right
  · exact areaR08LRRLL p w left
  · exact areaR08LRRLR p w right

def boxR08LRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR08LRRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR08LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LRRRL : EfficientHigh.check ruleR08LRRRL boxR08LRRRL = true := by decide +kernel

theorem areaR08LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRRL boxR08LRRRL).symm.trans geometryR08LRRRL) hit

def boxR08LRRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR08LRRRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR08LRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LRRRRL : EfficientHigh.check ruleR08LRRRRL boxR08LRRRRL = true := by decide +kernel

theorem areaR08LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRRRL boxR08LRRRRL).symm.trans geometryR08LRRRRL) hit

def boxR08LRRRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR08LRRRRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR08LRRRRRLL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR08LRRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 5, 10, 11]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR08LRRRRRLL : EfficientHigh.check ruleR08LRRRRRLL boxR08LRRRRRLL = true := by decide +kernel

theorem areaR08LRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRRRRLL boxR08LRRRRRLL).symm.trans geometryR08LRRRRRLL) hit

def boxR08LRRRRRLR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR08LRRRRRLRL : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR08LRRRRRLRLL : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6458161865649291,6996342021120065)]

def boxR08LRRRRRLRLLL : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6458161865649291,6996342021120065)]

def boxR08LRRRRRLRLLLL : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,12731961854936752),(-679924198342820,0),(6458161865649291,6996342021120065)]

def ruleR08LRRRRRLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LRRRRRLRLLLL : EfficientHigh.check ruleR08LRRRRRLRLLLL boxR08LRRRRRLRLLLL = true := by decide +kernel

theorem areaR08LRRRRRLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRRLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRRRRLRLLLL boxR08LRRRRRLRLLLL).symm.trans geometryR08LRRRRRLRLLLL) hit

def boxR08LRRRRRLRLLLR : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(12731961854936752,16853041222341117),(-679924198342820,0),(6458161865649291,6996342021120065)]

def ruleR08LRRRRRLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 5, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LRRRRRLRLLLR : EfficientHigh.check ruleR08LRRRRRLRLLLR boxR08LRRRRRLRLLLR = true := by decide +kernel

theorem areaR08LRRRRRLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRRLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRRRRLRLLLR boxR08LRRRRRLRLLLR).symm.trans geometryR08LRRRRRLRLLLR) hit

theorem areaR08LRRRRRLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRRLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRRRRLRLLL 6 hit with left | right
  · exact areaR08LRRRRRLRLLLL p w left
  · exact areaR08LRRRRRLRLLLR p w right

def boxR08LRRRRRLRLLR : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6458161865649291,6996342021120065)]

def ruleR08LRRRRRLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR08LRRRRRLRLLR : EfficientHigh.check ruleR08LRRRRRLRLLR boxR08LRRRRRLRLLR = true := by decide +kernel

theorem areaR08LRRRRRLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRRLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRRRRLRLLR boxR08LRRRRRLRLLR).symm.trans geometryR08LRRRRRLRLLR) hit

theorem areaR08LRRRRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRRLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRRRRLRLL 4 hit with left | right
  · exact areaR08LRRRRRLRLLL p w left
  · exact areaR08LRRRRRLRLLR p w right

def boxR08LRRRRRLRLR : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6996342021120065,7534522176590839)]

def ruleR08LRRRRRLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LRRRRRLRLR : EfficientHigh.check ruleR08LRRRRRLRLR boxR08LRRRRRLRLR = true := by decide +kernel

theorem areaR08LRRRRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRRLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRRRRLRLR boxR08LRRRRRLRLR).symm.trans geometryR08LRRRRRLRLR) hit

theorem areaR08LRRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRRRRLRL 8 hit with left | right
  · exact areaR08LRRRRRLRLL p w left
  · exact areaR08LRRRRRLRLR p w right

def boxR08LRRRRRLRR : Box := [(5895198126690366,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR08LRRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LRRRRRLRR : EfficientHigh.check ruleR08LRRRRRLRR boxR08LRRRRRLRR = true := by decide +kernel

theorem areaR08LRRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRRRRLRR boxR08LRRRRRLRR).symm.trans geometryR08LRRRRRLRR) hit

theorem areaR08LRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRRRRLR 0 hit with left | right
  · exact areaR08LRRRRRLRL p w left
  · exact areaR08LRRRRRLRR p w right

theorem areaR08LRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRRRRL 4 hit with left | right
  · exact areaR08LRRRRRLL p w left
  · exact areaR08LRRRRRLR p w right

def boxR08LRRRRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-679924198342820,0),(7534522176590839,8610882487532388)]

def ruleR08LRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08LRRRRRR : EfficientHigh.check ruleR08LRRRRRR boxR08LRRRRRR = true := by decide +kernel

theorem areaR08LRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRRRRR boxR08LRRRRRR).symm.trans geometryR08LRRRRRR) hit

theorem areaR08LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRRRR 8 hit with left | right
  · exact areaR08LRRRRRL p w left
  · exact areaR08LRRRRRR p w right

theorem areaR08LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRRR 7 hit with left | right
  · exact areaR08LRRRRL p w left
  · exact areaR08LRRRRR p w right

theorem areaR08LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRR 7 hit with left | right
  · exact areaR08LRRRL p w left
  · exact areaR08LRRRR p w right

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRR 3 hit with left | right
  · exact areaR08LRRL p w left
  · exact areaR08LRRR p w right

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(7074237752028440,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16853041222341117),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (655,3141,8,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR09L : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR09LL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR09LRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,224607048626902978),(-21757574346970227,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit

def boxR09LRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR09LRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR09LRRLL : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR09LRRLLL : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR09LRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRLLL : EfficientHigh.check ruleR09LRRLLL boxR09LRRLLL = true := by decide +kernel

theorem areaR09LRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRLLL boxR09LRRLLL).symm.trans geometryR09LRRLLL) hit

def boxR09LRRLLR : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR09LRRLLRL : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR09LRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRLLRL : EfficientHigh.check ruleR09LRRLLRL boxR09LRRLLRL = true := by decide +kernel

theorem areaR09LRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRLLRL boxR09LRRLLRL).symm.trans geometryR09LRRLLRL) hit

def boxR09LRRLLRR : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR09LRRLLRRL : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(227260284108399,4419071385820393),(-5439393586742557,0),(8610882487532388,16149024117071754),(-679924198342820,0),(6458161865649291,8610882487532388)]

def ruleR09LRRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 8, 5, 4, 10, 11, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LRRLLRRL : EfficientHigh.check ruleR09LRRLLRRL boxR09LRRLLRRL = true := by decide +kernel

theorem areaR09LRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRLLRRL boxR09LRRLLRRL).symm.trans geometryR09LRRLLRRL) hit

def boxR09LRRLLRRR : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(4419071385820393,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-679924198342820,0),(6458161865649291,8610882487532388)]

def ruleR09LRRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 9, 8, 5, 4, 11, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09LRRLLRRR : EfficientHigh.check ruleR09LRRLLRRR boxR09LRRLLRRR = true := by decide +kernel

theorem areaR09LRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRLLRRR boxR09LRRLLRRR).symm.trans geometryR09LRRLLRRR) hit

theorem areaR09LRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRLLRR 4 hit with left | right
  · exact areaR09LRRLLRRL p w left
  · exact areaR09LRRLLRRR p w right

theorem areaR09LRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRLLR 7 hit with left | right
  · exact areaR09LRRLLRL p w left
  · exact areaR09LRRLLRR p w right

theorem areaR09LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRLL 7 hit with left | right
  · exact areaR09LRRLLL p w left
  · exact areaR09LRRLLR p w right

def boxR09LRRLR : Box := [(5895198126690366,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR09LRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRLR : EfficientHigh.check ruleR09LRRLR boxR09LRRLR = true := by decide +kernel

theorem areaR09LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRLR boxR09LRRLR).symm.trans geometryR09LRRLR) hit

theorem areaR09LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRL 0 hit with left | right
  · exact areaR09LRRLL p w left
  · exact areaR09LRRLR p w right

def boxR09LRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR09LRRRL : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR09LRRRLL : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR09LRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRRLL : EfficientHigh.check ruleR09LRRRLL boxR09LRRRLL = true := by decide +kernel

theorem areaR09LRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRRLL boxR09LRRRLL).symm.trans geometryR09LRRRLL) hit

def boxR09LRRRLR : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR09LRRRLRL : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR09LRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRRLRL : EfficientHigh.check ruleR09LRRRLRL boxR09LRRRLRL = true := by decide +kernel

theorem areaR09LRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRRLRL boxR09LRRRLRL).symm.trans geometryR09LRRRLRL) hit

def boxR09LRRRLRR : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR09LRRRLRRL : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(227260284108399,4419071385820393),(-5439393586742557,0),(8610882487532388,16149024117071754),(-679924198342820,0),(6458161865649291,8610882487532388)]

def ruleR09LRRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 5, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LRRRLRRL : EfficientHigh.check ruleR09LRRRLRRL boxR09LRRRLRRL = true := by decide +kernel

theorem areaR09LRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRRLRRL boxR09LRRRLRRL).symm.trans geometryR09LRRRLRRL) hit

def boxR09LRRRLRRR : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(4419071385820393,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-679924198342820,0),(6458161865649291,8610882487532388)]

def ruleR09LRRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 5, 4, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09LRRRLRRR : EfficientHigh.check ruleR09LRRRLRRR boxR09LRRRLRRR = true := by decide +kernel

theorem areaR09LRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRRLRRR boxR09LRRRLRRR).symm.trans geometryR09LRRRLRRR) hit

theorem areaR09LRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRRLRR 4 hit with left | right
  · exact areaR09LRRRLRRL p w left
  · exact areaR09LRRRLRRR p w right

theorem areaR09LRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRRLR 7 hit with left | right
  · exact areaR09LRRRLRL p w left
  · exact areaR09LRRRLRR p w right

theorem areaR09LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRRL 7 hit with left | right
  · exact areaR09LRRRLL p w left
  · exact areaR09LRRRLR p w right

def boxR09LRRRR : Box := [(5895198126690366,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR09LRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09LRRRR : EfficientHigh.check ruleR09LRRRR boxR09LRRRR = true := by decide +kernel

theorem areaR09LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRRR boxR09LRRRR).symm.trans geometryR09LRRRR) hit

theorem areaR09LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRRR 0 hit with left | right
  · exact areaR09LRRRL p w left
  · exact areaR09LRRRR p w right

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRR 3 hit with left | right
  · exact areaR09LRRL p w left
  · exact areaR09LRRR p w right

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 2 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(7074237752028440,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(227260284108399,8610882487532388),(-5439393586742557,0),(8610882487532388,16149024117071754),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 0 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (655,3141,9,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR10L : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR10LL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR10LRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit

def boxR10LRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR10LRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR10LRRLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR10LRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10LRRLL : EfficientHigh.check ruleR10LRRLL boxR10LRRLL = true := by decide +kernel

theorem areaR10LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRLL boxR10LRRLL).symm.trans geometryR10LRRLL) hit

def boxR10LRRLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR10LRRLRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR10LRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10LRRLRL : EfficientHigh.check ruleR10LRRLRL boxR10LRRLRL = true := by decide +kernel

theorem areaR10LRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRLRL boxR10LRRLRL).symm.trans geometryR10LRRLRL) hit

def boxR10LRRLRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR10LRRLRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR10LRRLRRLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR10LRRLRRLLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR10LRRLRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 8, 5, 10, 11, 0]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10LRRLRRLLL : EfficientHigh.check ruleR10LRRLRRLLL boxR10LRRLRRLLL = true := by decide +kernel

theorem areaR10LRRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRLRRLLL boxR10LRRLRRLLL).symm.trans geometryR10LRRLRRLLL) hit

def boxR10LRRLRRLLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR10LRRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 9, 8, 4, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10LRRLRRLLR : EfficientHigh.check ruleR10LRRLRRLLR boxR10LRRLRRLLR = true := by decide +kernel

theorem areaR10LRRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRLRRLLR boxR10LRRLRRLLR).symm.trans geometryR10LRRLRRLLR) hit

theorem areaR10LRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRLRRLL 4 hit with left | right
  · exact areaR10LRRLRRLLL p w left
  · exact areaR10LRRLRRLLR p w right

def boxR10LRRLRRLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR10LRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 9, 8, 5, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR10LRRLRRLR : EfficientHigh.check ruleR10LRRLRRLR boxR10LRRLRRLR = true := by decide +kernel

theorem areaR10LRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRLRRLR boxR10LRRLRRLR).symm.trans geometryR10LRRLRRLR) hit

theorem areaR10LRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRLRRL 6 hit with left | right
  · exact areaR10LRRLRRLL p w left
  · exact areaR10LRRLRRLR p w right

def boxR10LRRLRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-679924198342820,0),(7534522176590839,8610882487532388)]

def ruleR10LRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10LRRLRRR : EfficientHigh.check ruleR10LRRLRRR boxR10LRRLRRR = true := by decide +kernel

theorem areaR10LRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRLRRR boxR10LRRLRRR).symm.trans geometryR10LRRLRRR) hit

theorem areaR10LRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRLRR 8 hit with left | right
  · exact areaR10LRRLRRL p w left
  · exact areaR10LRRLRRR p w right

theorem areaR10LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRLR 7 hit with left | right
  · exact areaR10LRRLRL p w left
  · exact areaR10LRRLRR p w right

theorem areaR10LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRL 7 hit with left | right
  · exact areaR10LRRLL p w left
  · exact areaR10LRRLR p w right

def boxR10LRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR10LRRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR10LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10LRRRL : EfficientHigh.check ruleR10LRRRL boxR10LRRRL = true := by decide +kernel

theorem areaR10LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRL boxR10LRRRL).symm.trans geometryR10LRRRL) hit

def boxR10LRRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR10LRRRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR10LRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10LRRRRL : EfficientHigh.check ruleR10LRRRRL boxR10LRRRRL = true := by decide +kernel

theorem areaR10LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRRL boxR10LRRRRL).symm.trans geometryR10LRRRRL) hit

def boxR10LRRRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR10LRRRRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR10LRRRRRLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR10LRRRRRLLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR10LRRRRRLLLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR10LRRRRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 5, 10, 11]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10LRRRRRLLLL : EfficientHigh.check ruleR10LRRRRRLLLL boxR10LRRRRRLLLL = true := by decide +kernel

theorem areaR10LRRRRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRRRLLLL boxR10LRRRRRLLLL).symm.trans geometryR10LRRRRRLLLL) hit

def boxR10LRRRRRLLLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR10LRRRRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 4, 5, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LRRRRRLLLR : EfficientHigh.check ruleR10LRRRRRLLLR boxR10LRRRRRLLLR = true := by decide +kernel

theorem areaR10LRRRRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRRRLLLR boxR10LRRRRRLLLR).symm.trans geometryR10LRRRRRLLLR) hit

theorem areaR10LRRRRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRRRRLLL 4 hit with left | right
  · exact areaR10LRRRRRLLLL p w left
  · exact areaR10LRRRRRLLLR p w right

def boxR10LRRRRRLLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR10LRRRRRLLRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR10LRRRRRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 5, 10, 11]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10LRRRRRLLRL : EfficientHigh.check ruleR10LRRRRRLLRL boxR10LRRRRRLLRL = true := by decide +kernel

theorem areaR10LRRRRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRRRLLRL boxR10LRRRRRLLRL).symm.trans geometryR10LRRRRRLLRL) hit

def boxR10LRRRRRLLRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR10LRRRRRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 4, 5, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR10LRRRRRLLRR : EfficientHigh.check ruleR10LRRRRRLLRR boxR10LRRRRRLLRR = true := by decide +kernel

theorem areaR10LRRRRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRRRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRRRLLRR boxR10LRRRRRLLRR).symm.trans geometryR10LRRRRRLLRR) hit

theorem areaR10LRRRRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRRRRLLR 4 hit with left | right
  · exact areaR10LRRRRRLLRL p w left
  · exact areaR10LRRRRRLLRR p w right

theorem areaR10LRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRRRRLL 3 hit with left | right
  · exact areaR10LRRRRRLLL p w left
  · exact areaR10LRRRRRLLR p w right

def boxR10LRRRRRLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR10LRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR10LRRRRRLR : EfficientHigh.check ruleR10LRRRRRLR boxR10LRRRRRLR = true := by decide +kernel

theorem areaR10LRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRRRLR boxR10LRRRRRLR).symm.trans geometryR10LRRRRRLR) hit

theorem areaR10LRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRRRRL 6 hit with left | right
  · exact areaR10LRRRRRLL p w left
  · exact areaR10LRRRRRLR p w right

def boxR10LRRRRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-679924198342820,0),(7534522176590839,8610882487532388)]

def ruleR10LRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10LRRRRRR : EfficientHigh.check ruleR10LRRRRRR boxR10LRRRRRR = true := by decide +kernel

theorem areaR10LRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRRRR boxR10LRRRRRR).symm.trans geometryR10LRRRRRR) hit

theorem areaR10LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRRRR 8 hit with left | right
  · exact areaR10LRRRRRL p w left
  · exact areaR10LRRRRRR p w right

theorem areaR10LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRRR 7 hit with left | right
  · exact areaR10LRRRRL p w left
  · exact areaR10LRRRRR p w right

theorem areaR10LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRR 7 hit with left | right
  · exact areaR10LRRRL p w left
  · exact areaR10LRRRR p w right

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRR 3 hit with left | right
  · exact areaR10LRRL p w left
  · exact areaR10LRRR p w right

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 2 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 7 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(7074237752028440,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (655,3141,10,0) = some boxR10 := by native_decide

def boxR11 : Box := [(4716158501352293,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,16649649295681841),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR11L : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,16649649295681841),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR11LL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,16649649295681841),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit

def boxR11LR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,16649649295681841),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR11LRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(222838489188895868,224607048626902978),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,16649649295681841),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit

def boxR11LRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,16649649295681841),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR11LRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,16649649295681841),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR11LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 4, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR11LRRL : EfficientHigh.check ruleR11LRRL boxR11LRRL = true := by decide +kernel

theorem areaR11LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRL boxR11LRRL).symm.trans geometryR11LRRL) hit

def boxR11LRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,16649649295681841),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR11LRRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,16649649295681841),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR11LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11LRRRL : EfficientHigh.check ruleR11LRRRL boxR11LRRRL = true := by decide +kernel

theorem areaR11LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRRL boxR11LRRRL).symm.trans geometryR11LRRRL) hit

def boxR11LRRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,16649649295681841),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR11LRRRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,16649649295681841),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR11LRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11LRRRRL : EfficientHigh.check ruleR11LRRRRL boxR11LRRRRL = true := by decide +kernel

theorem areaR11LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRRRL boxR11LRRRRL).symm.trans geometryR11LRRRRL) hit

def boxR11LRRRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,16649649295681841),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR11LRRRRRL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,16649649295681841),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR11LRRRRRLL : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(8610882487532388,16649649295681841),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR11LRRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 5, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11LRRRRRLL : EfficientHigh.check ruleR11LRRRRRLL boxR11LRRRRRLL = true := by decide +kernel

theorem areaR11LRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRRRRLL boxR11LRRRRRLL).symm.trans geometryR11LRRRRRLL) hit

def boxR11LRRRRRLR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,16649649295681841),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR11LRRRRRLRL : Box := [(4716158501352293,5895198126690366),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,16649649295681841),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR11LRRRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 4, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] (.branch (0,1) .done (.branch (1,1) .done .done))

theorem geometryR11LRRRRRLRL : EfficientHigh.check ruleR11LRRRRRLRL boxR11LRRRRRLRL = true := by decide +kernel

theorem areaR11LRRRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRRRRLRL boxR11LRRRRRLRL).symm.trans geometryR11LRRRRRLRL) hit

def boxR11LRRRRRLRR : Box := [(5895198126690366,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(8610882487532388,16649649295681841),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR11LRRRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11LRRRRRLRR : EfficientHigh.check ruleR11LRRRRRLRR boxR11LRRRRRLRR = true := by decide +kernel

theorem areaR11LRRRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRRRRLRR boxR11LRRRRRLRR).symm.trans geometryR11LRRRRRLRR) hit

theorem areaR11LRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRRRRRLR 0 hit with left | right
  · exact areaR11LRRRRRLRL p w left
  · exact areaR11LRRRRRLRR p w right

theorem areaR11LRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRRRRRL 4 hit with left | right
  · exact areaR11LRRRRRLL p w left
  · exact areaR11LRRRRRLR p w right

def boxR11LRRRRRR : Box := [(4716158501352293,7074237752028440),(311266461089251372,325414936593308252),(224607048626902978,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,16649649295681841),(-679924198342820,0),(7534522176590839,8610882487532388)]

def ruleR11LRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11LRRRRRR : EfficientHigh.check ruleR11LRRRRRR boxR11LRRRRRR = true := by decide +kernel

theorem areaR11LRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRRRRR boxR11LRRRRRR).symm.trans geometryR11LRRRRRR) hit

theorem areaR11LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRRRRR 8 hit with left | right
  · exact areaR11LRRRRRL p w left
  · exact areaR11LRRRRRR p w right

theorem areaR11LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRRRR 7 hit with left | right
  · exact areaR11LRRRRL p w left
  · exact areaR11LRRRRR p w right

theorem areaR11LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRRR 7 hit with left | right
  · exact areaR11LRRRL p w left
  · exact areaR11LRRRR p w right

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRR 5 hit with left | right
  · exact areaR11LRRL p w left
  · exact areaR11LRRR p w right

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 2 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(7074237752028440,9432317002704587),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(-5439393586742557,0),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,16649649295681841),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 0 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (655,3141,13,0) = some boxR11 := by native_decide

def boxR12 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR12L : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR12LL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit

def boxR12LR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR12LRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(222838489188895868,224607048626902978),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit

def boxR12LRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR12LRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR12LRRLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR12LRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12LRRLL : EfficientHigh.check ruleR12LRRLL boxR12LRRLL = true := by decide +kernel

theorem areaR12LRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRLL boxR12LRRLL).symm.trans geometryR12LRRLL) hit

def boxR12LRRLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR12LRRLRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR12LRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12LRRLRL : EfficientHigh.check ruleR12LRRLRL boxR12LRRLRL = true := by decide +kernel

theorem areaR12LRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRLRL boxR12LRRLRL).symm.trans geometryR12LRRLRL) hit

def boxR12LRRLRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR12LRRLRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR12LRRLRRLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR12LRRLRRLLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-8159090380113836),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR12LRRLRRLLLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR12LRRLRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 5, 10, 11]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LRRLRRLLLL : EfficientHigh.check ruleR12LRRLRRLLLL boxR12LRRLRRLLLL = true := by decide +kernel

theorem areaR12LRRLRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRLRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRLRRLLLL boxR12LRRLRRLLLL).symm.trans geometryR12LRRLRRLLLL) hit

def boxR12LRRLRRLLLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR12LRRLRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 9, 8, 4, 5, 10, 11]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12LRRLRRLLLR : EfficientHigh.check ruleR12LRRLRRLLLR boxR12LRRLRRLLLR = true := by decide +kernel

theorem areaR12LRRLRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRLRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRLRRLLLR boxR12LRRLRRLLLR).symm.trans geometryR12LRRLRRLLLR) hit

theorem areaR12LRRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRLRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRRLRRLLL 4 hit with left | right
  · exact areaR12LRRLRRLLLL p w left
  · exact areaR12LRRLRRLLLR p w right

def boxR12LRRLRRLLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-8159090380113836,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR12LRRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 4, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12LRRLRRLLR : EfficientHigh.check ruleR12LRRLRRLLR boxR12LRRLRRLLR = true := by decide +kernel

theorem areaR12LRRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRLRRLLR boxR12LRRLRRLLR).symm.trans geometryR12LRRLRRLLR) hit

theorem areaR12LRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRRLRRLL 3 hit with left | right
  · exact areaR12LRRLRRLLL p w left
  · exact areaR12LRRLRRLLR p w right

def boxR12LRRLRRLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR12LRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 5]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR12LRRLRRLR : EfficientHigh.check ruleR12LRRLRRLR boxR12LRRLRRLR = true := by decide +kernel

theorem areaR12LRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRLRRLR boxR12LRRLRRLR).symm.trans geometryR12LRRLRRLR) hit

theorem areaR12LRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRRLRRL 6 hit with left | right
  · exact areaR12LRRLRRLL p w left
  · exact areaR12LRRLRRLR p w right

def boxR12LRRLRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-679924198342820,0),(7534522176590839,8610882487532388)]

def ruleR12LRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12LRRLRRR : EfficientHigh.check ruleR12LRRLRRR boxR12LRRLRRR = true := by decide +kernel

theorem areaR12LRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRLRRR boxR12LRRLRRR).symm.trans geometryR12LRRLRRR) hit

theorem areaR12LRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRRLRR 8 hit with left | right
  · exact areaR12LRRLRRL p w left
  · exact areaR12LRRLRRR p w right

theorem areaR12LRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRRLR 7 hit with left | right
  · exact areaR12LRRLRL p w left
  · exact areaR12LRRLRR p w right

theorem areaR12LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRRL 7 hit with left | right
  · exact areaR12LRRLL p w left
  · exact areaR12LRRLR p w right

def boxR12LRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def boxR12LRRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388)]

def ruleR12LRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12LRRRL : EfficientHigh.check ruleR12LRRRL boxR12LRRRL = true := by decide +kernel

theorem areaR12LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRRL boxR12LRRRL).symm.trans geometryR12LRRRL) hit

def boxR12LRRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-1359848396685640,0),(6458161865649291,8610882487532388)]

def boxR12LRRRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-1359848396685640,-679924198342820),(6458161865649291,8610882487532388)]

def ruleR12LRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12LRRRRL : EfficientHigh.check ruleR12LRRRRL boxR12LRRRRL = true := by decide +kernel

theorem areaR12LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRRRL boxR12LRRRRL).symm.trans geometryR12LRRRRL) hit

def boxR12LRRRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,8610882487532388)]

def boxR12LRRRRRL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def boxR12LRRRRRLL : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,12916323731298582),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR12LRRRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 8, 4, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12LRRRRRLL : EfficientHigh.check ruleR12LRRRRRLL boxR12LRRRRRLL = true := by decide +kernel

theorem areaR12LRRRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRRRRLL boxR12LRRRRRLL).symm.trans geometryR12LRRRRRLL) hit

def boxR12LRRRRRLR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(12916323731298582,17221764975064777),(-679924198342820,0),(6458161865649291,7534522176590839)]

def ruleR12LRRRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 9, 8, 5, 10, 11]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR12LRRRRRLR : EfficientHigh.check ruleR12LRRRRRLR boxR12LRRRRRLR = true := by decide +kernel

theorem areaR12LRRRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRRRRLR boxR12LRRRRRLR).symm.trans geometryR12LRRRRRLR) hit

theorem areaR12LRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRRRRRL 6 hit with left | right
  · exact areaR12LRRRRRLL p w left
  · exact areaR12LRRRRRLR p w right

def boxR12LRRRRRR : Box := [(4716158501352293,7074237752028440),(325414936593308252,339563412097365133),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-5439393586742557,0),(8610882487532388,17221764975064777),(-679924198342820,0),(7534522176590839,8610882487532388)]

def ruleR12LRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12LRRRRRR : EfficientHigh.check ruleR12LRRRRRR boxR12LRRRRRR = true := by decide +kernel

theorem areaR12LRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRRRRRR boxR12LRRRRRR).symm.trans geometryR12LRRRRRR) hit

theorem areaR12LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRRRRR 8 hit with left | right
  · exact areaR12LRRRRRL p w left
  · exact areaR12LRRRRRR p w right

theorem areaR12LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRRRR 7 hit with left | right
  · exact areaR12LRRRRL p w left
  · exact areaR12LRRRRR p w right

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
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(7074237752028440,9432317002704587),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-10878787173485114,0),(8610882487532388,17221764975064777),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 4, 10, 11, 2, 12, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (655,3141,14,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,16863061551368032),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR13L : Box := [(4716158501352293,5895198126690366),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,16863061551368032),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def boxR13LL : Box := [(4716158501352293,5895198126690366),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,16863061551368032),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(4716158501352293,5895198126690366),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,16863061551368032),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 9, 4, 5, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 3 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(5895198126690366,7074237752028440),(311266461089251372,318340698841279812),(224607048626902978,226375608064910089),(-19037877553598949,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,16863061551368032),(-5439393586742557,0),(6458161865649291,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 12, 1, 9, 4]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (655,3187,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(212227132560853208,226375608064910089),(-21757574346970227,-19037877553598949),(2959653985837131,8447368674565582),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(0,8610882487532388)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (655,3880,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(56593902016227524,61310060517579817),(325414936593308252,332489174345336692),(198078657056796327,212227132560853208),(-21757574346970227,-19037877553598949),(2301585125981992,8399883440670528),(-21757574346970227,-10878787173485114),(2152720621883097,4305441243766194),(-21757574346970227,-10878787173485114),(8610882487532388,12693590105247646)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨48464621917947136,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨23592972119980800,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (655,3880,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0655B000
