import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0527B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR00L : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LLL : Box := [(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit

def boxR00LLR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LLRL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LLRLL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-12238635570170754,-11558711371827934),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LLRLL : EfficientHigh.check ruleR00LLRLL boxR00LLRLL = true := by decide +kernel

theorem areaR00LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLL boxR00LLRLL).symm.trans geometryR00LLRLL) hit

def boxR00LLRLR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LLRLRL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LLRLRLL : Box := [(0,4716158501352293),(312150740808254927,312592880667756704),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LLRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LLRLRLL : EfficientHigh.check ruleR00LLRLRLL boxR00LLRLRLL = true := by decide +kernel

theorem areaR00LLRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLRLL boxR00LLRLRLL).symm.trans geometryR00LLRLRLL) hit

def boxR00LLRLRLR : Box := [(0,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LLRLRLRL : Box := [(0,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12916323731298582,13992684042240130),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LLRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00LLRLRLRL : EfficientHigh.check ruleR00LLRLRLRL boxR00LLRLRLRL = true := by decide +kernel

theorem areaR00LLRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLRLRL boxR00LLRLRLRL).symm.trans geometryR00LLRLRLRL) hit

def boxR00LLRLRLRR : Box := [(0,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(13992684042240130,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LLRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LLRLRLRR : EfficientHigh.check ruleR00LLRLRLRR boxR00LLRLRLRR = true := by decide +kernel

theorem areaR00LLRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLRLRR boxR00LLRLRLRR).symm.trans geometryR00LLRLRLRR) hit

theorem areaR00LLRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRLRLR 6 hit with left | right
  · exact areaR00LLRLRLRL p w left
  · exact areaR00LLRLRLRR p w right

theorem areaR00LLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRLRL 1 hit with left | right
  · exact areaR00LLRLRLL p w left
  · exact areaR00LLRLRLR p w right

def boxR00LLRLRR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7516377611530217,7958517471031995),(-17678029156913310,-16318180760227671),(8610882487532388,9687242798473936),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LLRLRR : EfficientHigh.check ruleR00LLRLRR boxR00LLRLRR = true := by decide +kernel

theorem areaR00LLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLRR boxR00LLRLRR).symm.trans geometryR00LLRLRR) hit

theorem areaR00LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRLR 2 hit with left | right
  · exact areaR00LLRLRL p w left
  · exact areaR00LLRLRR p w right

theorem areaR00LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRL 5 hit with left | right
  · exact areaR00LLRLL p w left
  · exact areaR00LLRLR p w right

def boxR00LLRR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LLRRL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-12238635570170754,-11558711371827934),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LLRRL : EfficientHigh.check ruleR00LLRRL boxR00LLRRL = true := by decide +kernel

theorem areaR00LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRRL boxR00LLRRL).symm.trans geometryR00LLRRL) hit

def boxR00LLRRR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7958517471031995),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LLRRRL : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LLRRRLL : Box := [(0,4716158501352293),(312150740808254927,312592880667756704),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LLRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LLRRRLL : EfficientHigh.check ruleR00LLRRRLL boxR00LLRRRLL = true := by decide +kernel

theorem areaR00LLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRRRLL boxR00LLRRRLL).symm.trans geometryR00LLRRRLL) hit

def boxR00LLRRRLR : Box := [(0,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def boxR00LLRRRLRL : Box := [(0,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12916323731298582,13992684042240130),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LLRRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done

theorem geometryR00LLRRRLRL : EfficientHigh.check ruleR00LLRRRLRL boxR00LLRRRLRL = true := by decide +kernel

theorem areaR00LLRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRRRLRL boxR00LLRRRLRL).symm.trans geometryR00LLRRRLRL) hit

def boxR00LLRRRLRR : Box := [(0,4716158501352293),(312592880667756704,313035020527258482),(7074237752028440,7516377611530217),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(13992684042240130,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LLRRRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LLRRRLRR : EfficientHigh.check ruleR00LLRRRLRR boxR00LLRRRLRR = true := by decide +kernel

theorem areaR00LLRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRRRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRRRLRR boxR00LLRRRLRR).symm.trans geometryR00LLRRRLRR) hit

theorem areaR00LLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRRRLR 6 hit with left | right
  · exact areaR00LLRRRLRL p w left
  · exact areaR00LLRRRLRR p w right

theorem areaR00LLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRRRL 1 hit with left | right
  · exact areaR00LLRRRLL p w left
  · exact areaR00LLRRRLR p w right

def boxR00LLRRRR : Box := [(0,4716158501352293),(312150740808254927,313035020527258482),(7516377611530217,7958517471031995),(-17678029156913310,-16318180760227671),(9687242798473936,10763603109415485),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LLRRRR : EfficientHigh.check ruleR00LLRRRR boxR00LLRRRR = true := by decide +kernel

theorem areaR00LLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRRRR boxR00LLRRRR).symm.trans geometryR00LLRRRR) hit

theorem areaR00LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRRR 2 hit with left | right
  · exact areaR00LLRRRL p w left
  · exact areaR00LLRRRR p w right

theorem areaR00LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRR 5 hit with left | right
  · exact areaR00LLRRL p w left
  · exact areaR00LLRRR p w right

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLR 4 hit with left | right
  · exact areaR00LLRL p w left
  · exact areaR00LLRR p w right

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 1 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7958517471031995,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (527,2439,10,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-12238635570170754),(16145404664123228,16798093704007495),(-4079545190056918,-2719696793371279),(2152720621883097,4068871839084035)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨28962436914176512,[0, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨3346899498566400,[0, 9, 1, 8, 5]⟩,.terminal⟩,⟨⟨39748257625185024,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (527,2445,5,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11216018154734496,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(11216018154734496,12066170943016539),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨13616684014290432,[7, 1, 8, 4, 5, 0, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17556756507600128,[2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨13292947718080768,[1, 4, 5, 0, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8108665719925248,[2, 7, 10, 1, 11, 8, 4, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨10560279646652416,[9, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8027463466284800,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨894796965094144,[7, 1, 11, 5, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12066170943016539,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02RL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12066170943016539,12491247337157560),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨13616684014290432,[7, 1, 8, 4, 5, 0, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17556756507600128,[2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨13292947718080768,[1, 4, 5, 0, 2, 7]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8108665719925248,[2, 7, 10, 1, 11, 8, 4, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩,⟨⟨10560279646652416,[9, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8027463466284800,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨894796965094144,[7, 1, 11, 5, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-19037877553598949,-18357953355256130),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12491247337157560,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 7, 1, 11, 5, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (527,2459,4,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨16817176117239040,[2, 9, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨50022796548491776,[2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨5217621372197120,[2, 9, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (527,2467,9,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-19037877553598949,-18697915454427540),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨44268108914872576,[2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨27789485123055360,[2, 7, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18697915454427540,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨20068117651022336,[4, 0, 9, 7, 1, 11]⟩,.terminal⟩,⟨⟨51989476386905600,[2, 7, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (527,2467,10,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨52563329306842112,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨3422510494489856,[7, 1, 11, 4, 12, 9, 0]⟩,.terminal⟩,⟨⟨16071754236595968,[7, 1, 11, 4, 12, 9, 2]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (527,2467,13,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-18357953355256130),(10763603109415485,11839963420357033),(-11558711371827934,-10878787173485114),(12916323731298582,15069044353181679),(-1359848396685640,0),(4305441243766194,6458161865649291)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨50589205283061504,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨21468388754866432,[11, 4, 0, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (527,2467,16,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(14076683020762024,15069044353181679),(-5439393586742557,-4079545190056918),(907878126865826,2152720621883097)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 4, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (527,2483,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR08L : Box := [(0,2358079250676146),(313035020527258482,313919300246262037),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR08LL : Box := [(0,2358079250676146),(313035020527258482,313477160386760259),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR08LLL : Box := [(0,2358079250676146),(313035020527258482,313477160386760259),(7074237752028440,10611356628042660),(-18357953355256130,-18017991256084720),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR08LLLL : Box := [(0,2358079250676146),(313035020527258482,313477160386760259),(7074237752028440,10611356628042660),(-18357953355256130,-18017991256084720),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR08LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 4, 5, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LLLL : EfficientHigh.check ruleR08LLLL boxR08LLLL = true := by decide +kernel

theorem areaR08LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLL boxR08LLLL).symm.trans geometryR08LLLL) hit

def boxR08LLLR : Box := [(0,2358079250676146),(313035020527258482,313477160386760259),(7074237752028440,10611356628042660),(-18357953355256130,-18017991256084720),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR08LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 4, 5, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LLLR : EfficientHigh.check ruleR08LLLR boxR08LLLR = true := by decide +kernel

theorem areaR08LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLR boxR08LLLR).symm.trans geometryR08LLLR) hit

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLL 4 hit with left | right
  · exact areaR08LLLL p w left
  · exact areaR08LLLR p w right

def boxR08LLR : Box := [(0,2358079250676146),(313035020527258482,313477160386760259),(7074237752028440,10611356628042660),(-18017991256084720,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 3 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,2358079250676146),(313477160386760259,313919300246262037),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,2358079250676146),(313919300246262037,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (527,2484,13,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,1179039625338073),(313035020527258482,313477160386760259),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(16145404664123228,16414494741858615),(-4079545190056918,-2719696793371279),(2152720621883097,3602183625537991)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 5, 6]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (527,2490,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11528801435478693),(-14975611594448341,-13598483966856393),(14441066024020839,15069044353181679),(-5439393586742557,-2719696793371279),(1093646207175307,2152720621883097)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 5, 2]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (527,2491,9,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11169702415590679),(-14044260706324659,-13598483966856393),(15174825621805298,15478742936179067),(-5439393586742557,-4835432053674557),(4305441243766194,4651507206620569)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (527,2491,28,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-12238635570170754),(15069044353181679,15750873484094885),(-5439393586742557,-2740388491787239),(4305441243766194,5832784815633221)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (527,2499,7,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,7074237752028440),(313035020527258482,313477160386760259),(0,3537118876014220),(-18697915454427540,-18357953355256130),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(11826134126909274,12916323731298582),(-4079545190056918,-2719696793371279),(2583542167996762,4305441243766194)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 1, 8, 4, 5, 0, 2]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (527,2503,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,7074237752028440),(313035020527258482,313477160386760259),(0,3537118876014220),(-19037877553598949,-18697915454427540),(8610882487532388,9687242798473936),(-14958332363542032,-13598483966856393),(11675980512453040,12916323731298582),(-4079545190056918,-2719696793371279),(2340409037073687,4305441243766194)]

def boxR14L : Box := [(4716158501352293,7074237752028440),(313035020527258482,313477160386760259),(0,3537118876014220),(-19037877553598949,-18697915454427540),(8610882487532388,9687242798473936),(-14958332363542032,-14278408165199213),(11675980512453040,12916323731298582),(-4079545190056918,-2719696793371279),(2340409037073687,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨60618046594751232,[7, 1, 8, 4, 5, 0, 2]⟩,.terminal⟩,⟨⟨1314388317584896,[7, 1, 4, 5, 9, 0, 2]⟩,.terminal⟩,⟨⟨10125159125591808,[0, 2, 7, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(4716158501352293,7074237752028440),(313035020527258482,313477160386760259),(0,3537118876014220),(-19037877553598949,-18697915454427540),(8610882487532388,9687242798473936),(-14278408165199213,-13598483966856393),(11675980512453040,12916323731298582),(-4079545190056918,-2719696793371279),(2340409037073687,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (527,2503,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,3537118876014220),(-19037877553598949,-17678029156913310),(8610882487532388,9833901619619332),(-13598483966856393,-12238635570170754),(10914998996792933,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 7, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (527,2521,10,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0527B005
