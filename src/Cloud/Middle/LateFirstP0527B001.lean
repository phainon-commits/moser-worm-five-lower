import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0527B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-20720102798955008,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-9271051826253733,-5439393586742557),(0,4305441243766194)]

def boxR00L : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-20720102798955008,-18519141779591340),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-9271051826253733,-5439393586742557),(0,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-18519141779591340,-16318180760227671),(8610882487532388,12916323731298582),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-9271051826253733,-5439393586742557),(0,4305441243766194)]

def boxR00RL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-18519141779591340,-16318180760227671),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-9271051826253733,-5439393586742557),(0,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (0,1) .done (.branch (0,3) .done .done)))))

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-18519141779591340,-16318180760227671),(10763603109415485,12916323731298582),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-9271051826253733,-5439393586742557),(0,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 7, 10, 1, 5, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 4 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (527,598,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(-18937346761564904,-16318180760227671),(8610882487532388,10563100692277130),(-10878787173485114,-7423046196310403),(12916323731298582,13347616534077257),(-5439393586742557,-2820579947040168),(4305441243766194,5821310364358621)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (527,598,8,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12007261698162713),(-8159090380113836,-6799241983428197),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02L : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12007261698162713),(-8159090380113836,-7479166181771017),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02LL : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12007261698162713),(-8159090380113836,-7819128280942427),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR02LLL : Box := [(0,9432317002704587),(309497901651244261,310382181370247816),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12007261698162713),(-8159090380113836,-7819128280942427),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit

def boxR02LLR : Box := [(0,9432317002704587),(310382181370247816,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12007261698162713),(-8159090380113836,-7819128280942427),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 1 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12007261698162713),(-7819128280942427,-7479166181771017),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,3) .done .done))

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,9432317002704587),(309497901651244261,311266461089251372),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,12007261698162713),(-7479166181771017,-6799241983428197),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨43622276909551872,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨28435317128376064,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (527,600,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5863661494678472),(8610882487532388,11413601518738376),(-15763541209126753,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(98530833511522,4305441243766194)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (527,615,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4743113305345045,8610882487532388),(-10878787173485114,-5439393586742557),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4743113305345045,8610882487532388),(-10878787173485114,-8159090380113836),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4743113305345045,8610882487532388),(-8159090380113836,-5439393586742557),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (0,1) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (2,3) .done .done))))

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (527,620,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(13454503886769356,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR05L : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR05RL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR05RRRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR05RRRRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13723593964504743),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR05RRRRLL : Box := [(0,4716158501352293),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13723593964504743),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05RRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.rotate 9 .terminal)⟩] .done

theorem geometryR05RRRRLL : EfficientHigh.check ruleR05RRRRLL boxR05RRRRLL = true := by decide +kernel

theorem areaR05RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRLL boxR05RRRRLL).symm.trans geometryR05RRRRLL) hit

def boxR05RRRRLR : Box := [(4716158501352293,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13723593964504743),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05RRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR05RRRRLR : EfficientHigh.check ruleR05RRRRLR boxR05RRRRLR = true := by decide +kernel

theorem areaR05RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRLR boxR05RRRRLR).symm.trans geometryR05RRRRLR) hit

theorem areaR05RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRRL 0 hit with left | right
  · exact areaR05RRRRLL p w left
  · exact areaR05RRRRLR p w right

def boxR05RRRRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(13723593964504743,13992684042240130),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05RRRRR : FullHigh.Rule := .corner [⟨⟨31446224733757440,[12, 9, 0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨40611369304170496,[12, 9, 0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR05RRRRR : EfficientHigh.check ruleR05RRRRR boxR05RRRRR = true := by decide +kernel

theorem areaR05RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRR boxR05RRRRR).symm.trans geometryR05RRRRR) hit

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRR 6 hit with left | right
  · exact areaR05RRRRL p w left
  · exact areaR05RRRRR p w right

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 8 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 4 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (527,620,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,13454503886769356),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06L : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,13454503886769356),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR06RL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,13454503886769356),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (0,1) .done (.branch (2,1) .done (.branch (2,3) .done .done)))

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR06RRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨36563091474509568,[0, 7, 1, 5]⟩,.terminal⟩,⟨⟨26242435203316480,[12, 9, 2, 1, 8, 4, 5]⟩,.terminal⟩,⟨⟨9252067360101888,[12, 9, 2, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (527,620,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4916737519331313,8610882487532388),(-10878787173485114,-5439393586742557),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR07L : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4916737519331313,8610882487532388),(-10878787173485114,-8159090380113836),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR07LL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4916737519331313,8610882487532388),(-10878787173485114,-8159090380113836),(13992684042240130,14530864197710904),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4916737519331313,8610882487532388),(-10878787173485114,-8159090380113836),(13992684042240130,14530864197710904),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR07LRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4916737519331313,8610882487532388),(-10878787173485114,-8159090380113836),(13992684042240130,14530864197710904),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit

def boxR07LRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4916737519331313,8610882487532388),(-10878787173485114,-8159090380113836),(13992684042240130,14530864197710904),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR07LRRL : Box := [(0,4716158501352293),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4916737519331313,8610882487532388),(-10878787173485114,-8159090380113836),(13992684042240130,14530864197710904),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 10, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR07LRRL : EfficientHigh.check ruleR07LRRL boxR07LRRL = true := by decide +kernel

theorem areaR07LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRRL boxR07LRRL).symm.trans geometryR07LRRL) hit

def boxR07LRRR : Box := [(4716158501352293,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4916737519331313,8610882487532388),(-10878787173485114,-8159090380113836),(13992684042240130,14530864197710904),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR07LRRR : EfficientHigh.check ruleR07LRRR boxR07LRRR = true := by decide +kernel

theorem areaR07LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRRR boxR07LRRR).symm.trans geometryR07LRRR) hit

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LRR 0 hit with left | right
  · exact areaR07LRRL p w left
  · exact areaR07LRRR p w right

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 8 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4916737519331313,8610882487532388),(-8159090380113836,-5439393586742557),(13992684042240130,14530864197710904),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (527,620,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,8610882487532388),(-10878787173485114,-5439393586742557),(13454503886769356,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR08L : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,8610882487532388),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR08LL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,8610882487532388),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit

def boxR08LR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,8610882487532388),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08LRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,8610882487532388),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit

def boxR08LRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,8610882487532388),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR08LRRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,6467588800389303),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08LRRL : EfficientHigh.check ruleR08LRRL boxR08LRRL = true := by decide +kernel

theorem areaR08LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRL boxR08LRRL).symm.trans geometryR08LRRL) hit

def boxR08LRRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6467588800389303,8610882487532388),(-10878787173485114,-8159090380113836),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR08LRRRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6467588800389303,8610882487532388),(-10878787173485114,-8159090380113836),(13454503886769356,13723593964504743),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR08LRRRLL : Box := [(0,4716158501352293),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6467588800389303,8610882487532388),(-10878787173485114,-8159090380113836),(13454503886769356,13723593964504743),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08LRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 7, 10, 1, 4, 5, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR08LRRRLL : EfficientHigh.check ruleR08LRRRLL boxR08LRRRLL = true := by decide +kernel

theorem areaR08LRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRRLL boxR08LRRRLL).symm.trans geometryR08LRRRLL) hit

def boxR08LRRRLR : Box := [(4716158501352293,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6467588800389303,8610882487532388),(-10878787173485114,-8159090380113836),(13454503886769356,13723593964504743),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08LRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR08LRRRLR : EfficientHigh.check ruleR08LRRRLR boxR08LRRRLR = true := by decide +kernel

theorem areaR08LRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRRLR boxR08LRRRLR).symm.trans geometryR08LRRRLR) hit

theorem areaR08LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRRL 0 hit with left | right
  · exact areaR08LRRRLL p w left
  · exact areaR08LRRRLR p w right

def boxR08LRRRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6467588800389303,8610882487532388),(-10878787173485114,-8159090380113836),(13723593964504743,13992684042240130),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR08LRRRRL : Box := [(0,4716158501352293),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6467588800389303,8610882487532388),(-10878787173485114,-8159090380113836),(13723593964504743,13992684042240130),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08LRRRRL : FullHigh.Rule := .corner [⟨⟨8209730068179456,[12, 9, 2, 10, 1, 4, 5]⟩,.terminal⟩,⟨⟨46404814684545792,[12, 9, 0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨17443049285202688,[12, 9, 0, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08LRRRRL : EfficientHigh.check ruleR08LRRRRL boxR08LRRRRL = true := by decide +kernel

theorem areaR08LRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRRRL boxR08LRRRRL).symm.trans geometryR08LRRRRL) hit

def boxR08LRRRRR : Box := [(4716158501352293,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6467588800389303,8610882487532388),(-10878787173485114,-8159090380113836),(13723593964504743,13992684042240130),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08LRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08LRRRRR : EfficientHigh.check ruleR08LRRRRR boxR08LRRRRR = true := by decide +kernel

theorem areaR08LRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRRRRR boxR08LRRRRR).symm.trans geometryR08LRRRRR) hit

theorem areaR08LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRRR 0 hit with left | right
  · exact areaR08LRRRRL p w left
  · exact areaR08LRRRRR p w right

theorem areaR08LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRRR 6 hit with left | right
  · exact areaR08LRRRL p w left
  · exact areaR08LRRRR p w right

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LRR 4 hit with left | right
  · exact areaR08LRRL p w left
  · exact areaR08LRRR p w right

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR08RL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR08RRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR08RRRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4324295113246218,6467588800389303),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 3, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08RRRL : EfficientHigh.check ruleR08RRRL boxR08RRRL = true := by decide +kernel

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRL boxR08RRRL).symm.trans geometryR08RRRL) hit

def boxR08RRRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6467588800389303,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13992684042240130),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR08RRRRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6467588800389303,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13723593964504743),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR08RRRRLL : Box := [(0,4716158501352293),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6467588800389303,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13723593964504743),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08RRRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR08RRRRLL : EfficientHigh.check ruleR08RRRRLL boxR08RRRRLL = true := by decide +kernel

theorem areaR08RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRLL boxR08RRRRLL).symm.trans geometryR08RRRRLL) hit

def boxR08RRRRLR : Box := [(4716158501352293,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6467588800389303,8610882487532388),(-8159090380113836,-5439393586742557),(13454503886769356,13723593964504743),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08RRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR08RRRRLR : EfficientHigh.check ruleR08RRRRLR boxR08RRRRLR = true := by decide +kernel

theorem areaR08RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRLR boxR08RRRRLR).symm.trans geometryR08RRRRLR) hit

theorem areaR08RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRL 0 hit with left | right
  · exact areaR08RRRRLL p w left
  · exact areaR08RRRRLR p w right

def boxR08RRRRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6467588800389303,8610882487532388),(-8159090380113836,-5439393586742557),(13723593964504743,13992684042240130),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08RRRRR : FullHigh.Rule := .corner [⟨⟨30084912395144448,[12, 9, 0, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨41972681642783488,[12, 9, 0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08RRRRR : EfficientHigh.check ruleR08RRRRR boxR08RRRRR = true := by decide +kernel

theorem areaR08RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRR boxR08RRRRR).symm.trans geometryR08RRRRR) hit

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRR 6 hit with left | right
  · exact areaR08RRRRL p w left
  · exact areaR08RRRRR p w right

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 4 hit with left | right
  · exact areaR08RRRL p w left
  · exact areaR08RRRR p w right

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 5 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (527,620,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(12916323731298582,13454503886769356),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR09L : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR09LL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨16375893045291008,[5, 12, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨55681700992636928,[9, 2, 1, 5, 12]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09LRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit

def boxR09LRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09LRRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR09LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09LRRL : EfficientHigh.check ruleR09LRRL boxR09LRRL = true := by decide +kernel

theorem areaR09LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRL boxR09LRRL).symm.trans geometryR09LRRL) hit

def boxR09LRRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-10878787173485114,-8159090380113836),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR09LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 7, 10, 1, 4, 5, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR09LRRR : EfficientHigh.check ruleR09LRRR boxR09LRRR = true := by decide +kernel

theorem areaR09LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRRR boxR09LRRR).symm.trans geometryR09LRRR) hit

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRR 8 hit with left | right
  · exact areaR09LRRL p w left
  · exact areaR09LRRR p w right

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 7 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,13454503886769356),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR09RL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,13454503886769356),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (0,1) .done (.branch (2,3) .done .done))

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09RRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR09RRRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR09RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR09RRRL : EfficientHigh.check ruleR09RRRL boxR09RRRL = true := by decide +kernel

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRL boxR09RRRL).symm.trans geometryR09RRRL) hit

def boxR09RRRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(12916323731298582,13454503886769356),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR09RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR09RRRR : EfficientHigh.check ruleR09RRRR boxR09RRRR = true := by decide +kernel

theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRR boxR09RRRR).symm.trans geometryR09RRRR) hit

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 8 hit with left | right
  · exact areaR09RRRL p w left
  · exact areaR09RRRR p w right

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (527,620,7,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(4630867029384343,8610882487532388),(-5439393586742557,-673721210432057),(12916323731298582,13154291773881019),(-10495726121275727,-5439393586742557),(0,4305441243766194)]

def boxR10L : Box := [(0,9432317002704587),(307729342213237151,308613621932240706),(0,7074237752028440),(-10878787173485114,-5439393586742557),(4630867029384343,8610882487532388),(-5439393586742557,-673721210432057),(12916323731298582,13154291773881019),(-10495726121275727,-5439393586742557),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-5439393586742557),(4630867029384343,8610882487532388),(-5439393586742557,-673721210432057),(12916323731298582,13154291773881019),(-10495726121275727,-5439393586742557),(0,4305441243766194)]

def boxR10RL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4630867029384343,8610882487532388),(-5439393586742557,-673721210432057),(12916323731298582,13154291773881019),(-10495726121275727,-5439393586742557),(0,4305441243766194)]

def boxR10RLL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4630867029384343,8610882487532388),(-5439393586742557,-673721210432057),(12916323731298582,13154291773881019),(-10495726121275727,-7967559854009142),(0,4305441243766194)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit

def boxR10RLR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4630867029384343,8610882487532388),(-5439393586742557,-673721210432057),(12916323731298582,13154291773881019),(-7967559854009142,-5439393586742557),(0,4305441243766194)]

def boxR10RLRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4630867029384343,8610882487532388),(-5439393586742557,-3056557398587307),(12916323731298582,13154291773881019),(-7967559854009142,-5439393586742557),(0,4305441243766194)]

def boxR10RLRLL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4630867029384343,8610882487532388),(-5439393586742557,-3056557398587307),(12916323731298582,13154291773881019),(-7967559854009142,-5439393586742557),(0,2152720621883097)]

def ruleR10RLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RLRLL : EfficientHigh.check ruleR10RLRLL boxR10RLRLL = true := by decide +kernel

theorem areaR10RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLL boxR10RLRLL).symm.trans geometryR10RLRLL) hit

def boxR10RLRLR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4630867029384343,8610882487532388),(-5439393586742557,-3056557398587307),(12916323731298582,13154291773881019),(-7967559854009142,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR10RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR10RLRLR : EfficientHigh.check ruleR10RLRLR boxR10RLRLR = true := by decide +kernel

theorem areaR10RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRLR boxR10RLRLR).symm.trans geometryR10RLRLR) hit

theorem areaR10RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLRL 8 hit with left | right
  · exact areaR10RLRLL p w left
  · exact areaR10RLRLR p w right

def boxR10RLRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-10878787173485114,-8159090380113836),(4630867029384343,8610882487532388),(-3056557398587307,-673721210432057),(12916323731298582,13154291773881019),(-7967559854009142,-5439393586742557),(0,4305441243766194)]

def ruleR10RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RLRR : EfficientHigh.check ruleR10RLRR boxR10RLRR = true := by decide +kernel

theorem areaR10RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLRR boxR10RLRR).symm.trans geometryR10RLRR) hit

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RLR 5 hit with left | right
  · exact areaR10RLRL p w left
  · exact areaR10RLRR p w right

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 7 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4630867029384343,8610882487532388),(-5439393586742557,-673721210432057),(12916323731298582,13154291773881019),(-10495726121275727,-5439393586742557),(0,4305441243766194)]

def boxR10RRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4630867029384343,8610882487532388),(-5439393586742557,-673721210432057),(12916323731298582,13154291773881019),(-10495726121275727,-7967559854009142),(0,4305441243766194)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4630867029384343,8610882487532388),(-5439393586742557,-673721210432057),(12916323731298582,13154291773881019),(-7967559854009142,-5439393586742557),(0,4305441243766194)]

def boxR10RRRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4630867029384343,8610882487532388),(-5439393586742557,-3056557398587307),(12916323731298582,13154291773881019),(-7967559854009142,-5439393586742557),(0,4305441243766194)]

def boxR10RRRLL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4630867029384343,8610882487532388),(-5439393586742557,-3056557398587307),(12916323731298582,13154291773881019),(-7967559854009142,-5439393586742557),(0,2152720621883097)]

def ruleR10RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RRRLL : EfficientHigh.check ruleR10RRRLL boxR10RRRLL = true := by decide +kernel

theorem areaR10RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLL boxR10RRRLL).symm.trans geometryR10RRRLL) hit

def boxR10RRRLR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4630867029384343,8610882487532388),(-5439393586742557,-3056557398587307),(12916323731298582,13154291773881019),(-7967559854009142,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR10RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 8 .terminal)⟩] .done

theorem geometryR10RRRLR : EfficientHigh.check ruleR10RRRLR boxR10RRRLR = true := by decide +kernel

theorem areaR10RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLR boxR10RRRLR).symm.trans geometryR10RRRLR) hit

theorem areaR10RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRL 8 hit with left | right
  · exact areaR10RRRLL p w left
  · exact areaR10RRRLR p w right

def boxR10RRRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(4630867029384343,8610882487532388),(-3056557398587307,-673721210432057),(12916323731298582,13154291773881019),(-7967559854009142,-5439393586742557),(0,4305441243766194)]

def ruleR10RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR10RRRR : EfficientHigh.check ruleR10RRRR boxR10RRRR = true := by decide +kernel

theorem areaR10RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRR boxR10RRRR).symm.trans geometryR10RRRR) hit

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRR 5 hit with left | right
  · exact areaR10RRRL p w left
  · exact areaR10RRRR p w right

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (527,620,13,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,13879767630654877),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR11L : Box := [(0,9432317002704587),(307729342213237151,308613621932240706),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,13879767630654877),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,13879767630654877),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR11RL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,13879767630654877),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR11RLL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,13879767630654877),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR11RLLL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,13879767630654877),(-10878787173485114,-8159090380113836),(0,4305441243766194)]

def ruleR11RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RLLL : EfficientHigh.check ruleR11RLLL boxR11RLLL = true := by decide +kernel

theorem areaR11RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLL boxR11RLLL).symm.trans geometryR11RLLL) hit

def boxR11RLLR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,13879767630654877),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR11RLLRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(12916323731298582,13879767630654877),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 10, 1, 8, 5, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RLLRL : EfficientHigh.check ruleR11RLLRL boxR11RLLRL = true := by decide +kernel

theorem areaR11RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRL boxR11RLLRL).symm.trans geometryR11RLLRL) hit

def boxR11RLLRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,13879767630654877),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR11RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 4, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR11RLLRR : EfficientHigh.check ruleR11RLLRR boxR11RLLRR = true := by decide +kernel

theorem areaR11RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLLRR boxR11RLLRR).symm.trans geometryR11RLLRR) hit

theorem areaR11RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLLR 4 hit with left | right
  · exact areaR11RLLRL p w left
  · exact areaR11RLLRR p w right

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RLL 7 hit with left | right
  · exact areaR11RLLL p w left
  · exact areaR11RLLR p w right

def boxR11RLR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388),(-2719696793371279,0),(12916323731298582,13879767630654877),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 5 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(12916323731298582,13879767630654877),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def boxR11RRL : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(12916323731298582,13879767630654877),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 4, 5, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit

def boxR11RRR : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(12916323731298582,13879767630654877),(-10878787173485114,-5439393586742557),(0,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 5 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 1 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (527,620,20,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(308613621932240706,309497901651244261),(0,7074237752028440),(-8159090380113836,-5439393586742557),(8610882487532388,10753436503472675),(-8927997870830144,-5439393586742557),(12916323731298582,13454503886769356),(-5439393586742557,0),(172320692110122,4305441243766194)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4, 5]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (527,628,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(307729342213237151,309497901651244261),(0,7074237752028440),(-5439393586742557,-772951723181687),(8610882487532388,11512702327818739),(-9825069520318103,-5439393586742557),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,0) .done .done))

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (527,628,9,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-14958332363542032,-13958263570720093),(10763603109415485,11354798198547785),(-14650048899401519,-13598483966856393),(16145404664123228,16531984288649487),(-6227298701838996,-5439393586742557),(2753662941760906,3949765680170923)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (527,656,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(309497901651244261,311266461089251372),(7074237752028440,8842797190035550),(-13598483966856393,-13015454083992500),(10763603109415485,11118286439940856),(-12915853195209515,-12238635570170754),(16145404664123228,16446473541804678),(-5896569477299654,-5439393586742557),(2847995699843779,3685674598021917)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 11, 4, 5, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (527,656,10,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0527B001
