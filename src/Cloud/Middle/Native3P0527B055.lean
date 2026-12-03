import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B055
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨48711179584686080,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17510746696721920,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5835667756519936,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00LRR : native3View.lookup (527,2984,2,0) = some boxR00LRR := by native_decide

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2984,2,0),boxR00LRR,exactR00LRR,hit⟩

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 4 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 7 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 5, 12, 9]⟩,(.cut 3 8 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,2984,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨48711179584686080,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17510746696721920,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5835667756519936,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR01LLR : native3View.lookup (527,2984,3,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2984,3,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(8610882487532388,9687242798473936),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨48711179584686080,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17510746696721920,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨5835667756519936,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRR : native3View.lookup (527,2984,4,0) = some boxR01LRR := by native_decide

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2984,4,0),boxR01LRR,exactR01LRR,hit⟩

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 4 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(8610882487532388,10763603109415485),(-10878787173485114,-9518938776799475),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (527,2984,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02L : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02RL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02RLL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,0) .done .done))

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 0 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (527,2996,0,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2996,0,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 0 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (527,2996,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR03L : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR03RL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RLL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 0 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 0 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (527,2996,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04L : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR04LLL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04LLL : EfficientHigh.check ruleR04LLL boxR04LLL = true := by decide +kernel

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLL boxR04LLL).symm.trans geometryR04LLL) hit)

def boxR04LLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04LLR : native3View.lookup (527,2996,1,0) = some boxR04LLR := by native_decide

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2996,1,0),boxR04LLR,exactR04LLR,hit⟩

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 0 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04RL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR04RLL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR04RLR : native3View.lookup (527,2996,2,0) = some boxR04RLR := by native_decide

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2996,2,0),boxR04RLR,exactR04RLR,hit⟩

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 0 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (527,2996,3,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2996,3,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 0 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (527,2996,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05L : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05RL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def boxR05RLL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR05RLR : native3View.lookup (527,2996,4,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2996,4,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 0 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 0 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (527,2996,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06L : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LLL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 0 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (1,3) (.branch (0,0) (.branch (1,0) (.branch (0,3) .done .done) .done) .done) .done))))

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06RL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 0 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (527,2996,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR07LL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR07LLL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR07RL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(0,7074237752028440),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (527,2996,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LLL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (527,2996,5,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2996,5,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08RL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 0 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (527,2996,6,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,4716158501352293),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(314803579965265592,318340698841279812),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-10878787173485114,-8159090380113836),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 3 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 0 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 8 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (527,2996,7,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10L : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10RL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (2,3) .done (.branch (2,1) .done (.branch (0,0) .done (.branch (1,0) (.branch (1,1) .done .done) .done)))) .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (527,3001,0,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,3001,0,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨51083886487207680,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17588498346468352,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨3385209204251904,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 0 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (527,3001,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR11RL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (527,3001,1,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,3001,1,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨51083886487207680,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17588498346468352,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨3385209204251904,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 0 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 8 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (527,3001,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12RL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR12RLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (527,3001,4,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,3001,4,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨51083886487207680,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17588498346468352,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨3385209204251904,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 0 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (527,3001,5,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,3001,5,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨51083886487207680,[0, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17588498346468352,[0, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨3385209204251904,[0, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,3001,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13RL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13RLL : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 4, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 0 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (527,3002,1,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,3002,1,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5, 12, 9]⟩,(.cut 2 7 true (.side 1 true) (.cut 2 5 true (.side 4 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 0 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 8 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,3002,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 6 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,3002,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15RL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15RLL : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 10, 1, 4, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,0) .done .done) .done))) .done))

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR15RLR : native3View.lookup (527,3002,5,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,3002,5,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 0 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (527,3002,6,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,3002,6,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(4716158501352293,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(9687242798473936,10225422953944710),(-8159090380113836,-7479166181771017),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (527,3002,7,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,3002,7,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 0 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,3002,6,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B055
