import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B021
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR00LL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR00LLR : native3View.lookup (527,2238,3,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2238,3,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00LRL : native3View.lookup (527,2238,4,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2238,4,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 2 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,2238,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (527,2238,5,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2238,5,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (527,2238,6,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2238,6,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 2 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRL : native3View.lookup (527,2238,7,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2238,7,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 2 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RRL : native3View.lookup (527,2238,8,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2238,8,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (527,2238,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR02LL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR02LLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR02LLL : native3View.lookup (527,2238,9,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2238,9,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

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

theorem source_R02 : hybridView.lookup (527,2238,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR03LL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR03LLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR03LLL : native3View.lookup (527,2238,10,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2238,10,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 5, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 2 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 5, 9]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR03RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 5, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR03RLR : native3View.lookup (527,2238,11,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2238,11,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 5, 9]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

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

theorem source_R03 : hybridView.lookup (527,2238,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 5]⟩,.terminal⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) (.branch (0,0) .done .done) .done) .done) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR04RL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR04RLL : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,3537118876014220),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 2 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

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

theorem source_R04 : hybridView.lookup (527,2238,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(4716158501352293,9432317002704587),(311266461089251372,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (527,2238,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06L : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR06LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR06LLR : native3View.lookup (527,2241,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2241,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 0 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06LRR : native3View.lookup (527,2241,1,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2241,1,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 0 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06RL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (527,2241,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2241,2,0),boxR06RRR,exactR06RRR,hit⟩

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

theorem source_R06 : hybridView.lookup (527,2241,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR07LL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR07LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR07LLR : native3View.lookup (527,2241,3,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2241,3,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 0 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (527,2241,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08LL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR08LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR08LLR : native3View.lookup (527,2241,4,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2241,4,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08LRR : native3View.lookup (527,2241,5,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2241,5,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 0 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08RL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (527,2241,6,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2241,6,0),boxR08RRR,exactR08RRR,hit⟩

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

theorem source_R08 : hybridView.lookup (527,2241,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR09LL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09LRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09LRR : native3View.lookup (527,2241,7,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2241,7,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 0 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR09RL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(7074237752028440,14148475504056880),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR09RRR : native3View.lookup (527,2241,8,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2241,8,0),boxR09RRR,exactR09RRR,hit⟩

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

theorem source_R09 : hybridView.lookup (527,2241,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10L : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10LL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR10LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit)

def boxR10LLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR10LLR : native3View.lookup (527,2241,9,0) = some boxR10LLR := by native_decide

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2241,9,0),boxR10LLR,exactR10LLR,hit⟩

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 0 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 1, 11, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10RL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR10RLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR10RLR : native3View.lookup (527,2241,10,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2241,10,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 0 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 1, 11, 5, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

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

theorem source_R10 : hybridView.lookup (527,2241,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR11L : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR11LL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR11LLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR11LLR : native3View.lookup (527,2241,11,0) = some boxR11LLR := by native_decide

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2241,11,0),boxR11LLR,exactR11LLR,hit⟩

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 0 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR11RL : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR11RLL : Box := [(0,4716158501352293),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨25524785292510976,[2, 7, 1, 5]⟩,.terminal⟩,⟨⟨31993709727732480,[2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨14539099017684480,[2, 7, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(4716158501352293,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR11RLR : native3View.lookup (527,2241,12,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2241,12,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 0 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,9432317002704587),(311266461089251372,313035020527258482),(0,7074237752028440),(-21077650148627408,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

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

theorem source_R11 : hybridView.lookup (527,2241,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR12L : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LLL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR12LLL : native3View.lookup (527,2242,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12LLR : native3View.lookup (527,2242,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12LRL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12LRR : native3View.lookup (527,2242,2,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,2,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR12RLL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

theorem exactR12RLL : native3View.lookup (527,2242,3,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,3,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RLR : native3View.lookup (527,2242,4,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,4,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 7 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,2242,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]

def boxR13L : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LLL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR13LLL : native3View.lookup (527,2242,5,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,5,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13LLR : native3View.lookup (527,2242,6,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,6,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 8 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13LRL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 8, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LRL : EfficientHigh.check ruleR13LRL boxR13LRL = true := by decide +kernel

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRL boxR13LRL).symm.trans geometryR13LRL) hit)

def boxR13LRR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13LRR : native3View.lookup (527,2242,7,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,7,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 8 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RLL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RLR : native3View.lookup (527,2242,8,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,8,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 8 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR13RRL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR13RRR : native3View.lookup (527,2242,9,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,9,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,2242,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR14L : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR14LL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR14LLL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR14LLL : native3View.lookup (527,2242,10,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,10,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 0, 7, 1, 11, 4, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 8 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR14LRL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR14LRL : native3View.lookup (527,2242,11,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,11,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

theorem exactR14LRR : native3View.lookup (527,2242,12,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,12,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 8 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR14RL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR14RLL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR14RLL : native3View.lookup (527,2242,13,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,13,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 8 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR14RRL : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

theorem exactR14RRL : native3View.lookup (527,2242,14,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,14,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,9432317002704587),(313035020527258482,314803579965265592),(0,7074237752028440),(-21757574346970227,-20397725950284588),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

theorem exactR14RRR : native3View.lookup (527,2242,15,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2242,15,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 8 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 6 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,2242,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(3537118876014219,4716158501352293),(313919300246262037,314803579965265592),(7074237752028440,14148475504056880),(-20397725950284588,-19717801751941769),(8610882487532388,9687242798473936),(-14278408165199213,-13598483966856393),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15L : Box := [(3537118876014219,4716158501352293),(313919300246262037,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(8610882487532388,9687242798473936),(-14278408165199213,-13598483966856393),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LL : Box := [(3537118876014219,4716158501352293),(313919300246262037,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(8610882487532388,9687242798473936),(-14278408165199213,-13598483966856393),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

def boxR15LLL : Box := [(3537118876014219,4716158501352293),(313919300246262037,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(8610882487532388,9687242798473936),(-14278408165199213,-13598483966856393),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(0,1076360310941548)]

def ruleR15LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15LLL : EfficientHigh.check ruleR15LLL boxR15LLL = true := by decide +kernel

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLL boxR15LLL).symm.trans geometryR15LLL) hit)

def boxR15LLR : Box := [(3537118876014219,4716158501352293),(313919300246262037,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(8610882487532388,9687242798473936),(-14278408165199213,-13598483966856393),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,2152720621883097)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 8 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(3537118876014219,4716158501352293),(313919300246262037,314803579965265592),(7074237752028440,10611356628042660),(-20397725950284588,-19717801751941769),(8610882487532388,9687242798473936),(-14278408165199213,-13598483966856393),(12378143575827807,12916323731298582),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 7 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(3537118876014219,4716158501352293),(313919300246262037,314803579965265592),(10611356628042660,14148475504056880),(-20397725950284588,-19717801751941769),(8610882487532388,9687242798473936),(-14278408165199213,-13598483966856393),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,2253,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B021
