import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B036
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5, 12, 2]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,2491,7,0) = some boxR00 := by native_decide

def boxR01 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := by decide +kernel

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit)

def boxR01LRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 5 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RLL : native3View.lookup (527,2492,0,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2492,0,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 5 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RRL : native3View.lookup (527,2492,1,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2492,1,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 5 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (527,2492,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR02LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)

def boxR02LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 5]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (527,2492,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LLL : native3View.lookup (527,2492,2,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2492,2,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 5 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR03LRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR03LRL : native3View.lookup (527,2492,3,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2492,3,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 5 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03RLL : native3View.lookup (527,2492,4,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2492,4,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 5 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (527,2492,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR04LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4, 5]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (527,2492,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR05LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR05LLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR05LLL : native3View.lookup (527,2492,5,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2492,5,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 9]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (527,2492,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR06L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR06LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (527,2492,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07RLL : native3View.lookup (527,2493,0,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2493,0,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 5 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (527,2493,1,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2493,1,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 2 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (527,2493,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR08L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR08RLL : native3View.lookup (527,2493,2,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2493,2,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 2 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (527,2493,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,4305441243766194)]

def boxR09L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 8, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR09RLL : native3View.lookup (527,2493,3,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2493,3,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR09RLR : native3View.lookup (527,2493,4,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2493,4,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 7 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 2 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (527,2493,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR10L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR10LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR10LRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR10LRL : native3View.lookup (527,2493,5,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2493,5,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 5 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (527,2493,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR11L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR11LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR11LRL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

theorem exactR11LRL : native3View.lookup (527,2493,6,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2493,6,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-1359848396685640,0),(4305441243766194,6458161865649291)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 7 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 2 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (527,2493,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12LLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR12LLL : native3View.lookup (527,2493,7,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2493,7,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 5 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,2493,5,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR13LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨21996370114432256,[10, 1, 11, 8, 4, 12, 2, 7]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨32235561191863040,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4923922244916736,[8, 5, 0, 9, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7206039031458048,[7, 1, 11, 8, 5, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4178883647697920,[5, 0, 9, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1516817807559936,[0, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨21996370114432256,[10, 1, 11, 8, 4, 12, 2, 7]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨32235561191863040,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4923922244916736,[8, 5, 0, 9, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7206039031458048,[7, 1, 11, 8, 5, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4178883647697920,[5, 0, 9, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1516817807559936,[0, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) (.branch (1,0) (.branch (2,3) .done (.branch (0,3) (.branch (1,1) .done .done) .done)) .done) .done) .done)

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,2497,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR14L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR14LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR14LLL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(4305441243766194,6458161865649291)]

theorem exactR14LLL : native3View.lookup (527,2497,0,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2497,0,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-1359848396685640,0),(4305441243766194,6458161865649291)]

theorem exactR14LLR : native3View.lookup (527,2497,1,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2497,1,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 7 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨21996370114432256,[10, 1, 11, 8, 4, 12, 2, 7]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨32235561191863040,[7, 1, 8, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨4923922244916736,[8, 5, 0, 9, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7206039031458048,[7, 1, 11, 8, 5, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4178883647697920,[5, 0, 9, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1516817807559936,[0, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-12238635570170754,-10878787173485114),(12916323731298582,13992684042240130),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,2497,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR15LL : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨21109501972631296,[11, 5, 9, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11964465691934208,[0, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9550626498812672,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9418318322724352,[7, 1, 11, 8, 4, 5, 12, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6144473720203264,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨13870207831622144,[8, 5, 12, 0, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(2358079250676146,4716158501352293),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(13992684042240130,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨21109501972631296,[11, 5, 9, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11964465691934208,[0, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9550626498812672,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9418318322724352,[7, 1, 11, 8, 4, 5, 12, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal (.cut 3 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨6144473720203264,[0, 7, 1, 4, 5]⟩,.terminal⟩,⟨⟨13870207831622144,[8, 5, 12, 0, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)) .done))

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,2498,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B036
