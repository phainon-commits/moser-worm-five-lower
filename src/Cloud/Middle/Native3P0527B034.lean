import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0527B034
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR00LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 2 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR00RLL : native3View.lookup (527,2484,6,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2484,6,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 7 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (527,2484,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR01LLL : native3View.lookup (527,2484,7,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2484,7,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

theorem exactR01LLR : native3View.lookup (527,2484,8,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2484,8,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 7 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR01LRL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(0,2152720621883097)]

theorem exactR01LRL : native3View.lookup (527,2484,9,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2484,9,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(0,2152720621883097)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 7 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 2 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR01RLL : native3View.lookup (527,2484,10,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2484,10,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01RLR : native3View.lookup (527,2484,11,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2484,11,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 7, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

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

theorem source_R01 : hybridView.lookup (527,2484,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR02LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR02LLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

theorem exactR02LLL : native3View.lookup (527,2484,12,0) = some boxR02LLL := by native_decide

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2484,12,0),boxR02LLL,exactR02LLL,hit⟩

def boxR02LLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-1359848396685640,0),(0,2152720621883097)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 7 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 2 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 1, 11, 5]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (527,2484,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR03L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR03LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR03LLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR03LLL : native3View.lookup (527,2484,13,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2484,13,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR03LLR : native3View.lookup (527,2484,14,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2484,14,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (527,2484,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR04L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR04LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-14958332363542032,-13598483966856393),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (527,2484,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR05LLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-12238635570170754),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨17717895243171072,[0, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21729975965737984,[11, 5, 12, 0, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4329518448022784,[8, 5, 0, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23301106544819200,[12, 9, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨572360682628608,[7, 1, 11, 8, 4, 5, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4406737153548288,[8, 5, 12, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

theorem exactR05LLR : native3View.lookup (527,2485,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2485,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨17717895243171072,[0, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21729975965737984,[11, 5, 12, 0, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4329518448022784,[8, 5, 0, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23301106544819200,[12, 9, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨572360682628608,[7, 1, 11, 8, 4, 5, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4406737153548288,[8, 5, 12, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨17717895243171072,[0, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21729975965737984,[11, 5, 12, 0, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4329518448022784,[8, 5, 0, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨23301106544819200,[12, 9, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨572360682628608,[7, 1, 11, 8, 4, 5, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4406737153548288,[8, 5, 12, 9, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (527,2485,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4, 5]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 10, 1, 4, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RLR : native3View.lookup (527,2487,0,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2487,0,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 7 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (527,2487,1,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2487,1,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (527,2487,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR07RLL : native3View.lookup (527,2487,2,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2487,2,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07RLR : native3View.lookup (527,2487,3,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2487,3,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 5]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (527,2487,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 11, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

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

theorem source_R08 : hybridView.lookup (527,2487,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR09L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR09LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5, 9]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR09LRL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]

theorem exactR09LRL : native3View.lookup (527,2487,4,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2487,4,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]

theorem exactR09LRR : native3View.lookup (527,2487,5,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2487,5,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 7 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 2 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (527,2487,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR10L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR10LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 2 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(15069044353181679,16145404664123228),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (527,2487,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR11RLL : native3View.lookup (527,2488,0,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2488,0,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RLR : native3View.lookup (527,2488,1,0) = some boxR11RLR := by native_decide

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2488,1,0),boxR11RLR,exactR11RLR,hit⟩

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 7 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (527,2488,2,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2488,2,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RRR : native3View.lookup (527,2488,3,0) = some boxR11RRR := by native_decide

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2488,3,0),boxR11RRR,exactR11RRR,hit⟩

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 7 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 2 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (527,2488,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR12RLL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR12RLL : native3View.lookup (527,2488,4,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2488,4,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR12RLR : native3View.lookup (527,2488,5,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(527,2488,5,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 7 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 11, 5]⟩,(.cut 3 5 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (527,2488,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(10611356628042660,14148475504056880),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 9, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (527,2488,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR14L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR14LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 8, 5, 9]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 1, 11, 5, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (527,2488,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR15L : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR15LL : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,3537118876014220),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-14958332363542032,-13598483966856393),(15069044353181679,16145404664123228),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (527,2488,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0527B034
