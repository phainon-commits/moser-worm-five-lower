import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0783B016
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00LL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 8]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00LRL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 8, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR00LRL : EfficientHigh.check ruleR00LRL boxR00LRL = true := by decide +kernel

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRL boxR00LRL).symm.trans geometryR00LRL) hit)

def boxR00LRR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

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

def boxR00R : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (783,1780,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR01LL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LRL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR01LRL : native3View.lookup (783,1780,0,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1780,0,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(10611356628042660,14148475504056880),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8]⟩,.terminal⟩] .done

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

def boxR01R : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(7074237752028440,14148475504056880),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8]⟩,.terminal⟩] (.branch (2,3) .done .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (783,1780,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR02L : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR02LL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR02LLL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 8, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 2 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR02RL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR02RLL : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,3537118876014220),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit)

def boxR02RLR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(4716158501352293,7074237752028440),(433297062311741966,435065621749749076),(0,7074237752028440),(-16318180760227671,-15638256561884852),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (783,1780,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03LL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03LRL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,3537118876014220),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 7, 8, 9]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (783,1781,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR04LL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR04LRL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR04LRL : native3View.lookup (783,1781,0,0) = some boxR04LRL := by native_decide

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1781,0,0),boxR04LRL,exactR04LRL,hit⟩

def boxR04LRR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(10611356628042660,14148475504056880),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8]⟩,.terminal⟩] (.branch (2,3) (.branch (2,0) .done .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (783,1781,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR05L : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR05LL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR05LLL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,3537118876014220),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR05RL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR05RLL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,3537118876014220),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-15638256561884852,-14958332363542032),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (783,1781,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,0),(0,4305441243766194)]

def boxR06L : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06LL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 7, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06LRL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,3537118876014220),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 8]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 2 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 7, 8]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (783,1782,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,0),(0,4305441243766194)]

def boxR07L : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07LL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 7, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07LRL : native3View.lookup (783,1782,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1782,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(10611356628042660,14148475504056880),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(7074237752028440,14148475504056880),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(0,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 8]⟩,.terminal⟩] (.branch (2,3) (.branch (2,0) .done .done) .done)

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (783,1782,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR08L : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR08LL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR08LLL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,3537118876014220),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 2 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR08RL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR08RLL : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,3537118876014220),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(4716158501352293,7074237752028440),(431528502873734856,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10225422953944710,10763603109415485),(-16318180760227671,-13598483966856393),(15069044353181679,15607224508652453),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (783,1782,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 8, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 4, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,1) .done (.branch (0,0) (.branch (0,1) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,1) .done .done))) .done) .done)) .done)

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

theorem source_R09 : hybridView.lookup (783,1788,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR10L : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done))

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR10RLL : native3View.lookup (783,1788,0,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(783,1788,0,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨26712218294081280,[0, 6, 1, 4, 8]⟩,.terminal⟩,⟨⟨45345375743846656,[0, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (783,1788,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR11L : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 4, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 1, 11, 4, 8, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (783,1788,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR12L : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def boxR12LL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 8, 9]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 4, 8, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 4, 8, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (783,1788,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR13L : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def boxR13LL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 10, 1, 11, 4, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 4, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 2 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(12916323731298582,15069044353181679),(-2719696793371279,0),(6458161865649291,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 11, 4, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (783,1788,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]

def boxR14L : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR14LL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR14LLL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LLL : EfficientHigh.check ruleR14LLL boxR14LLL = true := by decide +kernel

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLL boxR14LLL).symm.trans geometryR14LLL) hit)

def boxR14LLR : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨27441171846269184,[0, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨13528746530869760,[11, 8, 12, 0, 6, 10, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15757109288644352,[0, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨13996887111865600,[9, 6, 1, 8, 12]⟩,.terminal⟩,⟨⟨1333679260279040,[9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨27441171846269184,[0, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨13528746530869760,[11, 8, 12, 0, 6, 10, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15757109288644352,[0, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨13996887111865600,[9, 6, 1, 8, 12]⟩,.terminal⟩,⟨⟨1333679260279040,[9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 8 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,4305441243766194)]

def boxR14RL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RLL : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,3537118876014220),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨27441171846269184,[0, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨13528746530869760,[11, 8, 12, 0, 6, 10, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15757109288644352,[0, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨13996887111865600,[9, 6, 1, 8, 12]⟩,.terminal⟩,⟨⟨1333679260279040,[9, 6, 1, 11, 8]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,4716158501352293),(431528502873734856,433297062311741966),(0,7074237752028440),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨27441171846269184,[0, 6, 10, 1, 8]⟩,.terminal⟩,⟨⟨13528746530869760,[11, 8, 12, 0, 6, 10, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15757109288644352,[0, 6, 1, 11, 8]⟩,.terminal⟩,⟨⟨13996887111865600,[9, 6, 1, 8, 12]⟩,.terminal⟩,⟨⟨1333679260279040,[9, 6, 1, 11, 8]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (783,1790,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR15L : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 4, 8, 5]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(0,7074237752028440),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(0,3537118876014220),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 4, 8, 9]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(0,4716158501352293),(433297062311741966,435065621749749076),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(10763603109415485,11839963420357033),(-17678029156913310,-16318180760227671),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 11, 4, 8, 5]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,0) (.branch (1,0) .done (.branch (1,1) .done .done)) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (783,1797,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0783B016
